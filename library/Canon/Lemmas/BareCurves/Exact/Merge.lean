/-
Lemmas only: more templates with labels for a family of perturbations.
-/
import Canon.Lemmas.BareCurves.EnoughTemplates
import Canon.Lemmas.BareCurves.Exact.NewLabels
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.Exact.Simple
import Canon.Lemmas.BareCurves.Exact.Templates
import Canon.Lemmas.BareCurves.Freezing.RigidSections
import Canon.Lemmas.BareCurves.LabelOrders
import Canon.Lemmas.BareCurves.LabelProduct
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# New templates for families of perturbations

Finitely many lists of labelled templates are one list, with a branch for each choice of branches.
A simple family of perturbations stays simple if such templates get the coefficient zero.

## Main results

* `BareCurves.LabelledTemplates.exists_contains`: several lists of templates together.
* `BareCurves.Family.IsSimple.exists_append`: new templates with the coefficient zero.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L O : Set X} {N N' : ℕ}

/-- **Several lists of templates together**: each choice of branches is a branch. -/
theorem LabelledTemplates.exists_contains {r : ℕ} (𝒯 : Fin r → LabelledTemplates σ J L O) :
    ∃ (𝒮 : LabelledTemplates σ J L O) (ι : ∀ b, Fin (𝒯 b).number → Fin 𝒮.number)
      (π : ∀ b, Fin 𝒮.branches → Fin (𝒯 b).branches), (∀ b, Injective (ι b)) ∧
      (∀ j, ∃ b j', ι b j' = j) ∧ (∀ b j b' j', ι b j = ι b' j' → b = b') ∧
      ∀ b j, 𝒮.field (ι b j) = (𝒯 b).field j ∧ 𝒮.window (ι b j) = (𝒯 b).window j ∧
        ∀ t u k p, 𝒮.labels.label t u k p (ι b j) = (𝒯 b).labels.label t u (π b k) p j := by
  choose C hC hCL hRC using fun b => (𝒯 b).isWindowed.isTemplate.exists_support
  choose c hc using fun b => (𝒯 b).exists_bound
  refine ⟨{
    branches := ∏ b, (𝒯 b).branches
    branches_pos := Finset.prod_pos fun b _ => (𝒯 b).branches_pos
    number := ∑ b, (𝒯 b).number
    field := fun j => (𝒯 (finSigmaFinEquiv.symm j).1).field (finSigmaFinEquiv.symm j).2
    window := fun j => (𝒯 (finSigmaFinEquiv.symm j).1).window (finSigmaFinEquiv.symm j).2
    labels := {
      label := fun t u k p j => (𝒯 (finSigmaFinEquiv.symm j).1).labels.label t u
        (finPiFinEquiv.symm k _) p (finSigmaFinEquiv.symm j).2
      contMDiff := fun t u k => contMDiff_pi_space.2 fun j =>
        contMDiff_pi_space.1 ((𝒯 _).labels.contMDiff t u _) _
      continuity := fun t u P U hU hP ε hε => ?_ }
    isWindowed := ⟨⟨fun j x => (𝒯 _).isWindowed.isTemplate.isSmoothEndoAt _ x, ⋃ b, C b,
      isCompact_iUnion hC, disjoint_iUnion_left.2 hCL, fun j x hx =>
        hRC _ _ x fun h => hx (mem_iUnion_of_mem _ h)⟩, fun j => (𝒯 _).isWindowed.isOpen _,
          fun j => (𝒯 _).isWindowed.exists_support _⟩
    exists_bound := ⟨∑ b, |c b|, fun t u k p => (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun b _ => abs_nonneg _)).2 fun j => ?_⟩ },
    fun b j => finSigmaFinEquiv ⟨b, j⟩, fun b k => finPiFinEquiv.symm k b, fun b j j' h => ?_,
    fun j => ⟨_, _, finSigmaFinEquiv.apply_symm_apply j⟩, fun b j b' j' h =>
      congrArg Sigma.fst (finSigmaFinEquiv.injective h), fun b j => ?_⟩
  · filter_upwards [eventually_all.2 fun b => (𝒯 b).labels.continuity t u P U hU hP ε hε] with q hq
    choose π hπ using hq
    refine ⟨finPiFinEquiv.permCongr (.piCongrRight π), fun k p hp =>
      (pi_norm_le_iff_of_nonneg hε.le).2 fun j => ?_⟩
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact (norm_le_pi_norm ((𝒯 _).labels.label q.1 q.2.1 _ _ - (𝒯 _).labels.label t u _ p) _).trans
      (hπ (finSigmaFinEquiv.symm j).1 (finPiFinEquiv.symm k _) p hp)
  · exact ((norm_le_pi_norm _ _).trans (hc _ t u _ p)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun b => |c b|) (fun b _ => abs_nonneg _) (Finset.mem_univ _)))
  · simpa using finSigmaFinEquiv.injective h
  · suffices h : ∀ x : Σ b, Fin (𝒯 b).number, x = ⟨b, j⟩ → (𝒯 x.1).field x.2 = (𝒯 b).field j ∧
        (𝒯 x.1).window x.2 = (𝒯 b).window j ∧ ∀ t u (k : Fin (∏ b, (𝒯 b).branches)) p,
          (𝒯 x.1).labels.label t u (finPiFinEquiv.symm k x.1) p x.2 =
            (𝒯 b).labels.label t u (finPiFinEquiv.symm k b) p j from
      h _ (finSigmaFinEquiv.symm_apply_apply _)
    rintro _ rfl
    exact ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

variable {R : Fin N → EndoField E X} {R' : Fin N' → EndoField E X}

/-- The labels of two lists of templates; those of the second list are multiplied by `s`. -/
private theorem Labels.exists_append {n n' : ℕ} (D : Labels σ J L n (Fin N → ℝ))
    (D' : Labels σ J L n' (Fin N' → ℝ)) (s : ℝ) :
    ∃ D₁ : Labels σ J L (n * n') (Fin (N + N') → ℝ), ∀ t u k p, D₁.label t u k p =
      Fin.append (D.label t u (finProdFinEquiv.symm k).1 p)
        (s • D'.label t u (finProdFinEquiv.symm k).2 p) := by
  let f : (Fin N → ℝ) × (Fin N' → ℝ) →L[ℝ] Fin (N + N') → ℝ :=
    .pi fun j => Fin.addCases (fun j => (ContinuousLinearMap.proj j).comp (.fst ℝ _ _))
      (fun j => s • (ContinuousLinearMap.proj j).comp (.snd ℝ _ _)) j
  have hf (x y) : f (x, y) = Fin.append x (s • y) := funext fun j =>
    Fin.addCases (fun j => by simp [f]) (fun j => by simp [f]) j
  obtain ⟨D₁, hD₁⟩ := D.exists_prod D'
  obtain ⟨D₂, hD₂⟩ := D₁.exists_linear (h := fun _ _ _ => f) fun _ _ _ _ => tendsto_const_nhds
  refine ⟨D₂, fun t u k p => ?_⟩
  obtain ⟨k, rfl⟩ := finProdFinEquiv.surjective k
  rw [hD₂, hD₁, hf, Equiv.symm_apply_apply]

variable [FiniteDimensional ℝ E] [NormedSpace ℝ T]

/-- Small coefficients of new templates keep the sums invertible. -/
theorem exists_isUnit_append {J' : T → EndoField E X} {t : T} (hJ' : IsSmoothFamily J' t)
    (hR : IsTemplate L (Fin.append R R')) {K : Set (Fin N → ℝ)} {r : ℝ} (hr : 0 < r)
    (h : ∀ c ∈ K, ∀ c', ‖c' - c‖ ≤ r → ‖c'‖ ≤ r⁻¹ ∧
      ∀ x, IsUnit (1 + ∑ j, c' j • structureAt (R j) x : E →L[ℝ] E)) :
    ∃ r' > 0, ∀ c ∈ K, ∀ c', ‖c' - Fin.append c 0‖ ≤ r' → ‖c'‖ ≤ r'⁻¹ ∧
      ∀ x, IsUnit (1 + ∑ j, c' j • structureAt (Fin.append R R' j) x : E →L[ℝ] E) := by
  let f (c : Fin N → ℝ) : Fin (N + N') → ℝ := Fin.append c 0
  have hf : Continuous f := (Fin.continuous_append N N').comp (Continuous.prodMk_left 0)
  have hf' (c) : ‖f c‖ ≤ ‖c‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun j =>
    Fin.addCases (fun j => by simpa [f] using norm_le_pi_norm c j) (fun j => by simp [f]) j
  have hK : IsCompact (closure K) := (isCompact_closedBall (0 : Fin N → ℝ) r⁻¹).of_isClosed_subset
    isClosed_closure (closure_minimal (fun c hc => mem_closedBall_zero_iff.2
      (h c hc c (by simpa using hr.le)).1) isClosed_closedBall)
  let U : Set (Fin (N + N') → ℝ) := {c |
    ∀ x, IsUnit (1 + ∑ j, c j • structureAt (Fin.append R R' j) x : E →L[ℝ] E)}
  have hU : f '' closure K ⊆ interior U := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c', hc', h1⟩ := Metric.mem_closure_iff.1 hc r hr
    have h2 (x : X) : IsUnit (1 + ∑ j, f c j • structureAt (Fin.append R R' j) x : E →L[ℝ] E) := by
      simpa [f, Fin.sum_univ_add] using (h c' hc' c (by simpa [dist_eq_norm] using h1.le)).2 x
    obtain ⟨U', hU', hJU, -⟩ := hR.isSmoothFamily_movedField hJ' h2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds hU'] with c' hc'
    exact fun x => isUnit_of_movedField (R := Fin.append R R') (J := J' t) (s₀ := c')
      (hJU (t, c') hc') x
  obtain ⟨δ, hδ, hδK⟩ := (hK.image hf).exists_cthickening_subset_open isOpen_interior hU
  obtain ⟨ε, hε, hεδ, hεr⟩ : ∃ ε > 0, ε ≤ δ ∧ ε ≤ (r⁻¹ + 1)⁻¹ :=
    ⟨min δ (r⁻¹ + 1)⁻¹, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨ε, hε, fun c hc c' hc' => ⟨?_, interior_subset (hδK (mem_cthickening_of_dist_le _ _ _ _
    (mem_image_of_mem f (subset_closure hc)) ((dist_eq_norm c' (f c)).trans_le (hc'.trans hεδ))))⟩⟩
  have h1 := norm_le_norm_add_norm_sub' c' (f c)
  have h2 := (hf' c).trans (h c hc c (by simpa using hr.le)).1
  have h3 : (r⁻¹ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using hr.le)
  have h4 := (le_inv_comm₀ hε (by positivity)).1 hεr
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
  {W : Fin N → Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ} {c : ℝ}
  {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}

/-- **New templates** with the coefficient zero. -/
theorem Family.IsSimple.exists_append (h : IsTamedFamily w σ J J₀ i)
    (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) (𝒯 : LabelledTemplates σ J (range i) O) :
    ∃ (Λ' : Family σ J J₀ (range i)) (e : Fin Λ'.number ≃ Fin Λ.number × Fin 𝒯.branches)
      (D' a' : Labels σ J (range i) Λ'.number (Fin (N + 𝒯.number) → ℝ)),
      (∀ t u k, Λ'.branch t u k = Λ.branch t u (e k).1) ∧
      (∀ t u k p, a'.label t u k p =
        Fin.append (a.label t u (e k).1 p) (𝒯.labels.label t u (e k).2 p)) ∧
      Λ'.IsSimple 𝒜 m A O ρ c (Fin.append R 𝒯.field) (Fin.append W 𝒯.window) D' a'
        (fun t u => Fin.append (κ t u) 0) ∧
      Λ.IsChange Λ' A O ρ 0 R D (Fin.append R 𝒯.field) D' := by
  let Λ' := Λ.copies 𝒯.branches_pos
  let e : Fin Λ'.number ≃ Fin Λ.number × Fin 𝒯.branches := finProdFinEquiv.symm
  obtain ⟨a', ha⟩ : ∃ a' : Labels σ J (range i) Λ'.number (Fin (N + 𝒯.number) → ℝ), ∀ t u k p,
      a'.label t u k p = Fin.append (a.label t u (e k).1 p) (𝒯.labels.label t u (e k).2 p) :=
    (a.exists_append 𝒯.labels 1).imp fun _ h t u k p => (h t u k p).trans (by rw [one_smul]; rfl)
  obtain ⟨D', hD⟩ : ∃ D' : Labels σ J (range i) Λ'.number (Fin (N + 𝒯.number) → ℝ), ∀ t u k p,
      D'.label t u k p = Fin.append (D.label t u (e k).1 p) 0 :=
    (D.exists_append 𝒯.labels 0).imp fun _ h t u k p => (h t u k p).trans (by rw [zero_smul]; rfl)
  have hsol {t u} (hu : u ∈ Λ'.solutions 𝒜 m t) : u ∈ Λ.solutions 𝒜 m t :=
    ⟨hu.1.imp' (fun k => (e k).1) fun _ => id, hu.2⟩
  refine ⟨Λ', e, D', a', fun _ _ _ => rfl, ha, ?_, 𝒯.branches, e,
    fun t u k p x => ⟨fun _ => rfl, fun _ => ⟨isWithin_self (h.isTamed t) 0 x _, ?_⟩⟩⟩
  · obtain ⟨r, hr, hr'⟩ := hs.exists_isUnit
    obtain ⟨r', hr0, h1⟩ := exists_isUnit_append (h.isSmoothFamily' 0)
      (hs.isWindowed.append 𝒯.isWindowed).isTemplate (K := {c | ∃ t u k p, D.label t u k p = c}) hr
      (by rintro _ ⟨t, u, k, p, rfl⟩ c hc; exact hr' t u k p c hc)
    obtain ⟨C, hC⟩ := hs.exists_bound
    obtain ⟨C', hC'⟩ := 𝒯.exists_bound
    exact {
      isWindowed := hs.isWindowed.append 𝒯.isWindowed
      exists_isUnit := ⟨r', hr0, fun t u k p c hc =>
        h1 _ ⟨t, u, (e k).1, p, rfl⟩ c (by rwa [← hD])⟩
      branch_eq := fun t u hρ k p => by
        rw [hD, movedField_append_zero]
        exact hs.branch_eq t u hρ _ p
      eulerCharacteristic_eq := fun t ht u hu => hs.eulerCharacteristic_eq t ht u (hsol hu)
      exists_isMapOpen := fun t ht u hu hρ => by
        obtain ⟨G, hG, huG, hGD⟩ := hs.exists_isMapOpen t ht u (hsol hu) hρ
        refine ⟨G, hG, huG, fun q hq k j p => Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j⟩
        · simpa [hD] using hGD q hq (e k).1 j p (by simpa using hj)
        · simp [hD]
      label_eq := fun t u k p => by
        rw [hD, ha, hs.label_eq]
        exact funext fun j => Fin.addCases (fun j => by simp) (fun j => by simp) j
      exists_bound := ⟨max C C', fun t u k p => by
        have h1 := hC t u (e k).1 p
        have h2 := hC' t u (e k).2 p
        rw [ha]
        refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left ((norm_nonneg _).trans h1))).2 fun j =>
          Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa using .inl ((norm_le_pi_norm _ j).trans h1)
        · simpa using .inr ((norm_le_pi_norm _ j).trans h2)⟩
      isMapContinuous := fun t u P => ((Fin.continuous_append N 𝒯.number).comp
        (Continuous.prodMk_left 0)).continuousAt.tendsto.comp (hs.isMapContinuous t u P)
      nonneg := fun t u j => Fin.addCases (fun j => by simpa using hs.nonneg t u j)
        (fun j => by simp) j
      isDiscreteAt := fun t ht u hu hρ => Fin.addCases (fun j =>
        (hs.isDiscreteAt t ht u (hsol hu) hρ j).imp (fun h => by simpa using h)
          fun ⟨F, hF, h⟩ => ⟨F, hF, h.mono fun q hq k p hp => by
            simpa [ha] using hq (e k).1 p (by simpa using hp)⟩) fun j => .inl (by simp) }
  · have h1 : ∑ j, D'.label t u k p j • structureAt (Fin.append R 𝒯.field j) x =
        ∑ j, D.label t u (e k).1 p j • structureAt (R j) x := by
      simp [hD, Fin.sum_univ_add]
    rw [show ∑ j, D'.label t u k p j • Fin.append R 𝒯.field j x =
      ∑ j, D.label t u (e k).1 p j • R j x from h1]
    exact isWithin_self (h.isTamed t) 0 x _

end BareCurves
