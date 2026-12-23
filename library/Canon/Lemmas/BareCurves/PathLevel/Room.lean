/-
Open sets off the threefold that all components of the curves meet.
-/
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.NearlyHolomorphic
import Canon.Lemmas.BareCurves.PathRoom

/-!
# Room for a path to change

A path of perturbations changes in an open set off the threefold.  All components of its curves
meet this set.

## Main definition

* `BareCurves.IsRoom`: such open sets.

## Main result

* `BareCurves.IsTamedFamily.exists_forall_isRoom`: they exist, and larger ones will do.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {L : Set X}

variable (σ J L) in
/-- The open set `O` off `L` **has room for changes**: it meets all components of the curves for
structures within `ε` of `J`, and there such structures are tamed. -/
structure IsRoom (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ _) 2)) (n : ℤ)
    (O : Set X) (ε : ℝ) : Prop where
  isOpen : IsOpen O
  disjoint : Disjoint O L
  apply_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ O,
    ∀ B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, IsWithin (σ t) (J t) ε x B (J t x) →
      ∀ v ≠ 0, 0 < (σ t).toFun x ![v, B v]
  nonempty : ∀ t u J', IsCurveWithin σ J 𝒜 n (Icc 0 1) ε t u J' →
    ∀ p : u.carrier, (connectedComponent p ∩ u.toFun ⁻¹' O).Nonempty

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ _) 2)} {n : ℤ} {O : Set X}
  {ε : ℝ}

theorem IsRoom.mono (h : IsRoom σ J L 𝒜 n O ε) (hσ : ∀ t, (σ t).IsTamed (J t)) {ε' : ℝ}
    (hε : 0 ≤ ε') (h' : ε' ≤ ε) : IsRoom σ J L 𝒜 n O ε' where
  isOpen := h.isOpen
  disjoint := h.disjoint
  apply_pos t ht x hx B hB := h.apply_pos t ht x hx B (isWithin_mono (hσ t) hε h' hB)
  nonempty t u J' hu := h.nonempty t u J' ⟨hu.mem, hu.comp_self,
    fun p => isWithin_mono (hσ t) hε h' (hu.isWithin p), hu.isHolomorphic,
    hu.le_eulerCharacteristic, hu.exists_hasClass⟩

/-- **Changes in the open set** keep structures tamed. -/
theorem IsRoom.isTamed (h : IsRoom σ J L 𝒜 n O ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : EndoField E X} (hA : IsAlmostComplexStructure A) (hB : (σ t).IsTamed B)
    (hAJ : ∀ x, IsWithin (σ t) (J t) ε x (A x) (J t x)) (hAB : ∀ x ∉ O, A x = B x) :
    (σ t).IsTamed A := by
  refine ⟨hA, fun x v hv => ?_⟩
  by_cases hx : x ∈ O
  · exact h.apply_pos t ht x hx _ (hAJ x) v hv
  · rw [hAB x hx]
    exact hB x v hv

/-- The branches of a path that is equal to a tamed one off the open set are tamed. -/
theorem IsRoom.isTamed_branch (h : IsRoom σ J L 𝒜 n O ε) {J₀ : ℝ → EndoField E X}
    (hσ : ∀ t, (σ t).IsTamed (J₀ t)) {Γ : Family σ J J₀ L}
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x))
    (hΓO : ∀ t u k p, ∀ x ∉ O, Γ.branch t u k p x = J₀ t x) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p, (σ t).IsTamed (Γ.branch t u k p) := fun t ht u k p =>
  h.isTamed ht ⟨Γ.comp_self t u k p, (Γ.contMDiff t u k).comp
    (contMDiff_const.prodMk contMDiff_id)⟩ (hσ t) (hΓ t ht u k p) (hΓO t u k p)

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {K K' : Set X}
  {a ε₀ : ℝ}

/-- **The components of the curves** for structures near `J` are not near the threefold. -/
theorem IsTamedFamily.exists_isClosed_forall_exists_mem (h : IsTamedFamily w σ J J i)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ S, IsClosed S ∧ Disjoint S (range i) ∧ ∃ ε > 0, ∀ t u J',
      IsCurveWithin σ J 𝒜 n (Icc 0 1) ε t u J' →
        ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ interior S := by
  have hwc := h.isSmoothEmbedding.contMDiff.continuous
  have hσ := h.isTamed
  by_contra! hne
  let ε (k : ℕ) : ℝ := min ε₀ (1 / (k + 1))
  have hε (k) : 0 < ε k := lt_min hε₀ Nat.one_div_pos_of_nat
  choose t u J' hu p hp using fun k : ℕ =>
    hne (w ⁻¹' Metric.thickening (1 / (k + 1)) (w '' range i))ᶜ
      (Metric.isOpen_thickening.preimage hwc).isClosed_compl (disjoint_compl_left_iff_subset.2
        fun x hx => Metric.self_subset_thickening Nat.one_div_pos_of_nat _ (mem_image_of_mem w hx))
      (ε k) (hε k)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_mapClusterPt (f := atTop) (u := t)
    (tendsto_principal.2 (.of_forall fun k => (hu k).mem))
  have hJ₀ := (h.isSmoothFamily t₀).isAlmostComplexStructure
  obtain ⟨ε₁, hε₁, C, hC⟩ := exists_forall_isTameMap (σ t₀) hJ₀ (hσ t₀)
    h.isSmoothEmbedding.contMDiff hK
  obtain ⟨ε₂, hε₂, hlim⟩ :=
    isHolomorphic_of_tendsto.{0} hJ₀ (hσ t₀) (h.isLagrangianEmbedding t₀) hK
  have hr := lt_min hε₁ hε₂
  obtain ⟨ε₃, hε₃, N, hN, hNt, hNK⟩ :=
    h.isContinuousFamily.exists_nearby (h.isSmoothFamily t₀) hσ hK hr
  choose j hj hjk using fun k : ℕ => ((ht₀.frequently ((hN.eventually_mem hNt).and
    ((h.isSmoothFamily t₀).eventually_isWithin (hσ t₀) hK
      (Nat.one_div_pos_of_nat (n := k))))).and_eventually ((eventually_ge_atTop k).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε₃))).exists
  have hεk (k : ℕ) : ε (j k) ≤ 1 / (k + 1) :=
    (min_le_right _ _).trans (Nat.one_div_le_one_div (hjk k).1)
  have hKa (k : ℕ) : (∀ q, (u (j k)).toFun q ∈ K) ∧ area (u (j k)) (σ (t (j k))) ≤ a :=
    hA _ (hu _).mem _ _ (fun q => isWithin_mono (hσ _) (hε _).le (min_le_left _ _)
      ((hu _).isWithin q)) (hu _).isHolomorphic (hu _).le_eulerCharacteristic (hu _).exists_hasClass
  have hnear (k : ℕ) (q : (u (j k)).carrier) := (hNK _ (hj k).1 _ ((hKa k).1 q)).1 _
    (isWithin_mono (hσ _) (hε _).le ((min_le_right _ _).trans (hjk k).2) ((hu _).isWithin q))
  obtain ⟨v, P, ψ, ⟨q₀⟩, hψ, hvK⟩ := exists_tendsto_approach_componentAt h.isSmoothEmbedding
    (h.isLagrangianEmbedding t₀) h.isClosed_range hK C (4 * a) n (hyperfilter ℕ)
    (fun k => u (j k)) (fun k => hC _ _ (fun q => isWithin_mono (hσ _) hr.le (min_le_left _ _)
      (hnear k q).1) (hu _).isHolomorphic (hKa k).1) (fun k => (hKa k).1)
    (fun k => (area_le_mul_area (hu _).isHolomorphic fun q => (hnear k q).2.1).trans (by
      linarith [(hKa k).2])) (fun k => (hu _).le_eulerCharacteristic) fun k => p (j k)
  have hv : v.IsHolomorphic fun _ => J t₀ := by
    refine hlim (hyperfilter ℕ) (fun k => componentAt (u (j k)) (p (j k)))
      (fun k q => J' (j k) q.1) (fun k q => (hu _).comp_self q.1)
      (fun k q => isWithin_mono (hσ _) hr.le (min_le_right _ _) (hnear k q.1).1)
      (fun k => isHolomorphic_part (hu _).isHolomorphic) v P ψ hψ hvK
      (fun _ => J t₀) (fun _ => hJ₀.comp_self) (hJ₀.contMDiff.comp contMDiff_snd)
      fun O _ _ δ hδ => Nat.hyperfilter_le_atTop ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (by positivity : 0 < δ / 4)] with k hk q _
    have h1 := (hNK _ (hj k).1 _ ((hKa k).1 (ψ k q).1)).2 _ _ _ ((hu (j k)).isWithin (ψ k q).1)
    have h2 := isWithin_two_mul (hσ _) (isWithin_symm (isWithin_mono (hσ _)
      (by linarith [hε (j k)]) (show 2 * ε (j k) ≤ δ / 2 by linarith [hεk k]) h1))
      (isWithin_mono (hσ _) Nat.one_div_pos_of_nat.le (show (1 / (k + 1) : ℝ) ≤ δ / 2 by linarith)
        ((hj k).2 _ ((hKa k).1 _)))
    rwa [mul_div_cancel₀ _ two_ne_zero] at h2
  refine (isEmpty_of_forall_mem_range (hσ t₀) (h.isLagrangianEmbedding t₀) hv fun q => ?_).false q₀
  have h1 : w (v.toFun q) ∈ closure (w '' range i) := by
    rw [Metric.closure_eq_iInter_cthickening]
    refine mem_iInter₂.2 fun δ hδ => forall_mem_of_tendsto
      (Metric.isClosed_cthickening.preimage hwc) hψ (Nat.hyperfilter_le_atTop ?_) q
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ] with k hk x
    by_contra hx
    exact hp (j k) x.1 x.2 (interior_maximal (compl_subset_compl.2 (preimage_mono
      (Metric.thickening_subset_cthickening_of_le
        ((Nat.one_div_le_one_div (hjk k).1).trans hk) _)))
      (Metric.isClosed_cthickening.preimage hwc).isOpen_compl hx)
  rwa [← mem_preimage,
    ← h.isSmoothEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    h.isClosed_range.closure_eq] at h1

/-- **Room for changes** exists in each neighbourhood `K'` of the curves, and larger sets off the
threefold will do. -/
theorem IsTamedFamily.exists_forall_isRoom (h : IsTamedFamily w σ J J i)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    (hK' : IsCompact K') (hKK' : K ⊆ interior K') :
    ∃ S, IsClosed S ∧ Disjoint S (range i) ∧ ∃ ε > 0, ∀ O, IsOpen O → Disjoint O (range i) →
      interior K' ∩ interior S ⊆ O → O ⊆ K' → IsRoom σ J (range i) 𝒜 n O ε := by
  have hσ := h.isTamed
  obtain ⟨S, hS, hSi, ε₁, hε₁, h₁⟩ := h.exists_isClosed_forall_exists_mem (n := n) hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ :=
    exists_forall_eventually_isWithin h.isSmoothFamily hσ h.isContinuousFamily hK'
  refine ⟨S, hS, hSi, min ε₀ (min ε₁ ε₂), by positivity, fun O hO hOi hSO hOK => ⟨hO, hOi,
    fun t ht x hx B hB v hv => ?_, fun t u J' hu p => ?_⟩⟩
  · have h3 := ((h₂ t ht).self_of_nhds x (hOK hx) B (isWithin_mono (hσ t) (by positivity)
      ((min_le_right _ _).trans (min_le_right _ _)) hB)).2 v
    linarith [hσ t x v hv]
  · obtain ⟨q, hq, hqS⟩ := h₁ t u J' ⟨hu.mem, hu.comp_self, fun p => isWithin_mono (hσ t)
      (by positivity) ((min_le_right _ _).trans (min_le_left _ _)) (hu.isWithin p),
      hu.isHolomorphic, hu.le_eulerCharacteristic, hu.exists_hasClass⟩ p
    exact ⟨q, hq, hSO ⟨hKK' ((hA t hu.mem u J' (fun p => isWithin_mono (hσ t) (by positivity)
      (min_le_left _ _) (hu.isWithin p)) hu.isHolomorphic hu.le_eulerCharacteristic
        hu.exists_hasClass).1 q), hqS⟩⟩

end BareCurves
