/-
Homotopies of labels along a path.
-/
import Canon.Lemmas.BareCurves.Exact.Changes
import Canon.Lemmas.BareCurves.Exact.Merge
import Canon.Lemmas.BareCurves.PathLevel.MixedChange
import Canon.Lemmas.BareCurves.PathLevel.TemplateBounds

/-!
# Homotopies of labels

Labels of branches are moved to other ones, which do not depend on the point of the domain, where
weights of the branches are positive.

## Main results

* `BareCurves.Labels.exists_section`: labels whose parameter is a function of the map.
* `BareCurves.IsTamedFamily.exists_homotopy`: the homotopy.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Labels whose first parameter is a function of the map. -/
theorem Labels.exists_section {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
    {J : T → EndoField E X} {L : Set X} {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Labels (fun x : ℝ × T => σ x.2) (fun x => J x.2) L N F) {g : T → BareMap L → ℝ}
    (hg : IsMapContinuous σ J L g) :
    ∃ D₁ : Labels σ J L N F, ∀ t u k p, D₁.label t u k p = D.label (g t u, t) u k p :=
  ⟨⟨fun t u => D.label (g t u, t) u, fun _ u => D.contMDiff _ u, fun _ u P O hO hP ε hε =>
    (((hg _ u P).prodMk_nhds tendsto_fst).prodMk tendsto_snd).eventually
      (D.continuity _ u P O hO hP ε hε)⟩, fun _ _ _ _ => rfl⟩

variable [FiniteDimensional ℝ E] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}

/-- **A homotopy of labels.**  At the parameter `x = 0` they are the labels `D`.  Where the weight
`f t v k b` is one, the labels are mixed with `κ b 0` for `x ≤ 1 / 2`, and for `x ≥ 1 / 2` they are
`κ b (2 * x - 1)`. -/
theorem IsTamedFamily.exists_homotopy (h : IsTamedFamily w σ J J₀ i) {O : Set X} {n N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X} (hR : IsWindowed (range i) O R W)
    (D : Labels σ J (range i) n (Fin N → ℝ)) (hD : ∃ r > 0, ∀ t u k p c, ‖c - D.label t u k p‖ ≤ r →
      ‖c‖ ≤ r⁻¹ ∧ ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1) (hDε : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0)
    {ι : Type} [Fintype ι] {ν : ι → ℕ} {T : ∀ b, Fin (ν b) → EndoField E X}
    (hT : ∀ b, IsWindowed (range i) O (T b) fun _ => univ)
    {κ : ∀ b, ℝ → ℝ → BareMap (range i) → Fin (ν b) → ℝ} (hκ : ∀ b, IsMapContinuous
      (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) fun x => κ b x.1 x.2)
    (hκε : ∀ b, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t v y,
      IsWithin (σ t) (J t) ε y (∑ j, κ b x t v j • T b j y) 0)
    (hκC : ∀ b, ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t v j, |κ b x t v j| ≤ C)
    {f : ℝ → BareMap (range i) → Fin n → ι → ℝ} (hf : D.IsContinuous f)
    (hf0 : ∀ t v k b, 0 ≤ f t v k b) (hf1 : ∀ t v k, ∑ b, f t v k b ≤ 1)
    (hft : ∀ t ∉ Icc (0 : ℝ) 1, ∀ v k b, f t v k b = 0) :
    ∃ (N' : ℕ) (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
      (𝒟 : Labels (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) n (Fin N' → ℝ)),
      IsWindowed (range i) O R' W' ∧
      (∀ x t v k p y, ∑ j, 𝒟.label (x, t) v k p j • structureAt (R' j) y =
        (1 - max 0 (min 1 (2 * x)) * ∑ b, f t v k b) •
            ∑ j, D.label t v k p j • structureAt (R j) y +
          ∑ b, (max 0 (min 1 (2 * x)) * f t v k b) •
            ∑ j, κ b (max 0 (min 1 (2 * x - 1))) t v j • structureAt (T b j) y) ∧
      (∀ x t v, (∀ k j p, v.toFun p ∈ W j → ∀ᶠ q in 𝓝 p, D.label t v k q j = D.label t v k p j) →
        ∀ k j p, v.toFun p ∈ W' j →
          ∀ᶠ q in 𝓝 p, 𝒟.label (x, t) v k q j = 𝒟.label (x, t) v k p j) ∧
      (∀ b, ∃ A : (Fin (ν b) → ℝ) →L[ℝ] (Fin N' → ℝ), ∀ c y,
        ∑ j, A c j • structureAt (R' j) y = ∑ j, c j • structureAt (T b j) y) ∧
      (∃ r > 0, ∀ x u k p c, ‖c - 𝒟.label x u k p‖ ≤ r → ‖c‖ ≤ r⁻¹ ∧
        ∀ y, IsUnit (1 + ∑ j, c j • structureAt (R' j) y : E →L[ℝ] E)) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p y,
        IsWithin (σ t) (J t) ε y (∑ j, 𝒟.label (x, t) u k p j • R' j y) 0 := by
  let s (x : ℝ) : ℝ := max 0 (min 1 x)
  have hs (x) : s x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsf (x t u k) : 1 - s x * ∑ b, f t u k b ∈ Icc (0 : ℝ) 1 :=
    have h0 : 0 ≤ ∑ b, f t u k b := Finset.sum_nonneg fun b _ => hf0 t u k b
    Icc.one_sub_mem ⟨mul_nonneg (hs x).1 h0, mul_le_one₀ (hs x).2 h0 (hf1 t u k)⟩
  let e := (Fintype.equivFin (Σ b, Fin (ν b))).symm
  let R' (l) := T (e l).1 (e l).2
  let a (x : ℝ × ℝ) (u : BareMap (range i)) (k : Fin n) (l) : ℝ :=
    s (2 * x.1) * f x.2 u k (e l).1 * κ (e l).1 (s (2 * x.1 - 1)) x.2 u (e l).2
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : Labels (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) n
      (Fin (N + Fintype.card (Σ b, Fin (ν b))) → ℝ), ∀ x u k p, 𝒟.label x u k p =
        Fin.append ((1 - s (2 * x.1) * ∑ b, f x.2 u k b) • D.label x.2 u k p) (a x u k) := by
    obtain ⟨D₀, hD₀⟩ := D.exists_comap (T' := ℝ × ℝ) continuous_snd
    have h1 : D₀.IsContinuous fun x => f x.2 := hf.comap continuous_snd hD₀
    have h2 : D₀.IsContinuous fun x _ _ => s (2 * x.1) := fun x v k P =>
      ((by fun_prop : Continuous fun x : ℝ × ℝ => s (2 * x.1)).tendsto x).comp
        ((tendsto_fst.comp tendsto_fst).mono_left inf_le_left)
    have h3 : Continuous fun x : ℝ × ℝ => (s (2 * x.1 - 1), x.2) := by fun_prop
    have h4 : D₀.IsContinuous fun x v k => Fin.append 0 (a x v k) := fun x v k P =>
      ((Fin.continuous_append N _).comp (Continuous.prodMk_right 0)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.2 fun l => ((h2 x v k P).mul (tendsto_pi_nhds.1 (h1 x v k P) _)).mul
          (tendsto_pi_nhds.1 (((hκ _ _ v P).comp ((h3.tendsto x).prodMap tendsto_id)).comp
            (tendsto_fst.mono_left inf_le_left)) _))
    let A : (Fin N → ℝ) →L[ℝ] Fin (N + Fintype.card (Σ b, Fin (ν b))) → ℝ :=
      .pi fun j => Fin.addCases .proj (fun _ => 0) j
    obtain ⟨𝒟, h𝒟⟩ := D₀.exists_affine (h := fun x v k => (1 - s (2 * x.1) * ∑ b, f x.2 v k b) • A)
      (fun x v k P => (tendsto_const_nhds.sub ((h2 x v k P).mul
        (tendsto_finsetSum _ fun b _ => tendsto_pi_nhds.1 (h1 x v k P) b))).smul_const A) h4
    refine ⟨𝒟, fun x v k p => (h𝒟 x v k p).trans ?_⟩
    rw [hD₀]
    exact funext fun j => Fin.addCases (fun j => by simp [A]) (fun j => by simp [A]) j
  have hsum (x t u k p y) : ∑ j, 𝒟.label (x, t) u k p j • structureAt (Fin.append R R' j) y =
      (1 - s (2 * x) * ∑ b, f t u k b) • ∑ j, D.label t u k p j • structureAt (R j) y +
        ∑ b, (s (2 * x) * f t u k b) •
          ∑ j, κ b (s (2 * x - 1)) t u j • structureAt (T b j) y := by
    have h1 := e.sum_comp fun z => (s (2 * x) * f t u k z.1 * κ z.1 (s (2 * x - 1)) t u z.2) •
      structureAt (T z.1 z.2) y
    simpa [h𝒟, a, R', Fin.sum_univ_add, Finset.smul_sum, mul_smul, Fintype.sum_sigma] using h1
  have hT' : IsWindowed (range i) O R' fun _ => univ := by
    choose C hC hCL hTC using fun b => (hT b).isTemplate.exists_support
    exact ⟨⟨fun j x => (hT _).isTemplate.isSmoothEndoAt _ x, ⋃ b, C b, isCompact_iUnion hC,
      disjoint_iUnion_left.2 hCL, fun j x hx => hTC _ _ x fun h => hx (mem_iUnion_of_mem _ h)⟩,
        fun _ => isOpen_univ, fun j => (hT _).exists_support _⟩
  have hsmall (x) (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p y) :
      IsWithin (σ t) (J t) ε y (∑ j, 𝒟.label (x, t) u k p j • Fin.append R R' j y) 0 := by
    have h1 := (hsum x t u k p y).trans (Fintype.sum_option fun o => (o.elim
      (1 - s (2 * x) * ∑ b, f t u k b) fun b => s (2 * x) * f t u k b : ℝ) •
        o.elim (∑ j, D.label t u k p j • structureAt (R j) y)
          fun b => ∑ j, κ b (s (2 * x - 1)) t u j • structureAt (T b j) y).symm
    exact (congrArg (fun A : E →L[ℝ] E => IsWithin (σ t) (J t) ε y A 0) h1).mpr
      (isWithin_sum_smul (h.isTamed t) (Option.rec (hsf _ t u k).1 fun b =>
        mul_nonneg (hs _).1 (hf0 t u k b)) (by simp [Fintype.sum_option, ← Finset.mul_sum]) hε
          (Option.rec (hDε t ht u k p y) fun b => hκε b _ (hs _) t u y))
  refine ⟨_, Fin.append R R', Fin.append W fun _ => univ, 𝒟, hR.append hT', hsum,
    fun x t v hv k j p => ?_, fun b => ?_, ?_, hsmall⟩
  · refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) j
    · filter_upwards [hv k j p (by simpa using hj)] with q hq
      simp [h𝒟, hq]
    · exact .of_forall fun q => by simp [h𝒟]
  · classical
    let A (z : Σ b, Fin (ν b)) : (Fin (ν b) → ℝ) →L[ℝ] ℝ :=
      if h : z.1 = b then .proj (h ▸ z.2) else 0
    have h1 {b'} (hb : b' ≠ b) (j c) : A ⟨b', j⟩ c = 0 := by simp [A, hb]
    refine ⟨.pi fun j => Fin.addCases (fun _ => 0) (fun l => A (e l)) j, fun c y => ?_⟩
    have h2 := (e.sum_comp fun z => A z c • structureAt (T z.1 z.2) y).trans (Fintype.sum_sigma _)
    rw [Fintype.sum_eq_single b fun b' hb => Finset.sum_eq_zero fun j _ => by rw [h1 hb, zero_smul]]
      at h2
    simpa [Fin.sum_univ_add, A] using h2
  obtain ⟨r, hr, hDr⟩ := hD
  obtain ⟨r₁, hr₁, h1⟩ := exists_isUnit_append (h.isSmoothFamily' 0) (hR.append hT').isTemplate
    (K := {c | ∃ t u k p, D.label t u k p = c}) hr
    (by rintro _ ⟨t, u, k, p, rfl⟩; exact hDr t u k p)
  obtain ⟨C, hC, h2⟩ := (hR.append hT').isTemplate.exists_forall_isWithin_mul_norm h.isSmoothFamily
    h.isTamed h.isContinuousFamily
  choose C' hC' using hκC
  set B := r⁻¹ + ∑ b, |C' b|
  have hB0 : 0 ≤ B := by positivity
  have hB (x u k p) : ‖𝒟.label x u k p‖ ≤ B := by
    have h3 {x y C : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ C) : |x * y| ≤ C := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hy
    refine (pi_norm_le_iff_of_nonneg hB0).2 fun j => ?_
    rw [h𝒟, Real.norm_eq_abs]
    refine Fin.addCases (fun j => ?_) (fun l => ?_) j
    · rw [Fin.append_left]
      exact (h3 (hsf _ _ u k) ((norm_le_pi_norm _ j).trans
        (hDr x.2 u k p _ (by simpa using hr.le)).1)).trans (le_add_of_nonneg_right (by positivity))
    · rw [Fin.append_right]
      exact (h3 ⟨mul_nonneg (hs _).1 (hf0 _ u k _), mul_le_one₀ (hs _).2 (hf0 _ u k _)
        ((Finset.single_le_sum (fun b _ => hf0 _ u k b) (Finset.mem_univ _)).trans (hf1 _ u k))⟩
          ((hC' _ _ (hs _) _ u _).trans ((le_abs_self _).trans (Finset.single_le_sum
            (f := fun b => |C' b|) (fun b _ => abs_nonneg _) (Finset.mem_univ _))))).trans
              (le_add_of_nonneg_left (by positivity))
  obtain ⟨r₂, hr₂, h3⟩ := exists_pos_mul_lt (sub_pos.2 hε') C
  refine ⟨min r₁ (min r₂ (B + 1)⁻¹), by positivity, fun x u k p c hc => ?_⟩
  by_cases ht : x.2 ∈ Icc (0 : ℝ) 1
  · have hc₁ := mul_le_mul_of_nonneg_left (hc.trans ((min_le_right _ _).trans (min_le_left _ _))) hC
    have hc₂ := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨?_, fun y => ?_⟩
    · have h4 := norm_le_norm_add_norm_sub' c (𝒟.label x u k p)
      have h5 : (B + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using hB0)
      refine .trans ?_ ((le_inv_comm₀ (by positivity) (by positivity)).1
        ((min_le_right _ _).trans (min_le_right _ _)))
      linarith [hB x u k p]
    · have h4 : IsWithin (σ x.2) (J x.2) (C * ‖c - 𝒟.label x u k p‖) y
          (∑ j, c j • Fin.append R R' j y) (∑ j, 𝒟.label x u k p j • Fin.append R R' j y) := by
        intro v
        have h5 := h2 x.2 ht (c - 𝒟.label x u k p) y v
        rw [sub_zero] at h5
        rwa [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm]
      exact isUnit_one_add_of_isWithin (h.isTamed x.2) (by positivity) (by linarith)
        (isWithin_add (h.isTamed x.2) (by positivity) hε h4 (hsmall x.1 x.2 ht u k p y))
  · have h4 : 𝒟.label x u k p = Fin.append (D.label x.2 u k p) 0 := by
      rw [h𝒟]
      exact funext fun j => Fin.addCases (fun j => by simp [hft _ ht])
        (fun j => by simp [a, hft _ ht]) j
    rw [h4] at hc
    exact (h1 _ ⟨x.2, u, k, p, rfl⟩ c (hc.trans (min_le_left _ _))).imp_left fun h =>
      h.trans (inv_anti₀ (by positivity) (min_le_left _ _))

end BareCurves
