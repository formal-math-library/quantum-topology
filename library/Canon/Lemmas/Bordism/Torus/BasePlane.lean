import Canon.Lemmas.Bordism.Torus.ProductMiddle

/-!
# Slabs on a product of spheres and a plane

On `B × ℝ²` the functions `(s, τ)`, `s` with all values between the two intervals of the first
direction and `τ` a function of the point of the plane, give 2-morphisms between closed
1-morphisms.  A straight homotopy of such data keeps the path component as long as the values in
the intervals of the second direction stay regular and the part below the last one stays bounded.

## Main definitions

* `HigherBord.Torus.planeFun`: the functions `(s, τ)`.
* `HigherBord.Torus.BetweenPlane`: all values of `s` lie between the two intervals.

## Main results

* `HigherBord.Torus.fits_planeFun`, `HigherBord.Torus.piZero_mk_cell_planeFun_eq`.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {κ : Type} {b : κ → ℕ}

/-- A function and a function of the point of the plane. -/
def planeFun (s : PlaneSpace b → ℝ) (τ : (Fin (1 + 1) → ℝ) → ℝ) (v : PlaneSpace b) :
    Fin (1 + 1) → ℝ :=
  ![s v, τ v.2]

/-- All values on the product of the spheres and the plane lie strictly between the two intervals
of the first direction. -/
def BetweenPlane {q : ℕ} (s : PlaneSpace b → ℝ) (I : Cuts 1 q) : Prop :=
  ∀ v ∈ sphereProd b ×ˢ (univ : Set (Fin (1 + 1) → ℝ)),
    I.right 0 0 < s v ∧ s v < I.left 0 (1 : Fin 2)

variable [Fintype κ]

/-- The functions are smooth. -/
theorem contDiff_planeFun {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    {τ : (Fin (1 + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) : ContDiff ℝ ∞ (planeFun s τ) :=
  contDiff_pi.2 (Fin.forall_fin_two.2 ⟨hs, hτ.comp contDiff_snd⟩)

/-- The second component of the derivative of the functions. -/
theorem fderiv_planeFun_apply {s : PlaneSpace b → ℝ} {v : PlaneSpace b}
    (hs : DifferentiableAt ℝ s v) {τ : (Fin (1 + 1) → ℝ) → ℝ} (hτ : DifferentiableAt ℝ τ v.2)
    (u : PlaneSpace b) : fderiv ℝ (planeFun s τ) v u 1 = fderiv ℝ τ v.2 u.2 := by
  have h := hasFDerivAt_pi.2 (Fin.forall_fin_two.2
    ⟨(show HasFDerivAt (fun x => planeFun s τ x 0) (fderiv ℝ s v) v from hs.hasFDerivAt),
      (show HasFDerivAt (fun x : PlaneSpace b => planeFun s τ x 1)
        ((fderiv ℝ τ v.2).comp (ContinuousLinearMap.snd ℝ _ _)) v from
          hτ.hasFDerivAt.comp v hasFDerivAt_snd)⟩ :
      ∀ i : Fin (1 + 1), HasFDerivAt (fun x => planeFun s τ x i)
        ((![fderiv ℝ s v, (fderiv ℝ τ v.2).comp (ContinuousLinearMap.snd ℝ _ _)] :
          Fin (1 + 1) → PlaneSpace b →L[ℝ] ℝ) i) v)
  rw [show fderiv ℝ (planeFun s τ) v = _ from h.fderiv]
  rfl

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n q : ℕ}

omit [Fintype κ] in
/-- A point over a bounded part of the plane lies over a ball. -/
theorem mem_planeBall {v : PlaneSpace b} (hv : v.1 ∈ sphereProd b) {R : ℝ}
    (hR : sumSq v.2 ≤ R) : v ∈ sphereProd b ×ˢ Metric.closedBall (0 : Fin (1 + 1) → ℝ) √R := by
  refine ⟨hv, ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun k => Real.abs_le_sqrt ((Finset.single_le_sum (f := fun k => v.2 k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans hR)

/-- Regular values in the intervals of the second direction fit. -/
theorem fits_planeFun (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    {τ : (Fin (1 + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) {I : Cuts 1 q} (hI : BetweenPlane s I)
    {R : ℝ} (hR : ∀ x, I.left 1 0 < τ x → τ x < I.right 1 (Fin.last _) → sumSq x ≤ R)
    (hreg : ∀ j x, I.left 1 j ≤ τ x → τ x ≤ I.right 1 j → ∃ u, fderiv ℝ τ x u ≠ 0) :
    N.Fits (planeFun s τ) I := by
  refine ⟨⟨sphereProd b ×ˢ Metric.closedBall (0 : Fin (1 + 1) → ℝ) √R,
    fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩, (isCompact_sphereProd _).prod (isCompact_closedBall _ _),
    fun v hv hv' => mem_planeBall (hN ▸ hv : v ∈ sphereProd b ×ˢ univ).1
      (hR _ (hv' 1).1 (hv' 1).2)⟩, fun i j v hv _ hlo hhi w => ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
  · obtain ⟨h0, h1⟩ := hI v (hN ▸ hv)
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · exact absurd hhi (not_le.2 h0)
    · exact absurd hlo (not_le.2 h1)
  · obtain ⟨u, hu⟩ := hreg j v.2 hlo hhi
    refine ⟨(0, (w 1 / fderiv ℝ τ v.2 u) • u), ?_, fun i' hi' => ?_⟩
    · rw [hN] at hv ⊢
      exact (mem_tangentSpace_sphereProd hv.1).2 fun k =>
        Finset.sum_eq_zero fun _ _ => mul_zero _
    · obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
      rw [fderiv_planeFun_apply (hs.differentiable (by simp) v)
        (hτ.differentiable (by simp) v.2)]
      show fderiv ℝ τ v.2 ((w 1 / fderiv ℝ τ v.2 u) • u) = w 1
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Straight homotopies of slabs on the plane.** -/
theorem piZero_mk_cell_planeFun_eq (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {s s' : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : ContDiff ℝ ∞ s') {τ τ' : (Fin (1 + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ContDiff ℝ ∞ τ') {I I' : Cuts 1 q} (hI : BetweenPlane s I) (hI' : BetweenPlane s' I')
    {R : ℝ} (hR : ∀ p : Icc (0 : ℝ) 1, ∀ x,
      (1 - p.1) * I.left 1 0 + p.1 * I'.left 1 0 < (1 - p.1) * τ x + p.1 * τ' x →
        (1 - p.1) * τ x + p.1 * τ' x <
          (1 - p.1) * I.right 1 (Fin.last _) + p.1 * I'.right 1 (Fin.last _) → sumSq x ≤ R)
    (hreg : ∀ p : Icc (0 : ℝ) 1, ∀ j x,
      (1 - p.1) * I.left 1 j + p.1 * I'.left 1 j ≤ (1 - p.1) * τ x + p.1 * τ' x →
        (1 - p.1) * τ x + p.1 * τ' x ≤ (1 - p.1) * I.right 1 j + p.1 * I'.right 1 j →
          ∃ u, fderiv ℝ (fun y => (1 - p.1) * τ y + p.1 * τ' y) x u ≠ 0)
    (h : N.Fits (planeFun s τ) I) (h' : N.Fits (planeFun s' τ') I') :
    SSet.π₀.mk (N.cell (planeFun s τ) (contDiff_planeFun hs hτ) I h) =
      SSet.π₀.mk (N.cell (planeFun s' τ') (contDiff_planeFun hs' hτ') I' h') := by
  let f : PlaneSpace b × ℝ → Fin (1 + 1) → ℝ := fun z =>
    planeFun (fun v => (1 - z.2) * s v + z.2 * s' v) (fun y => (1 - z.2) * τ y + z.2 * τ' y) z.1
  have hf : ContDiff ℝ ∞ f := contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨((contDiff_const.sub contDiff_snd).mul (hs.comp contDiff_fst)).add
      (contDiff_snd.mul (hs'.comp contDiff_fst)),
    ((contDiff_const.sub contDiff_snd).mul (hτ.comp (contDiff_snd.comp contDiff_fst))).add
      (contDiff_snd.mul (hτ'.comp (contDiff_snd.comp contDiff_fst)))⟩)
  have hb : ∀ p : Icc (0 : ℝ) 1,
      BetweenPlane (fun v => (1 - p.1) * s v + p.1 * s' v) (Cuts.lerp I I' p) := fun p v hv =>
    ⟨lerp_lt_lerp p.2.1 p.2.2 (hI v hv).1 (hI' v hv).1,
      lerp_lt_lerp p.2.1 p.2.2 (hI v hv).2 (hI' v hv).2⟩
  have hfh : N.FitsHomotopy f I I' := by
    refine ⟨⟨sphereProd b ×ˢ Metric.closedBall (0 : Fin (1 + 1) → ℝ) √R,
      fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩,
      (isCompact_sphereProd _).prod (isCompact_closedBall _ _), fun p v hv hv' =>
        mem_planeBall (hN ▸ hv : v ∈ sphereProd b ×ˢ univ).1 (hR p _ (hv' 1).1 (hv' 1).2)⟩,
      fun p => (fits_planeFun N hN ((contDiff_const.mul hs).add (contDiff_const.mul hs'))
        ((contDiff_const.mul hτ).add (contDiff_const.mul hτ')) (hb p)
        (fun x hl hr => hR p x hl hr) fun j x hl hr => hreg p j x hl hr).2⟩
  have h2 := N.piZero_mk_cell_eq_of_homotopy hf hfh
  have e₀ : (fun v => f (v, 0)) = planeFun s τ := by funext v; simp [f, planeFun]
  have e₁ : (fun v => f (v, 1)) = planeFun s' τ' := by funext v; simp [f, planeFun]
  rwa [N.cell_congr _ h e₀ rfl, N.cell_congr _ h' e₁ rfl] at h2

end HigherBord.Torus
