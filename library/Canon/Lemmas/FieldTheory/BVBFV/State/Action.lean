/-
The effective action is a regular functional; the perturbative state is a state.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.FieldTheory.BVBFV.State.ChartBridge
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear

/-!
# The perturbative state of abelian BF theory is a state

The effective action is bilinear and graded symmetric, and its coefficients on boundary fields
are integrals of smooth kernels: the representatives of the residual fields on the boundary, and
the propagator restricted to `∂₂M × ∂₁M`.

## Main results

* `BVBFV.hasDegree_effectiveAction`
* `BVBFV.isRegular_complexAction`
* `BVBFV.isState_perturbativeState`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The boundary integral of a product changes by the sign of the degrees when the factors
change places. -/
theorem boundaryWedgeIntegral_comm {p q : ℕ}
    (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    boundaryWedgeIntegral β α = (-1) ^ (p * q) * boundaryWedgeIntegral α β := by
  rw [boundaryWedgeIntegral, boundaryWedgeIntegral, Manifold.LocalCohomology.wedgeForms_comm]
  by_cases h : p + q = finrank ℝ (EuclideanSpace ℝ (Fin n))
  · rw [Manifold.LocalCohomology.integral_smul_form _ _ _ h,
      Manifold.LocalCohomology.integral_castForm]
  · simp only [Manifold.integral, dif_neg h,
      dif_neg (show ¬ q + p = finrank ℝ (EuclideanSpace ℝ (Fin n)) by omega), mul_zero]

variable (G : GaugeFixing P)

/-- The representative of a class of `H(M, ∂₁M)` on the boundary is smooth. -/
theorem isSmoothForm_pullback_repA (k : ℕ) (x : P.cohomologyA k) :
    Manifold.IsSmoothForm (𝓡 n)
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) :=
  (G.repA k x).1.2.1.pullback P.smooth_incl

/-- The representative of a class of `H(M, ∂₂M)` on the boundary is smooth. -/
theorem isSmoothForm_pullback_repB (k : ℕ) (x : P.cohomologyB k) :
    Manifold.IsSmoothForm (𝓡 n)
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) :=
  (G.repB k x).1.2.1.pullback P.smooth_incl

/-- A field on `∂₂M` vanishes on `∂₁M`. -/
theorem formsOn_bPart_apply {p : ℕ} (β : formsOn P P.bPart p) : ∀ y ∈ P.aPart, β.1 y = 0 :=
  fun y hy => β.2.2 y fun h => h hy

/-- The kernel integral is additive in the field on `∂₂M`. -/
theorem boundaryKernelIntegral_add_left {p q : ℕ} (β β' : formsOn P P.bPart p)
    (α : formsOn P P.aPart q) :
    boundaryKernelIntegral G.propagator (β + β').1 α.1 =
      boundaryKernelIntegral G.propagator β.1 α.1 +
        boundaryKernelIntegral G.propagator β'.1 α.1 := by
  have h := fun b : formsOn P P.bPart p =>
    boundaryKernelIntegral_eq_boundaryPart G.propagator (formsOn_bPart_apply b) α.2.2
  rw [h, h, h, Submodule.coe_add, Manifold.pullback_add]
  exact integral_wedgeForms_add_left _ (β.2.1.pullback contMDiff_fst)
    (β'.2.1.pullback contMDiff_fst) (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms
      G.isPropagator.isSmoothForm_boundaryPart (α.2.1.pullback contMDiff_snd))

/-- The kernel integral is additive in the field on `∂₁M`. -/
theorem boundaryKernelIntegral_add_right {p q : ℕ} (β : formsOn P P.bPart p)
    (α α' : formsOn P P.aPart q) :
    boundaryKernelIntegral G.propagator β.1 (α + α').1 =
      boundaryKernelIntegral G.propagator β.1 α.1 +
        boundaryKernelIntegral G.propagator β.1 α'.1 := by
  have h := fun a : formsOn P P.aPart q =>
    boundaryKernelIntegral_eq_boundaryPart G.propagator (formsOn_bPart_apply β) a.2.2
  have hK := G.isPropagator.isSmoothForm_boundaryPart
  rw [h, h, h, Submodule.coe_add, Manifold.pullback_add,
    show Manifold.wedgeForms (boundaryPart G.propagator)
        (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α.1 +
          Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α'.1) =
      Manifold.wedgeForms (boundaryPart G.propagator)
        (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α.1) +
      Manifold.wedgeForms (boundaryPart G.propagator)
        (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α'.1) from
      funext fun x => Manifold.WedgeAlgebra.wedgeAt_add_right _ _ _]
  exact integral_wedgeForms_add_right _ (β.2.1.pullback contMDiff_fst)
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hK (α.2.1.pullback contMDiff_snd))
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hK (α'.2.1.pullback contMDiff_snd))

/-- The kernel integral is homogeneous in the field on `∂₂M`. -/
theorem boundaryKernelIntegral_smul_left {p q : ℕ} (c : ℝ) (β : formsOn P P.bPart p)
    (α : formsOn P P.aPart q) :
    boundaryKernelIntegral G.propagator (c • β).1 α.1 =
      c * boundaryKernelIntegral G.propagator β.1 α.1 := by
  rw [boundaryKernelIntegral, boundaryKernelIntegral, Submodule.coe_smul, Manifold.pullback_smul]
  exact integral_wedgeForms_smul_left _ _ _ _

/-- The kernel integral is homogeneous in the field on `∂₁M`. -/
theorem boundaryKernelIntegral_smul_right {p q : ℕ} (c : ℝ) (β : formsOn P P.bPart p)
    (α : formsOn P P.aPart q) :
    boundaryKernelIntegral G.propagator β.1 (c • α).1 =
      c * boundaryKernelIntegral G.propagator β.1 α.1 := by
  rw [boundaryKernelIntegral, boundaryKernelIntegral, Submodule.coe_smul, Manifold.pullback_smul,
    Manifold.LocalCohomology.wedgeForms_smul_right]
  exact integral_wedgeForms_smul_right _ _ _ _

/-- The boundary integral against the representative of a class of `H(M, ∂₂M)` is additive in
the class. -/
theorem boundaryWedgeIntegral_repB_add {k q : ℕ} (x x' : P.cohomologyB k)
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hφ : Manifold.IsSmoothForm (𝓡 n) φ) :
    boundaryWedgeIntegral (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k (x + x')).1.1) φ =
      boundaryWedgeIntegral (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) φ +
        boundaryWedgeIntegral (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x').1.1) φ := by
  rw [show (G.repB k (x + x')).1.1 = (G.repB k x).1.1 + (G.repB k x').1.1 from
    congrArg (fun z : P.closedB k => z.1.1) ((G.repB k).map_add x x'), Manifold.pullback_add]
  exact integral_wedgeForms_add_left _ (isSmoothForm_pullback_repB G k x)
    (isSmoothForm_pullback_repB G k x') hφ

/-- The boundary integral against the representative of a class of `H(M, ∂₂M)` is homogeneous
in the class. -/
theorem boundaryWedgeIntegral_repB_smul {k q : ℕ} (c : ℝ) (x : P.cohomologyB k)
    (φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    boundaryWedgeIntegral (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k (c • x)).1.1) φ =
      c * boundaryWedgeIntegral (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) φ := by
  rw [show (G.repB k (c • x)).1.1 = c • (G.repB k x).1.1 from
    congrArg (fun z : P.closedB k => z.1.1) ((G.repB k).map_smul c x), Manifold.pullback_smul]
  exact integral_wedgeForms_smul_left _ _ _ _

/-- The boundary integral against the representative of a class of `H(M, ∂₁M)` is additive in
the class. -/
theorem boundaryWedgeIntegral_repA_add {k q : ℕ} (x x' : P.cohomologyA k)
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hφ : Manifold.IsSmoothForm (𝓡 n) φ) :
    boundaryWedgeIntegral φ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k (x + x')).1.1) =
      boundaryWedgeIntegral φ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) +
        boundaryWedgeIntegral φ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x').1.1) := by
  rw [show (G.repA k (x + x')).1.1 = (G.repA k x).1.1 + (G.repA k x').1.1 from
    congrArg (fun z : P.closedA k => z.1.1) ((G.repA k).map_add x x'), Manifold.pullback_add]
  exact integral_wedgeForms_add_right _ hφ (isSmoothForm_pullback_repA G k x)
    (isSmoothForm_pullback_repA G k x')

/-- The boundary integral against the representative of a class of `H(M, ∂₁M)` is homogeneous
in the class. -/
theorem boundaryWedgeIntegral_repA_smul {k q : ℕ} (c : ℝ) (x : P.cohomologyA k)
    (φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    boundaryWedgeIntegral φ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k (c • x)).1.1) =
      c * boundaryWedgeIntegral φ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) := by
  rw [show (G.repA k (c • x)).1.1 = c • (G.repA k x).1.1 from
    congrArg (fun z : P.closedA k => z.1.1) ((G.repA k).map_smul c x), Manifold.pullback_smul]
  exact integral_wedgeForms_smul_right _ _ _ _

/-- A finite sum over a type with at most one element is additive. -/
theorem finsum_eq_add_of_subsingleton {ι : Type*} [Subsingleton ι] {f g h : ι → ℝ}
    (H : ∀ k, f k = g k + h k) : ∑ᶠ k, f k = ∑ᶠ k, g k + ∑ᶠ k, h k := by
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr H

/-- The coefficient of the ordered action is additive in the first field. -/
theorem orderedAction_add_left (i : (stateFields P).Index) (v v' : (stateFields P).space i)
    (y : (stateFields P).Point) :
    orderedAction G ⟨i, v + v'⟩ y = orderedAction G ⟨i, v⟩ y + orderedAction G ⟨i, v'⟩ y := by
  obtain ⟨j, w⟩ := y
  rcases i with ⟨⟨g⟩⟩ | q | q <;> rcases j with ⟨⟨h⟩⟩ | q' | q' <;>
    simp only [orderedAction, add_zero]
  · refine finsum_eq_add_of_subsingleton fun k => ?_
    rw [← mul_add]
    congr 1
    exact boundaryWedgeIntegral_repB_add G (v.2 k) (v'.2 k) w.2.1
  · refine finsum_eq_add_of_subsingleton fun k => ?_
    rw [← mul_add]
    congr 1
    exact integral_wedgeForms_add_left _ v.2.1 v'.2.1 (isSmoothForm_pullback_repA G _ _)
  · rw [← mul_add]
    congr 1
    exact boundaryKernelIntegral_add_left G v v' w

/-- The coefficient of the ordered action is homogeneous in the first field. -/
theorem orderedAction_smul_left (i : (stateFields P).Index) (c : ℝ)
    (v : (stateFields P).space i) (y : (stateFields P).Point) :
    orderedAction G ⟨i, c • v⟩ y = c * orderedAction G ⟨i, v⟩ y := by
  obtain ⟨j, w⟩ := y
  rcases i with ⟨⟨g⟩⟩ | q | q <;> rcases j with ⟨⟨h⟩⟩ | q' | q' <;>
    simp only [orderedAction, mul_zero]
  · rw [mul_finsum]
    refine finsum_congr fun k => ?_
    rw [mul_left_comm]
    congr 1
    exact boundaryWedgeIntegral_repB_smul G c (v.2 k) w.1
  · rw [mul_finsum]
    refine finsum_congr fun k => ?_
    rw [mul_left_comm]
    congr 1
    exact integral_wedgeForms_smul_left _ c v.1 _
  · rw [mul_left_comm]
    congr 1
    exact boundaryKernelIntegral_smul_left G c v w

/-- The coefficient of the ordered action is additive in the second field. -/
theorem orderedAction_add_right (x : (stateFields P).Point) (j : (stateFields P).Index)
    (w w' : (stateFields P).space j) :
    orderedAction G x ⟨j, w + w'⟩ = orderedAction G x ⟨j, w⟩ + orderedAction G x ⟨j, w'⟩ := by
  obtain ⟨i, v⟩ := x
  rcases i with ⟨⟨g⟩⟩ | q | q <;> rcases j with ⟨⟨h⟩⟩ | q' | q' <;>
    simp only [orderedAction, add_zero]
  · refine finsum_eq_add_of_subsingleton fun k => ?_
    rw [← mul_add]
    congr 1
    exact integral_wedgeForms_add_right _ (isSmoothForm_pullback_repB G _ _) w.2.1 w'.2.1
  · refine finsum_eq_add_of_subsingleton fun k => ?_
    rw [← mul_add]
    congr 1
    exact boundaryWedgeIntegral_repA_add G (w.1 k) (w'.1 k) v.2.1
  · rw [← mul_add]
    congr 1
    exact boundaryKernelIntegral_add_right G v w w'

/-- The coefficient of the ordered action is homogeneous in the second field. -/
theorem orderedAction_smul_right (x : (stateFields P).Point) (j : (stateFields P).Index)
    (c : ℝ) (w : (stateFields P).space j) :
    orderedAction G x ⟨j, c • w⟩ = c * orderedAction G x ⟨j, w⟩ := by
  obtain ⟨i, v⟩ := x
  rcases i with ⟨⟨g⟩⟩ | q | q <;> rcases j with ⟨⟨h⟩⟩ | q' | q' <;>
    simp only [orderedAction, mul_zero]
  · rw [mul_finsum]
    refine finsum_congr fun k => ?_
    rw [mul_left_comm]
    congr 1
    exact integral_wedgeForms_smul_right _ c _ w.1
  · rw [mul_finsum]
    refine finsum_congr fun k => ?_
    rw [mul_left_comm]
    congr 1
    exact boundaryWedgeIntegral_repA_smul G c (w.1 k) v.1
  · rw [mul_left_comm]
    congr 1
    exact boundaryKernelIntegral_smul_right G c v w

/-- The boundary integral of a product vanishes unless the degree is that of the boundary. -/
theorem boundaryWedgeIntegral_eq_zero_of_degree {p q : ℕ}
    (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) (h : p + q ≠ n) :
    boundaryWedgeIntegral β α = 0 := by
  simp [boundaryWedgeIntegral, Manifold.integral, h]

/-- The kernel integral vanishes unless the degrees of the fields add up to that of the
boundary. -/
theorem boundaryKernelIntegral_eq_zero_of_degree {p q : ℕ} (η : P.PairForm n)
    (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) (h : p + q ≠ n) :
    boundaryKernelIntegral η β α = 0 := by
  simp [boundaryKernelIntegral, Manifold.integral, Module.finrank_prod,
    show p + (n + q) ≠ n + n by omega]

/-- The ordered action joins only fields whose degrees add up to zero. -/
theorem orderedAction_eq_zero_of_degree (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 ≠ 0) :
    orderedAction G x y = 0 := by
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  rcases i with ⟨⟨g⟩⟩ | q | q <;> rcases j with ⟨⟨g'⟩⟩ | q' | q' <;> simp only [orderedAction]
  · refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ fun e => h ?_, mul_zero]
    show g + (1 - (q' : ℤ)) = 0
    have hk := k.2
    omega
  · refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ fun e => h ?_, mul_zero]
    show ((n : ℤ) - 1 - q) + g' = 0
    have hk := k.2
    omega
  · rw [boundaryKernelIntegral_eq_zero_of_degree _ _ _ fun e => h ?_, mul_zero]
    show ((n : ℤ) - 1 - q) + (1 - (q' : ℤ)) = 0
    omega

/-- **The effective action has degree zero.** -/
theorem hasDegree_effectiveAction : HasDegree 0 (effectiveAction G) := by
  intro l hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp only [effectiveAction]
  simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hl
  rw [orderedAction_eq_zero_of_degree G x y hl,
    orderedAction_eq_zero_of_degree G y x (by rwa [add_comm]), mul_zero, add_zero]

/-- The effective action vanishes on lists which do not have two entries. -/
theorem effectiveAction_of_length {l : List (stateFields P).Point} (hl : l.length ≠ 2) :
    effectiveAction G l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [effectiveAction]

/-- **The effective action is a formal functional.** -/
theorem effectiveAction_mem : effectiveAction G ∈ formalFunctionals (stateFields P) ℝ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · by_cases h : pre.length + post.length = 1
    · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, _ | ⟨e, post⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at h <;> (try omega) <;>
        simp only [List.nil_append, List.cons_append, effectiveAction] <;>
        rw [orderedAction_add_left, orderedAction_add_right] <;> ring
    · have hl : ∀ z, (pre ++ z :: post).length ≠ 2 := fun z => by
        simp only [List.length_append, List.length_cons]
        omega
      simp only [effectiveAction_of_length G (hl _), add_zero]
  · by_cases h : pre.length + post.length = 1
    · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, _ | ⟨e, post⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at h <;> (try omega) <;>
        simp only [List.nil_append, List.cons_append, effectiveAction, smul_eq_mul] <;>
        rw [orderedAction_smul_left, orderedAction_smul_right] <;> ring
    · have hl : ∀ z, (pre ++ z :: post).length ≠ 2 := fun z => by
        simp only [List.length_append, List.length_cons]
        omega
      simp only [effectiveAction_of_length G (hl _), smul_zero]
  · by_cases h : pre.length + post.length = 0
    · rw [Nat.add_eq_zero_iff, List.length_eq_zero_iff, List.length_eq_zero_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.nil_append, effectiveAction]
      rw [koszulSign_comm ((stateFields P).degree y.1), mul_add, ← mul_assoc, koszulSign_mul_self,
        one_mul, add_comm]
    · have hl : ∀ z z', (pre ++ z :: z' :: post).length ≠ 2 := fun z z' => by
        simp only [List.length_append, List.length_cons]
        omega
      simp only [effectiveAction_of_length G (hl _ _), mul_zero]

/-- The effective action with complex values. -/
def complexAction (G : GaugeFixing P) : List (stateFields P).Point → ℂ :=
  fun l => (effectiveAction G l : ℂ)

/-- A real formal functional is a complex one. -/
theorem ofReal_mem_formalFunctionals {W : GradedSpace} {f : List W.Point → ℝ}
    (hf : f ∈ formalFunctionals W ℝ) :
    (fun l => (f l : ℂ)) ∈ formalFunctionals W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · show (f _ : ℂ) = _
    rw [hf.1, Complex.ofReal_add]
  · show (f _ : ℂ) = _
    rw [hf.2.1, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  · show (f _ : ℂ) = _
    rw [hf.2.2, Complex.ofReal_mul]
    simp [koszulSign]

/-- The complex action is a formal functional. -/
theorem complexAction_mem : complexAction G ∈ formalFunctionals (stateFields P) ℂ :=
  ofReal_mem_formalFunctionals (effectiveAction_mem G)

/-- The complex action has degree zero. -/
theorem hasDegree_complexAction : HasDegree 0 (complexAction G) := fun l hl =>
  (congrArg _ (hasDegree_effectiveAction G l hl)).trans Complex.ofReal_zero

/-- The effective action is even. -/
theorem twist_complexAction (b : ℤ) : twist b (complexAction G) = complexAction G := by
  rw [twist_of_hasDegree (hasDegree_complexAction G) b, koszulSign_zero_right, one_smul]

/-! ### The kernels of the action -/

/-- A real multiple of a kernel function given by a real function. -/
theorem ofReal_mul_mem_kernelFunctions {m : ℕ} {i : Fin m → (boundaryFields P).Index}
    {F : (∀ k, (boundaryFields P).space (i k)) → ℝ}
    (hF : (fun β => (F β : ℂ)) ∈ kernelFunctions i) (c : ℝ) :
    (fun β => ((c * F β : ℝ) : ℂ)) ∈ kernelFunctions i := by
  convert (kernelFunctions i).smul_mem (c : ℂ) hF using 1
  funext β
  simp

/-- The kernel integral with the signs of the two sides of the kernel. -/
theorem boundaryKernelIntegral_eq_sign_mul {p q : ℕ} (b : formsOn P P.bPart p)
    (a : formsOn P P.aPart q) :
    boundaryKernelIntegral G.propagator b.1 a.1 = (-1) ^ (n * p) * ((-1) ^ (n * p) *
      Manifold.integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
        (Manifold.wedgeForms (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst b.1)
          (Manifold.wedgeForms (boundaryPart G.propagator)
            (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd a.1)))) := by
  rw [boundaryKernelIntegral_eq_boundaryPart G.propagator (formsOn_bPart_apply b) a.2.2,
    ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- The ordered action on two boundary fields has a kernel. -/
theorem orderedAction_pair_mem (i : Fin 2 → (boundaryFields P).Index) :
    (fun β : ∀ k, (boundaryFields P).space (i k) =>
      (orderedAction G (boundaryPoint (ResidualFields P) (β 0))
        (boundaryPoint (ResidualFields P) (β 1)) : ℂ)) ∈ kernelFunctions i := by
  obtain ⟨j, j', rfl⟩ : ∃ j j', i = ![j, j'] :=
    ⟨i 0, i 1, funext fun l => by fin_cases l <;> rfl⟩
  rcases j with p | p <;> rcases j' with q | q
  · exact (kernelFunctions _).zero_mem
  · exact (kernelFunctions _).zero_mem
  · refine ofReal_mul_mem_kernelFunctions
      (i := ![(Sum.inr p : (boundaryFields P).Index), Sum.inl q])
      (F := fun β => boundaryKernelIntegral G.propagator (stateFieldForm (Sum.inr p) (β 0))
        (stateFieldForm (Sum.inl q) (β 1))) ?_ _
    have hK := G.isPropagator.isSmoothForm_boundaryPart
    have h := ofReal_mul_mem_kernelFunctions (kernelValue_mem_kernelFunctions
      ![(Sum.inr p : (boundaryFields P).Index), Sum.inl q] (isSmoothKernel_pairKernel hK))
      ((-1) ^ (n * p))
    convert h using 1
    funext β
    refine congrArg _ ?_
    rw [kernelValue_pairKernel hK]
    exact boundaryKernelIntegral_eq_sign_mul G (β 0) (β 1)
  · exact (kernelFunctions _).zero_mem

/-- A finite sum over a subsingleton of kernel functions. -/
theorem ofReal_finsum_mem_kernelFunctions {m : ℕ} {i : Fin m → (boundaryFields P).Index}
    {ι : Type*} [Subsingleton ι] (c : ι → ℝ) (F : ι → (∀ k, (boundaryFields P).space (i k)) → ℝ)
    (hF : ∀ k, (fun β => (F k β : ℂ)) ∈ kernelFunctions i) :
    (fun β => ((∑ᶠ k, c k * F k β : ℝ) : ℂ)) ∈ kernelFunctions i := by
  cases isEmpty_or_nonempty ι
  · simp only [finsum_of_isEmpty, Complex.ofReal_zero]
    exact (kernelFunctions i).zero_mem
  · obtain ⟨k⟩ := ‹Nonempty ι›
    simp only [finsum_eq_single _ k fun l hl => absurd (Subsingleton.elim l k) hl]
    exact ofReal_mul_mem_kernelFunctions (hF k) (c k)

/-- The ordered action on a residual field followed by a boundary field has a kernel. -/
theorem orderedAction_residual_left_mem (x : (GradedSpace.ofDegrees (ResidualFields P)).Point)
    (i : Fin 1 → (boundaryFields P).Index) :
    (fun β : ∀ k, (boundaryFields P).space (i k) =>
      (orderedAction G ⟨Sum.inl x.1, x.2⟩ (boundaryPoint (ResidualFields P) (β 0)) : ℂ))
      ∈ kernelFunctions i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = ![j] := ⟨i 0, funext fun l => by fin_cases l; rfl⟩
  obtain ⟨⟨g⟩, v⟩ := x
  rcases j with q | q
  · refine ofReal_finsum_mem_kernelFunctions _ _ fun k => ?_
    convert kernelValue_mem_kernelFunctions ![(Sum.inl q : (boundaryFields P).Index)]
      (isSmoothKernel_singleKernel (isSmoothForm_pullback_repB G k.1 (v.2 k))) using 1
    funext β
    exact congrArg _ (kernelValue_singleKernel _ β).symm
  · exact (kernelFunctions _).zero_mem

/-- The ordered action on a boundary field followed by a residual field has a kernel. -/
theorem orderedAction_residual_right_mem (x : (GradedSpace.ofDegrees (ResidualFields P)).Point)
    (i : Fin 1 → (boundaryFields P).Index) :
    (fun β : ∀ k, (boundaryFields P).space (i k) =>
      (orderedAction G (boundaryPoint (ResidualFields P) (β 0)) ⟨Sum.inl x.1, x.2⟩ : ℂ))
      ∈ kernelFunctions i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = ![j] := ⟨i 0, funext fun l => by fin_cases l; rfl⟩
  obtain ⟨⟨g⟩, v⟩ := x
  rcases j with q | q
  · exact (kernelFunctions _).zero_mem
  · refine ofReal_finsum_mem_kernelFunctions _ _ fun k => ?_
    convert ofReal_mul_mem_kernelFunctions (kernelValue_mem_kernelFunctions
      ![(Sum.inr q : (boundaryFields P).Index)]
      (isSmoothKernel_singleKernel (isSmoothForm_pullback_repA G k.1 (v.1 k))))
      ((-1) ^ (q * k.1)) using 1
    funext β
    refine congrArg _ ?_
    rw [kernelValue_singleKernel]
    exact boundaryWedgeIntegral_comm _ _

/-- **The effective action has smooth kernels.** -/
theorem hasKernels_complexAction : HasKernels (complexAction G) := by
  intro r m i
  rcases m with _ | _ | _ | m
  · exact mem_kernelFunctions_zero i _
  · rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      simp [boundaryValue, residualList, complexAction, effectiveAction]
    · convert (kernelFunctions i).add_mem (orderedAction_residual_left_mem G x i)
        ((kernelFunctions i).smul_mem (koszulSign ℂ ((stateFields P).degree (Sum.inl x.1))
          ((stateFields P).degree (Sum.inr (i 0))))
          (orderedAction_residual_right_mem G x i)) using 1
      funext β
      simp [boundaryValue, residualList, complexAction, effectiveAction, boundaryPoint,
        koszulSign]
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      rcases r with _ | ⟨z, r⟩ <;>
        simp [boundaryValue, residualList, complexAction, effectiveAction]
  · rcases r with _ | ⟨x, r⟩
    · have hswap := comp_perm_mem_kernelFunctions (i := i) (Equiv.swap (0 : Fin 2) 1)
        (orderedAction_pair_mem G fun k => i (Equiv.swap (0 : Fin 2) 1 k))
      convert (kernelFunctions i).add_mem (orderedAction_pair_mem G i)
        ((kernelFunctions i).smul_mem (koszulSign ℂ ((stateFields P).degree (Sum.inr (i 0)))
          ((stateFields P).degree (Sum.inr (i 1)))) hswap) using 1
      funext β
      simp [boundaryValue, residualList, complexAction, effectiveAction, boundaryPoint,
        koszulSign]
      rfl
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      rcases r with _ | ⟨z, r⟩ <;>
        simp [boundaryValue, residualList, complexAction, effectiveAction]
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    rcases r with _ | ⟨z, _ | ⟨z', r⟩⟩ <;>
      simp [boundaryValue, residualList, complexAction, effectiveAction]

/-- **The effective action is a regular functional.** -/
theorem isRegular_complexAction : IsRegular (complexAction G) :=
  (isRegular_iff _).2 ⟨complexAction_mem G, hasKernels_complexAction G⟩

/-- The exponential in terms of the complex action. -/
theorem actionExponential_eq (ħ : ℝ) :
    actionExponential G ħ = exp ((Complex.I / (ħ : ℂ)) • complexAction G) :=
  exponential_eq_exp _

/-- The perturbative state in terms of the complex action. -/
theorem perturbativeState_eq (ħ : ℝ) (T : GradedBasis (ResidualFields P) → ℂ) :
    perturbativeState G ħ T = fun e => T e • exp ((Complex.I / (ħ : ℂ)) • complexAction G) := by
  rw [← actionExponential_eq]
  rfl

/-- **The perturbative state is a state.** -/
theorem isState_perturbativeState {ħ : ℝ} {T : GradedBasis (ResidualFields P) → ℂ}
    (hT : IsHalfDensity T) : IsState (perturbativeState G ħ T) := by
  refine ⟨fun e e' => ?_, fun e => ?_⟩
  · show T e' • _ = _ • T e • _
    rw [hT e e', smul_assoc]
  · refine IsRegular.isDistributional (f := T e • actionExponential G ħ) ?_
    rw [actionExponential_eq]
    exact ((isRegular_complexAction G).smul _).exp.smul _

end BVBFV
