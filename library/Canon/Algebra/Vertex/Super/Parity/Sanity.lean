import Canon.Algebra.Vertex.Super.Parity
import Canon.Algebra.Vertex.Super
import Canon.Algebra.Vertex.Super.Enveloping.Sanity

/-!
# Tests for the parity of the enveloping algebra
-/

noncomputable section

namespace SuperParitySanity

open DirectSum LieSuperalgebra LieSuperalgebra.UniversalEnvelopingAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [Decomposition 𝓛]

/-- A homogeneous generator has its own parity in `U(g)`. -/
theorem ι_mem_grading (g : LieSuperalgebra 𝓛) {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) :
    ι g x ∈ grading g i :=
  Submodule.subset_span ⟨1, fun _ => i, fun _ => x, fun _ => hx, by simp, by simp⟩

/-- The value on a homogeneous generator is that generator in the summand of its parity. -/
theorem decomposeAlgHom_ι_of (g : LieSuperalgebra 𝓛) {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) :
    decomposeAlgHom g (ι g x) =
      DirectSum.of (fun i => grading g i) i ⟨ι g x, ι_mem_grading g hx⟩ := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  change TensorAlgebra.lift k _ (TensorAlgebra.ι k x) = _
  rw [TensorAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝓛 hx,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

/-- The component of a generator in its own parity is the generator itself. -/
theorem decomposeAlgHom_ι (g : LieSuperalgebra 𝓛) {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) :
    (decomposeAlgHom g (ι g x) i : g.UniversalEnvelopingAlgebra) = ι g x := by
  rw [decomposeAlgHom_ι_of g hx, DirectSum.of_eq_same]

/-- The two components add up to the element. -/
theorem coeAlgHom_decomposeAlgHom (g : LieSuperalgebra 𝓛) (u : g.UniversalEnvelopingAlgebra) :
    DirectSum.coeAlgHom (grading g) (decomposeAlgHom g u) = u := by
  suffices h : (DirectSum.coeAlgHom (grading g)).comp (decomposeAlgHom g) = AlgHom.id k _ from
    DFunLike.congr_fun h u
  refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun x => ?_))
  induction x using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  | homogeneous x =>
    change DirectSum.coeAlgHom (grading g) (decomposeAlgHom g (ι g _)) = ι g _
    rw [decomposeAlgHom_ι_of g x.2, DirectSum.coeAlgHom_of]

/-- On an element of parity `i` the map returns that element in the summand `i`: it undoes the
sum map, so the two parts meet in zero. -/
theorem decomposeAlgHom_of_mem (g : LieSuperalgebra 𝓛) {i : ZMod 2}
    {u : g.UniversalEnvelopingAlgebra} (hu : u ∈ grading g i) :
    decomposeAlgHom g u = DirectSum.of (fun i => grading g i) i ⟨u, hu⟩ :=
  DirectSum.decompose_of_mem _ hu

/-- `U(g)` is the direct sum of its two parts. -/
theorem isInternal_grading (g : LieSuperalgebra 𝓛) : DirectSum.IsInternal (grading g) :=
  DirectSum.Decomposition.isInternal _

open SuperEnvelopingSanity in
/-- On the odd Heisenberg algebra the generator `v` is purely odd and not even, and its square
`v² = c ≠ 0` is purely even. -/
theorem decomposeAlgHom_oddHeisenberg :
    (decomposeAlgHom oddHeisenberg (ι oddHeisenberg (0, 1)) 1 :
        oddHeisenberg.UniversalEnvelopingAlgebra) = ι oddHeisenberg (0, 1) ∧
      decomposeAlgHom oddHeisenberg (ι oddHeisenberg (0, 1)) 0 = 0 ∧
      ι oddHeisenberg (0, 1) ∉ grading oddHeisenberg 0 ∧
      (decomposeAlgHom oddHeisenberg (ι oddHeisenberg (0, 1) * ι oddHeisenberg (0, 1)) 0 :
        oddHeisenberg.UniversalEnvelopingAlgebra) = ι oddHeisenberg (1, 0) ∧
      decomposeAlgHom oddHeisenberg (ι oddHeisenberg (0, 1) * ι oddHeisenberg (0, 1)) 1 = 0 := by
  have hv := decomposeAlgHom_ι_of oddHeisenberg
    (i := 1) (x := ((0 : ℚ), (1 : ℚ))) (mem_lineParts_one.2 rfl)
  have hc := decomposeAlgHom_ι_of oddHeisenberg
    (i := 0) (x := ((1 : ℚ), (0 : ℚ))) (mem_lineParts_zero.2 rfl)
  have h01 : (0 : ZMod 2) ≠ 1 := zero_ne_one
  refine ⟨?_, ?_, fun h => ?_, ?_, ?_⟩
  · rw [hv, DirectSum.of_eq_same]
  · rw [hv, DirectSum.of_eq_of_ne _ _ _ h01]
  · have h' := decomposeAlgHom_of_mem oddHeisenberg h
    rw [hv] at h'
    have h1 := congrArg (fun d => (d 1 : oddHeisenberg.UniversalEnvelopingAlgebra)) h'
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ h01.symm,
      ZeroMemClass.coe_zero] at h1
    exact one_ne_zero (congrArg Prod.snd
      (ι_injective_oddHeisenberg (h1.trans (map_zero (ι oddHeisenberg)).symm)))
  · rw [odd_generator_sq.1, hc, DirectSum.of_eq_same]
  · rw [odd_generator_sq.1, hc, DirectSum.of_eq_of_ne _ _ _ h01.symm]

/-- In `U(g)` the product of an element of parity `i` and one of parity `j` has parity `i + j`. -/
theorem mul_mem_grading (g : LieSuperalgebra 𝓛) {i j : ZMod 2}
    {u v : g.UniversalEnvelopingAlgebra} (hu : u ∈ grading g i) (hv : v ∈ grading g j) :
    u * v ∈ grading g (i + j) :=
  SetLike.mul_mem_graded hu hv

end SuperParitySanity

end
