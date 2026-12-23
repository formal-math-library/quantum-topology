/-
The tensor product of a weighted algebra with an exterior algebra, for the same coordinates.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.FadingRetract
import Canon.Lemmas.FieldTheory.WeightedAlgebra.AdjoinGhosts
import Canon.Lemmas.FieldTheory.WeightedAlgebra.AdjoinMaps

/-!
# Doubling a weighted algebra

The graded tensor product of a weighted algebra with the exterior algebra on a generator `θ` of
degree one and a generator `ξ` of degree minus one is a weighted algebra for the same coordinates
too: `θ` need not belong to a coordinate.

## Main definitions

* `BVTheory.WeightedAlgebra.forgetLast`: a weighted algebra without its last coordinate.
* `BVTheory.WeightedAlgebra.double`: the tensor product.
* `BVTheory.WeightedAlgebra.TranslationGhosts.double`: its translation ghosts.
* `BVTheory.LInfinityTheory.FadingCycles.double`: its fading cycles.
-/

open scoped ContDiff
open FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory.WeightedAlgebra

variable {n k : ℕ}

/-- The algebra without the element of degree one for the last coordinate. -/
abbrev forgetLast (B : WeightedAlgebra (n + 1)) : WeightedAlgebra n where
  __ := B
  gen i := B.gen i.castSucc
  degree_gen i := B.degree_gen i.castSucc
  weight_gen i := B.weight_gen i.castSucc
  exists_contraction x hx := by
    obtain ⟨K, hK⟩ := B.exists_contraction (Fin.snoc (α := fun _ => ℝ) x 0) fun h =>
      hx (funext fun i => by simpa using congrFun h i.castSucc)
    exact ⟨K, fun v a => by simpa [Fin.sum_univ_castSucc] using hK v a⟩

/-- The translation ghosts of the old coordinates. -/
def TranslationGhosts.forgetLast {B : WeightedAlgebra (n + 2)} (G : B.TranslationGhosts) :
    B.forgetLast.TranslationGhosts where
  ghost i := G.ghost i.castSucc
  der i := G.der i.castSucc
  degree_ghost i := G.degree_ghost i.castSucc
  weight_ghost i := G.weight_ghost i.castSucc
  degree_der i := G.degree_der i.castSucc
  weight_der i := G.weight_der i.castSucc
  der_mul i := G.der_mul i.castSucc
  der_ghost i j := G.der_ghost i.castSucc j.castSucc
  der_der i j := G.der_der i.castSucc j.castSucc
  ghost_add_der i j a := by simpa using G.ghost_add_der i.castSucc j.castSucc a

/-- **Fields that do not depend on the last coordinate** have the brackets of the theory without
this coordinate. -/
theorem bracket_substArray_some {B : WeightedAlgebra (n + 2)} {s : Kernel B.forgetLast.fields k}
    (hs : ContDiff ℝ ∞ s) (x : Rn (n + 2)) (a : Fin B.size) :
    B.bracket k (substArray (E' := B.fields) (projection _) some k s) x a =
      B.forgetLast.bracket k s (projection _ x) a := by
  have hr {k} (t : Kernel B.forgetLast.fields k) (y : Fin k → Rn (n + 2)) (α : Fin k → Fin B.size) :
      substArray (E' := B.fields) (projection _) some k t y α = t (projection _ ∘ y) α :=
    dif_pos fun _ => rfl
  have h0 (t : Kernel B.forgetLast.fields k) (i : Fin k) (y β) :
      slotDeriv (E := B.forgetLast.fields) i 0 t y β = 0 := by
    rw [slotDeriv, Pi.single_zero, map_zero]
    rfl
  have hv : projection (n + 1) (firstVector (n + 1)) = firstVector n := projection_single_castSucc 0
  rcases k with _ | _ | _ | k
  · rfl
  · simp only [bracket, Fin.sum_univ_castSucc (n := n + 1), slotDeriv_substArray hs,
      projection_single_castSucc, projection_single_last, hr, h0]
    simp [Function.comp_def]
    rfl
  · simp only [bracket, slotDeriv_substArray hs, hv, hr]
    rfl
  · rfl

/-- **The tensor product** of a weighted algebra with the exterior algebra on `θ` and `ξ`, for the
same coordinates. -/
abbrev double (A : WeightedAlgebra n) : WeightedAlgebra n := A.adjoin.forgetLast

/-- The translation ghosts of the tensor product. -/
def TranslationGhosts.double {A : WeightedAlgebra (n + 1)} (G : A.TranslationGhosts) :
    A.double.TranslationGhosts :=
  G.adjoin.forgetLast

variable (A : WeightedAlgebra (n + 1))

/-- The component in the old algebra of a field with values in the tensor product. -/
theorem isStrictMap_of_double : IsStrictMap A.double.theory A.theory
    (ContinuousLinearMap.id ℝ (Rn (n + 1))) A.adjoinLetter where
  proj_eq _ := rfl
  proj_eq' _ := rfl
  contMDiff := contMDiff_id
  degree_eq := A.isStrictMap_inclusion.degree_eq
  bracket_substArray k s hs x a := by
    have hs' := isSmoothKernel_iff_contDiff.1 hs
    have h := bracket_substArray_inclusion (contDiff_substArray hs' (projection (n + 1)) some) x a
    rw [substArray_substArray] at h
    have e : projection (n + 1) ∘ inclusion (n + 1) = id := funext projection_inclusion
    refine Eq.trans ?_ (h.trans ?_)
    · rw [e]
      simp
    · refine congrArg _ (funext fun b => ?_)
      rw [bracket_substArray_some hs', projection_inclusion]
      rfl

/-- Fields with values in the old algebra as fields with values in the tensor product. -/
theorem isStrictMap_double : IsStrictMap A.theory A.double.theory
    (ContinuousLinearMap.id ℝ (Rn (n + 1))) A.forgetLetter where
  proj_eq _ := rfl
  proj_eq' _ := rfl
  contMDiff := contMDiff_id
  degree_eq := A.isStrictMap_projection.degree_eq
  bracket_substArray k s hs x b := by
    have hs' := isSmoothKernel_iff_contDiff.1 hs
    have h := bracket_substArray_some (B := A.adjoin)
      (contDiff_substArray (E' := A.double.fields) hs' (ContinuousLinearMap.id ℝ _) A.forgetLetter)
      (inclusion _ x) b
    rw [substArray_substArray, projection_inclusion] at h
    refine h.symm.trans (Eq.trans ?_
      ((bracket_substArray_projection hs' (inclusion _ x) b).trans ?_))
    · simp
    · rw [projection_inclusion]
      rfl

/-- **The fading cycles** of the theory of the tensor product. -/
def _root_.BVTheory.LInfinityTheory.FadingCycles.double {A : WeightedAlgebra (n + 1)}
    (c : A.theory.FadingCycles) : A.double.theory.FadingCycles :=
  c.ofRetract A.isStrictMap_double A.isStrictMap_of_double (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => rfl) fun a => A.forgetLetter_apply a 0

end BVTheory.WeightedAlgebra
