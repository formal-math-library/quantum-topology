/-
The periodicity modules and the rows of the marked spheres in the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowRelabel
import Canon.QuantumGroup.UnrolledSimple

/-!
# The rows of the marked spheres in the two parts of the library

The module `σ^k` corresponds to the periodicity module of index `k`. Read upwards, the sphere of
degree `k` of this library carries a downward `V₀`, for `k ≠ 0` an upward `σ^k`, and an upward
`V₀`; as the dual of `σ^{-k}` is `σ^k`, the line of these ends is isomorphic to that of the
grading sphere of degree `-k`.

## Main definitions

* `CGP.SphereAdaptor.imageEnds`: the ends through the marked points, read in the other part of the library.

## Main results

* `CGP.Bridge.nonempty_toOtherObj_sigmaModule`: the periodicity modules correspond.
* `CGP.SphereAdaptor.nonempty_endsObject_iso`: the two lines are isomorphic.
* `CGP.SphereAdaptor.weightDegree_imageEnds_unique`: their colours have one degree each.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2

namespace CGP

variable {r : ℕ} [r.AtLeastTwo]

namespace Bridge

/-- The module `σ^k` corresponds to the periodicity module of index `k`. -/
theorem nonempty_toOtherObj_sigmaModule (k : ℤ) :
    Nonempty (toOtherObj (sigmaModule r k) ≅
      (Canon.UnrolledWeightModule.periodicity r).obj ⟨k⟩) := by
  set n : ℤ := if Even r then k else 2 * k
  have h : restrictedAction (oneDimModule r n) =
      (Algebra.ofId ℂ (Module.End ℂ (Fin 1 → ℂ))).comp
        (Canon.UnrolledQuantumGroup.lineCharacter r n) := by
    ext1 <;> simp only [restrictedAction, Canon.UnrolledQuantumGroup.lineCharacter,
      AlgHom.comp_apply, Canon.UnrolledQuantumGroup.lift_E, Canon.UnrolledQuantumGroup.lift_F,
      Canon.UnrolledQuantumGroup.lift_H, Canon.UnrolledQuantumGroup.lift_K,
      Canon.UnrolledQuantumGroup.lift_Kinv] <;>
    refine LinearMap.ext fun x => funext fun i => ?_ <;>
    fin_cases i <;>
    simp [hwMatrixRep, hwE, hwF, hwH, hwK, hwKinv, Matrix.mulVec, dotProduct,
      Algebra.ofId_apply, UnrolledSl2.lift_E, UnrolledSl2.lift_F, UnrolledSl2.lift_H,
      UnrolledSl2.lift_K, UnrolledSl2.lift_Kinv] <;>
    first
      | ring1
      | exact Or.inl rfl
  refine ⟨ObjectProperty.isoMk _ <| Canon.FinDimModule.isoMk
    (LinearEquiv.funUnique (Fin 1) ℂ ℂ).toFGModuleCatIso fun u => ?_⟩
  refine LinearMap.ext fun (x : Fin 1 → ℂ) => ?_
  show restrictedAction (oneDimModule r n) u x default =
    (Algebra.ofId ℂ (Module.End ℂ ℂ) (Canon.UnrolledQuantumGroup.lineCharacter r n u)) (x default)
  rw [h]
  rfl

end Bridge

namespace SphereAdaptor

open Canon (TangleEnd UnrolledWeightModule endObject endsObject)
open Canon.UnrolledWeightModule (gradingEnds highestWeightModule periodicity lineModule)

variable (r) in
/-- The ends through the marked points of the sphere of degree `k`, read in the other part of the library. -/
def imageEnds (k : ℤ) : List (TangleEnd (UnrolledWeightModule r)) :=
  if k = 0 then [(highestWeightModule r 0, false), (highestWeightModule r 0, true)]
  else [(highestWeightModule r 0, false), (Bridge.toOtherObj (sigmaModule r k), true),
    (highestWeightModule r 0, true)]

lemma gradingEnds_eq (n : ℤ) : gradingEnds r n =
    if n = 0 then [(highestWeightModule r 0, false), (highestWeightModule r 0, true)]
    else [(highestWeightModule r 0, false), ((periodicity r).obj ⟨n⟩, false),
      (highestWeightModule r 0, true)] := by
  unfold gradingEnds Canon.DecoratedSurface.gradingSlots
  split_ifs <;> rfl

/-- The line of the ends of the sphere of degree `k` is that of the grading sphere of degree
`-k`, up to isomorphism. -/
theorem nonempty_endsObject_iso (k : ℤ) :
    Nonempty (endsObject id (imageEnds r k) ≅ endsObject id (gradingEnds r (-k))) := by
  rw [imageEnds, gradingEnds_eq]
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos (neg_eq_zero.2 hk)]
    exact ⟨Iso.refl _⟩
  rw [if_neg hk, if_neg (fun h => hk (neg_eq_zero.1 h))]
  obtain ⟨s⟩ := Bridge.nonempty_toOtherObj_sigmaModule (r := r) k
  obtain ⟨d⟩ := Canon.UnrolledWeightModule.nonempty_lineModule_rightDual (r := r)
    (if Even r then -k else 2 * -k)
  have e : Bridge.toOtherObj (sigmaModule r k) ≅
      ((lineModule r (if Even r then -k else 2 * -k))ᘁ : UnrolledWeightModule r) :=
    s ≪≫ eqToIso (congrArg (lineModule r) (by split_ifs <;> ring)) ≪≫ d.symm
  exact ⟨whiskerLeftIso (endObject id ((highestWeightModule r 0, false) :
    TangleEnd (UnrolledWeightModule r))) (whiskerRightIso e _)⟩

/-- A colour of these ends has one degree only. -/
theorem weightDegree_imageEnds_unique {k : ℤ} {a : TangleEnd (UnrolledWeightModule r)}
    (ha : a ∈ imageEnds r k) {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : Canon.UnrolledWeightModule.weightDegree g a.1)
    (h' : Canon.UnrolledWeightModule.weightDegree g' a.1) : g = g' := by
  have hV : ∀ g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      Canon.UnrolledWeightModule.weightDegree g (highestWeightModule r 0) →
        Canon.UnrolledWeightModule.weightDegree g' (highestWeightModule r 0) → g = g' :=
    fun _ _ h h' => (Canon.UnrolledWeightModule.weightDegree_highestWeightModule_iff.1 h).trans
      (Canon.UnrolledWeightModule.weightDegree_highestWeightModule_iff.1 h').symm
  unfold imageEnds at ha
  split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  · rcases ha with rfl | rfl <;> exact hV _ _ h h'
  rcases ha with rfl | rfl | rfl
  · exact hV _ _ h h'
  · by_contra hne
    have h0 : 𝟙 (Bridge.toOtherObj (sigmaModule r k)) = 0 :=
      Canon.UnrolledWeightModule.id_eq_zero_of_weightDegree h h' hne
    have h1 := congrArg (fun f => Canon.UnrolledWeightModule.linearMap f (fun _ : Fin 1 => (1 : ℂ)))
      h0
    exact one_ne_zero (α := ℂ) (congrFun h1 0)
  · exact hV _ _ h h'

end SphereAdaptor

end CGP

end
