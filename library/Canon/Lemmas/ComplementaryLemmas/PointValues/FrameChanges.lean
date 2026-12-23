import Canon.Lemmas.MainEquivalence.Irregular.RegularValues
import Canon.Lemmas.MainEquivalence.Regular.NilpotentDifferential
import Canon.Lemmas.MainEquivalence.Uniformisation.DiscCentre

/-!
# The value of a covector in different frames

The value of a covector of a bundle at a point of the curve depends on a frame of the bundle on the
disc. In another frame it is conjugate to the first one, by the difference of the frames at the
centre of the disc. So it is nilpotent in all frames if it is in one.

## Main results

* `ComplementaryLemmas.exists_coadjointValue_eq_loopForm`: the value as a coadjoint vector.
* `ComplementaryLemmas.loopForm_act_pole`: the value in another frame.
* `ComplementaryLemmas.isNilpotentCoadjoint_of_frame`: nilpotent values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement LaurentSeries
  SatakeTheory.MainEquivalence TensorProduct
open DerivedGeometry.ClassicalPrestack (Covector)
open SatakeTheory.PointFibre (centre)
open scoped LaurentSeries PowerSeries

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section

variable {A : Type u} [CommRing A] [Algebra k A]

theorem pole_smul (a : A) (v : tangentSpace k H A) :
    pole (a • v) = (HahnSeries.C a : A⸨X⸩) • pole v := by
  rw [pole, pole, integral, integral, tangentBaseChange_smul, tangentBaseChange_smul, smul_comm]
  exact congrArg (· • _) (HahnSeries.ofPowerSeries_C a)

theorem pole_add (v w : tangentSpace k H A) : pole (v + w) = pole v + pole w := by
  rw [pole, pole, pole, integral, integral, integral, tangentBaseChange_add, tangentBaseChange_add,
    smul_add]

end

variable [IsAlgClosed k] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E : BunPoint X (hopfGroup k H)}

/-- The value of a covector in a frame is a coadjoint vector. -/
theorem exists_coadjointValue_eq_loopForm (r : DiscFrame ht E)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) :
    ∃ s : E.algebra ⊗[k] Module.Dual k (PointDerivation k H), ∀ v, coadjointValue s v =
      loopForm r ξ (pole (tangentBaseChange (Algebra.ofId k E.algebra) (toTangent v))) := by
  obtain ⟨s, hs⟩ := exists_coadjointValue_eq (T := E.algebra)
    { toFun := fun v => loopForm r ξ
        (pole (tangentBaseChange (Algebra.ofId k E.algebra) (toTangent v)))
      map_add' := fun v w => by
        rw [map_add, tangentBaseChange_add, pole_add, map_add]
      map_smul' := fun a v => by
        rw [map_smul, tangentBaseChange_smul, pole_smul]
        exact (Glueing.loopForm_smul _ _ _ _).trans (Algebra.smul_def a _).symm }
  exact ⟨s, DFunLike.congr_fun hs⟩

/-- **The value of a covector in another frame** is conjugate to the value in the first one. -/
theorem loopForm_act_pole (r : DiscFrame ht E) (c : ArcGroup k H E.algebra)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) (v : tangentSpace k H E.algebra) :
    loopForm (r.act c) ξ (pole v) =
      loopForm r ξ (pole (tangentAdjoint (pointsMap k H (centre E.algebra) c) v)) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ArcGroup k H E.algebra, c₀ = pointsMap k H
      (IsScalarTower.toAlgHom k E.algebra E.algebra⟦X⟧) (pointsMap k H (centre E.algebra) c) :=
    ⟨_, rfl⟩
  have h : pointsMap k H (centre E.algebra) (c₀⁻¹ * c) = 1 := by
    have h₀ : pointsMap k H (centre E.algebra) c₀ = pointsMap k H (centre E.algebra) c := by
      rw [hc₀]
      exact Units.ext (WithConv.ext (AlgHom.ext fun a => PowerSeries.constantCoeff_C _))
    rw [map_mul, map_inv, h₀, inv_mul_cancel]
  obtain ⟨w, hw⟩ := exists_tangentAdjoint_pole h v
  have h₁ : tangentAdjoint (ArcGroup.toLoopGroup k H E.algebra c) (pole v) =
      tangentAdjoint (ArcGroup.toLoopGroup k H E.algebra c₀) (pole v) +
        tangentAdjoint (ArcGroup.toLoopGroup k H E.algebra c₀) (integral w) := by
    rw [← map_add, ← hw, ← tangentAdjoint_mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [loopForm_act, h₁, map_add, loopForm_of_mem_range r ξ ⟨c₀, rfl⟩, add_zero, hc₀,
    tangentAdjoint_pole]

/-- **Nilpotent values** do not depend on the frame. -/
theorem isNilpotentCoadjoint_of_frame [CharZero k] {r r' : DiscFrame ht E}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
    {s s' : E.algebra ⊗[k] Module.Dual k (PointDerivation k H)}
    (hs : ∀ v, coadjointValue s v =
      loopForm r ξ (pole (tangentBaseChange (Algebra.ofId k E.algebra) (toTangent v))))
    (hs' : ∀ v, coadjointValue s' v =
      loopForm r' ξ (pole (tangentBaseChange (Algebra.ofId k E.algebra) (toTangent v))))
    (h : IsNilpotentCoadjoint s) : IsNilpotentCoadjoint s' := by
  obtain ⟨c, rfl⟩ := r'.exists_act_eq r
  obtain ⟨M, hM, hM'⟩ := exists_translate (coadjointValue s) (pointsMap k H (centre E.algebra) c)
  let θ : tangentSpace k H E.algebra →+ E.algebra :=
    AddMonoidHom.mk' (fun v => loopForm r' ξ (pole v)) fun v w => by rw [pole_add, map_add]
  have h₁ : coadjointValue s' = M := LinearMap.ext fun v => by
    have h₂ := hM' θ (AddMonoidHom.id _) (fun v b => ?_) v 1
    · rw [one_smul, one_mul] at h₂
      exact (hs' v).trans h₂
    · refine (loopForm_act_pole r' c ξ _).symm.trans ?_
      rw [pole_smul]
      exact (Glueing.loopForm_smul _ _ _ _).trans (congrArg _ (hs v).symm)
  intro n hn f hf hinv
  rw [h₁, hM f (adjointOnPolynomials_eq_self hinv)]
  exact h n hn f hf hinv

end ComplementaryLemmas
