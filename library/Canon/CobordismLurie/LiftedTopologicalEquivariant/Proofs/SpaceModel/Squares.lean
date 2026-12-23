import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Maps
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The two pullback squares of the space model

The pairs are the pullback of their orbits and the lifted singular complex of the bundle over that
of the base, and the singular complex of the space is the pullback of the singular complexes of the
realisation and of the bundle.

## Main results

* `CobordismLurie.SpaceModel.isPullback_pairs`, `CobordismLurie.SpaceModel.isPullback_total`:
  the two squares.
* `CobordismLurie.SpaceModel.fibration_baseMap`, `CobordismLurie.SpaceModel.kanComplex_orbits`:
  for a Kan complex `F` the orbits are fibred over the base, so form a Kan complex.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra HigherCat HigherBord

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLurie.SpaceModel

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] [TopologicalSpace X] {π : P → X}
  (h : IsPrincipalBundle G π) (F : SSet.{w}) [ModObj (extL.{w} G) F]

section Orbits

include h in
/-- The lifted simplices of the group act freely on those of the bundle. -/
theorem smulApp_extL_injective (c : SimplexCategoryᵒᵖ) (p : (extL.{w} P).obj c) :
    Function.Injective fun g : (extL.{w} G).obj c => smulApp (extL.{w} G) (extL.{w} P) g p :=
  fun _ _ e => congrArg ULift.up
    (CobordismLow.smulApp_extSing_injective h c (ULift.down p) (congrArg ULift.down e))

/-- The orbits of the lifted simplices of the bundle are those of the base. -/
theorem isIso_orbitToBase : IsIso (orbitToBase.{w} h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun c => (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun s => ?_⟩
  · induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q =>
        obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq h (ULift.down p) (ULift.down q)
          fun z => congrArg (fun f : C(ExtSimplex c.unop.len, X) => f z) (congrArg ULift.down e)
        exact Quot.sound ⟨ULift.up g, congrArg ULift.up (ContinuousMap.ext hg)⟩
  · have := CobordismLow.isIso_singOrbitMap h
    obtain ⟨x, hx⟩ := ((isIso_iff_bijective ((CobordismLow.singOrbitMap h).app c)).1
      inferInstance).2 (ULift.down s)
    induction x using Quot.ind with
    | _ p => exact ⟨Quot.mk _ (ULift.up p), congrArg ULift.up hx⟩

/-- **The pairs are the pullback of their orbits and the bundle over the base.** -/
theorem isPullback_pairs :
    IsPullback (fst (extL.{w} P) F) (orbitMk G P F) (projL h) (baseMap h F) := by
  refine IsPullback.of_forall_isPullback_app fun c => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext x
    rfl
  · rintro ⟨p, y⟩ ⟨p', y'⟩ ⟨h₁, h₂⟩
    obtain rfl : p = p' := h₁
    exact Prod.ext rfl
      ((existsUnique_orbitPair (smulApp_extL_injective h) p _ rfl).unique rfl h₂)
  · intro p b hb
    obtain ⟨q, hq⟩ := Quot.exists_rep ((orbitFst (extL.{w} G) (extL.{w} P) F).app c b)
    have := isIso_orbitToBase.{w} h
    have hw : (orbitFst (extL.{w} G) (extL.{w} P) F).app c b = Quot.mk _ p :=
      ((isIso_iff_bijective ((orbitToBase.{w} h).app c)).1 inferInstance).1 hb.symm
    obtain ⟨y, hy, -⟩ := existsUnique_orbitPair (smulApp_extL_injective h) p b hw
    exact ⟨(p, y), rfl, hy.symm⟩

/-- For a Kan complex `F` the orbits of the pairs are fibred over the base. -/
theorem fibration_baseMap [SSet.KanComplex F] : Fibration (baseMap h F) := by
  have := isIso_orbitToBase.{w} h
  have := CobordismLow.fibration_orbitFst (Y := F) (smulApp_extL_injective.{w} h)
  unfold baseMap
  infer_instance

include h in
/-- For a Kan complex `F` the orbits of the pairs form a Kan complex. -/
theorem kanComplex_orbits [SSet.KanComplex F] : SSet.KanComplex (orbits G P F) := by
  have := fibration_baseMap h F
  have := extSing.kanComplex X
  have : SSet.KanComplex (extL.{w} X) := CobordismGeneral.Localisation.kanComplex_ulift.{w} _
  exact isFibrant_of_fibration (baseMap h F)

end Orbits

/-- **The singular complex of the space is the pullback of those of the realisation of the orbits
and the bundle.** -/
theorem isPullback_total :
    IsPullback (totalToBundle h F) (totalToMark h F) (singProj h) (singMark h F) := by
  refine IsPullback.map TopCat.toSSet (IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s => TopCat.ofHom ⟨fun z => ⟨(s.snd z, (s.fst z).down),
      congrArg ULift.down (ConcreteCategory.congr_hom s.condition z)⟩,
      (Continuous.prodMk (by fun_prop) (continuous_uliftDown.comp (by fun_prop))).subtype_mk _⟩)
    (fun s => rfl) (fun s => rfl) fun s m h₁ h₂ => ?_))
  · ext q
    exact q.2
  · ext z : 1
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h₂ z)
      (congrArg ULift.down (ConcreteCategory.congr_hom h₁ z)))

end CobordismLurie.SpaceModel
