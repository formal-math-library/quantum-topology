import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Nonzero étale sheaves

## Main results

* `ComplementaryLemmas.exists_sheaf_id_ne_zero`: a scheme with a geometric point has a nonzero étale sheaf.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace ComplementaryLemmas

/-- A scheme with a geometric point has a nonzero étale sheaf. -/
theorem exists_sheaf_id_ne_zero {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}}
    (s : Spec (.of Ω) ⟶ X) : ∃ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}, 𝟙 F ≠ 0 := by
  let M : AddCommGrpCat.{u} := .of (ULift.{u} ℤ)
  refine ⟨(pointSmallEtale s).skyscraperSheafFunctor.obj M, fun h ↦ ?_⟩
  let V : X.Etale := Etale.mk (𝟙 X)
  let x : (pointSmallEtale s).fiber.obj V := Over.homMk s
  have e : 𝟙 (∏ᶜ fun _ : (pointSmallEtale s).fiber.obj V ↦ M) = 0 :=
    congrArg (fun f ↦ f.hom.app (op V)) h
  have e' : 𝟙 M = 0 := by
    have := congrArg (fun f ↦ Pi.lift (fun _ ↦ 𝟙 M) ≫ f ≫ Pi.π _ x) e
    simpa using this
  exact one_ne_zero (congrArg ULift.down (ConcreteCategory.congr_hom e' (ULift.up 1)))

end ComplementaryLemmas
