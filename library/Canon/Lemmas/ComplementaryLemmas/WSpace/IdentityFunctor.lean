import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

/-!
# The identity functor of W-spaces

A W-space is a continuous functor from the category `W` of finite based CW-spaces to based spaces.
Injective maps `X(B) → X(B)` which are natural in the W-space `X` and in `B` are the identities.

## Main statements

* `ComplementaryLemmas.WSpaceRepresented.pointMap`: the map from `S⁰` given by a point of a based space.
* `ComplementaryLemmas.WSpaceRepresented.eq_of_natural`: natural injective maps `X(B) → X(B)` are the
  identities.
-/

open CategoryTheory PointedTop MatrixGroupSpectrum OnePoint

noncomputable section

namespace ComplementaryLemmas.WSpaceRepresented

attribute [local instance] sphereZero_discrete

/-- The map from `S⁰` to `B` which sends `1` to the point `b`. -/
noncomputable def pointMap {B : PointedTop.{0}} (b : B) : (sphere ℝ).level 0 ⟶ B :=
  ⟨⟨fun s => Option.elim s B.base fun _ => b, continuous_of_discreteTopology⟩, rfl⟩

/-- These maps form a continuous family. -/
theorem continuous_pointMap (B : PointedTop.{0}) :
    Continuous fun p : B × (sphere ℝ).level 0 => (pointMap p.1).1 p.2 :=
  continuous_prod_of_discrete_right.2 fun s => by
    induction s using OnePoint.rec
    · exact continuous_const
    · exact continuous_id

/-- A based map out of `S⁰` is determined by the image of `1`. -/
theorem sphereZero_hom_ext {B : PointedTop.{0}} {f g : (sphere ℝ).level 0 ⟶ B}
    (h : f.1 one = g.1 one) : f = g :=
  Subtype.ext (ContinuousMap.ext fun s => by
    induction s using OnePoint.rec with
    | infty => exact f.2.trans g.2.symm
    | coe x => rwa [Subsingleton.elim x 0])

variable (θ : ∀ (X : WT) (B : FiniteCW.{0}), X.obj B → X.obj B)
  (hX : ∀ {X Y : WT} (f : X ⟶ Y) (B : FiniteCW.{0}) (x : X.obj B),
    θ Y B ((f.hom.app B).1 x) = (f.hom.app B).1 (θ X B x))
  (hB : ∀ (X : WT) {B B' : FiniteCW.{0}} (g : B ⟶ B') (x : X.obj B),
    θ X B' ((X.map g).1 x) = (X.map g).1 (θ X B x))

include hX in
/-- Maps `X(B) → X(B)` which are natural in the W-space `X` are given by self-maps of the spaces
`B`. -/
theorem eq_map_of_natural (X : WT) (B : FiniteCW.{0}) (x : X.obj B) :
    θ X B x = (X.map (ObjectProperty.homMk (θ (representedW B) B (𝟙 B.obj)) : B ⟶ B)).1 x := by
  have h := hX (representedLift B (pointMap x)) B (𝟙 B.obj)
  have h1 : ((representedLift B (pointMap x)).hom.app B).1 (𝟙 B.obj) = x :=
    congrArg (fun k => k.1 x) (X.map_id B)
  rwa [h1] at h

include hX hB in
/-- Injective maps `X(B) → X(B)` which are natural in the W-space `X` and in `B` are the identities.
-/
theorem eq_of_natural (hi : Function.Injective (θ (representedW (sphereW 0)) (sphereW 0)))
    (X : WT) (B : FiniteCW.{0}) (x : X.obj B) : θ X B x = x := by
  have h0 : (θ (representedW (sphereW 0)) (sphereW 0) (𝟙 _)).1 one = one := by
    cases h : (θ (representedW (sphereW 0)) (sphereW 0) (𝟙 _)).1 one using OnePoint.rec with
    | infty =>
      have h1 : θ (representedW (sphereW 0)) (sphereW 0) (𝟙 _) = const _ _ := sphereZero_hom_ext h
      have h2 := eq_map_of_natural θ hX (representedW (sphereW 0)) (sphereW 0) (const _ _)
      rw [h1] at h2
      exact absurd (congrArg (fun f => f.1 one) (hi (h1.trans h2.symm))) (coe_ne_infty _)
    | coe y => exact congrArg _ (Subsingleton.elim _ _)
  have h : θ (representedW B) B (𝟙 B.obj) = 𝟙 B.obj := Subtype.ext (ContinuousMap.ext fun b => by
    have h1 := eq_map_of_natural θ hX (representedW (sphereW 0)) B (pointMap b)
    have h2 := hB (representedW (sphereW 0)) (ObjectProperty.homMk (pointMap b) : sphereW 0 ⟶ B)
      (𝟙 _)
    exact (congrArg (fun f => f.1 one) (h1.symm.trans h2)).trans (congrArg (pointMap b).1 h0))
  rw [eq_map_of_natural θ hX, h]
  exact congrArg (fun k => k.1 x) (X.map_id B)

end ComplementaryLemmas.WSpaceRepresented
