import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

/-!
# Natural bijections of the values of W-spaces

A map `X(B) → X(B)` that is natural in the W-space `X` and in the space `B` is the identity if it is
injective: the points of `X(B)` are the maps `W(B, -) → X`, and `W(S⁰, B)` is `B`.

## Main results

* `ComplementaryLemmas.WSpaceRepresented.eq_self_of_natural`
-/

open CategoryTheory PointedTop MatrixGroupSpectrum

noncomputable section

namespace ComplementaryLemmas.WSpaceRepresented

/-- Every point of `X ∧ ∗₊` is `x ∧ ∗` for its image `x` in `X`. -/
theorem mk_unsmash {X : Type} [TopologicalSpace X] (x₀ : X)
    (z : SmashProduct x₀ (Sum.inr PUnit.unit : PUnit.{1} ⊕ PUnit.{1})) :
    SmashProduct.mk x₀ (Sum.inr PUnit.unit : PUnit.{1} ⊕ PUnit.{1}) (unsmash x₀ z)
      (Sum.inl PUnit.unit) = z := by
  revert z
  refine Quot.ind fun z => ?_
  rcases z with ⟨x, l | l⟩
  · rfl
  · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩

/-- The map `X ∧ ∗₊ → X` is natural. -/
theorem unsmash_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : X → Y) (hf : f x₀ = y₀)
    (z : SmashProduct x₀ (Sum.inr PUnit.unit : PUnit.{1} ⊕ PUnit.{1})) :
    unsmash y₀ (SmashProduct.map f id hf rfl z) = f (unsmash x₀ z) := by
  revert z
  refine Quot.ind fun z => ?_
  rcases z with ⟨x, l | l⟩
  · rfl
  · exact hf.symm

/-- A natural injective map of the values of all W-spaces is the identity. -/
theorem eq_self_of_natural (c : ∀ (X : WT) (B : FiniteCW.{0}), X.obj B → X.obj B)
    (happ : ∀ {X Y : WT} (g : X ⟶ Y) (B : FiniteCW.{0}) (x : X.obj B),
      c Y B ((g.hom.app B).1 x) = (g.hom.app B).1 (c X B x))
    (hmap : ∀ (X : WT) {B B' : FiniteCW.{0}} (h : B ⟶ B') (x : X.obj B),
      c X B' ((X.map h).1 x) = (X.map h).1 (c X B x))
    (hinj : ∀ X B, Function.Injective (c X B)) (X : WT) (B : FiniteCW.{0}) (x : X.obj B) :
    c X B x = x := by
  have := sphereZero_discrete
  have : DiscreteTopology (sphereW 0).obj := sphereZero_discrete
  let φ (B : FiniteCW.{0}) : B.obj ⟶ B.obj := c (representedW B) B (𝟙 B.obj)
  have hφ (X : WT) (B : FiniteCW.{0}) (x : X.obj B) :
      c X B x = (X.map (ObjectProperty.homMk (φ B))).1 x := by
    let y : (sphere ℝ).level 0 ⟶ X.obj B :=
      ⟨⟨fun s => Option.elim s (X.obj B).base fun _ => x, continuous_of_discreteTopology⟩, rfl⟩
    have h := happ (representedLift B y) B (𝟙 B.obj)
    rw [representedLift_app, show (ObjectProperty.homMk (𝟙 B.obj) : B ⟶ B) = 𝟙 B from rfl,
      X.map_id] at h
    exact h
  have hcomp {A B : FiniteCW.{0}} (f : A.obj ⟶ B.obj) : f ≫ φ B = φ A ≫ f :=
    (hφ (representedW A) B f).symm.trans
      (hmap (representedW A) (ObjectProperty.homMk f) (𝟙 A.obj))
  have h1 : (φ (sphereW 0)).1 one = one := by
    by_contra h
    have h0 : φ (sphereW 0) = const _ _ := by
      refine Subtype.ext (ContinuousMap.ext fun s => ?_)
      induction s using OnePoint.rec with
      | infty => exact (φ (sphereW 0)).2
      | coe s =>
        obtain rfl : s = 0 := Subsingleton.elim _ _
        generalize hz : (φ (sphereW 0)).1 one = z at h
        refine hz.trans ?_
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z => exact absurd (congrArg OnePoint.some (Subsingleton.elim z 0)) h
    have h2 : c (representedW (sphereW 0)) (sphereW 0) (const _ _) =
        c (representedW (sphereW 0)) (sphereW 0) (𝟙 _) :=
      (hφ (representedW (sphereW 0)) (sphereW 0) (const _ _)).trans
        ((Subtype.ext (ContinuousMap.ext fun _ => (φ (sphereW 0)).2) :
          const _ _ ≫ φ (sphereW 0) = const _ _).trans h0.symm)
    exact OnePoint.infty_ne_coe _ (congrArg (fun k : (sphereW 0).obj ⟶ (sphereW 0).obj => k.1 one)
      (hinj _ _ h2))
  have h2 : φ B = 𝟙 B.obj := by
    refine Subtype.ext (ContinuousMap.ext fun b => ?_)
    let y : (sphereW 0).obj ⟶ B.obj :=
      ⟨⟨fun s => Option.elim s B.obj.base fun _ => b, continuous_of_discreteTopology⟩, rfl⟩
    exact (congrArg (fun k => k.1 one) (hcomp y)).trans (congrArg y.1 h1)
  rw [hφ, h2, show (ObjectProperty.homMk (𝟙 B.obj) : B ⟶ B) = 𝟙 B from rfl, X.map_id]
  rfl

end ComplementaryLemmas.WSpaceRepresented
