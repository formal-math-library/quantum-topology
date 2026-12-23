import Canon.DerivedGeometry.ClassicalStack

/-!
# Morphisms out of a prestack with an initial point

A morphism of prestacks in groupoids out of one with an initial point is determined, up to a
transformation over algebras, by its value there.

## Main results

* `DerivedGeometry.ClassicalPrestack.nonempty_natTrans_of_isInitial`.
-/

universe u

open CategoryTheory Limits

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- **A map at an initial point extends** to a transformation over algebras. -/
theorem nonempty_natTrans_of_isInitial {e : X.obj} (he : IsInitial e)
    (F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (α : F.obj e ⟶ G.obj e)
    [Y.p.IsHomLift (𝟙 (X.p.obj e)) α] : Nonempty (F ⟶ G) := by
  let f (b : X.obj) : X.p.obj e ⟶ X.p.obj b := X.p.map (he.to b)
  have hF : ∀ b, Y.p.IsHomLift (f b) (F.map (he.to b)) := fun b =>
    (F.isHomLift_iff (f b) (he.to b)).2 (IsHomLift.map X.p _)
  have hG : ∀ b, Y.p.IsHomLift (f b) (α ≫ G.map (he.to b)) := fun b => by
    have : Y.p.IsHomLift (f b) (G.map (he.to b)) :=
      (G.isHomLift_iff (f b) (he.to b)).2 (IsHomLift.map X.p _)
    exact IsHomLift.comp_lift_id_left' Y.p (X.p.obj e) α (f b) (G.map (he.to b))
  have hc : ∀ b, Y.p.IsStronglyCocartesian (f b) (F.map (he.to b)) := fun b =>
    have := hF b
    Y.isStronglyCocartesian_of_isHomLift (f b) (F.map (he.to b))
  let χ (b : X.obj) : F.obj b ⟶ G.obj b :=
    have := hG b
    have := hc b
    Functor.IsCocartesian.map Y.p (f b) (F.map (he.to b)) (α ≫ G.map (he.to b))
  have fac : ∀ b, F.map (he.to b) ≫ χ b = α ≫ G.map (he.to b) := fun b =>
    have := hG b
    have := hc b
    Functor.IsCocartesian.fac Y.p (f b) (F.map (he.to b)) (α ≫ G.map (he.to b))
  have lift : ∀ b, Y.p.IsHomLift (𝟙 (X.p.obj b)) (χ b) := fun b =>
    have := hG b
    have := hc b
    Functor.IsCocartesian.map_isHomLift Y.p (f b) (F.map (he.to b)) (α ≫ G.map (he.to b))
  refine ⟨{ app := χ, naturality := fun a b φ => ?_, isHomLift' := lift }⟩
  have := hc a
  have := lift b
  have := lift a
  have : Y.p.IsHomLift (X.p.map φ) (F.map φ) := (F.isHomLift_iff _ φ).2 (IsHomLift.map X.p φ)
  have : Y.p.IsHomLift (X.p.map φ) (G.map φ) := (G.isHomLift_iff _ φ).2 (IsHomLift.map X.p φ)
  have : Y.p.IsHomLift (X.p.map φ) (F.map φ ≫ χ b) :=
    IsHomLift.comp_lift_id_right' Y.p (X.p.map φ) (F.map φ) (X.p.obj b) (χ b)
  have : Y.p.IsHomLift (X.p.map φ) (χ a ≫ G.map φ) :=
    IsHomLift.comp_lift_id_left' Y.p (X.p.obj a) (χ a) (X.p.map φ) (G.map φ)
  refine Functor.IsStronglyCocartesian.ext Y.p (f a) (F.map (he.to a)) (X.p.map φ) ?_
  rw [← F.map_comp_assoc, he.hom_ext (he.to a ≫ φ) (he.to b), fac, ← Category.assoc, fac,
    Category.assoc, ← G.map_comp, he.hom_ext (he.to a ≫ φ) (he.to b)]

end DerivedGeometry.ClassicalPrestack
