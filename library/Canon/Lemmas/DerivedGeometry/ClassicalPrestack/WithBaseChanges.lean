/-
The points with base changes are the largest prestack in a category of points.
-/
import Canon.DerivedGeometry.PointsWithBaseChange

/-!
# The points with base changes as the largest prestack

A moduli problem gives a category of points over algebras.  Its points with base changes form a
prestack in groupoids, and every prestack of points that contains the target of each map out of one
of its points lies in it.

## Main result

* `DerivedGeometry.ClassicalPrestack.existsUnique_comp_withBaseChanges`: the inclusion of such a
  prestack factors in exactly one way through the points with base changes.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The points of a full subcategory that is a prestack in groupoids and contains the target of
each map out of one of its points have base changes. -/
theorem hasBaseChanges_obj {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {p : C ⥤ CommAlgCat.{u} k} {G : D ⥤ C} [G.Full] [G.Faithful]
    (hl : ∀ (a : D) {S : CommAlgCat.{u} k} (f : (G ⋙ p).obj a ⟶ S),
      ∃ (b : D) (φ : a ⟶ b), (G ⋙ p).IsHomLift f φ)
    (hc : ∀ {a b : D} (φ : a ⟶ b), (G ⋙ p).IsStronglyCocartesian ((G ⋙ p).map φ) φ)
    (h : ∀ (a : D) {c : C} (_ : G.obj a ⟶ c), ∃ b, G.obj b = c) (a : D) :
    hasBaseChanges p (G.obj a) := by
  refine ⟨fun {S} f => ?_, fun c φ => ?_⟩
  · obtain ⟨b, φ, hφ⟩ := hl a f
    obtain rfl : p.obj (G.obj b) = S := IsHomLift.codomain_eq (G ⋙ p) f φ
    obtain rfl : f = p.map (G.map φ) := IsHomLift.eq_of_isHomLift (G ⋙ p) f φ
    exact ⟨G.obj b, G.map φ, IsHomLift.map p _⟩
  · obtain ⟨b, rfl⟩ := h a φ
    obtain ⟨φ, rfl⟩ := G.map_surjective φ
    refine isStronglyCocartesian_of_unique p _ fun {c} g ψ hψ => ?_
    obtain ⟨c, rfl⟩ := h a ψ
    obtain ⟨ψ, rfl⟩ := G.map_surjective ψ
    have := hc φ
    have : (G ⋙ p).IsHomLift (p.map (G.map ψ)) ψ := IsHomLift.map (G ⋙ p) ψ
    obtain ⟨χ, ⟨hχ, hφ⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property (p := G ⋙ p)
      (f := (G ⋙ p).map φ) (φ := φ) g _ hψ ψ
    refine ⟨G.map χ, ⟨(IsHomLift.eq_of_isHomLift (G ⋙ p) g χ).symm, ?_⟩, fun θ hθ => ?_⟩
    · rw [← G.map_comp, hφ]
    · obtain ⟨θ, rfl⟩ := G.map_surjective θ
      rw [hu θ ⟨?_, G.map_injective ((G.map_comp φ θ).trans hθ.2)⟩]
      rw [← hθ.1]
      exact IsHomLift.map (G ⋙ p) θ

/-- **The points with base changes are the largest prestack of points.**  Let a prestack in
groupoids be a full subcategory of a category of points over algebras that contains the target of
each map out of one of its points.  Its inclusion factors in exactly one way through the prestack of
the points with base changes.  In particular, this prestack keeps all points of a category of points
that is itself a prestack in groupoids. -/
theorem existsUnique_comp_withBaseChanges {C : Type (u + 1)} [Category.{u} C]
    {p : C ⥤ CommAlgCat.{u} k} {F : ClassicalPrestack k} {G : F.obj ⥤ C} [G.Full] [G.Faithful]
    (hG : G ⋙ p = F.p) (h : ∀ (a : F.obj) {c : C} (_ : G.obj a ⟶ c), ∃ b, G.obj b = c) :
    ∃! H : F.obj ⥤ (withBaseChanges p).obj, H ⋙ (hasBaseChanges p).ι = G := by
  have hl := F.exists_lift
  have hc := @F.isStronglyCocartesian
  rw [← hG] at hl hc
  refine ⟨(hasBaseChanges p).lift G (hasBaseChanges_obj hl hc h), rfl, ?_⟩
  rintro H rfl
  rfl

end DerivedGeometry.ClassicalPrestack
