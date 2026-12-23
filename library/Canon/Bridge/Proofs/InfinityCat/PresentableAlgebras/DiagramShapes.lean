/-
The shapes of the diagrams of free algebras: nerves of products of categories.
-/
import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Shapes
import Canon.Bridge.Proofs.InfinityCat.ProductShapes
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.SectionKan.CutsCombinatorics
import Canon.Lemmas.InfinityCat.SectionKan.FinPtdCombinatorics
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration

/-!
# The shapes of the diagrams of free algebras

The nerve of a category with an initial object is weakly contractible, so constant cylinders are
colimit cylinders over it.  The nerve of a category equivalent to a finite product of categories
maps to the product of their nerves, and back, by cofinal maps, so colimit cylinders pass in both
directions and equivalent coordinates stay equivalent.  For the active objects over a pointed
finite set, or over an object of the simplex category, the factors are the active objects over
the point, respectively over `[1]`, which have an initial object.

See more: Lurie, *Higher algebra*, the proof of Proposition 3.1.3.13.

## Main definitions

* `InfinityCat.DiagramShapes.toFactors`, `InfinityCat.DiagramShapes.ofFactors`: the two maps.

## Main results

* `InfinityCat.DiagramShapes.isColimitCylinder_toFactors_iff`
* `InfinityCat.DiagramShapes.preservesColimitOf_of_ofFactors`
* `InfinityCat.FinPtd.isColimitCylinder_const_active`,
  `InfinityCat.Cuts.isColimitCylinder_const_active`
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat.DiagramShapes

/-- The nerve of a category with an initial object is weakly contractible. -/
theorem isWeakEquivalence_toPt_nerve_of_isInitial {C : Type u} [Category.{v} C] {c : C}
    (hc : IsInitial c) : Canon.IsWeakEquivalence (toPt_o (nerve C)) := by
  let b : (Δ[0] : SSet.{max u v}) ⟶ nerve C := SSet.const (nerveEquiv.symm c)
  let α : (Functor.const C).obj c ⟶ 𝟭 C :=
    { app := fun x ↦ hc.to x, naturality := fun _ _ _ ↦ hc.hom_ext _ _ }
  refine Canon.IsWeakEquivalence.of_homotopy_inverse (toPt_o _) b
    (Homotopy.ofCylinder (nerveHomotopy α)
      ((ι₀_nerveHomotopy α).trans ((nerveMap_const c).trans (comp_const _ _).symm))
      (ι₁_nerveHomotopy α)) ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (b ≫ toPt_o _) (𝟙 _)]
  exact Homotopy.constant _

/-- Constant cylinders are colimit cylinders over the nerve of a category with an initial
object. -/
theorem isColimitCylinder_const_nerve_of_isInitial {C : Type u} [Category.{v} C] {c : C}
    (hc : IsInitial c) (X : SSet.{max u v}) [Quasicategory X] (x : X _⦋0⦌) :
    IsColimitCylinder (SSet.const x : nerve C ⊗ Δ[1] ⟶ X) x :=
  (isCofinal_toPt_of_isWeakEquivalence
    (isWeakEquivalence_toPt_nerve_of_isInitial hc)).isColimitCylinder_const x

variable {m : ℕ} {J : Fin m → Type u} [∀ j, Category.{v} (J j)]

variable (J) in
/-- The nerve of a finite product of categories is the product of the nerves. -/
def nervePiShapeIso : nerve (∀ j, J j) ≅ piShape fun j ↦ nerve (J j) :=
  NatIso.ofComponents fun d ↦
    { hom := ↾fun (s : ComposableArrows (∀ j, J j) d.unop.len) ↦
        ((fun j ↦ s ⋙ Pi.eval J j) : ∀ j, ComposableArrows (J j) d.unop.len)
      inv := ↾fun (t : ∀ j, ComposableArrows (J j) d.unop.len) ↦
        (Functor.pi' t : ComposableArrows (∀ j, J j) d.unop.len)
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun s ↦ rfl
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun t ↦ rfl }

variable {C : Type u} [Category.{v} C] (F : C ⥤ ∀ j, J j)

/-- The map from the nerve to the product of the nerves of the factors. -/
def toFactors : nerve C ⟶ piShape fun j ↦ nerve (J j) :=
  nerveMap F ≫ (nervePiShapeIso J).hom

/-- The coordinates of the map to the factors. -/
theorem toFactors_proj (j : Fin m) :
    toFactors F ≫ piShape.proj _ j = nerveMap (F ⋙ Pi.eval J j) :=
  rfl

variable [F.IsEquivalence]

/-- The map from the product of the nerves of the factors. -/
def ofFactors : (piShape fun j ↦ nerve (J j)) ⟶ nerve C :=
  (nervePiShapeIso J).inv ≫ nerveMap F.inv

/-- The map to the factors is cofinal. -/
theorem isCofinal_toFactors : SSet.IsCofinal (toFactors F) :=
  (Export.isCofinal_iff_o _).1
    (isCofinal_nerveMap_comp_iso_of_adjunction F.asEquivalence.symm.toAdjunction _)

/-- The map from the factors is cofinal. -/
theorem isCofinal_ofFactors : SSet.IsCofinal (ofFactors F) :=
  (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)).comp
    ((Export.isCofinal_iff_o _).1 (isCofinal_nerveMap_of_adjunction F.asEquivalence.toAdjunction))

/-- Colimit cylinders pass both ways along the map to the factors. -/
theorem isColimitCylinder_toFactors_iff {X : SSet.{max u v}} [Quasicategory X]
    {k : (piShape fun j ↦ nerve (J j)) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = SSet.const z) :
    IsColimitCylinder (toFactors F ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z :=
  (isCofinal_toFactors F).isColimitCylinder_precomp_iff hk

/-- Colimit cylinders pass both ways along the map from the factors. -/
theorem isColimitCylinder_ofFactors_iff {X : SSet.{max u v}} [Quasicategory X]
    {k : nerve C ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = SSet.const z) :
    IsColimitCylinder (ofFactors F ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z :=
  (isCofinal_ofFactors F).isColimitCylinder_precomp_iff hk

include F in
/-- Constant cylinders are colimit cylinders over the nerve if they are over every factor. -/
theorem isColimitCylinder_const_nerve
    (hJ : ∀ j (X : SSet.{max u v}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (SSet.const x : nerve (J j) ⊗ Δ[1] ⟶ X) x)
    (X : SSet.{max u v}) [Quasicategory X] (x : X _⦋0⦌) :
    IsColimitCylinder (SSet.const x : nerve C ⊗ Δ[1] ⟶ X) x := by
  have h := (isColimitCylinder_toFactors_iff F (comp_const _ _)).2
    (isColimitCylinder_const_piShape _ hJ X x)
  rwa [comp_const] at h

/-- A map keeps the colimit of a diagram on the nerve if it keeps that of its restriction to the
product of the factors. -/
theorem preservesColimitOf_of_ofFactors {X Y : SSet.{max u v}} [Quasicategory X] [Quasicategory Y]
    {g : X ⟶ Y} {d : nerve C ⟶ X} (h : PreservesColimitOf g (ofFactors F ≫ d)) :
    PreservesColimitOf g d := fun k z hk hc ↦ by
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  have hk₁ : ι₁ ≫ k = SSet.const z := hH ▸ H.h₁
  have h' := h (ofFactors F ▷ Δ[1] ≫ k) z (by rw [ι₀_comp_assoc, hk])
    ((isColimitCylinder_ofFactors_iff F hk₁).2 hc)
  rw [Category.assoc] at h'
  exact (isColimitCylinder_ofFactors_iff F (by rw [← Category.assoc, hk₁, SSet.const_comp])).1 h'

/-- The two maps agree on coordinates up to equivalence. -/
theorem areEquivalentMaps_ofFactors_toFactors :
    AreEquivalentMaps (ofFactors F ≫ toFactors F) (𝟙 _) := by
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1
    (CoherentNerve.areNaturallyEquivalent_nerveMap F.asEquivalence.counitIso)
  have h := ((AreEquivalentMaps.of_homotopy H hH).precomp (nervePiShapeIso J).inv).postcomp
    (nervePiShapeIso J).hom
  have e₁ : ((nervePiShapeIso J).inv ≫ nerveMap (F.asEquivalence.inverse ⋙
      F.asEquivalence.functor)) ≫ (nervePiShapeIso J).hom = ofFactors F ≫ toFactors F := rfl
  have e₂ : ((nervePiShapeIso J).inv ≫ nerveMap (𝟭 (∀ j, J j))) ≫ (nervePiShapeIso J).hom =
      𝟙 _ := (nervePiShapeIso J).inv_hom_id
  rwa [e₁, e₂] at h

/-- A diagram whose coordinates factor through the map to the factors gives one on the product
of the factors whose coordinates depend on one variable each. -/
theorem areEquivalentMaps_ofFactors_comp {X Y : SSet.{max u v}} {d : nerve C ⟶ X} {P : X ⟶ Y}
    {j : Fin m} {a : nerve (J j) ⟶ Y}
    (h : AreEquivalentMaps (d ≫ P) (toFactors F ≫ piShape.proj _ j ≫ a)) :
    AreEquivalentMaps ((ofFactors F ≫ d) ≫ P) (piShape.proj _ j ≫ a) := by
  have h' := h.precomp (ofFactors F)
  rw [← Category.assoc, ← Category.assoc (ofFactors F) (toFactors F)] at h'
  have h'' := (areEquivalentMaps_ofFactors_toFactors F).postcomp (piShape.proj _ j ≫ a)
  rw [Category.id_comp] at h''
  exact h'.trans h''

end InfinityCat.DiagramShapes

namespace InfinityCat.FinPtd

/-- The nerve of the active objects over the point is weakly contractible. -/
theorem isWeakEquivalence_toPt_active_one :
    Canon.IsWeakEquivalence
      (toPt_o (nerve (ActiveParts.Active semiInert active (FinPtd.of.{w} 1)))) :=
  nonempty_isInitial_active_zero.{w}.elim fun h ↦
    DiagramShapes.isWeakEquivalence_toPt_nerve_of_isInitial h

/-- Constant cylinders are colimit cylinders over the active objects over the point. -/
theorem isColimitCylinder_const_active_one (X : SSet.{w}) [Quasicategory X] (x : X _⦋0⦌) :
    IsColimitCylinder
      (SSet.const x : nerve (ActiveParts.Active semiInert active (FinPtd.of.{w} 1)) ⊗ Δ[1] ⟶ X)
      x :=
  nonempty_isInitial_active_zero.{w}.elim fun h ↦
    DiagramShapes.isColimitCylinder_const_nerve_of_isInitial h X x

/-- Constant cylinders are colimit cylinders over the active objects over `b`. -/
theorem isColimitCylinder_const_active (b : FinPtd.{w}) (X : SSet.{w}) [Quasicategory X]
    (x : X _⦋0⦌) :
    IsColimitCylinder (SSet.const x : nerve (ActiveParts.Active semiInert active b) ⊗ Δ[1] ⟶ X)
      x :=
  have := isEquivalence_split b
  DiagramShapes.isColimitCylinder_const_nerve (split b)
    (fun _ ↦ isColimitCylinder_const_active_one) X x

end InfinityCat.FinPtd

namespace InfinityCat.Cuts

/-- The nerve of the active objects over `[1]` is weakly contractible. -/
theorem isWeakEquivalence_toPt_active_one :
    Canon.IsWeakEquivalence (toPt_o (nerve (ActiveParts.Active cellular active (obj.{w} 1)))) :=
  nonempty_isInitial_active_zero.{w}.elim fun h ↦
    DiagramShapes.isWeakEquivalence_toPt_nerve_of_isInitial h

/-- Constant cylinders are colimit cylinders over the active objects over `[1]`. -/
theorem isColimitCylinder_const_active_one (X : SSet.{w}) [Quasicategory X] (x : X _⦋0⦌) :
    IsColimitCylinder
      (SSet.const x : nerve (ActiveParts.Active cellular active (obj.{w} 1)) ⊗ Δ[1] ⟶ X) x :=
  nonempty_isInitial_active_zero.{w}.elim fun h ↦
    DiagramShapes.isColimitCylinder_const_nerve_of_isInitial h X x

/-- Constant cylinders are colimit cylinders over the active objects over `[b]`. -/
theorem isColimitCylinder_const_active (b : (DeltaN.{w} 1)ᵒᵖ) (X : SSet.{w}) [Quasicategory X]
    (x : X _⦋0⦌) :
    IsColimitCylinder (SSet.const x : nerve (ActiveParts.Active cellular active b) ⊗ Δ[1] ⟶ X)
      x :=
  have := isEquivalence_split b
  DiagramShapes.isColimitCylinder_const_nerve (split b)
    (fun _ ↦ isColimitCylinder_const_active_one) X x

end InfinityCat.Cuts

end
