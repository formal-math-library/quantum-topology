import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# The legs of an enriched coend are jointly epimorphic

Let `V` be a closed braided monoidal category, enriched over itself, and `W` a universal cowedge
of a weight `G : Dᵒᵖ ⥤ V` and a `V`-functor `F : D ⥤ V`, so that `W.pt` is the coend
`∫^d F d ⊗ G d`.  Two morphisms out of `W.pt` that agree on every leg `F d ⊗ G d ⟶ W.pt` are
equal.

* `CategoryTheory.EnrichedCowedge.postcomp`: a cowedge composed with a morphism out of its
  vertex.
* `CategoryTheory.EnrichedCowedge.IsUniversal.hom_ext`: the legs of a universal cowedge are
  jointly epimorphic.
* `CategoryTheory.EnrichedCowedge.IsUniversal.exists_leg_eq`: over sets, they are jointly
  surjective.
-/

universe w u u₂

namespace CategoryTheory

open MonoidalCategory Opposite MonoidalClosed

attribute [local instance] MonoidalClosed.enrichedCategorySelf
  MonoidalClosed.enrichedOrdinaryCategorySelf

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]

/-- Composition in `V` with the name of a morphism `k` is the map that `k` induces on internal
homs. -/
theorem MonoidalClosed.rightUnitor_inv_whiskerLeft_curry'_comp {X Y Z : V} (k : Y ⟶ Z) :
    (ρ_ ((ihom X).obj Y)).inv ≫ (ihom X).obj Y ◁ curry' k ≫ comp X Y Z = (ihom X).map k := by
  rw [whiskerLeft_curry'_comp, Iso.inv_hom_id_assoc]

variable [BraidedCategory V] {D : Type u₂} [EnrichedCategory V D]

/-- The cowedge obtained from a cowedge with values in `V` by composing with a morphism out of
its vertex. -/
def EnrichedCowedge.postcomp {G : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D V}
    (W : EnrichedCowedge G F) {Z : V} (m : W.pt ⟶ Z) : EnrichedCowedge G F where
  pt := Z
  ι d := W.ι d ≫ (ihom (F.obj d)).map m
  condition d d' := by
    have key : (F.map d d' ⊗ₘ (W.ι d' ≫ (ihom (F.obj d')).map m)) ≫
        eComp V (F.obj d) (F.obj d') Z =
        ((F.map d d' ⊗ₘ W.ι d') ≫ eComp V (F.obj d) (F.obj d') W.pt) ≫
          (ihom (F.obj d)).map m := by
      rw [Category.assoc, ← enrichedOrdinaryCategorySelf_eHomWhiskerLeft V (F.obj d) m,
        eComp_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
        ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [key, ← W.condition d d']
    simp only [Category.assoc]

/-- The legs `F d ⊗ G d ⟶ W.pt` of a universal cowedge with values in `V` are jointly
epimorphic. -/
theorem EnrichedCowedge.IsUniversal.hom_ext {G : EnrichedFunctor V Dᵒᵖ V}
    {F : EnrichedFunctor V D V} {W : EnrichedCowedge G F} (hW : W.IsUniversal) {Z : V}
    {m m' : W.pt ⟶ Z}
    (h : ∀ d : D, uncurry (W.ι d) ≫ m = uncurry (W.ι d) ≫ m') : m = m' := by
  obtain ⟨g, -, hu⟩ := hW.underlying (W.postcomp m)
  have h₁ : curry' m = g := hu _ fun d =>
    congrArg (W.ι d ≫ ·) (rightUnitor_inv_whiskerLeft_curry'_comp m)
  have h₂ : curry' m' = g := hu _ fun d =>
    (congrArg (W.ι d ≫ ·) (rightUnitor_inv_whiskerLeft_curry'_comp m')).trans <|
      uncurry_injective <| by
        rw [uncurry_natural_right, ← h d, ← uncurry_natural_right]
        rfl
  exact curryHomEquiv'.injective (h₁.trans h₂.symm)

/-- Over sets, the legs `F d × G d ⟶ W.pt` of a universal cowedge are jointly surjective: every
element of the coend is the class of a pair. -/
theorem EnrichedCowedge.IsUniversal.exists_leg_eq {D : Type u₂} [EnrichedCategory (Type w) D]
    {G : EnrichedFunctor (Type w) Dᵒᵖ (Type w)} {F : EnrichedFunctor (Type w) D (Type w)}
    {W : EnrichedCowedge G F} (hW : W.IsUniversal) (x : W.pt) :
    ∃ (d : D) (y : F.obj d) (z : G.obj (op d)), uncurry (W.ι d) (y, z) = x := by
  have h := hW.hom_ext (Z := ULift.{w} Prop)
    (m := ↾fun x => ULift.up (∃ (d : D) (y : F.obj d) (z : G.obj (op d)),
      uncurry (W.ι d) (y, z) = x))
    (m' := ↾fun _ => ULift.up True)
    (fun d => ConcreteCategory.hom_ext (FC := TypeCat.Fun) _ _ fun y => by
      change ULift.up (∃ (d' : D) (y' : F.obj d') (z : G.obj (op d')),
        uncurry (W.ι d') (y', z) = uncurry (W.ι d) y) = ULift.up True
      exact congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => ⟨d, y.1, y.2, rfl⟩⟩))
  exact (congrArg ULift.down (ConcreteCategory.congr_hom (FC := TypeCat.Fun) h x)).mpr trivial

end CategoryTheory
