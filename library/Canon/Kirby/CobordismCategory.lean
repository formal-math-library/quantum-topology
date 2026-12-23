/-
Front boundary equivalence of 4-dimensional relative 2-handlebodies, through Kirby tangles.
-/
import Canon.CategoryTheory.Monoidal.Quotient
import Canon.Kirby.HandlebodyCategory

/-!
# Front boundary equivalence

Two relative 2-handlebodies have equivalent front boundaries when their Kirby tangles are related
by 2-deformations, trades of a dotted unknot against a 0-framed unknot, and blow-ups of separate
unknots of framing `1` or `-1`.  The relation respects composition and boundary connected sums, so
the quotient of the category of 2-handlebodies by it is a braided monoidal category.  The relative
cobordisms that its morphisms present are in `Canon.Kirby.CobordismCategory.BoundaryFunctor`.

## Main definitions

* `Kirby.KirbyDiagram.FrontBoundaryEquiv`: front boundary equivalence of diagrams.
* `Kirby.boundaryRel`: front boundary equivalence of morphisms of 2-handlebodies.
* `Kirby.KirbyTangleCat.boundaryFunctor`: the quotient functor by front boundary equivalence.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

namespace KirbyDiagram

/-- An undotted circle around `n` parallel strands, without curls: its right part passes over the
strands below and under them above, as the unknot of `ring n` does. -/
def meridianCircle (n : ℕ) : KirbyDiagram n n :=
  ((((strands (show n = 0 + n by omega)).comp (cup.tensor (KirbyDiagram.id n))).comp
    (strands (show 2 + n = 1 + (1 + n) by omega))).comp
      (((KirbyDiagram.id 1).tensor ((crossing 1 n).comp (crossing n 1))).comp
        (strands (show 1 + (1 + n) = 2 + n by omega)))).comp
    ((cap.tensor (KirbyDiagram.id n)).comp (strands (Nat.zero_add n)))

/-- An undotted unknot separate from everything, with framing `1` or `-1`. -/
def framedUnknot (positive : Bool) : KirbyDiagram 0 0 :=
  (cup.comp ((bundleKink positive 1).tensor (KirbyDiagram.id 1))).comp cap

/-- Front boundary equivalence of diagrams of Kirby tangles: the least equivalence relation,
compatible with stacking and juxtaposition, containing the 2-deformations, the trade of a dotted
unknot for an undotted circle without curls around the same strands, and the deletion of a
separate undotted unknot of framing `1` or `-1`.

See more: bbrp-algebraic-presentation-4 p.43
See more: bbrp-algebraic-presentation-4 p.41
Convention: trades around any number of parallel strands and blow-ups of both signs are all taken as generators; the source proves that they follow from one trade and one blow-up. -/
inductive FrontBoundaryEquiv : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b → Prop
  | deformation {a b : ℕ} {f g : KirbyDiagram a b} :
      TwoDeformation f g → FrontBoundaryEquiv f g
  | symm {a b : ℕ} {f g : KirbyDiagram a b} : FrontBoundaryEquiv f g → FrontBoundaryEquiv g f
  | trans {a b : ℕ} {f g h : KirbyDiagram a b} :
      FrontBoundaryEquiv f g → FrontBoundaryEquiv g h → FrontBoundaryEquiv f h
  | comp_congr {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c} :
      FrontBoundaryEquiv f f' → FrontBoundaryEquiv g g' →
        FrontBoundaryEquiv (f.comp g) (f'.comp g')
  | tensor_congr {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d} :
      FrontBoundaryEquiv f f' → FrontBoundaryEquiv g g' →
        FrontBoundaryEquiv (f.tensor g) (f'.tensor g')
  | trade (n : ℕ) : FrontBoundaryEquiv (ring n) (meridianCircle n)
  | blowUp (positive : Bool) :
      FrontBoundaryEquiv (framedUnknot positive) (KirbyDiagram.id 0)

end KirbyDiagram

namespace KirbyTangleCat

open KirbyDiagram

/-- Front boundary equivalence of classes of diagrams. -/
def FrontBoundaryRel {X Y : KirbyTangleCat} (f g : X ⟶ Y) : Prop :=
  Quotient.liftOn₂ f g (fun F G => FrontBoundaryEquiv F G) fun _ _ _ _ hF hG =>
    propext
      ⟨fun h => (.trans (.symm (.deformation hF)) (.trans h (.deformation hG))),
        fun h => (.trans (.deformation hF) (.trans h (.symm (.deformation hG))))⟩

theorem frontBoundaryRel_homMk {a b : ℕ} (F G : KirbyDiagram a b) :
    FrontBoundaryRel (homMk F) (homMk G) ↔ FrontBoundaryEquiv F G :=
  Iff.rfl

theorem FrontBoundaryRel.refl {X Y : KirbyTangleCat} (f : X ⟶ Y) : FrontBoundaryRel f f := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  exact .deformation (.refl F)

theorem FrontBoundaryRel.comp {X Y Z : KirbyTangleCat} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (h : FrontBoundaryRel f f') (h' : FrontBoundaryRel g g') :
    FrontBoundaryRel (f ≫ g) (f' ≫ g') := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨F', rfl⟩ := homMk_surjective f'
  obtain ⟨G, rfl⟩ := homMk_surjective g
  obtain ⟨G', rfl⟩ := homMk_surjective g'
  exact .comp_congr h h'

theorem FrontBoundaryRel.tensor {X Y X' Y' : KirbyTangleCat} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    (h : FrontBoundaryRel f f') (h' : FrontBoundaryRel g g') :
    FrontBoundaryRel (f ⊗ₘ g) (f' ⊗ₘ g') := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨F', rfl⟩ := homMk_surjective f'
  obtain ⟨G, rfl⟩ := homMk_surjective g
  obtain ⟨G', rfl⟩ := homMk_surjective g'
  exact .tensor_congr h h'

end KirbyTangleCat

open KirbyTangleCat

/-- Front boundary equivalence of morphisms of 2-handlebodies. -/
def boundaryRel : HomRel HandlebodyCat := fun _ _ f g =>
  FrontBoundaryRel (HandlebodyCat.tangle f) (HandlebodyCat.tangle g)

theorem boundaryRel_tensor {X Y X' Y' : HandlebodyCat} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    (h : boundaryRel f f') (h' : boundaryRel g g') : boundaryRel (f ⊗ₘ g) (f' ⊗ₘ g') :=
  (FrontBoundaryRel.refl _).comp ((h.tensor h').comp (.refl _))

instance boundaryRel_isStableUnderWhisker : HomRel.IsStableUnderWhisker boundaryRel where
  whiskerLeft _ _ _ _ _ h := boundaryRel_tensor (.refl _) h
  whiskerRight _ h := boundaryRel_tensor h (.refl _)

instance boundaryRel_congruence : Congruence boundaryRel where
  comp_left _ _ _ h := (FrontBoundaryRel.refl _).comp h
  comp_right _ h := h.comp (.refl _)
  equivalence :=
    ⟨fun f => FrontBoundaryRel.refl _,
      fun {f g} h => by
        obtain ⟨F, hF⟩ := homMk_surjective (HandlebodyCat.tangle f)
        obtain ⟨G, hG⟩ := homMk_surjective (HandlebodyCat.tangle g)
        simp only [boundaryRel, ← hF, ← hG] at h ⊢
        exact .symm h,
      fun {f g k} h h' => by
        obtain ⟨F, hF⟩ := homMk_surjective (HandlebodyCat.tangle f)
        obtain ⟨G, hG⟩ := homMk_surjective (HandlebodyCat.tangle g)
        obtain ⟨K, hK⟩ := homMk_surjective (HandlebodyCat.tangle k)
        simp only [boundaryRel, ← hF, ← hG, ← hK] at h h' ⊢
        exact .trans h h'⟩

/-- The front boundary functor of Kirby tangles, `∂ : 4KT ⥤ 3KT`: the quotient functor by front
boundary equivalence. -/
abbrev KirbyTangleCat.boundaryFunctor : HandlebodyCat ⥤ CategoryTheory.Quotient boundaryRel :=
  CategoryTheory.Quotient.functor boundaryRel

end Kirby
