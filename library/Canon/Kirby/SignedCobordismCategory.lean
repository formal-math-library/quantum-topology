/-
The extension of the category of relative cobordisms by signatures.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor
import Canon.Kirby.HandlebodySignature
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Cobordisms with signatures

The category `3Cob^σ` of relative cobordisms with signatures is the quotient of the category of
relative 2-handlebodies by trades of a dotted unknot for an undotted one.  Trades keep the front
boundary and the signature, and by Kirby calculus nothing more is identified: two 2-handlebodies
are one morphism exactly when they have the same front boundary and the same signature.  So a
morphism is as well a pair `(∂W, σ(W))`.  The category lies between 2-handlebodies and cobordisms.
A category linear over a field can be divided by the powers of a scalar, which is where functors
on cobordisms with an anomaly take their values.

## Main definitions

* `Kirby.KirbyDiagram.TradeEquiv`: diagrams related by 2-deformations and trades.
* `Kirby.boundarySignatureRel`: the same front boundary and the same signature.
* `Kirby.SignedCobordismCat`: the quotient by trades, braided monoidal.
* `Kirby.signedBoundaryFunctor`: the quotient functor, full, monoidal and braided.
* `Kirby.forgetSignature`: the functor to relative cobordisms.
* `Kirby.signedBoundaryFunctor_braided`: the braided monoidal structures of these two functors.
* `Kirby.scalarPowerRel δ`: morphisms differing by an integer power of the scalar `δ`.
-/

open CategoryTheory MonoidalCategory

-- The arrows of a category are those of its own quiver, not of the reflexive quiver made from it.
attribute [local instance 1100] CategoryStruct.toQuiver

noncomputable section

namespace Kirby

namespace KirbyDiagram

/-- Diagrams of Kirby tangles are related by *1/2-handle trading* when they are related by the
least equivalence relation, compatible with stacking and juxtaposition, that contains the
2-deformations and the trade of a dotted unknot for an undotted circle without curls around the
same strands.  Blow-ups are not among the generators; with them it would be front boundary
equivalence.

See more: piergallini-bobtcheva-four-dimensional-2 p.164
See more: bbrp-algebraic-presentation-4 p.41
Convention: trades around any number of parallel strands are all taken as generators, as for `FrontBoundaryEquiv`; isotopies and the moves of 2-deformation are the equality of morphisms of 2-handlebodies that the relation refines. -/
inductive TradeEquiv : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b → Prop
  | deformation {a b : ℕ} {f g : KirbyDiagram a b} : TwoDeformation f g → TradeEquiv f g
  | symm {a b : ℕ} {f g : KirbyDiagram a b} : TradeEquiv f g → TradeEquiv g f
  | trans {a b : ℕ} {f g h : KirbyDiagram a b} :
      TradeEquiv f g → TradeEquiv g h → TradeEquiv f h
  | comp_congr {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c} :
      TradeEquiv f f' → TradeEquiv g g' → TradeEquiv (f.comp g) (f'.comp g')
  | tensor_congr {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d} :
      TradeEquiv f f' → TradeEquiv g g' → TradeEquiv (f.tensor g) (f'.tensor g')
  | trade (n : ℕ) : TradeEquiv (ring n) (meridianCircle n)

namespace TradeEquiv

variable {a b : ℕ} {f g : KirbyDiagram a b}

theorem refl (f : KirbyDiagram a b) : TradeEquiv f f :=
  .deformation (.refl f)

/-- Trades keep the front boundary. -/
theorem frontBoundaryEquiv (h : TradeEquiv f g) : FrontBoundaryEquiv f g := by
  induction h with
  | deformation h => exact .deformation h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact ih.comp_congr ih'
  | tensor_congr _ _ ih ih' => exact ih.tensor_congr ih'
  | trade n => exact .trade n

end TradeEquiv

end KirbyDiagram

namespace KirbyTangleCat

open KirbyDiagram

/-- Trading of classes of diagrams. -/
def TradeRel {X Y : KirbyTangleCat} (f g : X ⟶ Y) : Prop :=
  Quotient.liftOn₂ f g (fun F G => TradeEquiv F G) fun _ _ _ _ hF hG =>
    propext
      ⟨fun h => (.trans (.symm (.deformation hF)) (.trans h (.deformation hG))),
        fun h => (.trans (.deformation hF) (.trans h (.symm (.deformation hG))))⟩

theorem tradeRel_homMk {a b : ℕ} (F G : KirbyDiagram a b) :
    TradeRel (homMk F) (homMk G) ↔ TradeEquiv F G :=
  Iff.rfl

theorem TradeRel.refl {X Y : KirbyTangleCat} (f : X ⟶ Y) : TradeRel f f := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  exact TradeEquiv.refl F

theorem TradeRel.comp {X Y Z : KirbyTangleCat} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (h : TradeRel f f') (h' : TradeRel g g') : TradeRel (f ≫ g) (f' ≫ g') := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨F', rfl⟩ := homMk_surjective f'
  obtain ⟨G, rfl⟩ := homMk_surjective g
  obtain ⟨G', rfl⟩ := homMk_surjective g'
  exact .comp_congr h h'

theorem TradeRel.tensor {X Y X' Y' : KirbyTangleCat} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    (h : TradeRel f f') (h' : TradeRel g g') : TradeRel (f ⊗ₘ g) (f' ⊗ₘ g') := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨F', rfl⟩ := homMk_surjective f'
  obtain ⟨G, rfl⟩ := homMk_surjective g
  obtain ⟨G', rfl⟩ := homMk_surjective g'
  exact .tensor_congr h h'

theorem TradeRel.frontBoundaryRel {X Y : KirbyTangleCat} {f g : X ⟶ Y} (h : TradeRel f g) :
    FrontBoundaryRel f g := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨G, rfl⟩ := homMk_surjective g
  exact TradeEquiv.frontBoundaryEquiv h

end KirbyTangleCat

open KirbyTangleCat

/-- Trading of morphisms of 2-handlebodies: their Kirby tangles are related by 2-deformations and
trades of dotted unknots for undotted ones. -/
def tradeRel : HomRel HandlebodyCat := fun _ _ W W' =>
  TradeRel (HandlebodyCat.tangle W) (HandlebodyCat.tangle W')

theorem tradeRel_tensor {X Y X' Y' : HandlebodyCat} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    (h : tradeRel f f') (h' : tradeRel g g') : tradeRel (f ⊗ₘ g) (f' ⊗ₘ g') :=
  (TradeRel.refl _).comp ((h.tensor h').comp (.refl _))

instance tradeRel_isStableUnderWhisker : HomRel.IsStableUnderWhisker tradeRel where
  whiskerLeft _ _ _ _ _ h := tradeRel_tensor (.refl _) h
  whiskerRight _ h := tradeRel_tensor h (.refl _)

instance tradeRel_congruence : Congruence tradeRel where
  comp_left _ _ _ h := (TradeRel.refl _).comp h
  comp_right _ h := h.comp (.refl _)
  equivalence :=
    ⟨fun f => TradeRel.refl _,
      fun {f g} h => by
        obtain ⟨F, hF⟩ := homMk_surjective (HandlebodyCat.tangle f)
        obtain ⟨G, hG⟩ := homMk_surjective (HandlebodyCat.tangle g)
        simp only [tradeRel, ← hF, ← hG] at h ⊢
        exact .symm h,
      fun {f g k} h h' => by
        obtain ⟨F, hF⟩ := homMk_surjective (HandlebodyCat.tangle f)
        obtain ⟨G, hG⟩ := homMk_surjective (HandlebodyCat.tangle g)
        obtain ⟨K, hK⟩ := homMk_surjective (HandlebodyCat.tangle k)
        simp only [tradeRel, ← hF, ← hG, ← hK] at h h' ⊢
        exact .trans h h'⟩

/-- Two morphisms of 2-handlebodies have the same front boundary and the same signature.

See more: bbrp-algebraic-presentation-4 p.41
See more: standard textbooks
Convention: this is the congruence whose quotient is `3Cob^σ`, the kernel of `W ↦ (∂W, σ(W))` on 2-deformation classes. It is a relation and asserts nothing: the Kirby calculus proposition, which says which moves generate it, is a theorem about it. -/
def boundarySignatureRel : HomRel HandlebodyCat := fun _ _ W W' =>
  boundaryFunctor.map W = boundaryFunctor.map W' ∧
    HandlebodyCat.signature W = HandlebodyCat.signature W'

/-- The category `3Cob^σ` of relative cobordisms with signatures: the quotient of the category of
2-handlebodies by the relation that 1/2-handle trading generates.  Objects are genera; composition
and boundary connected sum are those of 2-handlebodies, which respect trades.  By Kirby calculus a
morphism is the same as a pair `(∂W, σ(W))`
(`Kirby.signedBoundaryFunctor_map_eq_iff_boundarySignatureRel`).

See more: piergallini-bobtcheva-four-dimensional-2 p.164
See more: standard textbooks
Convention: the source's category for `n = 1`, over the standard models of genus `g` as objects; a pair is recorded as its class of 2-handlebodies, so that no representative is chosen. -/
def SignedCobordismCat : Type 1 :=
  CategoryTheory.Quotient tradeRel

instance signedCobordismCategory : Category SignedCobordismCat :=
  CategoryTheory.Quotient.category _

/-- The functor from 2-handlebodies to cobordisms with signatures, `W ↦ (∂W, σ(W))`: the identity
on genera and the quotient map on morphisms.

See more: standard textbooks -/
def signedBoundaryFunctor : HandlebodyCat ⥤ SignedCobordismCat :=
  CategoryTheory.Quotient.functor tradeRel

/-- Boundary connected sum of cobordisms with signatures.  Genera add, the unit has genus zero, and
a class is summed with an identity, on its left or on its right, through any 2-handlebody that
represents it.  As pairs, `(∂W, σ(W))` and `(∂W', σ(W'))` have the sum `(∂W ⊗ ∂W', σ(W) + σ(W'))`.

See more: standard textbooks
Convention: objects are given by their genus, so this is the monoidal structure of the quotient by trades for handlebodies with one 0-handle, the source's case `n = 1`. -/
instance signedCobordismMonoidal : MonoidalCategory SignedCobordismCat :=
  { CategoryTheory.Quotient.monoidalCategory _ with
    tensorObj := fun X Y => signedBoundaryFunctor.obj (X.as ⊗ Y.as)
    tensorUnit := signedBoundaryFunctor.obj (𝟙_ HandlebodyCat)
    whiskerLeft := fun X _ _ M =>
      Quot.liftOn M (fun W => signedBoundaryFunctor.map (X.as ◁ W)) fun _ _ h =>
        CategoryTheory.Quotient.map_whiskerLeft_congr _ X.as h
    whiskerRight := fun M Y =>
      Quot.liftOn M (fun W => signedBoundaryFunctor.map (W ▷ Y.as)) fun _ _ h =>
        CategoryTheory.Quotient.map_whiskerRight_congr _ Y.as h
    associator := fun X Y Z => signedBoundaryFunctor.mapIso (α_ X.as Y.as Z.as)
    leftUnitor := fun X => signedBoundaryFunctor.mapIso (λ_ X.as)
    rightUnitor := fun X => signedBoundaryFunctor.mapIso (ρ_ X.as) }

/-- The braiding, the class of that of 2-handlebodies.  As a pair it is the braiding of cobordisms
with signature zero, for trades generate exactly equality of front boundary and signature
(`Kirby.tradeRel_iff_boundarySignatureRel`).

See more: standard textbooks
See more: piergallini-bobtcheva-four-dimensional-2 p.164
See more: bbrp-algebraic-presentation-4 p.44
Convention: the inheritance of p. 44, stated there for the quotient by trades and blow-ups, is taken on the quotient by trades alone of p. 164, which keeps the signature: the braiding is the class of the crossing of 2-handlebodies. -/
instance signedCobordismBraided : BraidedCategory SignedCobordismCat :=
  CategoryTheory.Quotient.braidedCategory _

instance signedBoundaryFunctor_full : signedBoundaryFunctor.Full :=
  CategoryTheory.Quotient.full_functor _

theorem boundaryFunctor_map_eq_of_tradeRel (X Y : HandlebodyCat) (W W' : X ⟶ Y)
    (h : tradeRel W W') : boundaryFunctor.map W = boundaryFunctor.map W' :=
  boundaryFunctor_map_eq_of_boundaryRel (TradeRel.frontBoundaryRel h)

/-- The functor `3Cob^σ ⥤ 3Cob` forgetting the signature.

See more: standard textbooks -/
def forgetSignature : SignedCobordismCat ⥤ CobordismCat :=
  CategoryTheory.Quotient.lift _ boundaryFunctor.toFunctor
    boundaryFunctor_map_eq_of_tradeRel

/-- The quotient functors `4HB ⥤ 3Cob^σ ⥤ 3Cob`, by trades and then by blow-ups, are braided
monoidal.  The comparison maps of both are identities, and both take braidings to braidings: the
crossing of handles to the braiding of cobordisms with signature zero, and that one to the braiding
of cobordisms.

See more: standard textbooks
See more: piergallini-bobtcheva-four-dimensional-2 p.164
See more: piergallini-bobtcheva-four-dimensional-2 p.163
See more: bbrp-algebraic-presentation-4 p.44
Convention: of the functors of p. 164 they are the two for `n = 1`; the inheritance of p. 44, stated there for the quotient by trades and blow-ups, is taken on the quotient by trades alone of p. 164 too, which keeps the signature: the braiding is the class of the crossing of 2-handlebodies. -/
def signedBoundaryFunctor_braided : signedBoundaryFunctor.Braided × forgetSignature.Braided :=
  ({ Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl (𝟙_ SignedCobordismCat)
        μIso := fun X Y => Iso.refl (signedBoundaryFunctor.obj X ⊗ signedBoundaryFunctor.obj Y)
        μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
        μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
        associativity := (CategoryTheory.Quotient.functorMonoidal _).associativity
        left_unitality := (CategoryTheory.Quotient.functorMonoidal _).left_unitality
        right_unitality := (CategoryTheory.Quotient.functorMonoidal _).right_unitality } with
      braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm },
    { Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl (forgetSignature.obj (𝟙_ SignedCobordismCat))
        μIso := fun X Y => Iso.refl (forgetSignature.obj X ⊗ forgetSignature.obj Y)
        μIso_hom_natural_left := fun f Z => by
          obtain ⟨W, rfl⟩ := signedBoundaryFunctor.map_surjective f
          exact boundaryFunctor_braided.μ_natural_left W Z.as
        μIso_hom_natural_right := fun Z f => by
          obtain ⟨W, rfl⟩ := signedBoundaryFunctor.map_surjective f
          exact boundaryFunctor_braided.μ_natural_right Z.as W
        associativity := fun X Y Z =>
          boundaryFunctor_braided.associativity X.as Y.as Z.as
        left_unitality := fun X =>
          boundaryFunctor_braided.left_unitality X.as
        right_unitality := fun X =>
          boundaryFunctor_braided.right_unitality X.as } with
      braided := fun X Y => boundaryFunctor_braided.braided X.as Y.as })

instance signedBoundaryFunctor_isBraided : signedBoundaryFunctor.Braided :=
  signedBoundaryFunctor_braided.1

instance forgetSignature_isBraided : forgetSignature.Braided :=
  signedBoundaryFunctor_braided.2

/-- The functor to cobordisms with signatures is monoidal, with identity comparison maps. -/
instance signedBoundaryFunctor_monoidal : signedBoundaryFunctor.Monoidal :=
  signedBoundaryFunctor_isBraided.toMonoidal

/-- Two morphisms of a category linear over a field differ by an integer power of the scalar `δ`:
`g = δ ^ n • f` for an integer `n`, which is to be zero unless `δ` is invertible.  It is a
congruence, whose quotient has morphisms up to integer powers of `δ`.

See more: standard textbooks
Convention: for `δ = 0`, outside the domain of the source where `δ` is invertible, only the power `δ ^ 0 = 1` is allowed, so the relation is equality. -/
def scalarPowerRel {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
    (δ : k) : HomRel C := fun _ _ f g =>
  ∃ n : ℤ, (δ ≠ 0 ∨ n = 0) ∧ g = δ ^ n • f

end Kirby

end
