import Canon.Lemmas.Bicategory.ConjugateSquare
import Canon.Lemmas.Bicategory.OverUnder

/-!
# Endomorphism functors by squares

Let `F` be a pseudofunctor and `e : I ≌ F a` an equivalence.  They define a monoidal functor from
the endomorphisms of `a` to those of `I`, the image under `F` conjugated by `e`.  An isomorphism of
this functor with another one `T` is a natural family of squares between `T f` and `F f`, and it is
monoidal when the squares of identities and of composites are identities and composites.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.endFunctorIsoOfSquares`: the isomorphism of a family of squares.
* `CategoryTheory.Pseudofunctor.isMonoidal_endFunctorIsoOfSquares`: monoidal isomorphisms.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Bicategory.{w, v} C] (F : B ⥤ᵖ C)
  {a : B} {I : C} (e : Bicategory.Equivalence I (F.obj a))

/-- The images of 2-morphisms lie over them. -/
theorem overCell_conjCancel {f g : a ⟶ a} (η : f ⟶ g) :
    F.OverCell (e.conjCancel (F.map f)) (e.conjCancel (F.map g))
      ((F.endFunctor a ⋙ e.endFunctor).map η) η :=
  e.conjCancel_naturality _

/-- The unit constraint lies over an identity. -/
theorem overCell_conjCancel_ε : F.OverCell (F.idOver e.hom) (e.conjCancel (F.map (𝟙 a)))
    (Functor.LaxMonoidal.ε (F.endFunctor a ⋙ e.endFunctor)) (𝟙 (𝟙 a)) := by
  change ((e.unit.hom ≫ e.hom ◁ (λ_ e.inv).inv) ≫ e.hom ◁ (F.mapId a).inv ▷ e.inv) ▷ e.hom ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, e.conjCancel_naturality, ← Category.assoc,
    e.unit_conjCancel]
  simp [idOver]

/-- The composition constraint lies over an identity. -/
theorem overCell_conjCancel_μ (f g : a ⟶ a) :
    F.OverCell (F.compOver (e.conjCancel (F.map f)) (e.conjCancel (F.map g)))
      (e.conjCancel (F.map (f ≫ g))) (Functor.LaxMonoidal.μ (F.endFunctor a ⋙ e.endFunctor) f g)
      (𝟙 (f ≫ g)) := by
  change ((e.endFunctorCompIso (F.map f) (F.map g)).hom ≫ e.hom ◁ (F.mapComp f g).inv ▷ e.inv) ▷
    e.hom ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, e.conjCancel_naturality, ← Category.assoc,
    e.comp_conjCancel]
  simp [compOver]

/-- An isomorphism between the image of an endomorphism and another one lies over an identity. -/
theorem overCell_conjSquare {f : a ⟶ a} {g : I ⟶ I}
    (i : e.hom ≫ F.map f ≫ e.inv ≅ g) :
    F.OverCell (e.conjCancel (F.map f)) (e.conjSquare i) i.hom (𝟙 f) := by
  have h := e.legsComm_conjSquare i
  rwa [← F.map₂_id] at h

variable {T : EndMonoidal a ⥤ EndMonoidal I} (s : ∀ f : a ⟶ a, T.obj f ≫ e.hom ≅ e.hom ≫ F.map f)
  (hs : ∀ {f g : a ⟶ a} (η : f ⟶ g), F.OverCell (s f) (s g) (T.map η) η)

/-- The isomorphism of a square lies over an identity. -/
theorem overCell_conjSquare_symm (f : a ⟶ a) :
    F.OverCell (e.conjCancel (F.map f)) (s f) (e.conjSquare.symm (s f)).hom (𝟙 f) := by
  have h := F.overCell_conjSquare e (e.conjSquare.symm (s f))
  rwa [Equiv.apply_symm_apply e.conjSquare (s f)] at h

/-- The isomorphism of a natural family of squares. -/
def endFunctorIsoOfSquares : F.endFunctor a ⋙ e.endFunctor ≅ T :=
  NatIso.ofComponents (fun f => e.conjSquare.symm (s f)) fun {f g} η =>
    OverCell.unique_under (F := F) ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
      ((F.overCell_conjCancel e η).comp (F.overCell_conjSquare_symm e s g))
      ((F.overCell_conjSquare_symm e s f).comp (hs η)) (by simp)

/-- The square of the isomorphism of a family of squares, followed by another one. -/
theorem conjSquare_endFunctorIsoOfSquares {f : a ⟶ a} {g : I ⟶ I} (j : T.obj f ≅ g) :
    e.conjSquare ((F.endFunctorIsoOfSquares e s hs).app f ≪≫ j) =
      whiskerRightIso j.symm e.hom ≪≫ s f :=
  (e.conjSquare_trans _ j).trans (congrArg (whiskerRightIso j.symm e.hom ≪≫ ·)
    (Equiv.apply_symm_apply e.conjSquare (s f)))

/-- The isomorphism is monoidal when the squares of identities and of composites are identities and
composites. -/
theorem isMonoidal_endFunctorIsoOfSquares [T.Monoidal]
    (h₀ : F.OverCell (F.idOver e.hom) (s (𝟙 a)) (Functor.LaxMonoidal.ε T) (𝟙 (𝟙 a)))
    (h₁ : ∀ f g : a ⟶ a, F.OverCell (F.compOver (s f) (s g)) (s (f ≫ g))
      (Functor.LaxMonoidal.μ T f g) (𝟙 (f ≫ g))) :
    NatTrans.IsMonoidal (F.endFunctorIsoOfSquares e s hs).hom where
  unit := OverCell.unique_under (F := F) ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    ((F.overCell_conjCancel_ε e).comp (F.overCell_conjSquare_symm e s _)) h₀ (by simp)
  tensor f g := OverCell.unique_under (F := F) ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    ((F.overCell_conjCancel_μ e f g).comp (F.overCell_conjSquare_symm e s _))
    ((((F.overCell_conjSquare_symm e s f).whiskerRight _).comp
      ((F.overCell_conjSquare_symm e s g).whiskerLeft _)).comp (h₁ f g)) (by simp)

end CategoryTheory.Pseudofunctor
