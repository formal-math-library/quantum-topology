/-
Units and counits composed with whiskered free 2-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers

/-!
# Units and counits composed with whiskered free cells

Let `η : r ⟶ f ≫ g` be free of rank one on the right along one factor of `f ≫ g`. Followed by a
whiskering of a 2-morphism free of rank one on the left at the other factor, it is free of rank
one on the right along the same factor; the mirror holds for `ε : f ≫ g ⟶ r` preceded by
whiskerings of 2-morphisms free of rank one on the right. That the whiskerings are free of rank
one on `𝟙 ⊠ n`, resp. `m ⊠ 𝟙`, is a hypothesis here.

* `BraidedDualizability.LevelOne.exists_generator_comp_whiskerLeft`,
  `exists_generator_comp_whiskerRight`: after a unit.
* `BraidedDualizability.LevelOne.exists_generator_whiskerLeft_comp`,
  `exists_generator_whiskerRight_comp`: before a counit.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j l : (oneLabels P).Bicat C₀}

/-- The chosen composite of the labels of two 1-morphisms. -/
abbrev labelComposite (f : i ⟶ j) (g : j ⟶ l) :=
  (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2

variable {r : i ⟶ l}

/-- The label of a composite of two 1-morphisms. -/
abbrev labelProduct (f : i ⟶ j) (g : j ⟶ l) : S.One i.val l.val :=
  (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).1.2.2

/-- A unit free along the first factor, followed by a free cell whiskered on the left. -/
theorem exists_generator_comp_whiskerLeft {f : i ⟶ j} {g g' : j ⟶ l}
    (M : S.Two (X := i.val) (Y := l.val) ((oneLabels P).label C₀ r)
      (labelProduct f g)) (m : M.1.carrier)
    (hM : ((labelComposite f g).balanced.functor.flip.obj (𝟙_ _) ⋙
      (MonoidalRightAction.curriedAction (labelProduct f g).1.carrier
        M.1.carrier).flip.obj m).IsEquivalence)
    (N : S.Two (X := j.val) (Y := l.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ g'))
    (n : N.1.carrier)
    (hN : ∀ (Q : CenteredBimod _ _) (c : CenteredBimod.HComposite (regularTwo P C₀ f).1 N.1
        (labelComposite f g) (labelComposite f g') Q),
      ((MonoidalLeftAction.curriedAction (labelProduct f g).1.carrier Q.carrier).flip.obj
        ((c.functor.functor.obj (𝟙_ ((oneLabels P).label C₀ f).1.carrier)).obj n)).IsEquivalence) :
    ∃ (Z : S.Two (X := i.val) (Y := l.val) ((oneLabels P).label C₀ r)
        (labelProduct f g')) (z : Z.1.carrier),
      twoMor P C₀ (f := r) (g := f ≫ g) M ≫ f ◁ twoMor P C₀ N =
          twoMor P C₀ (f := r) (g := f ≫ g') Z ∧
        ((labelComposite f g').balanced.functor.flip.obj (𝟙_ _) ⋙
          (MonoidalRightAction.curriedAction (labelProduct f g').1.carrier
            Z.1.carrier).flip.obj z).IsEquivalence := by
  obtain ⟨Q, ⟨c⟩, e⟩ := exists_whiskerLeft P C₀ f N
  exact ⟨_, _, e ▸ twoMor_comp P (twoComposite M Q).2,
    @composite_right_generator_along _ _ _ _ _ _ _ _ (twoComposite M Q).2.toComposite _
      (hN _ c) _ _ _ _ (hcompositeRegularFstIso c n) m hM⟩

/-- A unit free along the second factor, followed by a free cell whiskered on the right. -/
theorem exists_generator_comp_whiskerRight {f f' : i ⟶ j} {g : j ⟶ l}
    (M : S.Two (X := i.val) (Y := l.val) ((oneLabels P).label C₀ r)
      (labelProduct f g)) (m : M.1.carrier)
    (hM : ((labelComposite f g).balanced.functor.obj (𝟙_ _) ⋙
      (MonoidalRightAction.curriedAction (labelProduct f g).1.carrier
        M.1.carrier).flip.obj m).IsEquivalence)
    (N : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ f'))
    (n : N.1.carrier)
    (hN : ∀ (Q : CenteredBimod _ _) (c : CenteredBimod.HComposite N.1 (regularTwo P C₀ g).1
        (labelComposite f g) (labelComposite f' g) Q),
      ((MonoidalLeftAction.curriedAction (labelProduct f g).1.carrier Q.carrier).flip.obj
        ((c.functor.functor.obj n).obj (𝟙_ ((oneLabels P).label C₀ g).1.carrier))).IsEquivalence) :
    ∃ (Z : S.Two (X := i.val) (Y := l.val) ((oneLabels P).label C₀ r)
        (labelProduct f' g)) (z : Z.1.carrier),
      twoMor P C₀ (f := r) (g := f ≫ g) M ≫ twoMor P C₀ N ▷ g =
          twoMor P C₀ (f := r) (g := f' ≫ g) Z ∧
        ((labelComposite f' g).balanced.functor.obj (𝟙_ _) ⋙
          (MonoidalRightAction.curriedAction (labelProduct f' g).1.carrier
            Z.1.carrier).flip.obj z).IsEquivalence := by
  obtain ⟨Q, ⟨c⟩, e⟩ := exists_whiskerRight P C₀ N g
  exact ⟨_, _, e ▸ twoMor_comp P (twoComposite M Q).2,
    @composite_right_generator_along _ _ _ _ _ _ _ _ (twoComposite M Q).2.toComposite _
      (hN _ c) _ _ _ _ (hcompositeRegularSndIso c n) m hM⟩

/-- A free cell whiskered on the left, followed by a counit free along the first factor. -/
theorem exists_generator_whiskerLeft_comp {f : i ⟶ j} {g g' : j ⟶ l}
    (M : S.Two (X := i.val) (Y := l.val) (labelProduct f g')
      ((oneLabels P).label C₀ r)) (m : M.1.carrier)
    (hM : ((labelComposite f g').balanced.functor.flip.obj (𝟙_ _) ⋙
      (MonoidalLeftAction.curriedAction (labelProduct f g').1.carrier
        M.1.carrier).flip.obj m).IsEquivalence)
    (N : S.Two (X := j.val) (Y := l.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ g'))
    (n : N.1.carrier)
    (hN : ∀ (Q : CenteredBimod _ _) (c : CenteredBimod.HComposite (regularTwo P C₀ f).1 N.1
        (labelComposite f g) (labelComposite f g') Q),
      ((MonoidalRightAction.curriedAction (labelProduct f g').1.carrier Q.carrier).flip.obj
        ((c.functor.functor.obj (𝟙_ ((oneLabels P).label C₀ f).1.carrier)).obj n)).IsEquivalence) :
    ∃ (Z : S.Two (X := i.val) (Y := l.val) (labelProduct f g)
        ((oneLabels P).label C₀ r)) (z : Z.1.carrier),
      f ◁ twoMor P C₀ N ≫ twoMor P C₀ (f := f ≫ g') (g := r) M =
          twoMor P C₀ (f := f ≫ g) (g := r) Z ∧
        ((labelComposite f g).balanced.functor.flip.obj (𝟙_ _) ⋙
          (MonoidalLeftAction.curriedAction (labelProduct f g).1.carrier
            Z.1.carrier).flip.obj z).IsEquivalence := by
  obtain ⟨Q, ⟨c⟩, e⟩ := exists_whiskerLeft P C₀ f N
  exact ⟨_, _, e ▸ twoMor_comp P (twoComposite Q M).2,
    @composite_left_generator_along _ _ _ _ _ _ _ _ (twoComposite Q M).2.toComposite _
      (hN _ c) _ _ _ _ (hcompositeRegularFstIso c n).symm m hM⟩

/-- A free cell whiskered on the right, followed by a counit free along the second factor. -/
theorem exists_generator_whiskerRight_comp {f f' : i ⟶ j} {g : j ⟶ l}
    (M : S.Two (X := i.val) (Y := l.val) (labelProduct f' g)
      ((oneLabels P).label C₀ r)) (m : M.1.carrier)
    (hM : ((labelComposite f' g).balanced.functor.obj (𝟙_ _) ⋙
      (MonoidalLeftAction.curriedAction (labelProduct f' g).1.carrier
        M.1.carrier).flip.obj m).IsEquivalence)
    (N : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ f'))
    (n : N.1.carrier)
    (hN : ∀ (Q : CenteredBimod _ _) (c : CenteredBimod.HComposite N.1 (regularTwo P C₀ g).1
        (labelComposite f g) (labelComposite f' g) Q),
      ((MonoidalRightAction.curriedAction (labelProduct f' g).1.carrier Q.carrier).flip.obj
        ((c.functor.functor.obj n).obj (𝟙_ ((oneLabels P).label C₀ g).1.carrier))).IsEquivalence) :
    ∃ (Z : S.Two (X := i.val) (Y := l.val) (labelProduct f g)
        ((oneLabels P).label C₀ r)) (z : Z.1.carrier),
      twoMor P C₀ N ▷ g ≫ twoMor P C₀ (f := f' ≫ g) (g := r) M =
          twoMor P C₀ (f := f ≫ g) (g := r) Z ∧
        ((labelComposite f g).balanced.functor.obj (𝟙_ _) ⋙
          (MonoidalLeftAction.curriedAction (labelProduct f g).1.carrier
            Z.1.carrier).flip.obj z).IsEquivalence := by
  obtain ⟨Q, ⟨c⟩, e⟩ := exists_whiskerRight P C₀ N g
  exact ⟨_, _, e ▸ twoMor_comp P (twoComposite Q M).2,
    @composite_left_generator_along _ _ _ _ _ _ _ _ (twoComposite Q M).2.toComposite _
      (hN _ c) _ _ _ _ (hcompositeRegularSndIso c n).symm m hM⟩

end BraidedDualizability.LevelOne

end
