import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.AlgebraEvaluation
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.Operators.TensorLoops

/-!
# Coproducts of finite powers

Let `A` be the unit algebra of a stable symmetric monoidal infinity-category whose tensor product
preserves colimits. In the homotopy category of commutative algebras the algebra `A^{S × T}`, for
finite sets `S` and `T`, is the coproduct of `A^S` and `A^T` (compare Lurie, *Higher algebra*,
Proposition 3.2.4.7).

## Main results

* `ComplementaryLemmas.AlgebraCoproducts.nonempty_isColimit_powers`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

/-- A power in one category is one in another. -/
theorem nonempty_isLimit_fan_map {B V W : Type*} [Category* B] [Category* V] [Category* W]
    {F : B ⥤ V} {H : B ⥤ W} {E : V ⥤ W} [E.IsEquivalence] (α : H ≅ F ⋙ E) {S : Type*} {X A : B}
    {x : S → (X ⟶ A)} (h : IsLimit (Fan.mk (F.obj X) fun s => F.map (x s))) :
    Nonempty (IsLimit (Fan.mk (H.obj X) fun s => H.map (x s))) := by
  have h' := isLimitFanMkObjOfIsLimit E _ _ h
  let l (t : Fan fun _ : S => H.obj A) : t.pt ⟶ (F ⋙ E).obj X :=
    Fan.IsLimit.lift h' fun s => t.proj s ≫ α.hom.app A
  have hl (t : Fan fun _ : S => H.obj A) (s : S) : l t ≫ (F ⋙ E).map (x s) =
      t.proj s ≫ α.hom.app A := Fan.IsLimit.fac h' _ s
  refine ⟨Fan.IsLimit.mk _ (fun t => l t ≫ α.inv.app X) (fun t s => ?_) fun t v hv => ?_⟩
  · change (l t ≫ α.inv.app X) ≫ H.map (x s) = t.proj s
    rw [Category.assoc, ← α.inv.naturality, ← Category.assoc, hl, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  · rw [← cancel_mono (α.hom.app X), Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    refine Fan.IsLimit.hom_ext h' _ _ fun s => ?_
    refine Eq.trans ?_ (hl t s).symm
    change (v ≫ α.hom.app X) ≫ (F ⋙ E).map (x s) = _
    rw [Category.assoc, ← α.hom.naturality, ← hv s]
    exact (Category.assoc _ _ _).symm

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The underlying object of an algebra, on homotopy categories. -/
abbrev hoForget : HoAlgebras C ⥤
    ((truncation 2).obj (underlying C.proj : SSet.{u})).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map (commutativeAlgebraForget C.proj))

theorem algebraFibre_hoFunctor :
    mapHomotopyCategory ((truncation 2).map (algebraFibre C)) ⋙
        HoCat.functor (SymmetricMonoidalInfinityCategory.underlyingFunctor
          (isSymmetricMonoidalFunctor_evalOne C)) = hoForget C :=
  (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (algebraFibre C)
    (underlyingMap (evalOne C) (evalOne_comp C)))).symm.trans
      (congrArg (fun f => (hoFunctor.map f).toFunctor) (algebraFibre_evalOne C))

/-- Evaluation of the monoids of algebras gives the underlying objects. -/
def algebraColourEvalIso :
    algebraColour C ⋙ Operators.colourMap (isSymmetricMonoidalFunctor_evalOne C) ≅
      hoForget C ⋙ Operators.underlyingToColours C :=
  Functor.isoWhiskerRight (algebraColourIso C) _ ≪≫
    Functor.isoWhiskerLeft (mapHomotopyCategory ((truncation 2).map (algebraFibre C)))
      (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_evalOne C)) ≪≫
    Functor.isoWhiskerRight (eqToIso (algebraFibre_hoFunctor C)) (Operators.underlyingToColours C)

/-- Evaluation reflects isomorphisms. -/
theorem reflectsIsomorphisms_evalOne :
    (Operators.colourMap (isSymmetricMonoidalFunctor_evalOne C)).ReflectsIsomorphisms := by
  have := C.isSymmetricMonoidal
  have : (hoForget C).ReflectsIsomorphisms :=
    isConservative_commutativeAlgebraForget.reflectsIsomorphisms_hoFunctor
  have : (algebraColour C ⋙
      Operators.colourMap (isSymmetricMonoidalFunctor_evalOne C)).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (algebraColourEvalIso C).symm
  have : ((algebraColour C).asEquivalence.inverse ⋙ algebraColour C ⋙
      Operators.colourMap (isSymmetricMonoidalFunctor_evalOne C)).ReflectsIsomorphisms :=
    inferInstance
  exact @reflectsIsomorphisms_of_iso _ _ _ _ _ _
    ((algebraColour C).asEquivalence.invFunIdAssoc _) this

variable {C}

/-- **The algebra `A^{S × T}` is the coproduct of `A^S` and `A^T`.** -/
theorem nonempty_isColimit_powers [UnivLE.{w, u}]
    (hst : IsStableCategory (underlying C.proj : SSet.{u}))
    (hco : SSet.IsCocomplete.{w} (underlying C.proj : SSet.{u}))
    (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    {S T : Type*} [Finite S] [Finite T] {A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌}
    (hA : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e)) {X Y W : HoAlgebras C}
    {x : S → (X ⟶ HomotopyCategory.mk A)} {y : T → (Y ⟶ HomotopyCategory.mk A)}
    {w : S × T → (W ⟶ HomotopyCategory.mk A)}
    (hx : IsLimit (Fan.mk ((hoForget C).obj X) fun s => (hoForget C).map (x s)))
    (hy : IsLimit (Fan.mk ((hoForget C).obj Y) fun s => (hoForget C).map (y s)))
    (hw : IsLimit (Fan.mk ((hoForget C).obj W) fun s => (hoForget C).map (w s)))
    (i : X ⟶ W) (j : Y ⟶ W) (hi : ∀ z, i ≫ w z = x z.1) (hj : ∀ z, j ≫ w z = y z.2) :
    Nonempty (IsColimit (BinaryCofan.mk i j)) := by
  obtain ⟨_, _, -⟩ := Operators.exists_monoidalPreadditive hst hco hC
  have := reflectsIsomorphisms_evalOne C
  have := isIso_mul_of_isCoCartesianEdge C A hA
  let m := (algebraMonoids C).naturalMonoids
    (Operators.isOperatorCategory_homotopyIndex (algebraCategory C))
  let G := Operators.colourMap (isSymmetricMonoidalFunctor_evalOne C)
  obtain ⟨hx'⟩ := nonempty_isLimit_fan_map (algebraColourEvalIso C) hx
  obtain ⟨hy'⟩ := nonempty_isLimit_fan_map (algebraColourEvalIso C) hy
  obtain ⟨hw'⟩ := nonempty_isLimit_fan_map (algebraColourEvalIso C) hw
  have := m.isIso_pairing G hx' hy' hw' i j hi hj
  have : IsIso (m.pairing i j) := isIso_of_reflects_iso _ G
  exact m.nonempty_isColimit i j

end ComplementaryLemmas.AlgebraCoproducts
