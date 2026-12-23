/-
Tests for adjunctions of central algebras in a sub-4-category.
-/
import Canon.BraidedDualizability.BrTensDuality.Sanity
import Canon.BraidedDualizability.CentralAdjunction
import Canon.BraidedDualizability.SubEquivalence.Sanity
import Canon.Lemmas.BraidedDualizability.AdjunctionUnitEnd
import Canon.Lemmas.BraidedDualizability.CentralAutRight
import Canon.Lemmas.BraidedDualizability.CentringSeparation
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Adjunction
import Canon.Lemmas.BraidedDualizability.FamilyDual.Braided
import Canon.Lemmas.BraidedDualizability.ShiftRigidity
import Canon.Lemmas.BraidedDualizability.UnitComposite
import Canon.Lemmas.BraidedDualizability.UnitEndTransfer
import Canon.Lemmas.BraidedDualizability.UnitRigidity
import Canon.Lemmas.BraidedDualizability.ZeroCollapse
import Canon.Lemmas.BraidedDualizability.ZeroHComposite
import Canon.Lemmas.BraidedDualizability.ZeroUnit
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.HCompositeScalar
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.ZeroCentered

/-!
# Tests for adjunctions of central algebras

* The identity 1-morphism of every object of every sub-4-category is adjoint to itself.
* An adjunction in a sub-4-category is one in `BrTens`.
* In an adjunction, if the unit or the counit has only zero objects then both central
  algebras have zero unit objects.
* In `BrTens` the zero central algebras between any two objects are adjoint, so adjoints need
  not be inverse.
* In an adjunction, if one of the two central algebras has zero unit object then so has the
  other; so the zero central algebra is neither left nor right adjoint to the identity of
  vector spaces.
* In an adjunction `F ⊣ G` the unit, from the identity to `F ⊠ G`, and the counit, from
  `G ⊠ F` to the identity, are faithful on the centre of `F`; this uses the associated
  bracketings of the triple composite.
* If the unit identifies a central `s` of `F` with `s'` of `G`, and the counit `s'` with `r` of
  `F`, then `s = r`; this uses the unit constraints as well.
* The action presentation of the regular central algebra of the representations of the group
  of signs as its square is a left and a right unit constraint and is associated with itself;
  the same presentation with the identification of central functors twisted by the action of
  `-1` is none of these. It stops being associated with itself also when one of the two
  inner presentations is twisted.
* The vector spaces at the first of two points and at the second are adjoint in neither order,
  as 1-morphisms between the families on two points and the vector spaces
  (`not_nonempty_centralAdjunction_points`): the centrings separate them.
* Families indexed by `P`, along an injective map `i : P → S` that is not surjective, are
  adjoint to the same families read backwards: the composite on `P` is the identity and the
  one on `S` is not equivalent to the identity (`centralAdjunction_famAlg`). So an adjunction
  between nonzero algebras on different objects need not be an equivalence.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k] {S : SubBrTens k}

attribute [local instance] CentralAlg.Composite.monoidal

/-- The identity 1-morphism of an object is adjoint to itself: the composites are the unit
constraint, unit and counit are identities. -/
theorem nonempty_centralAdjunction_regular (S : SubBrTens k) (X : S.Obj) :
    Nonempty (CentralAdjunction S
      (⟨CentralAlg.regular X.1, S.one_regular X.2⟩ : S.One X X)
      ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) := by
  let R : S.One X X := ⟨CentralAlg.regular X.1, S.one_regular X.2⟩
  let c : CentralAlg.Composite R.1 R.1 R.1 :=
    CentralAlg.Composite.rightUnit R.1 (CentralAlg.Regular.canonical X.1)
  let I : S.Two R R := ⟨CenteredBimod.regular R.1, S.two_regular R.2⟩
  have hZ : Nonempty (CenteredBimod.Composite I.1 I.1 I.1) :=
    ⟨CenteredBimod.Composite.ofLeftAction I.1⟩
  have hH : Nonempty (CenteredBimod.HComposite I.1 I.1 c c I.1) :=
    ⟨PrTensorLemmas.hcompositeRegular c⟩
  exact ⟨
    { GF := R
      compGF := c
      FG := R
      compFG := c
      unit := I
      counit := I
      left_zigzag := ⟨R, c, c, c, c, I, I, I, isAssociatedComposite_rightUnit R.1,
        isLeftUnitComposite_rightUnit_regular X.1, isRightUnitComposite_rightUnit R.1,
        hH, hH, hZ, isEquivalentTwo_refl I⟩
      right_zigzag := ⟨R, c, c, c, c, I, I, I, isAssociatedComposite_rightUnit R.1,
        isRightUnitComposite_rightUnit R.1, isLeftUnitComposite_rightUnit_regular X.1,
        hH, hH, hZ, isEquivalentTwo_refl I⟩ }⟩

/-- In `BrTens` the zero central algebras between any two objects are adjoint, with composites
zero: so adjoints need not be inverse to each other, and the two objects may differ. -/
theorem exists_centralAdjunction_zero (X Y : BrTensCat k) :
    ∃ h : CentralAdjunction (⊤ : SubBrTens k) (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩)
      ⟨CentralAlg.zero X Y, trivial⟩ ⟨CentralAlg.zero Y X, trivial⟩,
      IsZero (𝟙_ h.GF.1.carrier) ∧ IsZero (𝟙_ h.FG.1.carrier) := by
  have hO : ∀ (A B : BrTensCat k) (x : (CentralAlg.zero A B).carrier), IsZero x := fun _ _ x =>
    (IsZero.iff_id_eq_zero x).2 ((PrTensor.subsingleton_hom_moduleCat_punit _ _).elim _ _)
  let F := CentralAlg.zero X Y
  let G := CentralAlg.zero Y X
  let gf := centralCompositeOfIsZero F G (CentralAlg.zero X X) (hO X X) (Or.inl (hO X Y))
  let fg := centralCompositeOfIsZero G F (CentralAlg.zero Y Y) (hO Y Y) (Or.inl (hO Y X))
  refine ⟨
    { GF := ⟨CentralAlg.zero X X, trivial⟩
      compGF := gf
      FG := ⟨CentralAlg.zero Y Y, trivial⟩
      compFG := fg
      unit := ⟨CenteredBimod.zero _ _, trivial⟩
      counit := ⟨CenteredBimod.zero _ _, trivial⟩
      left_zigzag := ⟨⟨F, trivial⟩,
        centralCompositeOfIsZero _ F F (hO X Y) (Or.inr (hO X Y)),
        centralCompositeOfIsZero F _ F (hO X Y) (Or.inl (hO X Y)),
        centralCompositeOfIsZero _ F F (hO X Y) (Or.inr (hO X Y)),
        centralCompositeOfIsZero F _ F (hO X Y) (Or.inl (hO X Y)),
        ⟨CenteredBimod.zero F F, trivial⟩, ⟨CenteredBimod.zero F F, trivial⟩,
        ⟨CenteredBimod.regular F, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, isEquivalentTwo_refl _⟩
      right_zigzag := ⟨⟨G, trivial⟩,
        centralCompositeOfIsZero G _ G (hO Y X) (Or.inl (hO Y X)),
        centralCompositeOfIsZero _ G G (hO Y X) (Or.inr (hO Y X)),
        centralCompositeOfIsZero G _ G (hO Y X) (Or.inl (hO Y X)),
        centralCompositeOfIsZero _ G G (hO Y X) (Or.inr (hO Y X)),
        ⟨CenteredBimod.zero G G, trivial⟩, ⟨CenteredBimod.zero G G, trivial⟩,
        ⟨CenteredBimod.regular G, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, isEquivalentTwo_refl _⟩ },
    hO X X _, hO Y Y _⟩
  all_goals first
    | exact ⟨fun _ _ _ => (hO _ _ _).iso (hO _ _ _), fun _ _ _ => (hO _ _ _).eq_of_src _ _,
        fun _ _ _ _ _ _ => (hO _ _ _).eq_of_src _ _, (hO _ _ _).eq_of_src _ _,
        fun _ _ _ _ => (hO _ _ _).eq_of_src _ _, fun _ _ _ _ => (hO _ _ _).eq_of_src _ _,
        fun _ => (hO _ _ _).eq_of_src _ _⟩
    | exact ⟨fun _ => (hO _ _ _).iso (hO _ _ _), fun _ => (hO _ _ _).eq_of_src _ _,
        fun _ _ => (hO _ _ _).eq_of_src _ _, (hO _ _ _).eq_of_src _ _,
        fun _ _ => (hO _ _ _).eq_of_src _ _⟩
    | exact ⟨hcompositeOfIsZero _ _ _ _ _ (𝟙_ (ModuleCat PUnit)) (CenteredBimod.isZero_zero _ _)
        (Or.inl (CenteredBimod.isZero_zero _ _))⟩
    | exact ⟨hcompositeOfIsZero _ _ _ _ _ (𝟙_ (ModuleCat PUnit)) (CenteredBimod.isZero_zero _ _)
        (Or.inr (CenteredBimod.isZero_zero _ _))⟩
    | exact ⟨centeredCompositeOfIsZero _ _ (CenteredBimod.regular F) (𝟙_ F.carrier) (hO X Y)
        (Or.inl (CenteredBimod.isZero_zero _ _))⟩
    | exact ⟨centeredCompositeOfIsZero _ _ (CenteredBimod.regular G) (𝟙_ G.carrier) (hO Y X)
        (Or.inl (CenteredBimod.isZero_zero _ _))⟩

/-- An adjunction in a sub-4-category is an adjunction in `BrTens`. -/
theorem nonempty_centralAdjunction_top {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S F G) :
    Nonempty (CentralAdjunction (⊤ : SubBrTens k) (X := ⟨X.1, trivial⟩) (Y := ⟨Y.1, trivial⟩)
      ⟨F.1, trivial⟩ ⟨G.1, trivial⟩) := by
  obtain ⟨T, cL, cR, l, r, P, Q, Z, h1, h2, h3, h4, h5, h6, e, -, -⟩ := h.left_zigzag
  obtain ⟨T', cR', cL', r', l', P', Q', Z', h1', h2', h3', h4', h5', h6', e', -, -⟩ :=
    h.right_zigzag
  exact ⟨
    { GF := ⟨h.GF.1, trivial⟩
      compGF := h.compGF
      FG := ⟨h.FG.1, trivial⟩
      compFG := h.compFG
      unit := ⟨h.unit.1, trivial⟩
      counit := ⟨h.counit.1, trivial⟩
      left_zigzag := ⟨⟨T.1, trivial⟩, cL, cR, l, r, ⟨P.1, trivial⟩, ⟨Q.1, trivial⟩,
        ⟨Z.1, trivial⟩, h1, h2, h3, h4, h5, h6, e, trivial, trivial⟩
      right_zigzag := ⟨⟨T'.1, trivial⟩, cR', cL', r', l', ⟨P'.1, trivial⟩, ⟨Q'.1, trivial⟩,
        ⟨Z'.1, trivial⟩, h1', h2', h3', h4', h5', h6', e', trivial, trivial⟩ }⟩

/-- If a right adjoint has zero unit object, so has the left adjoint: the zigzag on the left
adjoint factors through a composite with the right adjoint. -/
theorem isZero_tensorUnit_left_of_adjunction {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S F G) (hG : IsZero (𝟙_ G.1.carrier)) :
    IsZero (𝟙_ F.1.carrier) := by
  obtain ⟨T, cL, cR, l, r, P, Q, Z, -, -, -, -, -, ⟨cZ⟩, hZ⟩ := h.left_zigzag
  have hT : IsZero (𝟙_ T.1.carrier) :=
    isZero_tensorUnit_composite_left cL
      (isZero_tensorUnit_composite_right h.compGF hG)
  exact isZero_of_isEquivalentTwo_regular hZ
    (isZero_of_composite_left cZ (isZero_of_isZero_tensorUnit_right P.1 hT)) _

/-- If a left adjoint has zero unit object, so has the right adjoint. -/
theorem isZero_tensorUnit_right_of_adjunction {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S F G) (hF : IsZero (𝟙_ F.1.carrier)) :
    IsZero (𝟙_ G.1.carrier) := by
  obtain ⟨T, cR, cL, r, l, P, Q, Z, -, -, -, -, -, ⟨cZ⟩, hZ⟩ := h.right_zigzag
  have hT : IsZero (𝟙_ T.1.carrier) :=
    isZero_tensorUnit_composite_left cL
      (isZero_tensorUnit_composite_right h.compFG hF)
  exact isZero_of_isEquivalentTwo_regular hZ
    (isZero_of_composite_left cZ (isZero_of_isZero_tensorUnit_right P.1 hT)) _

/-- The unit matters: if it has only zero objects, so has the left zigzag, and the left
adjoint has zero unit object; through the right zigzag, so has the right adjoint. -/
theorem isZero_tensorUnit_of_isZero_unit {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S F G) (hu : ∀ m : h.unit.1.carrier, IsZero m) :
    IsZero (𝟙_ F.1.carrier) ∧ IsZero (𝟙_ G.1.carrier) := by
  obtain ⟨T, cL, cR, l, r, P, Q, Z, -, -, -, ⟨hP⟩, -, ⟨cZ⟩, hZ⟩ := h.left_zigzag
  obtain ⟨T', cR', cL', r', l', P', Q', Z', -, -, -, ⟨hP'⟩, -, ⟨cZ'⟩, hZ'⟩ := h.right_zigzag
  exact ⟨isZero_of_isEquivalentTwo_regular hZ
      (isZero_of_composite_left cZ (isZero_of_hcomposite_left hP hu)) _,
    isZero_of_isEquivalentTwo_regular hZ'
      (isZero_of_composite_left cZ' (isZero_of_hcomposite_right hP' hu)) _⟩

/-- The counit matters: if it has only zero objects, then both adjoints have zero unit
objects. -/
theorem isZero_tensorUnit_of_isZero_counit {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S F G) (hv : ∀ m : h.counit.1.carrier, IsZero m) :
    IsZero (𝟙_ F.1.carrier) ∧ IsZero (𝟙_ G.1.carrier) := by
  obtain ⟨T, cL, cR, l, r, P, Q, Z, -, -, -, -, ⟨hQ⟩, ⟨cZ⟩, hZ⟩ := h.left_zigzag
  obtain ⟨T', cR', cL', r', l', P', Q', Z', -, -, -, -, ⟨hQ'⟩, ⟨cZ'⟩, hZ'⟩ := h.right_zigzag
  exact ⟨isZero_of_isEquivalentTwo_regular hZ
      (isZero_of_composite_right cZ (isZero_of_hcomposite_right hQ hv)) _,
    isZero_of_isEquivalentTwo_regular hZ'
      (isZero_of_composite_right cZ' (isZero_of_hcomposite_left hQ' hv)) _⟩

/-- The identity of vector spaces has no adjoint with zero unit object: the zero central algebra
is neither a right nor a left adjoint of it, in any sub-4-category containing both. -/
theorem not_nonempty_centralAdjunction_zero (S : SubBrTens k) {X : S.Obj}
    (hX : ¬ IsZero (𝟙_ X.1.carrier)) (hz : S.one (CentralAlg.zero X.1 X.1)) :
    ¬ Nonempty (CentralAdjunction S
        (⟨CentralAlg.regular X.1, S.one_regular X.2⟩ : S.One X X)
        ⟨CentralAlg.zero X.1 X.1, hz⟩) ∧
      ¬ Nonempty (CentralAdjunction S (⟨CentralAlg.zero X.1 X.1, hz⟩ : S.One X X)
        ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) :=
  have h0 : IsZero (𝟙_ (CentralAlg.zero X.1 X.1).carrier) :=
    (IsZero.iff_id_eq_zero _).2 ((PrTensor.subsingleton_hom_moduleCat_punit _ _).elim _ _)
  ⟨fun ⟨h⟩ => hX (isZero_tensorUnit_left_of_adjunction h h0),
    fun ⟨h⟩ => hX (isZero_tensorUnit_right_of_adjunction h h0)⟩

/-- In `BrTens` the identity of vector spaces is adjoint to itself and not to the zero central
algebra, on either side. -/
theorem centralAdjunction_vect (k : Type u) [Field k] :
    Nonempty (CentralAdjunction (⊤ : SubBrTens k) (X := ⟨BrTensCat.vect k, trivial⟩)
        (Y := ⟨BrTensCat.vect k, trivial⟩) ⟨CentralAlg.regular _, trivial⟩
        ⟨CentralAlg.regular _, trivial⟩) ∧
      ¬ Nonempty (CentralAdjunction (⊤ : SubBrTens k) (X := ⟨BrTensCat.vect k, trivial⟩)
        (Y := ⟨BrTensCat.vect k, trivial⟩) ⟨CentralAlg.regular _, trivial⟩
        ⟨CentralAlg.zero _ _, trivial⟩) ∧
      ¬ Nonempty (CentralAdjunction (⊤ : SubBrTens k) (X := ⟨BrTensCat.vect k, trivial⟩)
        (Y := ⟨BrTensCat.vect k, trivial⟩) ⟨CentralAlg.zero _ _, trivial⟩
        ⟨CentralAlg.regular _, trivial⟩) :=
  ⟨nonempty_centralAdjunction_regular ⊤ _,
    not_nonempty_centralAdjunction_zero ⊤ (X := ⟨BrTensCat.vect k, trivial⟩)
      (PrTensorLemmas.not_isZero_tensorUnit_moduleCat k) trivial⟩

section Centre

open TensorCat (unitActMul unitEndMap IsCentralUnitEnd)

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

/-- Handedness and associativity: in an adjunction `F ⊣ G` a central endomorphism of the unit
object of `F` whose image in `F ⊠ G` kills the unit from the right, or whose image in `G ⊠ F`
kills the counit from the left, is zero. -/
theorem eq_zero_of_central_unitEnd_kills {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S F G) {s : 𝟙_ F.1.carrier ⟶ 𝟙_ F.1.carrier}
    (hs : IsCentralUnitEnd s) :
    ((∀ m : h.unit.1.carrier, unitActMul (unitEndMap (Functor.uncurry.obj
          h.compGF.balanced.functor) (Prod.mkHom s (𝟙 (𝟙_ G.1.carrier)))) m = 0) → s = 0) ∧
      ((∀ n : h.counit.1.carrier, unitActLeft (unitEndMap (Functor.uncurry.obj
          h.compFG.balanced.functor) (Prod.mkHom (𝟙 (𝟙_ G.1.carrier)) s)) n = 0) → s = 0) :=
  ⟨eq_zero_of_unitActMul_unit h hs, eq_zero_of_unitActLeft_counit h hs⟩

/-- The unit constraints: in an adjunction `F ⊣ G`, central endomorphisms `s` and `r` of the unit
object of `F` and one `s'` of that of `G` with `(s, 1)`, `(1, s')` alike on the unit and
`(s', 1)`, `(1, r)` alike on the counit are related by `s = r`. -/
theorem eq_of_central_unitEnd_identified_unit_counit {X Y : S.Obj} {F : S.One X Y}
    {G : S.One Y X} (h : CentralAdjunction S F G) {s r : 𝟙_ F.1.carrier ⟶ 𝟙_ F.1.carrier}
    (hs : IsCentralUnitEnd s) (hr : IsCentralUnitEnd r) (s' : 𝟙_ G.1.carrier ⟶ 𝟙_ G.1.carrier)
    (hu : ∀ m : h.unit.1.carrier,
      unitActMul (unitEndMap (Functor.uncurry.obj h.compGF.balanced.functor)
          (Prod.mkHom s (𝟙 (𝟙_ G.1.carrier)))) m =
        unitActMul (unitEndMap (Functor.uncurry.obj h.compGF.balanced.functor)
          (Prod.mkHom (𝟙 (𝟙_ F.1.carrier)) s')) m)
    (hv : ∀ n : h.counit.1.carrier,
      unitActLeft (unitEndMap (Functor.uncurry.obj h.compFG.balanced.functor)
          (Prod.mkHom s' (𝟙 (𝟙_ F.1.carrier)))) n =
        unitActLeft (unitEndMap (Functor.uncurry.obj h.compFG.balanced.functor)
          (Prod.mkHom (𝟙 (𝟙_ G.1.carrier)) r)) n) :
    s = r :=
  eq_of_central_unitEnd_identified h hs hr s' hu hv

end Centre

section Twist

open PrTensorLemmas

attribute [local instance] isMonoidal_regular_centralAut isMonoidal_regular_centralAutRight

/-- The automorphism of the regular central functor of representations of a commutative group
given by `g` is trivial at the pairs `(𝟙, b)`. -/
theorem centralAut_app_unit (k : Type u) [Field k] {G : Type} [CommGroup G] (g : G)
    (b : (repBrTensCat k G).bop.carrier) :
    ((CentralAlg.regular (repBrTensCat k G)).functorAutOfLeft
        (actionCentralAut (ModuleCat.{u} k) g)).hom.app
      (𝟙_ (repBrTensCat k G).carrier, b) = 𝟙 _ := by
  have := isMonoidal_actionCentralAut (V := ModuleCat.{u} k) g
  have h : (actionCentralAut (ModuleCat.{u} k) g).hom.app (𝟙_ (Action (ModuleCat.{u} k) G)) =
      𝟙 _ := by
    simpa using NatTrans.IsMonoidal.unit (τ := (actionCentralAut (ModuleCat.{u} k) g).hom)
  exact (congrArg (fun t => (CentralAlg.regular (repBrTensCat k G)).functor.map
    (Prod.mkHom t (𝟙 b))) h).trans ((CentralAlg.regular _).functor.map_id _)

/-- The twisted action presentation is no right unit constraint; the untwisted one is. -/
theorem not_isRightUnitComposite_twist (k : Type u) [Field k] :
    IsRightUnitComposite (F := CentralAlg.regular (repBrTensCat k ℤˣ))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ))) ∧
    ¬ IsRightUnitComposite (F := CentralAlg.regular (repBrTensCat k ℤˣ))
      (twistComposite (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
        ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
          (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ)))) := by
  refine ⟨isRightUnitComposite_rightUnit _, fun h => ?_⟩
  exact centralAut_hom_ne_id k (g := (-1 : ℤˣ)) (by decide) (NatTrans.ext (funext
    (aut_app_eq_id_of_isRightUnitComposite _
      ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
        (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ))) (centralAut_app_unit k _)
      (isRightUnitComposite_rightUnit _) h)))

/-- The twisted action presentation is no left unit constraint; the untwisted one is. -/
theorem not_isLeftUnitComposite_twist (k : Type u) [Field k] :
    IsLeftUnitComposite (F := CentralAlg.regular (repBrTensCat k ℤˣ))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ))) ∧
    ¬ IsLeftUnitComposite (F := CentralAlg.regular (repBrTensCat k ℤˣ))
      (twistComposite (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
        ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
          (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ)))) := by
  refine ⟨isLeftUnitComposite_rightUnit_regular _, fun h => ?_⟩
  exact centralAut_hom_ne_id k (g := (-1 : ℤˣ)) (by decide) (NatTrans.ext (funext
    (aut_app_eq_id_of_isLeftUnitComposite _
      ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
        (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ))) (centralAut_app_unit k _)
      (isLeftUnitComposite_rightUnit_regular _) h)))

/-- The action presentations are associated; with the last one twisted they are not. -/
theorem not_isAssociatedComposite_twist (k : Type u) [Field k] :
    IsAssociatedComposite
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ))) ∧
    ¬ IsAssociatedComposite
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (twistComposite (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
        ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
          (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ)))) := by
  refine ⟨isAssociatedComposite_rightUnit _, fun h => ?_⟩
  exact centralAut_hom_ne_id k (g := (-1 : ℤˣ)) (by decide) (NatTrans.ext (funext
    (aut_app_eq_id_of_isAssociatedComposite _ _ _ _
      ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
        (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ))) (centralAut_app_unit k _)
      (isAssociatedComposite_rightUnit _) h)))

/-- The automorphism of the regular central functor of representations of a commutative group
given by `g` on the second factor is trivial at the pairs `(a, 𝟙)`. -/
theorem centralAutRight_app_unit (k : Type u) [Field k] {G : Type} [CommGroup G] (g : G)
    (a : (repBrTensCat k G).carrier) :
    (functorAutOfRight (CentralAlg.regular (repBrTensCat k G))
        (actionCentralAut (ModuleCat.{u} k) g)).hom.app
      (a, 𝟙_ (repBrTensCat k G).bop.carrier) = 𝟙 _ := by
  have := isMonoidal_actionCentralAut (V := ModuleCat.{u} k) g
  have h : (actionCentralAut (ModuleCat.{u} k) g).hom.app (𝟙_ (Action (ModuleCat.{u} k) G)) =
      𝟙 _ := by
    simpa using NatTrans.IsMonoidal.unit (τ := (actionCentralAut (ModuleCat.{u} k) g).hom)
  exact (congrArg (fun t => (CentralAlg.regular (repBrTensCat k G)).functor.map
    (Prod.mkHom (𝟙 a) t)) h).trans ((CentralAlg.regular _).functor.map_id _)

/-- With one of the inner presentations twisted the action presentations are no longer
associated: the balancings see the twist. -/
theorem not_isAssociatedComposite_innerTwist (k : Type u) [Field k] :
    IsAssociatedComposite
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ))) ∧
    ¬ IsAssociatedComposite
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (twistComposite (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
        ((CentralAlg.regular (repBrTensCat k ℤˣ)).functorAutOfLeft
          (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ))))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ))) ∧
    ¬ IsAssociatedComposite
      (twistComposite (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
        (functorAutOfRight (CentralAlg.regular (repBrTensCat k ℤˣ))
          (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ))))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ)))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular (repBrTensCat k ℤˣ))
        (CentralAlg.Regular.canonical (repBrTensCat k ℤˣ))) := by
  refine ⟨isAssociatedComposite_rightUnit _, fun h => ?_, fun h => ?_⟩
  · have := aut_left_eq_id_of_isAssociatedComposite _ (centralAut_app_unit k _)
      (isLeftUnitComposite_rightUnit_regular _) (isAssociatedComposite_rightUnit _) h
      (functionRep k ℤˣ)
    exact regularFunctor_map_mkHom_ne_id (Action (ModuleCat.{u} k) ℤˣ) _
      (actionCentralAut_hom_app_functionRep_ne_id k ℤˣ (z := (-1 : ℤˣ)) (by decide)) this
  · have := aut_right_eq_id_of_isAssociatedComposite _ (centralAutRight_app_unit k _)
      (isRightUnitComposite_rightUnit _) (isAssociatedComposite_rightUnit _) h
      (functionRep k ℤˣ)
    refine actionCentralAut_hom_app_functionRep_ne_id k ℤˣ (z := (-1 : ℤˣ)) (by decide) ?_
    have h' : 𝟙_ (Action (ModuleCat.{u} k) ℤˣ) ◁
        (actionCentralAut (ModuleCat.{u} k) (-1 : ℤˣ)).hom.app (functionRep k ℤˣ) = 𝟙 _ :=
      (MonoidalCategory.id_tensorHom _ _).symm.trans (congrArg Center.Hom.f this)
    exact eq_id_of_whiskerLeft_unit (Iso.refl _) h'

end Twist

section Separated

/-! ### Centrings -/

/-- An endomorphism `s` of the unit of the object killed by one adjoint and not moved by the other
kills the unit of an adjunction `F ⊣ G`, so `F` is then zero. -/
theorem isZero_tensorUnit_of_separated_left {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S F G) {s : 𝟙_ X.1.carrier ⟶ 𝟙_ X.1.carrier}
    (hF : (F.1.functor.map (Prod.mkHom s (𝟙 (𝟙_ Y.1.bop.carrier)))).f = 0)
    (hG : (G.1.functor.map
      (Prod.mkHom (𝟙 (𝟙_ Y.1.carrier)) (s : 𝟙_ X.1.bop.carrier ⟶ 𝟙_ X.1.bop.carrier))).f = 𝟙 _) :
    IsZero (𝟙_ F.1.carrier) := by
  have hs := regular_map_unit_left_eq_right (A := X.1) s
  obtain ⟨e₀, e₁⟩ := composite_map_unit h.compGF hF hG
  exact (isZero_tensorUnit_of_isZero_unit h fun m => isZero_of_centering_target h.unit.1 hs e₀ e₁
    ((Center.forget _).mapIso (Functor.Monoidal.εIso h.GF.1.functor)).symm m).1

/-- An endomorphism `s` of the unit of the object killed by one adjoint and not moved by the other
kills the counit of an adjunction `G ⊣ F`, so `F` is then zero. -/
theorem isZero_tensorUnit_of_separated_right {X Y : S.Obj} {F : S.One X Y} {G : S.One Y X}
    (h : CentralAdjunction S G F) {s : 𝟙_ X.1.carrier ⟶ 𝟙_ X.1.carrier}
    (hF : (F.1.functor.map (Prod.mkHom s (𝟙 (𝟙_ Y.1.bop.carrier)))).f = 0)
    (hG : (G.1.functor.map
      (Prod.mkHom (𝟙 (𝟙_ Y.1.carrier)) (s : 𝟙_ X.1.bop.carrier ⟶ 𝟙_ X.1.bop.carrier))).f = 𝟙 _) :
    IsZero (𝟙_ F.1.carrier) := by
  have hs := regular_map_unit_left_eq_right (A := X.1) s
  obtain ⟨e₀, e₁⟩ := composite_map_unit h.compFG hF hG
  exact (isZero_tensorUnit_of_isZero_counit h fun m => isZero_of_centering_source h.counit.1 hs
    e₀ e₁ ((Center.forget _).mapIso (Functor.Monoidal.εIso h.FG.1.functor)).symm m).2

end Separated

section Points

open FamilyDual

attribute [local instance] famPreadditive famLinear

/-- The vector spaces at the first of two points and at the second, as 1-morphisms between the
families on two points and the vector spaces, are adjoint in neither order: only the centrings
tell them from an adjoint pair. -/
theorem not_nonempty_centralAdjunction_points (k : Type u) [Field k] :
    let X : (⊤ : SubBrTens k).Obj := ⟨famBr k (ULift.{u} Bool), trivial⟩
    let Y : (⊤ : SubBrTens k).Obj := ⟨BrTensCat.vect k, trivial⟩
    let F : (⊤ : SubBrTens k).One X Y :=
      ⟨famAlgRight fun _ : PUnit.{u + 1} => ULift.up true, trivial⟩
    let G : (⊤ : SubBrTens k).One Y X :=
      ⟨famAlgLeft fun _ : PUnit.{u + 1} => ULift.up false, trivial⟩
    ¬ Nonempty (CentralAdjunction ⊤ F G) ∧ ¬ Nonempty (CentralAdjunction ⊤ G F) := by
  intro X Y F G
  let s : 𝟙_ (Fam k (ULift.{u} Bool)) ⟶ 𝟙_ (Fam k (ULift.{u} Bool)) :=
    fun b => if b.down = true then 0 else 𝟙 (𝟙_ (ModuleCat.{u} k))
  have hF : (F.1.functor.map (Prod.mkHom s (𝟙 (𝟙_ Y.1.bop.carrier)))).f = 0 := funext fun _ => by
    change (if (true = true) then (0 : 𝟙_ (ModuleCat.{u} k) ⟶ _) else 𝟙 _) ⊗ₘ 𝟙 _ = 0
    simp only [if_true]
    exact MonoidalPreadditive.zero_tensor (C := ModuleCat.{u} k) (𝟙 (𝟙_ (ModuleCat.{u} k)))
  have hG : (G.1.functor.map
      (Prod.mkHom (𝟙 (𝟙_ Y.1.carrier)) (s : 𝟙_ X.1.bop.carrier ⟶ 𝟙_ X.1.bop.carrier))).f = 𝟙 _ :=
    funext fun _ => by
      change 𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ
        (if (false = true) then (0 : 𝟙_ (ModuleCat.{u} k) ⟶ _) else 𝟙 _) = 𝟙 _
      simp only [Bool.false_eq_true, if_false]
      exact id_tensorHom_id _ _
  have hne : ¬ IsZero (𝟙_ F.1.carrier) := fun h => by
    have h1 : 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 :=
      congrFun ((IsZero.iff_id_eq_zero _).1 h) PUnit.unit
    exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k ((IsZero.iff_id_eq_zero _).2 h1)
  exact ⟨fun ⟨h⟩ => hne (isZero_tensorUnit_of_separated_left h hF hG),
    fun ⟨h⟩ => hne (isZero_tensorUnit_of_separated_right h hF hG)⟩

end Points

section Families

open FamilyDual

attribute [local instance] famPreadditive famLinear

/-- The families along a map that misses an index, a central algebra on both sides, are not
equivalent to the identity: they kill the indicator of that index. -/
theorem not_isEquivalentOne_famAlg {P S : Type u} (i : P → S) (hi : ¬ Function.Surjective i) :
    ¬ IsEquivalentOne (⊤ : SubBrTens k) (X := ⟨famBr k S, trivial⟩) (Y := ⟨famBr k S, trivial⟩)
      ⟨famAlg i i, trivial⟩ ⟨CentralAlg.regular _, trivial⟩ := by
  classical
  obtain ⟨s₀, hs⟩ : ∃ s₀, ∀ p, i p ≠ s₀ := by simpa [Function.Surjective] using hi
  intro h
  let e : 𝟙_ (famBr k S).carrier ⟶ 𝟙_ (famBr k S).carrier := fun s => if s = s₀ then 𝟙 _ else 0
  have h0 : ((famAlg (k := k) i i).functor.map
      (Prod.mkHom e (𝟙 (𝟙_ (famBr k S).bop.carrier)))).f = 0 := funext fun p => by
    change e (i p) ⊗ₘ 𝟙 _ = 0
    simp [e, hs p]
  have h2 := congrFun (eq_zero_of_regular ((map_eq_zero_iff_of_isEquivalentOne h _).1 h0)) s₀
  simp only [e, if_pos] at h2
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k ((IsZero.iff_id_eq_zero _).2 h2)

/-- Families along an injective map `i : P → S` that is not surjective are adjoint to the same
families read backwards, and are not invertible: the composite on `S` is the families on `P`
along `i` twice, which is not the identity, and the composite on `P` is the identity. -/
theorem centralAdjunction_famAlg {P S : Type u} (i : P → S) (hi : Function.Injective i)
    (hs : ¬ Function.Surjective i) :
    ∃ h : CentralAdjunction (⊤ : SubBrTens k) (X := ⟨famBr k S, trivial⟩)
        (Y := ⟨famBr k P, trivial⟩) ⟨famAlg i id, trivial⟩ ⟨famAlg id i, trivial⟩,
      h.GF.1 = famAlg i i ∧ h.FG.1 = CentralAlg.regular (famBr k P) ∧
        ¬ IsEquivalentOne (⊤ : SubBrTens k) h.GF ⟨CentralAlg.regular _, trivial⟩ := by
  obtain ⟨h, hGF, hFG⟩ := FamilyDual.exists_centralAdjunction (k := k) hi
  refine ⟨h, hGF, hFG, fun e => not_isEquivalentOne_famAlg (k := k) i hs ?_⟩
  have he : h.GF = ⟨famAlg i i, trivial⟩ := Subtype.ext hGF
  exact he ▸ e

/-- One point among two: a nonzero adjunction between different objects, not invertible. -/
theorem exists_centralAdjunction_point (k : Type u) [Field k] :
    let i : PUnit.{u + 1} → ULift.{u} Bool := fun _ => ⟨true⟩
    ∃ h : CentralAdjunction (⊤ : SubBrTens k) (X := ⟨famBr k (ULift.{u} Bool), trivial⟩)
        (Y := ⟨famBr k PUnit.{u + 1}, trivial⟩) ⟨famAlg i id, trivial⟩ ⟨famAlg id i, trivial⟩,
      h.GF.1 = famAlg i i ∧ h.FG.1 = CentralAlg.regular (famBr k PUnit.{u + 1}) ∧
        ¬ IsEquivalentOne (⊤ : SubBrTens k) h.GF ⟨CentralAlg.regular _, trivial⟩ :=
  centralAdjunction_famAlg _ (fun _ _ _ => rfl) fun h => nomatch (h ⟨false⟩).choose_spec

end Families

end BraidedDualizability
