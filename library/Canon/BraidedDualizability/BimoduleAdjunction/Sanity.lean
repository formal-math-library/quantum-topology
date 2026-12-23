/-
Tests for adjunctions of centered bimodule categories in a sub-4-category.
-/
import Canon.BraidedDualizability.BimoduleAdjunction
import Canon.BraidedDualizability.SubEquivalence.Sanity
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.PointUniversality
import Canon.Lemmas.BraidedDualizability.FamilyBimoduleAdjunction.Adjunction
import Canon.Lemmas.BraidedDualizability.RegularAssociator
import Canon.Lemmas.BraidedDualizability.TwistedUnitComposite
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.BraidedDualizability.ZeroCollapse
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.ZeroCentered

/-!
# Tests for adjunctions of centered bimodule categories

* The actions present the unit constraints, and exchanging two indices after either action
  gives presentations that do not (`exists_not_isLeftUnitBimodComposite`,
  `exists_not_isRightUnitBimodComposite`). So does the tensor product with left lineators
  twisted by a monoidal automorphism of the identity other than the identity
  (`eq_id_of_isLeftUnitBimodComposite_twisted`, and the mirror statement
  `eq_id_of_isRightUnitBimodComposite_twisted`).
* An adjunction in a sub-4-category is one in `BrTens`; in `BrFus` its functors preserve compact
  objects.
* In an adjunction the counit pairs the two sides without null objects: an object of the left
  adjoint that the counit pairs to zero with every object of the right adjoint is zero, and
  conversely. This uses both zigzags with their associativity equivalences.
* If the unit has only zero values, so have both sides.
* If the unit sends the unit object to a pure object, the zigzags compute every object
  (`nonempty_iso_zigzag_of_unit_pure`).
* The identity 2-morphism of every 1-morphism is adjoint to itself, and to no zero bimodule
  category unless its algebra is zero.
* Families along an injective map of indices that misses one are left adjoint to the same
  families read backwards, and the composite is not the identity; so adjoints need not be
  inverse (`bimoduleAdjunction_families`).
* One point at the first and at the second of two indices are not adjoint, though the underlying
  categories are those of an adjoint pair (`not_nonempty_bimoduleAdjunction_points`): the two
  sides must match through the unit.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : S.Obj} {C D : S.One X Y}
  {M : S.Two C D} {N : S.Two D C}

/-- An adjunction in a sub-4-category is an adjunction in `BrTens`. -/
theorem nonempty_bimoduleAdjunction_top (h : BimoduleAdjunction S M N) :
    Nonempty (BimoduleAdjunction (⊤ : SubBrTens k) (X := ⟨X.1, trivial⟩) (Y := ⟨Y.1, trivial⟩)
      (C := ⟨C.1, trivial⟩) (D := ⟨D.1, trivial⟩) ⟨M.1, trivial⟩ ⟨N.1, trivial⟩) := by
  obtain ⟨l, r, P, Q, cP, cQ, h₁, a, h₂, hl, hr, e₁, ea, -, -, e₂, z⟩ := h.left_zigzag
  obtain ⟨r', l', P', Q', cP', cQ', h₁', a', h₂', hr', hl', e₁', ea', -, -, e₂', z'⟩ :=
    h.right_zigzag
  exact ⟨
    { MN := ⟨h.MN.1, trivial⟩
      compMN := h.compMN
      NM := ⟨h.NM.1, trivial⟩
      compNM := h.compNM
      unit := ⟨h.unit.1, trivial⟩
      counit := ⟨h.counit.1, trivial⟩
      left_zigzag := ⟨l, r, ⟨P.1, trivial⟩, ⟨Q.1, trivial⟩, cP, cQ, ⟨h₁.1, trivial⟩, a,
        ⟨h₂.1, trivial⟩, hl, hr, e₁, ea, trivial, trivial, e₂, z⟩
      right_zigzag := ⟨r', l', ⟨P'.1, trivial⟩, ⟨Q'.1, trivial⟩, cP', cQ', ⟨h₁'.1, trivial⟩, a',
        ⟨h₂'.1, trivial⟩, hr', hl', e₁', ea', trivial, trivial, e₂', z'⟩ }⟩

/-- In `BrFus` all functors of an adjunction can be taken to preserve compact objects: the
unit, the counit, and both functors of the equivalence of the two triple composites. -/
theorem bimoduleAdjunction_preservesCompactObjects (hS : S.IsBrFus)
    (h : BimoduleAdjunction S M N) :
    PreservesCompactObjects h.unit.1.toHom.toBimoduleFunctor.toFunctor ∧
      PreservesCompactObjects h.counit.1.toHom.toBimoduleFunctor.toFunctor ∧
      ∃ P Q : S.Two C D, Nonempty (CenteredBimod.Composite h.MN.1 M.1 P.1) ∧
        Nonempty (CenteredBimod.Composite M.1 h.NM.1 Q.1) ∧ IsEquivalentTwo S P Q := by
  obtain ⟨_, _, P, Q, cP, cQ, _, a, _, -, -, -, -, h₁, h₂, -⟩ := h.left_zigzag
  exact ⟨(hS.2.2.2.2 (M := ⟨_, S.two_regular C.2⟩) (N := h.MN) h.unit.1).1 h.unit.2,
    (hS.2.2.2.2 (M := h.NM) (N := ⟨_, S.two_regular D.2⟩) h.counit.1).1 h.counit.2,
    P, Q, ⟨cP⟩, ⟨cQ⟩, a, h₁, h₂⟩

/-- The two actions present the unit constraints of the composition of bimodule categories. -/
theorem isUnitBimodComposite_actions {A B : TensCat k} (M : BimodCatB A B) :
    IsLeftUnitBimodComposite (BimodCatB.Composite.ofLeftAction M) ∧
      IsRightUnitBimodComposite (BimodCatB.Composite.ofRightAction M) :=
  ⟨isLeftUnitBimodComposite_ofLeftAction M, isRightUnitBimodComposite_ofRightAction M⟩

section Pairing

variable {A B : BrTensCat k} {F G : CentralAlg A B}

/-- The underlying functor of a centered bimodule functor is cocontinuous linear. -/
theorem isCocontinuousLinear_hom {P P' : CenteredBimod F G} (H : P ⟶ P') :
    IsCocontinuousLinear k H.toHom.toBimoduleFunctor.toFunctor :=
  ⟨H.toHom.toBimoduleFunctor.isRightExactLinear.1,
    H.toHom.toBimoduleFunctor.isRightExactLinear.2.1, H.toHom.preservesColimits⟩

/-- A cocontinuous linear functor out of a composite that kills the pure objects kills all. -/
theorem isZero_obj_of_forall_pure {E : CentralAlg A B} {P : CenteredBimod F G}
    {P' : CenteredBimod G E} {W : CenteredBimod F E} (c : CenteredBimod.Composite P P' W)
    {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] {H : W.carrier ⥤ L} (hH : IsCocontinuousLinear k H)
    (hz : ∀ (p : P.carrier) (p' : P'.carrier),
      IsZero (H.obj ((c.toComposite.functor.functor.obj p).obj p'))) (w : W.carrier) :
    IsZero (H.obj w) :=
  (IsZero.iff_id_eq_zero _).2 (congrArg (fun t : H ⟶ H => t.app w)
    (c.toComposite.isRelativeDeligneKellyProduct.natTrans_ext hH hH (𝟙 H) 0
      fun p p' => (hz p p').eq_of_src _ _))

/-- The components of an isomorphism of centered bimodule functors. -/
def isoApp {P P' : CenteredBimod F G} {H H' : P ⟶ P'} (η : H ≅ H') (p : P.carrier) :
    H.toHom.toBimoduleFunctor.toFunctor.obj p ≅ H'.toHom.toBimoduleFunctor.toFunctor.obj p where
  hom := η.hom.1.app p
  inv := η.inv.1.app p
  hom_inv_id := congrArg (fun t => t.1.app p) η.hom_inv_id
  inv_hom_id := congrArg (fun t => t.1.app p) η.inv_hom_id

/-- An object of the left adjoint that the counit pairs to zero with every object of the right
adjoint is a zero object. -/
theorem isZero_left_of_counit_pairing (h : BimoduleAdjunction S M N) (m : M.1.carrier)
    (hm : ∀ n : N.1.carrier, IsZero (h.counit.1.toHom.toBimoduleFunctor.toFunctor.obj
      ((h.compNM.toComposite.functor.functor.obj n).obj m))) : IsZero m := by
  obtain ⟨l, r, P, Q, cP, cQ, h₁, a, h₂, ⟨el, -⟩, ⟨er, -⟩, ⟨e₁, -⟩, ⟨-, -, -, -, e, -⟩, -, -,
    ⟨e₂, -⟩, ⟨z⟩⟩ := h.left_zigzag
  have := M.1.toBimodCatB.isLocallyPresentable
  let H := cP.toComposite.functor.functor.flip.obj m ⋙
    a.hom.toHom.toBimoduleFunctor.toFunctor ⋙ h₂.1.toHom.toBimoduleFunctor.toFunctor
  have hH : IsCocontinuousLinear k H :=
    (cP.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 m).comp k
      ((isCocontinuousLinear_hom a.hom).comp k (isCocontinuousLinear_hom h₂.1))
  have hW : ∀ w, IsZero (H.obj w) := fun w => isZero_obj_of_forall_pure h.compMN hH
    (fun m' n => by
      have hc := (isCocontinuousLinear_hom h₂.1).1
      refine IsZero.of_iso ?_ (h₂.1.toHom.toBimoduleFunctor.toFunctor.mapIso (e m' n m) ≪≫
        e₂ m' ((h.compNM.toComposite.functor.functor.obj n).obj m) ≪≫ er m' _)
      have := (M.1.toBimodCatB.rightAction_bilinear.2 m').1
      exact ((MonoidalRightAction.curriedAction D.1.carrier M.1.carrier).flip.obj
        m').map_isZero (hm n)) w
  exact ((hW _).of_iso ((a.hom ≫ h₂.1).toHom.toBimoduleFunctor.toFunctor.mapIso
    (h₁.1.toHom.toBimoduleFunctor.toFunctor.mapIso ((λₗ m).symm ≪≫ (el (𝟙_ C.1.carrier) m).symm) ≪≫
      e₁ (𝟙_ C.1.carrier) m))).of_iso
    (isoApp z m).symm

/-- An object of the right adjoint that the counit pairs to zero with every object of the left
adjoint is a zero object. -/
theorem isZero_right_of_counit_pairing (h : BimoduleAdjunction S M N) (n : N.1.carrier)
    (hn : ∀ m : M.1.carrier, IsZero (h.counit.1.toHom.toBimoduleFunctor.toFunctor.obj
      ((h.compNM.toComposite.functor.functor.obj n).obj m))) : IsZero n := by
  obtain ⟨r, l, P, Q, cP, cQ, h₁, a, h₂, ⟨er, -⟩, ⟨el, -⟩, ⟨e₁, -⟩, ⟨-, -, -, -, e, -⟩, -, -,
    ⟨e₂, -⟩, ⟨z⟩⟩ := h.right_zigzag
  have := N.1.toBimodCatB.isLocallyPresentable
  let H := cP.toComposite.functor.functor.obj n ⋙
    a.inv.toHom.toBimoduleFunctor.toFunctor ⋙ h₂.1.toHom.toBimoduleFunctor.toFunctor
  have hH : IsCocontinuousLinear k H :=
    (cP.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 n).comp k
      ((isCocontinuousLinear_hom a.inv).comp k (isCocontinuousLinear_hom h₂.1))
  have hW : ∀ w, IsZero (H.obj w) := fun w => isZero_obj_of_forall_pure h.compMN hH
    (fun m n' => by
      refine IsZero.of_iso ?_ (h₂.1.toHom.toBimoduleFunctor.toFunctor.mapIso
          (a.inv.toHom.toBimoduleFunctor.toFunctor.mapIso (e n m n').symm ≪≫
            (isoApp a.unit
              ((cQ.toComposite.functor.functor.obj
                ((h.compNM.toComposite.functor.functor.obj n).obj m)).obj n')).symm) ≪≫
        e₂ ((h.compNM.toComposite.functor.functor.obj n).obj m) n' ≪≫ el _ n')
      have := (N.1.toBimodCatB.leftAction_bilinear.2 n').1
      exact ((MonoidalLeftAction.curriedAction D.1.carrier N.1.carrier).flip.obj
        n').map_isZero (hn m)) w
  exact ((hW _).of_iso ((a.inv ≫ h₂.1).toHom.toBimoduleFunctor.toFunctor.mapIso
    (h₁.1.toHom.toBimoduleFunctor.toFunctor.mapIso ((ρᵣ n).symm ≪≫ (er n (𝟙_ C.1.carrier)).symm) ≪≫
      e₁ n (𝟙_ C.1.carrier)))).of_iso
    (isoApp z n).symm

/-- If the unit of an adjunction has only zero values, both sides have only zero objects. -/
theorem isZero_of_isZero_unit (h : BimoduleAdjunction S M N)
    (hu : ∀ c : C.1.carrier, IsZero (h.unit.1.toHom.toBimoduleFunctor.toFunctor.obj c)) :
    (∀ m : M.1.carrier, IsZero m) ∧ ∀ n : N.1.carrier, IsZero n := by
  obtain ⟨l, r, P, Q, cP, cQ, h₁, a, h₂, ⟨el, -⟩, -, ⟨e₁, -⟩, -, -, -, -, ⟨z⟩⟩ := h.left_zigzag
  obtain ⟨r', l', P', Q', cP', cQ', h₁', a', h₂', ⟨er', -⟩, -, ⟨e₁', -⟩, -, -, -, -, ⟨z'⟩⟩ :=
    h.right_zigzag
  constructor
  · intro m
    have := (cP.toComposite.functor.isRightExactBilinear.2 m).1
    have := (isCocontinuousLinear_hom (a.hom ≫ h₂.1)).1
    have h0 := (cP.toComposite.functor.functor.flip.obj m).map_isZero (hu (𝟙_ C.1.carrier))
    exact (((a.hom ≫ h₂.1).toHom.toBimoduleFunctor.toFunctor.map_isZero h0).of_iso
      ((a.hom ≫ h₂.1).toHom.toBimoduleFunctor.toFunctor.mapIso
        (h₁.1.toHom.toBimoduleFunctor.toFunctor.mapIso
            ((λₗ m).symm ≪≫ (el (𝟙_ C.1.carrier) m).symm) ≪≫
          e₁ (𝟙_ C.1.carrier) m))).of_iso (isoApp z m).symm
  · intro n
    have := (cP'.toComposite.functor.isRightExactBilinear.1 n).1
    have := (isCocontinuousLinear_hom (a'.inv ≫ h₂'.1)).1
    have h0 := (cP'.toComposite.functor.functor.obj n).map_isZero (hu (𝟙_ C.1.carrier))
    exact (((a'.inv ≫ h₂'.1).toHom.toBimoduleFunctor.toFunctor.map_isZero h0).of_iso
      ((a'.inv ≫ h₂'.1).toHom.toBimoduleFunctor.toFunctor.mapIso
        (h₁'.1.toHom.toBimoduleFunctor.toFunctor.mapIso
            ((ρᵣ n).symm ≪≫ (er' n (𝟙_ C.1.carrier)).symm) ≪≫
          e₁' n (𝟙_ C.1.carrier)))).of_iso (isoApp z' n).symm

/-- The values of the zigzags: if the unit sends the unit object to `m' ⊠ n`, every object `m`
of the left adjoint is `m'` acted on by the pairing of `n` with `m`, and every object `n'` of the
right adjoint is `n` acted on by the pairing of `n'` with `m'`. The associativity equivalence
is used in both. -/
theorem nonempty_iso_zigzag_of_unit_pure (h : BimoduleAdjunction S M N) (m' : M.1.carrier)
    (n : N.1.carrier)
    (u : h.unit.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ C.1.carrier) ≅
      (h.compMN.toComposite.functor.functor.obj m').obj n) :
    (∀ m : M.1.carrier, Nonempty (m ≅ m' ⊙ᵣ (show D.1.carrier from
        h.counit.1.toHom.toBimoduleFunctor.toFunctor.obj
          ((h.compNM.toComposite.functor.functor.obj n).obj m)))) ∧
      ∀ n' : N.1.carrier, Nonempty (n' ≅ (show D.1.carrier from
        h.counit.1.toHom.toBimoduleFunctor.toFunctor.obj
          ((h.compNM.toComposite.functor.functor.obj n').obj m')) ⊙ₗ n) := by
  obtain ⟨l, r, P, Q, cP, cQ, h₁, a, h₂, ⟨el, -⟩, ⟨er, -⟩, ⟨e₁, -⟩, ⟨-, -, -, -, e, -⟩, -, -,
    ⟨e₂, -⟩, ⟨z⟩⟩ := h.left_zigzag
  obtain ⟨r', l', P', Q', cP', cQ', h₁', a', h₂', ⟨er', -⟩, ⟨el', -⟩, ⟨e₁', -⟩,
    ⟨-, -, -, -, e', -⟩, -, -, ⟨e₂', -⟩, ⟨z'⟩⟩ := h.right_zigzag
  constructor
  · intro m
    exact ⟨(isoApp z m).symm ≪≫ (a.hom ≫ h₂.1).toHom.toBimoduleFunctor.toFunctor.mapIso
      (h₁.1.toHom.toBimoduleFunctor.toFunctor.mapIso
          ((λₗ m).symm ≪≫ (el (𝟙_ C.1.carrier) m).symm) ≪≫
        e₁ (𝟙_ C.1.carrier) m ≪≫ (cP.toComposite.functor.functor.mapIso u).app m) ≪≫
      h₂.1.toHom.toBimoduleFunctor.toFunctor.mapIso (e m' n m) ≪≫ e₂ m' _ ≪≫ er m' _⟩
  · intro n'
    exact ⟨(isoApp z' n').symm ≪≫ (a'.inv ≫ h₂'.1).toHom.toBimoduleFunctor.toFunctor.mapIso
      (h₁'.1.toHom.toBimoduleFunctor.toFunctor.mapIso
          ((ρᵣ n').symm ≪≫ (er' n' (𝟙_ C.1.carrier)).symm) ≪≫
        e₁' n' (𝟙_ C.1.carrier) ≪≫ (cP'.toComposite.functor.functor.obj n').mapIso u ≪≫
          (e' n' m' n).symm) ≪≫
      h₂'.1.toHom.toBimoduleFunctor.toFunctor.mapIso (isoApp a'.unit _).symm ≪≫ e₂' _ n ≪≫
        el' _ n⟩

end Pairing

section Regular

variable {A B : BrTensCat k}

/-- Between two presentations of the regular bimodule as its own composite by the tensor
product, the identities induce the identity. -/
theorem isInducedFunctor_regular (R : CentralAlg A B)
    (c c' : CenteredBimod.Composite (CenteredBimod.regular R) (CenteredBimod.regular R)
      (CenteredBimod.regular R))
    (hc : c = CenteredBimod.Composite.ofLeftAction _ ∨ c = CenteredBimod.Composite.ofRightAction _)
    (hc' : c' = CenteredBimod.Composite.ofLeftAction _ ∨
      c' = CenteredBimod.Composite.ofRightAction _) :
    CenteredBimod.IsInducedFunctor c c' (𝟙 _) (𝟙 _) (𝟙 _) := by
  have h : ∀ a b d : R.carrier,
      ((α_ a b d).hom ≫ 𝟙 _ ≫ a ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ d ≫ (α_ a b d).hom) ∧
        ((α_ a b d).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d = 𝟙 _ ≫ a ◁ 𝟙 _ ≫ (α_ a b d).inv) := fun a b d => by
    constructor <;> simp
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
  all_goals exact ⟨fun _ _ => Iso.refl _,
    fun {_ _ _ _} f g => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun a b d => (h a b d).1, fun a b d => (h a b d).1, fun a b d => (h a b d).2⟩

/-- The identity 2-morphism of every 1-morphism is adjoint to itself. -/
theorem nonempty_bimoduleAdjunction_regular (S : SubBrTens k) {X Y : S.Obj} (C : S.One X Y) :
    Nonempty (BimoduleAdjunction S
      (⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ : S.Two C C)
      ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩) := by
  let I : S.Two C C := ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩
  let c : CenteredBimod.Composite I.1 I.1 I.1 := CenteredBimod.Composite.ofLeftAction I.1
  have ha : TensorCat.IsAssociator c.toComposite.functor c.toComposite.functor
      c.toComposite.functor c.toComposite.functor
      (Bicategory.Equivalence.id I.1).hom.toHom.toBimoduleFunctor :=
    isAssociator_regular C.1.toTensCat
  have z : Nonempty (𝟙 I.1 ≫ 𝟙 I.1 ≫ 𝟙 I.1 ≅ 𝟙 I.1) :=
    ⟨Bicategory.leftUnitor _ ≪≫ Bicategory.leftUnitor _⟩
  exact ⟨
    { MN := I
      compMN := c
      NM := I
      compNM := c
      unit := ⟨𝟙 _, S.three_id I.2⟩
      counit := ⟨𝟙 _, S.three_id I.2⟩
      left_zigzag := ⟨_, _, I, I, c, c, ⟨𝟙 _, S.three_id I.2⟩, Bicategory.Equivalence.id _,
        ⟨𝟙 _, S.three_id I.2⟩, isLeftUnitBimodComposite_ofLeftAction _,
        isRightUnitBimodComposite_ofRightAction _, isInducedFunctor_regular _ _ _ (Or.inl rfl) (Or.inl rfl), ha,
        S.three_id I.2, S.three_id I.2,
        isInducedFunctor_regular _ _ _ (Or.inl rfl) (Or.inr rfl), z⟩
      right_zigzag := ⟨_, _, I, I, c, c, ⟨𝟙 _, S.three_id I.2⟩, Bicategory.Equivalence.id _,
        ⟨𝟙 _, S.three_id I.2⟩, isRightUnitBimodComposite_ofRightAction _,
        isLeftUnitBimodComposite_ofLeftAction _, isInducedFunctor_regular _ _ _ (Or.inr rfl) (Or.inl rfl), ha,
        S.three_id I.2, S.three_id I.2,
        isInducedFunctor_regular _ _ _ (Or.inl rfl) (Or.inl rfl), z⟩ }⟩

/-- The identity 2-morphism of a central algebra with nonzero unit object has no adjoint with
only zero objects, on either side. -/
theorem not_nonempty_bimoduleAdjunction_zero (S : SubBrTens k) {X Y : S.Obj} (C : S.One X Y)
    (hC : ¬ IsZero (𝟙_ C.1.carrier)) (hz : S.two (CenteredBimod.zero C.1 C.1)) :
    ¬ Nonempty (BimoduleAdjunction S
        (⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ : S.Two C C) ⟨_, hz⟩) ∧
      ¬ Nonempty (BimoduleAdjunction S (⟨_, hz⟩ : S.Two C C)
        ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩) := by
  constructor <;> rintro ⟨h⟩
  · have := (isCocontinuousLinear_hom h.counit.1).1
    exact hC (isZero_left_of_counit_pairing h _ fun n =>
      h.counit.1.toHom.toBimoduleFunctor.toFunctor.map_isZero (isZero_of_composite_left h.compNM
        (fun x => CenteredBimod.isZero_zero _ _ x) _))
  · have := (isCocontinuousLinear_hom h.counit.1).1
    exact hC (isZero_right_of_counit_pairing h _ fun n =>
      h.counit.1.toHom.toBimoduleFunctor.toFunctor.map_isZero (isZero_of_composite_right h.compNM
        (fun x => CenteredBimod.isZero_zero _ _ x) _))

end Regular

section Families

open FamilyDual

attribute [local instance] famPreadditive famLinear

/-- Tensoring with a zero vector space gives a zero vector space, on either side. -/
theorem isZero_tensor {V W : ModuleCat.{u} k} (h : IsZero V ∨ IsZero W) : IsZero (V ⊗ W) := by
  rcases h with h | h
  · exact (tensorRight W).map_isZero h
  · exact (tensorLeft V).map_isZero h

/-- A family of zero vector spaces is a zero object. -/
theorem isZero_fam {K : Type u} {v : Fam k K} (h : ∀ j, IsZero (v j)) : IsZero v :=
  (IsZero.iff_id_eq_zero _).2 (funext fun j => (h j).eq_of_src _ _)

/-- The families on `K` through a map `i : K → L` that misses an index, on both sides, are
not equivalent to the identity 2-morphism of the algebra on `L`. -/
theorem not_isEquivalentTwo_restrictTwice {P Q K L : Type u} (f : L → P) (g : L → Q) (i : K → L)
    (hs : ¬ Function.Surjective i) :
    ¬ IsEquivalentTwo (⊤ : SubBrTens k) (X := ⟨famBr k P, trivial⟩) (Y := ⟨famBr k Q, trivial⟩)
      (C := ⟨famAlg f g, trivial⟩) (D := ⟨famAlg f g, trivial⟩)
      ⟨restrictTwice k f g i, trivial⟩ ⟨CenteredBimod.regular _, trivial⟩ := by
  classical
  obtain ⟨l₀, hl⟩ : ∃ l₀, ∀ j, i j ≠ l₀ := by simpa [Function.Surjective] using hs
  rintro ⟨e, -, -⟩
  let x : (famAlg (k := k) f g).carrier := fun l =>
    if l = l₀ then 𝟙_ (ModuleCat.{u} k) else ModuleCat.of k PUnit.{u + 1}
  have h0 : ∀ m : (restrictTwice k f g i).carrier, IsZero (x ⊙ₗ m) := fun m =>
    isZero_fam fun j => isZero_tensor (Or.inl (by
      simp only [x, if_neg (hl j)]
      exact ModuleCat.isZero_of_subsingleton _))
  have := (isCocontinuousLinear_hom e.hom).1
  let y := e.inv.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ (Fam k L))
  have h1 : IsZero (x ⊗ e.hom.toHom.toBimoduleFunctor.toFunctor.obj y) :=
    (e.hom.toHom.toBimoduleFunctor.toFunctor.map_isZero (h0 y)).of_iso
      { hom := Functor.LaxLeftLinear.μₗ e.hom.toHom.toBimoduleFunctor.toFunctor x y
        inv := Functor.OplaxLeftLinear.δₗ e.hom.toHom.toBimoduleFunctor.toFunctor x y
        hom_inv_id := Functor.LeftLinear.μₗ_comp_δₗ _ _ _
        inv_hom_id := Functor.LeftLinear.δₗ_comp_μₗ _ _ _ }
  have h2 : IsZero x :=
    h1.of_iso ((ρ_ x).symm ≪≫ whiskerLeftIso x (isoApp e.counit (𝟙_ (Fam k L))).symm)
  have h3 := congrFun ((IsZero.iff_id_eq_zero x).1 h2) l₀
  have h4 : IsZero (x l₀) := (IsZero.iff_id_eq_zero _).2 h3
  simp only [x, if_pos] at h4
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k h4

/-- Families along an injective map that misses an index are left adjoint to the same families
read backwards, along 1-morphisms, and the composite is not the identity. -/
theorem bimoduleAdjunction_families {P Q K L : Type u} (f : L → P) (g : L → Q) (i : K → L)
    (hi : Function.Injective i) (hs : ¬ Function.Surjective i) :
    ∃ h : BimoduleAdjunction (⊤ : SubBrTens k) (X := ⟨famBr k P, trivial⟩)
        (Y := ⟨famBr k Q, trivial⟩) (C := ⟨famAlg f g, trivial⟩)
        (D := ⟨famAlg (f ∘ i) (g ∘ i), trivial⟩) ⟨restrictTo k f g i, trivial⟩
        ⟨restrictFrom k f g i, trivial⟩,
      ¬ IsEquivalentTwo (⊤ : SubBrTens k) h.MN ⟨CenteredBimod.regular _, trivial⟩ := by
  obtain ⟨h, hMN⟩ := exists_bimoduleAdjunction k f g hi
  refine ⟨h, fun e => not_isEquivalentTwo_restrictTwice (k := k) f g i hs ?_⟩
  have he : h.MN = ⟨restrictTwice k f g i, trivial⟩ := Subtype.ext hMN
  exact he ▸ e

/-- The vector spaces at the first of two indices are left adjoint to themselves read
backwards, and to the vector spaces at the second index they are not left adjoint. -/
theorem not_nonempty_bimoduleAdjunction_points (k : Type u) [Field k] :
    let f : ULift.{u} Bool → PUnit.{u + 1} := fun _ => PUnit.unit
    let i : PUnit.{u + 1} → ULift.{u} Bool := fun _ => ⟨true⟩
    let i' : PUnit.{u + 1} → ULift.{u} Bool := fun _ => ⟨false⟩
    let X : (⊤ : SubBrTens k).Obj := ⟨famBr k PUnit.{u + 1}, trivial⟩
    let C : (⊤ : SubBrTens k).One X X := ⟨famAlg f f, trivial⟩
    let D : (⊤ : SubBrTens k).One X X := ⟨famAlg (f ∘ i) (f ∘ i), trivial⟩
    let M : (⊤ : SubBrTens k).Two C D := ⟨restrictTo k f f i, trivial⟩
    Nonempty (BimoduleAdjunction ⊤ M ⟨restrictFrom k f f i, trivial⟩) ∧
      ¬ Nonempty (BimoduleAdjunction ⊤ M ⟨restrictFrom k f f i', trivial⟩) := by
  intro f i i' X C D M
  refine ⟨⟨(exists_bimoduleAdjunction k f f fun _ _ _ => rfl).choose⟩, ?_⟩
  rintro ⟨h⟩
  let F := h.unit.1.toHom.toBimoduleFunctor.toFunctor
  have := h.MN.1.toBimodCatB.isLocallyPresentable
  have := (isCocontinuousLinear_hom h.unit.1).1
  let Z : ModuleCat.{u} k := ModuleCat.of k PUnit.{u + 1}
  have hZ : IsZero Z := ModuleCat.isZero_of_subsingleton _
  let at_ : Bool → C.1.carrier := fun b l =>
    match b, l.down with
    | true, true => 𝟙_ _
    | false, false => 𝟙_ _
    | _, _ => Z
  have hR : ∀ w : h.MN.1.carrier, IsZero (w ⊙ᵣ (at_ true)) := fun w =>
    isZero_obj_of_forall_pure h.compMN (h.MN.1.toBimodCatB.rightAction_bilinear.1 _)
      (fun m n => by
        let G := h.compMN.toComposite.functor.functor.obj m
        have := (h.compMN.toComposite.functor.isRightExactBilinear.1 m).1
        refine (G.map_isZero (?_ : IsZero (n ⊙ᵣ (at_ true)))).of_iso ?_
        · exact isZero_fam fun _ => isZero_tensor (Or.inr hZ)
        · exact
            { hom := Functor.LaxRightLinear.μᵣ G n _
              inv := Functor.OplaxRightLinear.δᵣ G n _
              hom_inv_id := Functor.RightLinear.μᵣ_comp_δᵣ _ _ _
              inv_hom_id := Functor.RightLinear.δᵣ_comp_μᵣ _ _ _ }) w
  have hL : ∀ w : h.MN.1.carrier, IsZero ((at_ false) ⊙ₗ w) := fun w =>
    isZero_obj_of_forall_pure h.compMN (h.MN.1.toBimodCatB.leftAction_bilinear.1 _)
      (fun m n => by
        let G := h.compMN.toComposite.functor.functor.flip.obj n
        have := (h.compMN.toComposite.functor.isRightExactBilinear.2 n).1
        refine (G.map_isZero (?_ : IsZero ((at_ false) ⊙ₗ m))).of_iso ?_
        · exact isZero_fam fun _ => isZero_tensor (Or.inl hZ)
        · exact
            { hom := Functor.LaxLeftLinear.μₗ G _ m
              inv := Functor.OplaxLeftLinear.δₗ G _ m
              hom_inv_id := Functor.LeftLinear.μₗ_comp_δₗ _ _ _
              inv_hom_id := Functor.LeftLinear.δₗ_comp_μₗ _ _ _ }) w
  have hT : IsZero (F.obj (at_ true)) :=
    (hR (F.obj (𝟙_ C.1.carrier))).of_iso (F.mapIso (λ_ (at_ true)).symm ≪≫
      { hom := Functor.OplaxRightLinear.δᵣ F (𝟙_ C.1.carrier) (at_ true)
        inv := Functor.LaxRightLinear.μᵣ F (𝟙_ C.1.carrier) (at_ true)
        hom_inv_id := Functor.RightLinear.δᵣ_comp_μᵣ _ _ _
        inv_hom_id := Functor.RightLinear.μᵣ_comp_δᵣ _ _ _ })
  have hF : IsZero (F.obj (at_ false)) :=
    (hL (F.obj (𝟙_ C.1.carrier))).of_iso (F.mapIso (ρ_ (at_ false)).symm ≪≫
      { hom := Functor.OplaxLeftLinear.δₗ F (at_ false) (𝟙_ C.1.carrier)
        inv := Functor.LaxLeftLinear.μₗ F (at_ false) (𝟙_ C.1.carrier)
        hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ _ _ _
        inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ _ _ _ })
  have h1 : IsZero (F.obj (𝟙_ C.1.carrier)) := by
    let inT : 𝟙_ (Fam k (ULift.{u} Bool)) ⟶ at_ true := fun l =>
      match l with
      | ⟨true⟩ => 𝟙 _
      | ⟨false⟩ => 0
    let outT : at_ true ⟶ 𝟙_ (Fam k (ULift.{u} Bool)) := fun l =>
      match l with
      | ⟨true⟩ => 𝟙 _
      | ⟨false⟩ => 0
    let inF : 𝟙_ (Fam k (ULift.{u} Bool)) ⟶ at_ false := fun l =>
      match l with
      | ⟨true⟩ => 0
      | ⟨false⟩ => 𝟙 _
    let outF : at_ false ⟶ 𝟙_ (Fam k (ULift.{u} Bool)) := fun l =>
      match l with
      | ⟨true⟩ => 0
      | ⟨false⟩ => 𝟙 _
    have hid : inT ≫ outT + inF ≫ outF = 𝟙 _ := funext fun l => by
      rcases l with ⟨_ | _⟩
      · change (0 : 𝟙_ (ModuleCat.{u} k) ⟶ Z) ≫ 0 + 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        simp
      · change 𝟙 _ ≫ 𝟙 _ + (0 : 𝟙_ (ModuleCat.{u} k) ⟶ Z) ≫ 0 = 𝟙 _
        simp
    refine (IsZero.iff_id_eq_zero _).2 ?_
    refine (((F.map_id _).symm.trans (congrArg F.map hid.symm)).trans (F.map_add)).trans ?_
    refine (congrArg₂ (· + ·) ((F.map_comp inT outT).trans ?_)
      ((F.map_comp inF outF).trans ?_)).trans (add_zero _)
    · rw [hT.eq_of_tgt (F.map inT) 0]
      exact zero_comp
    · rw [hF.eq_of_tgt (F.map inF) 0]
      exact zero_comp
  have hu : ∀ c : C.1.carrier, IsZero (F.obj c) := fun c => by
    have := (h.MN.1.toBimodCatB.leftAction_bilinear.1 c).1
    exact (((MonoidalLeftAction.curriedAction C.1.carrier h.MN.1.carrier).obj c).map_isZero
      h1).of_iso (F.mapIso (ρ_ c).symm ≪≫
      { hom := Functor.OplaxLeftLinear.δₗ F c (𝟙_ C.1.carrier)
        inv := Functor.LaxLeftLinear.μₗ F c (𝟙_ C.1.carrier)
        hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ _ _ _
        inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ _ _ _ })
  have := (isZero_of_isZero_unit h hu).1 (𝟙_ (Fam k PUnit.{u + 1}))
  have h2 : 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 := congrFun ((IsZero.iff_id_eq_zero _).1 this) PUnit.unit
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k ((IsZero.iff_id_eq_zero _).2 h2)

/-- A presentation of a bimodule category as its composite with a regular one need not be the
unit constraint: on the families on two indices, over the vector spaces on both sides, the
right action followed by the exchange of the indices is none. -/
theorem exists_not_isRightUnitBimodComposite (k : Type u) [Field k] :
    let b : ULift.{u} Bool → PUnit.{u + 1} := fun _ => PUnit.unit
    ∃ r : BimodCatB.Composite (famBimod (k := k) b b) (BimodCatB.regular (famTens k PUnit.{u + 1}))
        (famBimod (k := k) b b), ¬ IsRightUnitBimodComposite r := by
  intro b
  let σ : ULift.{u} Bool → ULift.{u} Bool := fun x => ⟨!x.down⟩
  refine ⟨famComposite (k := k) (g := b) (q := id) (α := σ) (β := b) b id (fun _ => rfl)
    (fun x y h => ULift.ext _ _ (Bool.not_inj (congrArg ULift.down h))) Function.injective_id
    (fun x _ _ => ⟨σ x, ULift.ext _ _ (Bool.not_not x.down)⟩), ?_⟩
  rintro ⟨e, -⟩
  let x : Fam k (ULift.{u} Bool) := fun l =>
    match l with
    | ⟨true⟩ => 𝟙_ (ModuleCat.{u} k)
    | ⟨false⟩ => ModuleCat.of k PUnit.{u + 1}
  have h0 : IsZero (x ⟨false⟩ ⊗ 𝟙_ (ModuleCat.{u} k)) :=
    isZero_tensor (Or.inl (ModuleCat.isZero_of_subsingleton _))
  have h1 : IsZero (x ⟨true⟩ ⊗ 𝟙_ (ModuleCat.{u} k)) :=
    h0.of_iso
      { hom := (e x (𝟙_ _)).hom ⟨false⟩
        inv := (e x (𝟙_ _)).inv ⟨false⟩
        hom_inv_id := congrFun (e x (𝟙_ _)).hom_inv_id _
        inv_hom_id := congrFun (e x (𝟙_ _)).inv_hom_id _ }
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k (h1.of_iso (ρ_ _).symm)

/-- On the families on two indices the left action followed by the exchange of the indices is
no left unit constraint, though it presents the composite with the regular one. -/
theorem exists_not_isLeftUnitBimodComposite (k : Type u) [Field k] :
    let b : ULift.{u} Bool → PUnit.{u + 1} := fun _ => PUnit.unit
    ∃ l : BimodCatB.Composite (BimodCatB.regular (famTens k PUnit.{u + 1})) (famBimod (k := k) b b)
        (famBimod (k := k) b b), ¬ IsLeftUnitBimodComposite l := by
  intro b
  let σ : ULift.{u} Bool → ULift.{u} Bool := fun x => ⟨!x.down⟩
  let e' : ULift.{u} Bool ≃ PUnit.{u + 1} × ULift.{u} Bool :=
    { toFun := fun x => (PUnit.unit, σ x)
      invFun := fun y => σ y.2
      left_inv := fun x => ULift.ext _ _ (Bool.not_not x.down)
      right_inv := fun y => Prod.ext rfl (ULift.ext _ _ (Bool.not_not y.2.down)) }
  let := leftActionAlong (k := k) b
  let := rightActionAlong (k := k) b
  let := leftActionAlong (k := k) (id : PUnit.{u + 1} → PUnit.{u + 1})
  let := rightActionAlong (k := k) (id : PUnit.{u + 1} → PUnit.{u + 1})
  let B := pointwiseBalanced (k := k) (g := id) (q := b) (α := b) (β := σ) fun _ => rfl
  refine ⟨
    { functor := B
      bimoduleStructure :=
        pointwiseBimoduleStructure (k := k) (g := id) (q := b) (α := b) (β := σ) id b fun _ => rfl
      isRelativeDeligneKellyProduct :=
        isRelativeDeligneKellyProduct_of_isDeligneKellyProduct B
          ((isDeligneKellyProduct_famTensor (k := k) e').of_iso
            (NatIso.ofComponents
              (fun x => NatIso.ofComponents (fun y => Iso.refl _) fun {y y'} f => funext fun p => by
                change (𝟙 (x (b p)) ⊗ₘ f (σ p)) ≫ 𝟙 _ = 𝟙 _ ≫ x (b p) ◁ f (σ p)
                simp)
              fun {x x'} f => NatTrans.ext (funext fun y => funext fun p => by
                change (f (b p) ⊗ₘ 𝟙 (y (σ p))) ≫ 𝟙 _ = 𝟙 _ ≫ f (b p) ▷ y (σ p)
                simp)))
          (fun x => (rightActionAlong_bilinear (k := k) id).2 x) natTrans_ext_unit }, ?_⟩
  rintro ⟨e, -⟩
  let x : Fam k (ULift.{u} Bool) := fun l =>
    match l with
    | ⟨true⟩ => 𝟙_ (ModuleCat.{u} k)
    | ⟨false⟩ => ModuleCat.of k PUnit.{u + 1}
  have h0 : IsZero (𝟙_ (ModuleCat.{u} k) ⊗ x ⟨false⟩) :=
    isZero_tensor (Or.inr (ModuleCat.isZero_of_subsingleton _))
  have h1 : IsZero (𝟙_ (ModuleCat.{u} k) ⊗ x ⟨true⟩) :=
    h0.of_iso
      { hom := (e (𝟙_ _) x).hom ⟨false⟩
        inv := (e (𝟙_ _) x).inv ⟨false⟩
        hom_inv_id := congrFun (e (𝟙_ _) x).hom_inv_id _
        inv_hom_id := congrFun (e (𝟙_ _) x).inv_hom_id _ }
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k (h1.of_iso (λ_ _).symm)

end Families

/-- The tensor product of a braided tensor category with left lineators twisted by a monoidal
automorphism of the identity is the left unit constraint only if the automorphism is the
identity: the balancing and the two lineators together leave no room for the twist. -/
theorem eq_id_of_isLeftUnitBimodComposite_twisted (A : BrTensCat k)
    (τ : 𝟭 A.carrier ≅ 𝟭 A.carrier) [NatTrans.IsMonoidal τ.hom]
    (h : IsLeftUnitBimodComposite (twistedUnitComposite A τ)) (x : A.carrier) :
    τ.hom.app x = 𝟙 x := by
  obtain ⟨e, hn, hb, hl, hr⟩ := h
  let e' : ∀ a m : A.carrier, a ⊗ m ≅ a ⊗ m := fun a m => e a m
  refine eq_id_of_twistedUnitComposite A τ e' (fun {a a' : A.carrier} f (m : A.carrier) => ?_)
    (fun (a : A.carrier) {m m' : A.carrier} g => ?_) hb hl hr x
  · have h : f ▷ m ≫ a' ◁ 𝟙 m ≫ (e' a' m).hom = (e' a m).hom ≫ (f ⊗ₘ 𝟙 m) := hn f (𝟙 m)
    simpa using h
  · have h : 𝟙 a ▷ m ≫ a ◁ g ≫ (e' a m').hom = (e' a m).hom ≫ (𝟙 a ⊗ₘ g) := hn (𝟙 a) g
    simpa using h

/-- The same for right lineators twisted by the automorphism, against the right unit
constraint. -/
theorem eq_id_of_isRightUnitBimodComposite_twisted (A : BrTensCat k)
    (τ : 𝟭 A.carrier ≅ 𝟭 A.carrier) [NatTrans.IsMonoidal τ.hom]
    (h : IsRightUnitBimodComposite (twistedRightUnitComposite A τ)) (x : A.carrier) :
    τ.hom.app x = 𝟙 x := by
  obtain ⟨e, hn, hb, hl, hr⟩ := h
  let e' : ∀ m b : A.carrier, m ⊗ b ≅ m ⊗ b := fun m b => e m b
  refine eq_id_of_twistedRightUnitComposite A τ e'
    (fun {m m' : A.carrier} f (b : A.carrier) => ?_)
    (fun (m : A.carrier) {b b' : A.carrier} g => ?_) hb hl hr x
  · have h : f ▷ b ≫ m' ◁ 𝟙 b ≫ (e' m' b).hom = (e' m b).hom ≫ (f ⊗ₘ 𝟙 b) := hn f (𝟙 b)
    simpa using h
  · have h : 𝟙 m ▷ b ≫ m ◁ g ≫ (e' m b').hom = (e' m b).hom ≫ (𝟙 m ⊗ₘ g) := hn (𝟙 m) g
    simpa using h

end BraidedDualizability
