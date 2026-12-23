/-
The restrictions of a regular bimodule category to the product are adjoint to each other.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.GeneratorMaps
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Detection
import Canon.Lemmas.BraidedDualizability.AdjointCorrector
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeRelativeProductLeft
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The two restrictions of a regular bimodule category

Let `u` be the regular bimodule category of `D` with left action restricted to the product of
`X` and `Y.bop` and `v` the one with right action restricted. A 3-morphism out of `u` or out of
an identity of the product is determined by its value at the unit, one into them by the value at
the unit of its left adjoint. So a point `η` of `u ≫ v` and its right adjoint `ε` are universal,
and in a bicategory of labelled 2-morphisms in which all 1-morphisms have both adjoints `u` is
left and right adjoint to `v`.

* `BraidedDualizability.LevelOne.exists_unit_bijective`, `exists_counit_bijective`: the universal
  unit and counit.
* `BraidedDualizability.LevelOne.nonempty_adjunctions_restricted`: both adjunctions.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading TwoCells

variable {k : Type u} [Field k]

/-- The unit generates a tensor category as a right module over itself. -/
theorem isEquivalence_actionLeft_unit (C : TensCat k) :
    (MonoidalRightAction.actionLeft C.carrier (𝟙_ C.carrier)).IsEquivalence :=
  Functor.isEquivalence_of_iso (leftUnitorNatIso C.carrier).symm

/-- The unit of a multifusion central algebra is compact. -/
theorem isFinitelyPresentable_unit {A B : BrTensCat k} {C : CentralAlg A B}
    (hC : SubBrTens.IsBrFus.IsOne C) : IsFinitelyPresentable.{u} (𝟙_ C.carrier) := by
  have : MonoidalPreadditive C.carrier := C.toTensCat.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k C.carrier := C.toTensCat.isPrTensor.monoidalLinear
  obtain ⟨hab, _⟩ := Closure.exists_isIndMultifusionCategory C.toTensCat hC
  let _ := hab.abelian
  exact (Canon.IsIndMultifusionCategory.isMonoidal_compact k (C := C.carrier)).prop_unit

/-- Centered functors out of the left restriction of a regular bimodule category with isomorphic
values at the unit are isomorphic. -/
theorem nonempty_iso_of_obj_restricted {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
    {D : CentralAlg X Y} {e : PairExtension π D.functor}
    {N : CenteredBimod (productAlg π) D}
    (F G : restrictLeft e (CenteredBimod.regular D) ⟶ N)
    (i : F.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.carrier) ≅
      G.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.carrier)) :
    Nonempty (F ≅ G) :=
  @nonempty_iso_of_obj_generator k _ X Y W π D (restrictLeft e (CenteredBimod.regular D)) N
    (𝟙_ D.carrier) (isEquivalence_actionLeft_unit D.toTensCat) F G i

/-- Centered functors out of the identity of the product with isomorphic values at the unit are
isomorphic. -/
theorem nonempty_iso_of_obj_unit {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
    {N : CenteredBimod (productAlg π) (productAlg π)}
    (F G : CenteredBimod.regular (productAlg π) ⟶ N)
    (i : F.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ (productAlg π).carrier) ≅
      G.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ (productAlg π).carrier)) :
    Nonempty (F ≅ G) :=
  @nonempty_iso_of_obj_generator k _ X Y W π _ (CenteredBimod.regular (productAlg π)) N
    (𝟙_ (productAlg π).carrier) (isEquivalence_actionLeft_unit (productAlg π).toTensCat) F G i

section Composites

variable {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {W : BrTensCat k}
  {π : BrTensCat.Product X.1 Y.1.bop W} {D : S.One X Y} {e : PairExtension π D.1.functor}

/-- The pure tensors with the unit on a composite with the right restriction. -/
abbrev pureFunctor {M : CenteredBimod (productAlg π) D.1}
    {Q : CenteredBimod (productAlg π) (productAlg π)}
    (c : CenteredBimod.Composite M (restrictRight e (CenteredBimod.regular D.1)) Q) :
    M.carrier ⥤ Q.carrier :=
  c.toComposite.functor.functor.flip.obj (𝟙_ D.1.carrier)

section Pure

variable {M M' : CenteredBimod (productAlg π) D.1}
  {Q Q' : CenteredBimod (productAlg π) (productAlg π)}
  (c : CenteredBimod.Composite M (restrictRight e (CenteredBimod.regular D.1)) Q)
  (c' : CenteredBimod.Composite M' (restrictRight e (CenteredBimod.regular D.1)) Q')

omit hS in
/-- The pure tensors with the unit identify the composite with the first factor. -/
theorem isEquivalence_pureFunctor : (pureFunctor c).IsEquivalence := by
  let N := restrictRight e (CenteredBimod.regular D.1)
  have := M.toBimodCatB.isLocallyPresentable
  have := N.toBimodCatB.isLocallyPresentable
  have := Q.toBimodCatB.isLocallyPresentable
  have : ((MonoidalLeftAction.curriedAction D.1.carrier N.carrier).flip.obj
      (𝟙_ D.1.carrier)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (rightUnitorNatIso D.1.carrier).symm
      CategoryTheory.Equivalence.refl.isEquivalence_functor
  exact isEquivalence_flip_obj_generator (N := N.carrier)
    c.toComposite.isRelativeDeligneKellyProduct
    M.toBimodCatB.rightAction_bilinear N.toBimodCatB.leftAction_bilinear
    (𝟙_ D.1.carrier : N.carrier)

omit hS in
/-- A functor induced with the identity commutes with the pure tensors. -/
theorem nonempty_pureFunctor_comp_iso {F : M ⟶ M'} {H : Q ⟶ Q'}
    (h : CenteredBimod.IsInducedFunctor c c' F (𝟙 _) H) :
    Nonempty (pureFunctor c ⋙ H.toHom.toBimoduleFunctor.toFunctor ≅
      F.toHom.toBimoduleFunctor.toFunctor ⋙ pureFunctor c') := by
  obtain ⟨i, hi, -⟩ := h
  refine ⟨NatIso.ofComponents (fun m => i m (𝟙_ D.1.carrier)) fun {m m'} f => ?_⟩
  have h := hi f (𝟙 (𝟙_ D.1.carrier :
    (restrictRight e (CenteredBimod.regular D.1)).carrier))
  let n : (restrictRight e (CenteredBimod.regular D.1)).carrier := 𝟙_ D.1.carrier
  have k₁ : (c.toComposite.functor.functor.map f).app n =
      (c.toComposite.functor.functor.map f).app n ≫
        (c.toComposite.functor.functor.obj m').map (𝟙 n) :=
    ((congrArg ((c.toComposite.functor.functor.map f).app n ≫ ·)
      ((c.toComposite.functor.functor.obj m').map_id n)).trans (Category.comp_id _)).symm
  let g := (c'.toComposite.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app n
  have k₂ : g ≫ (c'.toComposite.functor.functor.obj
      (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map (𝟙 n) = g :=
    (congrArg (g ≫ ·) ((c'.toComposite.functor.functor.obj
      (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map_id n)).trans (Category.comp_id _)
  exact (congrArg (fun z => H.toHom.toBimoduleFunctor.toFunctor.map z ≫ (i m' n).hom) k₁).trans
    (h.trans (congrArg ((i m n).hom ≫ ·) k₂))

omit hS in
/-- The left adjoint of a functor induced with the identity on pure tensors. -/
theorem nonempty_leftAdjoint_pureFunctor {F : M ⟶ M'} {H : Q ⟶ Q'}
    (h : CenteredBimod.IsInducedFunctor c c' F (𝟙 _) H) {L : M' ⟶ M} {H' : Q' ⟶ Q}
    (hL : L ⊣ F) (hH : H' ⊣ H) (m : M'.carrier) :
    Nonempty (H'.toHom.toBimoduleFunctor.toFunctor.obj ((pureFunctor c').obj m) ≅
      (pureFunctor c).obj (L.toHom.toBimoduleFunctor.toFunctor.obj m)) := by
  obtain ⟨φ⟩ := nonempty_pureFunctor_comp_iso c c' h
  have := isEquivalence_pureFunctor c
  have := isEquivalence_pureFunctor c'
  let ex := (pureFunctor c).asEquivalence
  let ey := (pureFunctor c').asEquivalence
  let adj := ey.symm.toAdjunction.comp
    ((CenteredBimod.adjunctionToFunctor hL).comp ex.toAdjunction)
  let ν : (ex.inverse ⋙ F.toHom.toBimoduleFunctor.toFunctor) ⋙ ey.functor ≅
      H.toHom.toBimoduleFunctor.toFunctor :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ex.inverse φ.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ex.counitIso _ ≪≫
        Functor.leftUnitor _
  exact ⟨((CenteredBimod.adjunctionToFunctor hH).leftAdjointUniq
      (adj.ofNatIsoRight ν)).app ((pureFunctor c').obj m) ≪≫
    ex.functor.mapIso (L.toHom.toBimoduleFunctor.toFunctor.mapIso (ey.unitIso.app m).symm)⟩

end Pure

include hS

/-- A compact object of a 2-morphism out of the product gives a 3-morphism out of the restriction
with that value at the unit. -/
theorem exists_point_three (M : S.Two ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩ D)
    (m : M.1.carrier)
    (hm : IsFinitelyPresentable.{u} m) :
    ∃ F : S.Three ⟨restrictLeft e (CenteredBimod.regular D.1),
        two_restrictLeft e hS X.2 Y.2 (S.two_regular D.2)⟩ M,
      Nonempty (F.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.1.carrier) ≅ m) := by
  obtain ⟨f, hf⟩ := exists_point e M.1 m
  have h : SubBrTens.IsBrFus.IsThree f := by
    change PreservesCompactObjects f.toHom.toBimoduleFunctor.toFunctor
    rw [hf]
    exact preservesCompactObjects_actionLeft ((hS.2.2.1 D.1).1 D.2)
      ((hS.2.2.2.1 M.1).1 M.2) m hm
  exact ⟨⟨f, (hS.2.2.2.2 (M := ⟨restrictLeft e (CenteredBimod.regular D.1),
      two_restrictLeft e hS X.2 Y.2 (S.two_regular D.2)⟩)
    (N := M) f).2 h⟩, ⟨eqToIso (congrArg (fun F => F.obj (𝟙_ D.1.carrier)) hf) ≪≫ ρᵣ m⟩⟩

/-- A 3-morphism from the identity of the product into a composite with the restriction has a
compact preimage of its value at the unit. -/
theorem exists_compact_preimage {M : CenteredBimod (productAlg π) D.1}
    {Q : CenteredBimod (productAlg π) (productAlg π)}
    (c : CenteredBimod.Composite M (restrictRight e (CenteredBimod.regular D.1)) Q)
    (T : CenteredBimod.regular (productAlg π) ⟶ Q) (hT : SubBrTens.IsBrFus.IsThree T) :
    ∃ m, IsFinitelyPresentable.{u} m ∧ Nonempty ((pureFunctor c).obj m ≅
      T.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier)) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have := isEquivalence_pureFunctor c
  have hc : IsFinitelyPresentable.{u} (T.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier)) :=
    hT _ (isFinitelyPresentable_unit
      ((hS.2.2.1 (X := X) (Y := Y) (productAlg π)).1 (one_productAlg π hS X.2 Y.2)))
  refine ⟨(pureFunctor c).objPreimage _, ?_, ⟨(pureFunctor c).objObjPreimageIso _⟩⟩
  exact (isCardinalPresentable_iff_of_isEquivalence _ Cardinal.aleph0.{u} (pureFunctor c)).1
    (isCardinalPresentable_of_iso ((pureFunctor c).objObjPreimageIso _).symm _)

/-- A point of `u ≫ v` at the unit. -/
theorem exists_unit_point
    (Q : S.Two ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩
      ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩)
    (c : CenteredBimod.Composite (restrictLeft e (CenteredBimod.regular D.1))
      (restrictRight e (CenteredBimod.regular D.1)) Q.1) :
    ∃ E : S.Three ⟨CenteredBimod.regular (productAlg π),
        S.two_regular (one_productAlg π hS X.2 Y.2)⟩ Q,
      Nonempty (E.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier) ≅
        (pureFunctor c).obj (𝟙_ D.1.carrier)) := by
  let m := (pureFunctor c).obj (𝟙_ D.1.carrier)
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have := isEquivalence_pureFunctor c
  have hu : IsFinitelyPresentable.{u}
      (𝟙_ D.1.carrier : (restrictLeft e (CenteredBimod.regular D.1)).carrier) :=
    isFinitelyPresentable_unit ((hS.2.2.1 D.1).1 D.2)
  have hm : IsFinitelyPresentable.{u} m :=
    (isCardinalPresentable_iff_of_isEquivalence _ Cardinal.aleph0.{u} (pureFunctor c)).2 hu
  obtain ⟨f, hf⟩ := exists_loopPoint π Q.1 m
  have h : SubBrTens.IsBrFus.IsThree f := by
    change PreservesCompactObjects f.toHom.toBimoduleFunctor.toFunctor
    rw [hf]
    exact preservesCompactObjects_actionLeft
      ((hS.2.2.1 (X := X) (Y := Y) (productAlg π)).1 (one_productAlg π hS X.2 Y.2))
      ((hS.2.2.2.1 Q.1).1 Q.2) m hm
  exact ⟨⟨f, (hS.2.2.2.2 (M := ⟨CenteredBimod.regular (productAlg π),
    S.two_regular (one_productAlg π hS X.2 Y.2)⟩) (N := Q) f).2 h⟩,
    ⟨eqToIso (congrArg (fun F => F.obj (𝟙_ W.carrier)) hf) ≪≫ ρᵣ m⟩⟩

end Composites

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {X Y : S.Obj} {B : Type u'} [Bicategory.{w, w'} B]
  {K : Comparison (isComplete_oneHom P X Y) B} {W : BrTensCat k}
  (π : BrTensCat.Product X.1 Y.1.bop W) (hS : S.IsBrFus)

/-- In `BrFus` the regular bimodule category with right action restricted to the product is a
2-morphism. -/
theorem two_restrictRight_regular (hS : S.IsBrFus) {C : S.One X Y}
    (e : PairExtension π C.1.functor) :
    S.two (restrictRight e (CenteredBimod.regular C.1)) :=
  (hS.2.2.2.1 (C := C) (D := ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩)
      (restrictRight e (CenteredBimod.regular C.1))).2
    ((hS.2.2.2.1 (C := C) (D := C) (CenteredBimod.regular C.1)).1 (S.two_regular C.2) :)

/-- The regular bimodule category of a 1-morphism with right action restricted to the product. -/
abbrev coRestrictedRegular {D : (twoLabels P X Y).Bicat K}
    (e : PairExtension π D.val.1.functor) : D ⟶ base π hS K :=
  (⟨restrictRight e (CenteredBimod.regular D.val.1),
    two_restrictRight_regular π hS (C := D.val) e⟩ :
      S.Two D.val ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩)

variable {π hS} {D : (twoLabels P X Y).Bicat K} (e : PairExtension π D.val.1.functor)

/-- The chosen composite with the restriction. -/
abbrev compositeRestricted (x : base π hS K ⟶ D) :
    CenteredBimod.Composite ((twoLabels P X Y).label K x).1
      (restrictRight e (CenteredBimod.regular D.val.1))
      ((twoLabels P X Y).label K (x ≫ coRestrictedRegular (D := D) π hS e)).1 :=
  (twoComposite ((twoLabels P X Y).label K x)
    ((twoLabels P X Y).label K (coRestrictedRegular (D := D) π hS e))).2

/-- Centered functors out of the identity of the product with isomorphic values at the unit have
one class. -/
theorem threeMor_eq_of_obj_unit {x : base π hS K ⟶ base π hS K}
    (T T' : S.Three ((twoLabels P X Y).label K (𝟙 (base π hS K))) ((twoLabels P X Y).label K x))
    (i : T.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier) ≅
      T'.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier)) :
    threeMor P K T = threeMor P K T' :=
  (threeMor_eq_iff T T').2 (nonempty_iso_of_obj_unit T.1 T'.1 i)

/-- **The universal unit.** -/
theorem exists_unit_bijective :
    ∃ η : 𝟙 (base π hS K) ⟶
        restrictedRegular (D := D) π hS e ≫ coRestrictedRegular (D := D) π hS e,
      ∀ x : base π hS K ⟶ D, Function.Bijective fun h : restrictedRegular (D := D) π hS e ⟶ x =>
        η ≫ h ▷ coRestrictedRegular (D := D) π hS e := by
  let u₀ := restrictedRegular (D := D) π hS e
  obtain ⟨E, ⟨ι⟩⟩ := exists_unit_point (D := D.val) (e := e) hS
    ((twoLabels P X Y).label K (u₀ ≫ coRestrictedRegular (D := D) π hS e))
    (compositeRestricted e u₀)
  refine ⟨threeMor P K E, fun x => ?_⟩
  let c := compositeRestricted e x
  have := isEquivalence_pureFunctor c
  have key : ∀ F : S.Three ((twoLabels P X Y).label K (restrictedRegular (D := D) π hS e))
      ((twoLabels P X Y).label K x), ∃ T : S.Three ((twoLabels P X Y).label K (𝟙 (base π hS K)))
        ((twoLabels P X Y).label K (x ≫ coRestrictedRegular (D := D) π hS e)),
      threeMor P K E ≫ threeMor P K F ▷ coRestrictedRegular (D := D) π hS e = threeMor P K T ∧
        Nonempty (T.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier) ≅
          (pureFunctor c).obj
            (F.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.val.1.carrier))) := by
    intro F
    obtain ⟨H, hH, hi⟩ := exists_whiskerRight F (coRestrictedRegular (D := D) π hS e)
    obtain ⟨φ⟩ := nonempty_pureFunctor_comp_iso (D := D.val) (e := e)
      (compositeRestricted e (restrictedRegular (D := D) π hS e)) c hi
    exact ⟨⟨E.1 ≫ H.1, S.three_comp E.2 H.2⟩, by rw [← hH]; exact threeMor_comp _ _,
      ⟨H.1.toHom.toBimoduleFunctor.toFunctor.mapIso ι ≪≫ φ.app _⟩⟩
  refine ⟨fun h h' heq => ?_, fun t => ?_⟩
  · obtain ⟨F, rfl⟩ := exists_threeMor_eq h
    obtain ⟨F', rfl⟩ := exists_threeMor_eq h'
    obtain ⟨T, hT, ⟨a⟩⟩ := key F
    obtain ⟨T', hT', ⟨a'⟩⟩ := key F'
    obtain ⟨j⟩ := (threeMor_eq_iff T T').1 (hT.symm.trans (heq.trans hT'))
    exact (threeMor_eq_iff F F').2 (nonempty_iso_of_obj_restricted
      (D := D.val.1) (e := e) F.1 F'.1
      ((pureFunctor c).preimageIso (a.symm ≪≫ (nonempty_obj_iso j (𝟙_ W.carrier)).some ≪≫ a')))
  · obtain ⟨T, rfl⟩ := exists_threeMor_eq t
    obtain ⟨m, hm, ⟨b⟩⟩ := exists_compact_preimage hS c T.1 ((hS.2.2.2.2 T.1).1 T.2)
    obtain ⟨F, ⟨r⟩⟩ := exists_point_three (D := D.val) (e := e) hS
      ((twoLabels P X Y).label K x) m hm
    obtain ⟨T', hT', ⟨a⟩⟩ := key F
    exact ⟨threeMor P K F, hT'.trans (threeMor_eq_of_obj_unit T' T
      (a ≪≫ (pureFunctor c).mapIso r ≪≫ b))⟩

/-- **The universal counit.** -/
theorem exists_counit_bijective :
    ∃ ε : restrictedRegular (D := D) π hS e ≫ coRestrictedRegular (D := D) π hS e ⟶
        𝟙 (base π hS K),
      ∀ x : base π hS K ⟶ D, Function.Bijective fun h : x ⟶ restrictedRegular (D := D) π hS e =>
        h ▷ coRestrictedRegular (D := D) π hS e ≫ ε := by
  let u₀ := restrictedRegular (D := D) π hS e
  obtain ⟨E, ⟨ι⟩⟩ := exists_unit_point (D := D.val) (e := e) hS
    ((twoLabels P X Y).label K (u₀ ≫ coRestrictedRegular (D := D) π hS e))
    (compositeRestricted e u₀)
  obtain ⟨-, E', ⟨hE⟩⟩ := FunctorAdjoints.exists_adjoints_three hS E
  refine ⟨threeMor P K E', fun x => ?_⟩
  let c := compositeRestricted e x
  have := isEquivalence_pureFunctor c
  have key : ∀ (F : S.Three ((twoLabels P X Y).label K x)
        ((twoLabels P X Y).label K (restrictedRegular (D := D) π hS e)))
      (L : S.Three ((twoLabels P X Y).label K (restrictedRegular (D := D) π hS e))
        ((twoLabels P X Y).label K x)), (L.1 ⊣ F.1) →
      ∃ (T : S.Three ((twoLabels P X Y).label K (x ≫ coRestrictedRegular (D := D) π hS e))
          ((twoLabels P X Y).label K (𝟙 (base π hS K))))
        (T' : S.Three ((twoLabels P X Y).label K (𝟙 (base π hS K)))
          ((twoLabels P X Y).label K (x ≫ coRestrictedRegular (D := D) π hS e))),
        threeMor P K F ▷ coRestrictedRegular (D := D) π hS e ≫ threeMor P K E' = threeMor P K T ∧
          Nonempty (T'.1 ⊣ T.1) ∧
          Nonempty (T'.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier) ≅
            (pureFunctor c).obj
              (L.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.val.1.carrier))) := by
    intro F L hL
    obtain ⟨H, hH, hi⟩ := exists_whiskerRight F (coRestrictedRegular (D := D) π hS e)
    obtain ⟨⟨H', ⟨hH'⟩⟩, -⟩ := FunctorAdjoints.exists_adjoints_three hS H
    obtain ⟨r⟩ := nonempty_leftAdjoint_pureFunctor (D := D.val) (e := e) c
      (compositeRestricted e (restrictedRegular (D := D) π hS e)) hi hL hH' (𝟙_ D.val.1.carrier)
    exact ⟨⟨H.1 ≫ E'.1, S.three_comp H.2 E'.2⟩, ⟨E.1 ≫ H'.1, S.three_comp E.2 H'.2⟩,
      by rw [← hH]; exact threeMor_comp _ _, ⟨hE.comp hH'⟩,
      ⟨H'.1.toHom.toBimoduleFunctor.toFunctor.mapIso ι ≪≫ r⟩⟩
  refine ⟨fun h h' heq => ?_, fun t => ?_⟩
  · obtain ⟨F, rfl⟩ := exists_threeMor_eq h
    obtain ⟨F', rfl⟩ := exists_threeMor_eq h'
    obtain ⟨⟨L, ⟨hL⟩⟩, -⟩ := FunctorAdjoints.exists_adjoints_three hS F
    obtain ⟨⟨L', ⟨hL'⟩⟩, -⟩ := FunctorAdjoints.exists_adjoints_three hS F'
    obtain ⟨T, T₁, hT, ⟨hT₁⟩, ⟨a⟩⟩ := key F L hL
    obtain ⟨T', T₁', hT', ⟨hT₁'⟩, ⟨a'⟩⟩ := key F' L' hL'
    obtain ⟨j⟩ := (threeMor_eq_iff T T').1 (hT.symm.trans (heq.trans hT'))
    obtain ⟨l⟩ := nonempty_iso_of_obj_restricted (D := D.val.1) (e := e) L.1 L'.1
      ((pureFunctor c).preimageIso (a.symm ≪≫
        (nonempty_obj_iso ((conjugateIsoEquiv hT₁ hT₁').symm j).symm (𝟙_ W.carrier)).some ≪≫ a'))
    exact (threeMor_eq_iff F F').2 ⟨conjugateIsoEquiv hL hL' l.symm⟩
  · obtain ⟨T, rfl⟩ := exists_threeMor_eq t
    obtain ⟨⟨T₁, ⟨hT₁⟩⟩, -⟩ := FunctorAdjoints.exists_adjoints_three hS T
    obtain ⟨m, hm, ⟨b⟩⟩ := exists_compact_preimage hS c T₁.1 ((hS.2.2.2.2 T₁.1).1 T₁.2)
    obtain ⟨L, ⟨r⟩⟩ := exists_point_three (D := D.val) (e := e) hS
      ((twoLabels P X Y).label K x) m hm
    obtain ⟨-, F, ⟨hL⟩⟩ := FunctorAdjoints.exists_adjoints_three hS L
    obtain ⟨T', T₁', hT', ⟨hT₁'⟩, ⟨a⟩⟩ := key F L hL
    obtain ⟨l⟩ := nonempty_iso_of_obj_unit T₁'.1 T₁.1 (a ≪≫ (pureFunctor c).mapIso r ≪≫ b)
    exact ⟨threeMor P K F, hT'.trans ((threeMor_eq_iff T' T).2
      ⟨conjugateIsoEquiv hT₁' hT₁ l.symm⟩)⟩

/-- **Both adjunctions.** When the labelled 2-morphisms have both adjoints, the two restrictions
are adjoint to each other on both sides. -/
theorem nonempty_adjunctions_restricted
    (hadj : ∀ {i j : (twoLabels P X Y).Bicat K} (f : i ⟶ j), IsLeftAdjoint f ∧ IsRightAdjoint f) :
    Nonempty (restrictedRegular (D := D) π hS e ⊣ coRestrictedRegular (D := D) π hS e) ∧
      Nonempty (coRestrictedRegular (D := D) π hS e ⊣ restrictedRegular (D := D) π hS e) := by
  obtain ⟨η, hη⟩ := exists_unit_bijective (hS := hS) e
  obtain ⟨ε, hε⟩ := exists_counit_bijective (hS := hS) e
  obtain ⟨hl, hr⟩ := hadj (coRestrictedRegular (D := D) π hS e)
  obtain ⟨a⟩ := ThreeCells.nonempty_iso_of_unit_left η hη
    (Bicategory.Adjunction.ofIsRightAdjoint (coRestrictedRegular (D := D) π hS e))
  obtain ⟨b⟩ := ThreeCells.nonempty_iso_of_counit ε hε
    (Bicategory.Adjunction.ofIsLeftAdjoint (coRestrictedRegular (D := D) π hS e))
  exact ⟨ThreeCells.nonempty_adjunction_of_iso_left (Bicategory.Adjunction.ofIsRightAdjoint _) a,
    ThreeCells.nonempty_adjunction_of_iso_right (Bicategory.Adjunction.ofIsLeftAdjoint _) b⟩

end BraidedDualizability.LevelOne

end
