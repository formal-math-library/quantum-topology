/-
The product of two objects covers every labelled 1-morphism.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.LeftRestriction
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.InducedFunctorExistence

/-!
# The product of two objects covers every 1-morphism

For a central algebra `D` between `X` and `Y` let `P` be `D` as a 2-morphism to `D` from the
product of `X` and `Y.bop`. If `ε : G ≫ P ⟶ 𝟙` becomes a split epimorphism after whiskering by
`P`, the unit of `D` is a value of `ε`. So for `M` out of `D` every object of `M` is a value of
`ε ▷ M` followed by the unitor, whatever the unitors and associators are.

* `BraidedDualizability.TwoCells.exists_iso_pure`: pure tensors with one fixed object cover a
  composite as soon as they cover some composite of the same bimodule categories.
* `BraidedDualizability.TwoCells.exists_threeMor_eq`, `iso_obj_of_threeMor_comp`,
  `exists_iso_obj_of_isIso`: 2-morphisms between labels on objects.
* `BraidedDualizability.TwoCells.exists_cover`: the covering.
-/

universe u v w w' u'

namespace BraidedDualizability.TwoCells

open CategoryTheory Bicategory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open Reading

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]

/-- Pure tensors with a fixed object cover a composite when they cover another one. -/
theorem exists_iso_pure {A B C : TensCat k} {L : BimodCatB A B} {M : BimodCatB B C}
    {Q Q₀ : BimodCatB A C} (c : BimodCatB.Composite L M Q) (c₀ : BimodCatB.Composite L M Q₀)
    (l : L.carrier) (h : ∀ q₀, ∃ m, Nonempty (q₀ ≅ (c₀.functor.functor.obj l).obj m))
    (q : Q.carrier) : ∃ m, Nonempty (q ≅ (c.functor.functor.obj l).obj m) := by
  obtain ⟨e, he, ⟨φ⟩⟩ := IsRelativeDeligneKellyProduct.exists_equivalence
    c.isRelativeDeligneKellyProduct c₀.isRelativeDeligneKellyProduct
  obtain ⟨m, ⟨i⟩⟩ := h (e.functor.obj q)
  exact ⟨m, ⟨e.fullyFaithfulFunctor.preimageIso (i ≪≫
    { hom := (φ.inv.natTrans.app l).app m
      inv := (φ.hom.natTrans.app l).app m
      hom_inv_id := congrArg (fun t => (t.natTrans.app l).app m) φ.inv_hom_id
      inv_hom_id := congrArg (fun t => (t.natTrans.app l).app m) φ.hom_inv_id })⟩⟩

/-- A functor out of a composite with the regular bimodule category carries the pure tensor of
`l` and `z` to its value at that of `l` and the unit, acted on by `z`. -/
theorem nonempty_obj_pure_iso {A B : TensCat k} {L Q M : BimodCatB A B}
    (c : BimodCatB.Composite L (BimodCatB.regular B) Q) (R : Q ⟶ M) (l : L.carrier)
    (z : B.carrier) :
    Nonempty (R.toBimoduleFunctor.toFunctor.obj
        ((c.functor.functor.obj l).obj (𝟙_ B.carrier)) ⊙ᵣ z ≅
      R.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj l).obj z)) :=
  ⟨Functor.RightLinear.μᵣIso R.toBimoduleFunctor.toFunctor
      ((c.functor.functor.obj l).obj (𝟙_ B.carrier)) z ≪≫
    R.toBimoduleFunctor.toFunctor.mapIso
      (Functor.RightLinear.μᵣIso (c.functor.functor.obj l) (𝟙_ B.carrier) z ≪≫
        (c.functor.functor.obj l).mapIso (λ_ z))⟩

/-- Isomorphic centered bimodule functors have isomorphic values. -/
theorem nonempty_obj_iso {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
    {F G : M ⟶ N} (i : F ≅ G) (m : M.carrier) :
    Nonempty (F.toHom.toBimoduleFunctor.toFunctor.obj m ≅
      G.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  ⟨⟨i.hom.1.app m, i.inv.1.app m, congrArg (fun t => t.1.app m) i.hom_inv_id,
    congrArg (fun t => t.1.app m) i.inv_hom_id⟩⟩

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {X Y : S.Obj} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison (isComplete_oneHom P X Y) B} {i j : (twoLabels P X Y).Bicat C₀}

/-- Every 2-morphism between labels comes from a centered bimodule functor. -/
theorem exists_threeMor_eq {f g : i ⟶ j} (φ : f ⟶ g) : ∃ F, threeMor P C₀ F = φ := by
  obtain ⟨F, hF⟩ := exists_threeClass_eq P ((twoLabels P X Y).cellHom C₀ φ)
  exact ⟨F, (twoLabels P X Y).cellHom_injective C₀ hF⟩

/-- The identity functor gives the identity 2-morphism. -/
theorem threeMor_id (f : i ⟶ j) :
    threeMor P C₀ (f := f) (g := f)
      ⟨𝟙 ((twoLabels P X Y).label C₀ f).1, S.three_id ((twoLabels P X Y).label C₀ f).2⟩ = 𝟙 f :=
  (twoLabels P X Y).cellHom_injective C₀ (threeClass_id P _)

/-- A composite of 2-morphisms is given on objects by the composite of functors. -/
theorem iso_obj_of_threeMor_comp {f g h : i ⟶ j}
    {F : S.Three ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)}
    {G : S.Three ((twoLabels P X Y).label C₀ g) ((twoLabels P X Y).label C₀ h)}
    {H : S.Three ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ h)}
    (e : threeMor P C₀ F ≫ threeMor P C₀ G = threeMor P C₀ H) (x) :
    Nonempty (G.1.toHom.toBimoduleFunctor.toFunctor.obj
        (F.1.toHom.toBimoduleFunctor.toFunctor.obj x) ≅
      H.1.toHom.toBimoduleFunctor.toFunctor.obj x) := by
  have e' := congrArg ((twoLabels P X Y).cellHom C₀) e
  obtain ⟨u⟩ := (threeClass_eq_iff P ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩ H).1
    ((threeClass_comp P F G).symm.trans e')
  exact nonempty_obj_iso u x

/-- An invertible 2-morphism is essentially surjective on objects. -/
theorem exists_iso_obj_of_isIso {f g : i ⟶ j}
    {F : S.Three ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)}
    [IsIso (threeMor P C₀ F)] (y) :
    ∃ x, Nonempty (F.1.toHom.toBimoduleFunctor.toFunctor.obj x ≅ y) := by
  obtain ⟨G, hG⟩ := exists_threeMor_eq (inv (threeMor P C₀ F))
  exact ⟨_, iso_obj_of_threeMor_comp (F := G) (G := F)
    (H := ⟨𝟙 _, S.three_id ((twoLabels P X Y).label C₀ g).2⟩)
    (by rw [hG, IsIso.inv_hom_id]; exact (threeMor_id g).symm) y⟩

/-- Whiskering on the right is given by an induced functor. -/
theorem exists_whiskerRight {l : (twoLabels P X Y).Bicat C₀} {f f' : i ⟶ j}
    (F : S.Three ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ f')) (g : j ⟶ l) :
    ∃ H, threeMor P C₀ (f := f ≫ g) (g := f' ≫ g) H = threeMor P C₀ F ▷ g ∧
      CenteredBimod.IsInducedFunctor
        (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)).2
        (twoComposite ((twoLabels P X Y).label C₀ f') ((twoLabels P X Y).label C₀ g)).2
        F.1 (𝟙 _) H.1 := by
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_isInducedFunctor
    (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)).2
    (twoComposite ((twoLabels P X Y).label C₀ f') ((twoLabels P X Y).label C₀ g)).2 F.1 (𝟙 _)
  have hid := S.three_id ((twoLabels P X Y).label C₀ g).2
  refine ⟨⟨H, S.three_induced _ _ hH F.2 hid⟩, ?_, hH⟩
  refine (threeMor_hcomp P C₀ F ⟨_, hid⟩ ⟨H, _⟩ hH).symm.trans ?_
  rw [threeMor_id]
  simp

/-- Whiskering on the left is given by an induced functor. -/
theorem exists_whiskerLeft {l : (twoLabels P X Y).Bicat C₀} (f : i ⟶ j) {g g' : j ⟶ l}
    (G : S.Three ((twoLabels P X Y).label C₀ g) ((twoLabels P X Y).label C₀ g')) :
    ∃ H, threeMor P C₀ (f := f ≫ g) (g := f ≫ g') H = f ◁ threeMor P C₀ G ∧
      CenteredBimod.IsInducedFunctor
        (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)).2
        (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g')).2
        (𝟙 _) G.1 H.1 := by
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_isInducedFunctor
    (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)).2
    (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g')).2 (𝟙 _) G.1
  have hid := S.three_id ((twoLabels P X Y).label C₀ f).2
  refine ⟨⟨H, S.three_induced _ _ hH hid G.2⟩, ?_, hH⟩
  refine (threeMor_hcomp P C₀ ⟨_, hid⟩ G ⟨H, _⟩ hH).symm.trans ?_
  rw [threeMor_id]
  simp

section Cover

variable {W : BrTensCat k} (π : BrTensCat.Product X.1 Y.1.bop W) (hS : S.IsBrFus)

/-- The product of the two objects as a labelled 1-morphism. -/
noncomputable abbrev base (C₀ : Comparison (isComplete_oneHom P X Y) B) :
    (twoLabels P X Y).Bicat C₀ :=
  ⟨⟨productAlg π, one_productAlg π hS X.2 Y.2⟩⟩

/-- The regular bimodule category of a 1-morphism with left action restricted to the product. -/
noncomputable abbrev restrictedRegular {D : (twoLabels P X Y).Bicat C₀}
    (e : PairExtension π D.val.1.functor) : base π hS C₀ ⟶ D :=
  (⟨restrictLeft e (CenteredBimod.regular D.val.1),
    two_restrictLeft e hS X.2 Y.2 (S.two_regular D.val.2)⟩ :
      S.Two ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩ D.val)

/-- The unit is a value of a counit that becomes a split epimorphism after whiskering. -/
theorem exists_obj_iso_unit {D : (twoLabels P X Y).Bicat C₀}
    (e : PairExtension π D.val.1.functor) {G : D ⟶ base π hS C₀}
    (E : S.Three ((twoLabels P X Y).label C₀ (G ≫ restrictedRegular π hS e))
      ((twoLabels P X Y).label C₀ (𝟙 D)))
    (hs : ∃ s, s ≫ restrictedRegular π hS e ◁ threeMor P C₀ E ≫
      (Bicategory.rightUnitor (restrictedRegular π hS e)).hom = 𝟙 _) :
    ∃ x, Nonempty (E.1.toHom.toBimoduleFunctor.toFunctor.obj x ≅ 𝟙_ D.val.1.carrier) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨H, hH, i, -⟩ := exists_whiskerLeft (restrictedRegular π hS e) E
  obtain ⟨R, hR⟩ := exists_threeMor_eq (Bicategory.rightUnitor (restrictedRegular π hS e)).hom
  obtain ⟨Ts, hTs⟩ := exists_threeMor_eq (s ≫ threeMor P C₀ H)
  obtain ⟨Ss, hSs⟩ := exists_threeMor_eq s
  obtain ⟨u⟩ := iso_obj_of_threeMor_comp (F := Ts) (G := R)
    (H := ⟨𝟙 _, S.three_id ((twoLabels P X Y).label C₀ (restrictedRegular π hS e)).2⟩)
    (by rw [hTs, hR, hH, Category.assoc, hs]; exact (threeMor_id _).symm) (𝟙_ D.val.1.carrier)
  obtain ⟨v⟩ := iso_obj_of_threeMor_comp (F := Ss) (G := H) (H := Ts) (by rw [hSs, hTs])
    (𝟙_ D.val.1.carrier)
  let c := (twoComposite ((twoLabels P X Y).label C₀ (restrictedRegular π hS e))
    ((twoLabels P X Y).label C₀ (G ≫ restrictedRegular π hS e))).2.toComposite
  let c' := (twoComposite ((twoLabels P X Y).label C₀ (restrictedRegular π hS e))
    ((twoLabels P X Y).label C₀ (𝟙 D))).2.toComposite
  obtain ⟨y, ⟨w⟩⟩ := exists_iso_pure c
    (restrictLeftBimodComposite e ((twoLabels P X Y).label C₀ (G ≫ restrictedRegular π hS e)).1)
    (𝟙_ D.val.1.carrier) (fun q => ⟨q, ⟨(λₗ q).symm⟩⟩)
    (Ss.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.val.1.carrier))
  let r : D.val.1.carrier := R.1.toHom.toBimoduleFunctor.toFunctor.obj
    ((c'.functor.functor.obj (𝟙_ D.val.1.carrier)).obj (𝟙_ D.val.1.carrier))
  let z : D.val.1.carrier := E.1.toHom.toBimoduleFunctor.toFunctor.obj y
  obtain ⟨a⟩ := nonempty_obj_pure_iso c' R.1.toHom (𝟙_ D.val.1.carrier) z
  exact ⟨r ⊙ₗ y, ⟨(Functor.LeftLinear.μₗIso E.1.toHom.toBimoduleFunctor.toFunctor r y).symm ≪≫
    (a ≪≫ R.1.toHom.toBimoduleFunctor.toFunctor.mapIso
      ((i (𝟙_ D.val.1.carrier) y).symm ≪≫
        H.1.toHom.toBimoduleFunctor.toFunctor.mapIso w.symm ≪≫ v) ≪≫ u)⟩⟩

/-- **Covering.** For every 1-morphism there is a 2-morphism from the product of the two objects
whose counit, whiskered by any 2-morphism, reaches every object. -/
theorem exists_cover (D : (twoLabels P X Y).Bicat C₀) :
    ∃ f : base π hS C₀ ⟶ D, ∀ (G : D ⟶ base π hS C₀) (ε : G ≫ f ⟶ 𝟙 D),
      (∃ s, s ≫ f ◁ ε ≫ (Bicategory.rightUnitor f).hom = 𝟙 f) →
        ∀ {E : (twoLabels P X Y).Bicat C₀} {M : D ⟶ E}
          (Z : S.Three ((twoLabels P X Y).label C₀ M) ((twoLabels P X Y).label C₀ M))
          (t : G ≫ f ≫ M ⟶ M),
          t ≫ threeMor P C₀ Z =
              (Bicategory.associator G f M).inv ≫ ε ▷ M ≫ (Bicategory.leftUnitor M).hom →
            ∀ m, ∃ m', Nonempty (Z.1.toHom.toBimoduleFunctor.toFunctor.obj m' ≅ m) := by
  obtain ⟨e⟩ := nonempty_pairExtension_productAlg π D.val.1
  refine ⟨restrictedRegular π hS e, fun G ε hs {E M} Z t ht m => ?_⟩
  obtain ⟨ε', rfl⟩ := exists_threeMor_eq ε
  obtain ⟨x, ⟨u⟩⟩ := exists_obj_iso_unit π hS e ε' hs
  obtain ⟨H, hH, i, -⟩ := exists_whiskerRight ε' M
  obtain ⟨L, hL⟩ := exists_threeMor_eq (Bicategory.leftUnitor M).hom
  have : IsIso (threeMor P C₀ L) := hL ▸ inferInstance
  obtain ⟨q, ⟨a⟩⟩ := exists_iso_obj_of_isIso (F := L) m
  obtain ⟨n, ⟨b⟩⟩ := exists_iso_pure
    (twoComposite ((twoLabels P X Y).label C₀ (𝟙 D)) ((twoLabels P X Y).label C₀ M)).2.toComposite
    (BimodCatB.Composite.ofLeftAction ((twoLabels P X Y).label C₀ M).1.toBimodCatB)
    (𝟙_ D.val.1.carrier) (fun q₀ => ⟨q₀, ⟨(λₗ q₀).symm⟩⟩) q
  let p := ((twoComposite ((twoLabels P X Y).label C₀ (G ≫ restrictedRegular π hS e))
    ((twoLabels P X Y).label C₀ M)).2.toComposite.functor.functor.obj x).obj n
  obtain ⟨Al, hAl⟩ := exists_threeMor_eq (Bicategory.associator G (restrictedRegular π hS e) M).inv
  have : IsIso (threeMor P C₀ Al) := hAl ▸ inferInstance
  obtain ⟨p', ⟨c⟩⟩ := exists_iso_obj_of_isIso (F := Al) p
  obtain ⟨T, rfl⟩ := exists_threeMor_eq t
  obtain ⟨V, hV⟩ := exists_threeMor_eq (threeMor P C₀ T ≫ threeMor P C₀ Z)
  obtain ⟨AH, hAH⟩ := exists_threeMor_eq (threeMor P C₀ Al ≫ threeMor P C₀ H)
  obtain ⟨v₁⟩ := iso_obj_of_threeMor_comp (F := T) (G := Z) (H := V) hV.symm p'
  obtain ⟨v₂⟩ := iso_obj_of_threeMor_comp (F := AH) (G := L) (H := V)
    (by rw [hAH, hV, ht, hAl, hH, hL, Category.assoc]) p'
  obtain ⟨v₃⟩ := iso_obj_of_threeMor_comp (F := Al) (G := H) (H := AH) hAH.symm p'
  exact ⟨_, ⟨v₁ ≪≫ v₂.symm ≪≫ L.1.toHom.toBimoduleFunctor.toFunctor.mapIso
    (v₃.symm ≪≫ H.1.toHom.toBimoduleFunctor.toFunctor.mapIso c ≪≫ i x n ≪≫
      ((twoComposite ((twoLabels P X Y).label C₀ (𝟙 D))
        ((twoLabels P X Y).label C₀ M)).2.toComposite.functor.functor.mapIso u).app n ≪≫
      b.symm) ≪≫ a⟩⟩

end Cover

end BraidedDualizability.TwoCells
