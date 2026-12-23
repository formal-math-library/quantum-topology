import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Indecomposable
import Canon.Other.Proofs.Lemmas.Category.Center.MopEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.OppositeMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Fusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.CounitTranslations
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Monodromy
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.MoritaFinite

/-!
# A central algebra composed with its opposite

Let `C` be an `A`-`B`-central algebra whose functor from `A` to the centre is bijective on
morphisms and reaches, up to direct summands, every compact object centralising the image of `B`.
If the composite `Q` of `C` with its second opposite has only scalar central endomorphisms of the
unit, then `Q` is equivalent to the identity of `A`, by finite semisimple bimodules.

* `BraidedDualizability.Objects.areFiniteEquivalent_id_of_centraliser`: the equivalence.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction

namespace BraidedDualizability.Objects

open Canon

universe w

attribute [local instance] endofunctorMonoidalCategory Cardinal.fact_isRegular_aleph0
  monoidalOppositePreadditive MonoidalCategory.selfLeftAction

section

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- If passing `Z` commutes with the shift of `z` at the unit, the double braiding of `Z` and `z`
is trivial. -/
theorem monodromy_eq_of_exchange (Z z : DrinfeldCenter V)
    (h : ((λ_ (𝟙_ V ⊗ Z.1)).hom ▷ z.1 ≫ (z.2.β (𝟙_ V ⊗ Z.1)).inv ≫ (ρ_ _).inv) ≫
        DrinfeldCenter.throughPair Z z.1 (𝟙_ V) (𝟙_ V) =
      DrinfeldCenter.throughPair Z (𝟙_ V) (𝟙_ V) z.1 ≫
        ((λ_ (𝟙_ V)).hom ▷ z.1 ≫ (z.2.β (𝟙_ V)).inv ≫ (ρ_ _).inv) ▷ Z.1) :
    (Z.2.β z.1).hom ≫ (z.2.β Z.1).hom = 𝟙 _ := by
  let c : (𝟙_ V ⊗ (𝟙_ V ⊗ Z.1)) ⊗ z.1 ⟶ Z.1 ⊗ z.1 := (𝟙_ V ◁ (λ_ Z.1).hom ≫ (λ_ Z.1).hom) ▷ z.1
  let c' : z.1 ⊗ Z.1 ⟶ ((z.1 ⊗ 𝟙_ V) ⊗ 𝟙_ V) ⊗ Z.1 := ((ρ_ z.1).inv ≫ (ρ_ _).inv) ▷ Z.1
  have hu : ∀ W : DrinfeldCenter V, (W.2.β (𝟙_ V)).hom = (ρ_ W.1).hom ≫ (λ_ W.1).inv :=
    fun W => DrinfeldCenter.halfBraiding_unit W.2
  have hu' : (z.2.β (𝟙_ V)).inv = (λ_ z.1).hom ≫ (ρ_ z.1).inv := by
    rw [← cancel_epi (z.2.β (𝟙_ V)).hom, Iso.hom_inv_id, hu]
    simp
  have hz : (z.2.β (𝟙_ V ⊗ Z.1)).inv =
      (λ_ Z.1).hom ▷ z.1 ≫ (z.2.β Z.1).inv ≫ z.1 ◁ (λ_ Z.1).inv := by
    have hn := z.2.naturality (λ_ Z.1).hom
    rw [← cancel_epi (z.2.β (𝟙_ V ⊗ Z.1)).hom, Iso.hom_inv_id, ← reassoc_of% hn,
      Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id]
  have hl : ((λ_ (𝟙_ V ⊗ Z.1)).hom ▷ z.1 ≫ (z.2.β (𝟙_ V ⊗ Z.1)).inv ≫ (ρ_ _).inv) ≫
      DrinfeldCenter.throughPair Z z.1 (𝟙_ V) (𝟙_ V) = c ≫ (z.2.β Z.1).inv ≫ c' := by
    simp only [DrinfeldCenter.throughPair, hu, hz, c, c']
    monoidal
  have hr : DrinfeldCenter.throughPair Z (𝟙_ V) (𝟙_ V) z.1 ≫
      ((λ_ (𝟙_ V)).hom ▷ z.1 ≫ (z.2.β (𝟙_ V)).inv ≫ (ρ_ _).inv) ▷ Z.1 =
        c ≫ (Z.2.β z.1).hom ≫ c' := by
    simp only [DrinfeldCenter.throughPair, hu', c, c']
    monoidal
  rw [hl, hr, cancel_epi, cancel_mono] at h
  rw [← h, Iso.inv_hom_id]

end

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k} {C : CentralAlgebra A B}
  {Q : CentralAlgebra A A} {γ : CentralAlgebraComposition C C.mopInv Q}
  (G : Q.carrier ⥤ (CocontinuousLinearFunctor k C.mopInv.carrier C.mopInv.carrier)ᴹᵒᵖ) [G.Monoidal]
  (α : γ.proj ⋙ G ≅ C.mopInvPairing.copairAction) [NatTrans.IsMonoidal α.hom]

/-- An object of the centre whose passage commutes with the action of the middle isomorphism
centralises the image of the second category. -/
theorem monodromy_eq_of_middle
    (hmid : ∀ b, G.map (γ.middle.hom.app b) ≫
        α.hom.app (𝟙_ C.carrier, (C.mopInv.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ C.mopInv.carrier) ≫
        C.mopInvPairing.comiddle.hom.app b)
    (Z : DrinfeldCenter C.mopInv.carrier)
    (hZ : ∀ {p q : C.mopInv.carrierᴹᵒᵖ × C.mopInv.carrier}
        (m : (CentralAlgebra.unfoldPairs C ⋙ γ.proj).obj p ⟶
          (CentralAlgebra.unfoldPairs C ⋙ γ.proj).obj q) (x : C.mopInv.carrier),
      letI := leftActionOfCocontinuous G
      (CentralAlgebra.counitTwoSidedAction G α).action m (x ⊗ Z.1) ≫
          DrinfeldCenter.throughPair Z q.2 x q.1.unmop =
        DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫
          (CentralAlgebra.counitTwoSidedAction G α).action m x ▷ Z.1)
    (b : B.carrier) :
    (Z.2.β (C.mopInv.central.left.obj b).1).hom ≫
      ((C.mopInv.central.left.obj b).2.β Z.1).hom = 𝟙 _ := by
  let z := C.mopInv.central.left.obj b
  let p : C.mopInv.carrierᴹᵒᵖ × C.mopInv.carrier := (mop z.1, 𝟙_ _)
  let q : C.mopInv.carrierᴹᵒᵖ × C.mopInv.carrier := (mop (𝟙_ _), z.1)
  let _ := leftActionOfCocontinuous G
  have hact : ∀ x, (CentralAlgebra.counitTwoSidedAction G α).action (p := p) (q := q)
      (γ.middle.hom.app b) x = (λ_ x).hom ▷ z.1 ≫ (z.2.β x).inv ≫ (ρ_ _).inv := fun x => by
    change (α.inv.app ((C.central.right.obj b).1, 𝟙_ C.mopInv.carrier)).unmop.hom.app x ≫
      (G.map (γ.middle.hom.app b)).unmop.hom.app x ≫
        (α.hom.app (𝟙_ C.carrier, z.1)).unmop.hom.app x = _
    have h₁ : α.inv.app ((C.central.right.obj b).1, 𝟙_ C.mopInv.carrier) ≫
        G.map (γ.middle.hom.app b) ≫ α.hom.app (𝟙_ C.carrier, z.1) =
          C.mopInvPairing.comiddle.hom.app b := by
      erw [hmid b]
      exact Iso.inv_hom_id_assoc (α.app _) _
    refine (congrArg (fun t => t.unmop.hom.app x) h₁).trans ?_
    simp only [CentralAlgebra.MopPairing.comiddle, Iso.trans_hom, NatTrans.comp_app]
    dsimp
    have e₁ : C.mopInvPairing.coinclLeftIso.hom.app (C.central.right.obj b).1 = 𝟙 _ :=
      Prod.ext rfl rfl
    have e₂ : C.mopInvPairing.rightIso.hom.app b = 𝟙 _ := rfl
    have e₃ : C.mopInvPairing.coinclRightIso.inv.app (C.mopInv.central.left.obj b).1 = 𝟙 _ :=
      Prod.ext rfl rfl
    rw [e₁, e₂, e₃]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  have h := hZ (p := p) (q := q) (γ.middle.hom.app b) (𝟙_ _)
  erw [hact, hact] at h
  exact monodromy_eq_of_exchange Z z h

omit α in
/-- An algebra with a fully faithful central functor from a braided fusion category is non-zero. -/
theorem not_isZero_unit (hA : A.IsBraidedFusion)
    (hff : Function.Bijective fun f : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier => C.central.left.map f) :
    ¬ IsZero (𝟙_ C.carrier) := by
  intro h
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  have := hfA.simple_unit
  have hz : IsZero (C.central.left.obj (𝟙_ A.carrier)).1 :=
    h.of_iso ((DrinfeldCenter.forget C.carrier).mapIso
      (Functor.Monoidal.εIso C.central.left)).symm
  exact id_nonzero (𝟙_ A.carrier) (hff.1 (DrinfeldCenter.hom_ext (hz.eq_of_src _ _)))

omit G α in
/-- The composite of a central algebra with its second opposite is the identity, when the first
category maps fully faithfully to the centre, onto the centraliser of the second. -/
theorem areFiniteEquivalent_id_of_centraliser [CharZero k]
    (γ : CentralAlgebraComposition C C.mopInv Q) (hA : A.IsBraidedFusion)
    (hB : B.IsBraidedFusion) (hC : C.IsMultifusion)
    (hff : ∀ a a' : A.carrier, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} a' →
      Function.Bijective fun f : a ⟶ a' => C.central.left.map f)
    (hcent : ∀ W : DrinfeldCenter C.carrier, IsFinitelyPresentable.{w} W.1 →
      (∀ b : B.carrier, ((C.central.right.obj b).2.β W.1).hom ≫
        (W.2.β (C.central.right.obj b).1).hom = 𝟙 _) →
      ∃ a : A.carrier, Nonempty (Retract W (C.central.left.obj a)))
    (hQ : ∀ e : 𝟙_ Q.carrier ⟶ 𝟙_ Q.carrier, (∀ X, leftScalar e X = rightScalar e X) →
      ∃ c : k, c • 𝟙 (𝟙_ Q.carrier) = e) :
    AreFiniteEquivalent Q (CentralAlgebra.id A) := by
  have hCm := hC.mopInv
  obtain ⟨G, _, α, hα, hG, hmid⟩ := C.mopInvPairing.exists_leftExtension γ
  have := hα
  have hQm := γ.isMultifusion hB hC hCm
  obtain ⟨iA, hfA⟩ := _root_.id hA
  let _ := iA.abelian
  have hne : ¬ IsZero (𝟙_ C.carrier) :=
    not_isZero_unit hA (hff _ _
      (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ hfA.simple_unit)
      (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ hfA.simple_unit))
  obtain ⟨iC, hC'⟩ := _root_.id hCm
  let _ := iC.abelian
  have : IsFinitelyPresentable.{w} (𝟙_ C.mopInv.carrier) :=
    IsIndFiniteSemisimple.isFinitelyPresentable_unit k
      (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
      fun X hX => (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
  let M := C.mopInvPairing.counit G α hG
  refine areFiniteEquivalent_of_morita M hQm hA.id_isMultifusion ⟨iC, hC'.toIsIndFiniteSemisimple⟩
    (fun d d' hd hd' φ hφ => ?_) (fun F hF => ?_) ?_
  · exact CentralAlgebra.existsUnique_actionHomRight_counit G α hG
      ((DrinfeldCenter.bijective_mopFunctor_map _ _).comp (hff d d' hd hd')) φ hφ
  · have := CentralAlgebra.preservesColimits_counit G α hG
    let _ : MonoidalCategory M.carrier := (inferInstance : MonoidalCategory C.mopInv.carrier)
    let J : M.carrierᴹᵒᵖ × M.carrier ⥤ Q.carrier := CentralAlgebra.unfoldPairs C ⋙ γ.proj
    let _ : J.Monoidal := (inferInstance : (CentralAlgebra.unfoldPairs C ⋙ γ.proj).Monoidal)
    let S : TwoSidedAction J := CentralAlgebra.counitTwoSidedAction G α
    let R : (CentralAlgebra.id A).carrier ⥤ DrinfeldCenter M.carrier := C.mopInv.central.right
    have := M.toPresentableLinearCategory.isLocallyPresentable
    have : IsFinitelyPresentable.{w} (𝟙_ M.carrier) :=
      (inferInstance : IsFinitelyPresentable.{w} (𝟙_ C.mopInv.carrier))
    refine S.exists_retract_actionObj (k := k) (R := R)
      (CentralAlgebra.counitTranslationIso G α hG)
      (CentralAlgebra.counitTranslationIso_comparison G α hG) γ
      (fun q => ⟨((mopMopEquivalence C.carrier).inverse.obj q.1, q.2), ⟨Iso.refl _⟩⟩)
      hG (fun Z hc hZ => ?_) F hF
    let Z' : DrinfeldCenter C.carrierᴹᵒᵖ := Z
    have hZ' : IsFinitelyPresentable.{w} Z'.1 := hc
    obtain ⟨W, hW, ⟨e⟩⟩ := DrinfeldCenter.exists_mopFunctor_obj_iso Z'
    have : IsFinitelyPresentable.{w} W.1 := by
      rw [hW]
      exact isCardinalPresentable_of_equivalence Z'.1 _ (mopEquiv C.carrier).symm
    obtain ⟨a, ⟨r⟩⟩ := hcent W this fun b => by
      let z := C.mopInv.central.left.obj b
      have hm : (β_ Z' z).hom ≫ (β_ z Z').hom = 𝟙 _ :=
        DrinfeldCenter.hom_ext (monodromy_eq_of_middle G α hmid Z hZ b)
      exact monodromy_eq_of_mop W (C.central.right.obj b) (monodromy_eq_of_iso e.symm z hm)
    exact ⟨a, ⟨(Retract.ofIso e.symm).trans (r.map DrinfeldCenter.mopFunctor)⟩⟩
  · obtain ⟨iQ, hQ'⟩ := _root_.id hQm
    let _ := iQ.abelian
    have iM : IsAbelianCategory M.carrier := iC
    let _ := iM.abelian
    have : IsIndFiniteSemisimple k M.carrier := hC'.toIsIndFiniteSemisimple
    refine exists_retract_unit_of_indecomposable M.isCocontinuousLinear_left'
      M.isCocontinuousLinear_left hQ ⟨𝟙_ C.mopInv.carrier, fun h => hne ?_⟩
    exact (IsZero.iff_id_eq_zero _).2 (congrArg Quiver.Hom.unmop ((IsZero.iff_id_eq_zero _).1 h))

end BraidedDualizability.Objects
