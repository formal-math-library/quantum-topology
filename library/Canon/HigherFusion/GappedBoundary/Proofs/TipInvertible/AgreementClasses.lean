/-
Fully faithful composition read from agreement on classes of 2-morphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.HomSemisimple
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SplitClasses
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.FixedComposition
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.HigherFusion.GappedBoundary.AgreementFullFaithful
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.FurtherProofs.TVRT.Proofs.CircleMultifusion

/-!
# Full faithfulness from classes

* `HigherFusion.homMk_comp_eq_id_of_full_faithful_compRight`: an arrow, composition with which
  is fully faithful, and its right adjoint make a retraction of the identity on classes, when
  3-morphisms at the far end are regular.
* `HigherFusion.FusEmbedding.exists_comp_comp_eq_self_hom`: 3-morphisms out of a unit are regular.
* `HigherFusion.FusEmbedding.full_faithful_of_agreement`: a left adjoint that keeps multiples and
  agrees on objects with a fully faithful functor is fully faithful.
-/

open CategoryTheory Limits HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

universe w₁ v₁ u₁ w v u

/-- In a semisimple category every morphism has a quasi-inverse. -/
theorem exists_comp_comp_eq_self {k : Type w} [Field k] {M : Type u} [Category.{v} M]
    [Preadditive M] [Linear k M] [IsLocallyFinite k M] [IsSemisimple M] {x y : M} (c : x ⟶ y) :
    ∃ t : y ⟶ x, c ≫ t ≫ c = c := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have hp := fun X : M => projective_of_isSemisimple_of_isLocallyFinite (C := M) k X
  have := hp (Abelian.image c)
  have := hp (cokernel c)
  let s := Projective.factorThru (𝟙 (Abelian.image c)) (Abelian.factorThruImage c)
  have hs : s ≫ Abelian.factorThruImage c = 𝟙 _ := Projective.factorThru_comp _ _
  let σ := Projective.factorThru (𝟙 (cokernel c)) (cokernel.π c)
  have hσ : σ ≫ cokernel.π c = 𝟙 _ := Projective.factorThru_comp _ _
  let r : y ⟶ Abelian.image c :=
    kernel.lift (cokernel.π c) (𝟙 y - cokernel.π c ≫ σ) (by simp [hσ])
  have hr : Abelian.image.ι c ≫ r = 𝟙 _ := by
    rw [← cancel_mono (Abelian.image.ι c)]
    simp [r, Abelian.image.ι]
  refine ⟨r ≫ s, ?_⟩
  let e := Abelian.factorThruImage c
  let ι := Abelian.image.ι c
  calc c ≫ (r ≫ s) ≫ c = (e ≫ ι) ≫ (r ≫ s) ≫ (e ≫ ι) := by rw [Abelian.image.fac]
    _ = e ≫ (ι ≫ r) ≫ (s ≫ e) ≫ ι := by simp only [Category.assoc]
    _ = c := by rw [hr, hs, Category.id_comp, Category.id_comp, Abelian.image.fac]

/-- An adjunction with invertible unit and a quasi-inverse of the counit: the counit is the
projection of a retract. -/
theorem counit_comp_eq_id_of_isIso_unit {K : Type u₁} [Bicategory.{w₁, v₁} K] {a b : K}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) [IsIso adj.unit]
    (τ : 𝟙 b ⟶ g ≫ f) (h : adj.counit ≫ τ ≫ adj.counit = adj.counit) :
    adj.counit ≫ τ = 𝟙 (g ≫ f) := by
  have h₁ : IsIso (f ◁ adj.counit) := by
    have hl := adj.left_triangle
    rw [Bicategory.leftZigzag, bicategoricalComp] at hl
    have : IsIso ((adj.unit ▷ f ≫ ⊗𝟙.hom) ≫ f ◁ adj.counit) := by
      rw [Category.assoc, hl]; infer_instance
    exact IsIso.of_isIso_comp_left (adj.unit ▷ f ≫ ⊗𝟙.hom) (f ◁ adj.counit)
  have h₂ : IsIso (adj.counit ▷ g) := by
    have hr := adj.right_triangle
    rw [Bicategory.rightZigzag, bicategoricalComp] at hr
    have : IsIso ((g ◁ adj.unit ≫ ⊗𝟙.hom) ≫ adj.counit ▷ g) := by
      rw [Category.assoc, hr]; infer_instance
    exact IsIso.of_isIso_comp_left (g ◁ adj.unit ≫ ⊗𝟙.hom) (adj.counit ▷ g)
  have h₃ : f ◁ (adj.counit ≫ τ) = 𝟙 _ := by
    have e := congrArg (f ◁ ·) h
    simp only [Bicategory.whiskerLeft_comp] at e
    rw [Bicategory.whiskerLeft_comp, ← cancel_mono (f ◁ adj.counit), Category.assoc, e,
      Category.id_comp]
  have h₄ : IsIso (adj.counit ▷ (g ≫ f)) := by
    rw [Bicategory.whiskerRight_comp]; infer_instance
  have h₅ : (g ≫ f) ◁ (adj.counit ≫ τ) = 𝟙 _ := by
    rw [Bicategory.comp_whiskerLeft, h₃]; simp
  have e := Bicategory.whisker_exchange adj.counit (adj.counit ≫ τ)
  rw [h₅, Category.id_comp, ← Category.comp_id (adj.counit ▷ (g ≫ f)), Category.assoc,
    Category.id_comp] at e
  have e' := (cancel_epi (adj.counit ▷ (g ≫ f))).1 e.symm
  rw [Bicategory.id_whiskerLeft, ← cancel_epi (λ_ (g ≫ f)).inv, Iso.inv_hom_id_assoc] at e'
  exact (cancel_mono (λ_ (g ≫ f)).inv).1 (by rw [e', Category.comp_id, Category.id_comp])

/-- **A fully faithful composition retracts on classes.** -/
theorem homMk_comp_eq_id_of_full_faithful_compRight {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj} (k : hoCat (Y.homSpace a b))
    (l : hoCat.mk b ⟶ hoCat.mk a) (h : IsAdjointPair hY (hoCat.homMk k.as) l)
    (hF : (compRight hY a k).Full ∧ (compRight hY a k).Faithful)
    (hreg : ∀ {v w : hoCat (Y.homSpace b b)} (c : v ⟶ w), ∃ t : w ⟶ v, c ≫ t ≫ c = c) :
    hoCat.homMk k.as ≫ l = 𝟙 _ ∧ IsIdRetractClass (l ≫ hoCat.homMk k.as) := by
  obtain ⟨k', l', hk', rfl, ⟨adj₀⟩⟩ := h
  obtain ⟨j⟩ := nonempty_iso_of_homMk_eq hY hk'
  let l₀ : hoCat (Y.homSpace b a) := hoCat.mk l'
  let M := markedHom hY
  let adj : Bicategory.Adjunction ((M a b).obj k) ((M b a).obj l₀) :=
    adj₀.ofIsoLeft ((M a b).mapIso j)
  obtain ⟨i⟩ := nonempty_compRight_markedHom hY (a := a) k
  obtain ⟨_, _⟩ := hF
  let P := Bicategory.postcomp (markedObj hY a) ((M a b).obj k)
  let p : (M a a).inv ⋙ compRight hY a k ⋙ M a b ≅ P := Functor.isoWhiskerLeft _ i ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (M a a).asEquivalence.counitIso P ≪≫ Functor.leftUnitor P
  have : P.Full := Functor.Full.of_iso p
  have : P.Faithful := Functor.Faithful.of_iso p
  have hu : IsIso adj.unit := by
    have h1 : IsIso ((postcompAdjunction adj (markedObj hY a)).unit.app (𝟙 _)) := inferInstance
    have e : (postcompAdjunction adj (markedObj hY a)).unit.app (𝟙 _) =
        (ρ_ _).inv ≫ 𝟙 _ ◁ adj.unit ≫ (α_ _ _ _).inv := by
      change (ρ_ _).inv ≫ _ ◁ adj.unit ≫ (α_ _ _ _).inv ≫ 𝟙 _ ▷ _ = _
      rw [Bicategory.id_whiskerRight]
      exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)
    rw [e] at h1
    have h2 : IsIso (𝟙 (markedObj hY a) ◁ adj.unit ≫ (α_ _ _ _).inv) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ (ρ_ _).inv _ _ h1
    have h3 : IsIso (𝟙 (markedObj hY a) ◁ adj.unit) :=
      IsIso.of_isIso_comp_right _ (α_ _ _ _).inv
    rw [Bicategory.id_whiskerLeft] at h3
    have h4 : IsIso (adj.unit ≫ (λ_ _).inv) := IsIso.of_isIso_comp_left (λ_ _).hom _
    exact IsIso.of_isIso_comp_right _ (λ_ _).inv
  obtain ⟨ia⟩ := nonempty_iso_id_markedHom_idHom hY a
  obtain ⟨ib⟩ := nonempty_iso_id_markedHom_idHom hY b
  constructor
  · let e₁ : hoCat.mk (Y.idHom a) ≅ (compFunctor hY a b a).obj (k, l₀) :=
      (M a a).preimageIso (ia ≪≫ @asIso _ _ _ _ adj.unit hu ≪≫
        (markedCompIsoApp hY k l₀).symm)
    exact (homMk_compFunctor_obj hY k l₀).symm.trans
      ((homMk_eq_of_iso hY e₁.symm).trans (hoCat.homMk_idHom a))
  · let o : hoCat (Y.homSpace b b) := (compFunctor hY b a b).obj (l₀, k)
    let c : o ⟶ hoCat.mk (Y.idHom b) :=
      (M b b).preimage ((markedCompIsoApp hY l₀ k).hom ≫ adj.counit ≫ ib.inv)
    obtain ⟨t, ht⟩ := hreg c
    let τ := ib.inv ≫ (M b b).map t ≫ (markedCompIsoApp hY l₀ k).hom
    have hc : (M b b).map c = (markedCompIsoApp hY l₀ k).hom ≫ adj.counit ≫ ib.inv :=
      (M b b).map_preimage _
    have hτ : adj.counit ≫ τ ≫ adj.counit = adj.counit := by
      have e := congrArg (M b b).map ht
      rw [Functor.map_comp, Functor.map_comp, hc] at e
      rw [← cancel_epi (markedCompIsoApp hY l₀ k).hom, ← cancel_mono ib.inv]
      simp only [τ, Category.assoc] at e ⊢
      exact e
    have h1 := counit_comp_eq_id_of_isIso_unit adj τ hτ
    have h2 : c ≫ t = 𝟙 o := (M b b).map_injective (by
      rw [Functor.map_comp, hc, CategoryTheory.Functor.map_id,
        ← cancel_mono (markedCompIsoApp hY l₀ k).hom, Category.id_comp]
      simp only [Category.assoc]
      exact (congrArg (_ ≫ ·) h1).trans (Category.comp_id _))
    exact ⟨o.as, homMk_compFunctor_obj hY l₀ k, ⟨⟨c, t, h2⟩⟩⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **3-morphisms between 1-morphisms out of a unit are regular.** -/
theorem exists_comp_comp_eq_self_hom {a b : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
    {f o : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    {v w : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f o)} (c : v ⟶ w) :
    ∃ t : w ⟶ v, c ≫ t ≫ c = c := by
  obtain ⟨M, hM, G, hG, -⟩ := E.exists_linearComparison_hom ha f o
  have := M.isFiniteAbelian
  obtain ⟨t, ht⟩ := exists_comp_comp_eq_self (k := ℂ) (G.map c)
  refine ⟨G.preimage t, G.map_injective ?_⟩
  rw [G.map_comp, G.map_comp, G.map_preimage, ht]

/-- **Agreement on objects with a fully faithful functor gives full faithfulness.** -/
theorem full_faithful_of_agreement {a b a' b' : (E.part.obj (1 : ℕ)).Obj}
    (ha : IsUnitObj E.part a) (ha' : IsUnitObj E.part a')
    {f o : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    {l m : ((E.part.obj (1 : ℕ)).homSpace a' b').Obj}
    (F F' : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f o) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace a' b').homSpace l m))
    [F.Full] [F.Faithful] [F'.IsLeftAdjoint]
    (hm : ∀ {d} {φ : d ⟶ d} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := E.part) φ η θ →
      IsUnitMultiple (C := E.part) φ (F'.map η) (F'.map θ))
    (h : ∀ X, Nonempty (F.obj X ≅ F'.obj X)) : F'.Full ∧ F'.Faithful := by
  obtain ⟨M, hM, G, hG, hGl⟩ := E.exists_linearComparison_hom ha f o
  obtain ⟨N, hN, H, hH, hHl⟩ := E.exists_linearComparison_hom ha' l m
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  let K := G.inv ⋙ F ⋙ H
  let K' := G.inv ⋙ F' ⋙ H
  have := IsLocallyFinite.hasFiniteBiproducts ℂ M.carrier
  have := IsLocallyFinite.hasFiniteBiproducts ℂ N.carrier
  have := hasBinaryBiproducts_of_finite_biproducts M.carrier
  have : HasZeroObject M.carrier := hasZeroObject_of_hasFiniteBiproducts _
  have : HasZeroObject N.carrier := hasZeroObject_of_hasFiniteBiproducts _
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts K'
  have : K'.Additive := Functor.additive_of_preservesBinaryBiproducts K'
  have : K'.Linear ℂ := ⟨fun {x y} f z => by
    obtain ⟨θ, hθ⟩ := FurtherProofs.TVRT.exists_isScalarMultiple E z (G.inv.map f)
    have hθ' : θ = G.inv.map (z • f) := by
      refine G.map_injective ((hGl z _ _ hθ).trans ?_)
      simp [Functor.inv]
    have e := hHl z _ _ (isScalarMultiple_map E hm hθ)
    rw [hθ'] at e
    exact e⟩
  obtain ⟨_, _⟩ := full_faithful_of_obj_iso (k := ℂ) K K' fun X =>
    ⟨H.mapIso (h (G.inv.obj X)).some⟩
  let j : F' ≅ G ⋙ K' ⋙ H.inv :=
    (Functor.rightUnitor F').symm ≪≫ Functor.isoWhiskerLeft F' H.asEquivalence.unitIso ≪≫
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight G.asEquivalence.unitIso (F' ⋙ H ⋙ H.inv)
  exact ⟨Functor.Full.of_iso j.symm, Functor.Faithful.of_iso j.symm⟩

end FusEmbedding

end HigherFusion

end
