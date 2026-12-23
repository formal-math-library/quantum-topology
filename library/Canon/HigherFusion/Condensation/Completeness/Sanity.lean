import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherFusion.Condensation.CompletenessModels
import Canon.Lemmas.HigherFusion.Condensation.ModelExistence
import Canon.Lemmas.HigherFusion.Condensation.ModelIndependence
import Canon.Lemmas.HigherFusion.Condensation.MonadExtension
import Canon.Lemmas.HigherFusion.Condensation.RetractLift
import Canon.Lemmas.HigherFusion.Condensation.SuspensionComplete
import Canon.Lemmas.HigherFusion.Condensation.SuspensionMonads
import Canon.Models.FurtherTheory.Condensation.CategoryExtensionComplete
import Canon.Models.FurtherTheory.Condensation.UnitRetractionMonad
import Canon.Models.FurtherTheory.Condensation.WalkingMonadAlgebra
import Canon.Models.HigherFusion.Condensation.MonadNerve
import Canon.Models.HigherFusion.Condensation.NerveSplitting

/-!
# Tests of condensation monads and condensation completeness

With one direction: in the nerve of a category whose isomorphisms are identities the condensation
monads are the idempotents, and the nerve is condensation complete exactly when idempotents
split; the monad part of the walking condensation contains `X` and not `Y`. With two directions:
the walking monad is a non-unital special Frobenius algebra in the homotopy 2-category; a
category seen as a 2-category is complete when idempotents split in it, and the monoid of an
idempotent is not, the splitting appearing once the retract is adjoined; in a delooping with
non-invertible 2-arrows a monad on an arrow that is no idempotent splits; suspensions separate
local completeness from completeness. Completeness does not depend on the model of the walking
condensation.
-/

namespace HigherFusion.CompletenessSanity

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

/-- Every 0-category is condensation complete. -/
theorem isCondensationComplete_zero (C : NUpleSimplicialSpace.{u} 0) : IsCondensationComplete C :=
  trivial

/-- With one direction every space is locally condensation complete. -/
theorem isLocallyCondensationComplete_one (C : NUpleSimplicialSpace.{u} 1) :
    IsLocallyCondensationComplete C :=
  fun _ _ => trivial

/-- The nerve of the category with one arrow is condensation complete. -/
theorem isCondensationComplete_point :
    IsCondensationComplete (discreteSpace.obj (nerve (Discrete PUnit.{u + 1}))) := by
  refine isCondensationComplete_succ_of_models (fun _ _ => trivial) fun R i _ φ => ?_
  obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve (Discrete PUnit.{u + 1})) φ
  let x : (discreteSpace.obj (nerve (Discrete PUnit.{u + 1}))).Obj :=
    nerveEquiv.symm (Discrete.mk PUnit.unit)
  refine ⟨coherentNat.ofNatTrans (constMap x R), congrArg SSet.π₀.mk
    ((coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_))⟩
  ext1
  funext k
  refine discrete_hom_ext fun s => ?_
  exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The nerve of a category with at most one arrow between two objects, such as a partially
ordered set, is condensation complete: its only idempotents are identities. -/
theorem isCondensationComplete_thin {C : Type u} [Category.{u} C] [Quiver.IsThin C] :
    IsCondensationComplete (discreteSpace.obj (nerve C)) := by
  refine isCondensationComplete_succ_of_models (fun _ _ => trivial) fun R i hi φ => ?_
  obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) φ
  have := hi.1.2.1 (zeroIndex 1)
  have id_app : ∀ (v : zeroIndex 1 ⟶ zeroIndex 1) (x : R.Obj),
      (R.map v.op).app (op ⦋0⦌) x = x := fun v x => by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
    rfl
  let x₀ : (modelMonad i).Obj :=
    ⟨objMap i (condensationPresentationX 1), fun v => mem_componentsSubcomplex_zero.2
      (congrArg SSet.π₀.mk (id_app v _))⟩
  have joined : ∀ x : (modelMonad i).Obj,
      (α.app (op (zeroIndex 1))).app (op ⦋0⦌) x =
        (α.app (op (zeroIndex 1))).app (op ⦋0⦌) x₀ := by
    intro x
    have hx : SSet.π₀.mk x.1 = SSet.π₀.mk x₀.1 := by
      have h := Set.mem_singleton_iff.1 (mem_componentsSubcomplex_zero.1 (x.2 (𝟙 _)))
      rw [id_app] at h
      exact h
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hx
    let d : SSet.Edge (X := (modelMonad i).obj (op (zeroIndex 1))) x x₀ :=
      SSet.Edge.mk ⟨e.edge, fun v => mem_componentsSubcomplex_of_vertex 0 (by
        have h := Set.mem_singleton_iff.1 (mem_componentsSubcomplex_zero.1 (x.2 v))
        rw [vertex, ← NatTrans.naturality_apply, ← SimplexCategory.δ_one_eq_const]
        exact (congrArg (fun z => SSet.π₀.mk ((R.map v.op).app (op ⦋0⦌) z)) e.src_eq).trans h)⟩
        (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    exact discrete_app_edge (α.app (op (zeroIndex 1))) d
  let c : (discreteSpace.obj (nerve C)).Obj := (α.app (op (zeroIndex 1))).app (op ⦋0⦌) x₀
  refine ⟨coherentNat.ofNatTrans (constMap c R), congrArg SSet.π₀.mk
    ((coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_))⟩
  ext1
  funext k
  refine discrete_hom_ext fun s => ?_
  refine CategoryTheory.Functor.ext (fun j => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  let v : zeroIndex 1 ⟶ k.unop := fun l =>
    SimplexCategory.const ⦋0⦌ (k.unop l) (Fin.cast (by rw [Subsingleton.elim l 0]; rfl) j)
  have h := congrArg (fun f => f.app (op ⦋0⦌) s) (α.naturality v.op)
  exact (congrArg (fun w : ComposableArrows C 0 => w.obj 0) (h.symm.trans (joined _))).symm

/-- The restriction of a functor out of a space under the presentation splits. -/
theorem splits_restriction {n : ℕ} {R C : NUpleSimplicialSpace.{u} n}
    (i : condensationPresentation.{u} n ⟶ R) (ψ : (coherentNat R C) _⦋0⦌) :
    SplitsIn i ((coherentNat.precomp (modelMonadι i) C).app (op ⦋0⦌) ψ) :=
  ⟨ψ, rfl⟩

/-- In every category the condensation monad of an idempotent splits exactly when the idempotent
does. -/
theorem splits_idempotentMonad_iff {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hR : IsNFoldSegal R)
    (G : R ⟶ discreteSpace.obj (nerve WalkingRetract.{u})) (hG : i ≫ G = toWalkingRetract.{u})
    (H : modelMonad i ⟶
      discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))
    (hH : H ≫ discreteSpace.map (nerveMap WalkingRetract.IsEndOnly.ι) =
      modelMonadι i ≫ G)
    {C : Type u} [Category.{u} C] {a : C} (e : a ⟶ a) (w : e ≫ e = e) :
    SplitsIn i (coherentNat.ofNatTrans
      (H ≫ discreteSpace.map (nerveMap (WalkingRetract.descIdem e w)))) ↔
      ∃ (b : C) (p : a ⟶ b) (j : b ⟶ a), j ≫ p = 𝟙 b ∧ p ≫ j = e := by
  refine ⟨exists_split_of_splits i hR G hG H hH e w, fun ⟨b, p, j, h₁, h₂⟩ => ?_⟩
  refine ⟨coherentNat.ofNatTrans (G ≫ discreteSpace.map (nerveMap (WalkingRetract.desc p j h₁))),
    congrArg SSet.π₀.mk ((coherentNat.precomp_ofNatTrans _ _).trans
      (congrArg coherentNat.ofNatTrans ?_))⟩
  have hd : WalkingRetract.IsEndOnly.{u}.ι ⋙ WalkingRetract.desc p j h₁ =
      WalkingRetract.descIdem e w := by
    refine CategoryTheory.Functor.ext (fun ⟨x, hx⟩ => by subst hx; rfl) ?_
    rintro ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨k⟩
    change WalkingRetract.Hom _ _ at k
    cases k
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact h₂.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  change modelMonadι i ≫ G ≫ _ = H ≫ _
  rw [← reassoc_of% hH, ← Functor.map_comp, ← hd]
  rfl

/-- The monad in the walking retract contains the big object. -/
theorem big_mem_monad :
    ∃ x : (modelMonad toWalkingRetract.{u}).Obj,
      objMap (modelMonadι toWalkingRetract.{u}) x =
        nerveEquiv.symm WalkingRetract.big := by
  refine ⟨⟨nerveEquiv.symm WalkingRetract.big, fun v => mem_componentsSubcomplex_zero.2 ?_⟩, rfl⟩
  refine Set.mem_singleton_iff.2 (congrArg SSet.π₀.mk ?_)
  rw [objMap_toWalkingRetract_X, hom_zeroIndex_ext v (𝟙 _)]
  exact ComposableArrows.ext₀ rfl

/-- The monad in the walking retract does not contain the small object. -/
theorem small_not_mem_monad (x : (modelMonad toWalkingRetract.{u}).Obj) :
    objMap (modelMonadι toWalkingRetract.{u}) x ≠
      nerveEquiv.symm WalkingRetract.small := by
  intro h
  have hx := Set.mem_singleton_iff.1
    (mem_componentsSubcomplex_zero.1 (x.2 (𝟙 (zeroIndex 1))))
  have h' := congrArg (discreteHomEquiv (𝟙 ((discreteSpace.obj
    (nerve WalkingRetract.{u})).obj (op (zeroIndex 1))))) hx
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  have h'' := congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
    ((h'.trans objMap_toWalkingRetract_X).symm.trans (Eq.trans (ComposableArrows.ext₀ rfl) h))
  exact WalkingRetract.noConfusion h''

/-- The idempotent of the category of endomorphisms of the big object does not split. -/
theorem idem_no_splitting :
    ∀ (b : WalkingRetract.IsEndOnly.{u}.FullSubcategory)
      (p : (⟨.big, rfl⟩ : WalkingRetract.IsEndOnly.{u}.FullSubcategory) ⟶ b) (j : b ⟶ ⟨.big, rfl⟩),
      j ≫ p = 𝟙 b → p ≫ j ≠ ObjectProperty.homMk WalkingRetract.idem := by
  rintro ⟨b, rfl⟩ ⟨p⟩ ⟨j⟩ h h'
  have h₁ := congrArg InducedCategory.Hom.hom h
  have h₂ := congrArg InducedCategory.Hom.hom h'
  change WalkingRetract.Hom _ _ at p j
  cases p <;> cases j <;>
    first
      | exact WalkingRetract.idem_ne_id h₁
      | exact WalkingRetract.idem_ne_id h₂.symm

/-- The monad of an idempotent without a splitting does not split. -/
theorem exists_monad_not_splits :
    ∃ φ : (coherentNat (modelMonad toWalkingRetract.{u})
      (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))) _⦋0⦌,
      ¬ SplitsIn toWalkingRetract φ :=
  exists_not_splits _ WalkingRetract.isCompleteNFoldSegal_nerve.1 (𝟙 _) (Category.comp_id _)
    _ (InducedCategory.hom_ext rfl) idem_no_splitting

/-- Idempotents split in a category with a condensation complete nerve. -/
theorem idempotent_splits {C : Type u} [Category.{u} C]
    (hC : IsCondensationComplete (discreteSpace.obj (nerve C))) {a : C} (e : a ⟶ a)
    (w : e ≫ e = e) : ∃ (b : C) (p : a ⟶ b) (j : b ⟶ a), j ≫ p = 𝟙 b ∧ p ≫ j = e := by
  obtain ⟨R, i, hi⟩ := HigherFusion.exists_walkingCondensation.{u} 1
  exact exists_split_of_isCondensationComplete i hi hC e w

/-- The monoid of an idempotent is not condensation complete, although its nerve is a complete
Segal space. -/
theorem monoid_not_complete :
    ¬ IsCondensationComplete
      (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)) := by
  intro hC
  obtain ⟨b, p, j, h₁, h₂⟩ := idempotent_splits hC
    (ObjectProperty.homMk WalkingRetract.idem :
      (⟨.big, rfl⟩ : WalkingRetract.IsEndOnly.{u}.FullSubcategory) ⟶ ⟨.big, rfl⟩)
    (InducedCategory.hom_ext rfl)
  exact idem_no_splitting b p j h₁ h₂

/-- The nerve of the monoid of an idempotent is a complete Segal space. -/
theorem monoid_isCompleteNFoldSegal :
    IsCompleteNFoldSegal
      (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)) := by
  refine (discreteSpace.isCompleteNFoldSegal_nerve_iff _).2 fun a b f hf => ?_
  obtain ⟨a, rfl⟩ := a
  obtain ⟨b, rfl⟩ := b
  refine ⟨rfl, InducedCategory.hom_ext ?_⟩
  have : IsIso f.hom := inferInstanceAs (IsIso (WalkingRetract.IsEndOnly.ι.map f))
  obtain ⟨h, e⟩ := WalkingRetract.eq_eqToHom_of_isIso f.hom
  exact e

/-- A walking condensation monad classifies idempotents: one of its endomorphisms of `X` is
idempotent and, into a category in which idempotents split and every isomorphism is an identity,
each idempotent is the value there of exactly one condensation monad. -/
theorem monad_classifies_idempotents {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hi : IsFreeOn i) :
    ∃ (x₀ : (modelMonad i).Obj) (e₀ : hoCat.mk x₀ ⟶ hoCat.mk x₀),
      objMap (modelMonadι i) x₀ = objMap i (condensationPresentationX 1) ∧
      e₀ ≫ e₀ = e₀ ∧
      ∀ {C : Type u} [Category.{u} C] [IsIdempotentComplete C],
        (∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) →
        ∀ (a : C) (e : a ⟶ a), e ≫ e = e →
          ∃! α : modelMonad i ⟶ discreteSpace.obj (nerve C),
            ∃ h : (hoCat.map α ⋙ hoCat.ofNerve C).obj (hoCat.mk x₀) = a,
              (hoCat.map α ⋙ hoCat.ofNerve C).map e₀ = eqToHom h ≫ e ≫ eqToHom h.symm :=
  exists_idempotent_classifying i hi (isCompleteNFoldSegal_walkingCondensationMonad i hi)
    (Condensation.π₀_mk_obj_eq_X_or_Y hi)

/-- Where every isomorphism is an identity, condensation completeness of the nerve of a category is
the splitting of its idempotents. -/
theorem isCondensationComplete_nerve {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) :
    IsCondensationComplete (discreteSpace.obj (nerve C)) ↔ IsIdempotentComplete C :=
  isCondensationComplete_nerve_iff hC

/-- Idempotents split in the walking retract. -/
theorem isIdempotentComplete_walkingRetract : IsIdempotentComplete WalkingRetract.{u} := by
  refine ⟨fun X p _ => ?_⟩
  change WalkingRetract.Hom X X at p
  cases p
  · exact ⟨.big, 𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _⟩
  · exact ⟨.small, WalkingRetract.incl, WalkingRetract.proj, rfl, rfl⟩
  · exact ⟨.small, 𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _⟩

/-- The nerve of the walking retract, a category with an idempotent other than an identity and
two parallel arrows, is condensation complete. -/
theorem isCondensationComplete_walkingRetract :
    IsCondensationComplete (discreteSpace.obj (nerve WalkingRetract.{u})) :=
  (isCondensationComplete_nerve_iff fun _ _ h _ => WalkingRetract.eq_eqToHom_of_isIso h).2
    isIdempotentComplete_walkingRetract

/-- A condensation monad whose idempotent is not an identity splits in the walking retract. -/
theorem exists_nontrivial_monad_splits {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hi : IsFreeOn i) :
    ∃ (x₀ : (modelMonad i).Obj) (e₀ : hoCat.mk x₀ ⟶ hoCat.mk x₀)
      (α : modelMonad i ⟶ discreteSpace.obj (nerve WalkingRetract.{u})),
      HEq ((hoCat.map α ⋙ hoCat.ofNerve _).map e₀) WalkingRetract.idem ∧
        SplitsIn i (coherentNat.ofNatTrans α) := by
  have := isIdempotentComplete_walkingRetract.{u}
  obtain ⟨x₀, e₀, -, -, h⟩ := monad_classifies_idempotents i hi
  obtain ⟨α, ⟨hx, hα⟩, -⟩ := h (fun _ _ k _ => WalkingRetract.eq_eqToHom_of_isIso k)
    WalkingRetract.big WalkingRetract.idem rfl
  exact ⟨x₀, e₀, α, (CategoryTheory.conj_eqToHom_iff_heq _ _ hx hx).1 hα,
    (Condensation.forall_splitsIn_iff hi fun _ => discrete_kanComplex _).2
      isCondensationComplete_walkingRetract.2 _⟩

/-- The idempotent of `X` in a walking condensation monad is not an identity. -/
theorem exists_idempotent_ne_id {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hi : IsFreeOn i) :
    ∃ (x₀ : (modelMonad i).Obj) (e₀ : hoCat.mk x₀ ⟶ hoCat.mk x₀),
      e₀ ≫ e₀ = e₀ ∧ e₀ ≠ 𝟙 _ := by
  have := isIdempotentComplete_walkingRetract.{u}
  obtain ⟨x₀, e₀, -, w, h⟩ := monad_classifies_idempotents i hi
  obtain ⟨α, ⟨hx, hα⟩, -⟩ := h (fun _ _ k _ => WalkingRetract.eq_eqToHom_of_isIso k)
    WalkingRetract.big WalkingRetract.idem rfl
  refine ⟨x₀, e₀, w, fun he => WalkingRetract.idem_ne_id ?_⟩
  rw [he, CategoryTheory.Functor.map_id] at hα
  have h' := congrArg (fun k => eqToHom hx.symm ≫ k ≫ eqToHom hx) hα
  simpa using h'.symm

/-- Where every isomorphism is an identity, two functors out of a walking condensation that split
one monad in a nerve are equal: a splitting is unique. -/
theorem eq_of_restriction_eq {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hi : IsFreeOn i) {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (β β' : R ⟶ discreteSpace.obj (nerve C))
    (h : modelMonadι i ≫ β = modelMonadι i ≫ β') : β = β' :=
  splitting_unique i hi hC h

/-- Idempotents do not all split in the monoid of an idempotent. -/
theorem not_isIdempotentComplete_monoid :
    ¬ IsIdempotentComplete WalkingRetract.IsEndOnly.{u}.FullSubcategory := fun h => by
  obtain ⟨b, j, p, h₁, h₂⟩ := h.idempotents_split _
    (ObjectProperty.homMk WalkingRetract.idem :
      (⟨.big, rfl⟩ : WalkingRetract.IsEndOnly.{u}.FullSubcategory) ⟶ ⟨.big, rfl⟩)
    (InducedCategory.hom_ext rfl)
  exact idem_no_splitting b p j h₁ h₂

/-- The monoid of an idempotent, seen as a 2-category with identity 2-arrows only, is a complete
2-fold Segal space that is locally condensation complete: its categories of arrows are sets. -/
theorem isLocallyCondensationComplete_monoid_extension :
    IsCompleteNFoldSegal
        (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)).extension ∧
      IsLocallyCondensationComplete
        (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)).extension :=
  ⟨Condensation.isCompleteNFoldSegal_extension_nerve
      ((discreteSpace.isCompleteNFoldSegal_nerve_iff _).1 monoid_isCompleteNFoldSegal),
    Condensation.isLocallyCondensationComplete_extension_discreteSpace _⟩

/-- That 2-category is not condensation complete, although its categories of arrows are: over every
free model the splitting clause fails for some condensation monad. -/
theorem monoid_extension_not_complete :
    ¬ IsCondensationComplete
        (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)).extension ∧
      ∀ {R : NUpleSimplicialSpace.{u} 2} (i : condensationPresentation.{u} 2 ⟶ R), IsFreeOn i →
        ∃ φ : (coherentNat (modelMonad i)
          (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)).extension) _⦋0⦌,
          ¬ SplitsIn i φ :=
  ⟨Condensation.not_isCondensationComplete_extension,
    fun i hi => Condensation.exists_not_splits_extension i hi⟩

/-- The point is a condensation complete `n`-category for every `n`. -/
theorem isCondensationComplete_const_point (n : ℕ) :
    IsCondensationComplete (NUpleSimplicialSpace.const.{u} n Δ[0]) :=
  Condensation.isCondensationComplete_of_subsingleton fun _ L =>
    ⟨fun s t => point_obj_ext (j := L) s t⟩

/-- The suspension of the walking retract, a 2-category with a non-trivial category of morphisms,
is locally condensation complete: that category is the walking retract, in which the idempotent
splits. -/
theorem isLocallyCondensationComplete_suspension_walkingRetract :
    IsLocallyCondensationComplete
        (suspension.obj (discreteSpace.obj (nerve WalkingRetract.{u}))) ∧
      Nonempty (discreteSpace.obj (nerve WalkingRetract.{u}) ≅
        (suspension.obj (discreteSpace.obj (nerve WalkingRetract.{u}))).homSpace
          (suspensionPt _ 0) (suspensionPt _ 1)) :=
  have := isIso_suspensionToHom (discreteSpace.obj (nerve WalkingRetract.{u}))
  ⟨Condensation.isLocallyCondensationComplete_suspension _ isCondensationComplete_walkingRetract,
    ⟨asIso (suspensionToHom _)⟩⟩

/-- The suspension of the monoid of an idempotent has a hom that is not condensation complete,
so it is neither locally condensation complete nor condensation complete. -/
theorem suspension_not_locally_complete :
    ¬ IsLocallyCondensationComplete
        (suspension.obj (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))) ∧
      ¬ IsCondensationComplete
        (suspension.obj
          (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))) := by
  have key : ¬ IsLocallyCondensationComplete
      (suspension.obj
        (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))) := by
    intro h
    have := isIso_suspensionToHom
      (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))
    exact monoid_not_complete (Condensation.isCondensationComplete_of_spaceIso
      (asIso (suspensionToHom _)).symm
      (h (suspensionPt _ 0) (suspensionPt _ 1)))
  exact ⟨key, fun h => key h.1⟩

/-- An `(∞, n + 1)`-category is condensation complete exactly when it is locally condensation
complete and every monad splits over every free model of the walking condensation: the choice of
the model does not matter. -/
theorem isCondensationComplete_succ_iff {n : ℕ} (C : NUpleSimplicialSpace.{u} (n + 1))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) :
    IsCondensationComplete C ↔ IsLocallyCondensationComplete C ∧
      ∀ (R : NUpleSimplicialSpace.{u} (n + 1))
        (i : condensationPresentation.{u} (n + 1) ⟶ R),
        IsFreeOn i → ∀ φ : (coherentNat (modelMonad i) C) _⦋0⦌, SplitsIn i φ :=
  isCondensationComplete_succ_iff_models C kC

/-- An object of the walking condensation monad. -/
theorem X_mem_walkingCondensationMonad (n : ℕ) :
    ∃ x : (walkingCondensationMonad.{u} n).Obj,
      objMap (walkingCondensationMonadι n) x = condensationShapeX n := by
  refine ⟨⟨condensationShapeX n, fun v => mem_componentsSubcomplex_zero.2 ?_⟩, rfl⟩
  rw [hom_zeroIndex_ext v (𝟙 _), op_id, (condensationShape n).map_id]
  exact rfl

/-- The walking condensation monad does not contain the object `Y`, which is condensed onto. -/
theorem Y_not_mem_walkingCondensationMonad (x : (walkingCondensationMonad.{u} 1).Obj) :
    objMap (walkingCondensationMonadι 1) x ≠ condensationShapeY 1 := by
  intro h
  have hx := x.2 (𝟙 (zeroIndex 1))
  rw [op_id, (condensationShape 1).map_id] at hx
  exact π₀_mk_objMap_X_ne_Y (isFreeOn_condensationShapeUnit 1) ((Set.mem_singleton_iff.1
    (mem_componentsSubcomplex_zero.1 hx)).symm.trans (congrArg SSet.π₀.mk h))

/-- An idempotent without a splitting gives a condensation monad that does not split. -/
theorem exists_condensationMonad_not_splits_one :
    ∃ φ : (coherentNat (walkingCondensationMonad.{u} 1)
      (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory))) _⦋0⦌,
      ¬ Splits φ := by
  obtain ⟨G, hG⟩ := exists_lift_toWalkingRetract (isFreeOn_condensationShapeUnit.{u} 1)
  exact exists_not_splits _ (isFreeOn_condensationShapeUnit.{u} 1).1.1 G hG
    _ (InducedCategory.hom_ext rfl) idem_no_splitting

/-- The walking condensation monad of the walking 1-condensation classifies idempotents. -/
theorem walkingCondensationMonad_classifies_idempotents :
    ∃ (x₀ : (walkingCondensationMonad.{u} 1).Obj) (e₀ : hoCat.mk x₀ ⟶ hoCat.mk x₀),
      objMap (walkingCondensationMonadι 1) x₀ = condensationShapeX 1 ∧
      e₀ ≫ e₀ = e₀ ∧
      ∀ {C : Type u} [Category.{u} C] [IsIdempotentComplete C],
        (∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) →
        ∀ (a : C) (e : a ⟶ a), e ≫ e = e →
          ∃! α : walkingCondensationMonad 1 ⟶ discreteSpace.obj (nerve C),
            ∃ h : (hoCat.map α ⋙ hoCat.ofNerve C).obj (hoCat.mk x₀) = a,
              (hoCat.map α ⋙ hoCat.ofNerve C).map e₀ = eqToHom h ≫ e ≫ eqToHom h.symm :=
  monad_classifies_idempotents _ (isFreeOn_condensationShapeUnit 1)

/-- The walking condensation monad classifies idempotents also where they need not split: in a
full subcategory of a category in which they do and every isomorphism is an identity, such as the
monoid of an idempotent, each idempotent is the value of exactly one condensation monad. -/
theorem walkingCondensationMonad_classifies_idempotents_fullSubcategory :
    ∃ (x₀ : (walkingCondensationMonad.{u} 1).Obj) (e₀ : hoCat.mk x₀ ⟶ hoCat.mk x₀),
      objMap (walkingCondensationMonadι 1) x₀ = condensationShapeX 1 ∧
      e₀ ≫ e₀ = e₀ ∧
      ∀ {D : Type u} [Category.{u} D] [IsIdempotentComplete D],
        (∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) →
        ∀ (P : ObjectProperty D) (a : P.FullSubcategory) (e : a ⟶ a), e ≫ e = e →
          ∃! α : walkingCondensationMonad 1 ⟶ discreteSpace.obj (nerve P.FullSubcategory),
            ∃ h : (hoCat.map α ⋙ hoCat.ofNerve P.FullSubcategory).obj (hoCat.mk x₀) = a,
              (hoCat.map α ⋙ hoCat.ofNerve P.FullSubcategory).map e₀ =
                eqToHom h ≫ e ≫ eqToHom h.symm := by
  obtain ⟨x₀, e₀, hx₀, he₀, hcl⟩ := walkingCondensationMonad_classifies_idempotents.{u}
  refine ⟨x₀, e₀, hx₀, he₀, fun {D _ _} hD P a e w => ?_⟩
  obtain ⟨β, ⟨hb, hβ⟩, huniq⟩ := hcl hD a.obj e.hom (congrArg InducedCategory.Hom.hom w)
  have := (isFreeOn_condensationShapeUnit.{u} 1).1.2.1 (zeroIndex 1)
  let M := walkingCondensationMonad.{u} 1
  let η := Functor.whiskerLeft (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op (nerveMap P.ι)
  have inj : ∀ k, Function.Injective (η.app k) := fun k =>
    Condensation.injective_nerveMap_app P _
  obtain ⟨H, hH⟩ := Condensation.exists_factor_discrete η inj β fun k x => by
    let c : ComposableArrows D (k.unop 0).len := (β.app k).app (op ⦋0⦌) x
    have hc : ∀ j, P (c.obj j) := fun j => by
      let v : zeroIndex 1 ⟶ k.unop := fun l =>
        SimplexCategory.const ⦋0⦌ (k.unop l) (Fin.cast (by rw [Subsingleton.elim l 0]) j)
      have e₁ := (congrArg (fun f => f.app (op ⦋0⦌) x) (β.naturality v.op)).symm.trans
        (Condensation.app_obj_eq_of_monad (condensationShapeUnit.{u} 1)
          (β.app (op (zeroIndex 1))) ((M.map v.op).app (op ⦋0⦌) x) x₀)
      exact (congrArg (fun s : ComposableArrows D 0 => s.obj 0) e₁).trans hb ▸ a.property
    exact ⟨P.lift c hc, rfl⟩
  have key : ∀ α : M ⟶ discreteSpace.obj (nerve P.FullSubcategory),
      hoCat.map (α ≫ discreteSpace.map (nerveMap P.ι)) ⋙ hoCat.ofNerve D =
        (hoCat.map α ⋙ hoCat.ofNerve P.FullSubcategory) ⋙ P.ι := fun α => by
    rw [hoCat.map_comp, Functor.assoc, hoCat.map_nerveMap_comp_ofNerve, Functor.assoc]
  let H' : M ⟶ discreteSpace.obj (nerve P.FullSubcategory) := H
  have hH' : H' ≫ discreteSpace.map (nerveMap P.ι) = β := hH
  have hobj : (hoCat.map H' ⋙ hoCat.ofNerve P.FullSubcategory).obj (hoCat.mk x₀) = a :=
    ObjectProperty.FullSubcategory.ext
      ((Functor.congr_obj (key H') _).symm.trans (by rw [hH']; exact hb))
  refine ⟨H', ⟨hobj, P.ι.map_injective ?_⟩, fun α ⟨h, hα⟩ => ?_⟩
  · have h₁ := Functor.congr_hom (key H').symm e₀
    rw [Functor.comp_map] at h₁
    rw [h₁, Functor.congr_hom (congrArg (fun γ => hoCat.map γ ⋙ hoCat.ofNerve D) hH') e₀, hβ]
    simp
  · have hb' : (hoCat.map (α ≫ discreteSpace.map (nerveMap P.ι)) ⋙ hoCat.ofNerve D).obj
        (hoCat.mk x₀) = a.obj := by
      rw [key α]
      exact congrArg (·.obj) h
    have e' := huniq _ ⟨hb', by
      rw [Functor.congr_hom (key α) e₀, Functor.comp_map, hα]
      simp⟩
    ext1
    funext k
    refine discrete_hom_ext fun x => inj k ?_
    exact congrArg (fun t => (t.app k).app (op ⦋0⦌) x) (e'.trans hH'.symm)

/-- A condensation monad with an idempotent other than an identity splits in the walking retract. -/
theorem exists_nontrivial_condensationMonad_splits :
    ∃ (x₀ : (walkingCondensationMonad.{u} 1).Obj) (e₀ : hoCat.mk x₀ ⟶ hoCat.mk x₀)
      (α : walkingCondensationMonad 1 ⟶ discreteSpace.obj (nerve WalkingRetract.{u})),
      HEq ((hoCat.map α ⋙ hoCat.ofNerve _).map e₀) WalkingRetract.idem ∧
        Splits (coherentNat.ofNatTrans α) :=
  exists_nontrivial_monad_splits _ (isFreeOn_condensationShapeUnit 1)

/-- In the monoid of an idempotent, seen as a 2-category with identity 2-arrows, some condensation
monad does not split. -/
theorem exists_condensationMonad_not_splits :
    ∃ φ : (coherentNat (walkingCondensationMonad.{u} 2)
      (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)).extension) _⦋0⦌,
      ¬ Splits φ :=
  Condensation.exists_not_splits_extension _ (isFreeOn_condensationShapeUnit 2)

/-- The walking 2-condensation monad is a non-unital special Frobenius algebra on an arrow of
its object: all arrows from `X` to itself in the walking condensation are arrows of the monad,
and the composite `f ≫ g` through `Y`, where the identity of `Y` is a retract of `g ≫ f`, has an
associative multiplication and a coassociative comultiplication with the Frobenius laws and
composite the identity. -/
theorem walkingCondensationMonad_two_algebra :
    letI := homotopyTwoCategory (n := 0) (condensationShape.{u} 2)
      FurtherTheory.Condensation.isNFoldSegal_condensationShape_two
    ∀ x : (condensationShape.{u} 2).Obj, x = condensationShapeX 2 →
      ∃ (x₀ : (walkingCondensationMonad.{u} 2).Obj) (f : x ⟶ condensationShapeY 2)
        (g : condensationShapeY 2 ⟶ x) (P : Bicategory.CondensationMonad (f ≫ g)),
        objMap (walkingCondensationMonadι 2) x₀ = x ∧
          IsIso (homSpaceMap (n := 1) (walkingCondensationMonadι 2) x₀ x₀) ∧
          Nonempty (Retract (𝟙 (condensationShapeY.{u} 2)) (g ≫ f)) ∧
          P.comul ≫ Bicategory.whiskerRight P.comul (f ≫ g) ≫
              (Bicategory.associator (f ≫ g) (f ≫ g) (f ≫ g)).hom =
            P.comul ≫ Bicategory.whiskerLeft (f ≫ g) P.comul :=
  FurtherTheory.Condensation.exists_walkingMonad_algebra

/-- The walking retract, seen as a 2-category with identity 2-arrows, is a complete 2-fold Segal
space with an idempotent endomorphism other than an identity, and it is condensation complete. -/
theorem isCondensationComplete_extension_walkingRetract :
    IsCompleteNFoldSegal (discreteSpace.obj (nerve WalkingRetract.{u})).extension ∧
      IsCondensationComplete (discreteSpace.obj (nerve WalkingRetract.{u})).extension :=
  have := isIdempotentComplete_walkingRetract.{u}
  ⟨Condensation.isCompleteNFoldSegal_extension_nerve fun _ _ h _ =>
      WalkingRetract.eq_eqToHom_of_isIso h,
    FurtherTheory.Condensation.isCondensationComplete_extension_nerve fun _ _ h _ =>
      WalkingRetract.eq_eqToHom_of_isIso h⟩

/-- A category in which idempotents split and every isomorphism is an identity, seen as a
2-category with identity 2-arrows, is condensation complete. -/
theorem isCondensationComplete_extension_of_isIdempotentComplete {C : Type u} [Category.{u} C]
    [IsIdempotentComplete C] (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) :
    IsCondensationComplete (discreteSpace.obj (nerve C)).extension :=
  FurtherTheory.Condensation.isCondensationComplete_extension_nerve hC

/-- Adjoining the splitting of the idempotent makes a 2-condensation monad split: some monad in
the monoid of the idempotent, seen as a 2-category, does not split, and splits in the walking
retract. -/
theorem exists_monad_splits_after_adjoining :
    ∃ φ : (coherentNat (walkingCondensationMonad.{u} 2)
      (discreteSpace.obj (nerve WalkingRetract.IsEndOnly.{u}.FullSubcategory)).extension) _⦋0⦌,
      ¬ Splits φ ∧ Splits ((coherentNat.postcomp (walkingCondensationMonad.{u} 2)
        ((extensionFunctor 1).map
          (discreteSpace.map (nerveMap WalkingRetract.IsEndOnly.{u}.ι)))).app (op ⦋0⦌) φ) := by
  obtain ⟨φ, hφ⟩ := Condensation.exists_not_splits_extension _ (isFreeOn_condensationShapeUnit 2)
  exact ⟨φ, hφ, isCondensationComplete_extension_walkingRetract.2.2 _⟩

open FurtherTheory.Condensation in
/-- In the delooping of monotone partial bijections under juxtaposition, an `(∞, 2)`-category
whose 2-arrows need not be invertible, a condensation monad splits whose arrow `1` is no
identity and no idempotent: its square is `2`, of which it is a retract. -/
theorem exists_nonidempotent_condensationMonad_splits :
    IsCompleteNFoldSegal juxtapositionDeloop.{u} ∧
      oneArrow.{u} ≠ 𝟙 _ ∧ oneArrow.{u} ≫ oneArrow ≠ oneArrow ∧
      ∃ (φ : walkingCondensationMonad.{u} 2 ⟶ juxtapositionDeloop.{u})
        (e : ((walkingCondensationMonad.{u} 2).obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌),
        (φ.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) e = ComposableArrows.mk₁ oneArrow ∧
          Splits (coherentNat.ofNatTrans φ) :=
  ⟨isCompleteNFoldSegal_juxtapositionDeloop, oneArrow_ne.1, oneArrow_ne.2,
    exists_splits_unitRetraction⟩

/-- The suspension of the walking retract, a 2-category with a non-trivial category of morphisms,
is condensation complete: its only endomorphisms are identities, so every monad is constant. -/
theorem isCondensationComplete_suspension_walkingRetract :
    IsCondensationComplete (suspension.obj (discreteSpace.obj (nerve WalkingRetract.{u}))) := by
  refine isCondensationComplete_succ_of_models
    isLocallyCondensationComplete_suspension_walkingRetract.1 fun R i hi φ => ?_
  have := hi.1.2.1 (zeroIndex 2)
  exact Condensation.exists_restriction_eq_suspension (fun _ _ _ _ => Function.bijective_id) _ φ

/-- The walking monad does not depend on the free replacement: for every free model `i` of the
walking condensation, the monad of that model and the chosen one map by levelwise weak
equivalences to one monad, compatibly with equivalences of the walking condensations that keep
the generators. -/
theorem exists_zigzag_modelMonad {n : ℕ} {R : NUpleSimplicialSpace.{u} n}
    {i : condensationPresentation.{u} n ⟶ R} (hi : IsFreeOn i) :
    ∃ (R' : NUpleSimplicialSpace.{u} n) (j : condensationPresentation.{u} n ⟶ R')
      (g : condensationShape.{u} n ⟶ R') (g' : R ⟶ R')
      (a : walkingCondensationMonad.{u} n ⟶ modelMonad j) (b : modelMonad i ⟶ modelMonad j),
      (∀ K, IsWeakEquivalence (g.app K) ∧ IsWeakEquivalence (g'.app K) ∧
        IsWeakEquivalence (a.app K) ∧ IsWeakEquivalence (b.app K)) ∧
      condensationShapeUnit n ≫ g = j ∧ i ≫ g' = j ∧
      a ≫ modelMonadι j = walkingCondensationMonadι n ≫ g ∧
      b ≫ modelMonadι j = modelMonadι i ≫ g' := by
  let η := (freeReplacementUnit.{u} n).app R
  let g : condensationShape.{u} n ⟶ _ := (freeReplacement.{u} n).map i
  have nat : condensationShapeUnit n ≫ g = i ≫ η :=
    ((freeReplacementUnit.{u} n).naturality i).symm
  have hη : ∀ K, IsWeakEquivalence (η.app K) :=
    Condensation.isWeakEquivalence_app_of_precomp η hi.1 (isFreeOn_freeReplacementUnit R).1
      (isFreeOn_freeReplacementUnit R).2
  have hg : ∀ K, IsWeakEquivalence (g.app K) := by
    refine Condensation.isWeakEquivalence_app_of_precomp g (isFreeOn_condensationShapeUnit n).1
      (isFreeOn_freeReplacementUnit R).1 fun D hD =>
        IsWeakEquivalence.of_comp_right ((isFreeOn_condensationShapeUnit n).2 D hD) ?_
    have e : coherentNat.precomp g D ≫ coherentNat.precomp (condensationShapeUnit n) D =
        coherentNat.precomp η D ≫ coherentNat.precomp i D :=
      (coherentNat.precomp_comp (condensationShapeUnit n) g D).symm.trans
        ((congrArg (fun t => coherentNat.precomp t D) nat).trans
          (coherentNat.precomp_comp i η D))
    exact e ▸ ((isFreeOn_freeReplacementUnit R).2 D hD).comp (hi.2 D hD)
  have mem : ∀ {A : NUpleSimplicialSpace.{u} n} (k : condensationPresentation.{u} n ⟶ A)
      (f : A ⟶ (freeReplacement.{u} n).obj R), k ≫ f = i ≫ η →
      ∀ x : A.Obj, SSet.π₀.mk x ∈ monadComponent k →
        SSet.π₀.mk (objMap f x) ∈ monadComponent (i ≫ η) := fun k f e x hx => by
    refine Set.mem_singleton_iff.2 (((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (f.app (op (zeroIndex n)))) (Set.eq_of_mem_singleton hx)).trans
        (SSet.mapπ₀_mk _ _))).trans ?_)
    exact congrArg (fun t => SSet.π₀.mk (objMap t (condensationPresentationX n))) e
  have mem' : ∀ {A : NUpleSimplicialSpace.{u} n} (k : condensationPresentation.{u} n ⟶ A)
      (f : A ⟶ (freeReplacement.{u} n).obj R), k ≫ f = i ≫ η →
      (∀ K, IsWeakEquivalence (f.app K)) →
      ∀ x : A.Obj, SSet.π₀.mk (objMap f x) ∈ monadComponent (i ≫ η) →
        SSet.π₀.mk x ∈ monadComponent k := fun k f e hf x hx => by
    refine Set.mem_singleton_iff.2 ((hf (op (zeroIndex n))).bijective_mapπ₀.1 ?_)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (Set.eq_of_mem_singleton hx).trans
      (congrArg (fun t => SSet.π₀.mk (objMap t (condensationPresentationX n))) e.symm)
  exact ⟨_, i ≫ η, g, η, fullSubMap g (mem _ g nat), fullSubMap η (mem i η rfl),
    fun K => ⟨hg K, hη K,
      Condensation.isWeakEquivalence_fullSubMap g hg _ (mem' _ g nat hg) K,
      Condensation.isWeakEquivalence_fullSubMap η hη _ (mem' i η rfl hη) K⟩,
    nat, rfl, fullSubMap_comp_fullSubι g _, fullSubMap_comp_fullSubι η _⟩

end HigherFusion.CompletenessSanity
