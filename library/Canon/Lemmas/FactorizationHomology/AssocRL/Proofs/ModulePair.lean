/-
Pairs of modules over an E₁-algebra and algebras over AssocRL.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.ComponentValues
import Canon.Lemmas.FactorizationHomology.AssocRL.Models.Localization
import Canon.Lemmas.FactorizationHomology.AssocRL.Reparam
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# Pairs of modules and algebras over `AssocRL`

Every locally constant algebra on `[-1, 1]` comes from an algebra over `AssocRL`, and the latter
gives the algebra on the line of which the former is a pair of modules.

## Main results

* `ComparisonTheorems.IntervalAlgebra.exists_isOperadMap`
* `ComparisonTheorems.IntervalAlgebra.areNaturallyEquivalentOver_iff_intervals`
* `ComparisonTheorems.IntervalAlgebra.isModulePair_iff_intervals`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL.Operators

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {J : Set ℝ}

/-- An identity of operators is inert. -/
theorem isInert_eqToHom {X Y : AssocRL.Operators.{u}} (e : X = Y) : IsInert (eqToHom e) := by
  subst e
  exact ⟨fun j => ⟨j, rfl, fun _ h => Option.some_injective _ h⟩,
    fun i j h => congrArg X.colour (Option.some_injective _ h)⟩

/-- A locally constant algebra inverts the isotopies of families of basic intervals. -/
theorem isInvertibleEdge_discs (hq : IsSymmetricMonoidal q) {T : (IntervalOp.{u} J).1 ⟶ V}
    (hT : IsSymMonFunctor (IntervalOp J).2 q T) (hT' : IsLocallyConstant J T)
    {e : (nerve (IntervalFam.{u} J)) _⦋1⦌} (he : nerveEdges (isotopies J) e) :
    V.IsInvertibleEdge ((IntervalFam.discs J ≫ T).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h, hf⟩ : isotopies J f := he
  have hb : q.app _ ((IntervalFam.discs J ≫ T).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (forget.map f.1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hT.1 (op ⦋1⦌)) _).trans
      (nerveMap_app_mk₁ (IntervalFam.toOperators J ⋙ forget) f)
  have : IsIso f.1 := hf ▸ inferInstance
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hq.isCoCartesianFibration.1 (Edge.mk' _)
    (isCoCartesianEdge_discs hq hT hT' (hf ▸ isInert_eqToHom h)) ?_
  exact (congrArg NFin.{u + 1}.IsInvertibleEdge hb).mpr (isInvertibleEdge_nerve_mk₁ _)

/-- Every map is equivalent to itself over the base of a coCartesian fibration. -/
theorem areNaturallyEquivalentOver_refl (hq : IsCoCartesianFibration q) {X : SSet.{u + 1}}
    (F : X ⟶ V) : AreNaturallyEquivalentOver q F F :=
  (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨_, CatTransfer.isVerticalHomotopy_const hq F, ι₀_fst_assoc _ _, ι₁_fst_assoc _ _⟩

/-- The image in `[-1, 1]` of a family of intervals of the line. -/
private def famReparamObj (φ : ℝ ≃o Ioo (-1 : ℝ) 1) (X : IntervalFam.{u} univ) :
    IntervalFam.{u} (Icc (-1 : ℝ) 1) := by
  refine ⟨⟨X.down.1, fun i => ⟨(fun x => (φ x : ℝ)) '' (X.down.2 i).1, ?_⟩⟩⟩
  · have h := (X.down.2 i).2
    unfold IsBasic at h ⊢
    obtain ⟨h₁, h₂, h₃, h₄⟩ : (X.down.2 i).1.Nonempty ∧ (X.down.2 i).1.OrdConnected ∧
        IsOpen (X.down.2 i).1 ∧ ¬IsCompact (X.down.2 i).1 := by simpa using h
    have hφ : Topology.IsOpenEmbedding (fun x => (φ x : ℝ)) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal.comp φ.toHomeomorph.isOpenEmbedding
    have hJ : (fun x => (φ x : ℝ)) '' (X.down.2 i).1 ⊆ Icc (-1 : ℝ) 1 := by
      rintro _ ⟨x, _, rfl⟩
      exact Ioo_subset_Icc_self (φ x).2
    exact ⟨hJ, h₁.image _, isPreconnected_iff_ordConnected.1
      ((isPreconnected_iff_ordConnected.2 h₂).image _ hφ.continuous.continuousOn),
      ⟨_, hφ.isOpenMap _ h₃, (inter_eq_left.2 hJ).symm⟩,
      fun hc => h₄ (hφ.toIsEmbedding.toIsInducing.isCompact_iff.2 hc)⟩

private theorem famReparamObj_colour (φ : ℝ ≃o Ioo (-1 : ℝ) 1) (X : IntervalFam.{u} univ) :
    (fun i => IntervalFam.colour (Icc (-1 : ℝ) 1) ((famReparamObj φ X).mem i)) =
      fun i => IntervalFam.colour univ (X.mem i) := by
  have h (U : Set ℝ) : AssocRL.Colour.M = IntervalFam.colour univ U := by
    unfold IntervalFam.colour
    simp
  exact funext fun i => (colour_image φ (X.mem i)).trans (h _)

private theorem famReparamObj_colours (φ : ℝ ≃o Ioo (-1 : ℝ) 1) (X : IntervalFam.{u} univ) :
    (famReparamObj φ X).colours = X.colours :=
  (congrArg AssocRL.Operators.of (famReparamObj_colour φ X) :)

/-- Identities of colours change neither the map nor the fibres of an operator. -/
private theorem famReparam_eqToHom {n m : ℕ} {c d : Fin n → AssocRL.Colour}
    {c' d' : Fin m → AssocRL.Colour} (hX : c = d) (hY : c' = d')
    (eX : (AssocRL.Operators.of c : AssocRL.Operators.{u}) = AssocRL.Operators.of d)
    (eY : (AssocRL.Operators.of d' : AssocRL.Operators.{u}) = AssocRL.Operators.of c')
    (g : (AssocRL.Operators.of d : AssocRL.Operators.{u}) ⟶ AssocRL.Operators.of d') :
    AssocRL.Operators.Hom.map (eqToHom eX ≫ g ≫ eqToHom eY) = AssocRL.Operators.Hom.map g ∧
      ∀ j, AssocRL.Operators.Hom.fibre (eqToHom eX ≫ g ≫ eqToHom eY) j =
        AssocRL.Operators.Hom.fibre g j := by
  subst hX hY
  have e : eqToHom eX ≫ g ≫ eqToHom eY = g := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [e]
  exact ⟨rfl, fun _ => rfl⟩

/-- The image in `[-1, 1]` of a map of families of intervals of the line. -/
private def famReparamMap (φ : ℝ ≃o Ioo (-1 : ℝ) 1) {X Y : IntervalFam.{u} univ} (f : X ⟶ Y) :
    famReparamObj φ X ⟶ famReparamObj φ Y := by
  refine ⟨eqToHom (famReparamObj_colours φ X) ≫ f.1 ≫
    eqToHom (famReparamObj_colours φ Y).symm, ?_⟩
  · obtain ⟨hm, hf⟩ := famReparam_eqToHom (famReparamObj_colour φ X) (famReparamObj_colour φ Y)
      (famReparamObj_colours φ X) (famReparamObj_colours φ Y).symm f.1
    refine ⟨fun i j h => image_mono (f.2.1 i j ((congrFun hm i).symm.trans h)), fun j =>
      (congrArg (List.Pairwise _) (hf j)).mpr ((f.2.2 j).imp fun h => ?_)⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact φ.strictMono (h x hx y hy)

private theorem famReparamMap_map (φ : ℝ ≃o Ioo (-1 : ℝ) 1) {X Y : IntervalFam.{u} univ}
    (f : X ⟶ Y) : AssocRL.Operators.Hom.map (famReparamMap φ f).1 =
      AssocRL.Operators.Hom.map f.1 :=
  (famReparam_eqToHom (famReparamObj_colour φ X) (famReparamObj_colour φ Y)
    (famReparamObj_colours φ X) (famReparamObj_colours φ Y).symm f.1).1

/-- The families of intervals of the line as families of intervals of `[-1, 1]`. -/
private def famReparam (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IntervalFam.{u} univ ⥤ IntervalFam.{u} (Icc (-1 : ℝ) 1) where
  obj := famReparamObj φ
  map := famReparamMap φ
  map_id X := by
    apply Subtype.ext
    change eqToHom (famReparamObj_colours φ X) ≫ 𝟙 X.colours ≫
      eqToHom (famReparamObj_colours φ X).symm = 𝟙 (famReparamObj φ X).colours
    simp
  map_comp {X Y Z} f g := by
    apply Subtype.ext
    change eqToHom (famReparamObj_colours φ X) ≫ (f.1 ≫ g.1) ≫
      eqToHom (famReparamObj_colours φ Z).symm =
        (eqToHom (famReparamObj_colours φ X) ≫ f.1 ≫ eqToHom (famReparamObj_colours φ Y).symm) ≫
          eqToHom (famReparamObj_colours φ Y) ≫ g.1 ≫ eqToHom (famReparamObj_colours φ Z).symm
    simp

private theorem famReparam_toOperators (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    famReparam.{u} φ ⋙ IntervalFam.toOperators (Icc (-1 : ℝ) 1) = IntervalFam.toOperators univ :=
  CategoryTheory.Functor.ext (famReparamObj_colours φ) fun _ _ _ => rfl

private theorem famReparam_discs (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    nerveMap (famReparam.{u} φ) ≫ IntervalFam.discs (Icc (-1 : ℝ) 1) =
      IntervalFam.discs univ ≫ reparam φ := by
  have h : famReparam.{u} φ ⋙ IntervalFam.toFam (Icc (-1 : ℝ) 1) =
      IntervalFam.toFam univ ⋙ reparamFunctor φ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (ULift.down_injective (Subtype.ext (famReparamMap_map φ f)))
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  let X : ComposableArrows (IntervalFam.{u} univ) n.unop.len := x
  have h' : X ⋙ famReparam.{u} φ ⋙ IntervalFam.toFam (Icc (-1 : ℝ) 1) =
      X ⋙ IntervalFam.toFam univ ⋙ reparamFunctor φ := by rw [h]
  exact h'

variable [hq : IsSymmetricMonoidal q]

/-- **Every locally constant algebra on `[-1, 1]` comes from an algebra over `AssocRL`.** -/
theorem exists_isOperadMap {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    (hT : IsSymMonFunctor (IntervalOp (Icc (-1 : ℝ) 1)).2 q T)
    (hT' : IsLocallyConstant (Icc (-1 : ℝ) 1) T) : ∃ S, IsOperadMap assocRL.2 q S ∧
      AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ S)
        (IntervalFam.discs (Icc (-1) 1) ≫ T) := by
  have : Quasicategory assocRL.{u + 1}.1 :=
    inferInstanceAs (Quasicategory (nerve AssocRL.Operators.{u + 1}))
  obtain ⟨S, hS, h⟩ := exists_extension_over_of_isLocalizationAt (I := FinPtd.{u + 1})
    (q := assocRL.2) hq.isCoCartesianFibration isLocalizationAt_toOperators
      (fun _ he => isInvertibleEdge_discs hq hT hT' he)
        (congrArg (IntervalFam.discs _ ≫ ·) hT.1).symm
  refine ⟨S, isOperadMap_of_isCoCartesianEdge_toOperators hS fun f hf => ?_, h⟩
  exact (h.isCoCartesianEdge_app_iff hq.isCoCartesianFibration _).2
    (isCoCartesianEdge_discs hq hT hT' hf)

/-- A map that is equivalent to an algebra on `J` is one. -/
theorem isAlgebra_of_equivalent {T T' : (IntervalOp.{u} J).1 ⟶ V} (hT : IsAlgebra J q T)
    (e : AreNaturallyEquivalentOver q T T') : IsAlgebra J q T' := by
  have hq' := hq.isCoCartesianFibration
  have := hq'.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (IntervalOp.{u} J).1 := inferInstanceAs (Quasicategory (nerve (Fam J)))
  exact ⟨hq, ⟨(CatTransfer.comp_eq_of_areNaturallyEquivalentOver e).trans hT.2.1.1,
    fun f hf => (e.isCoCartesianEdge_app_iff hq' f).1 (hT.2.1.2 f hf)⟩, fun U U' hU =>
      (isInvertibleEdge_map_iff_of_areNaturallyEquivalent e.areNaturallyEquivalent _).1
        (hT.2.2 U U' hU)⟩

variable {S S' : assocRL.{u + 1}.1 ⟶ V} {T T' : (IntervalOp.{u} J).1 ⟶ V}

/-- **The algebra on `J` that `S` gives is unique** up to equivalence, and equivalent algebras over
`AssocRL` give equivalent ones. -/
theorem areNaturallyEquivalentOver_of_intervals (hT : IsAlgebra J q T) (hT' : IsAlgebra J q T')
    (h : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators J) ≫ S)
      (IntervalFam.discs J ≫ T))
    (h' : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators J) ≫ S')
      (IntervalFam.discs J ≫ T')) (e : AreNaturallyEquivalentOver q S S') :
    AreNaturallyEquivalentOver q T T' := by
  have hq' := hq.isCoCartesianFibration
  exact areNaturallyEquivalentOver_of_discs hq' hT.2.1 hT'.2.1
    (CatTransfer.areNaturallyEquivalentOver_trans hq'
      (CatTransfer.areNaturallyEquivalentOver_symm hq' h)
      (CatTransfer.areNaturallyEquivalentOver_trans hq'
        (CatTransfer.areNaturallyEquivalentOver_comp_left
          (nerveMap (IntervalFam.toOperators J)) e) h'))

/-- The maps equivalent to the algebra on `J` that `S` gives are the algebras on `J` that agree with
`S` on the intervals. -/
theorem areNaturallyEquivalentOver_iff_intervals (hT : IsAlgebra J q T)
    (h : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators J) ≫ S)
      (IntervalFam.discs J ≫ T)) :
    AreNaturallyEquivalentOver q T' T ↔ IsAlgebra J q T' ∧ AreNaturallyEquivalentOver q
      (nerveMap (IntervalFam.toOperators J) ≫ S) (IntervalFam.discs J ≫ T') := by
  have hq' := hq.isCoCartesianFibration
  refine ⟨fun e => ?_, fun h' => areNaturallyEquivalentOver_of_intervals h'.1 hT h'.2 h
    (areNaturallyEquivalentOver_refl hq' S)⟩
  have e' := CatTransfer.areNaturallyEquivalentOver_symm hq' e
  exact ⟨isAlgebra_of_equivalent hT e', CatTransfer.areNaturallyEquivalentOver_trans hq' h
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ e')⟩

variable {T T' : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
  (h : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ S)
    (IntervalFam.discs (Icc (-1) 1) ≫ T))

include h

/-- **The `E₁`-algebras over which the algebra on `[-1, 1]` that `S` gives is a pair of modules**
are the algebras on the line that `S` gives. -/
theorem isModulePair_iff_intervals (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {B : (IntervalOp.{u} univ).1 ⟶ V} :
    IsModulePair q B T ↔ IsAlgebra univ q B ∧ AreNaturallyEquivalentOver q
      (nerveMap (IntervalFam.toOperators univ) ≫ S) (IntervalFam.discs univ ≫ B) := by
  have e₁ (φ : ℝ ≃o Ioo (-1 : ℝ) 1) : nerveMap (famReparam φ) ≫
      nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ S =
        nerveMap (IntervalFam.toOperators univ) ≫ S :=
    congrArg (fun F : IntervalFam.{u} univ ⥤ AssocRL.Operators.{u + 1} => nerveMap F ≫ S)
      (famReparam_toOperators φ)
  have e₂ (φ : ℝ ≃o Ioo (-1 : ℝ) 1) : nerveMap (famReparam φ) ≫
      IntervalFam.discs (Icc (-1) 1) ≫ T = IntervalFam.discs univ ≫ reparam φ ≫ T :=
    congrArg (· ≫ T) (famReparam_discs φ)
  have key (φ : ℝ ≃o Ioo (-1 : ℝ) 1) := areNaturallyEquivalentOver_iff_intervals (S := S) (T' := B)
    ⟨hq, isSymMonFunctor_reparam_comp φ hT.2.1, isLocallyConstant_reparam_comp φ hT.2.2⟩
    ((congrArg₂ (AreNaturallyEquivalentOver q) (e₁ φ) (e₂ φ)).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (famReparam φ)) h))
  exact ⟨fun ⟨_, _, φ, e⟩ => (key φ).1 e, fun hB =>
    ⟨hB.1, hT, orderIsoIooNegOneOne ℝ, (key _).2 hB⟩⟩

/-- **Algebras over `AssocRL` are equivalent** when the algebras on `[-1, 1]` that they give are. -/
theorem areNaturallyEquivalentOver_of_intervalAlgebras (hS : IsOperadMap assocRL.2 q S)
    (hS' : IsOperadMap assocRL.2 q S')
    (h' : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ S')
      (IntervalFam.discs (Icc (-1) 1) ≫ T')) (e : AreNaturallyEquivalentOver q T T') :
    AreNaturallyEquivalentOver q S S' := by
  have hq' := hq.isCoCartesianFibration
  exact areNaturallyEquivalentOver_of_toOperators (hS.1.trans hS'.1.symm)
    (CatTransfer.areNaturallyEquivalentOver_trans hq' h
      (CatTransfer.areNaturallyEquivalentOver_trans hq'
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ e)
          (CatTransfer.areNaturallyEquivalentOver_symm hq' h')))

end ComparisonTheorems.IntervalAlgebra

end
