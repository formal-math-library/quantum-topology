import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Restrictions
import Canon.FusionFieldTheory.Proofs.LaxCoslice.UnderUnits
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# The tensor product of objects under compatible units

The categories of objects under a compatible family of units form a diagram over Segal's category
with invertible Segal functors, so those over one label form a symmetric monoidal category.  Its
unit has an invertible 1-morphism, and tensor products keep tight arrows and restrictions.

## Main definitions and results

* `FusionFieldTheory.UnderUnits.diagram`, `segalDiagram`: the diagram.
* `FusionFieldTheory.UnderUnits.instMonoidalCategory`, `isInvertible_hom_unitObj`.
* `FusionFieldTheory.UnderUnits.isTight_tensor`, `isRestriction_tensor`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The first `m` of `m + 1` labels. -/
abbrev initLabels (m : ℕ) : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) m :=
  SegalGamma.ofFun (Fin.lastCases 0 Fin.succ)

/-- The first labels keep their places. -/
theorem initLabels_comp (m : ℕ) (β : Fin m) :
    initLabels m ≫ SegalGamma.segalMorphism m β =
      SegalGamma.segalMorphism (m + 1) β.castSucc := by
  refine SegalGamma.hom_ext fun j ↦ ?_
  rw [SegalGamma.comp_toFun]
  induction j using Fin.cases with
  | zero =>
    exact (SegalGamma.segalMorphism m β).hom.map_point.trans
      (SegalGamma.segalMorphism (m + 1) β.castSucc).hom.map_point.symm
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [SegalGamma.segalMorphism, initLabels, SegalGamma.ofFun,
        InducedCategory.homMk_hom, Fin.cases_succ, Fin.lastCases_last]
      exact (if_neg (by simp)).trans (if_neg (by simp; omega)).symm
    | cast i =>
      simp only [SegalGamma.segalMorphism, initLabels, SegalGamma.ofFun,
        InducedCategory.homMk_hom, Fin.cases_succ, Fin.lastCases_castSucc]
      exact if_congr (by simp) rfl rfl

include hC in
/-- Cells over `m + 1` labels are levelwise those of the first `m` beside those of the last. -/
theorem isWeakEquivalence_lift_initLabels (m : ℕ) (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (lift (((cellsMap 1 (C.map (initLabels m))).app a).app b)
      (((cellsMap 1 (C.map (SegalGamma.segalMorphism (m + 1) (Fin.last m)))).app a).app b)) := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 2).obj (a.unop, b.unop))
  let φ := fun i : Bool => (match i with
    | false => initLabels m
    | true => SegalGamma.segalMorphism (m + 1) (Fin.last m) :
      @Quiver.Hom SegalGamma _ (m + 1 : ℕ) ((cond i 1 m : ℕ)))
  have hφ : ∀ i γ, φ i ≫ SegalGamma.segalMorphism (cond i 1 m) γ =
      SegalGamma.segalMorphism (m + 1) (sigmaBoolFinEquiv m 1 ⟨i, γ⟩) := by
    rintro (_ | _) γ
    · rw [sigmaBoolFinEquiv_false]
      exact (initLabels_comp m γ).trans (congrArg _ (Fin.ext (Nat.zero_add _).symm))
    · rw [sigmaBoolFinEquiv_true]
      obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine SegalGamma.hom_ext fun j ↦ ?_
      have key : ∀ v : Fin 2, (SegalGamma.segalMorphism 1 0).hom.toFun v = v := by decide
      exact key _
  let F : Bool → SSet.{u} := fun i => (C.obj ((cond i 1 m : ℕ))).obj K
  let e : ∏ᶜ F ≅ F false ⊗ F true :=
    { hom := lift (Limits.Pi.π _ false) (Limits.Pi.π _ true)
      inv := Limits.Pi.lift fun i => match i with
        | false => fst (F false) (F true)
        | true => snd (F false) (F true)
      hom_inv_id := Limits.Pi.hom_ext _ _ fun i => by cases i <;> simp
      inv_hom_id := by ext : 1 <;> simp }
  have : IsIso e.hom := Iso.isIso_hom e
  have h := (hC.1.isWeakEquivalence_pi_lift_map_app (fun m K => kanComplex_obj hC m K) _ φ
    (sigmaBoolFinEquiv m 1) hφ K).comp (isWeakEquivalence_of_isIso e.hom)
  have he : Limits.Pi.lift (fun i => (C.map (φ i)).app K) ≫ e.hom =
      lift ((C.map (initLabels m)).app K)
        ((C.map (SegalGamma.segalMorphism (m + 1) (Fin.last m))).app K) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_fst _ _)).trans
        ((Limits.Pi.lift_π _ _).trans (lift_fst _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_snd _ _)).trans
        ((Limits.Pi.lift_π _ _).trans (lift_snd _ _).symm))
  rw [he] at h
  exact h

variable {hC} {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

omit hC in
/-- Conjugation by equalities of objects can be cancelled. -/
private theorem eqToHom_conj_cancel {D : Type*} [Category D] {A B A' B' : D} {f g : A' ⟶ B'}
    (p : A = A') (q : B' = B) (h : eqToHom p ≫ f ≫ eqToHom q = eqToHom p ≫ g ≫ eqToHom q) :
    f = g := by
  subst p q
  simpa using h

/-- The categories of objects under the units, as a diagram over Segal's category. -/
def diagram : SegalGamma ⥤ Cat.{u, u} where
  obj m := Cat.of (BicatCoslice (U m))
  map g := (push hU g).toCatHom
  map_id m := Cat.ext (labelCoslice_map_id hC (hU (𝟙 m)))
  map_comp g g' := Cat.ext (labelCoslice_map_comp hC rfl (hU g) (hU g') (hU (g ≫ g'))).symm

/-- The Segal functors of the objects under the units are equivalences. -/
theorem segalDiagram : SegalDiagram (diagram hU) := by
  intro m
  induction m with
  | zero =>
    have tight : ∀ {X Y : BicatCoslice (U noLabel)} (r s : X ⟶ Y), r = s := fun {X Y} r s ↦
      BicatCoslice.tight_eq_of_isInvertible (isInvertible_hom_noLabel X) (isTight_noLabel r)
        (isTight_noLabel s)
    exact
      { faithful := ⟨fun _ ↦ tight _ _⟩
        full := ⟨fun {X Y} u ↦ ⟨(BicatCoslice.exists_tight_of_isInvertible
          (isInvertible_hom_noLabel X) Y).choose, funext fun i ↦ i.elim0⟩⟩
        essSurj := ⟨fun X ↦ ⟨base _, ⟨Pi.isoMk fun i ↦ i.elim0⟩⟩⟩ }
  | succ m ih =>
    have := ih
    let p := initLabels m
    let q := SegalGamma.segalMorphism (m + 1) (Fin.last m)
    let S := fun β : Fin m ↦ SegalGamma.segalMorphism m β
    have hg := isWeakEquivalence_lift_initLabels hC m
    have hS := fun β ↦ initLabels_comp m β
    refine { faithful := ⟨fun {X Y f g} h ↦ ?_⟩, full := ⟨fun {X Y} u ↦ ?_⟩,
             essSurj := ⟨fun X ↦ ?_⟩ }
    · refine (bijective_pushPair hU hg X Y).1 (Prod.ext ?_ (congrFun h (Fin.last m)))
      refine (gammaSegal (diagram hU) m).map_injective (funext fun β ↦ ?_)
      exact (push_map_push hU (hS β) f).trans ((congrArg (fun t ↦ eqToHom _ ≫ t ≫ eqToHom _)
        (congrFun h β.castSucc)).trans (push_map_push hU (hS β) g).symm)
    · obtain ⟨v, hv⟩ := ih.full.map_surjective
        (X := (push hU p).obj X) (Y := (push hU p).obj Y)
        (fun β ↦ eqToHom (push_obj_push hU (hS β) X) ≫ u β.castSucc ≫
          eqToHom (push_obj_push hU (hS β) Y).symm)
      obtain ⟨f, hf⟩ := (bijective_pushPair hU hg X Y).2 (v, u (Fin.last m))
      refine ⟨f, funext fun β ↦ ?_⟩
      induction β using Fin.lastCases with
      | last => exact congrArg Prod.snd hf
      | cast β =>
        have h := push_map_push hU (hS β) f
        rw [show (push hU (initLabels m)).map f = v from congrArg Prod.fst hf,
          show (push hU (S β)).map v = _ from congrFun hv β] at h
        exact (eqToHom_conj_cancel _ _ h).symm
    · obtain ⟨T, ⟨e⟩⟩ := (inferInstance : (gammaSegal (diagram hU) m).EssSurj).mem_essImage
        (fun β ↦ X β.castSucc)
      obtain ⟨P, r₁, r₂, h₁, h₂⟩ :=
        exists_obj_components hU hg (k₁ := (m : SegalGamma)) (k₂ := oneLabel) T (X (Fin.last m))
      refine ⟨P, ⟨Pi.isoMk fun β ↦ ?_⟩⟩
      induction β using Fin.lastCases with
      | last => exact @asIso _ _ _ _ r₂ h₂.isIso_arrow
      | cast β =>
        exact eqToIso (push_obj_push hU (hS β) P).symm ≪≫
          (push hU (S β)).mapIso (@asIso _ _ _ _ r₁ h₁.isIso_arrow) ≪≫ Pi.isoApp e β

/-- The monoidal structure of the objects under the units. -/
instance instMonoidalCategory : MonoidalCategory (gammaLevel (diagram hU) 1) :=
  (segalDiagram hU).monoidalCategory

/-- The unit has an invertible 1-morphism. -/
theorem isInvertible_hom_unitObj : IsInvertible (segalDiagram hU).unitObj.hom := by
  let X : BicatCoslice (U noLabel) := (segalDiagram hU).lift Fin.elim0
  have h := isInvertible_hom_noLabel X
  have key : ∀ (o : LabelBicat hC oneLabel) (ho : (labelMap hC gammaFromZero).obj (U noLabel) = o),
      IsInvertible ((BicatCoslice.map (labelMap hC gammaFromZero) ho).obj X).hom := by
    rintro o rfl
    exact BicatCoslice.isInvertible_map (labelMap hC gammaFromZero) h
  exact key _ (hU gammaFromZero)

variable {X₁ X₂ Y₁ Y₂ : gammaLevel (diagram hU) 1}

/-- Tensor products of tight arrows are tight. -/
theorem isTight_tensor {r₁ : X₁ ⟶ Y₁} {r₂ : X₂ ⟶ Y₂} (h₁ : BicatCoslice.IsTight r₁)
    (h₂ : BicatCoslice.IsTight r₂) :
    BicatCoslice.IsTight ((segalDiagram hU).tensorFunctor.map (Prod.mkHom r₁ r₂)) := by
  have := (segalDiagram hU).isEquivalence_pair
  let E := (SegalDiagram.pair (diagram hU)).asEquivalence
  have hR : E.functor.map (E.inverse.map (Prod.mkHom r₁ r₂)) =
      E.counit.app _ ≫ (Prod.mkHom r₁ r₂) ≫ E.counitInv.app _ := E.fun_inv_map _ _ _
  have hi : ∀ {A A' : gammaLevel (diagram hU) 1} (i : A ≅ A'), BicatCoslice.IsTight i.hom :=
    fun i ↦ (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ i.hom i.isIso_hom).isTight
  let p₁ := fun W ↦ (CategoryTheory.Prod.fst _ _).mapIso (E.counitIso.app W)
  let p₂ := fun W ↦ (CategoryTheory.Prod.snd _ _).mapIso (E.counitIso.app W)
  refine BicatCoslice.IsTight.map _ (hU gammaFold) ?_
  refine isTight_of_components hU (isWeakEquivalence_lift_segalMorphism hC) ?_ ?_
  · change BicatCoslice.IsTight (E.functor.map (E.inverse.map _)).1
    rw [hR]
    exact (hi (p₁ (X₁, X₂))).comp (h₁.comp (hi (p₁ (Y₁, Y₂)).symm))
  · change BicatCoslice.IsTight (E.functor.map (E.inverse.map _)).2
    rw [hR]
    exact (hi (p₂ (X₁, X₂))).comp (h₂.comp (hi (p₂ (Y₁, Y₂)).symm))

/-- Tensor products keep restrictions. -/
theorem isRestriction_tensor {r₁ r₁' : X₁ ⟶ Y₁} {r₂ r₂' : X₂ ⟶ Y₂}
    (h₁ : BicatCoslice.IsRestriction r₁ r₁') (h₂ : BicatCoslice.IsRestriction r₂ r₂') :
    BicatCoslice.IsRestriction ((segalDiagram hU).tensorFunctor.map (Prod.mkHom r₁ r₂))
      ((segalDiagram hU).tensorFunctor.map (Prod.mkHom r₁' r₂')) := by
  have := (segalDiagram hU).isEquivalence_pair
  let E := (SegalDiagram.pair (diagram hU)).asEquivalence
  have hR : ∀ f : (X₁, X₂) ⟶ (Y₁, Y₂), E.functor.map (E.inverse.map f) =
      E.counit.app _ ≫ f ≫ E.counitInv.app _ := E.fun_inv_map _ _
  refine BicatCoslice.IsRestriction.map _ (hU gammaFold) ?_
  refine BicatCoslice.isRestriction_of_isRestriction_map _ _
    (isEquivalence_pairMapFunctor (isWeakEquivalence_lift_segalMorphism hC))
    (hU (SegalGamma.segalMorphism 2 0)) (hU (SegalGamma.segalMorphism 2 1)) ?_ ?_
  · change BicatCoslice.IsRestriction (E.functor.map (E.inverse.map _)).1
      (E.functor.map (E.inverse.map _)).1
    rw [hR, hR]
    exact (h₁.comp_right _).comp_left _
  · change BicatCoslice.IsRestriction (E.functor.map (E.inverse.map _)).2
      (E.functor.map (E.inverse.map _)).2
    rw [hR, hR]
    exact (h₂.comp_right _).comp_left _

end FusionFieldTheory.UnderUnits
