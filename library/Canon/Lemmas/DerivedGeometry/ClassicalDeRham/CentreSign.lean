import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.DerivedGeometry.QCohSigns

/-!
# Crystals negated by an involution of the points

Let an involution in the centre of a prestack in groupoids be constant on algebras.  A crystal is
negated by all its loops exactly when the involution acts on it by minus one in the homotopy
category.

## Main result

* `DerivedGeometry.ClassicalPrestack.hoCentre_app_eq_neg_iff`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)
  [Preadditive (hoFunctor.obj (Prestack.QCoh (deRham X) : SSet.{u + 1}))]

/-- An involution acts by minus one on a crystal exactly when the crystal is negated by all its
loops. -/
theorem hoCentre_app_eq_neg_iff (β : X.baseCenter) (hβ : β * β = 1)
    (F : (Prestack.QCoh (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    edgeHoClass (MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β F) =
        -𝟙 (SSet.hoObj F : hoFunctor.obj (Prestack.QCoh (deRham X) : SSet.{u + 1})) ↔
      ∀ e ∈ {e : (Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋1⦌ |
        ∃ (P : X.obj) (a : (animatedAlgebras k) _⦋0⦌) (R : (DGAlgebra k) _⦋0⦌),
          e.1.1.1 = (ComposableArrows.mk₁ (β.1.app P), (animatedAlgebras k).σ 0 a) ∧
            e.1.2 = (DGAlgebra k).σ 0 R},
        Prestack.IsNegatedBy (deRham X) F e := by
  let Z := deRham X
  have := (StableSheaves.isStableCategory_qcoh Z).quasicategory
  let A := MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β F
  let t : (SSet.hoObj F : hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) ⟶ SSet.hoObj F :=
    edgeHoClass A
  let ev (y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌) :=
    (hoFunctor.map (Prestack.underlyingEvaluation Z y)).toFunctor
  let _ (y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌) : Preadditive (hoFunctor.obj
      (underlying (modProj ((Prestack.dgPoints.algebra Z).app _ y)) : SSet.{u + 1})) :=
    hoPreadditive (StableSheaves.isStableCategory_underlying _)
  have hadd (y) : (ev y).Additive := Prestack.additive_hoFunctor_map_underlyingEvaluation Z y
  have hy : ∀ (y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌)
      (e : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋1⦌),
      e.1.1.1.1 = ComposableArrows.mk₁ (β.1.app (y.1.1.1.1.obj 0)) →
      e.1.1.1.2 = (animatedAlgebras k).σ 0 y.1.1.1.2 → e.1.2 = (DGAlgebra k).σ 0 y.1.2 →
      (Prestack.IsNegationEdge ((Prestack.dgPoints.algebra Z).app _ y)
        ((Prestack.sectionMap Z F).app _ y) ((Prestack.sectionMap Z F).app _ e) ↔
        (ev y).map t = -𝟙 _) := by
    intro y e he he₁ he₂
    refine Iff.trans ?_ (isNegationEdge_iff_eq_neg_id (A.map (Prestack.underlyingEvaluation Z y)))
    have h₀ : ((Prestack.underlyingEvaluation Z y).app _ F).1.1 =
        (Prestack.sectionMap Z F).app _ y := by
      change F.1.1.1.app (op ⦋0⦌) (𝟙 _) ((Prestack.dgPoints Z : SSet.{u + 1}).map _ y) = _
      rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]
      exact congrArg (fun g => F.1.1.1.app (op ⦋0⦌) g y)
        (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
    have h₁ : (A.map (Prestack.underlyingEvaluation Z y)).edge.1.1 =
        (Prestack.sectionMap Z F).app _ e := by
      refine Eq.trans ?_ (sectionMap_actEdge X β F y e he he₁ he₂)
      change A.edge.1.1.1.app (op ⦋1⦌) (𝟙 _) ((Prestack.dgPoints Z : SSet.{u + 1}).map _ y) = _
      exact congrArg (fun g => A.edge.1.1.1.app (op ⦋1⦌) (𝟙 _)
        ((Prestack.dgPoints Z : SSet.{u + 1}).map g y))
        (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
    rw [← h₀, ← h₁]
  constructor
  · rintro h e ⟨P, a, R, hPa, hR⟩
    let y := (Prestack.dgPoints Z : SSet.{u + 1}).δ 1 e
    have h₁ : y.1.1.1 = (X.points.δ 1 (ComposableArrows.mk₁ (β.1.app P)),
        (animatedAlgebras k).δ 1 ((animatedAlgebras k).σ 0 a)) :=
      congrArg (fun z => ((X.points ⊗ animatedAlgebras k).δ 1 z : _)) hPa
    have h₂ : y.1.2 = (DGAlgebra k).δ 1 ((DGAlgebra k).σ 0 R) :=
      congrArg (fun z => (DGAlgebra k).δ 1 z) hR
    have h₃ : y.1.2 = R := h₂.trans (SSet.δ_comp_σ_succ_apply (0 : Fin 1) R)
    obtain rfl : P = y.1.1.1.1.obj 0 := by rw [h₁]; rfl
    refine (hy y e (congrArg Prod.fst hPa) ((congrArg Prod.snd hPa).trans ?_) ?_).2 ?_
    · rw [h₁]
      exact congrArg ((animatedAlgebras k).σ 0)
        (SSet.δ_comp_σ_succ_apply (0 : Fin 1) a).symm
    · rw [hR, h₃]
    · rw [show t = -𝟙 _ from h, Functor.map_neg, CategoryTheory.Functor.map_id]
  · intro h
    have ht : t ≫ t = 𝟙 _ := by
      have e : X.hoCentre β * X.hoCentre β = 1 := by rw [← map_mul, hβ, map_one]
      exact (CatCenter.mul_app _ _ _).symm.trans (congrArg (fun z : CatCenter _ => z.app _) e)
    refine eq_neg_id_of_detects_isIso ev (fun f hf => Prestack.isIso_of_forall_evaluation Z f hf)
      t ht (fun y => ?_) fun y => StableSheaves.isIso_id_add_id _ _
    let e : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋1⦌ :=
      ((Prestack.dgPointsSHom Z Z).app _ (X.centreMaps.app _
        (MonoidAction.elementEdge β).edge)).app (op ⦋1⦌) (𝟙 _)
          ((Prestack.dgPoints Z : SSet.{u + 1}).σ 0 y)
    have he : e.1.1.1.1 = ComposableArrows.mk₁ (β.1.app (y.1.1.1.1.obj 0)) := by
      change X.centreMove ((nerve (SingleObj X.baseCenter)).map (𝟙 (op ⦋1⦌))
        (MonoidAction.elementEdge β).edge) _ = _
      rw [Functor.map_id_apply]
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change β.1.app (y.1.1.1.1.obj 0) ≫ y.1.1.1.1.map (𝟙 0) = β.1.app (y.1.1.1.1.obj 0)
      exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
    refine (hy y e he rfl rfl).1 ?_
    have hmem := h e ⟨_, y.1.1.1.2, y.1.2, Prod.ext he rfl, rfl⟩
    have hδ : (Prestack.dgPoints Z : SSet.{u + 1}).δ 1 e = y := by
      refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
      · change X.points.δ 1 e.1.1.1.1 = _
        rw [he]
        exact ComposableArrows.ext₀ rfl
      · exact SSet.δ_comp_σ_succ_apply (0 : Fin 1) y.1.1.1.2
      · exact SSet.δ_comp_σ_succ_apply (0 : Fin 1) y.1.2
    exact hδ ▸ hmem

end DerivedGeometry.ClassicalPrestack

end
