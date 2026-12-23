import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.AlgebraFamily
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.PointedMorita.Proofs.PointwiseFamilies

/-!
# Families of commutative algebras

Families of commutative algebras in a symmetric monoidal infinity-category `C`, with parameters in a
simplicial set `K`, are the commutative algebras in the functors from `K` to `C` with their
pointwise tensor product.

## Main results

* `ComplementaryLemmas.AlgebraCoproducts.exists_isIso_familyAlgebra`
* `ComplementaryLemmas.AlgebraCoproducts.value_constFunctor_comp`: constant families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple Limits

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

open InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {T : SSet.{u}}

/-- Families of algebras with the same values are equal. -/
theorem algebras_hom_ext {g g' : T ⟶ (commutativeAlgebras C.proj : SSet.{u})}
    (h : NFin.{u} ◁ g ≫ value C = NFin.{u} ◁ g' ≫ value C) : g = g' := by
  rw [value, ← uncurry_natural_left, ← uncurry_natural_left] at h
  exact (cancel_mono (operadAlgebras (𝟙 NFin.{u}) C.proj).ι).1 (uncurry_injective h)

/-- A family of sections with algebras as members is a family of algebras. -/
theorem exists_algebras_hom (f : NFin.{u} ⊗ T ⟶ C.total) (hf : f ≫ C.proj = fst _ _)
    (h : ∀ (t : T _⦋0⦌) (e : NFin.{u} _⦋1⦌), NFin.IsInertEdge e →
      IsCoCartesianEdge C.proj (f.app _ (e, T.σ 0 t))) :
    ∃ g : T ⟶ (commutativeAlgebras C.proj : SSet.{u}), NFin.{u} ◁ g ≫ value C = f := by
  have hr : Subcomplex.range (curry f) ≤ operadAlgebras (𝟙 NFin.{u}) C.proj := by
    refine le_trans (range_curry_le_fullSections (v := 𝟙 _)
      (P := SectionKan.cartesianCondition (C.proj : C.total ⟶ nerve FinPtd.{u}) (𝟙 _)
        FinPtd.inertMaps) f
      (hf.trans (Category.comp_id _).symm) fun t e he => ?_)
        (SectionKan.commutativeAlgebras_eq (X := C.total) C.proj).ge
    rw [Equiv.symm_apply_apply]
    refine Eq.mp (congrArg (fun z => IsCoCartesianEdge C.proj (f.app _ (e, z))) ?_) (h t e he)
    exact (const_app_one t e).symm
  refine ⟨Subcomplex.lift (curry f) hr, ?_⟩
  rw [value, ← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]

/-- A map to the pointwise structure is given by its values. -/
theorem pointwise_hom_ext {X K : SSet.{u}} {a b : X ⟶ (pointwise C K).total}
    (h : a ≫ (pointwise C K).proj = b ≫ (pointwise C K).proj)
    (h' : a ▷ K ≫ pointwiseValue C K = b ▷ K ≫ pointwiseValue C K) : a = b := by
  have key (c : X ⟶ (pointwise C K).total) : uncurry (c ≫ pointwiseFun C K) =
      lift (snd K X) (fst K X) ≫ c ▷ K ≫ pointwiseValue C K := by
    rw [uncurry_eq]
    rfl
  refine pullback.hom_ext (uncurry_injective ?_) h
  exact (key a).trans ((congrArg _ h').trans (key b).symm)

variable (C) (K : SSet.{u})

/-- The values of families of algebras. -/
def familyValue : (NFin.{u} ⊗ (ihom K).obj (commutativeAlgebras C.proj : SSet.{u})) ⊗ K ⟶ C.total :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫
    (ihom.ev K).app (commutativeAlgebras C.proj : SSet.{u})) ≫ value C

theorem familyValue_comp : familyValue C K ≫ C.proj = fst _ _ ≫ fst _ _ := by
  rw [familyValue, Category.assoc, value_comp]
  exact lift_fst _ _

/-- **Families of algebras are algebras in the pointwise structure.** -/
theorem exists_isIso_familyAlgebra :
    ∃ φ : (ihom K).obj (commutativeAlgebras C.proj : SSet.{u}) ⟶
        (commutativeAlgebras (pointwise C K).proj : SSet.{u}),
      NFin.{u} ◁ φ ≫ value (pointwise C K) = toPointwise (familyValue C K) (familyValue_comp C K) ∧
        IsIso φ := by
  let D : SSet.{u} := commutativeAlgebras C.proj
  let D' : SSet.{u} := commutativeAlgebras (pointwise C K).proj
  obtain ⟨φ, hφ⟩ := exists_algebras_hom (C := pointwise C K)
    (toPointwise (familyValue C K) (familyValue_comp C K)) (toPointwise_proj _ _) fun F e he => by
      rw [isCoCartesianEdge_pointwise_iff]
      intro k
      refine Eq.mp (congrArg (IsCoCartesianEdge C.proj) ?_) (isCoCartesianEdge_value C he
        (((ihom.ev K).app D).app _ (k, F)))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (toPointwise_eval
        (familyValue C K) (familyValue_comp C K) k) (op ⦋1⦌))
          ((e, ((ihom K).obj D).σ 0 F) : (NFin.{u} ⊗ (ihom K).obj D) _⦋1⦌)).symm
      refine congrArg (fun z => (value C).app _ (e, z)) ((σ_naturality_apply ((ihom.ev K).app D) 0
        ((k, F) : (K ⊗ (ihom K).obj D) _⦋0⦌)).symm.trans ?_)
      exact congrArg (fun z => ((ihom.ev K).app D).app _ (z, ((ihom K).obj D).σ 0 F))
        (const_app_one (A := NFin.{u} ⊗ (ihom K).obj D) k (e, ((ihom K).obj D).σ 0 F)).symm
  let f : NFin.{u} ⊗ (K ⊗ D') ⟶ C.total :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ value (pointwise C K)) (snd _ _ ≫ fst _ _) ≫
      pointwiseValue C K
  have hf : f ≫ C.proj = fst _ _ := by
    simp only [f]
    rw [Category.assoc, pointwiseValue_proj, lift_fst_assoc, Category.assoc, value_comp]
    exact lift_fst _ _
  obtain ⟨g, hg⟩ := exists_algebras_hom f hf fun x e he => by
    obtain ⟨k, A⟩ := x
    refine Eq.mp (congrArg (IsCoCartesianEdge C.proj) ?_)
      ((isCoCartesianEdge_pointwise_iff _).1 (isCoCartesianEdge_value (pointwise C K) he A) k)
    exact congrArg (fun z => (pointwiseValue C K).app _
      ((value (pointwise C K)).app _ (e, D'.σ 0 A), z))
        (const_app_one (A := (pointwise C K).total) k
        ((value (pointwise C K)).app _ (e, D'.σ 0 A)))
  refine ⟨φ, hφ, curry g, ?_, ?_⟩
  · refine uncurry_injective (algebras_hom_ext ?_)
    rw [uncurry_natural_left, uncurry_curry, MonoidalCategory.whiskerLeft_comp, Category.assoc, hg,
      uncurry_id_eq_ev]
    have e : NFin.{u} ◁ (K ◁ φ) ≫ f =
        lift (lift (fst NFin.{u} (K ⊗ (ihom K).obj D)) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _) ≫
          (NFin.{u} ◁ φ ≫ value (pointwise C K)) ▷ K ≫ pointwiseValue C K := rfl
    rw [e, hφ, toPointwise_value]
    rfl
  · refine algebras_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    refine pointwise_hom_ext ?_ ?_
    · rw [Category.assoc, toPointwise_proj, value_comp]
      exact whiskerLeft_fst _ _
    · rw [comp_whiskerRight, Category.assoc, toPointwise_value]
      have e : (NFin.{u} ◁ curry g) ▷ K ≫ familyValue C K =
          lift (fst (NFin.{u} ⊗ D') K ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
            NFin.{u} ◁ (K ◁ curry g ≫ (ihom.ev K).app D) ≫ value C := rfl
      rw [e, whiskerLeft_curry_ihom_ev_app, hg]
      rfl

/-- Constant families of algebras are constant as algebras in the pointwise structure. -/
theorem value_constFunctor_comp {φ : (ihom K).obj (commutativeAlgebras C.proj : SSet.{u}) ⟶
      (commutativeAlgebras (pointwise C K).proj : SSet.{u})}
    (hφ : NFin.{u} ◁ φ ≫ value (pointwise C K) =
      toPointwise (familyValue C K) (familyValue_comp C K)) :
    NFin.{u} ◁ (InfinityCat.constFunctor K (commutativeAlgebras C.proj : SSet.{u}) ≫ φ) ≫
      value (pointwise C K) = value C ≫ pointwiseConstMap C K := by
  let D : SSet.{u} := commutativeAlgebras C.proj
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ]
  refine pointwise_hom_ext ?_ ?_
  · rw [Category.assoc, toPointwise_proj, Category.assoc, pointwiseConstMap_proj, value_comp]
    exact whiskerLeft_fst _ _
  · rw [comp_whiskerRight, Category.assoc, toPointwise_value]
    have e : (NFin.{u} ◁ InfinityCat.constFunctor K D) ▷ K ≫ familyValue C K =
        lift (fst (NFin.{u} ⊗ D) K ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
          NFin.{u} ◁ (K ◁ InfinityCat.constFunctor K D ≫ (ihom.ev K).app D) ≫ value C := rfl
    have e' : pointwiseConstMap C K ▷ K ≫ pointwiseValue C K = lift (snd _ _) (fst _ _) ≫
        K ◁ (pointwiseConstMap C K ≫ pointwiseFun C K) ≫ (ihom.ev K).app C.total := rfl
    rw [e, whiskerLeft_curry_ihom_ev_app, comp_whiskerRight, Category.assoc, e',
      pointwiseConstMap_fst, whiskerLeft_curry_ihom_ev_app]
    rfl

end ComplementaryLemmas.AlgebraCoproducts
