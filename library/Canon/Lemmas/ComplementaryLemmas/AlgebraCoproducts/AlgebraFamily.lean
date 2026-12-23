import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.OperatorMonoids
import Canon.Lemmas.ChainFactorization.Powers.FullCurrying
import Canon.Lemmas.ChainFactorization.SmashEdges
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.SectionKan.AlgebraSections

/-!
# Commutative algebras are commutative monoids in commutative algebras

The commutative algebras in a symmetric monoidal infinity-category form one themselves, with the
pointwise tensor product: an object over `⟨m⟩` is a family of values over `⟨x⟩ ∧ ⟨m⟩`. For a
commutative algebra `A` the values at `⟨x⟩ ∧ ⟨m⟩`, as `m` varies, are a commutative monoid in this
infinity-category with object `A`, and it depends naturally on `A` (Lurie, *Higher algebra*,
Proposition 3.2.4.10).

## Main definitions

* `ComplementaryLemmas.AlgebraCoproducts.algebraCategory`
* `ComplementaryLemmas.AlgebraCoproducts.algebraFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

/-- The smash product of pointed finite sets. -/
abbrev smash : NFin.{u} ⊗ NFin.{u} ⟶ NFin.{u} := smashProj (𝟙 _) (𝟙 _)

/-- The inert edges of pointed finite sets. -/
abbrev inertEdges : Set (NFin.{u} _⦋1⦌) := {e | NFin.IsInertEdge e}

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The commutative algebras in `C` with their pointwise tensor product. -/
def algebraCategory : SymmetricMonoidalInfinityCategory.{u} where
  total := (markedPowers C.proj smash inertEdges : SSet.{u})
  proj := markedPowers.proj C.proj smash inertEdges
  isSymmetricMonoidal :=
    isSymmetricMonoidal_markedPowers C.isSymmetricMonoidal (isPartitionFamily_smashProj (𝟙 _))

/-- The value of a commutative algebra at a pointed finite set. -/
def value : NFin.{u} ⊗ (commutativeAlgebras C.proj : SSet.{u}) ⟶ C.total :=
  uncurry (operadAlgebras (𝟙 NFin.{u}) C.proj).ι

theorem value_comp : value C ≫ C.proj = fst _ _ :=
  (uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left :
    operadAlgebras (𝟙 NFin.{u}) C.proj ≤ _))).trans (Category.comp_id _)

/-- The value of one algebra. -/
theorem value_const (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const A) ≫ value C = algebraSection C.proj A :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ A).symm

/-- An algebra sends inert edges to coCartesian edges. -/
theorem isCoCartesianEdge_value {e : NFin.{u} _⦋1⦌} (he : NFin.IsInertEdge e)
    (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge C.proj
      ((value C).app _ (e, (commutativeAlgebras C.proj : SSet.{u}).σ 0 A)) := by
  have h := ((isOperadMap_algebraSection C.proj A).2 e ⟨he, isCoCartesianEdge_id e⟩).2
  rw [← value_const] at h
  refine Eq.mp (congrArg (fun z => IsCoCartesianEdge C.proj ((value C).app _ (e, z))) ?_) h
  exact const_app_one A e

/-- The values of algebras at smash products. -/
def smashValue : NFin.{u} ⊗ ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u}) ⟶ C.total :=
  lift (NFin.{u} ◁ snd _ _ ≫ smash) (snd _ _ ≫ fst _ _) ≫ value C

theorem smashValue_comp : smashValue C ≫ C.proj = NFin.{u} ◁ snd _ _ ≫ smash := by
  rw [smashValue, Category.assoc, value_comp, lift_fst]

/-- The values of an algebra at the smash products with `⟨m⟩`, for all algebras and all `⟨m⟩`. -/
theorem exists_algebraFamily :
    ∃ l : (commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u} ⟶ (algebraCategory C).total,
      l ≫ (algebraCategory C).proj = snd _ _ ∧
        NFin.{u} ◁ (l ≫ (markedPowers C.proj smash inertEdges).ι) ≫ powers.eval C.proj smash =
          smashValue C := by
  obtain ⟨l, hl, hlE⟩ := exists_powers_hom C.proj smash
    (snd (commutativeAlgebras C.proj : SSet.{u}) NFin.{u}) (smashValue C) (smashValue_comp C)
  have hE {d : SimplexCategoryᵒᵖ} (x : NFin.{u}.obj d)
      (z : ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u}).obj d) :
      (powers.eval C.proj smash).app d (x, l.app d z) =
        (value C).app d (smash.app d (x, z.2), z.1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hlE d)
      ((x, z) : (NFin.{u} ⊗ ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u})).obj d) :)
  have h : Subcomplex.range l ≤ markedPowers C.proj smash inertEdges :=
    range_le_fullSubcomplex l fun y e he => by
      have h := isCoCartesianEdge_value C (e := smash.app _ (e, NFin.{u}.σ 0 y.2))
        (isInertEdge_smashProj _ _ e _ he (isInertEdge_σ y.2)) y.1
      rw [← σ_naturality_apply l 0 y, hE]
      exact h
  exact ⟨Subcomplex.lift l h, hl, hlE⟩

/-- The commutative monoids in commutative algebras that are given by commutative algebras. -/
def algebraFamily : (commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u} ⟶
    (algebraCategory C).total :=
  (exists_algebraFamily C).choose

theorem algebraFamily_comp : algebraFamily C ≫ (algebraCategory C).proj = snd _ _ :=
  (exists_algebraFamily C).choose_spec.1

/-- The values of the monoid of an algebra. -/
theorem eval_algebraFamily {d : SimplexCategoryᵒᵖ} (x : NFin.{u}.obj d)
    (z : ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u}).obj d) :
    (powers.eval C.proj smash).app d (x, ((algebraFamily C).app d z).1) =
      (value C).app d (smash.app d (x, z.2), z.1) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (exists_algebraFamily C).choose_spec.2 d)
    ((x, z) : (NFin.{u} ⊗ ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u})).obj d) :)

/-- An edge of the monoid of an algebra is coCartesian if its values are. -/
theorem isCoCartesianEdge_algebraFamily (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌)
    (e : NFin.{u} _⦋1⦌) (h : ∀ x : NFin.{u} _⦋0⦌, IsCoCartesianEdge C.proj
      ((algebraSection C.proj A).app _ (smash.app _ (NFin.{u}.σ 0 x, e)))) :
    IsCoCartesianEdge (algebraCategory C).proj ((algebraFamily C).app _
      ((commutativeAlgebras C.proj : SSet.{u}).σ 0 A, e)) := by
  refine (isCoCartesianEdge_markedPowers_iff C.isSymmetricMonoidal.isCoCartesianFibration _).2
    fun x => ?_
  have h' := h x
  rw [← value_const] at h'
  refine Eq.mp (congrArg (IsCoCartesianEdge C.proj) (Eq.trans ?_ (eval_algebraFamily C
    (NFin.{u}.σ 0 x) ((commutativeAlgebras C.proj : SSet.{u}).σ 0 A, e)).symm)) h'
  exact congrArg (fun z => (value C).app (op ⦋1⦌) (smash.app (op ⦋1⦌) (NFin.{u}.σ 0 x, e), z))
    (const_app_one A (smash.app (op ⦋1⦌) (NFin.{u}.σ 0 x, e)))

/-- The functor of homotopy categories: an algebra and a pointed finite set. -/
def hoFamily : ((truncation 2).obj (commutativeAlgebras C.proj : SSet.{u})).HomotopyCategory ⥤
    FinPtd.{u} ⥤ ((truncation 2).obj (algebraCategory C).total).HomotopyCategory :=
  HomotopyCategory.BinaryProduct.curriedInverse _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj nerveToHo ⋙
      (Functor.whiskeringRight _ _ _).obj
        (mapHomotopyCategory ((truncation 2).map (algebraFamily C)))

end ComplementaryLemmas.AlgebraCoproducts
