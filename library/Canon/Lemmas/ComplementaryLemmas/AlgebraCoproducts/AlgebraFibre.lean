import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.AlgebraMonoids
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# The underlying infinity-category of algebras

The underlying infinity-category of the commutative algebras with their pointwise tensor product is
that of commutative algebras.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.algebraFibre`, with `isIso_algebraFibre`.
* `ComplementaryLemmas.AlgebraCoproducts.algebraColourIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

variable (C : SymmetricMonoidalInfinityCategory.{u})

theorem lift_const_one_smash :
    lift (𝟙 NFin.{u}) (SSet.const (NFin.pt.{u} 1)) ≫ smash = 𝟙 _ := by
  have h := congrArg (lift (𝟙 _) (𝟙 _) ≫ ·) (smashProj_const_one (D := NFin.{u}) (𝟙 NFin.{u}))
  refine Eq.trans ?_ (h.trans (by simp))
  simp [smashProj]

/-- A commutative algebra as an object over `⟨1⟩`. -/
def algebraFibre : (commutativeAlgebras C.proj : SSet.{u}) ⟶
    (underlying (algebraCategory C).proj : SSet.{u}) :=
  Subcomplex.lift (lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ algebraFamily C)
    (range_le_fibre _ _ _ (by rw [Category.assoc, algebraFamily_comp, lift_snd]))

theorem algebraFibre_ι : algebraFibre C ≫ (underlying (algebraCategory C).proj).ι =
    lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ algebraFamily C :=
  Subcomplex.lift_ι _ _

theorem smash_app_const_one {d : SimplexCategoryᵒᵖ} (x : NFin.{u}.obj d)
    (A : (commutativeAlgebras C.proj : SSet.{u}).obj d) :
    smash.app d (x, (SSet.const (NFin.pt.{u} 1) :
      (commutativeAlgebras C.proj : SSet.{u}) ⟶ NFin.{u}).app d A) = x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app lift_const_one_smash d) x :)

theorem eval_algebraFibre :
    NFin.{u} ◁ (algebraFibre C ≫ Subfunctor.ι _ ≫ (markedPowers C.proj smash inertEdges).ι) ≫
      powers.eval C.proj smash = value C := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, A⟩ => ?_
  refine (eval_algebraFamily C x ((A, (SSet.const (NFin.pt.{u} 1) :
      (commutativeAlgebras C.proj : SSet.{u}) ⟶ NFin.{u}).app d A) :
    ((commutativeAlgebras C.proj : SSet.{u}) ⊗ NFin.{u}).obj d)).trans ?_
  exact congrArg (fun y => (value C).app d (y, A)) (smash_app_const_one C x A)

theorem exists_isIso_of_eq {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) :
    ∃ i : (A : SSet.{u}) ⟶ (B : SSet.{u}), IsIso i ∧ i ≫ B.ι = A.ι := by
  subst h
  exact ⟨𝟙 _, inferInstance, Category.id_comp _⟩

instance isIso_algebraFibre : IsIso (algebraFibre C) := by
  obtain ⟨φ, hφ, hi⟩ := exists_fibreCurrying_isIso (q := C.proj) (β := smash) (M := inertEdges)
    (NFin.pt.{u} 1)
  obtain ⟨i, hi', hι⟩ := exists_isIso_of_eq
    ((SectionKan.commutativeAlgebras_eq (X := C.total) C.proj).trans
      (congrArg (fun v => fullSections C.proj v {x | ∀ e ∈ inertEdges.{u}, IsCoCartesianEdge C.proj
        (((homVertexEquiv NFin.{u} C.total).symm x).app (op ⦋1⦌) e)}) lift_const_one_smash.symm))
  have h : algebraFibre C = i ≫ φ := by
    refine fibrePowers_hom_ext ((eval_algebraFibre C).trans ?_)
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ]
    exact (congrArg uncurry hι).symm.trans (uncurry_natural_left _ _)
  rw [h]
  exact IsIso.comp_isIso' hi' hi

/-- The object of the monoid of an algebra is the algebra. -/
def algebraColourIso : algebraColour C ≅
    mapHomotopyCategory ((truncation 2).map (algebraFibre C)) ⋙
      Operators.underlyingToColours (algebraCategory C) :=
  HomotopyCategory.mkNatIso (fun A => Iso.refl _) (by
    intro A B e
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Subtype.ext ?_
    refine congrArg HomotopyCategory.homMk (Truncated.Edge.ext ?_)
    refine congrArg (fun y => (algebraFamily C).app (op ⦋1⦌) (e.edge, y)) ?_
    exact (const_app_one (A := (commutativeAlgebras C.proj : SSet.{u})) (NFin.pt.{u} 1)
      (Edge.ofTruncated e).edge).symm)

instance isEquivalence_algebraColour : (algebraColour C).IsEquivalence := by
  have := quasicategory_commutativeAlgebras_proj C
  have : (mapHomotopyCategory ((truncation 2).map (algebraFibre C))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_of_isIso_map (algebraFibre C))
  exact Functor.isEquivalence_of_iso (algebraColourIso C).symm

end ComplementaryLemmas.AlgebraCoproducts
