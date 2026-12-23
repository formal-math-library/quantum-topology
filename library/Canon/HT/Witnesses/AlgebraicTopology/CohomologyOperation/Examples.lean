import Canon.AlgebraicTopology.CohomologyOperation.Examples
import Canon.AlgebraicTopology.CohomologyOperation.Examples.Sanity
import Mathlib.Tactic.LinearCombination


open CategoryTheory Opposite Simplicial AlgebraicTopology
open AlgebraicTopology.CohomologyOperationExamplesSanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.CohomologyOperation.Examples

variable {S : Type} [CommRing S] {X : TopCat.{0}}

theorem face_comp {k l n : ℕ} (f : ⦋k⦌ ⟶ ⦋l⦌) (g : ⦋l⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).map f.op ((TopCat.toSSet.obj X).map g.op σ) =
      (TopCat.toSSet.obj X).map (f ≫ g).op σ := by
  rw [op_comp, Functor.map_comp_apply]

theorem mem_rel_empty {M : Type} [AddCommGroup M] {k : ℕ} (c : (TopCat.toSSet.obj X) _⦋k⦌ → M) :
    c ∈ relativeSingularCochains ℤ M X {∅} k := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply]
  rintro σ ⟨B, hB, hσ⟩
  rw [Set.mem_singleton_iff.1 hB] at hσ
  exact False.elim (hσ ⟨Classical.arbitrary _, rfl⟩)

theorem coboundary_one_apply (c : (TopCat.toSSet.obj X) _⦋1⦌ → S)
    (τ : (TopCat.toSSet.obj X) _⦋2⦌) :
    singularCochainCoboundary ℤ S X 1 c τ =
      -(c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ) -
        c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op τ) +
          c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op τ)) := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul]
  norm_num
  abel

theorem coboundary_two_apply (c : (TopCat.toSSet.obj X) _⦋2⦌ → S)
    (τ : (TopCat.toSSet.obj X) _⦋3⦌) :
    singularCochainCoboundary ℤ S X 2 c τ =
      c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ) -
        c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op τ) +
          c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op τ) -
            c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 3).op τ) := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
  rw [Fin.sum_univ_four]
  norm_num
  abel

def cupOneOne (z w : (TopCat.toSSet.obj X) _⦋1⦌ → S) : (TopCat.toSSet.obj X) _⦋2⦌ → S :=
  fun σ => z ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op σ) *
    w ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op σ)

theorem singularCupProduct_one_one (z w : (TopCat.toSSet.obj X) _⦋1⦌ → S) :
    singularCupProduct (p := 1) (q := 1) X z w = cupOneOne z w := by
  have h₁ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have h₂ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  funext σ
  simp only [singularCupProduct, cupOneOne, h₁, h₂]

theorem cupOneOne_cocycle {z : (TopCat.toSSet.obj X) _⦋1⦌ → S}
    (hz : z ∈ singularCocycles ℤ S X 1) :
    singularCochainCoboundary ℤ S X 2 (cupOneOne z z) = 0 := by
  have e12 : (SimplexCategory.δ 2 ≫ SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋3⦌) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 3 := by ext i; fin_cases i <;> rfl
  have e23 : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋3⦌) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by ext i; fin_cases i <;> rfl
  have e02 : (SimplexCategory.δ 2 ≫ SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋3⦌) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 3 := by ext i; fin_cases i <;> rfl
  have e01 : (SimplexCategory.δ 2 ≫ SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋3⦌) =
      SimplexCategory.δ 2 ≫ SimplexCategory.δ 3 := by ext i; fin_cases i <;> rfl
  have e13 : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋3⦌) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 0 := by ext i; fin_cases i <;> rfl
  funext τ
  have hz₃ := congrFun (LinearMap.mem_ker.1 hz)
    ((TopCat.toSSet.obj X).map (SimplexCategory.δ 3).op τ)
  have hz₀ := congrFun (LinearMap.mem_ker.1 hz)
    ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ)
  rw [coboundary_one_apply] at hz₃ hz₀
  rw [coboundary_two_apply]
  simp only [cupOneOne, face_comp, e12, e23, e02, e01, e13, Pi.zero_apply] at hz₃ hz₀ ⊢
  linear_combination
    (-z ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 0).op τ)) * hz₃ +
      z ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2 ≫ SimplexCategory.δ 3).op τ) * hz₀

theorem last_vertex_d0_d1 (τ : (TopCat.toSSet.obj X) _⦋2⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op τ) =
      (TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ) := by
  have h : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋2⦌) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  rw [face_comp, face_comp, h]

theorem last_vertex_d0_d2 (τ : (TopCat.toSSet.obj X) _⦋2⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op τ) =
      (TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ) := by
  have h : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  rw [face_comp, face_comp, h]

theorem first_vertex_d1_d2 (τ : (TopCat.toSSet.obj X) _⦋2⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op τ) =
      (TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op τ) := by
  have h : (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  rw [face_comp, face_comp, h]

def squareHomotopy (z : (TopCat.toSSet.obj X) _⦋1⦌ → S) (c : (TopCat.toSSet.obj X) _⦋0⦌ → S) :
    (TopCat.toSSet.obj X) _⦋1⦌ → S := fun e =>
  z e * c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e) -
    c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op e) * z e -
      c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op e) *
        c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e) +
      c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e) *
        c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e)

theorem cupOneOne_add_coboundary {z : (TopCat.toSSet.obj X) _⦋1⦌ → S}
    (hz : z ∈ singularCocycles ℤ S X 1) (c : (TopCat.toSSet.obj X) _⦋0⦌ → S) :
    cupOneOne (z + singularCochainCoboundary ℤ S X 0 c)
        (z + singularCochainCoboundary ℤ S X 0 c) - cupOneOne z z =
      singularCochainCoboundary ℤ S X 1 (squareHomotopy z c) := by
  funext τ
  have hz' := congrFun (LinearMap.mem_ker.1 hz) τ
  rw [coboundary_one_apply] at hz'
  rw [coboundary_one_apply]
  simp only [cupOneOne, squareHomotopy, coboundary_zero_apply, Pi.add_apply, Pi.sub_apply,
    last_vertex_d0_d1, last_vertex_d0_d2, first_vertex_d1_d2, Pi.zero_apply] at hz' ⊢
  linear_combination
    (c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op τ)) -
      c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ))) * hz'

theorem cupSquare_mem (z : relativeSingularCocycles ℤ S X {∅} 1) :
    singularCupProduct X z.1 z.1 ∈ relativeSingularCocycles ℤ S X {∅} (1 + 1) :=
  ⟨mem_rel_empty _, by
    rw [SetLike.mem_coe, singularCupProduct_one_one]
    exact LinearMap.mem_ker.2 (cupOneOne_cocycle z.2.2)⟩

def cupSquareCocycle (z : relativeSingularCocycles ℤ S X {∅} 1) :
    relativeSingularCocycles ℤ S X {∅} (1 + 1) :=
  ⟨singularCupProduct X z.1 z.1, cupSquare_mem z⟩

variable (S) in
def cupSquareOne :
    CohomologyOperation (singularCohomologyGraded S) (singularCohomologyGraded S)
      ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) where
  app X := TypeCat.ofHom fun x : relativeSingularCohomology ℤ S X.unop {∅} 1 =>
    Quotient.liftOn' x (fun z => (Submodule.Quotient.mk (cupSquareCocycle z) :
      relativeSingularCohomology ℤ S X.unop {∅} (1 + 1))) fun a b hab => by
        obtain ⟨c, -, hc⟩ := (Submodule.quotientRel_def _).1 hab
        have ha : a.1 = b.1 + singularCochainCoboundary ℤ S X.unop 0 c := by
          rw [hc]
          exact (add_sub_cancel b.1 a.1).symm
        refine (Submodule.Quotient.eq
          (p := (relativeSingularCoboundaries ℤ S X.unop {∅} (1 + 1)).comap
            (relativeSingularCocycles ℤ S X.unop {∅} (1 + 1)).subtype)).2 ?_
        refine ⟨squareHomotopy b.1 c, mem_rel_empty _, ?_⟩
        show _ = singularCupProduct X.unop a.1 a.1 - singularCupProduct X.unop b.1 b.1
        rw [singularCupProduct_one_one, singularCupProduct_one_one, ha,
          cupOneOne_add_coboundary b.2.2]
  naturality X Y f := by
    refine ConcreteCategory.hom_ext _ _ fun x : relativeSingularCohomology ℤ S X.unop {∅} 1 => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

variable (S) in
def cupSquareOperationOne : CupSquareOperation S 1 where
  toOperation := cupSquareOne S
  app_mk _ z := ⟨cupSquareCocycle z, rfl, rfl⟩

def cupSquareOperationZModTwo : CupSquareOperation (ZMod 2) 1 :=
  cupSquareOperationOne (ZMod 2)

end HT.Witnesses.AlgebraicTopology.CohomologyOperation.Examples
