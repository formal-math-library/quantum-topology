import Canon.AlgebraicTopology.CohomologyOperation.Examples
import Mathlib.Tactic.LinearCombination

open CategoryTheory Opposite Simplicial AlgebraicTopology

noncomputable section

namespace AlgebraicTopology.CohomologyOperationExamplesSanity

/-- The one-point space. -/
abbrev ptTop : TopCat.{0} := TopCat.of PUnit.{1}

/-- The point of `ptTop` as a singular `0`-simplex. -/
def ptSimplex : (TopCat.toSSet.obj ptTop) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ PUnit.unit)

/-- In degree `0` the coboundary is `(δc)(σ) = c(d₀σ) - c(d₁σ)`, the value at the end
point less the value at the starting point. -/
theorem coboundary_zero_apply {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (X : TopCat.{0}) (c : (TopCat.toSSet.obj X) _⦋0⦌ → M) (σ : (TopCat.toSSet.obj X) _⦋1⦌) :
    singularCochainCoboundary R M X 0 c σ =
      c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op σ) -
        c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op σ) := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  abel

/-- A constant `0`-cochain is a `0`-cocycle of `(X, ∅)`. -/
theorem const_mem {M : Type} [AddCommGroup M] (X : TopCat.{0}) (a : M) :
    (fun _ => a) ∈ relativeSingularCocycles ℤ M X {∅} 0 := by
  refine ⟨?_, ?_⟩
  · simp only [SetLike.mem_coe, relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply]
    rintro σ ⟨B, hB, hσ⟩
    rw [Set.mem_singleton_iff.1 hB] at hσ
    exact False.elim (hσ ⟨Classical.arbitrary _, rfl⟩)
  · rw [SetLike.mem_coe, singularCocycles, LinearMap.mem_ker]
    funext σ
    simp only [coboundary_zero_apply, sub_self, Pi.zero_apply]

/-- `H⁰(pt; M)`, with the `ℤ`-module structure of the abelian group `M`. -/
abbrev H0pt (M : Type) [AddCommGroup M] : Type := relativeSingularCohomology ℤ M ptTop {∅} 0

/-- The class `[a] ∈ H⁰(pt; M)` of the constant cocycle `a`. -/
def constClass {M : Type} [AddCommGroup M] (a : M) : H0pt M :=
  Submodule.Quotient.mk ⟨fun _ => a, const_mem ptTop a⟩

/-- `a ↦ [a]` is injective, degree-`0` coboundaries being zero. -/
theorem constClass_injective {M : Type} [AddCommGroup M] :
    Function.Injective (constClass (M := M)) := by
  intro a b hab
  rw [constClass, constClass, Submodule.Quotient.eq] at hab
  have h0 : (fun _ => a) - (fun _ => b) ∈
      (⊥ : Submodule ℤ ((TopCat.toSSet.obj ptTop) _⦋0⦌ → M)) := hab
  simpa [sub_eq_zero] using congrFun ((Submodule.mem_bot ℤ).1 h0) ptSimplex

/-- `[a] + [b] = [a + b]`. -/
theorem constClass_add {M : Type} [AddCommGroup M] (a b : M) :
    constClass a + constClass b = constClass (a + b) :=
  rfl

/-- In degree `0`, `(a ⌣ b)(σ) = a(σ) b(σ)`. -/
theorem cup_zero_zero {S : Type} [Ring S] (X : TopCat.{0})
    (a b : (TopCat.toSSet.obj X) _⦋0⦌ → S) (σ : (TopCat.toSSet.obj X) _⦋0 + 0⦌) :
    singularCupProduct X a b σ = a σ * b σ := by
  have h : ∀ hj : 0 + 0 ≤ 0 + 0, SimplexCategory.subinterval (n := 0 + 0) 0 0 hj = 𝟙 ⦋0⦌ :=
    fun _ => by ext i; simp [SimplexCategory.subinterval]
  simp [singularCupProduct, h]

/-- The pointwise square of a `0`-cocycle of `(X, ∅)` is a `0`-cocycle. -/
theorem sq_mem {S : Type} [Ring S] (X : TopCat.{0}) (z : relativeSingularCocycles ℤ S X {∅} 0) :
    (fun p => z.1 p * z.1 p) ∈ relativeSingularCocycles ℤ S X {∅} 0 := by
  refine ⟨?_, ?_⟩
  · simp only [SetLike.mem_coe, relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply]
    rintro σ ⟨B, hB, hσ⟩
    rw [Set.mem_singleton_iff.1 hB] at hσ
    exact False.elim (hσ ⟨Classical.arbitrary _, rfl⟩)
  · have he := congrFun (LinearMap.mem_ker.1 z.2.2)
    rw [SetLike.mem_coe, singularCocycles, LinearMap.mem_ker]
    funext τ
    have h1 := he τ
    rw [coboundary_zero_apply, Pi.zero_apply, sub_eq_zero] at h1
    simp only [coboundary_zero_apply, Pi.zero_apply, h1, sub_self]

/-- The degree-`0` operation `[z] ↦ [z · z]` on `H⁰(−; S)`, well defined because
degree-`0` coboundaries are zero. -/
def squareZero (S : Type) [Ring S] :
    CohomologyOperation (singularCohomologyGraded S) (singularCohomologyGraded S) 0 0 where
  app X := TypeCat.ofHom fun x : relativeSingularCohomology ℤ S X.unop {∅} 0 =>
    Quotient.liftOn' x (fun z => (Submodule.Quotient.mk ⟨fun p => z.1 p * z.1 p, sq_mem X.unop z⟩ :
      relativeSingularCohomology ℤ S X.unop {∅} 0)) fun a b hab => by
        have h0' := (Submodule.quotientRel_def _).1 hab
        have h0 : a.1 - b.1 ∈ (⊥ : Submodule ℤ ((TopCat.toSSet.obj X.unop) _⦋0⦌ → S)) := h0'
        obtain rfl : a = b := Subtype.ext (sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 h0))
        rfl
  naturality X Y f := by
    refine ConcreteCategory.hom_ext _ _ fun x : relativeSingularCohomology ℤ S X.unop {∅} 0 => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- Degenerate case (decided here): `H⁻¹(X; A)` is the zero group. -/
theorem singularCohomologyGraded_neg_one_subsingleton (A : Type) [AddCommGroup A]
    (X : TopCat.{0}) : Subsingleton ((singularCohomologyGraded A (-1)).obj (op X)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- `H⁰(pt; ℤ)`, degree `0` of the graded family, is nontrivial: `[1] ≠ [0]`. -/
theorem singularCohomologyGraded_zero_point_nontrivial :
    Nontrivial ((singularCohomologyGraded ℤ 0).obj (op ptTop)) :=
  ⟨⟨constClass (1 : ℤ), constClass (0 : ℤ), fun h => one_ne_zero (constClass_injective h)⟩⟩

/-- Reduction mod `2`, `ℤ → ℤ/2`, on `H⁰(pt)` sends `[3]` to `[1]` and `[2]` to `[0]`. -/
theorem changeOfCoefficients_reduction_point :
    (CohomologyOperation.changeOfCoefficients (Int.castAddHom (ZMod 2)) 0).app (op ptTop)
        (constClass (3 : ℤ)) = constClass (1 : ZMod 2) ∧
      (CohomologyOperation.changeOfCoefficients (Int.castAddHom (ZMod 2)) 0).app (op ptTop)
        (constClass (2 : ℤ)) = constClass (0 : ZMod 2) := by
  constructor
  · show constClass (Int.castAddHom (ZMod 2) 3) = constClass 1
    exact congrArg constClass (by decide)
  · show constClass (Int.castAddHom (ZMod 2) 2) = constClass 0
    exact congrArg constClass (by decide)

/-- The identity of `A` induces the identity operation on `Hⁿ(−; A)`. -/
theorem changeOfCoefficients_id (A : Type) [AddCommGroup A] (n : ℕ) (X : TopCat.{0})
    (x : relativeSingularCohomology ℤ A X {∅} n) :
    (CohomologyOperation.changeOfCoefficients (AddMonoidHom.id A) n).app (op X) x = x := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- On `H⁰(pt; ℤ) = ℤ` every cup-square operation is `[a] ↦ [a²]`. -/
theorem cupSquare_point_apply (θ : CupSquareOperation ℤ 0) (a : ℤ) :
    θ.toOperation.app (op ptTop) (constClass a) = constClass (a * a) := by
  obtain ⟨y, hy, happ⟩ := θ.app_mk ptTop ⟨fun _ => a, const_mem ptTop a⟩
  have hyw : y = ⟨fun _ => a * a, const_mem ptTop (a * a)⟩ :=
    Subtype.ext (hy.trans (funext fun _ => rfl))
  exact happ.trans (congrArg Submodule.Quotient.mk hyw)

/-- Non-instance of additivity: on `H⁰(pt; ℤ)`, `θ([1] + [1]) = [4] ≠ [2] = θ[1] + θ[1]`. -/
theorem cupSquare_not_additive (θ : CupSquareOperation ℤ 0) :
    θ.toOperation.app (op ptTop) (@id (H0pt ℤ) (constClass (1 : ℤ) + constClass 1)) ≠
      @id (H0pt ℤ) (θ.toOperation.app (op ptTop) (constClass (1 : ℤ))) +
        @id (H0pt ℤ) (θ.toOperation.app (op ptTop) (constClass (1 : ℤ))) := by
  intro h
  have key : constClass ((1 + 1) * (1 + 1) : ℤ) = constClass (1 * 1 + 1 * 1) :=
    (cupSquare_point_apply θ (1 + 1)).symm.trans
      (h.trans (congrArg₂ (fun x y : H0pt ℤ => x + y) (cupSquare_point_apply θ 1)
        (cupSquare_point_apply θ 1)))
  exact absurd (constClass_injective key) (by norm_num)

/-- The law is consistent: in degree `0`, for every ring `S`, a cup-square operation exists. -/
theorem cupSquareOperation_zero_nonempty (S : Type) [Ring S] :
    Nonempty (CupSquareOperation S 0) :=
  ⟨{ toOperation := squareZero S
     app_mk X z := ⟨⟨fun p => z.1 p * z.1 p, sq_mem X z⟩,
       funext fun p => (cup_zero_zero X z.1 z.1 p).symm, rfl⟩ }⟩

namespace CupSquarePrep

variable {S : Type} [CommRing S] {X : TopCat.{0}}

/-- Two successive faces of a singular simplex are one composite face. -/
theorem face_comp {k l n : ℕ} (f : ⦋k⦌ ⟶ ⦋l⦌) (g : ⦋l⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).map f.op ((TopCat.toSSet.obj X).map g.op σ) =
      (TopCat.toSSet.obj X).map (f ≫ g).op σ := by
  rw [op_comp, Functor.map_comp_apply]

/-- The last vertex of `d₁τ` is the last vertex of `d₀τ`. -/
theorem last_vertex_d0_d1 (τ : (TopCat.toSSet.obj X) _⦋2⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op τ) =
      (TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ) := by
  have h : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋2⦌) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  rw [face_comp, face_comp, h]

/-- The last vertex of `d₂τ` is the first vertex of `d₀τ`. -/
theorem last_vertex_d0_d2 (τ : (TopCat.toSSet.obj X) _⦋2⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op τ) =
      (TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op τ) := by
  have h : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  rw [face_comp, face_comp, h]

/-- The first vertex of `d₂τ` is the first vertex of `d₁τ`. -/
theorem first_vertex_d1_d2 (τ : (TopCat.toSSet.obj X) _⦋2⦌) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op τ) =
      (TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op
        ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op τ) := by
  have h : (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  rw [face_comp, face_comp, h]

/-- Every cochain is relative to the empty family member `∅` (simplices have nonempty image). -/
theorem mem_rel_empty {M : Type} [AddCommGroup M] {k : ℕ} (c : (TopCat.toSSet.obj X) _⦋k⦌ → M) :
    c ∈ relativeSingularCochains ℤ M X {∅} k := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply]
  rintro σ ⟨B, hB, hσ⟩
  rw [Set.mem_singleton_iff.1 hB] at hσ
  exact False.elim (hσ ⟨Classical.arbitrary _, rfl⟩)

/-- In degree `1`, `(δc)(τ) = -(c(d₀τ) - c(d₁τ) + c(d₂τ))`. -/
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

/-- In degree `2`, `(δc)(τ) = c(d₀τ) - c(d₁τ) + c(d₂τ) - c(d₃τ)`. -/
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

/-- The cup product of two `1`-cochains: `(z ⌣ w)(σ) = z(d₂σ) · w(d₀σ)`. -/
def cupOneOne (z w : (TopCat.toSSet.obj X) _⦋1⦌ → S) : (TopCat.toSSet.obj X) _⦋2⦌ → S :=
  fun σ => z ((TopCat.toSSet.obj X).map (SimplexCategory.δ 2).op σ) *
    w ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op σ)

/-- `cupOneOne` is the Alexander–Whitney product in degrees `(1, 1)`. -/
theorem singularCupProduct_one_one (z w : (TopCat.toSSet.obj X) _⦋1⦌ → S) :
    singularCupProduct (p := 1) (q := 1) X z w = cupOneOne z w := by
  have h₁ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have h₂ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  funext σ
  simp only [singularCupProduct, cupOneOne, h₁, h₂]

/-- Leibniz in degrees `(1, 1)`: the square of a `1`-cocycle is a `2`-cocycle. -/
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

/-- The homotopy `1`-cochain `w(e) = z(e) c(e₁) - c(e₀) z(e) - c(e₀) c(e₁) + c(e₁)²`, with
`e₀ = d₁e`, `e₁ = d₀e`, whose coboundary is `(z + δc) ⌣ (z + δc) - z ⌣ z`. -/
def squareHomotopy (z : (TopCat.toSSet.obj X) _⦋1⦌ → S) (c : (TopCat.toSSet.obj X) _⦋0⦌ → S) :
    (TopCat.toSSet.obj X) _⦋1⦌ → S := fun e =>
  z e * c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e) -
    c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op e) * z e -
      c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 1).op e) *
        c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e) +
      c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e) *
        c ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op e)

/-- Leibniz in degrees `(1, 0)` and `(0, 1)`, combined: the square changes by a coboundary. -/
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

/-- The square of a `1`-cocycle of `(X, ∅)` is a `2`-cocycle of `(X, ∅)`. -/
theorem cupSquare_mem (z : relativeSingularCocycles ℤ S X {∅} 1) :
    singularCupProduct X z.1 z.1 ∈ relativeSingularCocycles ℤ S X {∅} (1 + 1) :=
  ⟨mem_rel_empty _, by
    rw [SetLike.mem_coe, singularCupProduct_one_one]
    exact LinearMap.mem_ker.2 (cupOneOne_cocycle z.2.2)⟩

/-- The cocycle `z ⌣ z` of a `1`-cocycle `z`. -/
def cupSquareCocycle (z : relativeSingularCocycles ℤ S X {∅} 1) :
    relativeSingularCocycles ℤ S X {∅} (1 + 1) :=
  ⟨singularCupProduct X z.1 z.1, cupSquare_mem z⟩

variable (S) in
/-- The cup square `Sq : H¹(−; S) → H²(−; S)`, `[z] ↦ [z ⌣ z]`, as a cohomology operation of
type `(1, S; 2, S)`: well defined by `cupOneOne_add_coboundary`, natural because pull-back along
a map commutes with the cochain cup product. -/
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
/-- The cup-square operation `θ₁ : H¹(X; S) → H²(X; S)`, `[z] ↦ [z ⌣ z]`, for a commutative
ring `S` (Davis–Kirk, Lecture Notes in Algebraic Topology, p. 287, 'Squaring'). -/
def cupSquareOperationOne : CupSquareOperation S 1 where
  toOperation := cupSquareOne S
  app_mk _ z := ⟨cupSquareCocycle z, rfl, rfl⟩

end CupSquarePrep

/-- The cup square `H¹(X; ℤ/2) → H²(X; ℤ/2)`, `x ↦ x ⌣ x`, the standard squaring operation
(source reference incomplete; cited there under 'Squaring'), in degree `1`
with `ℤ/2` coefficients (the coefficients of `Sq¹`); every parameter concrete, the law proved by
the low-degree Leibniz rule of `CupSquarePrep`.
Catalogue: ht-con-squaring-cohomology-operation-x-x-cup-x. -/
def cupSquareOperationZModTwo_prepWitness : CupSquareOperation (ZMod 2) 1 :=
  CupSquarePrep.cupSquareOperationOne (ZMod 2)

end AlgebraicTopology.CohomologyOperationExamplesSanity
