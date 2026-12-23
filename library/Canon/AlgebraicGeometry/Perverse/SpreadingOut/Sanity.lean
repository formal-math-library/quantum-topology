import Canon.AlgebraicGeometry.Perverse.SpreadingOut
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u v w u₁ u₂

open CategoryTheory

namespace MvPolynomial

variable {σ : Type u₁} {ι : Type u₂} {K : Type v} [CommRing K] (R : Type w) [CommRing R]

/-- The fibre of the spread-out family over `s` is `X`: specialising the generic equation
`P̃_α` at the original coefficients returns `P α`.
Catalogue: rt-con-spreading-out. -/
theorem spreadOutSpecialize_genericEquation [Algebra R K] (P : ι → MvPolynomial σ K) (α : ι) :
    spreadOutSpecialize R P (genericEquation R P α) = P α := by
  rw [spreadOutSpecialize, genericEquation, map_sum]
  conv_rhs => rw [as_sum (P α), ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [map_monomial, spreadOutPoint]

/-- The ideal of the family `Y ⊆ ℙᴺ_S` specialises at `s` to the ideal of `X ⊆ ℙᴺ_K`.
Catalogue: rt-con-spreading-out. -/
theorem map_spreadOutIdeal [Algebra R K] (P : ι → MvPolynomial σ K) :
    (spreadOutIdeal R P).map (spreadOutSpecialize R P) = Ideal.span (Set.range P) := by
  have h : (spreadOutSpecialize R P ∘ genericEquation R P) = P :=
    funext (spreadOutSpecialize_genericEquation R P)
  rw [spreadOutIdeal, Ideal.map_span, ← Set.range_comp, h]

/-- If `P α` is homogeneous of degree `d` in the `x`-variables, so is the generic equation
`P̃_α`; hence the family lies in `ℙᴺ_S`.
Catalogue: rt-con-spreading-out. -/
theorem isHomogeneous_genericEquation (P : ι → MvPolynomial σ K) (α : ι) (d : ℕ)
    (h : (P α).IsHomogeneous d) : (genericEquation R P α).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ ?_
  by_contra hd
  exact (mem_support_iff.1 m.2) (h.coeff_eq_zero hd)

/-- The zero family (`X = ℙᴺ`) has no coefficients, so `S = Spec R` is a point, and its
ideal is zero, so `Y = ℙᴺ_R`.
Catalogue: rt-con-spreading-out. -/
theorem spreadOut_zero_family :
    IsEmpty (SpreadOutCoeff (fun _ : ι => (0 : MvPolynomial σ K))) ∧
      spreadOutIdeal R (fun _ : ι => (0 : MvPolynomial σ K)) = ⊥ := by
  have hE : IsEmpty (SpreadOutCoeff (fun _ : ι => (0 : MvPolynomial σ K))) :=
    ⟨fun ⟨_, _, hm⟩ => by simp at hm⟩
  refine ⟨hE, ?_⟩
  rw [spreadOutIdeal, Ideal.span_eq_bot]
  rintro _ ⟨α, rfl⟩
  unfold genericEquation
  exact Finset.sum_eq_zero fun m _ => (hE.false ⟨α, m⟩).elim

end MvPolynomial

namespace CategoryTheory.GluingCategory

/-- With `F₁ = F₂ = 𝟭` and `T = 𝟙`, every `m` of an object of `C(𝟭, 𝟭; 𝟙)` is injective:
`n ∘ m = id`.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
theorem injective_m_of_id (G : GluingCategory (𝟭 (Type u)) (𝟭 (Type u)) (𝟙 _)) :
    Function.Injective G.m := by
  intro x y hxy
  have hx := types_congr_hom G.m_comp_n x
  have hy := types_congr_hom G.m_comp_n y
  simp only [types_comp_apply, NatTrans.id_app, types_id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- The object `(Bool, Option Bool, some, getD false)` of `C(𝟭, 𝟭; 𝟙)` on `Type`:
a factorisation `Bool ↪ Option Bool ↠ Bool` of `T(Bool) = 𝟙` through a strictly larger `B`. -/
def optionObj : GluingCategory (𝟭 Type) (𝟭 Type) (𝟙 _) where
  objA := Bool
  objB := Option Bool
  m := TypeCat.ofHom (fun b : Bool => some b)
  n := TypeCat.ofHom (fun o : Option Bool => o.getD false)
  m_comp_n := rfl

/-- A non-identity morphism of `C(𝟭, 𝟭; 𝟙)` on `Type`: the automorphism of `optionObj` with
`f = not` on `A = Bool` and `g(o) = some (¬ o.getD false)` on `B = Option Bool`. Both squares
commute: `g(some b) = some (¬ b)` and `(g o).getD false = ¬ (o.getD false)`.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
def notHom : Hom optionObj optionObj where
  homA := TypeCat.ofHom (fun b : Bool => !b)
  homB := TypeCat.ofHom (fun o : Option Bool => some (!(o.getD false)))
  m_comm := rfl
  n_comm := rfl

/-- `notHom` is not the identity of `optionObj`: it moves `none`.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
theorem notHom_ne_id : (notHom : optionObj ⟶ optionObj) ≠ 𝟙 optionObj := by
  intro h
  have := types_congr_hom (congrArg Hom.homB h) none
  exact Option.some_ne_none _ this

/-- The `n`-square is imposed: `(𝟙, g)` with `g(none) = some true` and `g(some b) = some b`
commutes with `m` but not with `n`, so it is not an endomorphism of `optionObj`.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
theorem homB_ne_of_n_comm (φ : optionObj ⟶ optionObj) (hA : φ.homA = 𝟙 _) :
    φ.homB ≠ TypeCat.ofHom (fun o : Option Bool => some (o.getD true)) := by
  intro hB
  have h := types_congr_hom φ.n_comm none
  rw [hA, hB] at h
  exact Bool.false_ne_true h

/-- The `m`-square is imposed: `(𝟙, g)` with `g(some true) = some true` and `g = none`
elsewhere commutes with `n` but not with `m`, so it is not an endomorphism of `optionObj`.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
theorem homB_ne_of_m_comm (φ : optionObj ⟶ optionObj) (hA : φ.homA = 𝟙 _) :
    φ.homB ≠ TypeCat.ofHom (fun o : Option Bool => o.bind fun b => cond b (some true) none) := by
  intro hB
  have h := types_congr_hom φ.m_comm false
  rw [hA, hB] at h
  exact Option.some_ne_none false h.symm

section ModuleCatModel

local notation "ℚᵐ" => ModuleCat.of ℚ ℚ

/-- (Model) The object `(ℚ, ℚ, m = 𝟙, n = 2 • 𝟙)` of `C(𝟭, 𝟭; 2 • 𝟙)` over `ModuleCat ℚ`:
a factorisation `ℚ --𝟙--> ℚ --2--> ℚ` of `T(ℚ) = 2 • 𝟙`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, p. 41, unnumbered.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
def ratObj : GluingCategory (𝟭 (ModuleCat ℚ)) (𝟭 (ModuleCat ℚ)) (2 • 𝟙 _) where
  objA := ℚᵐ
  objB := ℚᵐ
  m := (𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ)
  n := (2 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ)
  m_comp_n := Category.id_comp _

/-- (Model) The endomorphism `(3 • 𝟙, 3 • 𝟙)` of `ratObj` in `C(𝟭, 𝟭; 2 • 𝟙)` over
`ModuleCat ℚ`, as a term of `Hom ratObj ratObj`. Both squares commute because scalar multiples
of `𝟙` commute.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, p. 41, unnumbered.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
def ratTripleGluingHom : Hom ratObj ratObj where
  homA := (3 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ)
  homB := (3 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ)
  m_comm := by
    change 𝟙 ℚᵐ ≫ (3 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ) = (3 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ) ≫ 𝟙 ℚᵐ
    rw [Category.id_comp, Category.comp_id]
  n_comm := by
    change (2 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ) ≫ (3 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ) =
      (3 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ) ≫ (2 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ)
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Preadditive.nsmul_comp,
      Category.id_comp, Category.id_comp, smul_comm]

/-- The endomorphism `(3 • 𝟙, 3 • 𝟙)` of `ratObj`, as a morphism of the category
`C(𝟭, 𝟭; 2 • 𝟙)`.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
def ratTripleHom : ratObj ⟶ ratObj := ratTripleGluingHom

/-- `ratTripleHom` is not the identity of `ratObj`: it sends `1` to `3`.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
theorem ratTripleHom_ne_id : ratTripleHom ≠ 𝟙 ratObj := by
  intro h
  have h' : (3 • 𝟙 ℚᵐ : ℚᵐ ⟶ ℚᵐ) = 𝟙 ℚᵐ := congrArg Hom.homB h
  have := congrArg (fun f => f.hom (1 : ℚ)) h'
  norm_num at this

end ModuleCatModel

/-- In `C(𝟭, 𝟭; 2 • 𝟙)` over `ModuleCat ℚ`, `m = 0` is impossible for `A ≠ 0`:
`n ∘ m = T(A) = 2 • 𝟙` does not vanish on a nonzero `ℚ`-module.
Catalogue: rt-con-gluing-category-c-two-functors-between-abelian-categories. -/
theorem m_ne_zero_of_two_smul_id
    (G : GluingCategory (𝟭 (ModuleCat ℚ)) (𝟭 (ModuleCat ℚ)) (2 • 𝟙 _))
    [Nontrivial G.objA] : G.m ≠ 0 := by
  intro hm
  have h := G.m_comp_n
  rw [hm, Limits.zero_comp] at h
  obtain ⟨x, hx⟩ := exists_ne (0 : G.objA)
  have := congrArg (fun f => f.hom x) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, NatTrans.app_nsmul, NatTrans.id_app,
    ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq] at this
  have h2 : ((2 : ℕ) : ℚ) • x = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact this.symm
  exact hx ((smul_eq_zero.mp h2).resolve_left (by norm_num))

end CategoryTheory.GluingCategory
