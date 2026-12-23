import Canon.AlgebraicTopology.Bordism.ThomComparison
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.HomCongr
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

universe v u

open CategoryTheory Limits MonoidalCategory

namespace UnorientedCobordism.Sanity

/-- Thom's generator index `2` (`2 + 1 = 3` is not a power of `2`): `u₂`, represented by `ℝP²`. -/
def u₂ : GeneratorIndex :=
  ⟨2, by norm_num, fun r hr => by
    rcases r with _ | r
    · norm_num at hr
    · rw [pow_succ] at hr
      omega⟩

/-- `3 = 2² - 1` is not a generator index (there is no `u₃`). -/
theorem generatorIndex_three : IsEmpty {i : GeneratorIndex // i.1 = 3} :=
  ⟨fun ⟨⟨i, _, h⟩, hi⟩ => h 2 (by rw [show i = 3 from hi]; norm_num)⟩

/-- A generator `uᵢ` occurring in a monomial `d` has `i ≤ deg d`. -/
theorem le_weight (d : GeneratorIndex →₀ ℕ) {i : GeneratorIndex} (hi : i ∈ d.support) :
    (i.1 : ℤ) ≤ Finsupp.weight (fun j : GeneratorIndex => (j.1 : ℤ)) d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => d j • (j.1 : ℤ))
    (fun j _ => by rw [nsmul_eq_mul]; positivity) hi)
  rw [nsmul_eq_mul]
  exact le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))

/-- A monomial all of whose generators are `u₂` has degree `2 · (total exponent)`. -/
theorem weight_of_two (d : GeneratorIndex →₀ ℕ) (h2 : ∀ i ∈ d.support, i.1 = 2) :
    Finsupp.weight (fun j : GeneratorIndex => (j.1 : ℤ)) d = 2 * ∑ i ∈ d.support, (d i : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h2 i hi, nsmul_eq_mul]; push_cast; ring

/-- No monomial of `N*` has degree `3` (the only generator of degree `≤ 3` is `u₂`). -/
theorem weight_ne_three (d : GeneratorIndex →₀ ℕ) :
    Finsupp.weight (fun j : GeneratorIndex => (j.1 : ℤ)) d ≠ 3 := by
  intro h
  have h2 : ∀ i ∈ d.support, i.1 = 2 := fun i hi => by
    have hle := le_weight d hi
    have h1 := i.2.1
    have h3 : i.1 ≠ 3 := fun h3 => generatorIndex_three.false ⟨i, h3⟩
    omega
  rw [weight_of_two d h2] at h
  omega

/-- The only monomial of `N*` of degree `2` is `u₂`. -/
theorem eq_single_of_weight_two (d : GeneratorIndex →₀ ℕ)
    (h : Finsupp.weight (fun j : GeneratorIndex => (j.1 : ℤ)) d = 2) :
    Finsupp.single u₂ 1 = d := by
  have h2 : ∀ i ∈ d.support, i.1 = 2 := fun i hi => by
    have hle := le_weight d hi
    have h1 := i.2.1
    omega
  have hsub : d.support ⊆ {u₂} := fun i hi => Finset.mem_singleton.2 (Subtype.ext (h2 i hi))
  rw [Finsupp.support_subset_singleton] at hsub
  rw [hsub] at h
  simp only [Finsupp.weight_apply, zero_smul, Finsupp.sum_single_index] at h
  have : d u₂ = 1 := by
    change d u₂ • (2 : ℤ) = 2 at h
    rw [nsmul_eq_mul] at h
    omega
  rw [hsub, this]

/-- `u₂ ∈ N*₂`. -/
theorem X_u₂_mem : (MvPolynomial.X u₂ : MvPolynomial GeneratorIndex (ZMod 2)) ∈ nStar 2 :=
  MvPolynomial.isWeightedHomogeneous_X (R := ZMod 2) (fun j : GeneratorIndex => (j.1 : ℤ)) u₂

/-- `N*₃ = 0` (`𝔑₃ = 0`): there is no generator `u₃`. -/
theorem nStar_three_eq_bot : nStar 3 = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hc
  exact weight_ne_three d (hp hc)

/-- `N*₂ = ℤ/2 · u₂` (`𝔑₂ = ℤ/2 · [ℝP²]`). -/
theorem nStar_two_eq_span : nStar 2 = Submodule.span (ZMod 2) {MvPolynomial.X u₂} := by
  classical
  apply le_antisymm
  · intro p hp
    rw [Submodule.mem_span_singleton]
    refine ⟨MvPolynomial.coeff (Finsupp.single u₂ 1) p, ?_⟩
    ext d
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X]
    by_cases hd : Finsupp.single u₂ 1 = d
    · subst hd
      simp
    · rw [if_neg hd, smul_eq_mul, mul_zero]
      by_contra hc
      exact hd (eq_single_of_weight_two d (hp (Ne.symm hc)))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact X_u₂_mem

/-- Agreement: `N*₂` is Mathlib's space of polynomials of weighted degree `2`, the weights being
`deg uᵢ = i` on the generators `i > 1`, `i ≠ 2ʳ - 1`. -/
theorem nStar_two_eq_weightedHomogeneousSubmodule :
    nStar 2 = MvPolynomial.weightedHomogeneousSubmodule (ZMod 2)
      (fun i : GeneratorIndex => (i.1 : ℤ)) 2 :=
  rfl

/-- Degenerate: `N*₋₁ = 0`, negative degrees vanish. -/
theorem nStar_neg_one_eq_bot : nStar (-1) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hc
  have h := hp hc
  have h0 : 0 ≤ Finsupp.weight (fun j : GeneratorIndex => (j.1 : ℤ)) d := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun j _ => by rw [nsmul_eq_mul]; positivity
  change Finsupp.weight (fun j : GeneratorIndex => (j.1 : ℤ)) d = -1 at h
  omega

/-- `N*₃` is a subsingleton (used for `N₃ = 0` and `π₃ K(N*) = 0`). -/
theorem nStar_three_subsingleton : Subsingleton (nStar 3) := by
  rw [nStar_three_eq_bot]
  infer_instance

/-- `N*₋₁` is a subsingleton (used for `N₋₁ = 0`). -/
theorem nStar_neg_one_subsingleton : Subsingleton (nStar (-1)) := by
  rw [nStar_neg_one_eq_bot]
  infer_instance

/-- The functional ⸢coefficient of `u₂`⸣ is a non-zero element of `N₂`. -/
theorem nDual_two_coeff_ne_zero :
    ((MvPolynomial.lcoeff (ZMod 2) (Finsupp.single u₂ 1)).comp (nStar 2).subtype : nDual 2) ≠ 0 :=
  fun h => by
    have := LinearMap.congr_fun h ⟨MvPolynomial.X u₂, X_u₂_mem⟩
    simp at this

/-- `N₂ ≅ ℤ/2`, one-dimensional (dual to `u₂`). -/
theorem nDual_two_finrank : Module.finrank (ZMod 2) (nDual 2) = 1 := by
  rw [Subspace.dual_finrank_eq, nStar_two_eq_span]
  exact finrank_span_singleton (MvPolynomial.X_ne_zero u₂)

/-- `N₃ = 0`. -/
theorem nDual_three_subsingleton : Subsingleton (nDual 3) :=
  ⟨fun f g => LinearMap.ext fun x => by
    have := nStar_three_subsingleton
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- Degenerate: `N₋₁ = 0`. -/
theorem nDual_neg_one_subsingleton : Subsingleton (nDual (-1)) :=
  ⟨fun f g => LinearMap.ext fun x => by
    have := nStar_neg_one_subsingleton
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- Agreement: `N₂` is Mathlib's dual space of `N*₂`. -/
theorem nDual_two_eq_dual : nDual 2 = Module.Dual (ZMod 2) (nStar 2) :=
  rfl

end UnorientedCobordism.Sanity

namespace CategoryTheory.Pretriangulated.Sanity

open UnorientedCobordism UnorientedCobordism.Sanity

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [HasProductsOfShape ℤ C] (H : ∀ n : ℤ, EilenbergMacLaneObject C (nStar n))

omit [HasZeroObject C] [Pretriangulated C] in
/-- `π_k(K(N*)) ≅ N*ₖ` as groups (hence as `ℤ/2`-vector spaces), for every `k ∈ ℤ`. -/
theorem thomEilenbergMacLane_homotopy (k : ℤ) :
    Nonempty (((𝟙_ C)⟦k⟧ ⟶ thomEilenbergMacLane C H) ≃+ nStar k) := by
  classical
  let f : ℤ → C := fun n => (H n).obj⟦n⟧
  let e₁ : ((𝟙_ C)⟦k⟧ ⟶ thomEilenbergMacLane C H) ≃+ ∀ n, ((𝟙_ C)⟦k⟧ ⟶ f n) :=
    { toFun := fun g n => g ≫ Pi.π f n
      invFun := fun h => Pi.lift h
      left_inv := fun g => Pi.hom_ext _ _ fun n => Pi.lift_π _ n
      right_inv := fun h => funext fun n => Pi.lift_π h n
      map_add' := fun g g' => funext fun n => Preadditive.add_comp _ _ _ _ _ _ }
  have hsub (n : ℤ) (hn : n ≠ k) : Subsingleton ((𝟙_ C)⟦k⟧ ⟶ f n) :=
    have := (H n).subsingleton_homotopy (k - n) (sub_ne_zero.2 hn.symm)
    ((Iso.homCongr ((shiftFunctorAdd' C (k - n) n k (by omega)).app (𝟙_ C)) (Iso.refl _)).trans
      (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).homEquiv.symm).subsingleton
  let e₂ : (∀ n, ((𝟙_ C)⟦k⟧ ⟶ f n)) ≃+ ((𝟙_ C)⟦k⟧ ⟶ f k) :=
    { toFun := fun h => h k
      invFun := fun g => Pi.single k g
      left_inv := fun h => funext fun n => by
        by_cases hn : n = k
        · subst hn; simp
        · exact (hsub n hn).elim _ _
      right_inv := fun g => by simp
      map_add' := fun _ _ => rfl }
  let e₃ : ((𝟙_ C) ⟶ (H k).obj) ≃+ ((𝟙_ C)⟦k⟧ ⟶ f k) :=
    { toEquiv := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C k)).homEquiv
      map_add' := fun a b => (shiftFunctor C k).map_add }
  exact ⟨e₁.trans (e₂.trans (e₃.symm.trans (H k).homotopyZero))⟩

omit [HasZeroObject C] [Pretriangulated C] in
/-- `π₂(K(N*)) ≅ ℤ/2` is non-zero (`𝔑₂ = ℤ/2`). -/
theorem thomEilenbergMacLane_homotopy_two_nontrivial :
    Nontrivial ((𝟙_ C)⟦(2 : ℤ)⟧ ⟶ thomEilenbergMacLane C H) := by
  obtain ⟨e⟩ := thomEilenbergMacLane_homotopy H 2
  have : Nontrivial (nStar 2) :=
    ⟨⟨⟨MvPolynomial.X u₂, X_u₂_mem⟩, 0, fun h =>
      MvPolynomial.X_ne_zero (R := ZMod 2) u₂ (congrArg Subtype.val h)⟩⟩
  exact e.toEquiv.nontrivial

omit [HasZeroObject C] [Pretriangulated C] in
/-- `π₃(K(N*)) = 0` (`𝔑₃ = 0`). -/
theorem thomEilenbergMacLane_homotopy_three_subsingleton :
    Subsingleton ((𝟙_ C)⟦(3 : ℤ)⟧ ⟶ thomEilenbergMacLane C H) := by
  obtain ⟨e⟩ := thomEilenbergMacLane_homotopy H 3
  have := nStar_three_subsingleton
  exact e.toEquiv.subsingleton

end CategoryTheory.Pretriangulated.Sanity

