/-
A module of quantum `𝔰𝔩₂` with two strings through one weight, and its lattice.
-/
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.Crystal.IntegrableUq
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Residue
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The module `V(2) × V(0)` of quantum `𝔰𝔩₂`

For the Cartan datum of type `A₁` the module `V(2) × V(0)` has dimension four: the string
`v₂, f̃ v₂, f̃² v₂` of weights `2, 0, -2` and the vector `v₀` of weight `0`.  Its lattice
`L(2) × L(0)` is spanned by these four vectors, and the weight `0` is that of `f̃ v₂` and of `v₀`.
So the classes of `(v₂, 0)`, `(f̃ v₂, 0)`, `(f̃² v₂, 0)` and `(f̃ v₂, v₀)` form a basis of the
lattice modulo `q` made of classes of weight vectors, and Kashiwara's operators send it into
itself together with zero; but `ẽ` sends both `(f̃ v₂, 0)` and `(f̃ v₂, v₀)` to `(v₂, 0)`, so that
`ẽ b' = b` does not give `f̃ b = b'`.

## Main definitions and results

* `QuantumGroup.TwoStrings.lattice`: the lattice `L(2) × L(0)`.
* `QuantumGroup.TwoStrings.basis`: the set of the four classes, in the lattice modulo `q`.
* `QuantumGroup.TwoStrings.exists_basis_lattice`, `linearIndependent_basis`,
  `span_basis`, `exists_mem_weightSpace`, `lattice_eq_iSup`, `kashiwaraE_mem_lattice`,
  `kashiwaraF_mem_lattice`, `mk_kashiwaraE_mem`, `mk_kashiwaraF_mem`: the conditions on a crystal
  basis other than the last one.
* `QuantumGroup.IntegrableModule.RootForm.kashiwaraE_prod_theta_smul_vector`,
  `QuantumGroup.IntegrableModule.RootForm.kashiwaraF_prod_vector_zero`,
  `QuantumGroup.IntegrableModule.RootForm.prod_theta_smul_vector_sub_not_mem`: on every product
  `V(λ) × V(μ)` with `⟨h_i, λ⟩ ≥ 1`, `ẽ_i (θ_i v_λ, v_μ) = (v_λ, 0)`, while the class of
  `f̃_i (v_λ, 0) = (θ_i v_λ, 0)` is not the class of `(θ_i v_λ, v_μ)`.
-/

namespace Crystal

open scoped Pointwise

/-- A pair lies in `q (L₁ × L₂)` exactly when its components lie in `q L₁` and in `q L₂`. -/
theorem mem_X_smul_prod_iff {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (RatFunc ℚ) V₁]
    [AddCommGroup V₂] [Module (RatFunc ℚ) V₂] (L₁ : Submodule regularAtZero V₁)
    (L₂ : Submodule regularAtZero V₂) (x : V₁ × V₂) :
    x ∈ (RatFunc.X : RatFunc ℚ) • L₁.prod L₂ ↔
      x.1 ∈ (RatFunc.X : RatFunc ℚ) • L₁ ∧ x.2 ∈ (RatFunc.X : RatFunc ℚ) • L₂ := by
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨Submodule.smul_mem_pointwise_smul _ _ _ hz.1,
      Submodule.smul_mem_pointwise_smul _ _ _ hz.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, e1⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
    obtain ⟨b, hb, e2⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h2
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(a, b), ⟨ha, hb⟩, Prod.ext e1 e2⟩

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- On `V(λ) × V(μ)`, when `⟨h_i, λ⟩ ≥ 1`: `ẽ_i (θ_i v_λ, v_μ) = (v_λ, 0)`. -/
theorem kashiwaraE_prod_theta_smul_vector (i : I) (hi : 1 ≤ n i) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i
        (LusztigAlgebraB.theta C i • vector C n, vector C m) = (vector C n, 0) := by
  rw [kashiwaraE_prod]
  refine Prod.ext ?_ (kashiwaraE_vector C m i)
  have h := kashiwaraE_kashiwaraF_pow_vector C n i (k := 0) hi
  rwa [zero_add, pow_one, pow_zero, Module.End.one_apply, kashiwaraF_vector] at h

/-- On `V(λ) × V(μ)`: `f̃_i (v_λ, 0) = (θ_i v_λ, 0)`. -/
theorem kashiwaraF_prod_vector_zero (i : I) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i (vector C n, 0) =
      (LusztigAlgebraB.theta C i • vector C n, 0) := by
  rw [kashiwaraF_prod]
  exact Prod.ext (kashiwaraF_vector C n i) (map_zero _)

/-- The vectors `(θ_i v_λ, 0)` and `(θ_i v_λ, v_μ)` of `V(λ) × V(μ)` are not congruent modulo
`q (L(λ) × L(μ))`. -/
theorem prod_theta_smul_vector_sub_not_mem (i : I) :
    ((LusztigAlgebraB.theta C i • vector C n, 0) :
          IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) -
        (LusztigAlgebraB.theta C i • vector C n, vector C m) ∉
      (RatFunc.X : RatFunc ℚ) • (crystalLattice C n).prod (crystalLattice C m) := by
  intro h
  rw [Crystal.mem_X_smul_prod_iff] at h
  have h2 : -vector C m ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m := by
    have e : (((LusztigAlgebraB.theta C i • vector C n, 0) :
          IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) -
        (LusztigAlgebraB.theta C i • vector C n, vector C m)).2 = -vector C m := by
      rw [Prod.snd_sub, zero_sub]
    rw [← e]
    exact h.2
  exact vector_not_mem_smul_crystalLattice C m (by simpa using Submodule.neg_mem _ h2)

end IntegrableModule.RootForm

namespace TwoStrings

open IntegrableModule.RootForm
open IntegrableModule (counit counit_vector vector_mem_weightSpace weightSpace_le_uq_weightSpace)

open scoped Pointwise

/-- The module `V(2)` of quantum `𝔰𝔩₂`. -/
abbrev V2 : Type :=
  IntegrableModule.RootForm (CartanDatum.typeA 1) (fun _ => 2)

/-- The module `V(0)` of quantum `𝔰𝔩₂`. -/
abbrev V0 : Type :=
  IntegrableModule.RootForm (CartanDatum.typeA 1) (fun _ => 0)

/-- The vector `f̃ ^ k v₂` of `V(2)`. -/
noncomputable def str (k : ℕ) : V2 :=
  (kashiwaraF (CartanDatum.typeA 1) (fun _ => 2) 0 ^ k) (vector (CartanDatum.typeA 1) (fun _ => 2))

/-- The highest weight vector `v₀` of `V(0)`. -/
noncomputable abbrev v0 : V0 :=
  vector (CartanDatum.typeA 1) (fun _ => 0)

/-- The vector `str 0` is the highest weight vector of `V(2)`. -/
theorem str_zero : str 0 = vector (CartanDatum.typeA 1) (fun _ => 2) := by
  rw [str, pow_zero, Module.End.one_apply]

/-- The vector `str 1` is the generator `θ₀` of Lusztig's algebra acting on the highest weight
vector of `V(2)`. -/
theorem str_one : str 1 = LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 •
    vector (CartanDatum.typeA 1) (fun _ => 2) := by
  rw [str, pow_one, kashiwaraF_vector]

/-- The Kashiwara operator `f̃` sends `str k` to `str (k + 1)`. -/
theorem kashiwaraF_str (k : ℕ) :
    kashiwaraF (CartanDatum.typeA 1) (fun _ => 2) 0 (str k) = str (k + 1) := by
  rw [str, str, pow_succ', Module.End.mul_apply]

/-- The vector `str k` is zero for `k ≥ 3`. -/
theorem str_eq_zero {k : ℕ} (hk : 3 ≤ k) : str k = 0 := by
  rw [str, kashiwaraF_pow_vector]
  exact dividedPower_theta_smul_vector_eq_zero _ _ 0 (by omega)

/-- The Kashiwara operator `ẽ` kills `str 0`. -/
theorem kashiwaraE_str_zero : kashiwaraE (CartanDatum.typeA 1) (fun _ => 2) 0 (str 0) = 0 := by
  rw [str_zero, kashiwaraE_vector]

/-- The Kashiwara operator `ẽ` sends `str (k + 1)` to `str k` for `k < 2`. -/
theorem kashiwaraE_str_succ {k : ℕ} (hk : k < 2) :
    kashiwaraE (CartanDatum.typeA 1) (fun _ => 2) 0 (str (k + 1)) = str k :=
  kashiwaraE_kashiwaraF_pow_vector _ _ 0 hk

/-- The vector `str k` lies in the weight space of `V(2)` indexed by `Finsupp.single 0 k`. -/
theorem str_mem_weightSpace (k : ℕ) :
    str k ∈ IntegrableModule.RootForm.weightSpace (CartanDatum.typeA 1) (fun _ => 2)
      (Finsupp.single 0 k) := by
  induction k with
  | zero =>
    rw [str_zero, Finsupp.single_zero]
    exact vector_mem_weightSpace _ _
  | succ k ih =>
    rw [← kashiwaraF_str, Finsupp.single_add]
    exact kashiwaraF_mem_weightSpace _ _ 0 ih

/-- The vector `str k` lies in the crystal lattice of `V(2)`. -/
theorem str_mem_crystalLattice (k : ℕ) :
    str k ∈ crystalLattice (CartanDatum.typeA 1) (fun _ => 2) :=
  kashiwaraF_pow_mem_crystalLattice _ _ 0 k (vector_mem_crystalLattice _ _)

/-- `L(2)` is the `A₀`-span of the string `f̃ ^ k v₂`. -/
theorem crystalLattice_two :
    crystalLattice (CartanDatum.typeA 1) (fun _ => 2) =
      Submodule.span Crystal.regularAtZero (Set.range str) := by
  rw [crystalLattice_eq_of_unique]
  congr 1
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, kashiwaraF_pow_vector _ _ 0 k⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, (kashiwaraF_pow_vector _ _ 0 k).symm⟩

/-! ### Coordinates on `V(2)` -/

/-- The coefficient of `f̃ ^ k v₂`: the coefficient of `v₂` in `ẽ ^ k x`. -/
noncomputable def coord (k : ℕ) : V2 →ₗ[RatFunc ℚ] RatFunc ℚ :=
  counit (CartanDatum.typeA 1) (fun _ => 2) ∘ₗ
    (kashiwaraE (CartanDatum.typeA 1) (fun _ => 2) 0 ^ k)

/-- The coordinate `coord k` of the vector `str k` is `1` for `k ≤ 2`. -/
theorem coord_str_self {k : ℕ} (hk : k ≤ 2) : coord k (str k) = 1 := by
  rw [coord, LinearMap.comp_apply, str,
    kashiwaraE_pow_kashiwaraF_pow_vector (CartanDatum.typeA 1) (fun _ => 2) 0 hk, counit_vector]

/-- The coordinate `coord j` of the vector `str k` is zero for `j ≠ k`. -/
theorem coord_str_of_ne {j k : ℕ} (h : j ≠ k) : coord j (str k) = 0 := by
  rw [coord, LinearMap.comp_apply]
  refine counit_kashiwaraE_pow_eq_zero _ _ 0 j (fun h0 => h ?_) (str_mem_weightSpace k)
  exact (Finsupp.single_injective (0 : Fin 1) h0).symm

/-- The coordinates of a vector of the crystal lattice of `V(2)` are rational functions that are
regular at zero. -/
theorem coord_mem_regularAtZero (k : ℕ) {x : V2}
    (hx : x ∈ crystalLattice (CartanDatum.typeA 1) (fun _ => 2)) :
    coord k x ∈ Crystal.regularAtZero :=
  counit_kashiwaraE_pow_mem_regularAtZero _ _ 0 k hx

/-- Each coordinate of a vector of `q L(2)` is `q` times a rational function that is regular at
zero. -/
theorem coord_of_mem_smul (k : ℕ) {x : V2}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 1) (fun _ => 2)) :
    ∃ y ∈ Crystal.regularAtZero, coord k x = RatFunc.X * y :=
  counit_kashiwaraE_pow_of_mem_smul _ _ 0 k hx

/-! ### The lattice of the product -/

/-- The lattice `L(2) × L(0)` of `V(2) × V(0)`. -/
noncomputable abbrev lattice : Submodule Crystal.regularAtZero (V2 × V0) :=
  (crystalLattice (CartanDatum.typeA 1) (fun _ => 2)).prod
    (crystalLattice (CartanDatum.typeA 1) (fun _ => 0))

/-- A pair lies in `q (L(2) × L(0))` exactly when its components lie in `q L(2)` and in
`q L(0)`. -/
theorem mem_X_smul_lattice_iff (x : V2 × V0) :
    x ∈ (RatFunc.X : RatFunc ℚ) • lattice ↔
      x.1 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 1) (fun _ => 2) ∧
        x.2 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 1) (fun _ => 0) :=
  Crystal.mem_X_smul_prod_iff _ _ x

/-- The four vectors `(v₂, 0)`, `(f̃ v₂, 0)`, `(f̃² v₂, 0)` and `(f̃ v₂, v₀)`. -/
noncomputable def vec : Fin 4 → V2 × V0 :=
  ![(str 0, 0), (str 1, 0), (str 2, 0), (str 1, v0)]

/-- Each of the four vectors `vec j` lies in the lattice `L(2) × L(0)`. -/
theorem vec_mem_lattice (j : Fin 4) : vec j ∈ lattice := by
  fin_cases j
  · exact ⟨str_mem_crystalLattice 0, zero_mem _⟩
  · exact ⟨str_mem_crystalLattice 1, zero_mem _⟩
  · exact ⟨str_mem_crystalLattice 2, zero_mem _⟩
  · exact ⟨str_mem_crystalLattice 1, vector_mem_crystalLattice _ _⟩

/-- The four vectors, as elements of the lattice. -/
noncomputable def latticeVec (j : Fin 4) : ↥lattice :=
  ⟨vec j, vec_mem_lattice j⟩

/-- The set of the classes of the four vectors in the lattice modulo `q`. -/
noncomputable def basis :
    Set (↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice)) :=
  Set.range fun j => Submodule.Quotient.mk (latticeVec j)

/-- A rational combination of the four vectors lies in `q (L(2) × L(0))` only when all its
coefficients vanish. -/
theorem eq_zero_of_sum_smul_vec_mem (g : Fin 4 → ℚ)
    (h : ∑ j, g j • vec j ∈ (RatFunc.X : RatFunc ℚ) • lattice) : ∀ j, g j = 0 := by
  rw [mem_X_smul_lattice_iff, Fin.sum_univ_four] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (g 0 • vec 0 + g 1 • vec 1 + g 2 • vec 2 + g 3 • vec 3).1 =
      g 0 • str 0 + g 1 • str 1 + g 2 • str 2 + g 3 • str 1 := rfl
  have e2 : (g 0 • vec 0 + g 1 • vec 1 + g 2 • vec 2 + g 3 • vec 3).2 =
      g 0 • (0 : V0) + g 1 • (0 : V0) + g 2 • (0 : V0) + g 3 • v0 := rfl
  rw [e1] at h1
  rw [e2, smul_zero, smul_zero, smul_zero, zero_add, zero_add, zero_add] at h2
  have key : ∀ c : ℚ, (∃ y ∈ Crystal.regularAtZero, algebraMap ℚ (RatFunc ℚ) c = RatFunc.X * y) →
      c = 0 := fun c ⟨y, hy, e⟩ => Crystal.rat_eq_zero_of_eq_X_mul hy e
  have c0 : ∀ k, coord k (g 0 • str 0 + g 1 • str 1 + g 2 • str 2 + g 3 • str 1) =
      algebraMap ℚ (RatFunc ℚ) (g 0) * coord k (str 0) +
        algebraMap ℚ (RatFunc ℚ) (g 1) * coord k (str 1) +
        algebraMap ℚ (RatFunc ℚ) (g 2) * coord k (str 2) +
        algebraMap ℚ (RatFunc ℚ) (g 3) * coord k (str 1) := by
    intro k
    rw [map_add, map_add, map_add, map_rat_smul, map_rat_smul, map_rat_smul, map_rat_smul,
      Rat.smul_def, Rat.smul_def, Rat.smul_def, Rat.smul_def, eq_ratCast, eq_ratCast,
      eq_ratCast, eq_ratCast]
  have g3 : g 3 = 0 := by
    obtain ⟨y, hy, e⟩ := counit_of_mem_smul _ _ h2
    rw [map_rat_smul, counit_vector, Rat.smul_def, mul_one, ← eq_ratCast (algebraMap ℚ (RatFunc ℚ))]
      at e
    exact key _ ⟨y, hy, e⟩
  have g0 : g 0 = 0 := by
    obtain ⟨y, hy, e⟩ := coord_of_mem_smul 0 h1
    rw [c0, coord_str_self (by norm_num), coord_str_of_ne (by norm_num),
      coord_str_of_ne (by norm_num), mul_one, mul_zero, mul_zero, mul_zero, add_zero, add_zero,
      add_zero] at e
    exact key _ ⟨y, hy, e⟩
  have g2 : g 2 = 0 := by
    obtain ⟨y, hy, e⟩ := coord_of_mem_smul 2 h1
    rw [c0, coord_str_self (by norm_num), coord_str_of_ne (by norm_num),
      coord_str_of_ne (by norm_num), mul_one, mul_zero, mul_zero, mul_zero, zero_add, zero_add,
      add_zero] at e
    exact key _ ⟨y, hy, e⟩
  have g1 : g 1 = 0 := by
    obtain ⟨y, hy, e⟩ := coord_of_mem_smul 1 h1
    rw [c0, coord_str_self (by norm_num), coord_str_of_ne (by norm_num),
      coord_str_of_ne (by norm_num), g3, map_zero, mul_one, mul_zero, mul_zero, zero_mul,
      zero_add, add_zero, add_zero] at e
    exact key _ ⟨y, hy, e⟩
  intro j
  fin_cases j
  · exact g0
  · exact g1
  · exact g2
  · exact g3

/-! ### The conditions on the basis -/

/-- The four classes are linearly independent over `ℚ`. -/
theorem linearIndependent_basis :
    LinearIndependent ℚ (fun b : basis =>
      (b : ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice))) := by
  have h : LinearIndependent ℚ (fun j : Fin 4 => (Submodule.Quotient.mk (latticeVec j) :
      ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply eq_zero_of_sum_smul_vec_mem g
    rw [Fin.sum_univ_four, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap] at hg
    rw [Fin.sum_univ_four]
    exact hg
  exact LinearIndependent.linearIndepOn_id h

/-- The class in the whole module of every element of the lattice is a rational combination of
the four classes. -/
theorem mk_mem_span_basis {x : V2 × V0} (hx : x ∈ lattice) :
    (Submodule.Quotient.mk x : (V2 × V0) ⧸ (RatFunc.X : RatFunc ℚ) • lattice) ∈
      Submodule.span ℚ (Crystal.toAmbient lattice '' basis) := by
  have hgen : ∀ j, (Submodule.Quotient.mk (vec j) :
      (V2 × V0) ⧸ (RatFunc.X : RatFunc ℚ) • lattice) ∈
        Submodule.span ℚ (Crystal.toAmbient lattice '' basis) := fun j =>
    Submodule.subset_span ⟨Submodule.Quotient.mk (latticeVec j), ⟨j, rfl⟩, rfl⟩
  have h1 : ∀ y ∈ crystalLattice (CartanDatum.typeA 1) (fun _ => 2),
      (Submodule.Quotient.mk ((y, 0) : V2 × V0) :
        (V2 × V0) ⧸ (RatFunc.X : RatFunc ℚ) • lattice) ∈
          Submodule.span ℚ (Crystal.toAmbient lattice '' basis) := by
    intro y hy
    rw [crystalLattice_two] at hy
    refine Submodule.span_induction (p := fun y _ => (Submodule.Quotient.mk ((y, 0) : V2 × V0) :
      (V2 × V0) ⧸ (RatFunc.X : RatFunc ℚ) • lattice) ∈
        Submodule.span ℚ (Crystal.toAmbient lattice '' basis)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      rcases Nat.lt_or_ge k 3 with hk | hk
      · interval_cases k
        · exact hgen 0
        · exact hgen 1
        · exact hgen 2
      · rw [str_eq_zero hk, Prod.mk_zero_zero, Submodule.Quotient.mk_zero]
        exact zero_mem _
    · rw [Prod.mk_zero_zero, Submodule.Quotient.mk_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      have e : ((a + b, 0) : V2 × V0) = (a, 0) + (b, 0) := by
        rw [Prod.mk_add_mk, add_zero]
      rw [e, Submodule.Quotient.mk_add]
      exact add_mem ha hb
    · intro a b hb hb'
      have hbL : ((b, 0) : V2 × V0) ∈ lattice :=
        ⟨by rw [crystalLattice_two]; exact hb, zero_mem _⟩
      have e : ((a • b, 0) : V2 × V0) = a • ((b, 0) : V2 × V0) := by
        rw [Prod.smul_mk, smul_zero]
      obtain ⟨c, hc⟩ := Crystal.exists_rat_mk_smul lattice a hbL
      rw [e, hc]
      exact Submodule.smul_mem _ c hb'
  have h2 : ∀ y ∈ crystalLattice (CartanDatum.typeA 1) (fun _ => 0),
      (Submodule.Quotient.mk ((0, y) : V2 × V0) :
        (V2 × V0) ⧸ (RatFunc.X : RatFunc ℚ) • lattice) ∈
          Submodule.span ℚ (Crystal.toAmbient lattice '' basis) := by
    intro y hy
    rw [crystalLattice_eq_of_eq_zero _ _ (fun _ => rfl), Submodule.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    have hv : ((0, v0) : V2 × V0) ∈ lattice := ⟨zero_mem _, vector_mem_crystalLattice _ _⟩
    have e : ((0, a • v0) : V2 × V0) = a • ((0, v0) : V2 × V0) := by
      rw [Prod.smul_mk, smul_zero]
    have e' : ((0, v0) : V2 × V0) = vec 3 - vec 1 := by
      change ((0, v0) : V2 × V0) = (str 1, v0) - (str 1, 0)
      rw [Prod.mk_sub_mk, sub_self, sub_zero]
    obtain ⟨c, hc⟩ := Crystal.exists_rat_mk_smul lattice a hv
    rw [e, hc, e', Submodule.Quotient.mk_sub]
    exact Submodule.smul_mem _ c (sub_mem (hgen 3) (hgen 1))
  have e : x = (x.1, 0) + (0, x.2) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [e, Submodule.Quotient.mk_add]
  exact add_mem (h1 _ hx.1) (h2 _ hx.2)

/-- The four classes span the lattice modulo `q` over `ℚ`. -/
theorem span_basis : Submodule.span ℚ basis = ⊤ :=
  Crystal.span_eq_top_iff_forall_mk_mem_span.mpr fun _ hx => mk_mem_span_basis hx

/-- The lattice `L(2) × L(0)` is the `A₀`-span of a basis of `V(2) × V(0)` over `ℚ(q)`. -/
theorem exists_basis_lattice :
    ∃ S : Set (V2 × V0), LinearIndependent (RatFunc ℚ) (fun x : S => (x : V2 × V0)) ∧
      Submodule.span (RatFunc ℚ) S = ⊤ ∧ lattice = Submodule.span Crystal.regularAtZero S := by
  obtain ⟨S₁, i₁, s₁, l₁⟩ := ((loopOutput (CartanDatum.typeA 1)).basis (fun _ => 2)).lattice
  obtain ⟨S₂, i₂, s₂, l₂⟩ := ((loopOutput (CartanDatum.typeA 1)).basis (fun _ => 0)).lattice
  refine ⟨LinearMap.inl (RatFunc ℚ) V2 V0 '' S₁ ∪ LinearMap.inr (RatFunc ℚ) V2 V0 '' S₂,
    i₁.inl_union_inr i₂, ?_, ?_⟩
  · rw [LinearMap.span_inl_union_inr, s₁, s₂, Submodule.prod_top]
  · have e : LinearMap.inl (RatFunc ℚ) V2 V0 '' S₁ ∪ LinearMap.inr (RatFunc ℚ) V2 V0 '' S₂ =
        LinearMap.inl Crystal.regularAtZero V2 V0 '' S₁ ∪
          LinearMap.inr Crystal.regularAtZero V2 V0 '' S₂ := rfl
    rw [e, LinearMap.span_inl_union_inr, ← l₁, ← l₂]

/-! ### Weights -/

/-- The weight of `f̃ ^ k v₂`, as a weight of the quantum group of the root lattice datum. -/
noncomputable def wt (k : ℕ) : (Fin 1 →₀ ℤ) →+ ℤ :=
  rootWeight (CartanDatum.typeA 1) (fun _ => 2) - (Finsupp.single (0 : Fin 1) k).sum fun j m =>
    (m : ℤ) • (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing j

/-- The vector `str k` lies in the weight space of weight `wt k` of `V(2)`, as a module over the
quantum group of the root lattice datum. -/
theorem str_mem_uq_weightSpace (k : ℕ) :
    str k ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) V2 (wt k) :=
  weightSpace_le_uq_weightSpace _ _ _ (rootWeight_root _ _) _ (str_mem_weightSpace k)

/-- The vector `v₀` lies in the weight space of weight `wt 1` of `V(0)`, as a module over the
quantum group of the root lattice datum. -/
theorem v0_mem_uq_weightSpace :
    v0 ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) V0 (wt 1) := by
  have h := weightSpace_le_uq_weightSpace (CartanDatum.typeA 1) (fun _ => 0)
    (RootDatum.rootLattice (CartanDatum.typeA 1)) (rootWeight_root _ _) 0
    (vector_mem_weightSpace _ _)
  have e : rootWeight (CartanDatum.typeA 1) (fun _ => 0) - (0 : Fin 1 →₀ ℕ).sum (fun j m =>
      (m : ℤ) • (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing j) = wt 1 := by
    refine Finsupp.addHom_ext fun i m => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hc : (CartanDatum.typeA 1).cartan 0 0 = 2 := (CartanDatum.typeA 1).cartan_diag 0
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    simp [wt, rootWeight, RootDatum.rootLattice, hc, hd]
  rwa [e] at h

/-- A pair of weight vectors of one weight is a weight vector of the product. -/
theorem prod_mem_uq_weightSpace {w : (Fin 1 →₀ ℤ) →+ ℤ} {x : V2 × V0}
    (h1 : x.1 ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) V2 w)
    (h2 : x.2 ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) V0 w) :
    x ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) w :=
  fun μ => Prod.ext (h1 μ) (h2 μ)

/-- Each of the four vectors is a weight vector. -/
theorem vec_mem_uq_weightSpace (j : Fin 4) :
    vec j ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) (wt (![0, 1, 2, 1] j)) := by
  fin_cases j
  · exact prod_mem_uq_weightSpace (str_mem_uq_weightSpace 0) (Submodule.zero_mem _)
  · exact prod_mem_uq_weightSpace (str_mem_uq_weightSpace 1) (Submodule.zero_mem _)
  · exact prod_mem_uq_weightSpace (str_mem_uq_weightSpace 2) (Submodule.zero_mem _)
  · exact prod_mem_uq_weightSpace (str_mem_uq_weightSpace 1) v0_mem_uq_weightSpace

/-- Every member of the basis is the class of a weight vector lying in the lattice. -/
theorem exists_mem_weightSpace
    (b : ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice))
    (hb : b ∈ basis) :
    ∃ w : (Fin 1 →₀ ℤ) →+ ℤ, ∃ x : lattice,
      (x : V2 × V0) ∈ QuantumGroup.weightSpace
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) w ∧
      Submodule.Quotient.mk x = b := by
  obtain ⟨j, rfl⟩ := hb
  exact ⟨_, latticeVec j, vec_mem_uq_weightSpace j, rfl⟩

/-- The lattice `L(2) × L(0)` is the sum of its parts in the weight spaces of the product. -/
theorem lattice_eq_iSup :
    lattice = ⨆ w : (Fin 1 →₀ ℤ) →+ ℤ, lattice ⊓
      (QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) w).restrictScalars
          Crystal.regularAtZero := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun _ => inf_le_left)
  have e : lattice = Submodule.span Crystal.regularAtZero
      (LinearMap.inl Crystal.regularAtZero V2 V0 '' Set.range str ∪
        LinearMap.inr Crystal.regularAtZero V2 V0 '' {v0}) := by
    rw [LinearMap.span_inl_union_inr, ← crystalLattice_two,
      ← crystalLattice_eq_of_eq_zero _ _ (fun _ => rfl)]
  have hx' : x ∈ Submodule.span Crystal.regularAtZero
      (LinearMap.inl Crystal.regularAtZero V2 V0 '' Set.range str ∪
        LinearMap.inr Crystal.regularAtZero V2 V0 '' {v0}) := e ▸ hx
  refine Submodule.span_le.mpr ?_ hx'
  rintro _ (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, rfl, rfl⟩)
  · exact Submodule.mem_iSup_of_mem (wt k) ⟨⟨str_mem_crystalLattice k, zero_mem _⟩,
      prod_mem_uq_weightSpace (str_mem_uq_weightSpace k) (Submodule.zero_mem _)⟩
  · exact Submodule.mem_iSup_of_mem (wt 1) ⟨⟨zero_mem _, vector_mem_crystalLattice _ _⟩,
      prod_mem_uq_weightSpace (Submodule.zero_mem _) v0_mem_uq_weightSpace⟩

/-! ### Kashiwara's operators -/

/-- The lattice `L(2) × L(0)` is stable under `ẽ`. -/
theorem kashiwaraE_mem_lattice (i : Fin 1) (x : V2 × V0) (hx : x ∈ lattice) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) i x ∈ lattice := by
  rw [IntegrableModule.RootForm.kashiwaraE_prod]
  exact ⟨((loopOutput (CartanDatum.typeA 1)).basis _).stable_e i _ hx.1,
    ((loopOutput (CartanDatum.typeA 1)).basis _).stable_e i _ hx.2⟩

/-- The lattice `L(2) × L(0)` is stable under `f̃`. -/
theorem kashiwaraF_mem_lattice (i : Fin 1) (x : V2 × V0) (hx : x ∈ lattice) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) i x ∈ lattice := by
  rw [IntegrableModule.RootForm.kashiwaraF_prod]
  exact ⟨kashiwaraF_mem_crystalLattice _ _ i hx.1, kashiwaraF_mem_crystalLattice _ _ i hx.2⟩

/-- The Kashiwara operator `f̃` kills the highest weight vector `v₀` of `V(0)`. -/
theorem kashiwaraF_v0 : kashiwaraF (CartanDatum.typeA 1) (fun _ => 0) 0 v0 = 0 := by
  have h := kashiwaraF_pow_vector_eq_zero (CartanDatum.typeA 1) (fun _ => 0) 0
  rwa [zero_add, pow_one] at h

/-- The values of `ẽ` on the four vectors: `0`, `(v₂, 0)`, `(f̃ v₂, 0)`, `(v₂, 0)`. -/
theorem kashiwaraE_vec (j : Fin 4) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) 0 (vec j) =
        ![0, vec 0, vec 1, vec 0] j := by
  rw [IntegrableModule.RootForm.kashiwaraE_prod]
  fin_cases j
  · exact Prod.ext kashiwaraE_str_zero (map_zero _)
  · exact Prod.ext (kashiwaraE_str_succ (by norm_num)) (map_zero _)
  · exact Prod.ext (kashiwaraE_str_succ (by norm_num)) (map_zero _)
  · exact Prod.ext (kashiwaraE_str_succ (by norm_num)) (kashiwaraE_vector _ _ 0)

/-- The values of `f̃` on the four vectors: `(f̃ v₂, 0)`, `(f̃² v₂, 0)`, `0`, `(f̃² v₂, 0)`. -/
theorem kashiwaraF_vec (j : Fin 4) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) 0 (vec j) =
        ![vec 1, vec 2, 0, vec 2] j := by
  rw [IntegrableModule.RootForm.kashiwaraF_prod]
  fin_cases j
  · exact Prod.ext (kashiwaraF_str 0) (map_zero _)
  · exact Prod.ext (kashiwaraF_str 1) (map_zero _)
  · exact Prod.ext ((kashiwaraF_str 2).trans (str_eq_zero le_rfl)) (map_zero _)
  · exact Prod.ext (kashiwaraF_str 1) kashiwaraF_v0

/-- An operator that preserves the lattice acts on the classes modulo `q`. -/
theorem mk_apply_eq_of_mk_eq (T : Module.End (RatFunc ℚ) (V2 × V0))
    (hT : ∀ x ∈ lattice, T x ∈ lattice) (x y : lattice)
    (h : (Submodule.Quotient.mk x :
      ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice)) =
        Submodule.Quotient.mk y) :
    (Submodule.Quotient.mk (⟨T x, hT x x.2⟩ : lattice) :
      ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice)) =
        Submodule.Quotient.mk (⟨T y, hT y y.2⟩ : lattice) := by
  rw [Crystal.mk_eq_mk_iff, Submodule.Quotient.eq] at h ⊢
  have h1 := Crystal.apply_mem_X_smul T hT h
  rwa [map_sub] at h1

/-- `ẽ` maps the basis into itself together with zero. -/
theorem mk_kashiwaraE_mem (i : Fin 1) (x : lattice) (hx : Submodule.Quotient.mk x ∈ basis) :
    Submodule.Quotient.mk (⟨Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) i x,
        kashiwaraE_mem_lattice i x x.2⟩ : lattice) ∈ basis ∨
      (Submodule.Quotient.mk
        (⟨Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) i x,
          kashiwaraE_mem_lattice i x x.2⟩ : lattice) :
        ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice)) = 0 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨j, hj⟩ := hx
  rw [mk_apply_eq_of_mk_eq _ (kashiwaraE_mem_lattice 0) x (latticeVec j) hj.symm]
  have key : ∀ (z : lattice), (z : V2 × V0) = Uq.kashiwaraE
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) 0 (vec j) →
      (Submodule.Quotient.mk z :
        ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice)) =
      Submodule.Quotient.mk (⟨Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) 0 (latticeVec j),
        kashiwaraE_mem_lattice 0 _ (latticeVec j).2⟩ : lattice) := fun z hz =>
    congrArg Submodule.Quotient.mk (Subtype.ext hz)
  fin_cases j
  · exact Or.inr ((key 0 (kashiwaraE_vec 0).symm).symm.trans (Submodule.Quotient.mk_zero _))
  · exact Or.inl ⟨0, key (latticeVec 0) (kashiwaraE_vec 1).symm⟩
  · exact Or.inl ⟨1, key (latticeVec 1) (kashiwaraE_vec 2).symm⟩
  · exact Or.inl ⟨0, key (latticeVec 0) (kashiwaraE_vec 3).symm⟩

/-- `f̃` maps the basis into itself together with zero. -/
theorem mk_kashiwaraF_mem (i : Fin 1) (x : lattice) (hx : Submodule.Quotient.mk x ∈ basis) :
    Submodule.Quotient.mk (⟨Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) i x,
        kashiwaraF_mem_lattice i x x.2⟩ : lattice) ∈ basis ∨
      (Submodule.Quotient.mk
        (⟨Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) i x,
          kashiwaraF_mem_lattice i x x.2⟩ : lattice) :
        ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice)) = 0 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨j, hj⟩ := hx
  rw [mk_apply_eq_of_mk_eq _ (kashiwaraF_mem_lattice 0) x (latticeVec j) hj.symm]
  have key : ∀ (z : lattice), (z : V2 × V0) = Uq.kashiwaraF
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) 0 (vec j) →
      (Submodule.Quotient.mk z :
        ↥lattice ⧸ Submodule.comap lattice.subtype ((RatFunc.X : RatFunc ℚ) • lattice)) =
      Submodule.Quotient.mk (⟨Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (V2 × V0) 0 (latticeVec j),
        kashiwaraF_mem_lattice 0 _ (latticeVec j).2⟩ : lattice) := fun z hz =>
    congrArg Submodule.Quotient.mk (Subtype.ext hz)
  fin_cases j
  · exact Or.inl ⟨1, key (latticeVec 1) (kashiwaraF_vec 0).symm⟩
  · exact Or.inl ⟨2, key (latticeVec 2) (kashiwaraF_vec 1).symm⟩
  · exact Or.inr ((key 0 (kashiwaraF_vec 2).symm).symm.trans (Submodule.Quotient.mk_zero _))
  · exact Or.inl ⟨2, key (latticeVec 2) (kashiwaraF_vec 3).symm⟩

end TwoStrings

end QuantumGroup
