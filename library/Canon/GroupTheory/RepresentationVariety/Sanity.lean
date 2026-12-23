import Canon.AlgebraicSet.Affine.Sanity
import Canon.GroupTheory.RepresentationVariety
import Canon.LinearAlgebraicGroup.Basic.Sanity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the representation variety of a finitely generated group

* The matrix coefficients, the determinants and the characters `ρ ↦ tr ρ(γ)` are regular
  functions on the representation variety; the value at an element of `Γ` is a morphism to `G`,
  and a homomorphism of groups induces a morphism of representation varieties; the algebra of
  regular functions is Noetherian; the variety is a set of common zeros of polynomials in an
  affine space.
* When `γ₁, …, γₘ` generate `Γ`, sending a point `ρ` to `(ρ(γ₁), …, ρ(γₘ))` is injective, its
  image is the set of the tuples for which every relation between the `γₗ` holds, this set is
  Zariski closed in the product of `m` copies of `G`, and the regular functions are those
  induced by the product.  For the free group the variety is the whole product.
* Values: `G` for the infinite cyclic group; for `ℤ²` in `SL₂(ℂ)` the five equations of the
  source in the eight matrix entries, and a pair of matrices that is not a point; for the group
  with two elements, one point in the trivial group and in the group of the upper triangular
  unipotent matrices, which is not reductive, and two points in `GL 1 ℂ`.  The complex conjugate
  of a matrix coefficient is not a regular function.
-/

namespace Group.representationVariety.Sanity

open scoped Topology

open LinearAlgebraicGroup.BasicSanity

/-! ### Regular functions on the representation variety -/

section Regular

variable {Γ : Type*} [Group Γ] [Group.FG Γ] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (GL n ℂ)}
  (hG : IsClosed[LinearAlgebraicGroup.zariskiTopology n ℂ] (G : Set (GL n ℂ)))

/-- The matrix coefficients `ρ ↦ ρ(γ)ᵢⱼ` are regular functions on the representation variety. -/
theorem coeff_mem (γ : Γ) (i j : n) :
    (fun ρ : Γ →* G => ((ρ γ : GL n ℂ) : Matrix n n ℂ) i j) ∈
      (representationVariety Γ G hG).regularFunctions :=
  coeff_mem_coordinateRing γ i j

/-- The determinant `ρ ↦ det ρ(γ)` is a regular function on the representation variety. -/
theorem det_mem (γ : Γ) :
    (fun ρ : Γ →* G => ((ρ γ : GL n ℂ) : Matrix n n ℂ).det) ∈
      (representationVariety Γ G hG).regularFunctions := by
  have h : (fun ρ : Γ →* G => ((ρ γ : GL n ℂ) : Matrix n n ℂ).det) =
      ∑ σ : Equiv.Perm n, (fun _ : Γ →* G => ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
        ∏ i, fun ρ : Γ →* G => ((ρ γ : GL n ℂ) : Matrix n n ℂ) (σ i) i := by
    funext ρ
    rw [Matrix.det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
  rw [h]
  change _ ∈ coordinateRing Γ G
  exact sum_mem fun σ _ => mul_mem (Subalgebra.algebraMap_mem _ ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (prod_mem fun i _ => coeff_mem hG γ (σ i) i)

/-- The character `ρ ↦ tr ρ(γ)` is a regular function on the representation variety. -/
theorem trace_mem (γ : Γ) :
    (fun ρ : Γ →* G => ((ρ γ : GL n ℂ) : Matrix n n ℂ).trace) ∈
      (representationVariety Γ G hG).regularFunctions := by
  have h : (fun ρ : Γ →* G => ((ρ γ : GL n ℂ) : Matrix n n ℂ).trace) =
      ∑ i, fun ρ : Γ →* G => ((ρ γ : GL n ℂ) : Matrix n n ℂ) i i := by
    funext ρ
    rw [Finset.sum_apply]
    rfl
  rw [h]
  exact sum_mem fun i _ => coeff_mem hG γ i i

/-- Evaluation at an element `γ` of `Γ` is a morphism from the representation variety to `G`:
the composite of a regular function on `GL n ℂ` with `ρ ↦ ρ(γ)` is a regular function. -/
theorem comp_apply_mem (γ : Γ) {f : GL n ℂ → ℂ}
    (hf : f ∈ LinearAlgebraicGroup.regularFunctions n ℂ) :
    (fun ρ : Γ →* G => f (ρ γ)) ∈ (representationVariety Γ G hG).regularFunctions := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | rfl
    · exact coeff_mem hG γ p.1 p.2
    · have h : (fun ρ : Γ →* G => (((ρ γ : GL n ℂ) : Matrix n n ℂ).det)⁻¹) =
          fun ρ : Γ →* G => ((ρ γ⁻¹ : GL n ℂ) : Matrix n n ℂ).det := by
        funext ρ
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← Matrix.det_mul, ← Units.val_mul, ← Subgroup.coe_mul, ← map_mul, inv_mul_cancel,
          map_one]
        simp
      rw [h]
      exact det_mem hG γ⁻¹
  | algebraMap c => exact (coordinateRing Γ G).algebraMap_mem c
  | add f g _ _ hf hg => exact add_mem hf hg
  | mul f g _ _ hf hg => exact mul_mem hf hg

/-- A homomorphism of groups `π : Γ' → Γ` induces a morphism of representation varieties: the
composite of a regular function on the homomorphisms from `Γ'` with `ρ ↦ ρ ∘ π` is regular. -/
theorem comp_comp_mem {Γ' : Type*} [Group Γ'] [Group.FG Γ'] (π : Γ' →* Γ) {f : (Γ' →* G) → ℂ}
    (hf : f ∈ (representationVariety Γ' G hG).regularFunctions) :
    (fun ρ : Γ →* G => f (ρ.comp π)) ∈ (representationVariety Γ G hG).regularFunctions := by
  change f ∈ Algebra.adjoin ℂ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨γ, i, j, rfl⟩ := hf
    exact coeff_mem hG (π γ) i j
  | algebraMap c => exact (coordinateRing Γ G).algebraMap_mem c
  | add f g _ _ hf hg => exact add_mem hf hg
  | mul f g _ _ hf hg => exact mul_mem hf hg

/-- The algebra of regular functions on the representation variety is Noetherian: the group is
finitely generated. -/
theorem isNoetherianRing_regularFunctions :
    IsNoetherianRing (representationVariety Γ G hG).regularFunctions :=
  have := (Subalgebra.fg_iff_finiteType _).1 (representationVariety Γ G hG).fg
  Algebra.FiniteType.isNoetherianRing ℂ _

/-- The representation variety is an algebraic set in the classical sense: finitely many
regular functions embed it in an affine space, with an image cut out by polynomial
equations. -/
theorem exists_isAlgebraicSet_range :
    ∃ (m : ℕ) (c : Fin m → (Γ →* G) → ℂ),
      (∀ l, c l ∈ (representationVariety Γ G hG).regularFunctions) ∧
      Function.Injective (fun (ρ : Γ →* G) (l : Fin m) => c l ρ) ∧
      AffineVariety.IsAlgebraicSet (Set.range fun (ρ : Γ →* G) (l : Fin m) => c l ρ) := by
  obtain ⟨m, c, hc, hinj, halg, -⟩ :=
    AffineAlgebraicSet.Sanity.exists_isAlgebraicSet (representationVariety Γ G hG)
  exact ⟨m, c, hc, hinj, halg⟩

end Regular

/-! ### Generators: a Zariski closed subset of a product of copies of `G` -/

section Generators

variable {Γ : Type*} [Group Γ] [Group.FG Γ] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (GL n ℂ)}
  (hG : IsClosed[LinearAlgebraicGroup.zariskiTopology n ℂ] (G : Set (GL n ℂ))) {m : ℕ}

/-- The regular functions on the product of `m` copies of a subgroup `G` of `GL n ℂ`: the
algebra generated by the regular functions of the factors, that is, by the functions
`A ↦ h(Aₗ)` for `h` a regular function on `GL n ℂ`. -/
def powerRegularFunctions (G : Subgroup (GL n ℂ)) (m : ℕ) : Subalgebra ℂ ((Fin m → G) → ℂ) :=
  Algebra.adjoin ℂ {g | ∃ (l : Fin m) (h : GL n ℂ → ℂ),
    h ∈ LinearAlgebraicGroup.regularFunctions n ℂ ∧ g = fun A => h (A l)}

/-- The map that sends a point `ρ` of the representation variety to the tuple
`(ρ(γ₁), …, ρ(γₘ))` of its values at the `γₗ`. -/
def tuple (γ : Fin m → Γ) : (representationVariety Γ G hG).Point → Fin m → G :=
  fun (ρ : Γ →* G) l => ρ (γ l)

omit [Group.FG Γ] in
/-- Substituting the values of a homomorphism `ρ` at the `γₗ` in a word gives the value of `ρ`
at the word in the `γₗ`. -/
theorem lift_comp (γ : Fin m → Γ) (ρ : Γ →* G) (w : FreeGroup (Fin m)) :
    FreeGroup.lift (fun l => ρ (γ l)) w = ρ (FreeGroup.lift γ w) := by
  have h : FreeGroup.lift (fun l => ρ (γ l)) = ρ.comp (FreeGroup.lift γ) :=
    FreeGroup.ext_hom _ _ fun l => by simp
  rw [h, MonoidHom.comp_apply]

/-- The entries of a word in the matrices of a tuple are regular functions of the tuple. -/
theorem word_mem_powerRegularFunctions (w : FreeGroup (Fin m)) (i j : n) :
    (fun A : Fin m → G => (((FreeGroup.lift A w : G) : GL n ℂ) : Matrix n n ℂ) i j) ∈
      powerRegularFunctions G m := by
  induction w using FreeGroup.induction_on generalizing i j with
  | C1 =>
    have h : (fun A : Fin m → G => (((FreeGroup.lift A 1 : G) : GL n ℂ) : Matrix n n ℂ) i j) =
        fun _ => (1 : Matrix n n ℂ) i j := by
      funext A
      simp
    rw [h]
    exact Subalgebra.algebraMap_mem _ ((1 : Matrix n n ℂ) i j)
  | of l =>
    refine Algebra.subset_adjoin ⟨l, fun g => (g : Matrix n n ℂ) i j,
      entry_mem_regularFunctions n ℂ i j, ?_⟩
    funext A
    simp
  | inv_of l _ =>
    refine Algebra.subset_adjoin ⟨l, fun g => ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) i j,
      inv_entry_mem_regularFunctions n ℂ i j, ?_⟩
    funext A
    simp
  | mul x y hx hy =>
    have h : (fun A : Fin m → G =>
        (((FreeGroup.lift A (x * y) : G) : GL n ℂ) : Matrix n n ℂ) i j) =
        ∑ l, (fun A : Fin m → G => (((FreeGroup.lift A x : G) : GL n ℂ) : Matrix n n ℂ) i l) *
          fun A : Fin m → G => (((FreeGroup.lift A y : G) : GL n ℂ) : Matrix n n ℂ) l j := by
      funext A
      simp [Matrix.mul_apply]
    rw [h]
    exact sum_mem fun l _ => mul_mem (hx i l) (hy l j)

/-- When the `γₗ` generate `Γ`, a point of the representation variety is determined by the tuple
of its values at the `γₗ`. -/
theorem tuple_injective (γ : Fin m → Γ) (hγ : Subgroup.closure (Set.range γ) = ⊤) :
    Function.Injective (tuple hG γ) := fun ρ ρ' h =>
  MonoidHom.eq_of_eqOn_dense hγ (by
    rintro _ ⟨l, rfl⟩
    exact congrFun h l)

/-- When the `γₗ` generate `Γ`, the tuples of the points of the representation variety are the
tuples of elements of `G` for which every relation between the `γₗ` holds: these are the
equations that the relations of `Γ` impose. -/
theorem range_tuple (γ : Fin m → Γ) (hγ : Subgroup.closure (Set.range γ) = ⊤) :
    Set.range (tuple hG γ) =
      {A | ∀ w : FreeGroup (Fin m), FreeGroup.lift γ w = 1 → FreeGroup.lift A w = 1} := by
  change Set.range (fun (ρ : Γ →* G) (l : Fin m) => ρ (γ l)) = _
  ext A
  constructor
  · rintro ⟨ρ, rfl⟩ w hw
    rw [lift_comp, hw, map_one]
  · intro h
    have hs : Function.Surjective (FreeGroup.lift γ) := by
      rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hγ]
    refine ⟨(FreeGroup.lift γ).liftOfSurjective hs ⟨FreeGroup.lift A, fun w hw => h w hw⟩,
      funext fun l => ?_⟩
    have h1 := MonoidHom.liftOfRightInverse_comp_apply (FreeGroup.lift γ) _
      (Function.surjInv_eq hs) ⟨FreeGroup.lift A, fun w hw => h w hw⟩ (FreeGroup.of l)
    simpa using h1

/-- When the `γₗ` generate `Γ`, the set of the tuples of the points of the representation
variety is Zariski closed in the product of `m` copies of `G`: it is the set of common zeros of
the regular functions `A ↦ w(A)ᵢⱼ - δᵢⱼ`, for the relations `w` between the `γₗ`. -/
theorem isClosed_range_tuple (γ : Fin m → Γ) (hγ : Subgroup.closure (Set.range γ) = ⊤) :
    IsClosed[AlgebraicSet.zariskiTopology (powerRegularFunctions G m)]
      (Set.range (tuple hG γ)) := by
  rw [AlgebraicSet.isClosed_iff, range_tuple hG γ hγ]
  refine ⟨{a | ∃ (w : FreeGroup (Fin m)) (i j : n), FreeGroup.lift γ w = 1 ∧
    (a : (Fin m → G) → ℂ) = fun A =>
      (((FreeGroup.lift A w : G) : GL n ℂ) : Matrix n n ℂ) i j - (1 : Matrix n n ℂ) i j}, ?_⟩
  ext A
  constructor
  · rintro hA a ⟨w, i, j, hw, ha⟩
    rw [ha]
    change (((FreeGroup.lift A w : G) : GL n ℂ) : Matrix n n ℂ) i j - (1 : Matrix n n ℂ) i j = 0
    rw [hA w hw]
    simp
  · intro hA w hw
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    have h1 := hA ⟨_, sub_mem (word_mem_powerRegularFunctions w i j)
      (Subalgebra.algebraMap_mem _ ((1 : Matrix n n ℂ) i j))⟩ ⟨w, i, j, hw, rfl⟩
    exact sub_eq_zero.1 h1

/-- When the `γₗ` generate `Γ`, the representation variety carries the structure induced by the
product of `m` copies of `G`: its regular functions are the composites of the tuple map with
the regular functions on the product. -/
theorem mem_regularFunctions_iff_tuple (γ : Fin m → Γ)
    (hγ : Subgroup.closure (Set.range γ) = ⊤) (f : (Γ →* G) → ℂ) :
    f ∈ (representationVariety Γ G hG).regularFunctions ↔
      ∃ g ∈ powerRegularFunctions G m, f = fun ρ => g (tuple hG γ ρ) := by
  constructor
  · intro hf
    change f ∈ Algebra.adjoin ℂ _ at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨γ₀, i, j, rfl⟩ := hf
      have hs : Function.Surjective (FreeGroup.lift γ) := by
        rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hγ]
      obtain ⟨w, rfl⟩ := hs γ₀
      refine ⟨_, word_mem_powerRegularFunctions w i j, funext fun ρ => ?_⟩
      change _ = (((FreeGroup.lift (fun l => ρ (γ l)) w : G) : GL n ℂ) : Matrix n n ℂ) i j
      rw [lift_comp]
      rfl
    | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, ha, rfl⟩ := hf
      obtain ⟨b, hb, rfl⟩ := hg
      exact ⟨a + b, add_mem ha hb, rfl⟩
    | mul f g _ _ hf hg =>
      obtain ⟨a, ha, rfl⟩ := hf
      obtain ⟨b, hb, rfl⟩ := hg
      exact ⟨a * b, mul_mem ha hb, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    induction hg using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨l, h, hh, rfl⟩ := hg
      exact comp_apply_mem hG (γ l) hh
    | algebraMap c => exact (coordinateRing Γ G).algebraMap_mem c
    | add f g _ _ hf hg => exact add_mem hf hg
    | mul f g _ _ hf hg => exact mul_mem hf hg

/-- For the free group on `m` generators, the representation variety is the product of `m`
copies of `G`: every tuple of elements of `G` is the tuple of exactly one point. -/
theorem tuple_bijective_freeGroup :
    Function.Bijective
      (tuple (Γ := FreeGroup (Fin m)) hG fun l => FreeGroup.of l) :=
  ⟨tuple_injective hG _ (FreeGroup.closure_range_of (Fin m)),
    fun A => ⟨FreeGroup.lift A, funext fun l => by simp [tuple]⟩⟩

/-- The regular functions on the product of one copy of `G` are the restrictions to `G` of the
regular functions on `GL n ℂ`. -/
theorem exists_eq_comp_apply_zero {g : (Fin 1 → G) → ℂ} (hg : g ∈ powerRegularFunctions G 1) :
    ∃ h ∈ LinearAlgebraicGroup.regularFunctions n ℂ, g = fun A => h (A 0) := by
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨l, h, hh, rfl⟩ := hg
    exact ⟨h, hh, by rw [Subsingleton.elim l 0]⟩
  | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha, rfl⟩ := hf
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨a + b, add_mem ha hb, rfl⟩
  | mul f g _ _ hf hg =>
    obtain ⟨a, ha, rfl⟩ := hf
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨a * b, mul_mem ha hb, rfl⟩

/-- A function that is not regular: on the representation variety of the infinite cyclic group in
`GL 1 ℂ`, the complex conjugate of the matrix coefficient at the generator. -/
theorem conj_coeff_notMem :
    (fun ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ)) => starRingEnd ℂ
        (((ρ (Multiplicative.ofAdd 1) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0)) ∉
      (representationVariety (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ))
        isReductive_top.1).regularFunctions := by
  intro hf
  have hγ : Subgroup.closure (Set.range fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) = ⊤ := by
    rw [Set.range_const, ← Subgroup.zpowers_eq_closure, eq_top_iff]
    intro x _
    exact ⟨Multiplicative.toAdd x, by simp [← ofAdd_zsmul]⟩
  obtain ⟨g, hg, hfg⟩ := (mem_regularFunctions_iff_tuple _ _ hγ _).1 hf
  obtain ⟨h, hh, rfl⟩ := exists_eq_comp_apply_zero hg
  refine conj_entry_notMem_regularFunctions ?_
  have h1 : (fun a : GL (Fin 1) ℂ => starRingEnd ℂ ((a : Matrix (Fin 1) (Fin 1) ℂ) 0 0)) = h := by
    funext a
    have h2 := congrFun hfg (zpowersHom (⊤ : Subgroup (GL (Fin 1) ℂ)) ⟨a, Subgroup.mem_top a⟩)
    simpa [tuple] using h2
  rw [h1]
  exact hh

end Generators

/-! ### Examples and values -/

section Values

variable {Γ : Type*} [Group Γ] [Group.FG Γ] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (GL n ℂ)}
  (hG : IsClosed[LinearAlgebraicGroup.zariskiTopology n ℂ] (G : Set (GL n ℂ)))

/-- The value at an element `γ` of `Γ` of a point of the representation variety. -/
def evalAt (γ : Γ) : (representationVariety Γ G hG).Point → G :=
  fun (ρ : Γ →* G) => ρ γ

/-- Value: the representation variety of the infinite cyclic group is `G`: sending a point to
its value at the generator is a bijection onto `G`. -/
theorem evalAt_bijective_int :
    Function.Bijective (evalAt (Γ := Multiplicative ℤ) hG (Multiplicative.ofAdd 1)) :=
  (zpowersHom G).symm.bijective

/-- The special linear group `SL₂(ℂ)`, as the subgroup of the matrices of determinant one in
`GL 2 ℂ`. -/
abbrev SL₂ : Subgroup (GL (Fin 2) ℂ) :=
  (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℂ →* ℂˣ).ker

/-- The source's example: the points of the representation variety of `ℤ²` in `SL₂(ℂ)`, in the
eight coordinates given by the entries of the matrices of the two generators,

`ρ(1, 0) = !![x₁, x₂; x₃, x₄]`, `ρ(0, 1) = !![x₅, x₆; x₇, x₈]`,

are the solutions of the five equations `x₁x₄ - x₂x₃ - 1 = x₅x₈ - x₆x₇ - 1 = x₂x₇ - x₃x₆ = 0` and
`-x₂x₅ + x₁x₆ - x₄x₆ + x₂x₈ = x₃x₅ - x₁x₇ + x₄x₇ - x₃x₈ = 0`. -/
theorem exists_point_int_prod_int_iff (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : ℂ) :
    (∃ ρ : (representationVariety (Multiplicative ℤ × Multiplicative ℤ) SL₂
        isReductive_ker_det.1).Point,
      ((evalAt _ (Multiplicative.ofAdd 1, 1) ρ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          !![x₁, x₂; x₃, x₄] ∧
        ((evalAt _ (1, Multiplicative.ofAdd 1) ρ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          !![x₅, x₆; x₇, x₈]) ↔
      x₁ * x₄ - x₂ * x₃ - 1 = 0 ∧ x₅ * x₈ - x₆ * x₇ - 1 = 0 ∧ x₂ * x₇ - x₃ * x₆ = 0 ∧
        -(x₂ * x₅) + x₁ * x₆ - x₄ * x₆ + x₂ * x₈ = 0 ∧
        x₃ * x₅ - x₁ * x₇ + x₄ * x₇ - x₃ * x₈ = 0 := by
  constructor
  · rintro ⟨ρ, hA, hB⟩
    change Multiplicative ℤ × Multiplicative ℤ →* SL₂ at ρ
    change ((ρ (Multiplicative.ofAdd 1, 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _ at hA
    change ((ρ (1, Multiplicative.ofAdd 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _ at hB
    have hdA : ((ρ (Multiplicative.ofAdd 1, 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det
        = 1 := congrArg Units.val (MonoidHom.mem_ker.1 (ρ (Multiplicative.ofAdd 1, 1)).2)
    have hdB : ((ρ (1, Multiplicative.ofAdd 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det
        = 1 := congrArg Units.val (MonoidHom.mem_ker.1 (ρ (1, Multiplicative.ofAdd 1)).2)
    have hc : ((ρ (Multiplicative.ofAdd 1, 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((ρ (1, Multiplicative.ofAdd 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((ρ (1, Multiplicative.ofAdd 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((ρ (Multiplicative.ofAdd 1, 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, ← map_mul, ← Units.val_mul, ← Subgroup.coe_mul,
        ← map_mul]
      simp
    rw [hA] at hdA hc
    rw [hB] at hdB hc
    rw [Matrix.det_fin_two_of] at hdA hdB
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at hc
    have h12 := congrFun (congrFun hc 0) 1
    have h21 := congrFun (congrFun hc 1) 0
    have h11 := congrFun (congrFun hc 0) 0
    simp at h11 h12 h21
    refine ⟨by linear_combination hdA, by linear_combination hdB, by linear_combination h11,
      by linear_combination h12, by linear_combination h21⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    let A : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![x₁, x₂; x₃, x₄], by rw [Matrix.det_fin_two_of]; linear_combination h1⟩
    let B : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![x₅, x₆; x₇, x₈], by rw [Matrix.det_fin_two_of]; linear_combination h2⟩
    have hmem : ∀ C : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        Matrix.SpecialLinearGroup.toGL C ∈ SL₂ := fun C =>
      MonoidHom.mem_ker.2 (Units.ext C.det_coe)
    have hcomm : Commute (⟨_, hmem A⟩ : SL₂) ⟨_, hmem B⟩ := by
      refine Subtype.ext (Units.ext ?_)
      change !![x₁, x₂; x₃, x₄] * !![x₅, x₆; x₇, x₈] = !![x₅, x₆; x₇, x₈] * !![x₁, x₂; x₃, x₄]
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination h3
      · linear_combination h4
      · linear_combination h5
      · linear_combination -h3
    have hcomm' : ∀ a b : Multiplicative ℤ, Commute (zpowersHom SL₂ ⟨_, hmem A⟩ a)
        (zpowersHom SL₂ ⟨_, hmem B⟩ b) := fun a b => hcomm.zpow_zpow _ _
    refine ⟨MonoidHom.noncommCoprod (zpowersHom SL₂ ⟨_, hmem A⟩) (zpowersHom SL₂ ⟨_, hmem B⟩)
      hcomm', ?_, ?_⟩
    · change (((MonoidHom.noncommCoprod (zpowersHom SL₂ ⟨_, hmem A⟩)
        (zpowersHom SL₂ ⟨_, hmem B⟩) hcomm')
        (Multiplicative.ofAdd 1, 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
      simp [A]
      rfl
    · change (((MonoidHom.noncommCoprod (zpowersHom SL₂ ⟨_, hmem A⟩)
        (zpowersHom SL₂ ⟨_, hmem B⟩) hcomm')
        (1, Multiplicative.ofAdd 1) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
      simp [B]
      rfl

/-- Something that is not a point: no homomorphism from `ℤ²` to `SL₂(ℂ)` sends the two generators
to the matrices `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]`, which do not commute. -/
theorem not_exists_point_int_prod_int :
    ¬ ∃ ρ : (representationVariety (Multiplicative ℤ × Multiplicative ℤ) SL₂
        isReductive_ker_det.1).Point,
      ((evalAt _ (Multiplicative.ofAdd 1, 1) ρ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          !![1, 1; 0, 1] ∧
        ((evalAt _ (1, Multiplicative.ofAdd 1) ρ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          !![1, 0; 1, 1] := by
  rw [exists_point_int_prod_int_iff]
  norm_num

/-- Value: the trivial subgroup of `GL 1 ℂ` is Zariski closed, and the representation variety of
the group `ℤˣ` with two elements in it has exactly one point. -/
theorem exists_card_point_int_units_bot :
    ∃ h, Nat.card (representationVariety ℤˣ (⊥ : Subgroup (GL (Fin 1) ℂ)) h).Point = 1 :=
  ⟨isReductive_bot.1, Nat.card_eq_one_iff_unique.2 ⟨⟨fun (_ _ : ℤˣ →* _) =>
    MonoidHom.ext fun _ => Subsingleton.elim _ _⟩, ⟨(1 : ℤˣ →* _)⟩⟩⟩

/-- Value: the group of the upper triangular unipotent matrices of `GL 2 ℂ`, an affine algebraic
group that is not reductive, has a representation variety, and that of the group `ℤˣ` with two
elements in it has exactly one point: the unipotent group has no element of order two. -/
theorem exists_card_point_int_units_upperUnipotentSubgroup :
    ∃ h, Nat.card (representationVariety ℤˣ AlgebraicSet.upperUnipotentSubgroup h).Point = 1 := by
  have key : ∀ ρ : ℤˣ →* AlgebraicSet.upperUnipotentSubgroup, ρ = 1 := by
    intro ρ
    refine MonoidHom.ext fun x => Subtype.ext ?_
    obtain ⟨a, ha⟩ := (AlgebraicSet.mem_setOf_upperUnipotent_iff _).1 (ρ x).2
    have h2 : (ρ x : GL (Fin 2) ℂ) * (ρ x : GL (Fin 2) ℂ) = 1 := by
      rw [← Subgroup.coe_mul, ← map_mul, Int.units_mul_self, map_one, Subgroup.coe_one]
    rw [ha, AlgebraicSet.upperUnipotent_mul, ← AlgebraicSet.upperUnipotent_zero] at h2
    have h3 := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h2
    simp [AlgebraicSet.upperUnipotent] at h3
    rw [ha, h3]
    simp [AlgebraicSet.upperUnipotent_zero]
  exact ⟨AlgebraicSet.isClosed_zariskiTopology_setOf_upperUnipotent _
      (entry_mem_regularFunctions (Fin 2) ℂ),
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun ρ ρ' => (key ρ).trans (key ρ').symm⟩,
      ⟨(1 : ℤˣ →* AlgebraicSet.upperUnipotentSubgroup)⟩⟩⟩

/-- Value: the representation variety of the group `ℤˣ` with two elements in `GL 1 ℂ` has
exactly two points: the element `-1` is sent to the matrix `1` or to the matrix `-1`. -/
theorem card_point_int_units_top :
    Nat.card (representationVariety ℤˣ (⊤ : Subgroup (GL (Fin 1) ℂ))
      isReductive_top.1).Point = 2 := by
  rw [Nat.card_eq_two_iff]
  let σ : ℤˣ →* (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
    (Units.map (Int.castRingHom (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom).codRestrict ⊤
      fun _ => Subgroup.mem_top _
  have hσ : ((σ (-1) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = -1 := by
    simp [σ]
  refine ⟨(1 : ℤˣ →* (⊤ : Subgroup (GL (Fin 1) ℂ))), σ, fun h => ?_, ?_⟩
  · rw [← h] at hσ
    norm_num at hσ
  · refine Set.eq_univ_of_forall fun (ρ : ℤˣ →* (⊤ : Subgroup (GL (Fin 1) ℂ))) => ?_
    have key : ∀ τ : ℤˣ →* (⊤ : Subgroup (GL (Fin 1) ℂ)),
        ((ρ (-1) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
          ((τ (-1) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 → ρ = τ := by
      intro τ h
      refine MonoidHom.ext fun x => ?_
      rcases Int.units_eq_one_or x with rfl | rfl
      · rw [map_one, map_one]
      · refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        exact h
    have hsq : ((ρ (-1) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
        ((ρ (-1) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := by
      have h1 : (ρ (-1) : GL (Fin 1) ℂ) * (ρ (-1) : GL (Fin 1) ℂ) = 1 := by
        rw [← Subgroup.coe_mul, ← map_mul]
        simp
      have h2 := congrArg (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h1
      simpa [Matrix.mul_apply] using h2
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · exact Or.inl (key 1 (by rw [h]; simp))
    · exact Or.inr (key σ (by rw [h, hσ]))

end Values

end Group.representationVariety.Sanity
