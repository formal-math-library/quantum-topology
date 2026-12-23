/-
Tests for the Cartan type of a matrix group.
-/
import Canon.Gauge.CartanType
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.Gauge.SerreRotation
import Canon.Lemmas.Gauge.SerreSemisimple
import Canon.Lemmas.Gauge.SerreTypeB
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# Tests for `Gauge.HasCartanType`

* `SU(2)` has Cartan type `A₁`, and `SU(3)` has Cartan type `A₂` (rank two, where the relations
  of Serre `[E₁, [E₁, E₂]] = 0` are used); the Lie algebras of types `A₁` and `A₂` have
  dimensions three and eight, so `SU(3)` does not have type `A₁`, and `U(3)` does not have
  type `A₂`.
* A group of Cartan type `A₁` has a Lie algebra of matrices of trace zero, so no unitary group
  `U(n)` has type `A₁`.
* The trivial group does not have type `A₁`.
* The compact symplectic group `Sp(3)` has type `C₃` and not type `B₃`, and no group of `6 × 6`
  matrices has type `B₃`: this fixes the convention `A i j = α_j (H i)` against its transpose.
* The rotation group `SO(3)`, which is not simply connected, has the type `A₁` of its cover.
* A group of Cartan type `A` has the dimension of the Lie algebra of `A`; no group of `2 × 2`
  matrices has type `A₂`, so the type of `SU(2)` is not `A₂`.
* For a group of unitary matrices the complex span of the Lie algebra is its complexification:
  the real dimension of the Lie algebra is the complex dimension of the Lie algebra of `A`, and to
  have type `A` is to have a Lie algebra `L` with `ℂ ⊗ L` isomorphic to the Lie algebra of `A`.
* A group of unitary matrices with a type is semisimple, whatever the integer matrix `A` is: its
  Lie algebra has no centre and that of `A` has no radical.  So the zero matrix, which presents the
  algebra of Heisenberg, is the type of no such group, and `U(n)` has no type.
-/

namespace Gauge.CartanTypeSanity

open CartanMatrix Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `SU(2)` has Cartan type `A₁`. -/
theorem hasCartanType_specialUnitaryGroup_two :
    HasCartanType (specialUnitaryGroup (Fin 2) ℂ) (CartanMatrix.A 1) :=
  exists_serre_iso_sl2

/-- The Lie algebra of a group of Cartan type `A₁` consists of matrices of trace zero. -/
theorem trace_eq_zero_of_hasCartanType {G : Submonoid (Matrix n n ℂ)}
    (h : HasCartanType G (CartanMatrix.A 1)) {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) :
    X.trace = 0 := by
  obtain ⟨φ, hφ, -, hrange⟩ := h
  have hmem : X ∈ (LinearMap.range φ : Set (Matrix n n ℂ)) := by
    rw [hrange]
    exact Submodule.subset_span hX
  obtain ⟨x, rfl⟩ := hmem
  exact trace_eq_zero_of_serre_lift_A1 φ hφ x

/-- No unitary group `U(n)`, `n ≥ 1`, has Cartan type `A₁`: its Lie algebra contains the
scalar matrix `i`, whose trace is not zero. -/
theorem not_hasCartanType_unitaryGroup [Nonempty n] :
    ¬ HasCartanType (unitaryGroup n ℂ) (CartanMatrix.A 1) := by
  intro h
  have hmem : (Complex.I • (1 : Matrix n n ℂ)) ∈ lieAlgebra (unitaryGroup n ℂ) := by
    rw [mem_lieAlgebra_unitaryGroup_iff]
    simp
  have htr := trace_eq_zero_of_hasCartanType h hmem
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  rcases mul_eq_zero.mp htr with h0 | h0
  · exact Complex.I_ne_zero h0
  · exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp h0)

/-- The circle group `U(1)` does not have Cartan type `A₁`. -/
theorem not_hasCartanType_unitaryGroup_one :
    ¬ HasCartanType (unitaryGroup (Fin 1) ℂ) (CartanMatrix.A 1) :=
  not_hasCartanType_unitaryGroup

/-- The group `U(2)`, which contains `SU(2)`, does not have Cartan type `A₁`. -/
theorem not_hasCartanType_unitaryGroup_two :
    ¬ HasCartanType (unitaryGroup (Fin 2) ℂ) (CartanMatrix.A 1) :=
  not_hasCartanType_unitaryGroup

/-- The trivial group does not have Cartan type `A₁`: its Lie algebra is zero, while the Lie
algebra with Cartan matrix of type `A₁` is not. -/
theorem not_hasCartanType_bot :
    ¬ HasCartanType (⊥ : Submonoid (Matrix n n ℂ)) (CartanMatrix.A 1) := by
  rintro ⟨φ, -, hinj, hrange⟩
  have hmem : φ (serreH (CartanMatrix.A 1) 0) ∈ (LinearMap.range φ : Set (Matrix n n ℂ)) :=
    ⟨_, rfl⟩
  rw [hrange, lieAlgebra_bot, Submodule.span_singleton_eq_bot.mpr rfl] at hmem
  have h0 : φ (serreH (CartanMatrix.A 1) 0) = φ 0 := by
    rw [map_zero]
    exact hmem
  exact serreH_A1_ne_zero (hinj h0)

/-- The trivial subgroup of `SU(2)` does not have Cartan type `A₁`. -/
theorem not_hasCartanType_bot_two :
    ¬ HasCartanType (⊥ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) (CartanMatrix.A 1) :=
  not_hasCartanType_bot

/-- The dimension of a group of Cartan type `A` is the dimension of the Lie algebra with Cartan
matrix `A`: the complexified Lie algebra of the group and the Lie algebra of `A` have the same
dimension. -/
theorem finrank_eq_of_hasCartanType {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℤ}
    {G : Submonoid (Matrix n n ℂ)} (h : HasCartanType G A) :
    Module.finrank ℂ (Matrix.ToLieAlgebra ℂ A) =
      Module.finrank ℂ (Submodule.span ℂ (lieAlgebra G)) := by
  obtain ⟨φ, -, hinj, hrange⟩ := h
  have hr : LinearMap.range φ = Submodule.span ℂ (lieAlgebra G) := SetLike.coe_injective hrange
  rw [← hr, LinearMap.finrank_range_of_inj hinj]

/-- For a group `G` of unitary matrices of Cartan type `A`, the complex span of the Lie algebra
of `G` is its complexification: the real dimension of the Lie algebra of `G` is the complex
dimension of the Lie algebra with Cartan matrix `A`. -/
theorem finrank_span_real_lieAlgebra_of_hasCartanType {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {G : Submonoid (Matrix n n ℂ)} (hG : G ≤ unitaryGroup n ℂ)
    (h : HasCartanType G A) :
    Module.finrank ℝ (Submodule.span ℝ (lieAlgebra G)) =
      Module.finrank ℂ (Matrix.ToLieAlgebra ℂ A) := by
  rw [finrank_eq_of_hasCartanType h]
  exact finrank_span_real_eq_finrank_span_complex fun X hX =>
    conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => hG (hX t)

/-- No group of `2 × 2` matrices has Cartan type `A₂`: the Lie algebra with Cartan matrix of
type `A₂` contains five linearly independent elements, and the space of `2 × 2` matrices has
dimension four. -/
theorem not_hasCartanType_A_two (G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) :
    ¬ HasCartanType G (CartanMatrix.A 2) := by
  rintro ⟨φ, -, hinj, -⟩
  exact not_injective_of_serre_A2 φ hinj

/-- The Cartan type of `SU(2)` is `A₁` and not `A₂`. -/
theorem not_hasCartanType_specialUnitaryGroup_two_A_two :
    ¬ HasCartanType (specialUnitaryGroup (Fin 2) ℂ) (CartanMatrix.A 2) :=
  not_hasCartanType_A_two _

/-! ### Rank two -/

/-- `SU(3)` has Cartan type `A₂`: the eight-dimensional Lie algebra presented by the relations
of Chevalley and Serre for the Cartan matrix `(2, -1; -1, 2)` maps isomorphically onto the
complex `3 × 3` matrices of trace zero. -/
theorem hasCartanType_specialUnitaryGroup_three :
    HasCartanType (specialUnitaryGroup (Fin 3) ℂ) (CartanMatrix.A 2) :=
  exists_serre_iso_sl3

/-- If `SU(n)` has Cartan type `A`, then the Lie algebra with Cartan matrix `A` has dimension
`n² - 1`. -/
theorem finrank_add_one_of_hasCartanType_specialUnitaryGroup [Nonempty n] {ι : Type*}
    [DecidableEq ι] {A : Matrix ι ι ℤ} (h : HasCartanType (specialUnitaryGroup n ℂ) A) :
    Module.finrank ℂ (Matrix.ToLieAlgebra ℂ A) + 1 = Fintype.card n * Fintype.card n := by
  rw [finrank_eq_of_hasCartanType h]
  exact finrank_span_lieAlgebra_specialUnitaryGroup n

/-- The Lie algebra with Cartan matrix of type `A₂` has dimension eight. -/
theorem finrank_toLieAlgebra_A_two :
    Module.finrank ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2)) = 8 := by
  have h := finrank_add_one_of_hasCartanType_specialUnitaryGroup
    hasCartanType_specialUnitaryGroup_three
  simp only [Fintype.card_fin] at h
  omega

/-- The Lie algebra with Cartan matrix of type `A₁` has dimension three. -/
theorem finrank_toLieAlgebra_A_one :
    Module.finrank ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1)) = 3 := by
  have h := finrank_add_one_of_hasCartanType_specialUnitaryGroup
    hasCartanType_specialUnitaryGroup_two
  simp only [Fintype.card_fin] at h
  omega

/-- The Cartan type of `SU(3)` is `A₂` and not `A₁`. -/
theorem not_hasCartanType_specialUnitaryGroup_three_A_one :
    ¬ HasCartanType (specialUnitaryGroup (Fin 3) ℂ) (CartanMatrix.A 1) := by
  intro h
  have h1 := finrank_add_one_of_hasCartanType_specialUnitaryGroup h
  rw [finrank_toLieAlgebra_A_one] at h1
  simp at h1

/-- The unitary group `U(3)` does not have Cartan type `A₂`: its complexified Lie algebra, the
space of all `3 × 3` matrices, has dimension nine. -/
theorem not_hasCartanType_unitaryGroup_three :
    ¬ HasCartanType (unitaryGroup (Fin 3) ℂ) (CartanMatrix.A 2) := by
  intro h
  have h1 := finrank_eq_of_hasCartanType h
  rw [finrank_toLieAlgebra_A_two] at h1
  have htop : Submodule.span ℂ (lieAlgebra (unitaryGroup (Fin 3) ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro M _
    have h2 : M - Mᴴ ∈ lieAlgebra (unitaryGroup (Fin 3) ℂ) := by
      rw [mem_lieAlgebra_unitaryGroup_iff, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, neg_sub]
    have h3 : Complex.I • (M + Mᴴ) ∈ lieAlgebra (unitaryGroup (Fin 3) ℂ) := by
      rw [mem_lieAlgebra_unitaryGroup_iff, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose]
      simp
    have hM : M = (1 / 2 : ℂ) • (M - Mᴴ) + (-Complex.I / 2) • (Complex.I • (M + Mᴴ)) := by
      rw [smul_smul, show -Complex.I / 2 * Complex.I = (1 / 2 : ℂ) by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add]
      rw [sub_add_add_cancel, ← two_smul ℂ M, smul_smul]
      norm_num
    rw [hM]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h2))
      (Submodule.smul_mem _ _ (Submodule.subset_span h3))
  rw [htop, finrank_top, Module.finrank_matrix] at h1
  simp at h1

/-! ### Roots of two lengths

The matrices are written with entries `α_j (H i)`, the last root being long for `C₃` and short for
`B₃`; Bourbaki's tables, and Mathlib's `CartanMatrix.B` and `CartanMatrix.C` after them, list the
transposes. -/

/-- The matrix `α_j (H i)` of type `C₃` is the transpose of Bourbaki's one. -/
theorem typeC3_eq_transpose :
    !![2, -1, 0; -1, 2, -2; 0, -1, 2] = (CartanMatrix.C 3).transpose := by
  decide +kernel

/-- The compact symplectic group `Sp(3) = Sp(6, ℂ) ∩ U(6)` has Cartan type `C₃`. -/
theorem hasCartanType_compactSymplectic_three :
    HasCartanType (symplecticGroup (Fin 3) ℂ ⊓ unitaryGroup (Fin 3 ⊕ Fin 3) ℂ)
      (!![2, -1, 0; -1, 2, -2; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ) :=
  exists_serre_iso_sp6

/-- No group of matrices of size six or less has Cartan type `B₃`: the smallest faithful
representation of that Lie algebra is the one by `so(7)`. -/
theorem not_hasCartanType_B_three (G : Submonoid (Matrix n n ℂ)) (hn : Fintype.card n ≤ 6) :
    ¬ HasCartanType G (!![2, -1, 0; -1, 2, -1; 0, -2, 2] : Matrix (Fin 3) (Fin 3) ℤ) := by
  rintro ⟨φ, hφ, hinj, -⟩
  exact not_injective_of_serre_typeB3 hn φ hφ hinj

/-- The Cartan type of `Sp(3)` is `C₃` and not the transposed type `B₃`, although both Lie
algebras have rank three and dimension twenty-one. -/
theorem not_hasCartanType_compactSymplectic_three_B_three :
    ¬ HasCartanType (symplecticGroup (Fin 3) ℂ ⊓ unitaryGroup (Fin 3 ⊕ Fin 3) ℂ)
      (!![2, -1, 0; -1, 2, -1; 0, -2, 2] : Matrix (Fin 3) (Fin 3) ℤ) :=
  not_hasCartanType_B_three _ (by simp)

/-- The real dimension of the Lie algebra of `Sp(3)` is twenty-one. -/
theorem finrank_lieAlgebra_compactSymplectic_three :
    Module.finrank ℝ (Submodule.span ℝ
      (lieAlgebra (symplecticGroup (Fin 3) ℂ ⊓ unitaryGroup (Fin 3 ⊕ Fin 3) ℂ))) = 21 := by
  rw [finrank_span_real_lieAlgebra_of_hasCartanType inf_le_right
    hasCartanType_compactSymplectic_three]
  exact finrank_toLieAlgebra_typeC3

/-! ### A group that is not simply connected -/

/-- The rotation group `SO(3)` has Cartan type `A₁`, as its double cover `SU(2)` does. -/
theorem hasCartanType_specialOrthogonalGroup_three :
    HasCartanType ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      (CartanMatrix.A 1) :=
  exists_serre_iso_so3

/-! ### The complexified Lie algebra as a tensor product -/

section Complexification

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of a closed group of matrices is a real Lie subalgebra of the algebra of
matrices. -/
theorem exists_lieSubalgebra_eq_lieAlgebra {G : Submonoid (Matrix n n ℂ)}
    (hG : IsClosed (G : Set (Matrix n n ℂ))) :
    ∃ L : LieSubalgebra ℝ (Matrix n n ℂ), (L : Set (Matrix n n ℂ)) = lieAlgebra G := by
  obtain ⟨p, hp⟩ := exists_submodule_lieAlgebra hG
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℝ _
  exact ⟨{ p with
    lie_mem' := fun {X Y} hX hY => (hp _).2
      (JonesRep.lieSet_bracket_mem hG (fun _ ha _ hb => mul_mem ha hb) ((hp X).1 hX)
        ((hp Y).1 hY)) }, Set.ext hp⟩

/-- A Lie algebra of skew-Hermitian matrices has its complex span for complexification. -/
theorem exists_baseChange_iso_span (L : LieSubalgebra ℝ (Matrix n n ℂ)) (hL : ∀ X ∈ L, Xᴴ = -X) :
    ∃ ψ : ℂ ⊗[ℝ] L →ₗ[ℂ] Matrix n n ℂ, (∀ x y, ψ ⁅x, y⁆ = ψ x * ψ y - ψ y * ψ x) ∧
      Function.Injective ψ ∧
        LinearMap.range ψ = Submodule.span ℂ (L : Set (Matrix n n ℂ)) := by
  let ψ : ℂ ⊗[ℝ] L →ₗ[ℂ] Matrix n n ℂ := L.toSubmodule.subtype.liftBaseChange ℂ
  have hr : LinearMap.range ψ = Submodule.span ℂ (L : Set (Matrix n n ℂ)) := by
    rw [LinearMap.range_liftBaseChange]
    congr 1
    ext X
    simp
  refine ⟨ψ, fun x y => ?_, ?_, hr⟩
  · induction x with
    | zero => simp
    | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_mul, mul_add]; abel
    | tmul a X =>
      induction y with
      | zero =>
        have h0 : ⁅a ⊗ₜ[ℝ] X, (0 : ℂ ⊗[ℝ] L)⁆ = 0 :=
          lie_zero (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L) _
        simp [h0]
      | add y y' hy hy' =>
        have h0 : ⁅a ⊗ₜ[ℝ] X, y + y'⁆ = ⁅a ⊗ₜ[ℝ] X, y⁆ + ⁅a ⊗ₜ[ℝ] X, y'⁆ :=
          lie_add (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L) _ _ _
        rw [h0, map_add, hy, hy', map_add, add_mul, mul_add]
        abel
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul]
        simp only [ψ, LinearMap.liftBaseChange_tmul]
        simp [LieRing.of_associative_ring_bracket, smul_sub, smul_smul, mul_comm]
  · have hd : Module.finrank ℂ (ℂ ⊗[ℝ] L) = Module.finrank ℂ (LinearMap.range ψ) := by
      rw [hr, ← finrank_span_real_eq_finrank_span_complex hL, Module.finrank_baseChange]
      change _ = Module.finrank ℝ (Submodule.span ℝ (L.toSubmodule : Set (Matrix n n ℂ)))
      rw [Submodule.span_eq]
      rfl
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2
      ψ.surjective_rangeRestrict
    exact fun x y h => hi (Subtype.ext h)

/-- For a group of unitary matrices with the real Lie algebra `L`, to have Cartan type `A` is to
have a complexified Lie algebra `ℂ ⊗ L` isomorphic to the complex Lie algebra of `A`. -/
theorem hasCartanType_iff_nonempty_lieEquiv {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℤ}
    {G : Submonoid (Matrix n n ℂ)} (hG : G ≤ unitaryGroup n ℂ) {L : LieSubalgebra ℝ (Matrix n n ℂ)}
    (hL : (L : Set (Matrix n n ℂ)) = lieAlgebra G) :
    HasCartanType G A ↔ Nonempty (Matrix.ToLieAlgebra ℂ A ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) := by
  obtain ⟨ψ, hψ, hinj, hrange⟩ := exists_baseChange_iso_span L fun X hX =>
    conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => hG ((hL.le hX) t)
  rw [hL] at hrange
  constructor
  · rintro ⟨φ, hφ, hφi, hφr⟩
    have hr : LinearMap.range φ = LinearMap.range ψ := by
      rw [hrange, SetLike.coe_injective hφr]
    let e : Matrix.ToLieAlgebra ℂ A ≃ₗ[ℂ] ℂ ⊗[ℝ] L := LinearEquiv.ofInjective φ hφi ≪≫ₗ
      LinearEquiv.ofEq _ _ hr ≪≫ₗ (LinearEquiv.ofInjective ψ hinj).symm
    have he (x) : ψ (e x) = φ x := by
      have := (LinearEquiv.ofInjective ψ hinj).apply_symm_apply
        (LinearEquiv.ofEq _ _ hr (LinearEquiv.ofInjective φ hφi x))
      exact congrArg Subtype.val this
    exact ⟨{ e with map_lie' := fun {x y} => hinj (by
      change ψ (e ⁅x, y⁆) = ψ ⁅e x, e y⁆
      rw [he, hφ, hψ, he, he]) }⟩
  · rintro ⟨e⟩
    refine ⟨ψ ∘ₗ (e : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ ⊗[ℝ] L), fun x y => ?_,
      hinj.comp e.injective, ?_⟩
    · have h0 : e ⁅x, y⁆ = ⁅e x, e y⁆ := e.map_lie x y
      simp [h0, hψ]
    · rw [← hrange, LinearMap.range_comp_of_range_eq_top]
      exact LinearMap.range_eq_top.2 e.surjective

end Complexification

/-! ### Groups with a Cartan type are semisimple

The definition takes any integer matrix `A`, and the Lie algebra that `A` presents is semisimple
only for some of them. -/

section Semisimple

variable {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℤ} {G : Submonoid (Matrix n n ℂ)}

/-- The image of an isomorphism as in the definition is closed under conjugate transposes, when the
group is unitary. -/
theorem exists_eq_conjTranspose_of_range_eq (hG : G ≤ unitaryGroup n ℂ)
    {φ : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix n n ℂ}
    (hφ : (LinearMap.range φ : Set (Matrix n n ℂ)) = Submodule.span ℂ (lieAlgebra G))
    (x : Matrix.ToLieAlgebra ℂ A) : ∃ y, φ y = (φ x)ᴴ := by
  rw [← LinearMap.mem_range, SetLike.coe_injective hφ]
  have hx : φ x ∈ Submodule.span ℂ (lieAlgebra G) := hφ.le ⟨x, rfl⟩
  generalize φ x = X at hx ⊢
  induction hx using Submodule.span_induction with
  | mem X hX =>
    rw [conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => hG (hX t)]
    exact neg_mem (Submodule.subset_span hX)
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [conjTranspose_add]
    exact add_mem hX hY
  | smul c X _ hX =>
    rw [conjTranspose_smul]
    exact Submodule.smul_mem _ _ hX

/-- A group of unitary matrices has a Cartan type only if it is semisimple, whatever the integer
matrix `A` is. -/
theorem hasTrivialRadical_of_hasCartanType (hG : G ≤ unitaryGroup n ℂ) (h : HasCartanType G A) :
    LieAlgebra.HasTrivialRadical ℂ (Matrix.ToLieAlgebra ℂ A) := by
  obtain ⟨φ, hφ, hinj, hrange⟩ := h
  exact CompactType.hasTrivialRadical hφ hinj (exists_eq_conjTranspose_of_range_eq hG hrange)

/-- A matrix with a column of zeros is not the type of any group of unitary matrices.  The Lie
algebra that it presents has a centre. -/
theorem not_hasCartanType_of_column_eq_zero (hG : G ≤ unitaryGroup n ℂ) {j : ι}
    (hA : ∀ i, A i j = 0) : ¬ HasCartanType G A := by
  rintro ⟨φ, hφ, hinj, hrange⟩
  exact CompactType.serreH_ne_zero hA (CompactType.eq_zero_of_forall_lie_eq_zero hφ hinj
    (exists_eq_conjTranspose_of_range_eq hG hrange) (CompactType.serreH_lie hA))

/-- The zero matrix, which presents the algebra of Heisenberg, is not the type of any group of
unitary matrices. -/
theorem not_hasCartanType_zero (hG : G ≤ unitaryGroup n ℂ) :
    ¬ HasCartanType G (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  not_hasCartanType_of_column_eq_zero hG (j := 0) fun _ => rfl

/-- The Lie algebra of a group of unitary matrices with a Cartan type has no centre. -/
theorem eq_zero_of_commute_of_hasCartanType (hG : G ≤ unitaryGroup n ℂ) (h : HasCartanType G A)
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) (hc : ∀ Y ∈ lieAlgebra G, X * Y = Y * X) :
    X = 0 := by
  obtain ⟨φ, hφ, hinj, hrange⟩ := h
  obtain ⟨x, rfl⟩ : X ∈ (LinearMap.range φ : Set (Matrix n n ℂ)) :=
    hrange.ge (Submodule.subset_span hX)
  suffices x = 0 by rw [this, map_zero]
  refine CompactType.eq_zero_of_forall_lie_eq_zero hφ hinj
    (exists_eq_conjTranspose_of_range_eq hG hrange) fun y => hinj ?_
  rw [hφ, map_zero, sub_eq_zero]
  have hy : φ y ∈ Submodule.span ℂ (lieAlgebra G) := hrange.le ⟨y, rfl⟩
  generalize φ y = Y at hy ⊢
  induction hy using Submodule.span_induction with
  | mem Y hY => exact hc Y hY
  | zero => simp
  | add Y Z _ _ hY hZ => rw [mul_add, add_mul, hY, hZ]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

/-- The unitary group `U(n)`, `n ≥ 1`, which is not semisimple, has no Cartan type at all. -/
theorem not_hasCartanType_unitaryGroup_of_nonempty [Nonempty n] (A : Matrix ι ι ℤ) :
    ¬ HasCartanType (unitaryGroup n ℂ) A := by
  intro h
  have h1 : Complex.I • (1 : Matrix n n ℂ) = 0 :=
    eq_zero_of_commute_of_hasCartanType le_rfl h
      (by rw [mem_lieAlgebra_unitaryGroup_iff]; simp) (by simp)
  exact (smul_ne_zero Complex.I_ne_zero one_ne_zero) h1

end Semisimple

end Gauge.CartanTypeSanity
