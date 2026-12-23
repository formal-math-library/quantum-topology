import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.XMutationModel
import Canon.Lemmas.QuantumTorus.AntiInvolution
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Quantum mutations between skew fields with cluster coordinates

The formulas of the quantum mutation of cluster X-coordinates, for a skew-symmetric exchange
matrix, between any two skew fields that are skew fields of fractions of the quantum tori of the
matrix and of its mutation: a skew field with a family of elements that satisfy the relations of
the quantum torus, whose ordered Laurent monomials are linearly independent, and that generate
it (`Cluster.IsXChart`), and an isomorphism that takes the values of the formulas of Fock and
Goncharov on the mutated coordinates (`Cluster.IsXChartMutation`).  The quantum mutation of a
seed with multipliers is reduced to this case in `Canon.Lemmas.Cluster.SeedCoordinates`.

The first part is about the families: they are not zero, they are carried along isomorphisms,
for `q = 1` their skew field is commutative; the generators of the skew fields of fractions of
quantum tori are such families; conversely a skew field with such a family is the skew field of
fractions of the quantum torus, by a unique isomorphism that carries the generators to the
family, and it carries the anti-involution of the quantum torus that inverts `q`.

The second part is about the isomorphisms: the values for the entries `0` and `-1`, uniqueness,
the inverse is the isomorphism of the mutated matrix, the images are fixed by the
anti-involution inverting `q` and the isomorphism commutes with such anti-involutions, transport
along isomorphisms of the two skew fields, the form with one factor chosen by the sign of the
entry, and the commutation of the isomorphisms in two directions `i`, `j` with `ε i j = 0`.

The third part is the pentagon relation of type `A₂`; the fourth the example of rank two; the
fifth the general example: the quantum mutation of Fock and Goncharov for every skew-symmetric
exchange matrix and every direction, whose transport is the only such isomorphism between any
two skew fields with such families for the matrix and for its mutation.

## Main definitions

* `Cluster.IsXChart q ε X`: the skew field with the family `X` is a skew field of fractions of
  the quantum torus of the skew-symmetric matrix `ε`.
* `Cluster.IsXChartMutation q ε k X X' μ`: the isomorphism `μ` takes the values of the quantum
  mutation in the direction `k` on the family `X'`, in terms of the family `X`.
-/

namespace Cluster

section Defs

variable {R : Type*} [CommRing R] {D D' : Type*} [DivisionRing D] [Algebra R D]
  [DivisionRing D'] [Algebra R D'] {ι : Type*}

/-- The skew field `D`, with the family `X` of its elements, is a skew field of fractions of the
quantum torus with exchange matrix `ε`: the `X i` satisfy the relations
`X i * X j = q ^ (2 * ε i j) • (X j * X i)`; they satisfy no further relations, in that the
index set is finite and the ordered Laurent monomials `X i₁ ^ a₁ * ⋯ * X iₙ ^ aₙ`, for every
enumeration `i₁, …, iₙ` of the index set without repetition and all integer exponents, are
linearly independent over `R`; and together with the scalars they generate `D` as a skew
field. -/
def IsXChart (q : Rˣ) (ε : Matrix ι ι ℤ) (X : ι → D) : Prop :=
  (∀ i j, X i * X j = ((q ^ (2 * ε i j) : Rˣ) : R) • (X j * X i)) ∧
  (Finite ι ∧ ∀ l : List ι, l.Nodup → (∀ i, i ∈ l) →
    LinearIndependent R fun a : ι → ℤ => (l.map fun i => X i ^ a i).prod) ∧
  Subfield.closure (Set.range (algebraMap R D) ∪ Set.range X) = ⊤

/-- The isomorphism `μ` of skew fields takes the values of the quantum mutation in the direction
`k` for the skew-symmetric matrix `ε` and the parameter `q`: the families `X` and `X'` make the
two skew fields skew fields of fractions of the quantum tori of `ε` and of its mutation, `μ`
sends `X' k` to `(X k)⁻¹` and, for every `i ≠ k`, it sends `X' i` to
`X i * ((1 + q X k) (1 + q ^ 3 X k) ⋯ (1 + q ^ (2 |ε i k| - 1) X k))` if `ε i k ≤ 0`, and to
`X i * ((1 + q (X k)⁻¹) (1 + q ^ 3 (X k)⁻¹) ⋯ (1 + q ^ (2 |ε i k| - 1) (X k)⁻¹))⁻¹` if
`ε i k ≥ 0`. -/
def IsXChartMutation [DecidableEq ι] (q : Rˣ) (ε : Matrix ι ι ℤ) (k : ι) (X : ι → D)
    (X' : ι → D') (μ : D' ≃ₐ[R] D) : Prop :=
  (∀ i j, ε i j = -ε j i) ∧ IsXChart q ε X ∧ IsXChart q (matrixMutation id ε k) X' ∧
  μ (X' k) = (X k)⁻¹ ∧ ∀ i : ι, i ≠ k →
    (ε i k ≤ 0 → μ (X' i) = X i *
      ((List.range (ε i k).natAbs).map fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • X k).prod) ∧
    (0 ≤ ε i k → μ (X' i) = X i *
      (((List.range (ε i k).natAbs).map fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • (X k)⁻¹).prod)⁻¹)

end Defs

namespace XChart

open Matrix XMutationModel

section Chart

variable {R : Type*} [CommRing R] {D : Type*} [DivisionRing D] [Algebra R D] {ι : Type*}
  {q : Rˣ} {ε : Matrix ι ι ℤ} {X : ι → D}

/-- Cluster coordinates are not zero: a vanishing coordinate would make a monomial vanish. -/
theorem ne_zero_of_isXChart (h : IsXChart q ε X) (i : ι) : X i ≠ 0 := by
  have := h.2.1.1
  obtain ⟨l, hl, hmem⟩ := Finite.exists_univ_list ι
  have : Nontrivial R := (algebraMap R D).domain_nontrivial
  intro h0
  refine (h.2.1.2 l hl hmem).ne_zero (fun _ => 1) ?_
  exact List.prod_eq_zero (List.mem_map.2 ⟨i, hmem i, by rw [h0, zpow_one]⟩)

/-- An isomorphism of skew fields carries cluster coordinates to cluster coordinates: the
notion does not depend on the model of the skew field. -/
theorem isXChart_map {E : Type*} [DivisionRing E] [Algebra R E] (φ : D ≃ₐ[R] E)
    (h : IsXChart q ε X) : IsXChart q ε fun i => φ (X i) := by
  refine ⟨fun i j => ?_, ⟨h.2.1.1, fun l hl hmem => ?_⟩, ?_⟩
  · rw [← map_mul, h.1 i j, map_smul, map_mul]
  · have h1 := (h.2.1.2 l hl hmem).map' φ.toLinearMap (LinearMap.ker_eq_bot.2 φ.injective)
    have h2 : (⇑φ.toLinearMap ∘ fun a : ι → ℤ => (l.map fun i => X i ^ a i).prod) =
        fun a : ι → ℤ => (l.map fun i => φ (X i) ^ a i).prod := by
      funext a
      rw [Function.comp_apply, AlgEquiv.toLinearMap_apply, map_list_prod, List.map_map]
      congr 2
      funext i
      rw [Function.comp_apply, map_zpow₀]
    rwa [h2] at h1
  · have h1 := congrArg (Subfield.map (φ : D →+* E)) h.2.2
    have h2 : (⇑(φ : D →+* E) ∘ ⇑(algebraMap R D)) = ⇑(algebraMap R E) :=
      funext fun r => φ.commutes r
    have h3 : Subfield.map (φ : D →+* E) ⊤ = ⊤ := by
      rw [← RingHom.fieldRange_eq_map, RingHom.fieldRange_eq_top_iff]
      exact φ.surjective
    rw [RingHom.map_field_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp, h2,
      h3] at h1
    exact h1

/-- The classical limit: for `q = 1` the skew field of cluster coordinates is commutative, as
the coordinates commute and generate it. -/
theorem mul_comm_of_isXChart_one (h : IsXChart (1 : Rˣ) ε X) (x y : D) : x * y = y * x := by
  have hX : ∀ i j, Commute (X i) (X j) := fun i j => by
    have := h.1 i j
    rwa [one_zpow, Units.val_one, one_smul] at this
  have hgen : ∀ z : D, z ∈ Subfield.closure (Set.range (algebraMap R D) ∪ Set.range X) :=
    fun z => h.2.2 ▸ Subfield.mem_top z
  have h1 : ∀ z : D, ∀ j, Commute z (X j) := fun z j => by
    refine Subfield.closure_induction (p := fun z _ => Commute z (X j)) ?_ ?_ ?_ ?_ ?_ ?_
      (hgen z)
    · rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
      · exact Algebra.commute_algebraMap_left r _
      · exact hX i j
    · exact Commute.one_left _
    · exact fun _ _ _ _ ha hb => ha.add_left hb
    · exact fun _ _ ha => ha.neg_left
    · exact fun _ _ ha => ha.inv_left₀
    · exact fun _ _ _ _ ha hb => ha.mul_left hb
  refine Subfield.closure_induction (p := fun y _ => Commute x y) ?_ ?_ ?_ ?_ ?_ ?_ (hgen y)
  · rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact Algebra.commute_algebraMap_right r _
    · exact h1 x i
  · exact Commute.one_right _
  · exact fun _ _ _ _ ha hb => ha.add_right hb
  · exact fun _ _ ha => ha.neg_right
  · exact fun _ _ ha => ha.inv_right₀
  · exact fun _ _ _ _ ha hb => ha.mul_right hb

end Chart

section ChartModel

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The generators of the skew field of fractions of the quantum torus of rank two are cluster
coordinates for the exchange matrix `(0, n; -n, 0)`. -/
theorem isXChart_coord (n : ℤ) : IsXChart q !![0, n; -n, 0] (coord (R := R) q n) :=
  ⟨coord_mul_coord q n, ⟨inferInstance, fun _ hl hmem =>
    linearIndependent_prod_zpow_coord q n hl hmem⟩, closure_coord q n⟩

/-- The generators of the skew field of fractions of the quantum torus of a skew-symmetric
matrix are cluster coordinates for the matrix. -/
theorem isXChart_xCoord {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : Matrix ι ι ℤ}
    (hε : ∀ i j, ε i j = -ε j i) : IsXChart q ε (xCoord (R := R) q ε) :=
  ⟨xCoord_mul_xCoord q hε, ⟨inferInstance, fun _ hl hmem =>
    linearIndependent_prod_zpow_xCoord q hε hl hmem⟩, closure_xCoord q hε⟩

/-- Cluster coordinates give the skew field of fractions of the quantum torus back: for a
skew-symmetric matrix, exactly one isomorphism from the skew field of fractions of its quantum
torus onto a skew field with cluster coordinates carries the generators to the coordinates. -/
theorem existsUnique_algEquiv_of_isXChart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : Matrix ι ι ℤ} (hε : ∀ i j, ε i j = -ε j i) {D : Type*} [DivisionRing D] [Algebra R D]
    {X : ι → D} (h : IsXChart q ε X) :
    ∃! φ : Skein.QuantumTorus.FractionField R q (TorusModel.form ε) ≃ₐ[R] D,
      ∀ i, φ (xCoord q ε i) = X i := by
  obtain ⟨l, hl, hmem⟩ := Finite.exists_univ_list ι
  obtain ⟨φ, hφ⟩ := exists_algEquiv_xCoord q hε h.1 hl hmem (h.2.1.2 l hl hmem) h.2.2
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  have hle : Subfield.closure (Set.range (algebraMap R
      (Skein.QuantumTorus.FractionField R q (TorusModel.form ε))) ∪ Set.range (xCoord q ε)) ≤
      RingHom.eqLocusField (ψ : _ →+* D) (φ : _ →+* D) := by
    rw [Subfield.closure_le]
    rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact (ψ.commutes r).trans (φ.commutes r).symm
    · exact (hψ i).trans (hφ i).symm
  rw [closure_xCoord q hε] at hle
  exact AlgEquiv.ext fun x => hle (Subfield.mem_top x)

/-- A skew field with cluster coordinates of a skew-symmetric matrix carries the anti-involution
of the quantum torus: for an injective ring endomorphism `σ` of the scalars with `σ q = q⁻¹`
there is a ring antihomomorphism of the skew field that is semilinear over `σ` and fixes the
cluster coordinates. -/
theorem exists_antiHom_of_isXChart {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : Matrix ι ι ℤ}
    (hε : ∀ i j, ε i j = -ε j i) {D : Type*} [DivisionRing D] [Algebra R D] {X : ι → D}
    (h : IsXChart q ε X) (σ : R →+* R) (hσi : Function.Injective σ)
    (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) :
    ∃ s : D →+* Dᵐᵒᵖ, (∀ (r : R) (x : D), s (r • x) = σ r • s x) ∧
      ∀ i, s (X i) = MulOpposite.op (X i) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algEquiv_of_isXChart q hε h
  refine ⟨(RingHom.op (φ : _ →+* D)).comp
    ((Skein.QuantumTorus.FractionField.antiHom σ hσi hσ (torusForm_self hε)).comp
      (φ.symm : D →+* _)), fun r x => ?_, fun i => ?_⟩
  · change MulOpposite.op (φ (MulOpposite.unop
      (Skein.QuantumTorus.FractionField.antiHom σ hσi hσ (torusForm_self hε)
        (φ.symm (r • x))))) = σ r • MulOpposite.op (φ (MulOpposite.unop
      (Skein.QuantumTorus.FractionField.antiHom σ hσi hσ (torusForm_self hε) (φ.symm x))))
    rw [map_smul, Skein.QuantumTorus.FractionField.antiHom_smul, MulOpposite.unop_smul,
      map_smul, MulOpposite.op_smul]
  · change MulOpposite.op (φ (MulOpposite.unop
      (Skein.QuantumTorus.FractionField.antiHom σ hσi hσ (torusForm_self hε)
        (φ.symm (X i))))) = MulOpposite.op (X i)
    rw [← hφ i, AlgEquiv.symm_apply_apply, xCoord,
      Skein.QuantumTorus.FractionField.antiHom_toFractionField_e, MulOpposite.unop_op]

end ChartModel

section General

variable {R : Type*} [CommRing R] {D D' : Type*} [DivisionRing D] [Algebra R D]
  [DivisionRing D'] [Algebra R D'] {ι : Type*} [DecidableEq ι]
  {q : Rˣ} {ε : Matrix ι ι ℤ} {k : ι} {X : ι → D} {X' : ι → D'} {μ : D' ≃ₐ[R] D}

/-- A coordinate whose entry `ε i k` is zero is sent to the same coordinate: the two formulas
agree where both apply. -/
theorem map_of_eq_zero (h : IsXChartMutation q ε k X X' μ) {i : ι} (hi : i ≠ k)
    (h0 : ε i k = 0) : μ (X' i) = X i := by
  simpa [h0] using (h.2.2.2.2 i hi).1 h0.le

/-- For `ε i k = -1` the mutated coordinate is sent to `X i * (1 + q X k)`. -/
theorem map_of_eq_neg_one (h : IsXChartMutation q ε k X X' μ) {i : ι} (hi : i ≠ k)
    (h1 : ε i k = -1) : μ (X' i) = X i * (1 + (q : R) • X k) := by
  simpa [h1] using (h.2.2.2.2 i hi).1 (by rw [h1]; decide)

/-- The values on the mutated coordinates are determined: two quantum mutations of the same
seed in the same direction, to any two models of the mutated seed, take the same values on the
mutated coordinates. -/
theorem apply_eq_apply {D'' : Type*} [DivisionRing D''] [Algebra R D''] {X'' : ι → D''}
    {μ' : D'' ≃ₐ[R] D} (h : IsXChartMutation q ε k X X' μ)
    (h' : IsXChartMutation q ε k X X'' μ') (i : ι) : μ (X' i) = μ' (X'' i) := by
  by_cases hi : i = k
  · rw [hi, h.2.2.2.1, h'.2.2.2.1]
  · by_cases hε : ε i k ≤ 0
    · rw [(h.2.2.2.2 i hi).1 hε, (h'.2.2.2.2 i hi).1 hε]
    · rw [(h.2.2.2.2 i hi).2 (le_of_not_ge hε), (h'.2.2.2.2 i hi).2 (le_of_not_ge hε)]

/-- The quantum mutation is unique: two isomorphisms that are quantum mutations for the same
cluster coordinates are equal, as the mutated coordinates generate their skew field. -/
theorem unique {μ' : D' ≃ₐ[R] D} (h : IsXChartMutation q ε k X X' μ)
    (h' : IsXChartMutation q ε k X X' μ') : μ = μ' := by
  have hle : Subfield.closure (Set.range (algebraMap R D') ∪ Set.range X') ≤
      RingHom.eqLocusField (μ : D' →+* D) (μ' : D' →+* D) := by
    rw [Subfield.closure_le]
    rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact (μ.commutes r).trans (μ'.commutes r).symm
    · exact apply_eq_apply h h' i
  rw [h.2.2.1.2.2] at hle
  exact AlgEquiv.ext fun x => hle (Subfield.mem_top x)

/-- The inverse of a quantum mutation is the quantum mutation back: that of the mutated seed,
whose exchange matrix is the mutation of the exchange matrix, in the same direction. -/
theorem symm (h : IsXChartMutation q ε k X X' μ) :
    IsXChartMutation q (matrixMutation id ε k) k X' X μ.symm := by
  have hk : μ (X' k) = (X k)⁻¹ := h.2.2.2.1
  have hε' : ∀ i, matrixMutation id ε k i k = -ε i k := fun i =>
    matrixMutation_of_eq id ε k i k (Or.inr rfl)
  have hf : (⇑μ ∘ fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • X' k) =
      fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • (X k)⁻¹ := by
    funext a
    rw [Function.comp_apply, map_add, map_one, map_smul, hk]
  have hg : (⇑μ ∘ fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • (X' k)⁻¹) =
      fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • X k := by
    funext a
    rw [Function.comp_apply, map_add, map_one, map_smul, map_inv₀, hk, inv_inv]
  refine ⟨matrixMutation_skew h.1 k, h.2.2.1, ?_, ?_, fun i hi => ⟨fun hle => ?_, fun hge => ?_⟩⟩
  · rw [matrixMutation_matrixMutation]
    exact h.2.1
  · rw [AlgEquiv.symm_apply_eq, map_inv₀, hk, inv_inv]
  · have h1 := (h.2.2.2.2 i hi).2 (by rw [hε'] at hle; omega)
    have hne : μ (X' i) ≠ 0 := (map_ne_zero_iff μ μ.injective).2 (ne_zero_of_isXChart h.2.2.1 i)
    rw [h1] at hne
    have hP := mt inv_eq_zero.2 (right_ne_zero_of_mul hne)
    rw [AlgEquiv.symm_apply_eq, map_mul, map_list_prod, List.map_map, hf, h1, hε',
      Int.natAbs_neg, mul_assoc, inv_mul_cancel₀ hP, mul_one]
  · have h1 := (h.2.2.2.2 i hi).1 (by rw [hε'] at hge; omega)
    have hne : μ (X' i) ≠ 0 := (map_ne_zero_iff μ μ.injective).2 (ne_zero_of_isXChart h.2.2.1 i)
    rw [h1] at hne
    have hP := right_ne_zero_of_mul hne
    rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, map_list_prod, List.map_map, hg, h1, hε',
      Int.natAbs_neg, mul_assoc, mul_inv_cancel₀ hP, mul_one]

/-- The image of a mutated coordinate is fixed by the anti-involution of the quantum torus that
fixes the coordinates and inverts `q`, as the quantum mutation is a homomorphism of algebras
with involution. For a nonpositive entry the image
`X i * ((1 + q X k) ⋯ (1 + q ^ (2 |ε i k| - 1) X k))` is also
`((1 + q⁻¹ X k) ⋯ (1 + q ^ (1 - 2 |ε i k|) X k)) * X i`. -/
theorem map_eq_prod_mul_of_nonpos (h : IsXChartMutation q ε k X X' μ) {i : ι}
    (hi : i ≠ k) (hε : ε i k ≤ 0) :
    μ (X' i) = ((List.range (ε i k).natAbs).map fun a : ℕ =>
      1 + ((q⁻¹ : Rˣ) : R) ^ (2 * a + 1) • X k).prod * X i := by
  have hc := h.2.1.1 i k
  have hn : ((2 * (ε i k).natAbs : ℕ) : ℤ) = -(2 * ε i k) := by
    rw [Nat.cast_mul, Int.ofNat_natAbs_of_nonpos hε]
    ring
  have hk : X k * X i = ((q ^ (2 * (ε i k).natAbs) : Rˣ) : R) • (X i * X k) := by
    rw [hc, smul_smul, ← Units.val_mul, ← zpow_natCast, hn, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_smul]
  rw [(h.2.2.2.2 i hi).1 hε]
  exact (prod_one_add_smul_mul q _ hk).symm

/-- The same invariance for a nonnegative entry: the image
`X i * ((1 + q (X k)⁻¹) ⋯ (1 + q ^ (2 |ε i k| - 1) (X k)⁻¹))⁻¹` is also
`((1 + q⁻¹ (X k)⁻¹) ⋯ (1 + q ^ (1 - 2 |ε i k|) (X k)⁻¹))⁻¹ * X i`. -/
theorem map_eq_inv_prod_mul_of_nonneg (h : IsXChartMutation q ε k X X' μ)
    {i : ι} (hi : i ≠ k) (hε : 0 ≤ ε i k) :
    μ (X' i) = (((List.range (ε i k).natAbs).map fun a : ℕ =>
      1 + ((q⁻¹ : Rˣ) : R) ^ (2 * a + 1) • (X k)⁻¹).prod)⁻¹ * X i := by
  have hc := h.2.1.1 i k
  have hn : ((2 * (ε i k).natAbs : ℕ) : ℤ) = 2 * ε i k := by
    rw [Nat.cast_mul, Int.natAbs_of_nonneg hε]
    rfl
  have hk : (X k)⁻¹ * X i = ((q ^ (2 * (ε i k).natAbs) : Rˣ) : R) • (X i * (X k)⁻¹) := by
    rw [← zpow_natCast, hn]
    exact inv_mul_eq_smul_mul_inv hc
  have hs : SemiconjBy (X i)
      ((List.range (ε i k).natAbs).map fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • (X k)⁻¹).prod
      ((List.range (ε i k).natAbs).map fun a : ℕ =>
        1 + ((q⁻¹ : Rˣ) : R) ^ (2 * a + 1) • (X k)⁻¹).prod :=
    (prod_one_add_smul_mul q _ hk).symm
  rw [(h.2.2.2.2 i hi).2 hε]
  exact hs.inv_right₀.eq

/-- The quantum mutation is a homomorphism of `∗`-algebras (Lemma 3.3 of Fock and Goncharov):
it commutes with antihomomorphisms of the two skew fields that fix the cluster coordinates and
are semilinear over a map of the scalars sending `q` to `q⁻¹`. -/
theorem star_comm (h : IsXChartMutation q ε k X X' μ) (σ : R →+* R)
    (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) (s : D →+* Dᵐᵒᵖ) (s' : D' →+* D'ᵐᵒᵖ)
    (hs : ∀ (r : R) (x : D), s (r • x) = σ r • s x)
    (hs' : ∀ (r : R) (x : D'), s' (r • x) = σ r • s' x)
    (hX : ∀ i, s (X i) = MulOpposite.op (X i)) (hX' : ∀ i, s' (X' i) = MulOpposite.op (X' i))
    (y : D') : s (μ y) = MulOpposite.op (μ (MulOpposite.unop (s' y))) := by
  have hfix : ∀ i, s (μ (X' i)) = MulOpposite.op (μ (X' i)) := by
    intro i
    by_cases hi : i = k
    · rw [hi, h.2.2.2.1, map_inv₀, hX, MulOpposite.op_inv]
    · by_cases hε : ε i k ≤ 0
      · rw [(h.2.2.2.2 i hi).1 hε, map_mul, hX, map_prod_one_add_smul_op q σ hσ s hs (hX k),
          ← MulOpposite.op_mul, ← map_eq_prod_mul_of_nonpos h hi hε, (h.2.2.2.2 i hi).1 hε]
      · have hε' : 0 ≤ ε i k := le_of_not_ge hε
        have hk : s (X k)⁻¹ = MulOpposite.op (X k)⁻¹ := by rw [map_inv₀, hX, MulOpposite.op_inv]
        rw [(h.2.2.2.2 i hi).2 hε', map_mul, hX, map_inv₀,
          map_prod_one_add_smul_op q σ hσ s hs hk, ← MulOpposite.op_inv, ← MulOpposite.op_mul,
          ← map_eq_inv_prod_mul_of_nonneg h hi hε', (h.2.2.2.2 i hi).2 hε']
  have hle : Subfield.closure (Set.range (algebraMap R D') ∪ Set.range X') ≤
      RingHom.eqLocusField (s.comp (μ : D' →+* D))
        ((RingHom.op (μ : D' →+* D)).comp s') := by
    rw [Subfield.closure_le]
    rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · change s (μ (algebraMap R D' r)) =
        MulOpposite.op (μ (MulOpposite.unop (s' (algebraMap R D' r))))
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hs, hs', map_one μ, map_one s, map_one s',
        MulOpposite.unop_smul, MulOpposite.unop_one, map_smul, map_one μ, MulOpposite.op_smul,
        MulOpposite.op_one]
    · change s (μ (X' i)) = MulOpposite.op (μ (MulOpposite.unop (s' (X' i))))
      rw [hfix i, hX' i, MulOpposite.unop_op]
  rw [h.2.2.1.2.2] at hle
  exact hle (Subfield.mem_top y)

/-- The notion does not depend on the model of the skew field of the seed: an isomorphism of it
carries a quantum mutation to a quantum mutation. -/
theorem trans_right {E : Type*} [DivisionRing E] [Algebra R E] (φ : D ≃ₐ[R] E)
    (h : IsXChartMutation q ε k X X' μ) :
    IsXChartMutation q ε k (fun i => φ (X i)) X' (μ.trans φ) := by
  have hf : (⇑φ ∘ fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • X k) =
      fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • φ (X k) := by
    funext a
    rw [Function.comp_apply, map_add, map_one, map_smul]
  have hg : (⇑φ ∘ fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • (X k)⁻¹) =
      fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • (φ (X k))⁻¹ := by
    funext a
    rw [Function.comp_apply, map_add, map_one, map_smul, map_inv₀]
  refine ⟨h.1, isXChart_map φ h.2.1, h.2.2.1, ?_, fun i hi => ⟨fun hle => ?_, fun hge => ?_⟩⟩
  · rw [AlgEquiv.trans_apply, h.2.2.2.1, map_inv₀]
  · rw [AlgEquiv.trans_apply, (h.2.2.2.2 i hi).1 hle, map_mul, map_list_prod, List.map_map, hf]
  · rw [AlgEquiv.trans_apply, (h.2.2.2.2 i hi).2 hge, map_mul, map_inv₀, map_list_prod,
      List.map_map, hg]

/-- The notion does not depend on the model of the skew field of the mutated seed. -/
theorem trans_left {E' : Type*} [DivisionRing E'] [Algebra R E'] (ψ : E' ≃ₐ[R] D')
    (h : IsXChartMutation q ε k X X' μ) :
    IsXChartMutation q ε k X (fun i => ψ.symm (X' i)) (ψ.trans μ) := by
  refine ⟨h.1, h.2.1, isXChart_map ψ.symm h.2.2.1, ?_, fun i hi => ⟨fun hle => ?_, fun hge => ?_⟩⟩
  · rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, h.2.2.2.1]
  · rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, (h.2.2.2.2 i hi).1 hle]
  · rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, (h.2.2.2.2 i hi).2 hge]

/-- The formulas in the form of the source, with one factor `F(q; X k)` chosen by the sign of
the entry: a quantum mutation sends `X' k` to `(X k)⁻¹` and every other `X' i` to
`X i * F(q; X k)`, where `F` is the product in `X k` for `ε i k ≤ 0` and the inverse of the
product in `(X k)⁻¹` for `ε i k > 0`; and an isomorphism with these values, between skew fields
of cluster coordinates of a skew-symmetric matrix and of its mutation, is a quantum mutation. -/
theorem isXChartMutation_iff_xFactor (hε : ∀ i j, ε i j = -ε j i) (hX : IsXChart q ε X)
    (hX' : IsXChart q (matrixMutation id ε k) X') :
    IsXChartMutation q ε k X X' μ ↔ μ (X' k) = (X k)⁻¹ ∧
      ∀ i, i ≠ k → μ (X' i) = X i * xFactor (q : R) (X k) (ε i k) := by
  unfold IsXChartMutation
  rw [and_iff_right hε, and_iff_right hX, and_iff_right hX']
  refine and_congr Iff.rfl (forall₂_congr fun i _ => ⟨fun h => ?_, fun h => ⟨fun hle => ?_,
    fun hge => ?_⟩⟩)
  · by_cases hle : ε i k ≤ 0
    · rw [xFactor_of_nonpos (q : R) _ hle]
      exact h.1 hle
    · rw [xFactor_of_nonneg (q : R) _ (le_of_not_ge hle)]
      exact h.2 (le_of_not_ge hle)
  · rw [h, xFactor_of_nonpos (q : R) _ hle]
  · rw [h, xFactor_of_nonneg (q : R) _ hge]

/-- Quantum mutations in two directions `i`, `j` with `ε i j = 0` commute: mutating first in
the direction `i` and then in the direction `j`, or in the other order, gives the same
coordinates. -/
theorem comm_of_eq_zero {i j : ι} (hij : i ≠ j) (h0 : ε i j = 0)
    {D₁ D₂ D₁₂ D₂₁ : Type*} [DivisionRing D₁]
    [Algebra R D₁] [DivisionRing D₂] [Algebra R D₂] [DivisionRing D₁₂] [Algebra R D₁₂]
    [DivisionRing D₂₁] [Algebra R D₂₁] {X₁ : ι → D₁} {X₂ : ι → D₂} {X₁₂ : ι → D₁₂}
    {X₂₁ : ι → D₂₁} {μ₁ : D₁ ≃ₐ[R] D} {μ₁₂ : D₁₂ ≃ₐ[R] D₁} {μ₂ : D₂ ≃ₐ[R] D}
    {μ₂₁ : D₂₁ ≃ₐ[R] D₂} (h₁ : IsXChartMutation q ε i X X₁ μ₁)
    (h₁₂ : IsXChartMutation q (matrixMutation id ε i) j X₁ X₁₂ μ₁₂)
    (h₂ : IsXChartMutation q ε j X X₂ μ₂)
    (h₂₁ : IsXChartMutation q (matrixMutation id ε j) i X₂ X₂₁ μ₂₁) (l : ι) :
    μ₁ (μ₁₂ (X₁₂ l)) = μ₂ (μ₂₁ (X₂₁ l)) := by
  have h0' : ε j i = 0 := by rw [h₁.1 j i, h0, neg_zero]
  have hc : Commute (X i) (X j) := by
    have := h₁.2.1.1 i j
    rwa [h0, mul_zero, zpow_zero, Units.val_one, one_smul] at this
  have x₁ := isXChartMutation_iff_xFactor h₁.1 h₁.2.1 h₁.2.2.1 |>.1 h₁
  have x₂ := isXChartMutation_iff_xFactor h₂.1 h₂.2.1 h₂.2.2.1 |>.1 h₂
  have x₁₂ := isXChartMutation_iff_xFactor h₁₂.1 h₁₂.2.1 h₁₂.2.2.1 |>.1 h₁₂
  have x₂₁ := isXChartMutation_iff_xFactor h₂₁.1 h₂₁.2.1 h₂₁.2.2.1 |>.1 h₂₁
  have e₁ : μ₁ (X₁ j) = X j := map_of_eq_zero h₁ hij.symm h0'
  have e₂ : μ₂ (X₂ i) = X i := map_of_eq_zero h₂ hij h0
  by_cases hli : l = i
  · subst hli
    have e₃ : μ₁₂ (X₁₂ l) = X₁ l :=
      map_of_eq_zero h₁₂ hij (by simp [matrixMutation, h0])
    rw [e₃, x₁.1, x₂₁.1, map_inv₀, e₂]
  · by_cases hlj : l = j
    · subst hlj
      have e₃ : μ₂₁ (X₂₁ l) = X₂ l :=
        map_of_eq_zero h₂₁ hij.symm (by simp [matrixMutation, h0'])
      rw [e₃, x₂.1, x₁₂.1, map_inv₀, e₁]
    · have m₁ : matrixMutation id ε i l j = ε l j := by
        simp [matrixMutation, hli, hij.symm, h0]
      have m₂ : matrixMutation id ε j l i = ε l i := by
        simp [matrixMutation, hlj, hij, h0']
      have f₁ : ∀ x e, μ₁ (xFactor (q : R) x e) = xFactor (q : R) (μ₁ x) e := fun x e =>
        map_xFactor (μ₁ : D₁ →ₐ[R] D) (q : R) x e
      have f₂ : ∀ x e, μ₂ (xFactor (q : R) x e) = xFactor (q : R) (μ₂ x) e := fun x e =>
        map_xFactor (μ₂ : D₂ →ₐ[R] D) (q : R) x e
      rw [x₁₂.2 l hlj, x₂₁.2 l hli, map_mul, map_mul, f₁, f₂, e₁, e₂, m₁, m₂,
        x₁.2 l hli, x₂.2 l hlj, mul_assoc, mul_assoc, (commute_xFactor (q : R) hc _ _).eq]

end General

section Pentagon

variable {R : Type*} [CommRing R]

/-- One step of the pentagon: a quantum mutation in the direction `d` of a seed of rank two
whose other entry `ε i d` is `-1`, read in a skew field `D₀` through an isomorphism `φ`. The
images of the mutated coordinates are `(1 + q⁻¹ U) * V` and `U⁻¹`, where `U` and `V` are the
images of `X d` and `X i`. -/
theorem pentagon_step {D D' D₀ : Type*} [DivisionRing D] [Algebra R D] [DivisionRing D']
    [Algebra R D'] [DivisionRing D₀] [Algebra R D₀] (q : Rˣ) {ε : Matrix (Fin 2) (Fin 2) ℤ}
    {d i : Fin 2} (hid : i ≠ d) (hε : ε i d = -1) {X : Fin 2 → D} {X' : Fin 2 → D'}
    {μ : D' ≃ₐ[R] D} (h : IsXChartMutation q ε d X X' μ) (φ : D ≃ₐ[R] D₀) :
    (μ.trans φ) (X' i) = (1 + ((q⁻¹ : Rˣ) : R) • φ (X d)) * φ (X i) ∧
      (μ.trans φ) (X' d) = (φ (X d))⁻¹ := by
  have hq : ((q ^ (2 * (-1 : ℤ)) : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, ← mul_inv, ← sq, mul_neg_one, zpow_neg]
    rfl
  have hrel : φ (X i) * φ (X d) =
      (((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • (φ (X d) * φ (X i)) := by
    rw [← map_mul, h.2.1.1 i d, hε, hq, map_smul, map_mul]
  refine ⟨?_, ?_⟩
  · rw [AlgEquiv.trans_apply, map_of_eq_neg_one h hid hε, map_mul, map_add, map_one, map_smul,
      mul_add, mul_one, add_mul, one_mul, mul_smul_comm, hrel, smul_smul, smul_mul_assoc]
    congr 2
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · rw [AlgEquiv.trans_apply, h.2.2.2.1, map_inv₀]

/-- The exchange matrices of the seeds along the pentagon: the matrix `(0, 1; -1, 0)` of type
`A₂`, mutated alternately in the directions `0` and `1`. -/
def pentagonMatrix : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![0, 1; -1, 0]
  | k + 1 => matrixMutation id (pentagonMatrix k) (if k % 2 = 0 then 0 else 1)

/-- The exchange matrices along the pentagon alternate between `(0, 1; -1, 0)` and
`(0, -1; 1, 0)`. -/
theorem pentagonMatrix_eq : pentagonMatrix 1 = !![0, -1; 1, 0] ∧
    pentagonMatrix 2 = !![0, 1; -1, 0] ∧ pentagonMatrix 3 = !![0, -1; 1, 0] ∧
    pentagonMatrix 4 = !![0, 1; -1, 0] ∧ pentagonMatrix 5 = !![0, -1; 1, 0] := by
  decide

/-- The pentagon relation: five quantum mutations of a seed of type `A₂`, alternately in the two
directions, compose to the exchange of the two coordinates. The exchange matrices of the seeds
along the way are `(0, 1; -1, 0)` and `(0, -1; 1, 0)` alternately. -/
theorem pentagon {D₀ D₁ D₂ D₃ D₄ D₅ : Type*} [DivisionRing D₀] [Algebra R D₀] [DivisionRing D₁]
    [Algebra R D₁] [DivisionRing D₂] [Algebra R D₂] [DivisionRing D₃] [Algebra R D₃]
    [DivisionRing D₄] [Algebra R D₄] [DivisionRing D₅] [Algebra R D₅] (q : Rˣ)
    {X₀ : Fin 2 → D₀} {X₁ : Fin 2 → D₁} {X₂ : Fin 2 → D₂} {X₃ : Fin 2 → D₃} {X₄ : Fin 2 → D₄}
    {X₅ : Fin 2 → D₅} {μ₀ : D₁ ≃ₐ[R] D₀} {μ₁ : D₂ ≃ₐ[R] D₁} {μ₂ : D₃ ≃ₐ[R] D₂}
    {μ₃ : D₄ ≃ₐ[R] D₃} {μ₄ : D₅ ≃ₐ[R] D₄}
    (h₀ : IsXChartMutation q (pentagonMatrix 0) 0 X₀ X₁ μ₀)
    (h₁ : IsXChartMutation q (pentagonMatrix 1) 1 X₁ X₂ μ₁)
    (h₂ : IsXChartMutation q (pentagonMatrix 2) 0 X₂ X₃ μ₂)
    (h₃ : IsXChartMutation q (pentagonMatrix 3) 1 X₃ X₄ μ₃)
    (h₄ : IsXChartMutation q (pentagonMatrix 4) 0 X₄ X₅ μ₄) :
    μ₀ (μ₁ (μ₂ (μ₃ (μ₄ (X₅ 0))))) = X₀ 1 ∧ μ₀ (μ₁ (μ₂ (μ₃ (μ₄ (X₅ 1))))) = X₀ 0 := by
  have r₀ : X₀ 1 * X₀ 0 = (((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • (X₀ 0 * X₀ 1) := by
    have hq : ((q ^ (2 * (-1 : ℤ)) : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) := by
      rw [← Units.val_mul, ← mul_inv, ← sq, mul_neg_one, zpow_neg]
      rfl
    rw [← hq]
    exact h₀.2.1.1 1 0
  -- the composite isomorphisms to the skew field of the first seed
  let φ₁ : D₁ ≃ₐ[R] D₀ := μ₀
  let φ₂ : D₂ ≃ₐ[R] D₀ := μ₁.trans φ₁
  let φ₃ : D₃ ≃ₐ[R] D₀ := μ₂.trans φ₂
  let φ₄ : D₄ ≃ₐ[R] D₀ := μ₃.trans φ₃
  have s₀ := pentagon_step q (i := 1) (d := 0) (by decide) (by decide) h₀ AlgEquiv.refl
  have s₁ := pentagon_step q (i := 0) (d := 1) (by decide) (by decide) h₁ φ₁
  have s₂ := pentagon_step q (i := 1) (d := 0) (by decide) (by decide) h₂ φ₂
  have s₃ := pentagon_step q (i := 0) (d := 1) (by decide) (by decide) h₃ φ₃
  have s₄ := pentagon_step q (i := 1) (d := 0) (by decide) (by decide) h₄ φ₄
  have key := Skein.pentagon_period (q := ((q⁻¹ : Rˣ) : R))
    (fun k => [X₀ 0, φ₁ (X₁ 1), φ₂ (X₂ 0), φ₃ (X₃ 1), φ₄ (X₄ 0),
      (μ₄.trans φ₄) (X₅ 1)].getD k 0)
    (fun k => [X₀ 1, φ₁ (X₁ 0), φ₂ (X₂ 1), φ₃ (X₃ 0), φ₄ (X₄ 1),
      (μ₄.trans φ₄) (X₅ 0)].getD k 0)
    (fun k hk => by
      interval_cases k
      · exact ne_zero_of_isXChart h₀.2.1 0
      · exact (map_ne_zero_iff φ₁ φ₁.injective).2 (ne_zero_of_isXChart h₁.2.1 1)
      · exact (map_ne_zero_iff φ₂ φ₂.injective).2 (ne_zero_of_isXChart h₂.2.1 0)
      · exact (map_ne_zero_iff φ₃ φ₃.injective).2 (ne_zero_of_isXChart h₃.2.1 1)
      · exact (map_ne_zero_iff φ₄ φ₄.injective).2 (ne_zero_of_isXChart h₄.2.1 0))
    r₀
    (fun k hk => by
      interval_cases k
      · exact s₀.1
      · exact s₁.1
      · exact s₂.1
      · exact s₃.1
      · exact s₄.1)
    (fun k hk => by
      interval_cases k
      · exact s₀.2
      · exact s₁.2
      · exact s₂.2
      · exact s₃.2
      · exact s₄.2)
  exact ⟨key.2, key.1⟩

end Pentagon

section Model

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The exchange matrix of the mutated seed of the example is the mutation of the exchange
matrix in the direction of the first index. -/
theorem matrixMutation_example (n : ℤ) :
    matrixMutation id !![0, n; -n, 0] (0 : Fin 2) = !![0, -n; n, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixMutation, mul_comm]

/-- The example: for every natural number `n`, the quantum mutation of Fock and Goncharov of
the rank two seed with exchange matrix `(0, n; -n, 0)` in the direction of the first index,
built from the quantum dilogarithm, is a quantum mutation. Here the entry `ε 1 0` is
nonpositive, and the second coordinate is multiplied by
`(1 + q X 0) (1 + q ^ 3 X 0) ⋯ (1 + q ^ (2 n - 1) X 0)`. -/
theorem isXChartMutation_mutationEquiv (n : ℕ) :
    IsXChartMutation q !![0, (n : ℤ); -(n : ℤ), 0] 0 (coord q n)
      (coord q (-(n : ℤ))) (mutationEquiv R q n) := by
  have hskew : ∀ i j, (!![0, (n : ℤ); -(n : ℤ), 0] : Matrix (Fin 2) (Fin 2) ℤ) i j =
      -(!![0, (n : ℤ); -(n : ℤ), 0] : Matrix (Fin 2) (Fin 2) ℤ) j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hX' : IsXChart q (matrixMutation id !![0, (n : ℤ); -(n : ℤ), 0] (0 : Fin 2))
      (coord (R := R) q (-(n : ℤ))) := by
    rw [matrixMutation_example]
    simpa using isXChart_coord (R := R) q (-(n : ℤ))
  refine ⟨hskew, isXChart_coord q n, hX', mutationEquiv_coord_zero q n, fun i hi => ?_⟩
  obtain rfl : i = 1 := by omega
  have hε : (!![0, (n : ℤ); -(n : ℤ), 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -(n : ℤ) := rfl
  rw [hε, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨fun _ => mutationEquiv_coord_one q n, fun h0 => ?_⟩
  obtain rfl : n = 0 := by omega
  simpa using mutationEquiv_coord_one (R := R) q 0

end Model

section GeneralModel

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The general example: for every skew-symmetric exchange matrix on a finite index set and
every direction, the quantum mutation of Fock and Goncharov, from the skew field of fractions
of the quantum torus of the mutated matrix onto that of the matrix, is a quantum mutation. -/
theorem isXChartMutation_xMutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : Matrix ι ι ℤ} (hε : ∀ i j, ε i j = -ε j i) (k : ι) :
    IsXChartMutation q ε k (xCoord q ε) (xCoord q (matrixMutation id ε k))
      (xMutation R q hε k) :=
  ⟨hε, isXChart_xCoord q hε, isXChart_xCoord q (matrixMutation_skew hε k),
    xMutation_xCoord_self q hε k, fun _ hi =>
      ⟨xMutation_xCoord_of_nonpos q hε hi, xMutation_xCoord_of_nonneg q hε hi⟩⟩

/-- The quantum mutation exists and is unique in every model: between skew fields with cluster
coordinates of a skew-symmetric matrix and of its mutation there is exactly one quantum
mutation, the transport of the quantum mutation of Fock and Goncharov. -/
theorem existsUnique_isXChartMutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : Matrix ι ι ℤ} (hε : ∀ i j, ε i j = -ε j i) (k : ι) {D D' : Type*} [DivisionRing D]
    [Algebra R D] [DivisionRing D'] [Algebra R D'] {X : ι → D} {X' : ι → D'}
    (hX : IsXChart q ε X) (hX' : IsXChart q (matrixMutation id ε k) X') :
    ∃! μ : D' ≃ₐ[R] D, IsXChartMutation q ε k X X' μ := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algEquiv_of_isXChart q hε hX
  obtain ⟨φ', hφ', -⟩ := existsUnique_algEquiv_of_isXChart q (matrixMutation_skew hε k) hX'
  have h := trans_left φ'.symm (trans_right φ (isXChartMutation_xMutation q hε k))
  have e1 : (fun i => φ (xCoord q ε i)) = X := funext hφ
  have e2 : (fun i => φ'.symm.symm (xCoord q (matrixMutation id ε k) i)) = X' := funext hφ'
  rw [e1, e2] at h
  exact ⟨_, h, fun μ hμ => unique hμ h⟩

/-- The quantum mutation is a homomorphism of `∗`-algebras (Lemma 3.3 of Fock and Goncharov),
with the `∗`-structures built: for an injective ring endomorphism `σ` of the scalars with
`σ q = q⁻¹`, the two skew fields of a quantum mutation carry ring antihomomorphisms that are
semilinear over `σ` and fix the cluster coordinates, and the quantum mutation commutes with
them. -/
theorem exists_antiHom_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : Matrix ι ι ℤ}
    {k : ι} {D D' : Type*} [DivisionRing D] [Algebra R D] [DivisionRing D'] [Algebra R D']
    {X : ι → D} {X' : ι → D'} {μ : D' ≃ₐ[R] D} (h : IsXChartMutation q ε k X X' μ)
    (σ : R →+* R) (hσi : Function.Injective σ) (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) :
    ∃ (s : D →+* Dᵐᵒᵖ) (s' : D' →+* D'ᵐᵒᵖ), (∀ (r : R) (x : D), s (r • x) = σ r • s x) ∧
      (∀ (r : R) (x : D'), s' (r • x) = σ r • s' x) ∧ (∀ i, s (X i) = MulOpposite.op (X i)) ∧
      (∀ i, s' (X' i) = MulOpposite.op (X' i)) ∧
      ∀ y, s (μ y) = MulOpposite.op (μ (MulOpposite.unop (s' y))) := by
  obtain ⟨s, hs, hX⟩ := exists_antiHom_of_isXChart q h.1 h.2.1 σ hσi hσ
  obtain ⟨s', hs', hX'⟩ := exists_antiHom_of_isXChart q (matrixMutation_skew h.1 k) h.2.2.1 σ
    hσi hσ
  exact ⟨s, s', hs, hs', hX, hX', star_comm h σ hσ s s' hs hs' hX hX'⟩

end GeneralModel

end XChart

end Cluster
