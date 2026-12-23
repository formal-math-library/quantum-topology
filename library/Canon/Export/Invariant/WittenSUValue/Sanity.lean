/-
Tests for the Witten–Reshetikhin–Turaev `SU(n)` invariant.
-/
import Canon.Export.Invariant.WittenSUValue
import Canon.QuantumInvariant.WRT.Level.Sanity
import Canon.Lemmas.QuantumInvariant.LevelOneStaircase
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Lemmas.RootSystem.LevelWeightsRankOne

/-!
# Tests for `Export.IsWittenSUValue`

* at a positive level the invariant is `WRT.Lie.IsLevelValue` of the simply connected group, and
  at the level `0`, which that invariant leaves out, it has values too;
* for every `n ≥ 2` and every level the 3-sphere has the value `1`, and the manifolds presented by
  the empty link and by the unknots with framings `±1` have it;
* at level `1` of `SU(2)` the product `S¹ × S²` has the value `2`, the number of colours, and
  surgery on the unknot with framing `2` gives `0`;
* at level `1` of `SU(2)` the lens space `L(4, 1)`, oriented as a quotient of the 3-sphere, has the
  value `1 + i`, and the unknot with framing `4` gives the conjugate: the value sees the root of
  unity and the orientation;
* the value does not depend on the module and is carried along by diffeomorphisms that keep the
  orientation;
* there is no value for `n < 2`, and none on an empty manifold.
-/

open scoped Manifold ContDiff

namespace Export.WittenSUValueSanity

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum WRT.Lie

noncomputable section

variable {n k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- Every `n ≥ 2` and every level has a module. -/
theorem exists_isModule (hn : 2 ≤ n) (k : ℕ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA (n - 1)).index)
        (RootDatum.rootLattice (typeA (n - 1))) →ₐ[RatFunc ℂ]
          Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → Fin (n - 1) → ℤ) (w₀ : List (Fin (n - 1))),
      IsLevelValue.IsModule (typeA (n - 1)) k ρ col w₀ :=
  exists_isLevelModule (isSimple_typeA (by omega)) k

/-- Link. At a positive level this is the invariant of the simply connected group. -/
theorem iff_isLevelValue (hn : 2 ≤ n) (hk : 0 < k) :
    IsWittenSUValue n k M o z ↔ IsLevelValue (typeA (n - 1)) k ⊤ M o z :=
  ⟨fun ⟨_, N, ρ, col, w₀, m, w, hρ, hw, hz⟩ =>
    ⟨isSimple_typeA (by omega), hk, fun _ => AddSubgroup.mem_top _, N, ρ, col, w₀, m, w, hρ,
      Or.inl rfl, hw, hz⟩,
    fun ⟨_, _, _, N, ρ, col, w₀, m, w, hρ, _, hw, hz⟩ =>
    ⟨hn, N, ρ, col, w₀, m, w, hρ, hw, hz⟩⟩

/-- The value may be computed in any module. -/
theorem exists_forall_isModule (h : IsWittenSUValue n k M o z) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
      ∀ {N : ℕ}
        {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA (n - 1)).index)
          (RootDatum.rootLattice (typeA (n - 1))) →ₐ[RatFunc ℂ]
            Matrix (Fin N) (Fin N) (RatFunc ℂ)}
        {col : Fin N → Fin (n - 1) → ℤ} {w₀ : List (Fin (n - 1))},
        IsLevelValue.IsModule (typeA (n - 1)) k ρ col w₀ →
          IsWittenSUValue.surgeryFormula n k ρ col w₀ w = z := by
  obtain ⟨-, N, ρ, col, w₀, m, w, hρ, hw, rfl⟩ := h
  exact ⟨m, w, hw, fun h' => levelFormula_eq h' hρ w⟩

/-- The value passes along diffeomorphisms that keep the orientation. -/
theorem of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsWittenSUValue n k M o z)
    (hd : o.Diffeomorphic o') : IsWittenSUValue n k M' o' z := by
  obtain ⟨hn, N, ρ, col, w₀, m, w, hρ, hw, hz⟩ := h
  exact ⟨hn, N, ρ, col, w₀, m, w, hρ, hw.of_diffeomorphic hd, hz⟩

/-- Value. The 3-sphere has the value `1` for every `n ≥ 2` and every level, `0` included. -/
theorem sphere_eq_one :
    ∀ (n k : ℕ), 2 ≤ n → IsWittenSUValue n k
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 := by
  intro n k hn
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isModule hn k
  exact ⟨hn, N, ρ, col, w₀, 0, [], hρ, Braid.isClosureSurgery_nil_sphere,
    (levelFormula_nil_zero _).symm⟩

/-- Example. The 3-sphere has a value for every `n ≥ 2` and every level. -/
theorem exists_sphere :
    ∀ (n k : ℕ), 2 ≤ n → ∃ z : ℂ, IsWittenSUValue n k
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) z :=
  fun n k hn => ⟨1, sphere_eq_one n k hn⟩

section LevelOne

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
    →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- Value. At level `1` of `SU(2)` the unknots with framings `1` and `-1` give `1`, as the empty
link does. -/
theorem surgeryFormula_kink_two_one : ∀ {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)},
    IsLevelValue.IsModule (typeA 1) 1 ρ col w₀ →
      IsWittenSUValue.surgeryFormula 2 1 ρ col w₀ ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 ∧
        IsWittenSUValue.surgeryFormula 2 1 ρ col w₀
          ([(0, false)] : List (Fin (2 - 1) × Bool)) = 1 :=
  fun h => levelFormula_kink_sl2_one h

/-- Value. At level `1` of `SU(2)` surgery on the unknot with framing `2` gives `0`. -/
theorem surgeryFormula_unknot_two_two_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀)
    {m : ℕ} {w : List (Fin (m - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => 2⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsWittenSUValue.surgeryFormula 2 1 ρ col w₀ w = 0 :=
  levelFormula_unknot_two_sl2_one h hw

/-- Value. At level `1` of `SU(2)` the product `S¹ × S²` has the value `2`, the number of
colours. -/
theorem circleSphere_two_one
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsWittenSUValue 2 1 (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 2 :=
  (iff_isLevelValue le_rfl Nat.one_pos).2 (isLevelValue_sl2_one_circleSphere o)

/-- Value. At level `1` of `SU(2)` the words `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` and `σ₀ σ₁ σ₂ σ₃` on five
strands, whose closures are the unknots with framings `-4` and `4`, give `1 + i` and `1 - i`. -/
theorem surgeryFormula_staircase_two_one : ∀ {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)},
    IsLevelValue.IsModule (typeA 1) 1 ρ col w₀ →
      IsWittenSUValue.surgeryFormula 2 1 ρ col w₀
          ([(0, false), (1, false), (2, false), (3, false)] : List (Fin (5 - 1) × Bool)) =
        1 + Complex.I ∧
      IsWittenSUValue.surgeryFormula 2 1 ρ col w₀
          ([(0, true), (1, true), (2, true), (3, true)] : List (Fin (5 - 1) × Bool)) =
        1 - Complex.I :=
  fun h => ⟨formula_staircase_typeA_one_level_one h false,
    formula_staircase_typeA_one_level_one h true⟩

end LevelOne

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Value. At level `1` of `SU(2)`, that is at `q = exp (2 π i / 3)`, the lens space `L(4, 1)` with
the orientation that comes from the 3-sphere has the value `1 + i`. -/
theorem lens_two_one :
    IsWittenSUValue 2 1 (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + Complex.I) := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isModule le_rfl 1
  exact ⟨le_rfl, N, ρ, col, w₀, 5, _, hρ, Braid.isClosureSurgery_neg_four_lens,
    (surgeryFormula_staircase_two_one hρ).1.symm⟩

end Lens

/-- Non-example. There is no value for `n < 2`. -/
theorem two_le (h : IsWittenSUValue n k M o z) : 2 ≤ n :=
  h.1

/-- Non-example. An empty manifold has no value. -/
theorem not_isWittenSUValue_of_isEmpty [IsEmpty M] : ¬ IsWittenSUValue n k M o z := by
  rintro ⟨-, N, ρ, col, w₀, m, w, -, hw, -⟩
  exact not_isEmpty_of_nonempty M (h := hw.connectedSpace.toNonempty) inferInstance

end

end Export.WittenSUValueSanity
