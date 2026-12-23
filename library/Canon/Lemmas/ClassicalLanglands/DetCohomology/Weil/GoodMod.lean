import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Cover
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module

/-!
# Maps of bundles bijective along the zero fibre of the coordinate

A map of bundles on a chart which is bijective modulo the coordinate is injective on the overlap,
its image together with the target chart spans the overlap, and only sections of the chart go to
sections of the chart. So its cokernel lives on the other chart only.

## Main statements

* `DetCohomology.Weil.injective_mod_of_forall`: injectivity modulo a function, in frames.
* `DetCohomology.Weil.IsGoodMod.injective`, `DetCohomology.Weil.IsGoodMod.range_sup_eq_top`,
  `DetCohomology.Weil.IsGoodMod.mem_of_apply_mem`.
-/

universe u

namespace DetCohomology.Weil

variable {R P M M' : Type u} [CommRing R] [CommRing P] [Algebra R P] [AddCommGroup M]
  [AddCommGroup M'] [Module P M] [Module P M']
  {A : Subalgebra R P} {S : Submodule A M} {S' : Submodule A M'}

/-- `σ` is bijective modulo `a` from the sections `S` to the sections `S'`. -/
structure IsGoodMod (σ : M →ₗ[P] M') (a : P) (S : Submodule A M) (S' : Submodule A M') : Prop where
  mapsTo : ∀ x ∈ S, σ x ∈ S'
  surjective : ∀ y ∈ S', ∃ x ∈ S, ∃ z ∈ S', y = σ x + a • z
  injective_mod : ∀ x ∈ S, ∀ z ∈ S', σ x = a • z → ∃ w ∈ S, x = a • w

/-- A map of bundles is injective modulo `a` when, on a family of pieces covering the zeros of `a`,
its matrix in the frames is invertible. -/
theorem injective_mod_of_forall {n : ℕ} (K : Cover A S n) (K' : Cover A S' n) (σ : M →ₗ[P] M')
    {a : P} (ha : a ∈ A) (c : Fin K.size → Fin K'.size → A) (N : Fin K.size → Fin K'.size →
      Matrix (Fin n) (Fin n) A)
    (hN : ∀ k m l j, ∑ i, (N k m l i : P) * K'.φ m i (σ (K.e k j)) =
      if l = j then (c k m : P) else 0)
    (hc : ∀ k, ∃ p : ℕ, K.f k ^ p ∈ Ideal.span (Set.range (c k)) ⊔ Ideal.span {⟨a, ha⟩})
    {x : M} (hx : x ∈ S) {z : M'} (hz : z ∈ S') (h : σ x = a • z) : ∃ w ∈ S, x = a • w := by
  classical
  let T : Ideal A :=
    { carrier := {b | ∃ w ∈ S, (b : P) • x = a • w}
      add_mem' := fun {b b'} ⟨w, hw, e⟩ ⟨w', hw', e'⟩ ↦
        ⟨w + w', add_mem hw hw', by rw [AddMemClass.coe_add, add_smul, e, e', smul_add]⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      smul_mem' := fun d b ⟨w, hw, e⟩ ↦ ⟨(d : P) • w, Cover.smul_mem_of_mem d.2 hw,
        by rw [smul_eq_mul, MulMemClass.coe_mul, mul_smul, e, smul_comm]⟩ }
  suffices hT : (1 : A) ∈ T by simpa [T] using hT
  have hle : Ideal.span (Set.range fun km : Fin K.size × Fin K'.size ↦
      c km.1 km.2 * K.f km.1) ⊔ Ideal.span {⟨a, ha⟩} ≤ T := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨⟨k, m⟩, rfl⟩
      have hd : ∀ l, ∃ d : A, (c k m : P) * K.φ k l x = a * d := fun l ↦ by
        refine ⟨∑ i, N k m l i * ⟨K'.φ m i z, K'.φ_mem m i z hz⟩ * K.f k, ?_⟩
        have hxz : ∀ i, ∑ j, K.φ k j x * K'.φ m i (σ (K.e k j)) = (K.f k : P) * (a * K'.φ m i z) := by
          intro i
          have := congrArg (fun y ↦ K'.φ m i (σ y)) (K.smul_eq k x)
          simp only [map_smul, map_sum, smul_eq_mul, h] at this
          exact this.symm
        calc (c k m : P) * K.φ k l x
            = ∑ j, K.φ k j x * ∑ i, (N k m l i : P) * K'.φ m i (σ (K.e k j)) := by
              simp [hN, mul_comm]
          _ = ∑ i, (N k m l i : P) * ∑ j, K.φ k j x * K'.φ m i (σ (K.e k j)) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by
              simp only [hxz, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
      choose d hd using hd
      refine ⟨∑ l, (d l : P) • K.e k l,
        S.sum_mem fun l _ ↦ Cover.smul_mem_of_mem (d l).2 (K.e_mem k l), ?_⟩
      rw [MulMemClass.coe_mul, mul_smul, K.smul_eq, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, smul_smul, hd]
    · rintro _ rfl
      exact ⟨x, hx, rfl⟩
  refine hle ?_
  choose p hp using hc
  obtain ⟨q, hq⟩ : ∃ q, ∀ k, p k ≤ q := ⟨Finset.univ.sup p, fun k ↦ Finset.le_sup (Finset.mem_univ k)⟩
  refine (Ideal.eq_top_iff_one _).1 (top_le_iff.1 ?_)
  rw [← Ideal.span_pow_eq_top _ K.span_f (q + 1), Ideal.span_le]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  show K.f k ^ (q + 1) ∈ _
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hp k)
  rw [pow_succ, ← Nat.sub_add_cancel (hq k), pow_add, mul_assoc, ← huv, add_mul]
  refine Ideal.mul_mem_left _ _ (Ideal.add_mem _ ?_ (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hv)))
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hu
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [smul_eq_mul, mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.subset_span ⟨(k, m), rfl⟩))

namespace IsGoodMod

variable {u : Pˣ} {σ : M →ₗ[P] M'} (hσ : IsGoodMod σ (u : P) S S') (hu : (u : P) ∈ A)

include hσ hu in
/-- A section of the target chart is, modulo every power of the coordinate, in the image. -/
theorem exists_add_pow_smul (N : ℕ) {y : M'} (hy : y ∈ S') :
    ∃ x ∈ S, ∃ z ∈ S', y = σ x + (u : P) ^ N • z := by
  induction N generalizing y with
  | zero => exact ⟨0, zero_mem _, y, hy, by simp⟩
  | succ N ih =>
    obtain ⟨x, hx, z, hz, rfl⟩ := ih hy
    obtain ⟨x', hx', z', hz', rfl⟩ := hσ.surjective z hz
    refine ⟨x + (u : P) ^ N • x', ?_, z', hz', ?_⟩
    · exact add_mem hx (Cover.smul_mem_of_mem (pow_mem hu N) hx')
    · rw [map_add, map_smul, smul_add, pow_succ, mul_smul, add_assoc]

include hσ hu in
/-- A section over the chart whose image is divisible by a power of the coordinate is itself
divisible by it. -/
theorem exists_eq_pow_smul (N : ℕ) {x : M} (hx : x ∈ S) {z : M'} (hz : z ∈ S')
    (h : σ x = (u : P) ^ N • z) : ∃ w ∈ S, x = (u : P) ^ N • w ∧ σ w = z := by
  have hinj : ∀ {n : ℕ} {a b : M'}, (u : P) ^ n • a = (u : P) ^ n • b → a = b := fun h ↦
    (u.isUnit.pow _).smul_left_cancel.1 h
  induction N generalizing z with
  | zero => exact ⟨x, hx, by simp, by simpa using h⟩
  | succ N ih =>
    rw [pow_succ, mul_smul] at h
    obtain ⟨w, hw, rfl, hwz⟩ := ih (Cover.smul_mem_of_mem hu hz) h
    obtain ⟨v, hv, rfl⟩ := hσ.injective_mod w hw z hz hwz
    refine ⟨v, hv, by rw [pow_succ, mul_smul], hinj (n := 1) ?_⟩
    rw [pow_one, ← map_smul, hwz]

variable {n : ℕ}

include hσ in
/-- The map is injective on the overlap. -/
theorem injective (C : Chart R u) (hC : C.ring = A) (K : Cover A S n) :
    Function.Injective σ := by
  have hu : (u : P) ∈ A := hC ▸ C.coe_mem
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨N, hN⟩ := K.exists_pow_smul_mem C hC x
  have h0 : (u : P) ^ N • x = 0 := K.eq_zero_of_forall C hC fun m ↦ by
    obtain ⟨w, hw, hw', -⟩ := hσ.exists_eq_pow_smul hu m hN (zero_mem _)
      (by rw [map_smul, hx, smul_zero, smul_zero])
    exact ⟨w, hw, hw'⟩
  exact (u.isUnit.pow N).smul_eq_zero.1 h0

include hσ in
/-- The image and the target chart span the overlap. -/
theorem range_sup_eq_top [Module R M] [Module R M'] [IsScalarTower R P M] [IsScalarTower R P M']
    (C : Chart R u) (hC : C.ring = A) (K' : Cover A S' n) :
    LinearMap.range (σ.restrictScalars R) ⊔ S'.restrictScalars R = ⊤ := by
  have hu : (u : P) ∈ A := hC ▸ C.coe_mem
  refine Submodule.eq_top_iff'.2 fun y ↦ ?_
  obtain ⟨N, hN⟩ := K'.exists_pow_smul_mem C hC y
  obtain ⟨x, -, z, hz, h⟩ := hσ.exists_add_pow_smul hu N hN
  refine Submodule.mem_sup.2 ⟨σ ((↑(u ^ N)⁻¹ : P) • x), ⟨_, rfl⟩, z, hz, ?_⟩
  refine (u.isUnit.pow N).smul_left_cancel.1 ?_
  rw [smul_add, ← map_smul, smul_smul, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_smul,
    Units.val_pow_eq_pow_val, h]

include hσ in
/-- Only sections of the chart go to sections of the chart. -/
theorem mem_of_apply_mem (C : Chart R u) (hC : C.ring = A) (K : Cover A S n) {x : M}
    (hx : σ x ∈ S') : x ∈ S := by
  have hu : (u : P) ∈ A := hC ▸ C.coe_mem
  obtain ⟨N, hN⟩ := K.exists_pow_smul_mem C hC x
  obtain ⟨w, hw, hw', -⟩ := hσ.exists_eq_pow_smul hu N hN hx (map_smul σ _ _)
  rwa [(u.isUnit.pow N).smul_left_cancel.1 hw']

end IsGoodMod

end DetCohomology.Weil
