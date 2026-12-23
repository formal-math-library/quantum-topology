/-
Coordinates of the rows of a torsor in the fraction field of its base.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Rows

/-!
# Coordinates in the function field

Given `n` rows of non-zero volume, Cramer's rule gives every row coordinates in a field containing
the base. The rows of a chart then form a unimodular module.

## Main definitions

* `HopfAlgebra.AffineTorsor.coords`,
  `HopfAlgebra.AffineTorsor.volumeForm`.

## Main results

* `HopfAlgebra.AffineTorsor.volumeForm_coords`.
* `HopfAlgebra.AffineTorsor.isUnimodular_range_mapRows`.
-/

noncomputable section

open Function CurveField AlgebraicSet

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [Field K] [Algebra k K] {n : ℕ} {c : Fin n → Fin n → H}
  (hdet : (Matrix.of c).det = 1) (P : AffineTorsor k H B) (v : Fin n → P.rows c)
  (ψ : B →ₐ[k] K)

/-- The coordinates of a row in `n` given ones, by Cramer's rule. -/
def coords : P.rows c →ₗ[k] Fin n → K where
  toFun w i := ψ (P.volume hdet (update v i w)) / ψ (P.volume hdet v)
  map_add' w w' := funext fun i ↦ by
    simp only [volume_update_add, map_add, add_div, Pi.add_apply]
  map_smul' r w := funext fun i ↦ by
    rw [← algebraMap_smul B r w, volume_update_smul, map_mul, AlgHom.commutes, RingHom.id_apply,
      Pi.smul_apply, Algebra.smul_def r, mul_div_assoc]

/-- The value of the coordinates. -/
theorem coords_apply (w : P.rows c) (i : Fin n) :
    P.coords hdet v ψ w i = ψ (P.volume hdet (update v i w)) / ψ (P.volume hdet v) :=
  rfl

/-- The coordinates are semilinear. -/
theorem coords_smul (b : B) (w : P.rows c) :
    P.coords hdet v ψ (b • w) = ψ b • P.coords hdet v ψ w := funext fun i ↦ by
  rw [coords_apply, volume_update_smul, map_mul, mul_div_assoc]
  rfl

/-- The volume form on coordinates. -/
def volumeForm : (Fin n → K) [⋀^Fin n]→ₗ[K] K :=
  ψ (P.volume hdet v) • Matrix.detRowAlternating

variable (hv : ψ (P.volume hdet v) ≠ 0)

include hv in
/-- The volume of rows is the volume form of their coordinates. -/
theorem volumeForm_coords (u : Fin n → P.rows c) :
    P.volumeForm hdet v ψ (fun a ↦ P.coords hdet v ψ (u a)) = ψ (P.volume hdet u) := by
  set δ := ψ (P.volume hdet v)
  let W : Matrix (Fin n) (Fin n) B := Matrix.of fun a i ↦ P.volume hdet (update v i (u a))
  have hmat : W.map (algebraMap B P) * (Matrix.of fun a b ↦ (v a).1 b) =
      algebraMap B P (P.volume hdet v) • Matrix.of fun a b ↦ (u a).1 b := by
    ext a b
    have h := congrArg (fun x : P.rows c ↦ x.1 b) (P.volume_smul_eq_sum hdet v (u a))
    simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, W]
    simpa only [Algebra.smul_def] using h.symm
  have hB : W.det * P.volume hdet v = P.volume hdet v ^ n * P.volume hdet u := by
    apply P.algebraMap_injective
    have h := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← algebraMap_volume, ← algebraMap_volume] at h
    simpa only [map_mul, map_pow] using h
  have hW : Matrix.of (fun a ↦ P.coords hdet v ψ (u a)) = δ⁻¹ • W.map ψ := by
    ext a i
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, W, coords_apply]
    rw [div_eq_inv_mul]
  have hK : (W.map ψ).det * δ = δ ^ n * ψ (P.volume hdet u) := by
    rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← map_mul, hB, map_mul, map_pow]
  change δ * (Matrix.of fun a ↦ P.coords hdet v ψ (u a)).det = _
  rw [hW, Matrix.det_smul, Fintype.card_fin, mul_left_comm, mul_comm δ, hK, ← mul_assoc,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero n hv), one_mul]

include hv in
/-- A row with no coordinates is zero. -/
theorem coords_injective (hc : FDComod.IsComatrix (k := k) c) (hψ : Function.Injective ψ) :
    Function.Injective (P.coords hdet v ψ) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨m, b, u, hsum⟩ := P.exists_sum_volume hdet hc
  rw [← one_smul B w, ← hsum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_smul, volume_smul_eq_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [hψ (((P.volumeForm_coords hdet v ψ hv _).symm.trans ?_).trans (map_zero ψ).symm), zero_smul]
  exact (P.volumeForm hdet v ψ).map_coord_zero i (by simpa using hw)

variable {P} {φ : B' →ₐ[k] B} {P' : AffineTorsor k H B'} (f : Hom φ P' P)

include hdet in
/-- Restriction of rows to a dense open is injective. -/
theorem Hom.injective_mapRows (hc : FDComod.IsComatrix (k := k) c) (hφ : Function.Injective φ) :
    Function.Injective (f.mapRows (c := c)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨m, b, u, hsum⟩ := P'.exists_sum_volume hdet hc
  rw [← one_smul B' w, ← hsum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_smul, volume_smul_eq_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  have h : P.volume hdet (fun a ↦ f.mapRows (update (u j) i w a)) = 0 := by
    apply P.algebraMap_injective
    rw [map_zero, algebraMap_volume]
    refine Matrix.det_eq_zero_of_row_eq_zero i fun b ↦ ?_
    rw [Matrix.of_apply, update_self, hw]
    rfl
  rw [Hom.volume_mapRows] at h
  rw [hφ (h.trans (map_zero φ).symm), zero_smul]

include hv in
/-- The rows of a chart are a unimodular module whose localisation is that of the overlap. -/
theorem isUnimodular_range_mapRows (hc : FDComod.IsComatrix (k := k) c) {t : K}
    (hreg : ∀ z, z ∈ Set.range (fun b ↦ ψ (φ b)) ↔ IsRegularAway k t z)
    (hpow : ∀ a : B, ∃ N : ℕ, IsRegularAway k t (t ^ N * ψ a))
    (hinv : ∃ s : B, ψ s * t = 1) :
    IsUnimodular t (P.volumeForm hdet v ψ)
        (LinearMap.range (P.coords hdet v ψ ∘ₗ f.mapRows)) ∧
      ∀ e, e ∈ LinearMap.range (P.coords hdet v ψ) ↔
        ∃ N : ℕ, t ^ N • e ∈ LinearMap.range (P.coords hdet v ψ ∘ₗ f.mapRows) := by
  set Φ := P.coords hdet v ψ
  set E' := LinearMap.range (Φ ∘ₗ f.mapRows)
  have hsmul : ∀ z, IsRegularAway k t z → ∀ w ∈ E', z • w ∈ E' := by
    rintro z hz _ ⟨w, rfl⟩
    obtain ⟨b, rfl⟩ := (hreg z).2 hz
    exact ⟨b • w, by
      rw [LinearMap.comp_apply, f.mapRows_smul, coords_smul, LinearMap.comp_apply]⟩
  have hvol : ∀ u : Fin n → P'.rows c,
      P.volumeForm hdet v ψ (fun a ↦ Φ (f.mapRows (u a))) = ψ (φ (P'.volume hdet u)) := fun u ↦ by
    rw [P.volumeForm_coords hdet v ψ hv fun a ↦ f.mapRows (u a), Hom.volume_mapRows]
  obtain ⟨m, b, u, hsum⟩ := P'.exists_sum_volume hdet hc
  refine ⟨⟨hsmul, fun w hw ↦ ?_, m, fun j ↦ ψ (φ (b j)), fun j i ↦ Φ (f.mapRows (u j i)),
    fun j ↦ (hreg _).1 ⟨_, rfl⟩, fun j i ↦ ⟨_, rfl⟩, ?_⟩, fun e ↦ ⟨?_, ?_⟩⟩
  · choose w' hw' using hw
    obtain rfl : w = fun a ↦ Φ (f.mapRows (w' a)) := funext fun a ↦ (hw' a).symm
    exact hvol w' ▸ (hreg _).1 ⟨_, rfl⟩
  · simp only [hvol]
    simp only [← map_mul, ← map_sum, hsum, map_one]
  · rintro ⟨w, rfl⟩
    let S : AddSubmonoid (P.rows c) :=
      { carrier := {w | ∃ N : ℕ, t ^ N • Φ w ∈ E'}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun {x y} hx hy ↦ by
          obtain ⟨N, hN⟩ := hx
          obtain ⟨M, hM⟩ := hy
          have ht : ∀ L : ℕ, IsRegularAway k t (t ^ L) := fun L x hx ↦ pow_mem hx L
          refine ⟨N + M, ?_⟩
          rw [map_add, smul_add]
          refine add_mem ?_ ?_
          · rw [pow_add, mul_comm, mul_smul]
            exact hsmul _ (ht M) _ hN
          · rw [pow_add, mul_smul]
            exact hsmul _ (ht N) _ hM }
    change w ∈ S
    rw [← one_smul B w, ← map_one φ, ← hsum, map_sum, Finset.sum_smul]
    refine S.sum_mem fun j _ ↦ ?_
    rw [map_mul, ← f.volume_mapRows hdet, mul_smul, volume_smul_eq_sum, Finset.smul_sum]
    refine S.sum_mem fun i _ ↦ ?_
    rw [smul_smul]
    obtain ⟨N, hN⟩ := hpow (φ (b j) * P.volume hdet
      (update (fun a ↦ f.mapRows (u j a)) i w))
    refine ⟨N, ?_⟩
    rw [coords_smul, smul_smul]
    exact hsmul _ hN _ ⟨_, rfl⟩
  · rintro ⟨N, w, hw⟩
    obtain ⟨s, hs⟩ := hinv
    refine ⟨s ^ N • f.mapRows w, ?_⟩
    rw [coords_smul, ← LinearMap.comp_apply, hw, smul_smul, map_pow, ← mul_pow, hs, one_pow,
      one_smul]

end HopfAlgebra.AffineTorsor
