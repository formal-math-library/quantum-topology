/-
The index of a singularity of a generic map is well defined.
-/
import Canon.Geometry.Manifold.GenericMap.SingularityIndex
import Canon.Lemmas.ComplementaryLemmas.GenericMap.SwallowtailSigns
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The index of a singularity is unique

The index of a singularity is read in coordinates of the source and of the target in which the map
is in normal form. At an interior point of the source, all these coordinates give the same index.

* `ComplementaryLemmas.SingularityIndex.index_unique`: the index does not depend on the coordinates.
* `ComplementaryLemmas.SingularityIndex.eventually_iff_of_reads`: two normal forms of one map take
  corresponding values at several points.
-/

open Set Filter Function GenericMap
open scoped Manifold Topology ContDiff

namespace ComplementaryLemmas.SingularityIndex

variable {n : ℕ}

theorem tendsto_of_sq {α : Type*} {l : Filter α} {x : α → ℝ}
    (h : Tendsto (fun t => x t ^ 2) l (𝓝 0)) : Tendsto x l (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero x).2 ?_
  simpa [Real.sqrt_sq_eq_abs, comp_def] using h.sqrt

/-- A map that changes one coordinate only is near the origin only at points near the origin, if
this holds for the coordinate that it changes. -/
theorem comap_update_le {c : Fin n} {h : (Fin n → ℝ) → ℝ}
    (H : ∀ l : Filter (Fin n → ℝ), (∀ j, j ≠ c → Tendsto (fun z => z j) l (𝓝 0)) →
      Tendsto h l (𝓝 0) → Tendsto (fun z => z c) l (𝓝 0)) :
    comap (fun z => update z c (h z)) (𝓝 0) ≤ 𝓝 0 := by
  have hN : ∀ j, Tendsto (fun z => update z c (h z) j) (comap (fun z => update z c (h z)) (𝓝 0))
      (𝓝 0) := fun j => ((continuous_apply j).tendsto' (0 : Fin n → ℝ) 0 rfl).comp tendsto_comap
  have h1 : ∀ j, j ≠ c → Tendsto (fun z : Fin n → ℝ => z j)
      (comap (fun z => update z c (h z)) (𝓝 0)) (𝓝 0) := fun j hj => by simpa [hj] using hN j
  refine tendsto_id'.1 (tendsto_pi_nhds.2 fun j => ?_)
  rcases eq_or_ne j c with rfl | hj
  · exact H _ h1 (by simpa using hN j)
  · exact h1 j hj

theorem comap_fold_le {e : ℝ} (he : e = 1 ∨ e = -1) :
    comap (fun z : Fin (n + 1) → ℝ => update z 0 (e * z 0 ^ 2)) (𝓝 0) ≤ 𝓝 0 := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine comap_update_le fun l _ h => tendsto_of_sq ?_
  refine (mul_zero e ▸ h.const_mul e).congr fun z => ?_
  linear_combination z 0 ^ 2 * hee

theorem comap_cusp_le (e : ℝ) :
    comap (fun z : Fin (n + 2) → ℝ => update z 0 (z 0 ^ 3 + e * z 0 * z 1)) (𝓝 0) ≤ 𝓝 0 :=
  comap_update_le fun l h1 h => tendsto_root le_rfl h
    (mul_zero (-e) ▸ (h1 1 one_ne_zero).const_mul (-e)) tendsto_const_nhds fun z => by ring

/-- The 2D Morse singularity and its relatives are near the origin only at points near it. -/
theorem comap_square_le {e : ℝ} (he : e = 1 ∨ e = -1) {g : (Fin (n + 2) → ℝ) → ℝ}
    (hg : ∀ z t, g (update z 1 t) = g z) (hgc : Continuous g) (hg0 : g 0 = 0) :
    comap (fun z => update z 1 (e * z 1 ^ 2 + g z)) (𝓝 0) ≤ 𝓝 0 := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine comap_update_le fun l h1 h => tendsto_of_sq ?_
  have h2 : Tendsto (fun z : Fin (n + 2) → ℝ => update z 1 (0 : ℝ)) l (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    rcases eq_or_ne j 1 with rfl | hj
    · simpa using tendsto_const_nhds
    · simpa [hj] using h1 j hj
  have h3 : Tendsto g l (𝓝 0) := ((hgc.tendsto' 0 0 hg0).comp h2).congr fun z => hg z 0
  have h4 : Tendsto (fun z : Fin (n + 2) → ℝ => e * (e * z 1 ^ 2 + g z - g z)) l (𝓝 0) := by
    simpa using (h.sub h3).const_mul e
  refine h4.congr fun z => ?_
  linear_combination z 1 ^ 2 * hee

theorem comap_tail_le {a : ℝ} (ha : a = 1 ∨ a = -1) (b : ℝ) :
    comap (tail a b) (𝓝 0) ≤ 𝓝 0 := by
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  refine comap_update_le fun l h1 h => tendsto_root (d := 4) (by norm_num)
    (a := fun z => a * (a * z 0 ^ 4 + z 1 * z 0 + b * z 2 * z 0 ^ 2)) (b := fun z => -a * z 1)
    (c := fun z => -(a * b) * z 2) ?_ ?_ ?_ fun z => by linear_combination -z 0 ^ 4 * haa
  · simpa using h.const_mul a
  · simpa using (h1 1 (by decide)).const_mul (-a)
  · simpa using (h1 2 (by decide)).const_mul (-(a * b))

theorem comap_inversion_le (c d : ℝ) :
    comap (fun z : Fin 3 → ℝ => update z 0 (z 0 ^ 3 + c * z 2 * z 0 + d * z 1 ^ 2 * z 0))
      (𝓝 0) ≤ 𝓝 0 := by
  refine comap_update_le fun l h1 h => tendsto_root le_rfl h
    (b := fun z => -(c * z 2 + d * z 1 ^ 2)) ?_ tendsto_const_nhds fun z => by ring
  simpa using (((h1 2 (by decide)).const_mul c).add
    (((h1 1 (by decide)).pow 2).const_mul d)).neg

theorem comap_flip_le (c d : ℝ) :
    comap (fun z : Fin 3 → ℝ => update z 1 (z 1 ^ 3 + c * z 1 * z 0 + d * z 1 ^ 2 * z 2))
      (𝓝 0) ≤ 𝓝 0 := by
  refine comap_update_le fun l h1 h => tendsto_root le_rfl h
    (b := fun z => -(c * z 0)) (c := fun z => -(d * z 2)) ?_ ?_ fun z => by ring
  · simpa using ((h1 0 (by decide)).const_mul c).neg
  · simpa using ((h1 2 (by decide)).const_mul d).neg

/-- Triangular charts have an upper triangular strict derivative with positive diagonal. -/
theorem exists_isUpper {ψ : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ}
    (h : IsTriangularChartAt ψ b) : ∃ D : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      HasStrictFDerivAt ψ (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) b ∧ IsUpper D := by
  obtain ⟨⟨U, hU, hc⟩, ⟨D, hD⟩, htri, hpos⟩ := h
  have hs := (hc.contDiffAt hU).hasStrictFDerivAt (by simp)
  rw [hD.fderiv] at hs hpos
  refine ⟨D, hs, fun i => ⟨hpos i, fun j hij => ?_⟩⟩
  have hl : HasDerivAt (fun s : ℝ => b + s • (Pi.single i 1 : Fin n → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin n → ℝ)).const_add b
  have h1 := hasDerivAt_pi.1 (hD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)) j
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (ψ b j)).congr_of_eventuallyEq (.of_forall
    fun s => htri j _ _ fun k hk => ?_))
  simp [(hij.trans_le hk).ne']

/-- The coordinates of the source in which an index is read. -/
theorem map_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {p : M} (hp : I.IsInteriorPoint p)
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I ∞ M) (hpφ : p ∈ φ.source)
    (e : E ≃L[ℝ] (Fin n → ℝ)) :
    𝓝 (0 : Fin n → ℝ) ≤ map (fun x => e (φ.extend I x - φ.extend I p)) (𝓝 p) ∧
      ∃ V ∈ 𝓝 p, InjOn (fun x => e (φ.extend I x - φ.extend I p)) V := by
  constructor
  · have h1 : I.IsInteriorPoint (φ p) := by
      have h2 := Manifold.isLocalDiffeomorphAt_chart_symm hφ (φ.map_source hpφ)
      refine (h2.isInteriorPoint_iff (by simp)).2 ?_
      rwa [φ.left_inv hpφ]
    have h2 : φ.extend I p ∈ interior (range I) := by
      simpa [ModelWithCorners.IsInteriorPoint, chartAt_self_eq] using h1
    have h3 := φ.map_extend_nhds_of_mem_interior_range hpφ h2
    have h4 := ((Homeomorph.subRight (φ.extend I p)).trans e.toHomeomorph).map_nhds_eq
      (φ.extend I p)
    rw [show ((Homeomorph.subRight (φ.extend I p)).trans e.toHomeomorph) (φ.extend I p) = 0 by
      simp] at h4
    rw [← h4, ← h3, map_map]
    rfl
  · refine ⟨φ.source, φ.open_source.mem_nhds hpφ, fun x hx y hy hxy => ?_⟩
    have h1 := e.injective hxy
    exact (φ.extend I).injOn (by simpa using hx) (by simpa using hy) (sub_left_injective h1)

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p : M}

/-- If a map reads `N` and `N'` near an interior point in smooth coordinates of the source and
charts of the target, then `N` and `N'` take corresponding values at several points. -/
theorem eventually_iff_of_reads (hp : I.IsInteriorPoint p) {f : M → Fin n → ℝ}
    (hf : ContinuousAt f p) {N N' : (Fin n → ℝ) → Fin n → ℝ} (hN : comap N (𝓝 0) ≤ 𝓝 0)
    (hN₀ : N 0 = 0) (hN' : comap N' (𝓝 0) ≤ 𝓝 0) (hN₀' : N' 0 = 0)
    {φ φ' : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I ∞ M)
    (hpφ : p ∈ φ.source) (hφ' : φ' ∈ IsManifold.maximalAtlas I ∞ M) (hpφ' : p ∈ φ'.source)
    {e e' : E ≃L[ℝ] (Fin n → ℝ)} {ψ ψ' : (Fin n → ℝ) → Fin n → ℝ}
    {D D' : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}
    (hD : HasStrictFDerivAt ψ (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (f p))
    (hD' : HasStrictFDerivAt ψ' (D' : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (f p))
    (h : ∀ᶠ x in 𝓝 p, ψ (f x) = N (e (φ.extend I x - φ.extend I p)))
    (h' : ∀ᶠ x in 𝓝 p, ψ' (f x) = N' (e' (φ'.extend I x - φ'.extend I p))) :
    ψ (f p) = 0 ∧ ψ' (f p) = 0 ∧
      ∀ m, ∀ᶠ y in 𝓝 (f p), ψ y ∈ multipleValues N m ↔ ψ' y ∈ multipleValues N' m := by
  have h0 : ψ (f p) = 0 := by simpa [hN₀] using h.self_of_nhds
  have h0' : ψ' (f p) = 0 := by simpa [hN₀'] using h'.self_of_nhds
  obtain ⟨hu, hui⟩ := map_extend hp hφ hpφ e
  obtain ⟨hu', hui'⟩ := map_extend hp hφ' hpφ' e'
  exact ⟨h0, h0', fun m => eventually_mem_multipleValues_iff hf (by simpa using hu) hui
    hD.continuousAt ⟨_, (hD.toOpenPartialHomeomorph ψ).open_source.mem_nhds
      hD.mem_toOpenPartialHomeomorph_source, (hD.toOpenPartialHomeomorph ψ).injOn⟩
    (by simpa [h0] using hN) h (by simpa using hu') hui' hD'.continuousAt
    ⟨_, (hD'.toOpenPartialHomeomorph ψ').open_source.mem_nhds
      hD'.mem_toOpenPartialHomeomorph_source, (hD'.toOpenPartialHomeomorph ψ').injOn⟩
    (by simpa [h0'] using hN') h' m⟩

theorem cast_sign (ε : ℤˣ) : ((ε : ℤ) : ℝ) = 1 ∨ ((ε : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem sign_ext {ε ε' : ℤˣ} (h : ((ε : ℤ) : ℝ) = ((ε' : ℤ) : ℝ)) : ε = ε' :=
  Units.ext (by exact_mod_cast h)

/-- The signs of a 2D Morse singularity are determined. -/
theorem morse_signs {m : ℕ} {χ : OpenPartialHomeomorph (Fin (m + 2) → ℝ) (Fin (m + 2) → ℝ)}
    (hχ : IsTriangularGerm χ) {d e d' e' : ℝ} (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (hd' : d' = 1 ∨ d' = -1) (he' : e' = 1 ∨ e' = -1)
    (h : Relates χ 2 (fun z => update z 1 (e * z 1 ^ 2 + d * z 0 ^ 2))
      fun z => update z 1 (e' * z 1 ^ 2 + d' * z 0 ^ 2)) : d = d' ∧ e = e' := by
  have hg : HasFDerivAt (fun z : Fin (m + 2) → ℝ => d' * z 0 ^ 2)
      (0 : (Fin (m + 2) → ℝ) →L[ℝ] ℝ) 0 :=
    (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (m + 2)) 0).pow 2).const_mul d').congr_fderiv
      (by simp)
  obtain rfl := hχ.square_sign he he' (by simp) (by simp) (by simp) hg (by simp) h
  have h1 := hχ.morse_saddle he he' h
  have h2 := hχ.symm.morse_saddle he' he (h.symm hχ)
  refine ⟨?_, rfl⟩
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> rcases he with rfl | rfl <;>
    first | rfl | (norm_num at h1; done) | norm_num at h2

/-- The signs of a 2D Morse relation are determined. -/
theorem relation_signs {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {e c d e' c' d' : ℝ} (he : e = 1 ∨ e = -1) (hc : c = 1 ∨ c = -1)
    (hd : d = 1 ∨ d = -1) (he' : e' = 1 ∨ e' = -1) (hc' : c' = 1 ∨ c' = -1)
    (hd' : d' = 1 ∨ d' = -1)
    (h : Relates χ 2 (fun z => update z 1 (e * z 1 ^ 2 + (c * z 0 * z 2 + d * z 0 ^ 3)))
      fun z => update z 1 (e' * z 1 ^ 2 + (c' * z 0 * z 2 + d' * z 0 ^ 3))) :
    e = e' ∧ c = c' ∧ d = d' := by
  have hg : HasFDerivAt (fun z : Fin 3 → ℝ => c' * z 0 * z 2 + d' * z 0 ^ 3)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (0 : Fin 3 → ℝ)
    have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) (0 : Fin 3 → ℝ)
    exact (((h0.const_mul c').mul h2).add ((h0.pow 3).const_mul d')).congr_fderiv (by simp)
  obtain rfl := hχ.square_sign (n := 1) he he' (by simp) (by simp) (by simp) hg (by simp) h
  have h1 := hχ.relation_cube he hd he' hd' h
  have h2 := hχ.relation_mixed he hd he' hd' h
  have h3 := hχ.symm.relation_mixed he' hd' he hd (h.symm hχ)
  obtain rfl : d = d' := by rcases he with rfl | rfl <;> linarith
  refine ⟨rfl, ?_, rfl⟩
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | rfl | (norm_num at h2; done) | norm_num at h3

/-- The signs of a cusp inversion are determined. -/
theorem inversion_signs {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {c d c' d' : ℝ} (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hc' : c' = 1 ∨ c' = -1) (hd' : d' = 1 ∨ d' = -1)
    (h : Relates χ 2 (fun z => update z 0 (z 0 ^ 3 + c * z 2 * z 0 + d * z 1 ^ 2 * z 0))
      fun z => update z 0 (z 0 ^ 3 + c' * z 2 * z 0 + d' * z 1 ^ 2 * z 0)) : c = c' ∧ d = d' := by
  refine ⟨hχ.inversion_linear hc hc' h, ?_⟩
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
  · rfl
  · have := hχ.symm.inversion_quadratic (h.symm hχ)
    norm_num at this
  · have := hχ.inversion_quadratic h
    norm_num at this
  · rfl

/-- The signs of a cusp flip are determined. -/
theorem flip_signs {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {c d c' d' : ℝ} (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hc' : c' = 1 ∨ c' = -1) (hd' : d' = 1 ∨ d' = -1)
    (h : Relates χ 2 (fun z => update z 1 (z 1 ^ 3 + c * z 1 * z 0 + d * z 1 ^ 2 * z 2))
      fun z => update z 1 (z 1 ^ 3 + c' * z 1 * z 0 + d' * z 1 ^ 2 * z 2)) : c = c' ∧ d = d' := by
  refine ⟨hχ.flip_linear hc hc' h, ?_⟩
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
  · rfl
  · exact (hχ.flip_quadratic hc' h).elim
  · exact (hχ.symm.flip_quadratic hc (h.symm hχ)).elim
  · rfl

/-- The last blocks of the derivatives of the inverses of two charts have determinants of the same
sign. -/
theorem det_pos_of_mul {C C' A : Matrix (Fin n) (Fin n) ℝ} (h : C = C' * A) {i : Fin n}
    (hA : ∀ l k, l < i → i ≤ k → A l k = 0)
    (hC : 0 < (C.toSquareBlockProp (i ≤ ·)).det) (hC' : 0 < (C'.toSquareBlockProp (i ≤ ·)).det) :
    0 < (A.toSquareBlockProp (i ≤ ·)).det := by
  have h1 : C.toSquareBlockProp (i ≤ ·) =
      C'.toSquareBlockProp (i ≤ ·) * A.toSquareBlockProp (i ≤ ·) := by
    ext j k
    rw [h]
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => i ≤ l) fun l => C' j l * A l k]
    refine add_eq_left.2 (Finset.sum_eq_zero fun l _ => ?_)
    rw [hA _ _ (not_le.1 l.2) k.2, mul_zero]
  rw [h1, Matrix.det_mul] at hC
  exact pos_of_mul_pos_right hC hC'.le

/-- The index of a swallowtail is unique. -/
theorem swallowtail_unique (hp : I.IsInteriorPoint p) {f : M → Fin 3 → ℝ} (hf : ContinuousAt f p)
    {i i' : ℤˣ × ℤˣ} (h : HasIndexAt I SingularityKind.swallowtail i f p)
    (h' : HasIndexAt I SingularityKind.swallowtail i' f p) : i = i' := by
  obtain ⟨φ, hφ, hpφ, e, ψ, ⟨⟨U, hU, hc⟩, D, hD, hdet⟩, h⟩ := h
  obtain ⟨φ', hφ', hpφ', e', ψ', ⟨⟨U', hU', hc'⟩, D', hD', hdet'⟩, h'⟩ := h'
  have hs := (hc.contDiffAt hU).hasStrictFDerivAt (by simp)
  have hs' := (hc'.contDiffAt hU').hasStrictFDerivAt (by simp)
  rw [hD.fderiv] at hs
  rw [hD'.fderiv] at hs'
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := i'
  have hN : ∀ a b : ℤˣ, SingularityKind.swallowtail.normalForm (a, b) =
      tail ((a : ℤ) : ℝ) ((b : ℤ) : ℝ) := fun a b => by
    ext z j; fin_cases j <;> simp [SingularityKind.normalForm, tail]
  rw [hN] at h h'
  have hN0 : ∀ a b : ℝ, tail a b 0 = 0 := fun a b => by simp [tail]
  obtain ⟨h0, h0', hv⟩ := eventually_iff_of_reads hp hf (comap_tail_le (cast_sign a) _) (hN0 _ _)
    (comap_tail_le (cast_sign a') _) (hN0 _ _) hφ hpφ hφ' hpφ' hs hs' h h'
  obtain ⟨χ, -, hχ, hA, hP, -⟩ := exists_germ hs h0 hs' h0'
  have hr : ∀ m, Relates χ m (tail ((a : ℤ) : ℝ) ((b : ℤ) : ℝ))
      (tail ((a' : ℤ) : ℝ) ((b' : ℤ) : ℝ)) :=
    fun m => hP (fun z w => z ∈ multipleValues _ m ↔ w ∈ multipleValues _ m) (hv m)
  set A := D.symm.trans D'
  obtain ⟨k1, k2⟩ := apply_zero_of_relates_tail hχ hA (cast_sign a) (cast_sign a') (cast_sign b')
    (hr 2)
  obtain ⟨k3, k4⟩ := apply_two_of_relates_tail hχ hA (cast_sign a) (cast_sign b) (cast_sign a')
    (cast_sign b') (hr 3)
  -- the orientations decide the remaining signs
  let B : Matrix (Fin 3) (Fin 3) ℝ := .of fun l k => A (Pi.single k 1) l
  have hC : (Matrix.of fun j k => D.symm (Pi.single k 1) j : Matrix (Fin 3) (Fin 3) ℝ) =
      (Matrix.of fun j k => D'.symm (Pi.single k 1) j) * B := by
    ext j k
    have h1 : D.symm (Pi.single k 1) = D'.symm (A (Pi.single k 1)) := by simp [A]
    rw [Matrix.of_apply, h1, IsUpper.apply_eq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hB : ∀ k : Fin 3, k ≠ 0 → B 0 k = 0 := fun k hk => k1 _ (by simp [hk.symm])
  have p0 := det_pos_of_mul hC (i := 0) (fun l k hl => absurd hl (Fin.not_lt_zero l)) (hdet 0)
    (hdet' 0)
  have p1 := det_pos_of_mul hC (i := 1) (fun l k hl hk => by
    obtain rfl : l = 0 := by lia
    exact hB k (by rintro rfl; simp at hk)) (hdet 1) (hdet' 1)
  have p2 := det_pos_of_mul hC (i := 2) (fun l k hl hk => by
    obtain rfl : k = 2 := by lia
    obtain rfl | rfl : l = 0 ∨ l = 1 := by lia
    exacts [hB 2 (by decide), k3]) (hdet 2) (hdet' 2)
  have s2 : Subsingleton {j : Fin 3 // 2 ≤ j} :=
    ⟨fun x y => Subtype.ext (by have := x.2; have := y.2; lia)⟩
  have s0 : Subsingleton {j : Fin 3 // ¬ 1 ≤ j} :=
    ⟨fun x y => Subtype.ext (by have := x.2; have := y.2; lia)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ ⟨2, le_rfl⟩] at p2
  rw [show (B.toSquareBlockProp ((0 : Fin 3) ≤ ·)).det = B.det from
      Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun j => Fin.zero_le j) B,
    Matrix.twoBlockTriangular_det B (1 ≤ ·) (fun l hl k hk => by
      obtain rfl : l = 0 := by lia
      exact hB k (by rintro rfl; simp at hk)),
    Matrix.det_eq_elem_of_subsingleton (B.toSquareBlockProp fun j => ¬ 1 ≤ j) ⟨0, by decide⟩] at p0
  have q0 : 0 < A (Pi.single 0 1) 0 := pos_of_mul_pos_right p0 p1.le
  have q2 : 0 < A (Pi.single 2 1) 2 := p2
  obtain rfl := sign_ext (eq_of_mul_pos (cast_sign a) (cast_sign a')
    (nonneg_of_mul_nonneg_left k2 q0))
  refine Prod.ext rfl (sign_ext (eq_of_mul_pos (cast_sign b) (cast_sign b') ?_))
  have := nonneg_of_mul_nonneg_left k4 q2
  rcases cast_sign a with h | h <;> rw [h] at this <;> linarith

/-- **The index of a singularity is unique.** -/
theorem index_unique (hp : I.IsInteriorPoint p) {f : M → Fin n → ℝ} (hf : ContinuousAt f p)
    {k : SingularityKind n} {i i' : k.Index} (h : HasIndexAt I k i f p)
    (h' : HasIndexAt I k i' f p) : i = i' := by
  by_cases hk : ∀ ψ b, IsTargetChartAt k ψ b → IsTriangularChartAt ψ b
  swap
  · cases k
    case swallowtail => exact swallowtail_unique hp hf h h'
    all_goals exact (hk fun _ _ h => h).elim
  have h₁ := h
  have h₁' := h'
  obtain ⟨φ, hφ, hpφ, e, ψ, hψ, h⟩ := h
  obtain ⟨φ', hφ', hpφ', e', ψ', hψ', h'⟩ := h'
  have key : ∀ {N N' : (Fin n → ℝ) → Fin n → ℝ}, k.normalForm i = N → k.normalForm i' = N' →
      comap N (𝓝 0) ≤ 𝓝 0 → comap N' (𝓝 0) ≤ 𝓝 0 → N 0 = 0 → N' 0 = 0 →
      ∃ χ, IsTriangularGerm χ ∧ ∀ m, Relates χ m N N' := by
    rintro N N' rfl rfl c c' z z'
    obtain ⟨D, hD, hD₁⟩ := exists_isUpper (hk _ _ hψ)
    obtain ⟨D', hD', hD₁'⟩ := exists_isUpper (hk _ _ hψ')
    obtain ⟨h0, h0', hv⟩ := eventually_iff_of_reads hp hf c z c' z' hφ hpφ hφ' hpφ' hD hD' h h'
    obtain ⟨χ, hχ, hP⟩ := IsTriangularGerm.exists_of_charts hD hD₁ (hk _ _ hψ).2.2.1 h0 hD' hD₁'
      (hk _ _ hψ').2.2.1 h0'
    exact ⟨χ, hχ, fun m =>
      hP (fun z w => z ∈ multipleValues _ m ↔ w ∈ multipleValues _ m) (hv m)⟩
  clear hψ hψ' h h'
  cases k
  case localDiffeo₂ | localDiffeo => exact Empty.elim i
  case fold₂ =>
    have hN : ∀ ε : ℤˣ, SingularityKind.fold₂.normalForm ε =
        fun z => update z 0 (((ε : ℤ) : ℝ) * z 0 ^ 2) := fun ε => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm]
    obtain ⟨χ, hχ, hr⟩ := key (hN i) (hN i') (comap_fold_le (cast_sign i))
      (comap_fold_le (cast_sign i')) (by simp) (by simp)
    exact sign_ext (hχ.fold_sign (cast_sign i) (cast_sign i') (hr 2))
  case fold =>
    have hN : ∀ ε : ℤˣ, SingularityKind.fold.normalForm ε =
        fun z => update z 0 (((ε : ℤ) : ℝ) * z 0 ^ 2) := fun ε => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm]
    obtain ⟨χ, hχ, hr⟩ := key (hN i) (hN i') (comap_fold_le (cast_sign i))
      (comap_fold_le (cast_sign i')) (by simp) (by simp)
    exact sign_ext (hχ.fold_sign (cast_sign i) (cast_sign i') (hr 2))
  case cusp₂ =>
    have hN : ∀ ε : ℤˣ, SingularityKind.cusp₂.normalForm ε =
        fun z => update z 0 (z 0 ^ 3 + ((ε : ℤ) : ℝ) * z 0 * z 1) := fun ε => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm]
    obtain ⟨χ, hχ, hr⟩ := key (hN i) (hN i') (comap_cusp_le _) (comap_cusp_le _) (by simp)
      (by simp)
    exact sign_ext (hχ.cusp_sign (cast_sign i) (cast_sign i') (hr 2))
  case cusp =>
    have hN : ∀ ε : ℤˣ, SingularityKind.cusp.normalForm ε =
        fun z => update z 0 (z 0 ^ 3 + ((ε : ℤ) : ℝ) * z 0 * z 1) := fun ε => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm]
    obtain ⟨χ, hχ, hr⟩ := key (hN i) (hN i') (comap_cusp_le _) (comap_cusp_le _) (by simp)
      (by simp)
    exact sign_ext (hχ.cusp_sign (cast_sign i) (cast_sign i') (hr 2))
  case morse₂ =>
    obtain ⟨a, b⟩ : ℤˣ × ℤˣ := i
    obtain ⟨a', b'⟩ : ℤˣ × ℤˣ := i'
    have hN : ∀ a b : ℤˣ, SingularityKind.morse₂.normalForm (a, b) =
        fun z => update z 1 (((b : ℤ) : ℝ) * z 1 ^ 2 + ((a : ℤ) : ℝ) * z 0 ^ 2) := fun a b => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm, add_comm]
    obtain ⟨χ, hχ, hr⟩ := key (hN a b) (hN a' b')
      (comap_square_le (cast_sign b) (by simp) (by fun_prop) (by simp))
      (comap_square_le (cast_sign b') (by simp) (by fun_prop) (by simp)) (by simp) (by simp)
    have h1 := morse_signs hχ (cast_sign a) (cast_sign b) (cast_sign a') (cast_sign b') (hr 2)
    exact Prod.ext (sign_ext h1.1) (sign_ext h1.2)
  case morse2D =>
    obtain ⟨a, b⟩ : ℤˣ × ℤˣ := i
    obtain ⟨a', b'⟩ : ℤˣ × ℤˣ := i'
    have hN : ∀ a b : ℤˣ, SingularityKind.morse2D.normalForm (a, b) =
        fun z => update z 1 (((b : ℤ) : ℝ) * z 1 ^ 2 + ((a : ℤ) : ℝ) * z 0 ^ 2) := fun a b => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm, add_comm]
    obtain ⟨χ, hχ, hr⟩ := key (hN a b) (hN a' b')
      (comap_square_le (n := 1) (cast_sign b) (by simp) (by fun_prop) (by simp))
      (comap_square_le (n := 1) (cast_sign b') (by simp) (by fun_prop) (by simp)) (by simp)
      (by simp)
    have h1 := morse_signs (m := 1) hχ (cast_sign a) (cast_sign b) (cast_sign a') (cast_sign b')
      (hr 2)
    exact Prod.ext (sign_ext h1.1) (sign_ext h1.2)
  case morse2DRelation =>
    obtain ⟨a, b, c⟩ : ℤˣ × ℤˣ × ℤˣ := i
    obtain ⟨a', b', c'⟩ : ℤˣ × ℤˣ × ℤˣ := i'
    have hN : ∀ a b c : ℤˣ, SingularityKind.morse2DRelation.normalForm (a, b, c) =
        fun z => update z 1 (((a : ℤ) : ℝ) * z 1 ^ 2 +
          (((b : ℤ) : ℝ) * z 0 * z 2 + ((c : ℤ) : ℝ) * z 0 ^ 3)) := fun a b c => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm, add_assoc]
    obtain ⟨χ, hχ, hr⟩ := key (hN a b c) (hN a' b' c')
      (comap_square_le (n := 1) (cast_sign a) (by simp) (by fun_prop) (by simp))
      (comap_square_le (n := 1) (cast_sign a') (by simp) (by fun_prop) (by simp)) (by simp)
      (by simp)
    have h1 := relation_signs hχ (cast_sign a) (cast_sign b) (cast_sign c) (cast_sign a')
      (cast_sign b') (cast_sign c') (hr 2)
    exact Prod.ext (sign_ext h1.1) (Prod.ext (sign_ext h1.2.1) (sign_ext h1.2.2))
  case cuspInversion =>
    obtain ⟨a, b⟩ : ℤˣ × ℤˣ := i
    obtain ⟨a', b'⟩ : ℤˣ × ℤˣ := i'
    have hN : ∀ a b : ℤˣ, SingularityKind.cuspInversion.normalForm (a, b) =
        fun z => update z 0 (z 0 ^ 3 + ((a : ℤ) : ℝ) * z 2 * z 0 +
          ((b : ℤ) : ℝ) * z 1 ^ 2 * z 0) := fun a b => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm]
    obtain ⟨χ, hχ, hr⟩ := key (hN a b) (hN a' b') (comap_inversion_le _ _)
      (comap_inversion_le _ _) (by simp) (by simp)
    have h1 := inversion_signs hχ (cast_sign a) (cast_sign b) (cast_sign a') (cast_sign b') (hr 2)
    exact Prod.ext (sign_ext h1.1) (sign_ext h1.2)
  case cuspFlip =>
    obtain ⟨a, b⟩ : ℤˣ × ℤˣ := i
    obtain ⟨a', b'⟩ : ℤˣ × ℤˣ := i'
    have hN : ∀ a b : ℤˣ, SingularityKind.cuspFlip.normalForm (a, b) =
        fun z => update z 1 (z 1 ^ 3 + ((a : ℤ) : ℝ) * z 1 * z 0 +
          ((b : ℤ) : ℝ) * z 1 ^ 2 * z 2) := fun a b => by
      ext z j; fin_cases j <;> simp [SingularityKind.normalForm]
    obtain ⟨χ, hχ, hr⟩ := key (hN a b) (hN a' b') (comap_flip_le _ _)
      (comap_flip_le _ _) (by simp) (by simp)
    have h1 := flip_signs hχ (cast_sign a) (cast_sign b) (cast_sign a') (cast_sign b') (hr 2)
    exact Prod.ext (sign_ext h1.1) (sign_ext h1.2)
  case swallowtail => exact swallowtail_unique hp hf h₁ h₁'

end Unique

end ComplementaryLemmas.SingularityIndex
