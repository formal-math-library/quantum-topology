/-
Five points on an affine piece of a piecewise linear homeomorphism: independence of their images,
continuity of the coordinates, and two pieces on either side of a common facet.
-/
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Affine pieces of piecewise linear homeomorphisms

## Main results

* `Geometry.SimplicialComplex.PLEquiv.continuous_image_apply`: the coordinates of the image
  depend continuously on the point.
* `Geometry.SimplicialComplex.PLEquiv.exists_segment_piece`: a segment starts inside one affine
  piece with its image in one face.
* `Geometry.SimplicialComplex.PLEquiv.eq_zero_of_sum_smul_image_eq_zero`: independent points of
  one affine piece have independent images.
* `Geometry.SimplicialComplex.PLEquiv.det_mul_det_neg`: two affine pieces that share a facet and
  have their images in one simplex lie on opposite sides of the image of that facet.
-/

open Filter Topology Matrix Geometry.SimplicialComplex

noncomputable section

/-- Convex weights any `d + 1` distinct of which are independent. -/
theorem exists_seq_mem_stdSimplex_det_ne_zero (d : ℕ) :
    ∃ v : ℕ → Fin (d + 1) → ℝ, (∀ k, v k ∈ _root_.stdSimplex ℝ (Fin (d + 1))) ∧
      ∀ a : Fin (d + 1) → ℕ, Function.Injective a →
        (Matrix.of fun k i => v (a k) i).det ≠ 0 := by
  let S : ℕ → ℝ := fun k => ∑ i : Fin (d + 1), ((k : ℝ) + 1) ^ (i : ℕ)
  have hS : ∀ k, 0 < S k := fun k =>
    Finset.sum_pos (fun i _ => pow_pos (by positivity) _) Finset.univ_nonempty
  refine ⟨fun k i => (S k)⁻¹ * ((k : ℝ) + 1) ^ (i : ℕ), fun k =>
    ⟨fun i => (mul_pos (inv_pos.2 (hS k)) (pow_pos (by positivity) _)).le, by
      simp only [← Finset.mul_sum]; exact inv_mul_cancel₀ (hS k).ne'⟩, fun a ha => ?_⟩
  have : (Matrix.of fun k i => (S (a k))⁻¹ * ((a k : ℝ) + 1) ^ ((i : Fin (d + 1)) : ℕ)) =
      Matrix.diagonal (fun k => (S (a k))⁻¹) *
        Matrix.vandermonde fun k => ((a k : ℕ) : ℝ) + 1 := by
    ext k i
    simp [Matrix.vandermonde]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (inv_pos.2 (hS _)).ne') ?_
  rw [Matrix.det_vandermonde_ne_zero_iff]
  exact fun k k' h => ha (by simpa using h)

/-- The corners of a simplex moved towards one of its points stay convex weights and stay
independent. -/
theorem mem_stdSimplex_det_shrink_ne_zero {d : ℕ} {w : Fin d → ℝ}
    (hw : w ∈ _root_.stdSimplex ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ i, (fun j => (1 - ε) * w j + if i = j then ε else 0) ∈ _root_.stdSimplex ℝ (Fin d)) ∧
      (Matrix.of fun i j => (1 - ε) * w j + if i = j then ε else 0).det ≠ 0 := by
  refine ⟨fun i => ⟨fun j => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2]⟩,
    fun h0 => ?_⟩
  · have := mul_nonneg (sub_nonneg.2 hε1) (hw.1 j)
    dsimp only
    split_ifs <;> linarith
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have h : ∀ j, (∑ i, c i) * ((1 - ε) * w j) + c j * ε = 0 := fun j => by
    refine Eq.trans ?_ (congrFun hc j)
    simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  have hs : ∑ i, c i = 0 := by
    have h' := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) => h j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.2, ← Finset.sum_mul] at h'
    linarith
  exact hc0 (funext fun j => by simpa [hs, hε.ne'] using h j)

/-- A determinant whose last column is zero outside the last row. -/
theorem Matrix.det_of_last_column_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (h : ∀ i, M (Fin.castSucc i) (Fin.last d) = 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det * M (Fin.last d) (Fin.last d) := by
  rw [Matrix.det_succ_column M (Fin.last d), Fin.sum_univ_castSucc]
  simp [h, Fin.succAbove_last, mul_comm]

namespace Geometry.SimplicialComplex

variable {n m k : ℕ} {P : PreAbstractSimplicialComplex (Fin n)}
  {Q : PreAbstractSimplicialComplex (Fin m)}

/-- A point of a closed face from its barycentric coordinates. -/
def facePoint {s : Finset (Fin n)} (hs : s ∈ P.faces) (φ : Fin k → Fin n) (hφ : ∀ i, φ i ∈ s)
    (w : _root_.stdSimplex ℝ (Fin k)) : (onFinsupp (𝕜 := ℝ) P).space :=
  ⟨∑ i, w.1 i • Finsupp.single (φ i) 1, mem_space_iff.2
    ⟨_, (image_single_mem_faces_onFinsupp _ s).2 hs,
      (convex_convexHull ℝ _).sum_mem (fun i _ => w.2.1 i) w.2.2 fun i _ =>
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hφ i)))⟩⟩

theorem facePoint_apply {s : Finset (Fin n)} (hs : s ∈ P.faces) {φ : Fin k → Fin n}
    (hφ : ∀ i, φ i ∈ s) (w : _root_.stdSimplex ℝ (Fin k)) (v : Fin n) :
    (facePoint hs φ hφ w : Fin n →₀ ℝ) v = ∑ i, if φ i = v then w.1 i else 0 := by
  simp [facePoint, Finsupp.single_apply]

theorem facePoint_apply_self {s : Finset (Fin n)} (hs : s ∈ P.faces) {φ : Fin k → Fin n}
    (hφ : ∀ i, φ i ∈ s) (hinj : Function.Injective φ) (w : _root_.stdSimplex ℝ (Fin k))
    (j : Fin k) : (facePoint hs φ hφ w : Fin n →₀ ℝ) (φ j) = w.1 j := by
  rw [facePoint_apply, Finset.sum_eq_single j (fun i _ hij => if_neg fun h => hij (hinj h))
    (by simp), if_pos rfl]

theorem continuous_facePoint_apply {s : Finset (Fin n)} (hs : s ∈ P.faces) {φ : Fin k → Fin n}
    (hφ : ∀ i, φ i ∈ s) (v : Fin n) :
    Continuous fun w => (facePoint hs φ hφ w : Fin n →₀ ℝ) v := by
  simp only [facePoint_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact (continuous_apply i).comp continuous_subtype_val
  · exact continuous_const

/-- The points of `A` sent into the convex hull of a finite set by a map with continuous
coordinates form a closed set. -/
theorem isClosed_preimage_convexHull {A : Type*} [TopologicalSpace A] {s : Finset (Fin n →₀ ℝ)}
    {f : A → Fin n →₀ ℝ} (hf : ∀ v, Continuous fun a => f a v) :
    IsClosed (f ⁻¹' convexHull ℝ (s : Set (Fin n →₀ ℝ))) := by
  let φ : (Fin n →₀ ℝ) →ₗ[ℝ] Fin n → ℝ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).toLinearMap
  have h : f ⁻¹' convexHull ℝ (s : Set (Fin n →₀ ℝ)) =
      (φ ∘ f) ⁻¹' convexHull ℝ (φ '' (s : Set (Fin n →₀ ℝ))) := by
    have hφ : Function.Injective φ := fun a b hab =>
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).injective hab
    rw [← φ.image_convexHull, Set.preimage_comp, Set.preimage_image_eq _ hφ]
  rw [h]
  exact ((s.finite_toSet.image φ).isClosed_convexHull (𝕜 := ℝ)).preimage
    (continuous_pi fun v => hf v)

namespace PLEquiv

variable (e : PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q))

/-- The coordinates of the image depend continuously on the point. -/
theorem continuous_image_apply {A : Type*} [TopologicalSpace A]
    {f : A → (onFinsupp (𝕜 := ℝ) P).space}
    (hf : ∀ v, Continuous fun a => (f a : Fin n →₀ ℝ) v) (v : Fin m) :
    Continuous fun a => (e.toEquiv (f a) : Fin m →₀ ℝ) v := by
  obtain ⟨-, T, hT, hTP, hg⟩ := e.isPLMap_toFun
  have := hT.to_subtype
  refine (locallyFinite_of_finite fun σ : T.faces =>
    (fun a => (f a : Fin n →₀ ℝ)) ⁻¹' convexHull ℝ (σ.1 : Set (Fin n →₀ ℝ))).continuous ?_
      (fun σ => isClosed_preimage_convexHull hf) fun σ => ?_
  · refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨σ, hσ, ha⟩ := mem_space_iff.1 (hTP.symm ▸ (f a).2 : (f a : Fin n →₀ ℝ) ∈ T.space)
    exact Set.mem_iUnion.2 ⟨⟨σ, hσ⟩, ha⟩
  · obtain ⟨g, hg⟩ := hg σ.1 σ.2
    let φ := Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply v).comp (g.linear.comp φ.symm.toLinearMap)
    have hc : Continuous fun a => L (fun u => (f a : Fin n →₀ ℝ) u) + g 0 v :=
      (L.continuous_of_finiteDimensional.comp (continuous_pi hf)).add continuous_const
    refine hc.continuousOn.congr fun a ha => ?_
    have hga : g (f a : Fin n →₀ ℝ) = g.linear (f a : Fin n →₀ ℝ) + g 0 := congrFun g.decomp _
    have hφ : φ.symm (fun u => (f a : Fin n →₀ ℝ) u) = f a := φ.symm_apply_apply _
    show (e.toEquiv (f a) : Fin m →₀ ℝ) v = _
    rw [show (e.toEquiv (f a) : Fin m →₀ ℝ) = g (f a) from hg (f a) ha, hga]
    simp [L, hφ]

/-- On points of one piece, a piecewise linear map sends convex combinations to the same
combinations of the images. -/
theorem image_sum_smul {σ : Finset (Fin n →₀ ℝ)}
    (hσ : ∃ g : (Fin n →₀ ℝ) →ᵃ[ℝ] Fin m →₀ ℝ, ∀ x : (onFinsupp (𝕜 := ℝ) P).space,
      (x : Fin n →₀ ℝ) ∈ convexHull ℝ (σ : Set (Fin n →₀ ℝ)) → (e.toEquiv x : Fin m →₀ ℝ) = g x)
    {ι : Type*} [Fintype ι] {p : ι → (onFinsupp (𝕜 := ℝ) P).space}
    (hp : ∀ i, (p i : Fin n →₀ ℝ) ∈ convexHull ℝ (σ : Set (Fin n →₀ ℝ)))
    {w : ι → ℝ} (hw : w ∈ _root_.stdSimplex ℝ ι) {x : (onFinsupp (𝕜 := ℝ) P).space}
    (hx : (x : Fin n →₀ ℝ) = ∑ i, w i • (p i : Fin n →₀ ℝ)) :
    (e.toEquiv x : Fin m →₀ ℝ) = ∑ i, w i • (e.toEquiv (p i) : Fin m →₀ ℝ) := by
  obtain ⟨g, hg⟩ := hσ
  have hlin : ∀ z, g z = g.linear z + g 0 := fun z => congrFun g.decomp z
  rw [hg x (hx ▸ (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hp i),
    Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (hg (p i) (hp i)), hx, hlin]
  simp only [hlin (p _ : Fin n →₀ ℝ), map_sum, map_smul, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, hw.2, one_smul]

/-- Independent points of a face on whose hull the map is affine have independent images. -/
theorem eq_zero_of_sum_smul_image_eq_zero {p : Fin k → (onFinsupp (𝕜 := ℝ) P).space}
    {s : Finset (Fin n)} (hs : s ∈ P.faces) (hps : ∀ i, ∀ v ∉ s, (p i : Fin n →₀ ℝ) v = 0)
    (haff : ∀ w ∈ _root_.stdSimplex ℝ (Fin k), ∀ x : (onFinsupp (𝕜 := ℝ) P).space,
      (x : Fin n →₀ ℝ) = ∑ i, w i • (p i : Fin n →₀ ℝ) →
        (e.toEquiv x : Fin m →₀ ℝ) = ∑ i, w i • (e.toEquiv (p i) : Fin m →₀ ℝ))
    (hp : ∀ c : Fin k → ℝ, ∑ i, c i • (p i : Fin n →₀ ℝ) = 0 → c = 0)
    {c : Fin k → ℝ} (hc : ∑ i, c i • (e.toEquiv (p i) : Fin m →₀ ℝ) = 0) : c = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact funext fun i => i.elim0
  have hc1 : ∑ i, c i = 0 := by
    have := congrArg (fun z : Fin m →₀ ℝ => ∑ u, z u) hc
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at this
    rw [Finset.sum_comm] at this
    simpa only [← Finset.mul_sum, (sum_eq_one_of_mem_space_onFinsupp (e.toEquiv _).2).2,
      mul_one] using this
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let ε : ℝ := ((k : ℝ) * (1 + ∑ i, |c i|))⁻¹
  have hε : 0 < ε := inv_pos.2 (by positivity)
  let w₀ : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  let w₁ : Fin k → ℝ := fun i => (k : ℝ)⁻¹ + ε * c i
  have hw₀ : w₀ ∈ _root_.stdSimplex ℝ (Fin k) :=
    ⟨fun _ => (inv_pos.2 hkR).le, by simp [w₀, hkR.ne']⟩
  have hw₁ : w₁ ∈ _root_.stdSimplex ℝ (Fin k) := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : |c i| ≤ 1 + ∑ j, |c j| := by
        linarith [Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)]
      have h2 : ε * |c i| ≤ (k : ℝ)⁻¹ := by
        rw [show (k : ℝ)⁻¹ = ε * (1 + ∑ j, |c j|) by
          have : (1 + ∑ j, |c j|) ≠ 0 := by positivity
          simp only [ε]; field_simp]
        exact mul_le_mul_of_nonneg_left h1 hε.le
      show 0 ≤ (k : ℝ)⁻¹ + ε * c i
      nlinarith [neg_abs_le (c i), abs_nonneg (c i)]
    · simp [w₁, Finset.sum_add_distrib, ← Finset.mul_sum, hc1, hkR.ne']
  have hmem : ∀ w ∈ _root_.stdSimplex ℝ (Fin k),
      ∑ i, w i • (p i : Fin n →₀ ℝ) ∈ (onFinsupp (𝕜 := ℝ) P).space := fun w hw => by
    refine mem_space_iff.2 ⟨_, (image_single_mem_faces_onFinsupp _ s).2 hs,
      (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => ?_⟩
    have hy := sum_eq_one_of_mem_space_onFinsupp (p i).2
    exact (mem_convexHull_image_single s _).2 ⟨hy.1,
      (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hps i v hv).trans hy.2, hps i⟩
  have hz : (⟨_, hmem w₁ hw₁⟩ : (onFinsupp (𝕜 := ℝ) P).space) = ⟨_, hmem w₀ hw₀⟩ :=
    e.toEquiv.injective (Subtype.ext (by
      rw [haff w₁ hw₁ ⟨_, hmem w₁ hw₁⟩ rfl, haff w₀ hw₀ ⟨_, hmem w₀ hw₀⟩ rfl]
      simp only [w₁, w₀, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hc,
        smul_zero, add_zero]))
  have hz' := congrArg Subtype.val hz
  simp only [w₁, w₀, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
    add_eq_left, smul_eq_zero, hε.ne', false_or] at hz'
  exact hp c hz'

/-- Points with a nonzero determinant of coordinates are independent. -/
theorem eq_zero_of_sum_smul_eq_zero_of_det {p : Fin k → Fin n →₀ ℝ} {φ : Fin k → Fin n}
    (hdet : (Matrix.of fun i j => p i (φ j)).det ≠ 0) {c : Fin k → ℝ}
    (hc : ∑ i, c i • p i = 0) : c = 0 := by
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => ?_)
  simpa [Matrix.vecMul, dotProduct] using congrArg (fun z : Fin n →₀ ℝ => z (φ j)) hc

/-- Independent points that vanish outside a set need as many coordinates there. -/
theorem le_card_of_indep {y : Fin k → Fin m →₀ ℝ} {F : Finset (Fin m)}
    (hy : ∀ i, ∀ v ∉ F, y i v = 0) (h : ∀ c : Fin k → ℝ, ∑ i, c i • y i = 0 → c = 0) :
    k ≤ F.card := by
  have hli : LinearIndependent ℝ fun i (u : F) => y i u := Fintype.linearIndependent_iff.2
    fun c hc i => congrFun (h c (Finsupp.ext fun u => ?_)) i
  · simpa using hli.fintype_card_le_finrank
  · by_cases hu : u ∈ F
    · simpa using congrFun hc ⟨u, hu⟩
    · simp [hy _ u hu]

/-- Independent points that vanish outside as many coordinates have a nonzero determinant. -/
theorem det_ne_zero_of_indep {y : Fin k → Fin m →₀ ℝ} {ψ : Fin k → Fin m}
    (hy : ∀ i v, (∀ j, ψ j ≠ v) → y i v = 0)
    (h : ∀ c : Fin k → ℝ, ∑ i, c i • y i = 0 → c = 0) :
    (Matrix.of fun i j => y i (ψ j)).det ≠ 0 := fun h0 => by
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hc0 (h c (Finsupp.ext fun v => ?_))
  by_cases hv : ∃ j, ψ j = v
  · obtain ⟨j, rfl⟩ := hv
    simpa [Matrix.vecMul, dotProduct] using congrFun hc j
  · simp [hy _ v (not_exists.1 hv)]

/-- A segment in a closed face starts inside one piece, with its image in one face. -/
theorem exists_segment_piece {T : Geometry.SimplicialComplex ℝ (Fin n →₀ ℝ)}
    (hT : T.faces.Finite) (hTP : T.space = (onFinsupp (𝕜 := ℝ) P).space) {s : Finset (Fin n)}
    (hs : s ∈ P.faces) {x c : (onFinsupp (𝕜 := ℝ) P).space}
    (hx : ∀ v ∉ s, (x : Fin n →₀ ℝ) v = 0) (hc : ∀ v ∉ s, (c : Fin n →₀ ℝ) v = 0) :
    ∃ (σ : T.faces) (F : Q.faces) (h : ℝ) (z : (onFinsupp (𝕜 := ℝ) P).space), 0 < h ∧
      (z : Fin n →₀ ℝ) = (1 - h) • (x : Fin n →₀ ℝ) + h • (c : Fin n →₀ ℝ) ∧
      (x : Fin n →₀ ℝ) ∈ convexHull ℝ (σ.1 : Set (Fin n →₀ ℝ)) ∧
      (z : Fin n →₀ ℝ) ∈ convexHull ℝ (σ.1 : Set (Fin n →₀ ℝ)) ∧
      (∀ v ∉ F.1, (e.toEquiv x : Fin m →₀ ℝ) v = 0) ∧
      ∀ v ∉ F.1, (e.toEquiv z : Fin m →₀ ℝ) v = 0 := by
  have hface : ∀ y : (onFinsupp (𝕜 := ℝ) P).space, (∀ v ∉ s, (y : Fin n →₀ ℝ) v = 0) →
      (y : Fin n →₀ ℝ) ∈ convexHull ℝ
        ((s.image fun i => Finsupp.single i (1 : ℝ)) : Set (Fin n →₀ ℝ)) := fun y hy =>
    (mem_convexHull_image_single s _).2 ⟨(sum_eq_one_of_mem_space_onFinsupp y.2).1,
      (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hy v hv).trans
        (sum_eq_one_of_mem_space_onFinsupp y.2).2, hy⟩
  let z : Set.Icc (0 : ℝ) 1 → (onFinsupp (𝕜 := ℝ) P).space := fun u =>
    ⟨(1 - u.1) • (x : Fin n →₀ ℝ) + u.1 • (c : Fin n →₀ ℝ), mem_space_iff.2
      ⟨_, (image_single_mem_faces_onFinsupp _ s).2 hs,
        (convex_convexHull ℝ _) (hface x hx) (hface c hc) (sub_nonneg.2 u.2.2) u.2.1 (by ring)⟩⟩
  have hz : ∀ v, Continuous fun u => (z u : Fin n →₀ ℝ) v := fun v => by
    simp only [z, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    fun_prop
  let u : ℕ → Set.Icc (0 : ℝ) 1 := fun j => ⟨1 / ((j : ℝ) + 1), by positivity,
    (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩
  have hsel : ∀ j, ∃ σF : T.faces × Q.faces,
      (z (u j) : Fin n →₀ ℝ) ∈ convexHull ℝ (σF.1.1 : Set (Fin n →₀ ℝ)) ∧
        ∀ v ∉ σF.2.1, (e.toEquiv (z (u j)) : Fin m →₀ ℝ) v = 0 := fun j => by
    obtain ⟨σ, hσ, hj⟩ := mem_space_iff.1
      (hTP.symm ▸ (z (u j)).2 : (z (u j) : Fin n →₀ ℝ) ∈ T.space)
    obtain ⟨F, hF, -, -, hF0⟩ := (mem_space_onFinsupp _ _).1 (e.toEquiv (z (u j))).2
    exact ⟨(⟨σ, hσ⟩, ⟨F, hF⟩), hj, hF0⟩
  choose key hkey using hsel
  have := hT.to_subtype
  obtain ⟨⟨σ, F⟩, hinf⟩ := Finite.exists_infinite_fiber key
  let ι := Infinite.natEmbedding (key ⁻¹' {(σ, F)})
  have hkι : ∀ j, key (ι j).1 = (σ, F) := fun j => (ι j).2
  let Z := {w : Set.Icc (0 : ℝ) 1 | (z w : Fin n →₀ ℝ) ∈ convexHull ℝ (σ.1 : Set (Fin n →₀ ℝ)) ∧
    ∀ v, v ∉ F.1 → (e.toEquiv (z w) : Fin m →₀ ℝ) v = 0}
  have hZ : IsClosed Z := by
    simp only [Z, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_preimage_convexHull hz).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (e.continuous_image_apply hz v) continuous_const)
  have hmem : ∀ j, u (ι j).1 ∈ Z := fun j => by
    have h := hkey (ι j).1
    rwa [hkι j] at h
  have hlim : Tendsto (fun j => u (ι j).1) atTop (𝓝 ⟨0, le_rfl, zero_le_one⟩) :=
    tendsto_subtype_rng.2 ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Function.Injective.nat_tendsto_atTop fun a b h => ι.injective (Subtype.ext h)))
  obtain ⟨h0, h0F⟩ := hZ.mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hz0 : z ⟨0, le_rfl, zero_le_one⟩ = x := Subtype.ext (by simp [z])
  rw [hz0] at h0 h0F
  obtain ⟨h1, h1F⟩ := hmem 0
  exact ⟨σ, F, (u (ι 0).1).1, z (u (ι 0).1), by simp [u]; positivity, rfl, h0, h1, h0F, h1F⟩

/-- Two affine pieces with a common facet and images in one simplex have images on opposite
sides of the image of the facet: their determinants have opposite signs. -/
theorem det_mul_det_neg {d : ℕ} [NeZero d]
    {p p' : Fin (d + 1) → (onFinsupp (𝕜 := ℝ) P).space}
    (hcommon : ∀ i : Fin d, p' i.castSucc = p i.castSucc) {a : Fin n}
    (ha : ∀ i : Fin d, (p i.castSucc : Fin n →₀ ℝ) a = 0)
    (ha1 : 0 < (p (Fin.last d) : Fin n →₀ ℝ) a) (ha2 : (p' (Fin.last d) : Fin n →₀ ℝ) a = 0)
    (hmem : ∀ w ∈ _root_.stdSimplex ℝ (Fin (d + 1)),
      ∑ i, w i • (p i : Fin n →₀ ℝ) ∈ (onFinsupp (𝕜 := ℝ) P).space ∧
      ∑ i, w i • (p' i : Fin n →₀ ℝ) ∈ (onFinsupp (𝕜 := ℝ) P).space)
    (haff : ∀ w ∈ _root_.stdSimplex ℝ (Fin (d + 1)), ∀ x : (onFinsupp (𝕜 := ℝ) P).space,
      (x : Fin n →₀ ℝ) = ∑ i, w i • (p i : Fin n →₀ ℝ) →
        (e.toEquiv x : Fin m →₀ ℝ) = ∑ i, w i • (e.toEquiv (p i) : Fin m →₀ ℝ))
    (haff' : ∀ w ∈ _root_.stdSimplex ℝ (Fin (d + 1)), ∀ x : (onFinsupp (𝕜 := ℝ) P).space,
      (x : Fin n →₀ ℝ) = ∑ i, w i • (p' i : Fin n →₀ ℝ) →
        (e.toEquiv x : Fin m →₀ ℝ) = ∑ i, w i • (e.toEquiv (p' i) : Fin m →₀ ℝ))
    {ψ : Fin (d + 1) → Fin m}
    (hψ : ∀ i v, (∀ j, ψ j ≠ v) → (e.toEquiv (p i) : Fin m →₀ ℝ) v = 0)
    (hψ' : ∀ i v, (∀ j, ψ j ≠ v) → (e.toEquiv (p' i) : Fin m →₀ ℝ) v = 0)
    (hD : (Matrix.of fun i j => (e.toEquiv (p i) : Fin m →₀ ℝ) (ψ j)).det ≠ 0)
    (hD' : (Matrix.of fun i j => (e.toEquiv (p' i) : Fin m →₀ ℝ) (ψ j)).det ≠ 0) :
    (Matrix.of fun i j => (e.toEquiv (p i) : Fin m →₀ ℝ) (ψ j)).det *
      (Matrix.of fun i j => (e.toEquiv (p' i) : Fin m →₀ ℝ) (ψ j)).det < 0 := by
  set y : Fin (d + 1) → Fin m →₀ ℝ := fun i => (e.toEquiv (p i) : Fin m →₀ ℝ) with hy
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j => y i (ψ j) with hM
  let r : Fin (d + 1) → ℝ := fun j => (e.toEquiv (p' (Fin.last d)) : Fin m →₀ ℝ) (ψ j)
  let c := Matrix.vecMul r M⁻¹
  have hcM : Matrix.vecMul c M = r := by
    simp [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (Ne.isUnit hD)]
  have hcy : (e.toEquiv (p' (Fin.last d)) : Fin m →₀ ℝ) = ∑ i, c i • y i := Finsupp.ext fun v => by
    by_cases hv : ∃ j, ψ j = v
    · obtain ⟨j, rfl⟩ := hv
      refine ((congrFun hcM j).symm.trans ?_)
      simp [Matrix.vecMul, dotProduct, M]
    · simp [hψ' _ v (not_exists.1 hv), y, hψ _ v (not_exists.1 hv)]
  have hM' : (Matrix.of fun i j => (e.toEquiv (p' i) : Fin m →₀ ℝ) (ψ j)) =
      M.updateRow (Fin.last d) (∑ k, c k • M k) := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [hcy, M]
    · simp [hcommon, M, y, (Fin.castSucc_lt_last i).ne]
  rw [hM', Matrix.det_updateRow_sum, smul_eq_mul]
  have hc0 : c (Fin.last d) ≠ 0 := fun h0 => hD' (by
    rw [hM', Matrix.det_updateRow_sum, h0, zero_smul])
  by_contra hneg
  have hclast : 0 < c (Fin.last d) := by
    rcases lt_or_gt_of_ne hc0 with h | h
    · exfalso
      nlinarith [mul_pos (mul_self_pos.2 hD) (neg_pos.2 h)]
    · exact h
  have hsum : ∑ i, c i = 1 := by
    have h := congrArg (fun z : Fin m →₀ ℝ => ∑ u, z u) hcy
    simp only [y, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, (sum_eq_one_of_mem_space_onFinsupp (e.toEquiv _).2).2] at h
    rw [Finset.sum_comm] at h
    simp only [← Finset.mul_sum, (sum_eq_one_of_mem_space_onFinsupp (e.toEquiv _).2).2,
      mul_one] at h
    exact h.symm
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  let δ : ℝ := (1 + (d : ℝ) * ∑ i, |c i|)⁻¹
  have hS : (0 : ℝ) ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg (c i)
  have hden : (0 : ℝ) < 1 + (d : ℝ) * ∑ i, |c i| := by linarith [mul_nonneg hd.le hS]
  have hδ : 0 < δ := inv_pos.2 hden
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hd.le hS))
  let b : Fin (d + 1) → ℝ := Fin.snoc (fun _ => (d : ℝ)⁻¹) 0
  let w : Fin (d + 1) → ℝ := fun i => (1 - δ) * b i + δ * c i
  let w' : Fin (d + 1) → ℝ := fun i => (1 - δ) * b i + if i = Fin.last d then δ else 0
  have hb : ∑ i, b i = 1 := by simp [b, Fin.sum_univ_castSucc, hd.ne']
  have hw' : w' ∈ _root_.stdSimplex ℝ (Fin (d + 1)) := by
    refine ⟨fun i => ?_, by simp [w', Finset.sum_add_distrib, ← Finset.mul_sum, hb]⟩
    refine add_nonneg (mul_nonneg (sub_nonneg.2 hδ1) ?_) (by split_ifs <;> linarith)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [b]
  have hw : w ∈ _root_.stdSimplex ℝ (Fin (d + 1)) := by
    refine ⟨fun i => ?_, by simp [w, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hsum]⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [w, b, Fin.snoc_last, mul_zero, zero_add]
      exact (mul_pos hδ hclast).le
    · simp only [w, b, Fin.snoc_castSucc]
      have h1 : δ * ((d : ℝ) * |c i.castSucc|) ≤ 1 - δ := by
        have h2 : δ * (1 + (d : ℝ) * ∑ j, |c j|) = 1 := inv_mul_cancel₀ hden.ne'
        nlinarith [mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (c j))
          (Finset.mem_univ i.castSucc)) (mul_nonneg hδ.le hd.le)]
      have h3 : 0 ≤ ((1 - δ) * (d : ℝ)⁻¹ + δ * c i.castSucc) * d := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le (c i.castSucc)) (mul_nonneg hδ.le hd.le)]
      exact nonneg_of_mul_nonneg_left h3 hd
  have hpt : (⟨_, (hmem w hw).1⟩ : (onFinsupp (𝕜 := ℝ) P).space) = ⟨_, (hmem w' hw').2⟩ := by
    refine e.toEquiv.injective (Subtype.ext ?_)
    rw [haff w hw ⟨_, (hmem w hw).1⟩ rfl, haff' w' hw' ⟨_, (hmem w' hw').2⟩ rfl]
    have hb' : ∑ i, b i • (e.toEquiv (p' i) : Fin m →₀ ℝ) = ∑ i, b i • y i :=
      Finset.sum_congr rfl fun i _ => by
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [b, hcommon, y]
    simp only [w, w', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hb',
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hcy]
    rfl
  have hval := congrArg (fun z : (onFinsupp (𝕜 := ℝ) P).space => (z : Fin n →₀ ℝ) a) hpt
  simp [Fin.sum_univ_castSucc, ha, hcommon, ha2, w, w', b] at hval
  rcases hval with h | h
  · exact hc0 (by rcases h with h | h <;> [exact absurd h hδ.ne'; exact h])
  · exact ha1.ne' h

end PLEquiv

end Geometry.SimplicialComplex
