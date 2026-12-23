/-
Embeddings of the plane, framed or oriented, in small open subsets of the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding

/-!
# Embeddings of the plane in small open subsets of the plane

The map `(x, y) ↦ (a x, b y)` of the plane, for two smooth maps `a` and `b` of the line with
positive derivative, is an oriented embedding `Surface.planeProd a b` of the plane in itself.
Its differential is a diagonal matrix with positive entries, and the straight path from this
matrix to the identity consists of such matrices: with this path as the homotopy of framings
the map is also a framed embedding, `Surface.framedPlaneProd a b`.

With `a x = c₀ + r arctan x` and `b y = c₁ + r arctan y` the image is an open square of side
`π r` around the point `(c₀, c₁)`.  So every non-empty open subset of the plane, framed or
oriented, contains the image of a morphism from the plane, and two morphisms from the plane
to a surface become disjoint after such morphisms.

## Main definitions and results

* `IncreasingMap.arctanBox c hr`: the map `x ↦ c + r arctan x`.
* `Surface.framedPlaneProd a b`, `Surface.planeProdHom s a b`: the embedding
  `(x, y) ↦ (a x, b y)` as a framed embedding and as a morphism of surfaces of either kind.
* `Surface.exists_hom_plane_range_subset`: a morphism from the plane to itself with image in a
  given non-empty open subset.
* `Surface.exists_hom_plane_disjoint`: two morphisms from the plane to a surface have disjoint
  images after morphisms of the plane to itself.
-/

universe u

open scoped Manifold ContDiff Topology
open Module CategoryTheory

noncomputable section

namespace FactorizationHomology

namespace IncreasingMap

/-- The map `x ↦ c + r arctan x` is smooth with positive derivative, for `r > 0`. -/
theorem arctanBox_mem (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x : ℝ => c + r * Real.arctan x) ∧
      ∀ x, 0 < deriv (fun x : ℝ => c + r * Real.arctan x) x := by
  refine ⟨contDiff_const.add (contDiff_const.mul Real.contDiff_arctan), fun x => ?_⟩
  have h : HasDerivAt (fun x : ℝ => c + r * Real.arctan x) (r * (1 / (1 + x ^ 2))) x :=
    ((Real.hasDerivAt_arctan x).const_mul r).const_add c
  rw [h.deriv]
  positivity

/-- The map `x ↦ c + r arctan x` of the line, for `r > 0`: an increasing diffeomorphism of the
line onto the open interval of length `π r` around `c`. -/
def arctanBox (c : ℝ) {r : ℝ} (hr : 0 < r) : IncreasingMap :=
  ⟨_, arctanBox_mem c hr⟩

/-- The values of `x ↦ c + r arctan x` are at distance less than `2 r` from `c`. -/
theorem abs_arctanBox_sub_lt (c : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |arctanBox c hr x - c| < 2 * r := by
  change |c + r * Real.arctan x - c| < 2 * r
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have h3 := Real.pi_le_four
  have h4 : |Real.arctan x| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hr, mul_comm]
  exact mul_lt_mul_of_pos_right h4 hr

end IncreasingMap

namespace Surface

/-- The invertible linear map of the plane with a diagonal matrix without zero entry. -/
def diagUnit (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) :
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ where
  val := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal d)
  inv := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal fun i => (d i)⁻¹)
  val_inv := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have h : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hd i)
    rw [h, Matrix.diagonal_one, map_one]
  inv_val := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have h : (fun i => (d i)⁻¹ * d i) = fun _ => (1 : ℝ) := funext fun i => inv_mul_cancel₀ (hd i)
    rw [h, Matrix.diagonal_one, map_one]

/-- The linear map of the plane with a diagonal matrix depends continuously on the entries. -/
theorem continuous_toEuclideanCLM_diagonal {T : Type*} [TopologicalSpace T] {d : T → Fin 2 → ℝ}
    (hd : ∀ i, Continuous fun t => d t i) :
    Continuous fun t => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal (d t)) := by
  have h1 : Continuous fun t => Matrix.diagonal (d t) :=
    Continuous.matrix_diagonal (continuous_pi hd)
  have h2 : Continuous (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  exact h2.comp h1

/-- The invertible linear map with a diagonal matrix depends continuously on the entries. -/
theorem continuous_diagUnit {T : Type*} [TopologicalSpace T] {d : T → Fin 2 → ℝ}
    (hd : ∀ t i, d t i ≠ 0) (hc : ∀ i, Continuous fun t => d t i) :
    Continuous fun t => diagUnit (d t) (hd t) :=
  Units.continuous_iff.2 ⟨continuous_toEuclideanCLM_diagonal hc,
    continuous_toEuclideanCLM_diagonal fun i => (hc i).inv₀ fun t => hd t i⟩

/-- The entries of the straight path from a diagonal matrix with positive entries to the
identity are positive. -/
theorem mix_pos {x : ℝ} (hx : 0 < x) (t : unitInterval) : 0 < (1 - (t : ℝ)) * x + t := by
  rcases t.2.2.lt_or_eq with h | h
  · have := mul_pos (sub_pos.2 h) hx
    linarith [t.2.1]
  · rw [h]
    simp

/-- The entries of the homotopy of framings of `(x, y) ↦ (a x, b y)`. -/
def prodEntry (a b : IncreasingMap) (q : Surface.plane.{u} true × unitInterval) (i : Fin 2) :
    ℝ :=
  (1 - (q.2 : ℝ)) * ![deriv a (ModelDisk.toPlane q.1 0), deriv b (ModelDisk.toPlane q.1 1)] i +
    q.2

/-- The entries of the homotopy of framings are not zero. -/
theorem prodEntry_ne_zero (a b : IncreasingMap) (q : Surface.plane.{u} true × unitInterval)
    (i : Fin 2) : prodEntry a b q i ≠ 0 := by
  refine (mix_pos ?_ q.2).ne'
  fin_cases i
  · exact a.deriv_pos _
  · exact b.deriv_pos _

/-- The entries of the homotopy of framings are continuous. -/
theorem continuous_prodEntry (a b : IncreasingMap) (i : Fin 2) :
    Continuous fun q : Surface.plane.{u} true × unitInterval => prodEntry a b q i := by
  have h0 : Continuous fun q : Surface.plane.{u} true × unitInterval =>
      deriv a (ModelDisk.toPlane q.1 0) :=
    (a.contDiff.continuous_deriv (by simp)).comp
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        (ModelDisk.continuous_toPlane.comp continuous_fst))
  have h1 : Continuous fun q : Surface.plane.{u} true × unitInterval =>
      deriv b (ModelDisk.toPlane q.1 1) :=
    (b.contDiff.continuous_deriv (by simp)).comp
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        (ModelDisk.continuous_toPlane.comp continuous_fst))
  have ht : Continuous fun q : Surface.plane.{u} true × unitInterval => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  unfold prodEntry
  fin_cases i
  · exact ((continuous_const.sub ht).mul h0).add ht
  · exact ((continuous_const.sub ht).mul h1).add ht

/-- The homotopy of framings of `(x, y) ↦ (a x, b y)`: the straight path from the diagonal
matrix of the derivatives of `a` and `b` to the identity. -/
def prodHomotopy (a b : IncreasingMap) : C(Surface.plane.{u} true × unitInterval,
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :=
  ⟨fun q => diagUnit (prodEntry a b q) (prodEntry_ne_zero a b q),
    continuous_diagUnit (prodEntry_ne_zero a b) (continuous_prodEntry a b)⟩

/-- The map `(x, y) ↦ (a x, b y)` as a continuous map of the framed plane in itself. -/
def framedPlaneProdMap (a b : IncreasingMap) :
    C(Surface.plane.{u} true, Surface.plane.{u} true) :=
  ⟨ModelDisk.planeMap.{u} (PlaneMap.prod a b),
    ModelDisk.continuous_planeMap (PlaneMap.contDiff_prod a.contDiff b.contDiff).continuous⟩

/-- At time `0` the homotopy of framings is the differential of `(x, y) ↦ (a x, b y)` in the
framing of the plane. -/
theorem prodHomotopy_zero (a b : IncreasingMap) (p : Surface.plane.{u} true)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (prodHomotopy a b (p, 0)).1 v =
      ((Surface.plane.{u} true).framing (framedPlaneProdMap a b p)).symm
        (mfderiv (Surface.plane.{u} true).corners (Surface.plane.{u} true).corners
          (framedPlaneProdMap a b) p ((Surface.plane.{u} true).framing p v)) := by
  have h : ∀ q : ModelDisk.{u} (Orthant ∅),
      mfderiv (orthantCorners ∅) (orthantCorners ∅)
        (ModelDisk.planeMap.{u} (PlaneMap.prod a b)) q v =
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal
            ![deriv a (ModelDisk.toPlane q 0), deriv b (ModelDisk.toPlane q 1)]) v := fun q => by
    rw [ModelDisk.mfderiv_planeMap
      ((PlaneMap.contDiff_prod a.contDiff b.contDiff).of_le (by simp)),
      (PlaneMap.hasFDerivAt_prod (a.hasDerivAt _) (b.hasDerivAt _)).fderiv]
    rfl
  have h0 : prodEntry a b (p, 0) =
      ![deriv a (ModelDisk.toPlane p 0), deriv b (ModelDisk.toPlane p 1)] := by
    funext i
    simp [prodEntry]
  refine Eq.trans ?_ (h p).symm
  change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal (prodEntry a b (p, 0))) v = _
  rw [h0]

/-- At time `1` the homotopy of framings is the identity. -/
theorem prodHomotopy_one (a b : IncreasingMap) (p : Surface.plane.{u} true) :
    prodHomotopy a b (p, 1) = 1 := by
  refine Units.ext ?_
  change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal (prodEntry a b (p, 1))) = 1
  have h1 : prodEntry a b (p, 1) = fun _ => (1 : ℝ) := by
    funext i
    simp [prodEntry]
  rw [h1, Matrix.diagonal_one, map_one]

/-- The framed embedding of the plane in itself that applies the increasing map `a` to the
first coordinate and the increasing map `b` to the second; its homotopy of framings is the
straight path from the diagonal matrix of the derivatives to the identity. -/
def framedPlaneProd (a b : IncreasingMap) : Surface.plane.{u} true ⟶ Surface.plane.{u} true :=
  (⟨(framedPlaneProdMap a b, prodHomotopy a b),
    ⟨ModelDisk.planeMap_injective (PlaneMap.injective_prod a.injective b.injective),
      ModelDisk.isLocalDiffeomorph_planeMap (PlaneMap.contDiff_prod a.contDiff b.contDiff)
        fun p => by
          rw [PlaneMap.det_fderiv_prod a.differentiable b.differentiable]
          exact (mul_pos (a.deriv_pos _) (b.deriv_pos _)).ne'⟩,
    prodHomotopy_zero a b, prodHomotopy_one a b⟩ :
      FramedEmbedding (Surface.plane.{u} true) (Surface.plane.{u} true))

/-- The embedding `(x, y) ↦ (a x, b y)` of the plane in itself, as a morphism of framed or of
oriented surfaces. -/
def planeProdHom : ∀ (s : Bool) (_ _ : IncreasingMap), Surface.plane.{u} s ⟶ Surface.plane.{u} s
  | true, a, b => framedPlaneProd a b
  | false, a, b => planeProd a b

/-- The underlying map of the embedding `(x, y) ↦ (a x, b y)`. -/
theorem toContinuousMap_planeProdHom (s : Bool) (a b : IncreasingMap)
    (x : Surface.plane.{u} s) :
    Hom.toContinuousMap (planeProdHom.{u} s a b) x =
      ModelDisk.ofPlane (PlaneMap.prod a b (ModelDisk.toPlane x)) := by
  cases s <;> rfl

/-- Every point `x` of an open subset of the plane is the image of the origin under a morphism
from the plane to itself, framed or oriented, with image in that subset: a small open square
around `x`. -/
theorem exists_hom_plane_map_origin {s : Bool} {O : Set (Surface.plane.{u} s)}
    (hO : IsOpen O) {x : Surface.plane.{u} s} (hx : x ∈ O) :
    ∃ j : Surface.plane.{u} s ⟶ Surface.plane.{u} s,
      Hom.toContinuousMap j (ModelDisk.ofPlane 0) = x ∧ Set.range (Hom.toContinuousMap j) ⊆ O := by
  have hO' : IsOpen (ModelDisk.ofPlane.{u} ⁻¹' O) := hO.preimage ModelDisk.continuous_ofPlane
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO' (ModelDisk.toPlane x) hx
  have hr : 0 < ε / 4 := by positivity
  refine ⟨planeProdHom s (IncreasingMap.arctanBox (ModelDisk.toPlane x 0) hr)
    (IncreasingMap.arctanBox (ModelDisk.toPlane x 1) hr), ?_, ?_⟩
  · refine (toContinuousMap_planeProdHom _ _ _ _).trans
      (congrArg ModelDisk.ofPlane.{u} (a₂ := ModelDisk.toPlane x) (PiLp.ext fun i => ?_))
    fin_cases i <;> exact (congrArg (_ + _ * ·) Real.arctan_zero).trans (by simp)
  rintro _ ⟨y, rfl⟩
  rw [toContinuousMap_planeProdHom]
  refine hball ?_
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_lt' hε]
  have h0 := IncreasingMap.abs_arctanBox_sub_lt (ModelDisk.toPlane x 0) hr (ModelDisk.toPlane y 0)
  have h1 := IncreasingMap.abs_arctanBox_sub_lt (ModelDisk.toPlane x 1) hr (ModelDisk.toPlane y 1)
  have h0' := abs_nonneg (IncreasingMap.arctanBox (ModelDisk.toPlane x 0) hr
    (ModelDisk.toPlane y 0) - ModelDisk.toPlane x 0)
  have h1' := abs_nonneg (IncreasingMap.arctanBox (ModelDisk.toPlane x 1) hr
    (ModelDisk.toPlane y 1) - ModelDisk.toPlane x 1)
  change |IncreasingMap.arctanBox (ModelDisk.toPlane x 0) hr (ModelDisk.toPlane y 0) -
      ModelDisk.toPlane x 0| ^ 2 +
    |IncreasingMap.arctanBox (ModelDisk.toPlane x 1) hr (ModelDisk.toPlane y 1) -
      ModelDisk.toPlane x 1| ^ 2 < ε ^ 2
  nlinarith

/-- Every non-empty open subset of the plane contains the image of a morphism from the plane
to itself, framed or oriented. -/
theorem exists_hom_plane_range_subset (s : Bool) {O : Set (Surface.plane.{u} s)}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ j : Surface.plane.{u} s ⟶ Surface.plane.{u} s,
      Set.range (Hom.toContinuousMap j) ⊆ O :=
  (exists_hom_plane_map_origin hO hne.some_mem).imp fun _ h => h.2

/-- Two morphisms from the plane to a surface have disjoint images after suitable morphisms
of the plane to itself: a surface is a Hausdorff space, and the two morphisms take different
values at suitable points, around which small squares are sent into disjoint open subsets. -/
theorem exists_hom_plane_disjoint {s : Bool} {M : Surface.{u} s}
    (φ₁ φ₂ : Surface.plane.{u} s ⟶ M) :
    ∃ j₁ j₂ : Surface.plane.{u} s ⟶ Surface.plane.{u} s,
      Disjoint (Set.range (Hom.toContinuousMap (j₁ ≫ φ₁)))
        (Set.range (Hom.toContinuousMap (j₂ ≫ φ₂))) := by
  let p : Surface.plane.{u} s := ModelDisk.ofPlane 0
  let p' : Surface.plane.{u} s := ModelDisk.ofPlane (EuclideanSpace.single 0 1)
  have hpp' : p ≠ p' := fun h => by
    have h1 := congrArg (fun z => ModelDisk.toPlane z 0) h
    simp [p, p'] at h1
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : Surface.plane.{u} s,
      Hom.toContinuousMap φ₁ p ≠ Hom.toContinuousMap φ₂ x₂ := by
    by_cases h : Hom.toContinuousMap φ₁ p = Hom.toContinuousMap φ₂ p
    · exact ⟨p', fun h' => hpp' (Hom.injective φ₂ (h.symm.trans h'))⟩
    · exact ⟨p, h⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hd⟩ := t2_separation hx₂
  obtain ⟨j₁, hj₁⟩ := exists_hom_plane_range_subset s
    (hU₁.preimage (Hom.toContinuousMap φ₁).continuous) ⟨p, h1⟩
  obtain ⟨j₂, hj₂⟩ := exists_hom_plane_range_subset s
    (hU₂.preimage (Hom.toContinuousMap φ₂).continuous) ⟨x₂, h2⟩
  refine ⟨j₁, j₂, hd.mono ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [Hom.toContinuousMap_comp]
    exact hj₁ ⟨y, rfl⟩
  · rintro _ ⟨y, rfl⟩
    rw [Hom.toContinuousMap_comp]
    exact hj₂ ⟨y, rfl⟩

end Surface

end FactorizationHomology
