/-
The value on the outward sphere of a class of degree two of vectors of the half-space without
its axis.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.FlatHalfSpace
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.Homotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The turning structure on the outward sphere

On the half-space without its axis let the quaternion of a point act by left multiplication.
A vector `w` makes with `1` a complex independent pair exactly when its imaginary part is not
parallel to the direction of the point.  The constant vector `k` fails this at the two poles
only, and near each of them the pair is homotopic to the fibre over the pole, read positively in
a complex frame.  So a class relative to the independent pairs that is the generator on both
fibres has, pulled back by `x ↦ (x, k)`, the value two on the outward sphere.

## Main definitions

* `FloerAnalysis.FlatHalfSpace.sphereCycle`: the outward sphere, as two squares.
* `FloerAnalysis.FlatHalfSpace.transverse`: the vectors transverse to the directions.
* `FloerAnalysis.FlatHalfSpace.upperFrame`, `lowerFrame`: complex coordinates at the poles.
* `FloerAnalysis.FlatHalfSpace.pairVectors`: two vectors of `ℝ⁴` as tangent vectors at a point.

## Main results

* `FloerAnalysis.FlatHalfSpace.singularChainBoundary_sphereCycle`: it is a cycle.
* `FloerAnalysis.FlatHalfSpace.evalChain_sphereCycle_eq_two`: the value two.
-/

open scoped Manifold ContDiff Bundle
open Set AlgebraicTopology FloerAnalysis.QuaternionModel

noncomputable section

namespace FloerAnalysis.FlatHalfSpace

/-- The height over the plane of the octahedral sphere, shrunk in the plane by the factor `t`. -/
def height (t : ℝ) (u : Fin 2 → ℝ) : ℝ := max 0 (1 - t * ‖u‖)

/-- The height is not negative. -/
theorem height_nonneg (t : ℝ) (u : Fin 2 → ℝ) : 0 ≤ height t u := le_max_left _ _

/-- Where the height vanishes the factor and the point do not. -/
theorem ne_zero_of_height_eq_zero {t : ℝ} {u : Fin 2 → ℝ} (h : height t u = 0) :
    t ≠ 0 ∧ u ≠ 0 := by
  constructor <;> rintro rfl <;> simp [height] at h

/-- Over a point of the plane the upper cap, shrunk towards the pole by the factor `t`. -/
def upperCap : C(ℝ × (Fin 2 → ℝ), punctured) :=
  ⟨fun q => ⟨⟨!₂[0, q.1 * q.2 0, q.1 * q.2 1, height q.1 q.2], by simp⟩, fun h => by
      have h' : imagPart !₂[0, q.1 * q.2 0, q.1 * q.2 1, height q.1 q.2] = 0 := h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
      simp [imagPart_apply] at h0 h1 h2
      obtain ⟨ht, hu⟩ := ne_zero_of_height_eq_zero h2
      refine hu (funext fun i => ?_)
      fin_cases i
      · simpa using h0.resolve_left ht
      · simpa using h1.resolve_left ht⟩,
    Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp [height] <;> fun_prop)) fun q => by simp) _⟩

/-- The lower cap, with the two coordinates of the plane exchanged. -/
def lowerCap : C(ℝ × (Fin 2 → ℝ), punctured) :=
  ⟨fun q => ⟨⟨!₂[0, q.1 * q.2 1, q.1 * q.2 0, -height q.1 q.2], by simp⟩, fun h => by
      have h' : imagPart !₂[0, q.1 * q.2 1, q.1 * q.2 0, -height q.1 q.2] = 0 := h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
      simp [imagPart_apply] at h0 h1 h2
      obtain ⟨ht, hu⟩ := ne_zero_of_height_eq_zero h2
      refine hu (funext fun i => ?_)
      fin_cases i
      · simpa using h1.resolve_left ht
      · simpa using h0.resolve_left ht⟩,
    Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp [height] <;> fun_prop)) fun q => by simp) _⟩

/-- A cap at one time, read on the plane. -/
def capAt (F : C(ℝ × (Fin 2 → ℝ), punctured)) (t : ℝ) : C(Fin 2 → ℝ, punctured) :=
  ⟨fun u => F (t, u), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- On the edges of the square the caps are the equator. -/
theorem lowerCap_eq_upperCap (p : ℝ × ℝ) (h : 1 ≤ max |p.1| |p.2|) :
    lowerCap (1, planeToEuclidean p) = upperCap (1, planeToEuclidean (p.2, p.1)) := by
  have e : ∀ q : ℝ × ℝ, max |q.1| |q.2| ≤ ‖planeToEuclidean q‖ := fun q =>
    max_le (norm_le_pi_norm (planeToEuclidean q) 0) (norm_le_pi_norm (planeToEuclidean q) 1)
  have e1 : height 1 (planeToEuclidean p) = 0 :=
    max_eq_left (by linarith [e p])
  have e2 : height 1 (planeToEuclidean (p.2, p.1)) = 0 :=
    max_eq_left (by linarith [e (p.2, p.1), h.trans_eq (max_comm |p.1| |p.2|)])
  refine Subtype.ext (Subtype.ext ?_)
  change (!₂[0, 1 * planeToEuclidean p 1, 1 * planeToEuclidean p 0,
      -height 1 (planeToEuclidean p)] : EuclideanSpace ℝ (Fin 4)) =
    !₂[0, 1 * planeToEuclidean (p.2, p.1) 0, 1 * planeToEuclidean (p.2, p.1) 1,
      height 1 (planeToEuclidean (p.2, p.1))]
  rw [e1, e2]
  simp [planeToEuclidean]

/-- The map of the plane onto the upper cap. -/
def upperSquare : C(ℝ × ℝ, punctured) := (capAt upperCap 1).comp planeToEuclidean

/-- The map of the plane onto the lower cap. -/
def lowerSquare : C(ℝ × ℝ, punctured) := (capAt lowerCap 1).comp planeToEuclidean

/-- **The outward sphere:** the two squares. -/
def sphereCycle : singularChain punctured (1 + 1) :=
  squareChain upperSquare + squareChain lowerSquare

/-- An edge of the lower cap is the edge of the upper one over the exchanged segment. -/
theorem seg_lowerSquare {P Q : ℝ × ℝ}
    (h : ∀ t : ℝ, 1 ≤ max |((1 - t) • P + t • Q).1| |((1 - t) • P + t • Q).2|) :
    SingularSimplex.seg lowerSquare P Q =
      SingularSimplex.seg upperSquare (P.2, P.1) (Q.2, Q.1) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change lowerSquare (SingularSimplex.affine ![P, Q] s) =
    upperSquare (SingularSimplex.affine ![(P.2, P.1), (Q.2, Q.1)] s)
  rw [SingularSimplex.affine_pair, SingularSimplex.affine_pair]
  exact (lowerCap_eq_upperCap _ (h _)).trans (congrArg
    (fun q => upperCap (1, planeToEuclidean q)) (by ext <;> simp))

/-- The sphere is a cycle. -/
theorem singularChainBoundary_sphereCycle :
    singularChainBoundary punctured (1 + 1) sphereCycle = 0 := by
  have e1 := seg_lowerSquare (P := (1, -1)) (Q := (1, 1)) fun t => by simp
  have e2 := seg_lowerSquare (P := (-1, -1)) (Q := (1, -1)) fun t => by
    simp [le_abs]
  have e3 := seg_lowerSquare (P := (-1, 1)) (Q := (1, 1)) fun t => by simp
  have e4 := seg_lowerSquare (P := (-1, -1)) (Q := (-1, 1)) fun t => by
    simp [le_abs]
  simp only [sphereCycle, squareChain, map_add, map_sub, singularChainBoundary_single_tri, e1, e2,
    e3, e4]
  abel

/-- The boundary of the sphere is carried by every set. -/
theorem singularChainBoundary_sphereCycle_mem (S : Set punctured) :
    singularChainBoundary punctured (1 + 1) sphereCycle ∈
      singularChainsIn punctured S (1 + 1 - 1) := by
  rw [singularChainBoundary_sphereCycle]
  exact Submodule.zero_mem _

/-- The vectors at a point whose imaginary part is not parallel to the direction of the point. -/
def transverse : Set (punctured × EuclideanSpace ℝ (Fin 4)) :=
  {p | det4 ![EuclideanSpace.single 0 1, mulUnit (direction p.1) (EuclideanSpace.single 0 1), p.2,
    mulUnit (direction p.1) p.2] ≠ 0}

/-- Transverse are the vectors with a cross product that is not zero. -/
theorem mem_transverse {x : punctured} {w : EuclideanSpace ℝ (Fin 4)}
    (h : x.1.val 2 * w 3 - x.1.val 3 * w 2 ≠ 0 ∨ x.1.val 3 * w 1 - x.1.val 1 * w 3 ≠ 0) :
    (x, w) ∈ transverse := by
  have hn : ‖imagPart x.1.val‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  have hne : ∀ a b : ℝ, a * w 3 - b * w 2 ≠ 0 →
      (a / ‖imagPart x.1.val‖ * w 3 - b / ‖imagPart x.1.val‖ * w 2) ≠ 0 := fun a b hab he =>
    hab (by field_simp at he; linarith)
  refine ne_of_gt ?_
  change 0 < det4 _
  rw [det4_frame]
  simp only [direction, imagPart_apply]
  simp
  rcases h with h | h
  · refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hne _ _ h))
      (sq_nonneg _)) (sq_nonneg _)
  · refine add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero fun he => h ?_)) (sq_nonneg _)
    rw [imagPart_apply] at hn
    field_simp at he
    simpa [hn] using he

/-- The constant vector `k` at the points. -/
def constantK : C(punctured, punctured × EuclideanSpace ℝ (Fin 4)) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ !₂[0, 0, 0, 1])

/-- The family of vectors over the upper cap: from the fibre over the pole to `k`. -/
def upperVectors : C(unitInterval × (Fin 2 → ℝ), punctured × EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun q => (upperCap (q.1, q.2), !₂[0, -((1 - (q.1 : ℝ)) * q.2 0), -((1 - (q.1 : ℝ)) * q.2 1),
      (q.1 : ℝ)]),
    (upperCap.continuous.comp (by fun_prop)).prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))⟩

/-- The family of vectors over the lower cap. -/
def lowerVectors : C(unitInterval × (Fin 2 → ℝ), punctured × EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun q => (lowerCap (q.1, q.2), !₂[0, (1 - (q.1 : ℝ)) * q.2 1, (1 - (q.1 : ℝ)) * q.2 0,
      (q.1 : ℝ)]),
    (lowerCap.continuous.comp (by fun_prop)).prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))⟩

/-- The factor that keeps the vectors transverse. -/
theorem factor_pos (t : unitInterval) (u : Fin 2 → ℝ) :
    0 < (t : ℝ) * t + height t u * (1 - t) := by
  rcases eq_or_lt_of_le t.2.1 with h | h
  · simp [height, ← h]
  · have := mul_nonneg (height_nonneg t u) (sub_nonneg.2 t.2.2)
    nlinarith

/-- Off the origin the vectors over the caps are transverse. -/
theorem vectors_mem_transverse (t : unitInterval) {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    upperVectors (t, u) ∈ transverse ∧ lowerVectors (t, u) ∈ transverse := by
  have hf := (factor_pos t u).ne'
  have h01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hu (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  refine ⟨mem_transverse ?_, mem_transverse ?_⟩
  · rcases h01 with h | h
    · refine Or.inr ?_
      simp [upperCap]
      intro he
      exact mul_ne_zero h hf (by linear_combination -he)
    · refine Or.inl ?_
      simp [upperCap]
      intro he
      exact mul_ne_zero h hf (by linear_combination he)
  · rcases h01 with h | h
    · refine Or.inl ?_
      simp [lowerCap]
      intro he
      exact mul_ne_zero h hf (by linear_combination he)
    · refine Or.inr ?_
      simp [lowerCap]
      intro he
      exact mul_ne_zero h hf (by linear_combination -he)

/-- The fibre over the upper pole. -/
def upperFibre : C(Fin 2 → ℝ, punctured × EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun u => upperVectors (0, u), upperVectors.continuous.comp (by fun_prop)⟩

/-- The fibre over the lower pole. -/
def lowerFibre : C(Fin 2 → ℝ, punctured × EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun u => lowerVectors (0, u), lowerVectors.continuous.comp (by fun_prop)⟩

/-- Off the origin the fibres are transverse. -/
theorem mapsTo_upperFibre : MapsTo upperFibre ({0}ᶜ : Set (Fin 2 → ℝ)) transverse :=
  fun _ hu => (vectors_mem_transverse 0 hu).1

/-- Off the origin the fibres are transverse. -/
theorem mapsTo_lowerFibre : MapsTo lowerFibre ({0}ᶜ : Set (Fin 2 → ℝ)) transverse :=
  fun _ hu => (vectors_mem_transverse 0 hu).2

/-- The pole over which the upper fibre lies. -/
def upperPole : punctured := upperCap (0, 0)

/-- The pole over which the lower fibre lies. -/
def lowerPole : punctured := lowerCap (0, 0)

/-- Complex coordinates at the upper pole, where the structure is `k`. -/
def upperFrame : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, x 3⟩, ⟨-x 1, -x 2⟩)
      invFun := fun p => !₂[p.1.re, -p.2.re, -p.2.im, p.1.im]
      map_add' := fun x y => by ext <;> apply Complex.ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> apply Complex.ext <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }

/-- Complex coordinates at the lower pole, where the structure is `-k`. -/
def lowerFrame : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, -x 3⟩, ⟨x 2, x 1⟩)
      invFun := fun p => !₂[p.1.re, p.2.im, p.2.re, -p.1.im]
      map_add' := fun x y => by ext <;> apply Complex.ext <;> simp [add_comm]
      map_smul' := fun r x => by ext <;> apply Complex.ext <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }

/-- At the upper pole the direction is `k`. -/
theorem direction_upperPole : direction upperPole = ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [direction, upperPole, upperCap, height, imagPart_apply,
    EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- At the lower pole the direction is `-k`. -/
theorem direction_lowerPole : direction lowerPole = ![0, 0, -1] := by
  funext i
  fin_cases i <;> simp [direction, lowerPole, lowerCap, height, imagPart_apply,
    EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The upper coordinates are complex linear. -/
theorem upperFrame_field (v : EuclideanSpace ℝ (Fin 4)) :
    upperFrame (mulUnit (direction upperPole) v) = Complex.I • upperFrame v := by
  rw [direction_upperPole, mulUnit_apply]
  ext <;> apply Complex.ext <;> simp [upperFrame]

/-- The lower coordinates are complex linear. -/
theorem lowerFrame_field (v : EuclideanSpace ℝ (Fin 4)) :
    lowerFrame (mulUnit (direction lowerPole) v) = Complex.I • lowerFrame v := by
  rw [direction_lowerPole, mulUnit_apply]
  ext <;> apply Complex.ext <;> simp [lowerFrame]

/-- The upper fibre lies over the upper pole and has there the identity as determinant. -/
theorem upperFibre_spec (u : Fin 2 → ℝ) :
    (upperFibre u).1 = upperPole ∧ ∀ i : Fin 2,
      ![((upperFrame (EuclideanSpace.single 0 1)).1 * (upperFrame (upperFibre u).2).2 -
          (upperFrame (EuclideanSpace.single 0 1)).2 * (upperFrame (upperFibre u).2).1).re,
        ((upperFrame (EuclideanSpace.single 0 1)).1 * (upperFrame (upperFibre u).2).2 -
          (upperFrame (EuclideanSpace.single 0 1)).2 * (upperFrame (upperFibre u).2).1).im] i =
        u i := by
  refine ⟨Subtype.ext (Subtype.ext ?_), fun i => ?_⟩
  · simp [upperFibre, upperVectors, upperPole, upperCap, height]
  · fin_cases i <;> simp [upperFibre, upperVectors, upperFrame]

/-- The lower fibre lies over the lower pole and has there the identity as determinant. -/
theorem lowerFibre_spec (u : Fin 2 → ℝ) :
    (lowerFibre u).1 = lowerPole ∧ ∀ i : Fin 2,
      ![((lowerFrame (EuclideanSpace.single 0 1)).1 * (lowerFrame (lowerFibre u).2).2 -
          (lowerFrame (EuclideanSpace.single 0 1)).2 * (lowerFrame (lowerFibre u).2).1).re,
        ((lowerFrame (EuclideanSpace.single 0 1)).1 * (lowerFrame (lowerFibre u).2).2 -
          (lowerFrame (EuclideanSpace.single 0 1)).2 * (lowerFrame (lowerFibre u).2).1).im] i =
        u i := by
  refine ⟨Subtype.ext (Subtype.ext ?_), fun i => ?_⟩
  · simp [lowerFibre, lowerVectors, lowerPole, lowerCap, height]
  · fin_cases i <;> simp [lowerFibre, lowerVectors, lowerFrame]

/-- Two vectors of `ℝ⁴` at a point, as a pair of tangent vectors there. -/
def pairVectors : C(punctured × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
    Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      ((TangentSpace (𝓡∂ 4) : punctured → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : punctured → Type))) :=
  ⟨fun p => ⟨p.1, (p.2.1, p.2.2)⟩, by
    rw [(FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff]
    exact (continuous_vector.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_vector.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- A cocycle whose class is the opposite of the generator `e_2` at the start of a homotopy off the
origin takes the value one on the square at the end of it. -/
theorem linearCombination_square_eq_one {A : Type} [TopologicalSpace A] {T : Set A}
    (φ : relativeCocycles ℤ A ℤ T (1 + 1)) (H : C(unitInterval × (Fin 2 → ℝ), A))
    (hH : ∀ t, ∀ u ∈ ({0}ᶜ : Set (Fin 2 → ℝ)), H (t, u) ∈ T) {f g : C(Fin 2 → ℝ, A)}
    (h0 : ∀ u, H (0, u) = f u) (h1 : ∀ u, H (1, u) = g u) (hf : MapsTo f {0}ᶜ T)
    (hgen : relativeCohomology.map ℤ ℤ 2 f hf (Submodule.Quotient.mk φ) =
      -relativeCohomology.euclideanGenerator ℤ 2) :
    Finsupp.linearCombination ℤ φ.1 (squareChain (g.comp planeToEuclidean)) = 1 := by
  have hg : MapsTo g ({0}ᶜ : Set (Fin 2 → ℝ)) T := fun u hu => h1 u ▸ hH 1 u hu
  rw [relativeCohomology.map_eq_of_homotopy ℤ ℤ 2 hf hg H h0 h1 hH] at hgen
  rw [relativeCohomology.map_mk] at hgen
  have h := congrArg Neg.neg (relativeCohomology.evalChain_euclideanGenerator_two (R := ℤ))
  rw [← map_neg, neg_neg, ← hgen, relativeCohomology.evalChain_mk] at h
  exact (linearCombination_singularCochainMap_squareChain ℤ g planeToEuclidean φ.1).symm.trans h

/-- **The value two.**  A class that is the opposite of the generator `e_2` on the fibres over the
poles has, pulled back along `k`, the value two on the outward sphere. -/
theorem evalChain_sphereCycle_eq_two
    (τ : relativeCohomology ℤ (punctured × EuclideanSpace ℝ (Fin 4)) ℤ transverse 2)
    (hu : relativeCohomology.map ℤ ℤ 2 upperFibre mapsTo_upperFibre τ =
      -relativeCohomology.euclideanGenerator ℤ 2)
    (hl : relativeCohomology.map ℤ ℤ 2 lowerFibre mapsTo_lowerFibre τ =
      -relativeCohomology.euclideanGenerator ℤ 2) :
    relativeCohomology.evalChain ℤ ℤ sphereCycle (singularChainBoundary_sphereCycle_mem ∅)
      (relativeCohomology.map ℤ ℤ 2 constantK (mapsTo_empty _ _) τ) = 2 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
  have hU := linearCombination_square_eq_one φ upperVectors
    (fun t u h => (vectors_mem_transverse t h).1) (g := constantK.comp (capAt upperCap 1))
    (fun u => rfl) (fun u => Prod.ext rfl (by simp [upperVectors, constantK])) mapsTo_upperFibre hu
  have hL := linearCombination_square_eq_one φ lowerVectors
    (fun t u h => (vectors_mem_transverse t h).2) (g := constantK.comp (capAt lowerCap 1))
    (fun u => rfl) (fun u => Prod.ext rfl (by simp [lowerVectors, constantK])) mapsTo_lowerFibre hl
  rw [relativeCohomology.map_mk, relativeCohomology.evalChain_mk]
  change Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ (1 + 1) constantK φ.1)
    (squareChain upperSquare + squareChain lowerSquare) = 2
  rw [map_add, linearCombination_singularCochainMap_squareChain,
    linearCombination_singularCochainMap_squareChain]
  exact (congrArg₂ (· + ·) hU hL).trans one_add_one_eq_two

end FloerAnalysis.FlatHalfSpace

end
