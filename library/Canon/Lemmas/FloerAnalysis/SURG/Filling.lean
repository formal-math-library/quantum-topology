/-
Gluing data of an integral surgery on a knot, and the circles that bound meridian discs of the
new solid torus.
-/
import Canon.Lemmas.FloerAnalysis.SURG.ExpArg
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SolidTorusExchange
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting
import Canon.Manifold3.OrientedSurgery

/-!
# Fillings of a knot with their gluing data

A surgery along a tube of a knot is unpacked into its gluing maps. A circle on the boundary torus
of the tube which is the graph `t = f θ` in the coordinates of the new solid torus bounds the
meridian disc `v ↦ h (‖v‖ f (v / ‖v‖), v)` of that solid torus. In this form the meridian, the
longitudes and the curves that wind around the meridian are treated at once.

## Main definitions and results

* `FloerAnalysis.Surgery.Filling`: the gluing data of one surgery.
* `FloerAnalysis.Surgery.Filling.nonempty_of_isOrientedDehnSurgery`: every surgery has them, with
  any completing integers.
* `FloerAnalysis.Surgery.slopeLoop`: the circle on the boundary torus that is the graph of `f`.
* `FloerAnalysis.Surgery.Filling.exists_disc`: it bounds a disc of the new solid torus.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- The gluing data of the surgery with coefficient `p / q` along the tube `T`, with completing
integers `r`, `s`, giving the oriented manifold `(M, oM)`. -/
structure Filling [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (oY : Manifold.Orientation (𝓡 3) Y)
    (T : Knot.Tube K) (p q r s : ℤ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) where
  /-- The embedding of the complement of the knot. -/
  e : K.complement → M
  /-- The parametrisation of the new solid torus. -/
  h : ℝ × ℂ → M
  /-- The complement is an open part of the filling. -/
  isOpenEmbedding : Topology.IsOpenEmbedding e
  /-- The embedding is smooth. -/
  contMDiff_e : ContMDiff (𝓡 3) (𝓡 3) ∞ e
  /-- The embedding respects the orientations. -/
  orientation : ∃ oU : Manifold.Orientation (𝓡 3) K.complement,
    oU.Preserves oY Subtype.val ∧ oU.Preserves oM e
  /-- The parametrisation is smooth. -/
  contMDiff_h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h
  /-- The parametrisation respects the orientations. -/
  preserves_h :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves oM h
  /-- The two pieces cover the filling. -/
  cover : range e ∪ range h = univ
  /-- The matrix has determinant one. -/
  det : s * p - q * r = 1
  /-- The rule of gluing. -/
  glue : ∀ (y : K.complement) (t u θ : ℝ),
    (y : Y) = T 0 ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
    e y = h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))

/-- The circle on the boundary torus of `T` which, in the coordinates `(t, θ)` of the solid torus
glued with the matrix `(p, q, r, s)`, is the graph `t = f θ`: it is in the class of `p` meridians
and `q` parallels. -/
def slopeLoop (T : Knot.Tube K) (p q r s : ℤ) (f : Circle → ℝ) (u : Circle) : Y :=
  T 0 ((q : ℝ) * Complex.arg (u : ℂ) + (s : ℝ) * f u,
    (Circle.exp ((p : ℝ) * Complex.arg (u : ℂ) + (r : ℝ) * f u) : ℂ))

/-- The circle of a slope lies on the boundary torus of the tube. -/
theorem slopeLoop_mem_boundaryTorus (T : Knot.Tube K) (p q r s : ℤ) (f : Circle → ℝ) (u : Circle) :
    slopeLoop T p q r s f u ∈ T.boundaryTorus 0 :=
  T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩

/-- A point of the tube off its core lies in the complement of the knot. -/
theorem apply_mem_complement (T : Knot.Tube K) [T2Space Y] {a : ℝ} {w : ℂ} (hw : w ≠ 0) :
    T 0 (a, w) ∈ K.complement := by
  rw [K.mem_complement]
  intro i b hb
  rw [← T.core i b] at hb
  exact hw (T.injective hb).2.1.symm

namespace Filling

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {T : Knot.Tube K} {p q r s : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Every surgery has gluing data for any completion of its coefficient to a matrix of
determinant one. -/
theorem nonempty_of_isOrientedDehnSurgery
    (hM : Manifold3.IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oM)
    (hdet : s * p - q * r = 1) : Nonempty (Filling oY T p q r s M oM) := by
  obtain ⟨-, -, e, h, r₀, s₀, he, hes, hor, hhs, hho, hcov, hdet₀, hglue⟩ := hM
  obtain ⟨k, hk₁, hk₂⟩ :=
    Manifold3.SurgeryData.exists_eq_add_mul (hdet₀ 0) hdet
  obtain ⟨h', hhs', hho', hcov', hglue'⟩ :=
    Manifold3.SurgeryData.exists_add_mul (p := fun _ => p) (q := fun _ => q) (r := r₀) (s := s₀)
      (fun _ => k) hhs hho hcov hglue
  refine ⟨⟨e, h' 0, he, hes, hor, hhs' 0, hho' 0, ?_, hdet, ?_⟩⟩
  · rw [← hcov']
    congr 1
    ext x
    exact ⟨fun hx => mem_iUnion.2 ⟨0, hx⟩, fun hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rwa [Subsingleton.elim i 0] at hi⟩
  · intro y t u θ hy
    refine hglue' 0 y t u θ ?_
    rw [hy, hk₁, hk₂]

variable (F : Filling oY T p q r s M oM)

/-- The embedding of the complement, extended to all of `Y` by a point of the core. -/
def extend : Y → M :=
  Function.extend Subtype.val F.e fun _ => F.h (0, 0)

/-- The extension agrees with the embedding on the complement. -/
theorem extend_apply (y : K.complement) : F.extend y = F.e y :=
  Subtype.val_injective.extend_apply _ _ y

/-- The new solid torus. -/
def solidTorus : Set M :=
  F.h '' (univ ×ˢ closedBall (0 : ℂ) 1)

/-- The data in the form that the lemmas on surgeries take. -/
theorem glue' : ∀ (i : Fin 1) (y : K.complement) (t u θ : ℝ),
    (y : Y) = T i ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
    F.e y = F.h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := fun i => by
  rw [Subsingleton.elim i 0]
  exact F.glue

/-- The parametrisation has bijective differentials. -/
theorem bijective_mfderiv_h (x : ℝ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F.h x) :=
  Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (F.preserves_h x)

/-- Two points of the new solid torus with one image have the same disc coordinate, and core
coordinates that differ by a period. -/
theorem h_injective [T2Space M] {t t' : ℝ} {w w' : ℂ} (hx : F.h (t, w) = F.h (t', w')) :
    w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) :=
  (Manifold3.SurgeryData.eq_of_apply_eq (T := T) (p := fun _ => p) (q := fun _ => q)
    (r := fun _ => r) (s := fun _ => s) (h := fun _ => F.h) (i := (0 : Fin 1)) (j := 0)
    F.isOpenEmbedding.isEmbedding (fun _ => F.contMDiff_h) (fun _ => F.bijective_mfderiv_h)
    (fun _ => F.det) F.glue' hx).2

/-- The circle of a slope is the graph of `f` on the boundary of the new solid torus. -/
theorem extend_slopeLoop (f : Circle → ℝ) (u : Circle) :
    F.extend (slopeLoop T p q r s f u) = F.h (f u, u) := by
  have hmem : slopeLoop T p q r s f u ∈ K.complement :=
    apply_mem_complement T (Circle.coe_ne_zero _)
  rw [F.extend_apply ⟨_, hmem⟩, F.glue _ (f u) 0 (Complex.arg (u : ℂ))]
  · congr 2
    rw [Complex.ofReal_zero, zero_add, ← Circle.coe_exp, Circle.exp_arg]
  · simp only [slopeLoop, Circle.coe_exp, Complex.ofReal_zero, zero_add]

/-- The circle of a slope with a continuous function, in the filling, is a simple closed curve. -/
theorem isEmbedding_extend_slopeLoop [T2Space M] {f : Circle → ℝ} (hf : Continuous f) :
    Topology.IsEmbedding fun u => F.extend (slopeLoop T p q r s f u) := by
  simp only [F.extend_slopeLoop]
  refine ((F.contMDiff_h.continuous.comp (by fun_prop : Continuous fun u : Circle =>
    (f u, (u : ℂ)))).isClosedEmbedding fun u u' hu => ?_).isEmbedding
  exact Subtype.ext (F.h_injective hu).1

/-- **The circle of a slope bounds a meridian disc of the new solid torus**, which meets the
boundary of the solid torus in its boundary circle only. -/
theorem exists_disc [T2Space M] {f : Circle → ℝ} (hf : Continuous f) :
    ∃ D : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧ range D ⊆ F.solidTorus ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ F.h '' (univ ×ˢ sphere (0 : ℂ) 1) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = F.extend (slopeLoop T p q r s f u) := by
  refine ⟨fun z => F.h (‖(z : ℂ)‖ * f (Circle.exp (Complex.arg (z : ℂ))), z), ?_, ?_, ?_, ?_⟩
  · refine ((F.contMDiff_h.continuous.comp
      (((continuous_norm_mul_comp_exp_arg hf).comp continuous_subtype_val).prodMk
        continuous_subtype_val)).isClosedEmbedding fun z z' hz => ?_).isEmbedding
    exact Subtype.ext (F.h_injective hz).1
  · rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem _ ⟨mem_univ _, z.2⟩
  · intro z
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hz⟩
      rw [mem_sphere_zero_iff_norm] at hw
      rw [← (F.h_injective hz).1, hw]
    · exact fun hz => mem_image_of_mem _ ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hz⟩
  · intro z u hz
    rw [F.extend_slopeLoop]
    simp only [hz, Circle.norm_coe, one_mul, Circle.exp_arg]

end Filling

end FloerAnalysis.Surgery
