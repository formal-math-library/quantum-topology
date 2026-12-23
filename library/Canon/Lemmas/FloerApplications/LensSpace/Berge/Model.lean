/-
The simple knot with its integral surgeries.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Tube
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# The model of the surgered simple knot

A tubed simple knot is the knot of a datum in `L(p, q)` with the tube given by the torus
coordinates; it has a lift to the sphere which after a period is moved by the `i`-th power of the
generator of the group.  A surgery of it with the integral coefficient `n` glues a solid torus by
`(θ, exp (u + (n θ - t) I)) ↦ (t, exp (u + θ I))`, so that the new meridian is the pushed off knot
with `n` meridians added.

## Main definitions

* `FarFloer.LensBerge.TubedKnot`: the simple knot with its tube.
* `FarFloer.LensBerge.TubedKnot.lift`: the lift of the tube to the sphere.
* `FarFloer.LensBerge.Surgered`: an integral surgery of it.

## Main results

* `FarFloer.LensBerge.nonempty_tubedKnot`, `FarFloer.LensBerge.exists_surgered`: they exist.
* `FarFloer.LensBerge.TubedKnot.proj_point_mem_range_iff`: the points of the knot in coordinates.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

variable {d : Datum} {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}

/-- The simple knot of a datum in an oriented lens space, with its tube in torus coordinates. -/
structure TubedKnot (d : Datum) {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    (oL : Manifold.Orientation (𝓡 3) L) where
  /-- The projection of the sphere. -/
  proj : Projection d.p d.q oL
  /-- The radius of the disc bundle. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1 / 4
  /-- The knot. -/
  knot : Knot.Link (𝓡 3) L 1
  /-- The tube. -/
  tube : Knot.Tube knot
  preservesOrientation : tube.PreservesOrientation oL
  tube_apply : ∀ θ w, tube 0 (θ, w) = proj (d.chart (θ, shrink radius w))

/-- The simple knot with its tube exists. -/
theorem nonempty_tubedKnot [T2Space L] (hL : Manifold3.IsOrientedLensSpace d.p d.q oL) :
    Nonempty (TubedKnot d oL) := by
  obtain ⟨π'⟩ := nonempty_projection hL
  obtain ⟨δ, K, T, hδ, hδ', hT, hTeq⟩ := d.exists_tube π'
  exact ⟨⟨π', δ, hδ, hδ', K, T, hT, hTeq⟩⟩

namespace TubedKnot

variable (S : TubedKnot d oL)

/-- The disc coordinate of the tube lies well inside the range of the coordinates. -/
theorem norm_shrink_lt_half (w : ℂ) : ‖shrink S.radius w‖ < 1 / 2 :=
  (norm_shrink_lt S.radius_pos w).trans_le (S.radius_le.trans (by norm_num))

/-- The lift of the tube to the sphere. -/
def lift (x : ℝ × ℂ) : S3 := d.chart (x.1, shrink S.radius x.2)

/-- The lift lies over the tube. -/
theorem proj_lift (θ : ℝ) (w : ℂ) : S.proj (S.lift (θ, w)) = S.tube 0 (θ, w) :=
  (S.tube_apply θ w).symm

/-- The lift is smooth. -/
theorem contMDiff_lift : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ S.lift := fun x =>
  ContMDiffAt.comp (g := d.chart) (f := fun x : ℝ × ℂ => (x.1, shrink S.radius x.2)) x
    (d.contMDiffAt_chart (S.norm_shrink_lt_half x.2))
    (contDiff_fst.prodMk ((contDiff_shrink S.radius).comp contDiff_snd)).contMDiff.contMDiffAt

/-- After a period the lift is moved by the `i`-th power of the generator. -/
theorem lift_add_two_pi (θ : ℝ) (w : ℂ) :
    zc (S.lift (θ + 2 * π, w)) =
        Complex.exp (((2 * π * d.i / d.p : ℝ) : ℂ) * Complex.I) * zc (S.lift (θ, w)) ∧
      wc (S.lift (θ + 2 * π, w)) =
        Complex.exp (((2 * π * (d.q * d.i) / d.p : ℝ) : ℂ) * Complex.I) * wc (S.lift (θ, w)) := by
  have hw := S.norm_shrink_lt_half w
  have h0 := Ioo_subset_Icc_self (Datum.height_mem θ hw)
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
  change zc (point _ _ _) = _ * zc (point _ _ _) ∧ wc (point _ _ _) = _ * wc (point _ _ _)
  rw [(d.angle_add_two_pi θ _).1, (d.angle_add_two_pi θ _).2, Datum.height_add_two_pi,
    zc_point h0, zc_point h0, wc_point h0, wc_point h0]
  constructor
  · rw [mul_left_comm _ (radiusZ _ : ℂ), ← Complex.exp_add, Datum.riseA]
    congr 2
    push_cast
    ring
  · rw [mul_left_comm _ (radiusW _ : ℂ), ← Complex.exp_add]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨d.e, ?_⟩
    have : (d.a : ℂ) = d.q * d.i + d.p * d.e := by exact_mod_cast d.a_eq
    have hp' : (d.p : ℂ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
    rw [Datum.riseB]
    push_cast
    rw [this]
    field_simp
    ring

/-- The second coordinate of the lift of the knot: positive modulus, angle `angleB`. -/
theorem wc_lift_zero (θ : ℝ) :
    wc (S.lift (θ, 0)) = (radiusW (Datum.height θ 0) : ℂ) *
        Complex.exp ((d.angleB θ 0 : ℂ) * Complex.I) ∧ 0 < radiusW (Datum.height θ 0) := by
  have h : Datum.height θ 0 ∈ Ioo (-1) 1 := Datum.height_mem θ (by simp)
  refine ⟨?_, Real.sqrt_pos.2 (by linarith [h.2])⟩
  simp only [lift, shrink_zero, Datum.chart]
  exact wc_point (Ioo_subset_Icc_self h) _ _

/-- The knot consists of the classes of the core of the chart. -/
theorem range_knot : Set.range (S.knot 0) = Set.range fun θ => S.proj (d.chart (θ, 0)) := by
  congr 1
  funext θ
  rw [← S.tube.core 0 θ, S.tube_apply, shrink_zero]

/-- The points of the knot in coordinates. -/
theorem proj_point_mem_range_iff {v A B : ℝ} (hv : v ∈ Ioo (-1) 1) :
    S.proj (point v A B) ∈ Set.range (S.knot 0) ↔
      ∃ θ : ℝ, ∃ M c : ℤ, v = Datum.height θ 0 ∧ A = d.angleA θ 0 + 2 * π * M / d.p ∧
        B = d.angleB θ 0 + 2 * π * (d.q * M + d.p * c) / d.p := by
  rw [S.range_knot]
  refine exists_congr fun θ => ?_
  refine (S.proj.eq_iff_exists d.p_pos (Datum.height_mem θ (by simp)) hv).trans ?_
  exact ⟨fun ⟨h, M, c, hA, hB⟩ => ⟨M, c, h.symm, hA, hB⟩,
    fun ⟨M, c, h, hA, hB⟩ => ⟨h.symm, M, c, hA, hB⟩⟩

end TubedKnot

variable [T2Space L]

/-- An integral surgery with coefficient `n` along the tube of a tubed simple knot. -/
structure Surgered (S : TubedKnot d oL) (n : ℤ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) where
  /-- The embedding of the complement of the knot. -/
  embed : S.knot.complement → M
  /-- The new solid torus. -/
  solid : ℝ × ℂ → M
  isOpenEmbedding_embed : Topology.IsOpenEmbedding embed
  contMDiff_embed : ContMDiff (𝓡 3) (𝓡 3) ∞ embed
  exists_orientation : ∃ oU : Manifold.Orientation (𝓡 3) S.knot.complement,
    oU.Preserves oL Subtype.val ∧ oU.Preserves oM embed
  contMDiff_solid : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ solid
  preserves_solid : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).Preserves oM solid
  range_union_range : Set.range embed ∪ Set.range solid = Set.univ
  embed_eq : ∀ (y : S.knot.complement) (t u θ : ℝ),
    (y : L) = S.tube 0 (θ, Complex.exp ((u : ℂ) + ((n * θ - t : ℝ) : ℂ) * Complex.I)) →
      embed y = solid (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))

/-- Every integral surgery exists, as a closed manifold. -/
theorem exists_surgered [CompactSpace L] (S : TubedKnot d oL) (n : ℤ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (oM : Manifold.Orientation (𝓡 3) M), Nonempty (Surgered S n oM) := by
  have hdet : ∀ i : Fin 1, (![0] : Fin 1 → ℤ) i * (![n] : Fin 1 → ℤ) i -
      (![1] : Fin 1 → ℤ) i * (![-1] : Fin 1 → ℤ) i = 1 := fun i => by simp
  obtain ⟨oM, e, h, h1, h2, h3, h4, h5, h6, h7⟩ :=
    Manifold3.exists_surgery_data S.tube ![n] ![1] ![-1] ![0] hdet oL S.preservesOrientation
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oM,
    ⟨⟨e, h 0, h1, h2, h3, h4 0, h5 0, ?_, fun y t u θ hy => h7 0 y t u θ ?_⟩⟩⟩
  · rw [← h6]
    congr 1
    refine (Set.iUnion_eq_const fun i => ?_).symm
    rw [Subsingleton.elim i 0]
  · rw [hy]
    simp [sub_eq_add_neg]

end FarFloer.LensBerge

end
