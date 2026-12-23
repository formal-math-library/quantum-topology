/-
Linear coordinates on the blown-up pairs of nearby points of a half space.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.Analysis.PuncturedSpaceForms

/-!
# A model of the blown-up pairs of nearby points

A pair `(X, Y)` of points of the half space is given by the base point `b = X + |Y - X| e₀`, the
ratio `κ = |Y - X| / b₀` and the direction `u` of `Y - X`.  These coordinates extend to the
blown-up pairs: the points meet in the interior at `κ = 0` and on the boundary at `b₀ = 0`, and
the boundary is met by the first point at `κ = 1` and by the second at `(1 - κ) + κ u₀ = 0`, for
`|u| = 1`.  In the cone coordinates `a = 1 - κ`, `z = κ u` the last two are linear.

## Main definitions

* `BVBFV.modelPair`, `BVBFV.pairModel`: the pair with given coordinates and the coordinates.
* `BVBFV.ofCone`, `BVBFV.toCone`: the change to cone coordinates.
* `BVBFV.modelSet`, `BVBFV.coneSet`: the closed domains over a set of base points.
* `BVBFV.pullForm`: pull-back of forms between vector spaces.

## Main results

* `BVBFV.modelPair_pairModel`, `BVBFV.pairModel_modelPair`: the coordinates are inverse.
* `BVBFV.nearbyPairMap_toNearby`: their relation with the coordinates of nearby pairs.
-/

open Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The vector space of coordinates near a point of an `n + 1`-manifold. -/
abbrev Coord (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- Coordinates `((b, κ), u)` of a blown-up pair. -/
abbrev ModelPoint (n : ℕ) : Type := (Coord n × ℝ) × Coord n

/-- Coordinates `(b, a, z)` of a blown-up pair in which both walls are linear. -/
abbrev ConePoint (n : ℕ) : Type := Coord n × ℝ × Coord n

section Pullback

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

/-- The pull-back of a form between vector spaces. -/
def pullForm (f : E → F) (H : F → F [⋀^Fin k]→L[ℝ] ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (H (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- Pull-backs compose. -/
theorem pullForm_comp {g : F → G} {f : E → F} (H : G → G [⋀^Fin k]→L[ℝ] ℝ) {x : E}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    pullForm f (pullForm g H) x = pullForm (g ∘ f) H x := by
  ext v
  simp only [pullForm, fderiv_comp x hg hf]
  rfl

/-- Pull-backs by maps which agree near a point agree there. -/
theorem pullForm_congr {f f' : E → F} (H : F → F [⋀^Fin k]→L[ℝ] ℝ) {x : E}
    (h : f =ᶠ[𝓝 x] f') : pullForm f H x = pullForm f' H x := by
  rw [pullForm, pullForm, h.fderiv_eq, h.self_of_nhds]

/-- A pull-back only sees the form at the image. -/
theorem pullForm_congr_form (f : E → F) {H H' : F → F [⋀^Fin k]→L[ℝ] ℝ} {x : E}
    (h : H (f x) = H' (f x)) : pullForm f H x = pullForm f H' x := by
  rw [pullForm, pullForm, h]

/-- The pull-back of a form smooth on a set by a map smooth near the set is smooth. -/
theorem contDiffWithinAt_pullForm {f : E → F} {H : F → F [⋀^Fin k]→L[ℝ] ℝ} {S : Set E}
    {T : Set F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hH : ContDiffWithinAt ℝ ∞ H T (f x))
    (hST : MapsTo f S T) : ContDiffWithinAt ℝ ∞ (pullForm f H) S x :=
  Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp_contDiffWithinAt x
    ((hH.comp x hf.contDiffWithinAt hST).prodMk (hf.fderiv_right (by simp)).contDiffWithinAt)

/-- The derivative of a pull-back is the pull-back of the derivative. -/
theorem extDeriv_pullForm {f : E → F} {H : F → F [⋀^Fin k]→L[ℝ] ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hH : DifferentiableAt ℝ H (f x)) :
    extDeriv (pullForm f H) x = pullForm f (extDeriv H) x :=
  extDeriv_pullback hH hf PuncturedSpaceForms.two_le_top

end Pullback

variable {n : ℕ}

/-- The unit vector across the wall. -/
abbrev normalVector (n : ℕ) : Coord n := EuclideanSpace.single 0 1

/-- The pair with model coordinates `((b, κ), u)`. -/
def modelPair (c : ModelPoint n) : Coord n × Coord n :=
  (c.1.1 - (c.1.1 0 * c.1.2) • normalVector n,
    c.1.1 - (c.1.1 0 * c.1.2) • normalVector n + (c.1.1 0 * c.1.2) • NormedSpace.normalize c.2)

/-- The model coordinates of a pair. -/
def pairModel (q : Coord n × Coord n) : ModelPoint n :=
  ((q.1 + ‖q.2 - q.1‖ • normalVector n, ‖q.2 - q.1‖ / (q.1 0 + ‖q.2 - q.1‖)),
    NormedSpace.normalize (q.2 - q.1))

/-- The model coordinates with given cone coordinates. -/
def ofCone (d : ConePoint n) : ModelPoint n :=
  ((d.1, ‖d.2.2‖ / (d.2.1 + ‖d.2.2‖)), NormedSpace.normalize d.2.2)

/-- The cone coordinates with given model coordinates. -/
def toCone (c : ModelPoint n) : ConePoint n :=
  (c.1.1, 1 - c.1.2, c.1.2 • NormedSpace.normalize c.2)

/-- The coordinates of nearby pairs with given model coordinates. -/
def toNearby (c : ModelPoint n) : NearbyPair n :=
  (WithLp.toLp 2 fun i => c.1.1 i.succ, c.1.1 0, (1 - c.1.2) • normalVector n, c.1.2,
    NormedSpace.normalize c.2)

/-- The closed domain of model coordinates over the base points in `B`, with `κ < ε`. -/
def modelSet (B : Set (Coord n)) (ε : ℝ) : Set (ModelPoint n) :=
  {c | c.1.1 ∈ B ∧ 0 ≤ c.1.2 ∧ c.1.2 ≤ 1 ∧ c.1.2 < ε ∧ c.2 ≠ 0 ∧
    0 ≤ (1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0}

/-- The closed domain of cone coordinates over the base points in `B`. -/
def coneSet (B : Set (Coord n)) : Set (ConePoint n) :=
  {d | d.1 ∈ B ∧ 0 ≤ d.2.1 ∧ 0 ≤ d.2.1 + d.2.2 0 ∧ d.2 ≠ 0}

/-- The zeroth coordinate of the normalised vector. -/
theorem normalize_apply_zero (u : Coord n) :
    NormedSpace.normalize u 0 = ‖u‖⁻¹ * u 0 := by
  simp [NormedSpace.normalize]

/-- **The pair of the coordinates of a pair.** -/
theorem modelPair_pairModel {q : Coord n × Coord n}
    (hden : q.1 0 + ‖q.2 - q.1‖ ≠ 0) : modelPair (pairModel q) = q := by
  have hb : (pairModel q).1.1 0 * (pairModel q).1.2 = ‖q.2 - q.1‖ := by
    simp [pairModel]
    field_simp
  refine Prod.ext ?_ ?_
  · simp only [modelPair, hb]
    simp [pairModel]
  · simp only [modelPair, hb]
    simp [pairModel]

/-- **The coordinates of the pair of coordinates.** -/
theorem pairModel_modelPair {c : ModelPoint n} (hu : c.2 ≠ 0) (hb : 0 < c.1.1 0)
    (hκ : 0 < c.1.2) :
    pairModel (modelPair c) = (c.1, NormedSpace.normalize c.2) := by
  have hpos : 0 < c.1.1 0 * c.1.2 := mul_pos hb hκ
  have hz : (modelPair c).2 - (modelPair c).1 =
      (c.1.1 0 * c.1.2) • NormedSpace.normalize c.2 := by simp [modelPair]
  have hn : ‖(modelPair c).2 - (modelPair c).1‖ = c.1.1 0 * c.1.2 := by
    rw [hz, norm_smul, NormedSpace.norm_normalize hu, mul_one, Real.norm_of_nonneg hpos.le]
  have h0 : (modelPair c).1 0 = c.1.1 0 - c.1.1 0 * c.1.2 := by simp [modelPair]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [pairModel, hn]
    simp [modelPair]
  · simp only [pairModel, hn, h0, sub_add_cancel]
    field_simp
  · simp only [pairModel, hz]
    rw [NormedSpace.normalize_smul_of_pos hpos, NormedSpace.normalize_normalize]

/-- The pair only sees the direction. -/
theorem modelPair_normalize (c : ModelPoint n) :
    modelPair (c.1, NormedSpace.normalize c.2) = modelPair c := by
  simp [modelPair]

/-- The coordinates of nearby pairs give the same pair. -/
theorem nearbyPairMap_toNearby (c : ModelPoint n) :
    nearbyPairMap (toNearby c) = modelPair c := by
  have h : (WithLp.toLp 2 (Fin.cons 0 fun i => (toNearby c).1 i) : Coord n) =
      c.1.1 - (c.1.1 0) • normalVector n := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [toNearby, Fin.succ_ne_zero]
  simp only [nearbyPairMap, h, modelPair]
  simp only [toNearby, sub_smul, smul_add, smul_sub, smul_smul, one_smul, ← add_assoc]
  refine Prod.ext ?_ ?_ <;> module

/-- The model coordinates of the cone coordinates of model coordinates. -/
theorem ofCone_toCone {c : ModelPoint n} (hu : c.2 ≠ 0) (hκ : 0 < c.1.2) :
    ofCone (toCone c) = (c.1, NormedSpace.normalize c.2) := by
  have hn : ‖(toCone c).2.2‖ = c.1.2 := by
    show ‖c.1.2 • NormedSpace.normalize c.2‖ = c.1.2
    rw [norm_smul, NormedSpace.norm_normalize hu, mul_one, Real.norm_of_nonneg hκ.le]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · simp only [ofCone, hn]
    simp [toCone]
  · show NormedSpace.normalize (c.1.2 • NormedSpace.normalize c.2) = _
    rw [NormedSpace.normalize_smul_of_pos hκ, NormedSpace.normalize_normalize]

/-- The cone coordinates of a model point lie in the cone domain. -/
theorem toCone_mem_coneSet {B : Set (Coord n)} {ε : ℝ} {c : ModelPoint n}
    (hc : c ∈ modelSet B ε) : toCone c ∈ coneSet B := by
  obtain ⟨hb, h0, h1, -, hu, hq⟩ := hc
  refine ⟨hb, sub_nonneg.2 h1, ?_, fun h => ?_⟩
  · have hpos : 0 < ‖c.2‖ := norm_pos_iff.2 hu
    show 0 ≤ 1 - c.1.2 + (c.1.2 • NormedSpace.normalize c.2) 0
    rw [show (c.1.2 • NormedSpace.normalize c.2) 0 = c.1.2 * (‖c.2‖⁻¹ * c.2 0) by
      simp [normalize_apply_zero],
      show 1 - c.1.2 + c.1.2 * (‖c.2‖⁻¹ * c.2 0) =
        ((1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0) / ‖c.2‖ by field_simp]
    exact div_nonneg hq hpos.le
  · obtain ⟨ha, hz⟩ := Prod.ext_iff.1 h
    have hκ : c.1.2 = 1 := (sub_eq_zero.1 (show (1 : ℝ) - c.1.2 = 0 from ha)).symm
    simp [toCone, hκ] at hz
    exact hu hz

/-- The model coordinates of a cone point off the axis lie in the model domain. -/
theorem ofCone_mem_modelSet {B : Set (Coord n)} {d : ConePoint n} (hd : d ∈ coneSet B)
    (hz : d.2.2 ≠ 0) {ε : ℝ} (hε : ‖d.2.2‖ / (d.2.1 + ‖d.2.2‖) < ε) :
    ofCone d ∈ modelSet B ε := by
  obtain ⟨hb, ha, hq, -⟩ := hd
  have hpos : 0 < ‖d.2.2‖ := norm_pos_iff.2 hz
  have hden : 0 < d.2.1 + ‖d.2.2‖ := by linarith
  refine ⟨hb, div_nonneg hpos.le hden.le, (div_le_one hden).2 (by linarith), hε,
    by simpa [ofCone] using hz, ?_⟩
  show 0 ≤ (1 - ‖d.2.2‖ / (d.2.1 + ‖d.2.2‖)) * ‖NormedSpace.normalize d.2.2‖ +
    ‖d.2.2‖ / (d.2.1 + ‖d.2.2‖) * NormedSpace.normalize d.2.2 0
  rw [NormedSpace.norm_normalize hz, normalize_apply_zero,
    show (1 - ‖d.2.2‖ / (d.2.1 + ‖d.2.2‖)) * 1 +
        ‖d.2.2‖ / (d.2.1 + ‖d.2.2‖) * (‖d.2.2‖⁻¹ * d.2.2 0) =
      (d.2.1 + d.2.2 0) / (d.2.1 + ‖d.2.2‖) by field_simp; ring]
  exact div_nonneg hq hden.le

/-- The pair with given coordinates is smooth where the direction does not vanish. -/
theorem contDiffAt_modelPair {c : ModelPoint n} (hu : c.2 ≠ 0) :
    ContDiffAt ℝ ∞ (modelPair (n := n)) c := by
  have hb : ContDiff ℝ ∞ fun c : ModelPoint n => c.1.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp contDiff_fst.fst
  have hs : ContDiffAt ℝ ∞ (fun c : ModelPoint n => c.1.1 0 * c.1.2) c :=
    (hb.mul contDiff_fst.snd).contDiffAt
  have hX := contDiff_fst.fst.contDiffAt.sub (hs.smul (contDiffAt_const (c := normalVector n)))
  exact hX.prodMk (hX.add (hs.smul
    ((PuncturedSpaceForms.contDiffAt_normalize hu).comp c contDiffAt_snd)))

/-- The coordinates of a pair are smooth off the diagonal over positive base heights. -/
theorem contDiffAt_pairModel {q : Coord n × Coord n} (hne : q.1 ≠ q.2)
    (hden : q.1 0 + ‖q.2 - q.1‖ ≠ 0) : ContDiffAt ℝ ∞ (pairModel (n := n)) q := by
  have hz : q.2 - q.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hsub : ContDiffAt ℝ ∞ (fun q : Coord n × Coord n => q.2 - q.1) q :=
    contDiffAt_snd.sub contDiffAt_fst
  have hN : ContDiffAt ℝ ∞ (fun q : Coord n × Coord n => ‖q.2 - q.1‖) q := hsub.norm ℝ hz
  have h0 : ContDiffAt ℝ ∞ (fun q : Coord n × Coord n => q.1 0) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp contDiff_fst).contDiffAt
  exact ((contDiffAt_fst.add (hN.smul contDiffAt_const)).prodMk
    (hN.div (h0.add hN) hden)).prodMk
    (ContDiffAt.comp (g := NormedSpace.normalize) q (PuncturedSpaceForms.contDiffAt_normalize hz) hsub)

/-- The model coordinates of cone coordinates are smooth off the axis. -/
theorem contDiffAt_ofCone {d : ConePoint n} (hz : d.2.2 ≠ 0)
    (hden : d.2.1 + ‖d.2.2‖ ≠ 0) : ContDiffAt ℝ ∞ (ofCone (n := n)) d := by
  have hN : ContDiffAt ℝ ∞ (fun d : ConePoint n => ‖d.2.2‖) d :=
    contDiff_snd.snd.contDiffAt.norm ℝ hz
  exact (contDiffAt_fst.prodMk (hN.div (contDiff_snd.fst.contDiffAt.add hN) hden)).prodMk
    (ContDiffAt.comp (g := NormedSpace.normalize) d (PuncturedSpaceForms.contDiffAt_normalize hz)
      contDiff_snd.snd.contDiffAt)

/-- The cone coordinates are smooth where the direction does not vanish. -/
theorem contDiffAt_toCone {c : ModelPoint n} (hu : c.2 ≠ 0) :
    ContDiffAt ℝ ∞ (toCone (n := n)) c :=
  contDiff_fst.fst.contDiffAt.prodMk (((contDiff_const.sub contDiff_fst.snd).contDiffAt).prodMk
    (contDiff_fst.snd.contDiffAt.smul
      ((PuncturedSpaceForms.contDiffAt_normalize hu).comp c contDiffAt_snd)))

/-- The coordinates of nearby pairs are smooth where the direction does not vanish. -/
theorem contDiffAt_toNearby {c : ModelPoint n} (hu : c.2 ≠ 0) :
    ContDiffAt ℝ ∞ (toNearby (n := n)) c := by
  have hh : ContDiff ℝ ∞ fun c : ModelPoint n =>
      (WithLp.toLp 2 fun i => c.1.1 i.succ : EuclideanSpace ℝ (Fin n)) :=
    contDiff_euclidean.2 fun i =>
      show ContDiff ℝ ∞ fun c : ModelPoint n => EuclideanSpace.proj (𝕜 := ℝ) i.succ c.1.1 from
        (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff.comp contDiff_fst.fst
  exact hh.contDiffAt.prodMk
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp
        contDiff_fst.fst).contDiffAt).prodMk
      ((((contDiff_const.sub contDiff_fst.snd).smul contDiff_const).contDiffAt).prodMk
        (contDiff_fst.snd.contDiffAt.prodMk
          ((PuncturedSpaceForms.contDiffAt_normalize hu).comp c contDiffAt_snd))))

end BVBFV
