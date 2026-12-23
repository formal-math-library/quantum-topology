/-
The smooth structure that fans give to the regions around the walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.OpenStar
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.SmoothSphere.Fan
import Canon.Lemmas.OrientedStratified.Isotopy
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The atlas of the fans

The fans at the vertices of the walls are the charts of a smooth structure on the regions around the
walls: where two of them are defined both are affine, because the walls are a full subcomplex.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.fanCoords`: the real coordinates of a fan.
* `DefectTQFT.StratifiedComplex.fanChartedSpace`, `DefectTQFT.StratifiedComplex.isManifold_fan`
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

theorem card_le_three {s : Finset ℕ} (hs : s ∈ S.faces) : s.card ≤ 3 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  have h1 := S.card_le hy
  have h2 := y.1.is_le
  omega

/-- Around a point of an open triangle there are only points of this triangle. -/
theorem eventually_support_eq {x : S.Space} {s : Finset ℕ} (hx : S.support x.1 = s)
    (hs : s.card = 3) : ∀ᶠ y in 𝓝 x, S.support y.1 = s := by
  have h1 : ∀ᶠ y : S.Space in 𝓝 x, ∀ v ∈ s, y.1 v ≠ 0 := by
    refine (Filter.eventually_all_finset s).2 fun v hv => ?_
    have hc : Continuous fun y : S.Space => y.1 v :=
      (continuous_apply v).comp continuous_subtype_val
    exact hc.continuousAt.eventually_ne ((ne_zero_iff_mem_support x v).2 (hx ▸ hv))
  filter_upwards [h1] with y hy
  exact (Finset.eq_of_subset_of_card_le (fun v hv => (ne_zero_iff_mem_support y v).1 (hy v hv))
    ((card_le_three y.2.2.2.1).trans hs.ge)).symm

variable (S) in
/-- The real coordinates of the point to which a fan carries a point. -/
def fanCoords (z : ℕ → ℂ) (x : S.Space) : Fin 2 → ℝ :=
  ![(S.fanMap z x).re, (S.fanMap z x).im]

/-- The linear map of the plane that carries the two unit vectors to `b` and `c`. -/
def planeMap (b c : ℂ) : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![b.re, c.re; b.im, c.im])

theorem planeMap_apply (b c : ℂ) (w : Fin 2 → ℝ) :
    planeMap b c w = ![w 0 * b.re + w 1 * c.re, w 0 * b.im + w 1 * c.im] := by
  ext i
  fin_cases i <;>
    simp [planeMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem det_planeMap (b c : ℂ) : (planeMap b c).det = (starRingEnd ℂ b * c).im := by
  have h : (planeMap b c).det = Matrix.det !![b.re, c.re; b.im, c.im] := LinearMap.det_toLin' _
  rw [h, Matrix.det_fin_two_of, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- An affine map has the sign of its determinant as local degree. -/
theorem hasLocalDegree_add {σ : ℤˣ} {A : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hA : 0 < sign σ * A.det)
    (c w : Fin 2 → ℝ) : HasLocalDegree σ (fun w => c + A w) w := by
  have hd : A.det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hA
    exact lt_irrefl _ hA
  let B := A.toContinuousLinearEquivOfDetNeZero hd
  refine ⟨B, hA, (isOrientationPreservingAt_add_left (B.symm c) w).congr (Eventually.of_forall
    fun w => ?_)⟩
  show B.symm c + w = B.symm (c + B w)
  rw [map_add, B.symm_apply_apply]

/-- A fan on a triangle, from the coordinates of the triangle. -/
theorem fanCoords_eq {x : S.Space} {s : Finset ℕ} (hs : s.card = 2 + 1) (hx : S.support x.1 = s)
    (z : ℕ → ℂ) : S.fanCoords z x =
      ![(z (s.orderEmbOfFin hs 0)).re, (z (s.orderEmbOfFin hs 0)).im] +
        planeMap (z (s.orderEmbOfFin hs 1) - z (s.orderEmbOfFin hs 0))
          (z (s.orderEmbOfFin hs 2) - z (s.orderEmbOfFin hs 0)) (simplexCoords hs x.1) := by
  have hsum : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β),
      ∑ v ∈ s, F v = ∑ i, F (s.orderEmbOfFin hs i) := fun F => by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s hs]
    exact Finset.sum_image fun i _ j _ hij => (s.orderEmbOfFin hs).injective hij
  have hsub : s ⊆ S.vertexFinset := hx ▸ Finset.filter_subset _ _
  have hzero : ∀ v ∉ s, x.1 v = 0 := fun v hv => eq_zero_of_support_subset x hx.subset hv
  have h1 : ∑ i, x.1 (s.orderEmbOfFin hs i) = 1 := by
    rw [← hsum, ← x.2.2.2.2]
    exact Finset.sum_subset hsub fun v _ hv => hzero v hv
  have h2 : S.fanMap z x = ∑ i, (x.1 (s.orderEmbOfFin hs i) : ℂ) * z (s.orderEmbOfFin hs i) := by
    rw [← hsum fun v => (x.1 v : ℂ) * z v]
    exact (Finset.sum_subset hsub fun v _ hv => by simp [hzero v hv]).symm
  rw [Fin.sum_univ_three] at h1 h2
  have e0 : simplexCoords hs x.1 0 = x.1 (s.orderEmbOfFin hs 1) := rfl
  have e1 : simplexCoords hs x.1 1 = x.1 (s.orderEmbOfFin hs 2) := rfl
  rw [planeMap_apply, e0, e1]
  ext i
  fin_cases i
  · simp [fanCoords, h2]
    linear_combination (z (s.orderEmbOfFin hs 0)).re * h1
  · simp [fanCoords, h2]
    linear_combination (z (s.orderEmbOfFin hs 0)).im * h1

theorem isTop_of_card_eq {s : Finset ℕ} (hs : s ∈ S.faces) (hc : s.card = 3) : S.IsTop s := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  have h1 := S.card_le hy
  have h2 := y.1.is_le
  exact ⟨y, hy, by omega⟩

/-- A fan preserves the orientation of the triangles at its vertex. -/
theorem IsFan.orient_mul_det_pos {v : ℕ} {z : ℕ → ℂ} (h : S.IsFan v z) {s : Finset ℕ}
    (hs : s.card = 2 + 1) (hf : s ∈ S.faces) (hv : v ∈ s) :
    0 < sign (S.orient s) * (planeMap (z (s.orderEmbOfFin hs 1) - z (s.orderEmbOfFin hs 0))
      (z (s.orderEmbOfFin hs 2) - z (s.orderEmbOfFin hs 0))).det := by
  set e := s.orderEmbOfFin hs
  have hset : s = {e 0, e 1, e 2} := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s hs]
    rw [show (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} from rfl, Finset.image_insert,
      Finset.image_insert, Finset.image_singleton]
  obtain ⟨y, hy, hyc⟩ := isTop_of_card_eq hf hs
  -- the sign in the link
  have key : ∀ a b : ℕ, a < b → s = insert v {a, b} → v ≠ a → v ≠ b →
      0 < sign (S.orient s * (-1) ^ (({a, b} : Finset ℕ).filter (v < ·)).card) *
        (starRingEnd ℂ (z a) * z b).im := by
    intro a b hab hsab hva hvb
    have htop : (S.link v).IsTop {a, b} := ⟨y, by
      rw [← hy, hsab]
      exact if_neg (by simp [hva, hvb]), by rw [Finset.card_pair hab.ne]; omega⟩
    have h1 := h.orient_mul_im_pos a b hab htop
    rwa [orient_link htop, ← hsab, shuffleSign_singleton_right] at h1
  have h01 : e 0 < e 1 := (s.orderEmbOfFin hs).strictMono (by decide)
  have h12 : e 1 < e 2 := (s.orderEmbOfFin hs).strictMono (by decide)
  have h02 := h01.trans h12
  have hz := h.apply_self
  rw [det_planeMap]
  rw [hset] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · have h1 := key _ _ h12 hset h01.ne h02.ne
    rw [Finset.filter_true_of_mem (by simp [h01, h02]), Finset.card_pair h12.ne] at h1
    simpa [hz] using h1
  · have h1 := key _ _ h02 (hset.trans (Finset.insert_comm _ _ _)) h01.ne' h12.ne
    rw [Finset.filter_insert, if_neg h01.not_gt, Finset.filter_singleton, if_pos h12,
      Finset.card_singleton, pow_one, sign_mul] at h1
    convert h1 using 1
    simp [hz, sign]
    ring
  · have h1 := key _ _ h01 (hset.trans (by ext; simp; tauto)) h02.ne' h12.ne'
    rw [Finset.filter_false_of_mem (by simp [h02.le, h12.le]), Finset.card_empty, pow_zero,
      mul_one] at h1
    convert h1 using 2
    simp [hz]
    ring

/-- On a triangle at its vertex a fan determines every linear extension through a smooth map. -/
theorem IsFan.exists_contDiff {v : ℕ} {z : ℕ → ℂ} (h : S.IsFan v z) {x : S.Space}
    (hv : 0 < x.1 v) (hc : (S.support x.1).card = 3) (z' : ℕ → ℂ) :
    ∃ K : (Fin 2 → ℝ) → Fin 2 → ℝ, ContDiff ℝ ∞ K ∧
      ∀ᶠ y in 𝓝 x, S.fanCoords z' y = K (S.fanCoords z y) := by
  have h1 := h.orient_mul_det_pos hc x.2.2.2.1 ((ne_zero_iff_mem_support x v).1 hv.ne')
  set e := (S.support x.1).orderEmbOfFin hc
  have hd : (planeMap (z (e 1) - z (e 0)) (z (e 2) - z (e 0))).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  let A := (planeMap (z (e 1) - z (e 0)) (z (e 2) - z (e 0))).toContinuousLinearEquivOfDetNeZero hd
  have hA : ∀ w, A w = planeMap (z (e 1) - z (e 0)) (z (e 2) - z (e 0)) w := fun w => rfl
  refine ⟨fun p => ![(z' (e 0)).re, (z' (e 0)).im] +
    planeMap (z' (e 1) - z' (e 0)) (z' (e 2) - z' (e 0))
      (A.symm (p - ![(z (e 0)).re, (z (e 0)).im])), by fun_prop, ?_⟩
  filter_upwards [eventually_support_eq rfl hc] with y hy
  rw [fanCoords_eq hc hy, fanCoords_eq hc hy, add_sub_cancel_left, ← hA, A.symm_apply_apply]

/-- An open embedding of an open set is a partial homeomorphism. -/
theorem exists_openPartialHomeomorph_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] {U : Set X} (hU : IsOpen U) {f : X → Y}
    (hf : IsOpenEmbedding (U.domRestrict f)) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = U ∧ ⇑e = f :=
  ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injOn_iff_injective.2 hf.injective).toPartialEquiv f U)
    (continuousOn_iff_continuous_domRestrict.2 hf.continuous) hf.isOpenMap hU, rfl, rfl⟩

/-- A fan is a chart of every open part of the complex that meets the open star. -/
theorem IsFan.exists_chart {v : ℕ} {z : ℕ → ℂ} (h : S.IsFan v z) (N : Opens S.Space) [Nonempty N] :
    ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)),
      e.source = {x | 0 < x.1.1 v} ∧ ⇑e = fun x : N => WithLp.toLp 2 (S.fanCoords z x) := by
  let Λ : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)
  have hU : IsOpen {x : N | 0 < x.1.1 v} := (isOpen_star v).preimage continuous_subtype_val
  let j : {x : N | 0 < x.1.1 v} → {x : S.Space // 0 < x.1 v} := fun x => ⟨x.1.1, x.2⟩
  have hj : IsOpenEmbedding j := .of_comp j (isOpen_star v).isOpenEmbedding_subtypeVal
    (N.isOpen.isOpenEmbedding_subtypeVal.comp hU.isOpenEmbedding_subtypeVal)
  exact exists_openPartialHomeomorph_of_isOpenEmbedding hU
    (f := fun x : N => WithLp.toLp 2 (S.fanCoords z x))
    (Λ.toHomeomorph.isOpenEmbedding.comp (h.isOpenEmbedding.comp hj))

/-- The triangles are dense in the open star of a vertex with a fan. -/
theorem IsFan.frequently_card_eq {v : ℕ} {z : ℕ → ℂ} (h : S.IsFan v z) {x : S.Space}
    (hx : 0 < x.1 v) : ∃ᶠ y in 𝓝 x, (S.support y.1).card = 3 := by
  intro hn
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hn.and ((isOpen_star v).mem_nhds hx))
  let A : Set ℂ := ⋃ a ∈ S.vertexFinset, ⋃ b ∈ S.vertexFinset, affineSpan ℝ {z a, z b}
  have hA : MeasureTheory.volume A = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun a _ =>
      (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun b _ =>
        MeasureTheory.Measure.addHaar_affineSubspace _ _ fun ht => ?_
    have h1 := (collinear_pair ℝ (z a) (z b)).finrank_le_one
    rw [← direction_affineSpan, ht, AffineSubspace.direction_top, finrank_top,
      Complex.finrank_real_complex] at h1
    omega
  have hopen : IsOpen ((fun y : {y : S.Space // 0 < y.1 v} => S.fanMap z y.1) ''
      (Subtype.val ⁻¹' U)) := h.isOpenEmbedding.isOpenMap _ (hUo.preimage continuous_subtype_val)
  refine (hopen.measure_pos MeasureTheory.volume ⟨_, ⟨x, hx⟩, hxU, rfl⟩).ne'
    (MeasureTheory.measure_mono_null ?_ hA)
  rintro _ ⟨y, hy, rfl⟩
  have hface := y.1.2.2.2.1
  have hsub := subset_vertexFinset hface
  have h3 := card_le_three hface
  have h0 := (nonempty_of_mem_faces hface).card_pos
  obtain ⟨a, b, hab⟩ : ∃ a b, S.support y.1.1 = {a, b} := by
    rcases show (S.support y.1.1).card = 1 ∨ (S.support y.1.1).card = 2 by
      have h1 := (hU y.1 hy).1
      omega with h1 | h1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      exact ⟨a, a, by simpa using ha⟩
    · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h1
      exact ⟨a, b, hab⟩
  have hsum : S.fanMap z y.1 = ∑ w ∈ S.support y.1.1, y.1.1 w • z w := by
    refine (Finset.sum_subset hsub fun w _ hw => ?_).symm.trans (Finset.sum_congr rfl fun w _ => ?_)
    · simp [eq_zero_of_support_subset y.1 subset_rfl hw]
    · exact (Complex.real_smul).symm
  refine mem_biUnion (hsub (hab ▸ Finset.mem_insert_self a _)) (mem_biUnion
    (hsub (hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) ?_)
  simp only [hsum]
  refine (AffineSubspace.convex _).sum_mem (fun w _ => y.1.2.1 w) ?_ fun w hw => ?_
  · rw [← y.1.2.2.2.2]
    exact Finset.sum_subset hsub fun w _ hw => eq_zero_of_support_subset y.1 subset_rfl hw
  · rw [hab, Finset.mem_insert, Finset.mem_singleton] at hw
    exact subset_affineSpan ℝ _ (by rcases hw with rfl | rfl <;> simp)

section Atlas

variable (N : Opens S.Space) {z : ℕ → ℕ → ℂ} (hz : ∀ v, S.IsWallFace {v} → S.IsFan v (z v))
  (hN : ∀ x ∈ N, ∃ v, S.IsWallFace {v} ∧ 0 < x.1 v)

include hz hN in
theorem exists_fanChart (x : N) : ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)),
    (∃ v, S.IsWallFace {v} ∧ e.source = {x | 0 < x.1.1 v} ∧
      ⇑e = fun x : N => WithLp.toLp 2 (S.fanCoords (z v) x)) ∧ x ∈ e.source := by
  have : Nonempty N := ⟨x⟩
  obtain ⟨v, hv, hxv⟩ := hN x x.2
  obtain ⟨e, he, hef⟩ := (hz v hv).exists_chart N
  exact ⟨e, ⟨v, hv, he, hef⟩, he ▸ hxv⟩

/-- The fans at the vertices of the walls as charts of an open part of the regions around them. -/
abbrev fanChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N where
  atlas := {e | ∃ v, S.IsWallFace {v} ∧ e.source = {x | 0 < x.1.1 v} ∧
    ⇑e = fun x : N => WithLp.toLp 2 (S.fanCoords (z v) x)}
  chartAt x := (exists_fanChart N hz hN x).choose
  mem_chart_source x := (exists_fanChart N hz hN x).choose_spec.2
  chart_mem_atlas x := (exists_fanChart N hz hN x).choose_spec.1

variable {N} in
omit hN in
include hz in
/-- Where two fans are defined off the walls, they differ by a smooth map. -/
theorem exists_contDiff_fan (hS : S.HasFullWalls) {x : S.Space}
    (hx : ¬ S.IsWallFace (S.support x.1)) {v v' : ℕ} (hv : S.IsWallFace {v})
    (hv' : S.IsWallFace {v'}) (hxv : 0 < x.1 v) (hxv' : 0 < x.1 v') :
    ∃ K : (Fin 2 → ℝ) → Fin 2 → ℝ, ContDiff ℝ ∞ K ∧
      ∀ᶠ y in 𝓝 x, S.fanCoords (z v') y = K (S.fanCoords (z v) y) := by
  rcases eq_or_ne v v' with rfl | hne
  · exact ⟨id, contDiff_id, Eventually.of_forall fun y => rfl⟩
  refine (hz v hv).exists_contDiff hxv (le_antisymm (card_le_three x.2.2.2.1) ?_) (z v')
  have hsub : {v, v'} ⊆ S.support x.1 := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact (ne_zero_iff_mem_support x w).1 hxv.ne'
    · rw [Finset.mem_singleton.1 hw]
      exact (ne_zero_iff_mem_support x v').1 hxv'.ne'
  by_contra hlt
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)
  refine hx (hS _ x.2.2.2.1 fun w hw => ?_)
  rcases Finset.mem_insert.1 (heq ▸ hw) with rfl | hw
  · exact hv
  · rwa [Finset.mem_singleton.1 hw]

/-- The fans form a smooth structure off the walls. -/
theorem isManifold_fan (hS : S.HasFullWalls) (hw : ∀ x ∈ N, ¬ S.IsWallFace (S.support x.1)) :
    letI := fanChartedSpace N hz hN
    IsManifold (𝓡 2) ∞ N := by
  let _ := fanChartedSpace N hz hN
  refine isManifold_of_contDiffOn (𝓡 2) ∞ N ?_
  rintro e e' ⟨v, hv, he, hef⟩ ⟨v', hv', he', hef'⟩ p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hpe : p ∈ e.target := hp.1.1
  have hx : 0 < (e.symm p).1.1 v := by
    have h1 := e.map_target hpe
    rwa [he] at h1
  have hx' : 0 < (e.symm p).1.1 v' := by
    have h1 : e.symm p ∈ e'.source := hp.1.2
    rwa [he'] at h1
  obtain ⟨K, hK, hK'⟩ := exists_contDiff_fan hz hS (hw _ (e.symm p).2) hv hv' hx hx'
  have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => WithLp.toLp 2 (K (WithLp.ofLp q)))
      p := (PiLp.contDiff_toLp.comp (hK.comp PiLp.contDiff_ofLp)).contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.continuousAt.comp (e.symm.continuousAt hpe)).eventually
    hK', e.open_target.mem_nhds hpe] with q hq hq'
  show e' (e.symm q) = _
  have h2 := e.right_inv hq'
  rw [hef] at h2
  rw [hef']
  exact congrArg (WithLp.toLp 2) (hq.trans (congrArg (fun u => K (WithLp.ofLp u)) h2))

end Atlas

end DefectTQFT.StratifiedComplex
