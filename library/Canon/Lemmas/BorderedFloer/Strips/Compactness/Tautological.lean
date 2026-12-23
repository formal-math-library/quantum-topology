/-
The tautological map of a simple curve to the symmetric product, and its graph.
-/
import Canon.Lemmas.BorderedFloer.Strips.Setup
import Canon.Lemmas.BorderedFloer.CurveImage.Source
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.RiemannSurface.DiscFibreTuple
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The tautological map

Every curve has a tautological map to the symmetric product, continuous on the closed
disc with the two generators at `∓i`, and it is unique.  Over every point of the closed strip its
points are the values of the surface projection, so for an embedded curve its graph is the image
of the curve and the two determine each other.

## Main results

* `BorderedFloer.Strips.IsCurveData.exists_isTautological`: existence and values.
* `BorderedFloer.Strips.IsTautological.unique`: uniqueness.
* `BorderedFloer.Strips.graph_eq_image`: the graph of an embedded curve is its image.
* `BorderedFloer.Strips.eq_iff_image_eq`: the map and the image determine each other.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

namespace IsCurveData

/-- The projection of a curve to the strip is a map to the strip. -/
theorem isStripMap (h : IsCurveData H J x y ρs Pm Pp E u v) : StripCover.IsStripMap v Pm Pp :=
  h.isWeakCurve.isStripMap

/-- The completed projection covers the closed disc with `g` sheets, unbranched over the circle. -/
theorem exists_fibre_count (h : IsCurveData H J x y ρs Pm Pp E u v) :
    IsDiscMap (StripCover.completion v Pm Pp) ∧
      IsNowhereConstant (StripCover.completion v Pm Pp) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 → (∀ q, StripCover.completion v Pm Pp q = w →
          IsSimplePoint (StripCover.completion v Pm Pp) q) →
        (StripCover.completion v Pm Pp ⁻¹' {w}).ncard = H.genus) ∧
      ∀ q, ‖StripCover.completion v Pm Pp q‖ = 1 →
        IsSimplePoint (StripCover.completion v Pm Pp) q := by
  have := h.source.1
  have := h.source.2
  set f := StripCover.completion v Pm Pp
  have hf := h.isStripMap.isDiscMap
  have hnc : IsNowhereConstant f := h.isStripMap.isNowhereConstant
  have hcirc : ∀ q, ‖f q‖ = 1 → IsSimplePoint f q := fun q hq =>
    hf.isSimplePoint_of_mem_boundary hnc (hf.mem_boundary_of_norm_eq_one hnc hq)
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hPm : Pm.ncard = H.genus := by
    rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator]
  have hd' : d = H.genus := by
    rw [← hPm, ← (hd 1 (by simp)).2 fun q hq => hcirc q (by rw [show f q = 1 from hq, norm_one])]
    exact congrArg Set.ncard (Set.ext fun q => h.isStripMap.completion_eq_one_iff)
  exact ⟨hf, hnc, fun w hw hs => hd' ▸ (hd w hw).2 hs, hcirc⟩

/-- **The tautological map exists.**  It takes the two generators at `∓i`, and over every point
of the closed strip its points are the values of the surface projection there. -/
theorem exists_isTautological (h : IsCurveData H J x y ρs Pm Pp E u v) :
    ∃ w, IsTautological H Pm Pp u v w ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → ∀ a,
        a ∈ SymmetricProductSpace.points (stripForm w p) ↔
          ∃ q, q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I ∧ u q = a) ∧
      (∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → ∃ s : Finset X,
        (∀ q, q ∈ s ↔ q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I) ∧
          SymmetricProductSpace.points (stripForm w p) = s.val.map u) ∧
      ((SymmetricProductSpace.points (diskExtension w (-Complex.I))).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (diskExtension w (-Complex.I)) ↔ a ∈ x.1) ∧
      ((SymmetricProductSpace.points (diskExtension w Complex.I)).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (diskExtension w Complex.I) ↔ a ∈ y.1) := by
  have := h.source.1
  have := h.source.2
  set f := StripCover.completion v Pm Pp with hfdef
  obtain ⟨hf, hnc, hd, hcirc⟩ := h.exists_fibre_count
  obtain ⟨F, hmem, hsimp⟩ := hf.exists_fibreTuple hnc hd h.continuous.1
  let rot : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨Complex.I * z, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_I, one_mul]; exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  have hrot : ∀ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1),
      diskExtension (F.comp rot) z = F (rot ⟨z, hz⟩) := fun hz => by
    rw [diskExtension, dif_pos hz]
    rfl
  have hstrip : ∀ {p : ℝ × ℝ}, p.1 ∈ Icc (0 : ℝ) 1 →
      ∃ z : closedBall (0 : ℂ) 1, (z : ℂ) = StripCover.toDisc (p.1 + p.2 * Complex.I) ∧
        stripForm (F.comp rot) p = F z := fun {p} hp => by
    have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp
    refine ⟨_, ?_, hrot (FloerAnalysis.StripDisc.stripMap_mem_closedBall hre)⟩
    show Complex.I * stripMap _ = _
    have harg : (π : ℂ) * Complex.I = Complex.I * π := mul_comm _ _
    rw [stripMap, StripCover.toDisc, harg, mul_div_assoc', ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  have hfib : ∀ {p : ℝ × ℝ}, p.1 ∈ Icc (0 : ℝ) 1 → ∀ q,
      f q = StripCover.toDisc (p.1 + p.2 * Complex.I) ↔
        q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I := fun {p} hp q => by
    have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp
    have := Set.ext_iff.1 (h.isStripMap.completion_fibre hre) q
    simpa using this
  have hpts : ∀ {p : ℝ × ℝ}, p.1 ∈ Icc (0 : ℝ) 1 →
      (∀ q, f q = StripCover.toDisc (p.1 + p.2 * Complex.I) → IsSimplePoint f q) →
      ∃ s : Finset X, (∀ q, q ∈ s ↔ q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I) ∧
        SymmetricProductSpace.points (stripForm (F.comp rot) p) = s.val.map u := fun {p} hp hs => by
    obtain ⟨z, hz, hFz⟩ := hstrip hp
    refine ⟨(hf.finite_fibre hnc (z : ℂ)).toFinset, fun q => ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, hz]
      exact hfib hp q
    · rw [hFz]
      exact hsimp z fun q hq => hs q (hq.trans hz)
  have hend : ∀ (z c : ℂ) (P : Set X) (g : H.Generator), z ∈ closedBall (0 : ℂ) 1 →
      Complex.I * z = c → ‖c‖ = 1 → (∀ q, f q = c ↔ q ∈ P) → InjOn u P → u '' P = g.1 →
      (SymmetricProductSpace.points (diskExtension (F.comp rot) z)).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (diskExtension (F.comp rot) z) ↔ a ∈ g.1 := by
    intro z c P g hz hzc hc hP hinj himg
    have hrz : (rot ⟨z, hz⟩ : ℂ) = c := hzc
    rw [hrot hz, hsimp _ fun q hq => hcirc q ((congrArg norm (hq.trans hrz)).trans hc)]
    refine ⟨(Finset.nodup _).map_on fun a ha b hb hab => ?_, fun a => ?_⟩
    · simp only [Finset.mem_val, Set.Finite.mem_toFinset, mem_preimage,
        mem_singleton_iff, hrz] at ha hb
      exact hinj ((hP a).1 ha) ((hP b).1 hb) hab
    · simp only [Multiset.mem_map, Finset.mem_val, Set.Finite.mem_toFinset, mem_preimage,
        mem_singleton_iff, hrz, ← himg, mem_image]
      exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, (hP q).1 h1, h2⟩, fun ⟨q, h1, h2⟩ => ⟨q, (hP q).2 h1, h2⟩⟩
  refine ⟨F.comp rot, ?_, fun p hp a => ?_, fun p hp => ?_, ?_, ?_⟩
  · refine ⟨(fun c : ℂ => (c.re, c.im)) '' (v '' {q | ¬ IsSimplePoint f q}),
      ((hf.finite_not_isSimplePoint hnc).image v).image _, fun p hp hp1 =>
        hpts (Ioo_subset_Icc_self hp1) fun q hq => by_contra fun hns => hp ?_⟩
    exact ⟨v q, ⟨q, hns, rfl⟩, by simp [((hfib (Ioo_subset_Icc_self hp1) q).1 hq).2]⟩
  · obtain ⟨z, hz, hFz⟩ := hstrip hp
    rw [hFz, hmem, hz]
    exact ⟨fun ⟨q, hq, ha⟩ => ⟨q, ((hfib hp q).1 hq).1, ((hfib hp q).1 hq).2, ha⟩,
      fun ⟨q, h1, h2, ha⟩ => ⟨q, (hfib hp q).2 ⟨h1, h2⟩, ha⟩⟩
  · refine hpts (by rcases hp with h' | h' <;> simp [h']) fun q hq => hcirc q ?_
    rw [show StripCover.completion v Pm Pp q = _ from hq]
    exact StripCover.norm_toDisc_of_line (by simpa using hp)
  · exact hend (-Complex.I) 1 Pm x (by simp) (by simp) (by simp)
      (fun q => h.isStripMap.completion_eq_one_iff) h.asymptotic.1.1 h.asymptotic.1.2
  · exact hend Complex.I (-1) Pp y (by simp) (by simp) (by simp)
      (fun q => h.isStripMap.completion_eq_neg_one_iff) h.asymptotic.2.1 h.asymptotic.2.2

end IsCurveData

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **The tautological map is unique.**  Tautological maps of two pairs with the same finite
fibres off finitely many points of the strip, matched by a bijection of the fibres keeping the
surface values, are equal. -/
theorem IsTautological.unique_of_equiv {X' : Type} {Pm' Pp' : Set X'} {u' : X' → H.Surface}
    {v' : X' → ℂ} {w w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hw' : IsTautological H Pm' Pp' u' v' w') {φ : X → X'}
    (hφ : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 →
      BijOn φ {q | q ∉ Pm ∪ Pp ∧ v q = c} {q | q ∉ Pm' ∪ Pp' ∧ v' q = c})
    (hu : ∀ q, q ∉ Pm ∪ Pp → (v q).re ∈ Ioo (0 : ℝ) 1 → u' (φ q) = u q) : w = w' := by
  obtain ⟨B, hB, hBw⟩ := hw
  obtain ⟨B', hB', hBw'⟩ := hw'
  let T : Set (ℝ × ℝ) := (Ioo (0 : ℝ) 1 ×ˢ univ) \ (B ∪ B')
  have hT : ∀ p ∈ T, stripForm w p = stripForm w' p := by
    rintro p ⟨⟨hp1, -⟩, hpB⟩
    obtain ⟨s, hs, hsw⟩ := hBw p (fun h => hpB (.inl h)) hp1
    obtain ⟨s', hs', hsw'⟩ := hBw' p (fun h => hpB (.inr h)) hp1
    classical
    have hb := hφ (p.1 + p.2 * Complex.I) (by simpa using hp1)
    have hinj : InjOn φ (s : Set X) := fun a ha b hb' => hb.injOn ((hs a).1 ha) ((hs b).1 hb')
    have hss : s.image φ = s' := by
      ext q
      rw [Finset.mem_image, hs']
      exact ⟨fun ⟨a, ha, he⟩ => he ▸ hb.mapsTo ((hs a).1 ha),
        fun hq => let ⟨a, ha, he⟩ := hb.surjOn hq; ⟨a, (hs a).2 ha, he⟩⟩
    refine SymmetricProductSpace.ext ?_
    rw [hsw, hsw', ← hss, Finset.image_val_of_injOn hinj, Multiset.map_map]
    refine Multiset.map_congr rfl fun a ha => ?_
    obtain ⟨h1, h2⟩ := (hs a).1 ha
    exact (hu a h1 (by rw [h2]; simpa using hp1)).symm
  set g : ℝ × ℝ → ℂ := fun p => stripMap (p.1 + p.2 * Complex.I)
  have hdense : closedBall (0 : ℂ) 1 ⊆ closure (g '' T) := by
    have hball : ball (0 : ℂ) 1 \ g '' (B ∪ B') ⊆ g '' T := by
      rintro z ⟨hz, hzB⟩
      rw [mem_ball_zero_iff] at hz
      have hre : (stripInv z).re ∈ Ioo (0 : ℝ) 1 := by
        have hh := HeegaardFloer.im_halfPlanePoint_pos hz
        have hr : (stripInv z).re = (HeegaardFloer.halfPlanePoint z).arg / π := by
          simp [stripInv, Complex.div_re, Complex.log_im, Complex.normSq_apply]
          field_simp
        rw [hr]
        exact ⟨div_pos ((Complex.arg_nonneg_iff.2 hh.le).lt_of_ne fun e => hh.ne'
            ((Complex.arg_eq_zero_iff.1 e.symm).2)) Real.pi_pos,
          (div_lt_one Real.pi_pos).2 ((Complex.arg_le_pi _).lt_of_ne fun e => hh.ne'
            (Complex.arg_eq_pi_iff.1 e).2)⟩
      have hgz : g ((stripInv z).re, (stripInv z).im) = z := by
        simp only [g, Complex.re_add_im]
        exact HeegaardFloer.stripMap_stripInv hz
      exact ⟨_, ⟨⟨hre, mem_univ _⟩, fun hh => hzB ⟨_, hh, hgz⟩⟩, hgz⟩
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    have hd : Dense ((g '' (B ∪ B'))ᶜ : Set ℂ) :=
      Set.Countable.dense_compl ℂ (Set.Finite.countable ((hB.union hB').image g))
    exact closure_mono hball (hd.open_subset_closure_inter isOpen_ball hz)
  have hd' : Dense {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ g '' T} := fun z => by
    rw [closure_subtype, show Subtype.val '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ g '' T} = g '' T
      from Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 (by
        rintro _ ⟨p, hp, rfl⟩
        exact FloerAnalysis.StripDisc.stripMap_mem_closedBall
          (by simpa using Ioo_subset_Icc_self hp.1.1)))]
    exact hdense z.2
  refine ContinuousMap.ext (congrFun (Continuous.ext_on hd' w.continuous w'.continuous ?_))
  rintro ⟨z, hz⟩ ⟨p, hp, rfl⟩
  have := hT p hp
  simp only [stripForm, diskExtension] at this
  rwa [dif_pos hz, dif_pos hz] at this

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A pair has at most one tautological map. -/
theorem IsTautological.unique {w w' :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hw' : IsTautological H Pm Pp u v w') : w = w' :=
  hw.unique_of_equiv hw' (φ := id) (fun _ _ => bijOn_id _) fun _ _ _ => rfl

/-- **The graph of the tautological map of an embedded curve is its image.** -/
theorem graph_eq_image (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) :
    graph H w = (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ := by
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  rw [hw.unique hw']
  ext ⟨a, c⟩
  simp only [graph, mem_ofPred_eq, mem_image, Prod.mk.injEq]
  refine ⟨fun ⟨hc, hne, ha⟩ => ?_, ?_⟩
  · obtain ⟨q, hq, hv, hu⟩ := (hpts (c.re, c.im) hc a).1 ha
    exact ⟨q, fun hq' => hq'.elim hq fun hE => hne (hu ▸ (h.eq_puncture_iff q).2 hE), hu,
      by simpa using hv⟩
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨h.strip q fun h' => hq (.inl h'), fun h' => hq (.inr ((h.eq_puncture_iff q).1 h')),
      (hpts ((v q).re, (v q).im) (h.strip q fun h' => hq (.inl h')) _).2
        ⟨q, fun h' => hq (.inl h'), by simp, rfl⟩⟩

/-- **The map and the image determine each other.**  Two embedded curves have the same
tautological map exactly when they have the same image. -/
theorem eq_iff_image_eq {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
    {J' : H.StructureFamily} {x' y' : H.Generator}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set X'}
    {u' : X' → H.Surface} {v' : X' → ℂ} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x' y' ρs' Pm' Pp' E' u' v')
    {w w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hw' : IsTautological H Pm' Pp' u' v' w') :
    w = w' ↔ (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun q => (u' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ := by
  refine ⟨fun e => ?_, fun hC => ?_⟩
  · rw [← graph_eq_image h hw, ← graph_eq_image h' hw', e]
  obtain ⟨Φ, hm, hp, hE, hu, hv⟩ := h.exists_homeomorph_of_image_eq h' hC
  refine hw.unique_of_equiv hw' (φ := Φ) (fun c hc => ?_) fun q _ _ => hu q
  have hPP : ∀ q, Φ q ∈ Pm' ∪ Pp' ↔ q ∈ Pm ∪ Pp := fun q => by
    rw [← hm, ← hp, ← image_union, Φ.injective.mem_set_image]
  have hvE : ∀ q ∈ E, q ∉ Pm ∪ Pp → v q = c → False := fun q hq hq' hqc => by
    have h1 := CurveProjection.re_east h hq
    rw [hqc] at h1
    exact hc.2.ne h1
  have hvE' : ∀ q ∈ E', q ∉ Pm' ∪ Pp' → v' q = c → False := fun q hq hq' hqc => by
    have h1 := CurveProjection.re_east h' hq
    rw [hqc] at h1
    exact hc.2.ne h1
  refine ⟨fun q ⟨h1, h2⟩ => ⟨fun hh =>
    h1 ((hPP q).1 hh), ?_⟩, Φ.injective.injOn, fun q' ⟨h1, h2⟩ => ?_⟩
  · rw [hv q fun hh => hh.elim h1 fun hE' => hvE q hE' h1 h2, h2]
  · refine ⟨Φ.symm q', ⟨fun hh => h1 (by simpa using (hPP _).2 hh), ?_⟩, Φ.apply_symm_apply q'⟩
    have hn : Φ.symm q' ∉ Pm ∪ Pp ∪ E := fun hh => hh.elim
      (fun hh => h1 (by simpa using (hPP _).2 hh)) fun hh =>
        hvE' q' (hE ▸ ⟨_, hh, Φ.apply_symm_apply q'⟩) h1 h2
    have := hv _ hn
    rw [Φ.apply_symm_apply, h2] at this
    exact this.symm

end BorderedFloer.Strips

end
