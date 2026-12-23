/-
A limit of tautological maps as a map of the closed disc.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The limit on the closed disc

A limit of tautological maps tends to generators at the two ends of the strip, so it is a map of
the closed disc.  Off the exceptional points its tuples consist of distinct points, on the edges
as inside, and no point of it lies in the region of the basepoint.

## Main results

* `BorderedFloer.Strips.IsLimitMap.exists_disc`: the map of the disc.
* `BorderedFloer.Strips.IsLimitMap.nodup_closedStrip`: the points are distinct off `B`.
* `BorderedFloer.Strips.IsLimitMap.notMem_baseRegion`: the basepoint is avoided.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}

namespace IsLimitMap

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **The limit is a map of the disc**, with generators at `∓i`. -/
theorem exists_disc (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ (x y : H.Generator)
      (wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      (∀ p ∈ closedStrip, stripForm wW p = W p) ∧
      ((SymmetricProductSpace.points (diskExtension wW (-Complex.I))).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (diskExtension wW (-Complex.I)) ↔ a ∈ x.1) ∧
      ((SymmetricProductSpace.points (diskExtension wW Complex.I)).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (diskExtension wW Complex.I) ↔ a ∈ y.1) := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := H.Surface)
  obtain ⟨N, e, he, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  have he1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hbot : ∀ R : ℝ, ∀ᶠ s in (atBot : Filter ℝ), R ≤ |s| := fun R =>
    (eventually_le_atBot (-R)).mono fun s hs => (le_neg_of_le_neg hs).trans (neg_le_abs s)
  have htop : ∀ R : ℝ, ∀ᶠ s in (atTop : Filter ℝ), R ≤ |s| := fun R =>
    (eventually_ge_atTop R).mono fun s hs => hs.trans (le_abs_self s)
  obtain ⟨x, Qm, hxn, hx, hQm⟩ := h.exists_end hg hJ he1 hemb.injective hbot fun t ht => by
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 ht
    exact ⟨Iic R, Iic_mem_atBot R, hR, isPreconnected_Iic⟩
  obtain ⟨y, Qp, hyn, hy, hQp⟩ := h.exists_end hg hJ he1 hemb.injective htop fun t ht => by
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
    exact ⟨Ici R, Ici_mem_atTop R, hR, isPreconnected_Ici⟩
  set S : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 1}
  set f : ℂ → SymmetricProductSpace H.Surface H.genus := fun z => W (z.re, z.im)
  have hmap : ∀ l : Filter ℝ, Tendsto (fun z : ℂ => (z.re, z.im)) (comap Complex.im l ⊓ 𝓟 S)
      (comap Prod.snd l ⊓ 𝓟 closedStrip) := fun l => by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · exact (tendsto_comap (f := Complex.im) (x := l)).mono_left inf_le_left
    · exact mem_inf_of_right fun z hz => ⟨hz, mem_univ _⟩
  obtain ⟨U, hUm, hU0, hUp, hU⟩ := exists_continuousMap_of_ends (f := f) (x := Qm) (v := Qp)
    (y := f 0) (h.continuousOn_plane.mono sdiff_subset) (hQm.comp (hmap atBot))
    (hQp.comp (hmap atTop))
    (((h.continuousOn_plane 0 (by simp)).mono sdiff_subset).tendsto)
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hnI : -Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨x, y, U, fun p hp => ?_, ?_, ?_⟩
  · have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.1
    have hmem := StripDisc.stripMap_mem_closedBall hre
    have hE := exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
    rw [stripForm, diskExtension, dif_pos hmem]
    by_cases h0 : (p.1 : ℂ) + p.2 * Complex.I = 0
    · rw [hU0 _ (show stripMap _ = -1 by rw [h0]; exact stripMap_zero_eq)]
      have h1 : p.1 = 0 := by simpa using congrArg Complex.re h0
      have h2 : p.2 = 0 := by simpa using congrArg Complex.im h0
      show W ((0 : ℂ).re, (0 : ℂ).im) = W p
      rw [Complex.zero_re, Complex.zero_im, show p = (0, 0) from Prod.ext h1 h2]
    · rw [hU _ (stripMap_ne_neg_I hE) (fun e => h0 ((stripMap_eq_neg_one_iff hre).1 e))
        (stripMap_ne_I hre), stripInv_stripMap hre]
      simp [f]
  · rw [StripDisc.diskExtension_apply hnI, hUm ⟨_, hnI⟩ rfl]
    exact ⟨hxn, hx⟩
  · rw [StripDisc.diskExtension_apply hI, hUp ⟨_, hI⟩ rfl]
    exact ⟨hyn, hy⟩

/-- **Off the exceptional points the points of the limit are distinct**, on the edges as
inside. -/
theorem nodup_closedStrip (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (hzB : z ∉ B) :
    (SymmetricProductSpace.points (W (z.re, z.im))).Nodup := by
  rcases hz.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact h.nodup_beta z.im
  rcases hz.2.eq_or_lt with h1 | h1
  · rw [h1]
    refine (h.nodup_edge hJ hV hpV ?_).2
    rwa [show ((1 : ℂ) + z.im * Complex.I) = z from Complex.ext (by simp [h1]) (by simp)]
  · exact h.nodup hJ ⟨h0, h1⟩ hzB

/-- **The region of the basepoint is avoided.** -/
theorem notMem_baseRegion (h : IsLimitMap H J M w W B) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    {a : H.Surface} (ha : a ∈ SymmetricProductSpace.points (W p)) : a ∉ H.baseRegion := by
  have hbase : IsOpen H.baseRegion := isOpen_baseRegion H
  set K : Set (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk '' {P | ∀ i, P i ∈ H.baseRegionᶜ}
  have hK : IsClosed K := by
    refine SymmetricProductSpace.isClosedMap_mk _ ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => hbase.isClosed_compl.preimage (continuous_apply i)
  obtain ⟨P, hP, hPW⟩ := hK.mem_of_tendsto (h.tendsto_point hp) (.of_forall fun n => by
    obtain ⟨x, y, ρs, X, _, _, Pm, Pp, E, u, v, m, hc, -, -, hT⟩ := h.curves n
    obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (stripForm (w n) p)
    refine ⟨P, fun i => ?_, hP⟩
    have hi : P i ∈ SymmetricProductSpace.points (stripForm (w n) p) :=
      hP ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩
    rw [hT.unique hw', hpts p hp.1] at hi
    obtain ⟨q, -, -, hu⟩ := hi
    exact hu ▸ hc.avoids q)
  rw [← hPW, SymmetricProductSpace.mem_points_mk] at ha
  obtain ⟨i, rfl⟩ := ha
  exact hP i

end IsLimitMap

end BorderedFloer.Strips

end
