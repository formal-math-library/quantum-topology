/-
Limits of translates of tautological maps at several moving heights.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Constancy
import Canon.Lemmas.HeegaardFloer.StripMap

/-!
# Limits at moving heights

Translates of tautological maps of curves have, along one subsequence, limits at finitely many
moving heights at once.  The limits converge at both ends of the strip to tuples of generators,
and each map tends to the tuples of its own generators there.

## Main results

* `BorderedFloer.Strips.IsLimitMap.eventually_forall_mem`: uniform convergence on compact sets.
* `BorderedFloer.Strips.IsLimitMap.exists_ends`: both ends of a limit.
* `BorderedFloer.Strips.tendsto_stripForm_ends`: a disc at the two ends of the edge at zero.
* `BorderedFloer.Strips.IsCurveMap.exists_ends`: both ends of a tautological map.
* `BorderedFloer.Strips.exists_translate_limits`: limits at several moving heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M N : ℕ} {V : Set H.Surface}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

namespace IsLimitMap

/-- A subsequence has the same limit. -/
theorem comp (h : IsLimitMap H J M w W B) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsLimitMap H J M (fun n => w (ψ n)) W B where
  curves n := h.curves _
  continuousOn := h.continuousOn
  tendsto p hp := (h.tendsto p hp).comp ((hψ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
  finite := h.finite
  eventually_nodup z hz hzB := by
    obtain ⟨U, hU, hev⟩ := h.eventually_nodup z hz hzB
    exact ⟨U, hU, hψ.tendsto_atTop.eventually hev⟩
  eventually_ne_puncture τ hτ := by
    obtain ⟨η, hη, hev⟩ := h.eventually_ne_puncture τ hτ
    exact ⟨η, hη, hψ.tendsto_atTop.eventually hev⟩

/-- **Uniform convergence on compact sets.** -/
theorem eventually_forall_mem (h : IsLimitMap H J M w W B) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCs : C ⊆ closedStrip) {O : Set (SymmetricProductSpace H.Surface H.genus)} (hO : IsOpen O)
    (hW : ∀ p ∈ C, W p ∈ O) : ∀ᶠ n in atTop, ∀ p ∈ C, stripForm (w n) p ∈ O := by
  refine hC.induction_on (p := fun A => ∀ᶠ n in atTop, ∀ p ∈ A, stripForm (w n) p ∈ O)
    (.of_forall fun n p hp => hp.elim) (fun A A' hA h' => h'.mono fun n hn p hp => hn p (hA hp))
    (fun A A' h1 h2 => (h1.and h2).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)) fun p hp => ?_
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    eventually_prod_iff.1 ((h.tendsto p (hCs hp)).eventually (hO.mem_nhds (hW p hp)))
  exact ⟨{q | Q q}, nhdsWithin_mono p hCs hQ, hP.mono fun n hn q hq => hPQ hn hq⟩

/-- **Both ends.**  At both ends of the strip the limit converges to tuples of generators. -/
theorem exists_ends (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ (x y : H.Generator) (Qx Qy : SymmetricProductSpace H.Surface H.genus),
      (((SymmetricProductSpace.points Qx).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qx ↔ a ∈ x.1) ∧
        (SymmetricProductSpace.points Qy).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qy ↔ a ∈ y.1) ∧
      Tendsto W (comap Prod.snd atBot ⊓ 𝓟 closedStrip) (𝓝 Qx) ∧
      Tendsto W (comap Prod.snd atTop ⊓ 𝓟 closedStrip) (𝓝 Qy) := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := H.Surface)
  obtain ⟨L, e, he, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  have he1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) 1 e := he.of_le (by simp)
  obtain ⟨x, Qx, hnx, hx, hbot⟩ := h.exists_end hg hJ he1 hemb.injective (l := atBot)
    (fun R => (eventually_le_atBot (-R)).mono fun s hs => (le_neg.1 hs).trans (neg_le_abs s))
    fun t ht => (mem_atBot_sets.1 ht).elim fun a ha =>
      ⟨Iic a, Iic_mem_atBot a, ha, isPreconnected_Iic⟩
  obtain ⟨y, Qy, hny, hy, htop⟩ := h.exists_end hg hJ he1 hemb.injective (l := atTop)
    (fun R => (eventually_ge_atTop R).mono fun s hs => hs.trans (le_abs_self s))
    fun t ht => (mem_atTop_sets.1 ht).elim fun a ha =>
      ⟨Ici a, Ici_mem_atTop a, ha, isPreconnected_Ici⟩
  exact ⟨x, y, Qx, Qy, ⟨⟨hnx, hx⟩, hny, hy⟩, hbot, htop⟩

end IsLimitMap

/-- Along the edge at zero the strip form tends to the values at the two ends of the disc. -/
theorem tendsto_stripForm_ends
    (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :
    Tendsto (fun t : ℝ => stripForm f (0, t)) atBot (𝓝 (diskExtension f (-Complex.I))) ∧
      Tendsto (fun t : ℝ => stripForm f (0, t)) atTop (𝓝 (diskExtension f Complex.I)) := by
  have key : ∀ {l : Filter ℝ} {z : ℂ}, ‖z‖ ≤ 1 →
      Tendsto (fun t : ℝ => stripMap (0 + t * Complex.I)) l (𝓝 z) →
      Tendsto (fun t : ℝ => stripForm f (0, t)) l (𝓝 (diskExtension f z)) := fun {l z} hz ht => by
    have h1 := StripDisc.continuousOn_diskExtension (u := f) z (mem_closedBall_zero_iff.2 hz)
    exact (h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, .of_forall fun t =>
      mem_closedBall_zero_iff.2 (norm_stripMap_le (w := 0 + t * Complex.I) (by simp) (by simp))⟩)
      ).congr fun t => by simp [stripForm]
  exact ⟨key (by simp) (tendsto_stripMap_atBot 0), key (by simp) (tendsto_stripMap_atTop 0)⟩

/-- At the lower end a tautological map of a curve tends along the edge at zero to the tuple of
the lower generator, and at the upper end to that of the upper one. -/
theorem IsCurveMap.exists_ends {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsCurveMap H J x y ρs M w) :
    ∃ Qx Qy : SymmetricProductSpace H.Surface H.genus,
      (((SymmetricProductSpace.points Qx).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qx ↔ a ∈ x.1) ∧
        (SymmetricProductSpace.points Qy).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qy ↔ a ∈ y.1) ∧
      Tendsto (fun t : ℝ => stripForm w (0, t)) atBot (𝓝 Qx) ∧
      Tendsto (fun t : ℝ => stripForm w (0, t)) atTop (𝓝 Qy) := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  obtain ⟨w', hw', -, -, hx, hy⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  rw [← hT.unique hw'] at hx hy
  exact ⟨_, _, ⟨hx, hy⟩, (tendsto_stripForm_ends w).1, (tendsto_stripForm_ends w).2⟩

/-- Over a translate the tuples are those over the moved heights. -/
theorem stripForm_translate_apply (τ : ℝ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    stripForm (FloerAnalysis.translate τ w) p = stripForm w (p.1, p.2 + τ) :=
  NICE.stripForm_translate τ w ⟨hp.1, trivial⟩

variable (H) in
/-- The tuples of the map are of distinct points and over the edge at one without the puncture,
off at most `N` points of the plane. -/
def HasFewCoincidences (N : ℕ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ S.ncard ≤ N ∧
    (∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → z ∉ S →
      (SymmetricProductSpace.points (atPoint H w z)).Nodup) ∧
    ∀ t : ℝ, (1 + t * Complex.I : ℂ) ∉ S →
      H.puncture ∉ SymmetricProductSpace.points (stripForm w (1, t))

/-- A translate has as few coincidences. -/
theorem HasFewCoincidences.translate
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : HasFewCoincidences H N w) (τ : ℝ) :
    HasFewCoincidences H N (FloerAnalysis.translate τ w) := by
  obtain ⟨S, hS, hSN, hd, hp⟩ := h
  refine ⟨(fun z => z - τ * Complex.I) '' S, hS.image _, (ncard_image_le hS).trans hSN,
    fun z hz hzS => ?_, fun t ht => ?_⟩
  · have h1 := hd (z + τ * Complex.I) (by simpa using hz) fun h' =>
      hzS ⟨_, h', add_sub_cancel_right _ _⟩
    rw [atPoint, stripForm_translate_apply τ w ⟨Ioo_subset_Icc_self hz, mem_univ _⟩]
    simpa [atPoint] using h1
  · rw [stripForm_translate_apply τ w ⟨by simp, mem_univ _⟩]
    exact hp (t + τ) fun h' => ht ⟨_, h', by push_cast; ring⟩

/-- **Limits at several moving heights.**  Along one subsequence the translates by finitely many
sequences of heights all have limits. -/
theorem exists_translate_limits
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hw : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n))
    (hB : ∀ n, HasFewCoincidences H N (w n)) {m : ℕ} (c : ℕ → Fin m → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus)
      (B : Fin m → Set ℂ), ∀ i, (B i).ncard ≤ N ∧
        IsLimitMap H J M (fun n => FloerAnalysis.translate (c (φ n) i) (w (φ n))) (W i) (B i) := by
  classical
  suffices ∀ s : Finset (Fin m), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∃ W B, B.ncard ≤ N ∧
      IsLimitMap H J M (fun n => FloerAnalysis.translate (c (φ n) i) (w (φ n))) W B by
    obtain ⟨φ, hφ, h⟩ := this Finset.univ
    choose W B hWB using fun i => h i (Finset.mem_univ i)
    exact ⟨φ, hφ, W, B, hWB⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨φ, hφ, hs⟩ := ih
    obtain ⟨ψ, W, B, hψ, hBN, hlim⟩ := exists_isLimitMap hJ (M := M) (N := N)
      (w := fun n => FloerAnalysis.translate (c (φ n) i) (w (φ n)))
      (fun n => by
        obtain ⟨x, y, ρs, h⟩ := hw (φ n)
        exact ⟨x, y, ρs, h.translate _⟩)
      fun n => (hB (φ n)).translate _
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨W, B, hBN, hlim⟩
    · obtain ⟨W', B', hBN', h'⟩ := hs j hj
      exact ⟨W', B', hBN', h'.comp hψ⟩

end BorderedFloer.Strips

end
