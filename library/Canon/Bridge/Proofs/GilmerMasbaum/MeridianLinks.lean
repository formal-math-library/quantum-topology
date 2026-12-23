/-
Meridians of several boxes as parallel copies of one link.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.MirrorMap
import Canon.Other.Proofs.Lemmas.Skein.Encircling.ColourStack
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.OpensStraight

/-!
# Meridians of several boxes as parallel copies

The middle meridians of boxes with disjoint shells, framed along the axes, form a link whose
parallel copies at several levels are isotopic, beside every link that avoids the shells, to the
meridians framed radially.

## Main definitions

* `Canon.BHMVPlanar.circleLevels k`: `k` levels near the middle of a box;
* `Canon.BHMVPlanar.shells`: the open union of the shells of the boxes;
* `Canon.BHMVPlanar.meridianLink`: the middle meridians.

## Main results

* `Canon.BHMVPlanar.exists_meridianCopies`.
-/

noncomputable section

open Set Function Bundle
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (levelBand isSmoothBand_levelBand hoop isSmoothFamily_hoop axisMeridian
  meridianAt graphPt polarPt)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- Levels near the middle of a box. -/
def circleLevel (i : ℕ) : ℝ := 1 / (4 * ((i : ℝ) + 3))

/-- The first `k` levels near the middle of a box. -/
def circleLevels (k : ℕ) : Finset ℝ := (Finset.range k).image circleLevel

lemma injective_circleLevel : Injective circleLevel := fun i j h => by
  simpa [circleLevel] using h

lemma abs_circleLevel_lt (i : ℕ) : |circleLevel i| < 1 / 4 := by
  rw [circleLevel, abs_of_pos (by positivity)]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])

lemma circleLevels_spec (k : ℕ) :
    (circleLevels k).card = k ∧ ∀ t ∈ circleLevels k, |t| < 3 / 4 := by
  refine ⟨by rw [circleLevels, Finset.card_image_of_injective _ injective_circleLevel,
    Finset.card_range], fun t ht => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  linarith [abs_circleLevel_lt i]

lemma graphPt_mem_meridianShell {τ : ℝ} (hτ : |τ| < 1 / 2) (θ : ℝ) :
    graphPt (polarPt (3 / 4) θ) τ ∈ meridianShell := by
  have := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, hτ⟩ <;>
    simp only [Skein.Encircling.graphPt_zero, Skein.Encircling.graphPt_two, polarPt] <;> nlinarith

/-- A squeeze of the line into `[-2/5, 2/5]` that fixes `[-1/3, 1/3]`. -/
def bandSqueeze (s : ℝ) : ℝ :=
  s * (⟨1 / 3, 2 / 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) s

lemma contDiff_bandSqueeze : ContDiff ℝ ∞ bandSqueeze :=
  contDiff_id.mul (ContDiffBump.contDiff _)

lemma abs_bandSqueeze_lt (s : ℝ) : |bandSqueeze s| < 1 / 2 := by
  set b : ContDiffBump (0 : ℝ) := ⟨1 / 3, 2 / 5, by norm_num, by norm_num⟩
  rw [bandSqueeze, abs_mul, abs_of_nonneg b.nonneg]
  by_cases hs : 2 / 5 ≤ |s|
  · rw [b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hs), mul_zero]
    norm_num
  · linarith [mul_le_mul_of_nonneg_left (b.le_one (x := s)) (abs_nonneg s), not_le.1 hs]

lemma bandSqueeze_eq {s : ℝ} (hs : |s| ≤ 1 / 3) : bandSqueeze s = s := by
  rw [bandSqueeze, ContDiffBump.one_of_mem_closedBall _
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs), mul_one]

variable {g : ℕ} {φ : Fin g → Space → Space}
  (hφ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (φ j))
  (hd : Pairwise fun j k => Disjoint (φ j '' meridianShell) (φ k '' meridianShell))

/-- The union of the shells of the boxes. -/
def shells : TopologicalSpace.Opens Space :=
  ⟨⋃ j, φ j '' meridianShell,
    isOpen_iUnion fun j => (hφ j).1.isOpenMap _ isOpen_meridianShell⟩

/-- The band of meridians of a box, squeezed into its shell. -/
def shellBand (j : Fin g) (p : ℝ × ℝ) : shells hφ :=
  ⟨levelBand (φ j) (p.1, bandSqueeze p.2),
    mem_iUnion.2 ⟨j, mem_image_of_mem _ (graphPt_mem_meridianShell (abs_bandSqueeze_lt _) _)⟩⟩

lemma contMDiff_shellBand (j : Fin g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (shellBand hφ j) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 ((isSmoothBand_levelBand (hφ j)).1.smooth.comp
    (contDiff_fst.prodMk (contDiff_bandSqueeze.comp contDiff_snd)).contMDiff)

lemma shellBand_eventuallyEq (j : Fin g) {t s : ℝ} (hs : |s| ≤ 1 / 4) :
    (fun q => (shellBand hφ j q : Space)) =ᶠ[nhds (t, s)] levelBand (φ j) := by
  have h : ∀ᶠ q : ℝ × ℝ in nhds (t, s), |q.2| < 1 / 3 :=
    continuous_snd.abs.continuousAt.eventually_lt_const (lt_of_le_of_lt hs (by norm_num))
  filter_upwards [h] with q hq
  show levelBand (φ j) (q.1, bandSqueeze q.2) = _
  rw [bandSqueeze_eq hq.le]

lemma mfderiv_shellBand (j : Fin g) {t s : ℝ} (hs : |s| ≤ 1 / 4) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (shellBand hφ j) (t, s) v : Space) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (levelBand (φ j)) (t, s) v := by
  rw [FramedLink.mfderiv_opens_val_comp (contMDiff_shellBand hφ j)]
  exact DFunLike.congr_fun (shellBand_eventuallyEq hφ j hs).mfderiv_eq v

lemma tangentMap_bandLongitude_shellBand (j : Fin g) {s : ℝ} (hs : |s| ≤ 1 / 4) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : shells hφ → Space)
        (bandLongitude (𝓡 3) (shellBand hφ j) s t) =
      bandLongitude (𝓡 3) (levelBand (φ j)) s t := by
  rw [FramedLink.tangentMap_opens_val]
  exact TotalSpace.ext (shellBand_eventuallyEq hφ j hs).eq_of_nhds
    (heq_of_eq (mfderiv_shellBand hφ j hs _))

lemma isSmoothBand_shellBand (j : Fin g) : IsSmoothBand (𝓡 3) (shellBand hφ j) (1 / 4) := by
  have hb := (isSmoothBand_levelBand (hφ j)).1
  refine ⟨by norm_num, contMDiff_shellBand hφ j, fun s t => Subtype.ext (hb.periodic _ t),
    fun t t' s s' hs hs' h => ?_, fun t s hs v w h => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [(shellBand_eventuallyEq hφ j hs).eq_of_nhds,
      (shellBand_eventuallyEq hφ j hs').eq_of_nhds] at h'
    exact hb.injective t t' s s' (hs.trans (by norm_num)) (hs'.trans (by norm_num)) h'
  · exact hb.immersion t s (hs.trans (by norm_num))
      ((mfderiv_shellBand hφ j hs v).symm.trans (h.trans (mfderiv_shellBand hφ j hs w)))

include hd in
lemma eq_of_shellBand_eq {j k : Fin g} {p p' : ℝ × ℝ}
    (h : shellBand hφ j p = shellBand hφ k p') : j = k := by
  by_contra hne
  exact Set.disjoint_left.1 (hd hne)
    (mem_image_of_mem _ (graphPt_mem_meridianShell (abs_bandSqueeze_lt _) _))
    ⟨_, graphPt_mem_meridianShell (abs_bandSqueeze_lt _) _, (congrArg Subtype.val h).symm⟩

/-- The middle meridians of the boxes, framed along the axes. -/
def meridianLink : FramedLink (𝓡 3) (shells hφ) :=
  ⟨g, fun j t => bandLongitude (𝓡 3) (shellBand hφ j) 0 t,
    isFramedLinkBand_bandLongitude (isSmoothBand_shellBand hφ)
      (fun _ _ _ _ _ _ _ _ h => eq_of_shellBand_eq hφ hd h) (κ := id) (x := fun _ => 0)
      (fun _ _ h _ => h) fun _ => by norm_num⟩

/-- Beside every link that avoids the shells, the parallel copies of the middle meridians are
isotopic to meridians framed radially. -/
theorem exists_meridianCopies (m : Fin (meridianLink hφ hd).numComponents → ℕ) :
    ∃ (Ka : FramedLink (𝓡 3) (shells hφ)) (Kr : FramedLink (𝓡 3) Space),
      (meridianLink hφ hd).IsParallelCopies m Ka ∧ Kr.image ⊆ (shells hφ : Set Space) ∧
      Kr.support = (⋃ j : Fin g, ⋃ t ∈ circleLevels (m j),
        framed (𝓡 3) (φ j) '' meridianAt t) ∧
      ∀ (L : FramedLink (𝓡 3) Space) (ha : Disjoint L.image Ka.mapVal.image)
        (hr : Disjoint L.image Kr.image), Disjoint L.image (shells hφ : Set Space) →
        (L.union Ka.mapVal ha).IsIsotopic (L.union Kr hr) := by
  set σ := (finSigmaFinEquiv (m := g) (n := m)).symm
  have hlev : ∀ a, |circleLevel (σ a).2| < 1 / 4 := fun a => abs_circleLevel_lt _
  have hinj : ∀ a b, (σ a).1 = (σ b).1 → circleLevel (σ a).2 = circleLevel (σ b).2 → a = b := by
    intro a b hc h
    refine σ.injective ?_
    revert hc h
    generalize σ a = p
    generalize σ b = p'
    obtain ⟨c, i⟩ := p
    obtain ⟨c', i'⟩ := p'
    rintro rfl h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (injective_circleLevel h)))
  let Ka : FramedLink (𝓡 3) (shells hφ) :=
    ⟨∑ c, m c, fun a t => bandLongitude (𝓡 3) (shellBand hφ (σ a).1) (circleLevel (σ a).2) t,
      isFramedLinkBand_bandLongitude (isSmoothBand_shellBand hφ)
        (fun _ _ _ _ _ _ _ _ h => eq_of_shellBand_eq hφ hd h) hinj hlev⟩
  let Φ : Fin (∑ c, m c) → ℝ × ℝ → TangentBundle (𝓡 3) Space := fun a p =>
    framed (𝓡 3) (φ (σ a).1) (hoop (circleLevel (σ a).2) p)
  have hone := fun a => (isSmoothFamily_hoop (circleLevel (σ a).2)).map (hφ (σ a).1).2.1
    (hφ (σ a).1).1.injective fun p => ((hφ (σ a).1).bijective_mfderiv p).injective
  have hmem : ∀ a p, (Φ a p).proj ∈ φ (σ a).1 '' meridianShell := fun a p =>
    mem_image_of_mem _ (graphPt_mem_meridianShell ((hlev a).trans (by norm_num)) _)
  have hfam : FramedLink.IsSmoothFamily Φ := by
    refine ⟨fun a => (hone a).1 0, fun s => ⟨fun a => ((hone a).2 s).smooth 0,
      fun a => ((hone a).2 s).periodic 0, fun a b t t' h => ?_,
      fun a => ((hone a).2 s).independent 0⟩⟩
    obtain rfl : a = b := by
      by_cases hc : (σ a).1 = (σ b).1
      · have h' : φ (σ a).1 (hoop (circleLevel (σ a).2) (s, t)).1 =
            φ (σ b).1 (hoop (circleLevel (σ b).2) (s, t')).1 := h
        exact hinj a b hc (congrArg (fun q : Space => q 1)
          ((hφ (σ a).1).1.injective (h'.trans (congrFun (congrArg φ hc.symm) _))))
      · exact ((hd hc).le_bot ⟨hmem a (s, t), h ▸ hmem b (s, t')⟩).elim
    exact ⟨rfl, (((hone a).2 s).injective 0 0 t t' h).2⟩
  have himg : ∀ s, (hfam.member s).image ⊆ (shells hφ : Set Space) := fun s x hx => by
    obtain ⟨a, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact mem_iUnion.2 ⟨_, hmem a (s, t)⟩
  have hrange : ∀ f : ℝ → Space × Space, (range fun t => f (2 * Real.pi * t)) = range f :=
    fun f => Surjective.range_comp
      (fun t => ⟨t / (2 * Real.pi), mul_div_cancel₀ t Real.two_pi_pos.ne'⟩) f
  have h0 : (hfam.member 0).support = Ka.mapVal.support := by
    refine iUnion_congr fun a => ?_
    show (range fun t => Φ a (0, t)) = range fun t => tangentMap (𝓡 3) (𝓡 3) Subtype.val
      (bandLongitude (𝓡 3) (shellBand hφ (σ a).1) (circleLevel (σ a).2) t)
    simp only [tangentMap_bandLongitude_shellBand hφ _ (hlev a).le]
    rw [(isSmoothBand_levelBand (hφ (σ a).1)).2, axisMeridian, ← hrange, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    simp [Φ, hoop]
  refine ⟨Ka, hfam.member 1,
    ⟨shellBand hφ, 1 / 4, isSmoothBand_shellBand hφ,
      fun _ _ _ _ _ _ _ _ h => eq_of_shellBand_eq hφ hd h, fun _ _ => rfl, σ,
      fun a => circleLevel (σ a).2, hinj, hlev, fun _ _ => rfl⟩, himg 1, ?_, fun L ha hr hL => ?_⟩
  · show (⋃ a, range fun t => Φ a (1, t)) = _
    refine (σ.surjective.iUnion_comp fun c : (j : Fin g) × Fin (m j) =>
      range fun t => framed (𝓡 3) (φ c.1) (hoop (circleLevel c.2) (1, t))).trans ?_
    have hc : ∀ c : (j : Fin g) × Fin (m j),
        (range fun t => framed (𝓡 3) (φ c.1) (hoop (circleLevel c.2) (1, t))) =
          framed (𝓡 3) (φ c.1) '' meridianAt (circleLevel c.2) := fun c => by
      rw [meridianAt, ← hrange, ← range_comp]
      refine congrArg range (funext fun t => congrArg (framed (𝓡 3) (φ c.1)) (Prod.ext ?_ ?_)) <;>
      · ext i
        fin_cases i <;> simp [hoop, graphPt, polarPt, Skein.Encircling.circlePt]
    ext x
    simp only [hc, circleLevels, mem_iUnion, Finset.mem_image, Finset.mem_range, Sigma.exists]
    exact ⟨fun ⟨j, i, h⟩ => ⟨j, _, ⟨i, i.2, rfl⟩, h⟩,
      fun ⟨j, _, ⟨i, hi, rfl⟩, h⟩ => ⟨j, ⟨i, hi⟩, h⟩⟩
  · have hdis : ∀ s, Disjoint (hfam.member s).image L.image := fun s =>
      (hL.mono_right (himg s)).symm
    refine .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
      (.trans _ _ _ (hfam.isIsotopic_union L hdis) (FramedLink.isIsotopic_of_support_eq ?_))
    · rw [FramedLink.support_union, FramedLink.support_union, h0, union_comm]
    · rw [FramedLink.support_union, FramedLink.support_union, union_comm]

end Canon.BHMVPlanar

end
