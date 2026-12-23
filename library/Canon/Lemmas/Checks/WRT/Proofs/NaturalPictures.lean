/-
Flat pictures of diagrams in the unit square as flat pictures of drawings.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DiagramBridge
import Canon.Lemmas.Checks.WRT.Proofs.UprightPictures
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StackedCylinders
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StackedPictures
import Canon.Lemmas.Skein.Relative.PartsMap
import Canon.Lemmas.WRT.PointStateSpace.Coloured

/-!
# Flat pictures at the levels of the strip

A flat picture of a diagram in the unit square becomes a flat picture in the strip of the levels
from `-24` to `24`, cut out at the levels from `-2` to `9` by a drawing of the matching, when the
levels change near the edges only.

## Main results

* `Checks.ColouredGraphs.exists_flatPicture_of_straight`
-/

noncomputable section

open BordismB Function Set GilmerMasbaum FurtherTheorems.GraphLikeBasis WRT
open Skein (IsRelLinkParam arcSet bandRect bandSet endGerm)
open TemperleyLiebB (Diagram)
open scoped Manifold ContDiff Topology

namespace Checks.ColouredGraphs

variable {n m : ℕ} {D : Diagram n n} {B : Set (ℝ × ℝ)} {a : Fin m → ℝ × ℝ → ℝ × ℝ} {δ : ℝ}

/-- The rectangles of a flat picture have their ends at the strands, those of one rectangle at
partners. -/
theorem exists_ends (hB : IsFlatDiagram D B)
    (hp : IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (0 : ℝ) 1)
      (fun j => stripEnd n (finSumFinEquiv.symm j)) (fun i : Fin 0 => i.elim0) a)
    (hset : arcSet a = B) :
    ∃ E : Fin n ⊕ Fin n ≃ Fin m × Bool, (∀ z, E (D.1 z) = ((E z).1, !(E z).2)) ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a (E z).1) (E z).2 (0, t) = stripEnd n z t := by
  have hc : Injective fun k : Fin n => Skein.cableStrand n k 0 := fun k k' h =>
    (strandPlace_spec n).1.injective (congrArg (fun x => 3 + 3 / 2 * x) h)
  have hinj : Injective fun z : Fin n ⊕ Fin n => stripEnd n z 0 := by
    rintro (k | k) (k' | k') h
    · exact congrArg Sum.inl (hc (congrArg Prod.fst h))
    · exact absurd (congrArg Prod.snd h) one_ne_zero
    · exact absurd (congrArg Prod.snd h) zero_ne_one
    · exact congrArg Sum.inr (hc (by simpa [stripEnd] using congrArg Prod.fst h))
  obtain ⟨E₀, hE₀⟩ := hp.exists_endEquiv (hinj.comp finSumFinEquiv.symm.injective)
  have hE : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a ((finSumFinEquiv.trans E₀) z).1)
      ((finSumFinEquiv.trans E₀) z).2 (0, t) = stripEnd n z t := fun z t ht => by
    have h := hE₀ (finSumFinEquiv z) t ht
    rwa [finSumFinEquiv.symm_apply_apply] at h
  refine ⟨finSumFinEquiv.trans E₀, fun z => ?_, hE⟩
  generalize finSumFinEquiv.trans E₀ = E at hE
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hz : E (E.symm ((E z).1, !(E z).2)) = ((E z).1, !(E z).2) := E.apply_symm_apply _
  set z' := E.symm ((E z).1, !(E z).2)
  -- the rectangle joins the two strands in the set
  have hsub : a (E z).1 '' bandRect ⊆ B := by
    rintro _ ⟨q, hq, rfl⟩
    exact hset ▸ ⟨_, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  have hmem : ∀ e, endGerm (a (E z).1) e (0, 0) ∈ a (E z).1 '' bandRect := fun e => by
    rw [Skein.endGerm_apply]
    exact mem_image_of_mem _ (Skein.endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, h0⟩)
  have hconn : IsPreconnected (a (E z).1 '' bandRect) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hp.2.2.1 _).continuousOn
  have hx : stripEnd n z 0 ∈ a (E z).1 '' bandRect := hE z 0 h0 ▸ hmem _
  have hx' : stripEnd n z' 0 ∈ a (E z).1 '' bandRect := by
    have h1 := hE z' 0 h0
    rw [hz] at h1
    exact h1 ▸ hmem _
  have hcomp := hconn.subset_connectedComponentIn hx hsub
  obtain ⟨w, hw⟩ := hB.paired _ (hsub hx)
  have hne : z' ≠ z := fun h => by
    have h2 := congrArg Prod.snd (h ▸ hz)
    simp at h2
  have key : z' = D.1 z := by
    rcases (hw z).1 (hcomp hx) with h1 | h1 <;> rcases (hw z').1 (hcomp hx') with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · rw [h2, h1]
    · rw [h2, h1, D.2.1]
    · exact absurd (h2.trans h1.symm) hne
  rw [← key, hz]

/-- The middle parts of the rectangles of a flat picture stay off the edges of the strip. -/
theorem exists_height (hp : IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (0 : ℝ) 1)
      (fun j => stripEnd n (finSumFinEquiv.symm j)) (fun i : Fin 0 => i.elim0) a) (hδ : 0 < δ) :
    ∃ η > 0, ∀ j, ∀ p ∈ Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1, η ≤ (a j p).2 ∧ (a j p).2 ≤ 1 - η := by
  have hsub : Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc hδ.le (by linarith)) subset_rfl
  have hK : IsCompact (⋃ j, a j '' (Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hp.2.2.1 j).continuousOn.mono hsub)
  obtain ⟨η, hη, h⟩ := hK.exists_forall_le' (f := fun q : ℝ × ℝ => min q.2 (1 - q.2))
    (by fun_prop) (a := 0) fun q hq => by
      obtain ⟨j, p, hp', rfl⟩ := mem_iUnion.1 hq
      obtain ⟨h1, h2⟩ := hp.2.2.2.2.2.2.1 j p (hsub hp')
      have h3 : a j p ∈ interior (univ ×ˢ Icc (0 : ℝ) 1) := by
        by_contra hc
        rcases h2.1 (Or.inl ⟨subset_closure h1, hc⟩) with h4 | h4
        · exact hδ.not_ge (h4 ▸ hp'.1.1)
        · linarith [hp'.1.2]
      rw [interior_prod_eq, interior_Icc] at h3
      exact lt_min h3.2.1 (sub_pos.2 h3.2.2)
  refine ⟨η, hη, fun j p hp' => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 (h _ (mem_iUnion.2 ⟨j, p, hp', rfl⟩))
  exact ⟨h1, by linarith⟩

/-- **A flat picture of a diagram is a flat picture of a drawing**, at levels which change near the
edges only. -/
theorem exists_flatPicture_of_straight (hB : IsFlatDiagram D B) (hδ : 0 < δ)
    (hp : IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (0 : ℝ) 1)
      (fun j => stripEnd n (finSumFinEquiv.symm j)) (fun i : Fin 0 => i.elim0) a)
    (hset : arcSet a = B)
    (hend : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = stripEnd n i t) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (s, t) =
        ((stripEnd n i t).1, Sum.elim (fun _ => 1 - collarProfile s) (fun _ => collarProfile s) i)) :
    ∃ η > 0, ∀ θ : ℝ → ℝ, IsPictureLevels θ 1 → (∀ v ∈ Icc (-24 : ℝ) (-2), 1 - η < θ v) →
      (∀ v ∈ Icc (9 : ℝ) 24, θ v < η) →
      ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ) (T : Set (ℝ × ℝ)),
        IsFlatPicture n n (stripLines n n T) b a ∧ IsDrawing (Diagram.toMatching D) 0 T ∧
        (fun p => ((p.1 - 3) / (3 / 2), θ p.2)) '' (bandSet b ∪ arcSet a) = B := by
  obtain ⟨δ', hδ', hδδ, hδ4⟩ : ∃ δ' > 0, δ' ≤ δ ∧ δ' ≤ 1 / 4 :=
    ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨E, hE, hE0⟩ := exists_ends hB hp hset
  obtain ⟨η, hη, hmid⟩ := exists_height hp hδ'
  refine ⟨η, hη, fun θ hθ hlo hhi => ?_⟩
  obtain ⟨T, Ti, hT, hTi, hTiT, hTTi, hθT, hI⟩ := hθ.exists_heights
  have hTim := strictMono_of_deriv_pos hTi.2
  -- the change of the levels
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (3 + 3 / 2 * p.1, Ti (-p.2))
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (hTi.1.comp contDiff_snd.neg)
  let g : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - 3) / (3 / 2), -T p.2)
  have hgf : ∀ p, g (f p) = p := fun p => by
    simp only [f, g, hTTi]
    ext <;> simp
  have hfg : ∀ p, f (g p) = p := fun p => by
    simp only [f, g, neg_neg, hTiT]
    ext <;> simp
    ring
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_fst.sub contDiff_const).div_const _).prodMk (hT.1.comp contDiff_snd).neg
  obtain ⟨e0, e1, hanti, hb⟩ := hθ.bounds
  have hreg : f ⁻¹' pictureRegion = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    refine ⟨fun h => ⟨mem_univ _, ?_⟩, fun h => (hI _ h.2).1⟩
    have h1 := hb _ h
    rwa [← hθT _ h, hTTi, neg_neg] at h1
  let F : ℝ × ℝ ≃ₜ ℝ × ℝ := ⟨⟨f, g, hgf, hfg⟩, hf.continuous, hg.continuous⟩
  have hmem : ∀ j, ∀ q ∈ bandRect, a j q ∈ B := fun j q hq =>
    hset ▸ ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  have hstrip : ∀ j, ∀ q ∈ bandRect, (a j q).2 ∈ Icc (0 : ℝ) 1 := fun j q hq =>
    (hp.2.2.2.2.2.2.1 j q hq).1.2
  obtain ⟨b', hp', -, -⟩ := hp.exists_map_on (I' := 𝓘(ℝ, ℝ × ℝ)) (N' := pictureRegion)
    (ξ' := pictureEnd n n) (f := f) (K := univ) (subset_univ _) (by simp) hf.contMDiff.contMDiffOn
    (fun x _ => by
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      have h1 : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
        (hg.differentiable (by simp) _).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
      have h2 := h1.unique ((funext hgf : g ∘ f = id) ▸ hasFDerivAt_id x)
      exact LeftInverse.injective (g := fderiv ℝ g (f x)) fun v => DFunLike.congr_fun h2 v)
    F.injective.injOn (fun x hx => by
      have hx' : x ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
        obtain ⟨i, -⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩ := hx
        · exact i.elim0
        · exact ⟨mem_univ _, hstrip j _ ⟨⟨h0, h1⟩, abs_le.1 ht⟩⟩
      rw [Skein.regionBoundary_eq_frontier, Skein.regionBoundary_eq_frontier, ← hreg]
      exact ⟨hreg.ge hx', (F.preimage_frontier pictureRegion).le.antisymm
        (F.preimage_frontier pictureRegion).ge ▸ Iff.rfl⟩) (fun i t ht => by
      have h24 : Ti (-1) = -24 := by rw [← hTiT (-24), ← neg_neg (T (-24)), hθT _ (by simp), e0]
      have h24' : Ti 0 = 24 := by rw [← hTiT 24, ← neg_neg (T 24), hθT _ (by simp), e1, neg_zero]
      refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · rw [finSumFinEquiv_symm_apply_castAdd, pictureEnd, Fin.append_left]
        exact Prod.ext rfl h24
      · rw [finSumFinEquiv_symm_apply_natAdd, pictureEnd, Fin.append_right]
        exact Prod.ext rfl ((congrArg Ti neg_zero).trans h24'))
  obtain rfl : b' = fun i => i.elim0 := funext fun i => i.elim0
  have h : IsUprightPicture (Diagram.toMatching D) (fun j q => f (a j q)) E δ'
      (fun s => Ti (-(1 - collarProfile s))) (fun s => Ti (-collarProfile s)) := by
    have hcm : StrictMonoOn collarProfile (Icc 0 δ') := fun s hs t ht hst => by
      have h1 := hs.1
      have h2 := ht.1
      simp only [collarProfile]
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hcc : ContinuousOn collarProfile (Icc 0 δ') := contDiffOn_collarProfile.continuousOn.mono
      fun s hs => lt_of_lt_of_le (by norm_num) hs.1
    refine ⟨hp', hE, hδ', by linarith,
      ⟨hTi.1.continuous.comp_continuousOn (continuousOn_const.sub hcc).neg, fun s hs t ht hst =>
        hTim (by linarith [hcm hs ht hst])⟩,
      ⟨hTi.1.continuous.comp_continuousOn hcc.neg, fun s hs t ht hst =>
        hTim (neg_lt_neg (hcm hs ht hst))⟩, ?_, fun z s hs t ht => ?_, fun j q hq => ?_,
      fun j q hq => ?_⟩
    · obtain ⟨ε, hε, hed⟩ := hθ.edges
      refine ⟨min ε 1, lt_min hε one_pos, fun s hs => ?_⟩
      have hs1 := hs.2.trans (min_le_right _ _)
      obtain ⟨h1, h2⟩ := hed s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      rw [one_mul] at h1 h2
      rw [← h1, ← h2, ← hθT _ ⟨by linarith [hs.1], by linarith⟩,
        ← hθT _ ⟨by linarith, by linarith [hs.1]⟩, neg_neg, neg_neg, hTiT, hTiT]
      exact ⟨rfl, rfl⟩
    · have h1 := hend (E z).1 (E z).2 z (hE0 z) s ⟨hs.1, hs.2.trans hδδ⟩ t ht
      have h2 : endGerm (fun q => f (a (E z).1 q)) (E z).2 (s, t) =
          f (endGerm (a (E z).1) (E z).2 (s, t)) := by
        rw [Skein.endGerm_apply, Skein.endGerm_apply]
      rw [h2, h1]
      rcases z with i | i <;> rfl
    · have h1 := (hB.subset (hmem j q hq)).1
      simp only [f]
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2]
    · have hq' : q ∈ bandRect := ⟨⟨hδ'.le.trans hq.1.1, hq.1.2.trans (by linarith)⟩, hq.2⟩
      obtain ⟨h1, h2⟩ := hI _ (hstrip j q hq')
      obtain ⟨h3, h4⟩ := hmid j q hq
      constructor <;> by_contra! hc
      · linarith [hlo _ ⟨h1.1, hc⟩]
      · linarith [hhi _ ⟨hc, h1.2⟩]
  refine ⟨0, m, _, _, _, h.isFlatPicture, h.isDrawing, ?_⟩
  have hback : ∀ j, ∀ q ∈ bandRect,
      (((f (a j q)).1 - 3) / (3 / 2), θ (f (a j q)).2) = a j q := fun j q hq =>
    Prod.ext (congrArg Prod.fst (hgf (a j q)) :) (hI _ (hstrip j q hq)).2
  ext x
  constructor
  · rintro ⟨_, ⟨i, -⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩, rfl⟩
    · exact i.elim0
    · exact mem_of_eq_of_mem (hback j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩)
        (hmem j _ ⟨⟨h0, h1⟩, abs_le.1 ht⟩)
  · rw [← hset]
    rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    exact ⟨_, Or.inr ⟨j, s, t, h0, h1, ht, rfl⟩, hback j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩⟩

end Checks.ColouredGraphs
