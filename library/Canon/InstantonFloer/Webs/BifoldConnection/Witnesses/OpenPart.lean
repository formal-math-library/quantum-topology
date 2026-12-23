/-
Isomorphisms of bifold bundles over an open part, and the lifts that they carry.
-/
import Canon.InstantonFloer.Webs.BifoldConnection.Witnesses.Gauge
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Carried
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.FurtherTheorems.DottedFoams.OpenPart

/-!
# Isomorphisms of bundles over an open part

An isomorphism of two bifold bundles over an open set off the singular set is an isomorphism of
their restrictions to this set, which is a bifold without singular set.  So such isomorphisms
compose and carry lifts and markings like those of the whole bundles.

## Main results

* `InstantonWeb.BundleMarking.IsIsoOver.isCompatible_trans`,
  `InstantonWeb.BundleMarking.IsIsoOver.isCompatible_symm`: composites and inverses extend to lifts.
* `InstantonWeb.BundleMarking.IsIsoOver.isMarking`: markings are carried to markings.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace GaugeAnalysis FurtherTheorems.DottedFoams
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isRotation_star)

noncomputable section

namespace InstantonWeb.BundleMarking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q V : BifoldBundle A}
  {R R' R'' T U w : Set M} {τ τ' : FrameZeroForm A} {L : SpinLift P R} {L' : SpinLift Q R'}
  {L'' : SpinLift V R''}

/-- Whether an isomorphism extends to lifts over a set depends on its values there. -/
theorem isCompatible_congr
    (h : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ T → τ i x = τ' i x)
    (hL : L.IsCompatible L' T τ) : L.IsCompatible L' T τ' := by
  obtain ⟨u, h1, h2, h3⟩ := hL
  refine ⟨u, fun p hp q hq x hx y hy e hm => ?_, h2, h3⟩
  rw [← h _ _ ((L.isOpen_piece p hp).2 x hx).1 hm]
  exact h1 p hp q hq x hx y hy e hm

namespace IsIsoOver

/-- An isomorphism over a set is one over each smaller set. -/
theorem mono {T' : Set M} (h : IsIsoOver P Q T τ) (hT : T' ⊆ T) : IsIsoOver P Q T' τ where
  contDiffOn i := (h.contDiffOn i).mono fun _ hx => ⟨hx.1, hT hx.2⟩
  isRotation i x hx hm := h.isRotation i x hx (hT hm)
  transition_mul i j x y hx hy e hm := h.transition_mul i j x y hx hy e (hT hm)

/-- An isomorphism of bundles is one over each set. -/
theorem of_isBundleIso (h : P.IsBundleIso Q τ) : IsIsoOver P Q T τ where
  contDiffOn i := (h.1 i).mono fun _ hx => hx.1.1
  isRotation i x hx _ := h.2.1 i x hx.1
  transition_mul i j x y hx hy e _ := h.2.2 i j x y hx hy e

/-- The composite of two isomorphisms over a set. -/
theorem mul (h : IsIsoOver P Q T τ) (h' : IsIsoOver Q V T τ') :
    IsIsoOver P V T fun i x => τ' i x * τ i x where
  contDiffOn i := (h'.contDiffOn i).mul (h.contDiffOn i)
  isRotation i x hx hm := isRotation_mul (h'.isRotation i x hx hm) (h.isRotation i x hx hm)
  transition_mul i j x y hx hy e hm := by
    rw [← mul_assoc, h'.transition_mul i j x y hx hy e hm, mul_assoc,
      h.transition_mul i j x y hx hy e hm, mul_assoc]

/-- The inverse of an isomorphism over a set. -/
theorem star (h : IsIsoOver P Q T τ) : IsIsoOver Q P T fun i x => Star.star (τ i x) where
  contDiffOn i := (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (h.contDiffOn i)
  isRotation i x hx hm := isRotation_star (h.isRotation i x hx hm)
  transition_mul i j x y hx hy e hm := by
    have hi := mul_star_of_isRotation (h.isRotation i x hx hm)
    have hj := (h.isRotation j y hy (e ▸ hm)).1
    rw [← one_mul (P.transition i j x y), ← hj, mul_assoc (Star.star _), ←
      h.transition_mul i j x y hx hy e hm, mul_assoc, mul_assoc, hi, mul_one]

variable [IsManifold I ∞ M] {O : Opens M}

/-- An isomorphism over an open set off the singular set is one of the restrictions. -/
theorem isBundleIso (h : IsIsoOver P Q O τ) (hO : Disjoint (O : Set M) S) :
    (openBundle hO P).IsBundleIso (openBundle hO Q) fun a => τ a.index := by
  refine ⟨fun a => (h.contDiffOn a.index).mono fun x hx => a.mem_dom x hx,
    fun a x hx => h.isRotation _ _ (a.mem_dom x hx).1 (a.mem_dom x hx).2,
    fun a b x y hx hy e => h.transition_mul _ _ _ _ (a.mem_dom x hx.1).1 (b.mem_dom y hy.1).1
      ((a.chart_eq_chart_iff b hx.1 hy.1).1 e) (a.mem_dom x hx.1).2⟩

/-- Composites extend to lifts. -/
theorem isCompatible_trans (hO : Disjoint (O : Set M) S) (h' : IsIsoOver Q V O τ') (hT : T ⊆ R')
    (hTO : T ⊆ O) (hL : L.IsCompatible L' T τ) (hL' : L'.IsCompatible L'' T τ') :
    L.IsCompatible L'' T fun i x => τ' i x * τ i x := by
  rw [← inter_eq_left.2 hTO] at hL hL' ⊢
  exact (isCompatible_openLift_iff (hO := hO)).1 (BifoldConnection.isCompatible_trans
    (h'.isBundleIso hO) (preimage_mono hT) (isCompatible_openLift hL) (isCompatible_openLift hL'))

/-- Inverses extend to lifts. -/
theorem isCompatible_symm (hO : Disjoint (O : Set M) S) (h : IsIsoOver P Q O τ) (hTO : T ⊆ O)
    (hL : L.IsCompatible L' T τ) : L'.IsCompatible L T fun i x => Star.star (τ i x) := by
  rw [← inter_eq_left.2 hTO] at hL ⊢
  exact (isCompatible_openLift_iff (hO := hO)).1 (BifoldConnection.isCompatible_symm
    (h.isBundleIso hO) (isCompatible_openLift hL))

end IsIsoOver

/-- The region of a marking is open off the singular set, where the lift is defined outside `w`. -/
theorem isOpen_of_isMarking (h : L.IsMarking U w) :
    IsOpen (U \ S) ∧ R = (U \ S) \ w ∧ IsOpen ((U \ S) \ w) := by
  have e : R = (U \ S) \ w := by rw [h.1, sdiff_sdiff]
  have hR : IsOpen ((U \ S) \ w) := e ▸ MarkedExamples.isOpen_range L
  refine ⟨isOpen_iff_mem_nhds.2 fun m hm => ?_, e, hR⟩
  by_cases hw : m ∈ w
  · exact (h.2 m ⟨⟨hw, hm.1⟩, hm.2⟩).1.1
  · exact Filter.mem_of_superset (hR.mem_nhds ⟨hm, hw⟩) sdiff_subset

/-- **Markings are carried to markings** by isomorphisms over the marked region. -/
theorem IsIsoOver.isMarking [IsManifold I ∞ M] (hτ : IsIsoOver P Q (U \ S) τ) {L' : SpinLift Q R}
    (h : L.IsCompatible L' R τ) (hL : L.IsMarking U w) : L'.IsMarking U w := by
  obtain ⟨hU, e, -⟩ := isOpen_of_isMarking hL
  have hO : Disjoint ((⟨U \ S, hU⟩ : Opens M) : Set M) S := disjoint_sdiff_left
  refine ⟨hL.1, fun m hm => ⟨(hL.2 m hm).1, fun N hN hmN hNU K hK => ?_⟩⟩
  have hσ := hτ.star.mono hNU
  obtain ⟨K₀, hK₀⟩ := BifoldConnection.exists_carriedLift (Q := P) K
    (fun i => (hσ.contDiffOn i).continuousOn) hσ.isRotation
    fun i j x y hx hy hm he => hσ.transition_mul i j x y hx hy he hm
  have hs : N \ w ⊆ R := e ▸ sdiff_subset_sdiff_left hNU
  have hs' : N \ w ⊆ U \ S := sdiff_subset.trans hNU
  have h1 := (IsIsoOver.of_isBundleIso (BifoldConnection.isBundleIso_refl Q)).isCompatible_trans hO
    hs hs' (BifoldConnection.isCompatible_mono hs h) hK
  have h2 := hτ.star.isCompatible_trans hO sdiff_subset hs' h1
    (BifoldConnection.isCompatible_mono sdiff_subset hK₀)
  refine (hL.2 m hm).2 N hN hmN hNU K₀ (isCompatible_congr (fun i x hx hm' => ?_) h2)
  rw [one_mul]
  exact (hτ.isRotation i x hx (hs' hm')).1

end InstantonWeb.BundleMarking
