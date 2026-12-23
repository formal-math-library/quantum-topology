/-
The regions of a drawing and of its image under an orientation preserving map of the plane.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.RegionTransfer

/-!
# The regions of a drawing and of its image

An orientation preserving diffeomorphism of the plane that carries the curves of one drawing onto
those of another, the darts at their darts, gives a map of the values: the outer region goes to
the outer one, the region on the right of a dart to that on the right of its image, and the two
regions next to a free curve to those next to its image, left to left.

## Main results

* `Diagram.RawPD.ComplexDrawing.PartData.eventually_partWinding_eq_ite`: the region on one side
  of a free curve.
* `Diagram.RawPD.ComplexDrawing.IsCarriedBy`, `IsCarriedBy.exists_regionMap` and, off a compact
  set that the first drawing misses, `IsCarriedBy.exists_regionMap_of_maps`.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

namespace PartData

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {ι : Type} {L : ℕ}
  (M : A.PartData ι L) [DecidableEq ι] [Finite ι]

open Classical in
/-- Close to a free curve and off the drawing one is in one of the two regions next to the curve,
told apart by the inside of the curve. -/
theorem eventually_nhds_partWinding_eq_ite (j : Fin L) (t : ℝ) :
    ∀ᶠ q in 𝓝 (A.curve (M.free j) t), (∀ i, q ∉ M.partSet i) →
      (fun i => M.partWinding i q) =
        if q ∈ Jordan.inside (M.loopSet j) then M.innerValue j else M.outerValue j := by
  filter_upwards [M.eventually_partWinding_eq (i := .inr j) (mem_range_self t)] with q hoth _
  funext i
  by_cases hi : i = .inr j
  · subst hi
    show (if q ∈ Jordan.inside (M.loopSet j) then (1 : (P.Dart → ℤ) → ℤ) else 0) = _
    split_ifs <;> simp [innerValue, outerValue, PlaneMap.nestedValue]
  · split_ifs <;> simp [innerValue, outerValue, PlaneMap.nestedValue, hi, hoth i hi]

open Classical in
/-- **One side of a free curve**: next to it in one direction one is in the inner region or in
the outer one, the same all along the direction. -/
theorem eventually_partWinding_eq_ite (j : Fin L) (t : ℝ) {w : ℂ}
    (hw : cross (A.velocity (M.free j) t) w ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ i, A.curve (M.free j) t + ε * w ∉ M.partSet i) ∧
      (fun i => M.partWinding i (A.curve (M.free j) t + ε * w)) =
        if ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (M.free j) t + ε * w ∈ Jordan.inside (M.loopSet j)
        then M.innerValue j else M.outerValue j := by
  obtain ⟨η, hη, R, hR, T, hTpre, hTsub, hT⟩ :=
    A.exists_thin_region (M.isSimple_free j t) hw
  have hmem : ∀ ε ∈ Ioo 0 R, A.curve (M.free j) t + ε * w ∈ T := fun ε hε =>
    hT t (by simpa using hη) w (by simpa using hη) ε hε
  have hoff : ∀ i, Disjoint T (M.partSet i) := fun i =>
    disjoint_left.2 fun q hq hq' => hTsub hq (M.partSet_subset_support i hq')
  have hin : ∀ x ∈ T, ∀ y ∈ T, x ∈ Jordan.inside (M.loopSet j) →
      y ∈ Jordan.inside (M.loopSet j) := fun x hx y hy h =>
    Jordan.connectedComponentIn_subset_inside h (hTpre.subset_connectedComponentIn hx
      (fun q hq hq' => (hoff (.inr j)).le_bot ⟨hq, hq'⟩) hy)
  have hlim : Tendsto (fun ε : ℝ => A.curve (M.free j) t + ε * w) (𝓝[>] 0)
      (𝓝 (A.curve (M.free j) t)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
    simp
  filter_upwards [Ioo_mem_nhdsGT hR, hlim.eventually (M.eventually_nhds_partWinding_eq_ite j t)]
    with ε hε hnear
  have hε' := fun i h => (hoff i).le_bot ⟨hmem ε hε, h⟩
  refine ⟨hε', (hnear hε').trans ?_⟩
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
    exact hin _ (hmem ε hε) _ (hmem δ hδ) h
  · obtain ⟨δ, hδ, hδR⟩ := (h.and (Ioo_mem_nhdsGT hR)).exists
    exact hin _ (hmem δ hδR) _ (hmem ε hε) hδ

omit [Finite ι] in
/-- The regions on the two sides of a free curve are different. -/
theorem innerValue_ne_outerValue (j : Fin L) : M.innerValue j ≠ M.outerValue j := fun h => by
  have := congrFun (congrFun h (.inr j)) 0
  simp [innerValue, outerValue, PlaneMap.nestedValue] at this

end PartData

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}

/-- A map of the plane carries a drawing onto another one: the curves to the curves, with a change
of parameter, and every dart at its image. -/
structure IsCarriedBy (A : P.ComplexDrawing o k) (B : P'.ComplexDrawing o' k') (h : ℂ ≃ₜ ℂ)
    (e : Fin k → Fin k') (φ φ' : Fin k → ℝ → ℝ) (μ : P.Dart → P'.Dart) : Prop where
  /-- The map is differentiable and preserves the orientation. -/
  exists_deriv : ∀ p, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt h D p ∧
    ∀ v w, 0 < cross v w → 0 < cross (D v) (D w)
  /-- The curves go to the curves. -/
  curve : ∀ i t, h (A.curve i t) = B.curve (e i) (φ i t)
  /-- The changes of parameter run forwards. -/
  hasDerivAt : ∀ i t, HasDerivAt (φ i) (φ' i t) t ∧ 0 < φ' i t
  /-- The changes of parameter are onto. -/
  surjective : ∀ i, Function.Surjective (φ i)
  /-- The darts sit at their images. -/
  dart : ∀ d, SameParam (B.comp (μ d)) (e (A.comp d)) (B.par (μ d)) (φ (A.comp d) (A.par d))
  /-- Directions are kept. -/
  out : ∀ d, o'.out (μ d) = o.out d
  /-- Arcs go to arcs. -/
  edge : ∀ d, P'.edge (μ d) = μ (P.edge d)
  /-- Every dart is an image. -/
  dart_surjective : Function.Surjective μ

namespace IsCarriedBy

variable {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'} {h : ℂ ≃ₜ ℂ}
  {e : Fin k → Fin k'} {φ φ' : Fin k → ℝ → ℝ} {μ : P.Dart → P'.Dart}
  (H : IsCarriedBy A B h e φ φ' μ)
include H

theorem point (d : P.Dart) : h (A.point d) = B.point (μ d) :=
  (H.curve _ _).trans (B.curve_eq_of_sameParam (H.dart d)).symm

theorem strictMono (i : Fin k) : StrictMono (φ i) :=
  strictMono_of_deriv_pos fun t => (H.hasDerivAt i t).1.deriv ▸ (H.hasDerivAt i t).2

theorem continuous (i : Fin k) : Continuous (φ i) :=
  continuous_iff_continuousAt.2 fun t => (H.hasDerivAt i t).1.continuousAt

theorem sgn (d : P.Dart) : o'.sgn (μ d) = o.sgn d := by
  simp only [Orientation.sgn, H.out]

/-- The image of an arc is at least as long as the arc of the image. -/
theorem add_step_le {d : P.Dart} (hd : o.out d = true) :
    φ (A.comp d) (A.par d) + B.step (μ d) ≤ φ (A.comp d) (A.par d + A.step d) := by
  by_contra hlt
  set θ := φ (A.comp d) (A.par d + A.step d) - φ (A.comp d) (A.par d) with hθ
  have hθ' : θ ∈ Ioo 0 (B.step (μ d)) := ⟨sub_pos.2 (H.strictMono _
    (lt_add_of_pos_right _ (A.step_pos d hd))), sub_lt_iff_lt_add'.2 (not_le.1 hlt)⟩
  have hd' : o'.out (μ d) = true := (H.out d).trans hd
  have hsim := B.isSimple_of_mem hd' hθ'
  obtain ⟨hc, m, hm⟩ := H.dart d
  have hq : B.point (P'.edge (μ d)) = B.curve (B.comp (μ d)) (B.par (μ d) + θ) := by
    rw [H.edge, ← H.point, ← A.curve_add_step hd, H.curve]
    exact B.curve_eq_of_sameParam ⟨hc.symm, -m, by push_cast; linarith⟩
  exact B.not_sameParam_rot (P'.edge (μ d))
    ((hsim _ _ hq).trans (hsim _ _ ((B.point_rot _).trans hq)).symm)

variable {ι ι' : Type} {L L' : ℕ} {M : A.PartData ι L} {M' : B.PartData ι' L'}
  {π : Fin L → Fin L'}

/-- The image of the parts covers the pieces of the image and the images of the free curves. -/
theorem mem_partSet_of_range (hfree : ∀ j, M'.free (π j) = e (M.free j))
    {x : ℂ} {i : ι' ⊕ Fin L'} (hi : ∀ j, i = .inr j → j ∈ range π) (hx : h x ∈ M'.partSet i) :
    ∃ i, x ∈ M.partSet i := by
  rcases i with i | j
  · obtain ⟨d', ⟨hd', -⟩, θ, hθ, hy⟩ := mem_iUnion₂.1 hx
    obtain ⟨d, rfl⟩ := H.dart_surjective d'
    rw [H.out] at hd'
    rw [uIcc_of_le (le_add_of_nonneg_right (B.step_pos _ ((H.out d).trans hd')).le)] at hθ
    obtain ⟨hc, m, hm⟩ := H.dart d
    obtain ⟨s, hs⟩ := H.surjective (A.comp d) (φ (A.comp d) (A.par d) + (θ - B.par (μ d)))
    have hle := H.add_step_le hd'
    have hs0 : A.par d ≤ s := (H.strictMono _).le_iff_le.1 (by rw [hs]; linarith [hθ.1])
    have hs1 : s ≤ A.par d + A.step d :=
      (H.strictMono _).le_iff_le.1 (by rw [hs]; linarith [hθ.2])
    have hxs : x = A.curve (A.comp d) s := h.injective (by
      rw [← hy, H.curve]
      exact B.curve_eq_of_sameParam ⟨hc, m, by rw [hs]; linarith⟩)
    refine ⟨.inl (M.piece d.1), arcSet_subset_pieceSet hd' rfl ⟨s, ?_, hxs.symm⟩⟩
    rw [uIcc_of_le (hs0.trans hs1)]
    exact ⟨hs0, hs1⟩
  · obtain ⟨j, rfl⟩ := hi j rfl
    obtain ⟨t, ht⟩ := hx
    obtain ⟨s, rfl⟩ := H.surjective (M.free j) t
    rw [hfree, ← H.curve] at ht
    exact ⟨.inr j, s, h.injective ht⟩

/-- The image of the parts covers the parts of the image. -/
theorem mem_partSet (hπ : Function.Surjective π) (hfree : ∀ j, M'.free (π j) = e (M.free j))
    {x : ℂ} {i : ι' ⊕ Fin L'} (hx : h x ∈ M'.partSet i) : ∃ i, x ∈ M.partSet i :=
  H.mem_partSet_of_range hfree (fun j _ => hπ j) hx

variable [DecidableEq ι] [DecidableEq ι'] [Finite ι] [Finite ι']

open Classical in
/-- **The map of the regions** off a compact set that meets no part of the drawing and does not
separate the plane: it knows the image of every point off the drawing and the set. -/
theorem exists_regionMap_of_maps (hfree : ∀ j, M'.free (π j) = e (M.free j)) {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) (hKd : ∀ i, Disjoint (M.partSet i) K)
    (hmaps : ∀ x, (∀ i, x ∉ M.partSet i) → x ∉ K → ∀ i, h x ∉ M'.partSet i) :
    ∃ g : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ),
      (∀ x, (∀ i, x ∉ M.partSet i) → x ∉ K →
        g (fun i => M.partWinding i x) = fun i => M'.partWinding i (h x)) ∧ g 0 = 0 ∧
            (∀ d, g (M.sideValue d) = M'.sideValue (μ d)) ∧
      (∀ j, s(g (M.innerValue j), g (M.outerValue j)) =
        s(M'.innerValue (π j), M'.outerValue (π j))) ∧
      ∀ j (w w' : ℂ), 0 < cross (A.velocity (M.free j) 0) w →
        0 < cross (B.velocity (M'.free (π j)) 0) w' →
        g (if ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (M.free j) 0 + ε * w ∈ Jordan.inside (M.loopSet j)
          then M.innerValue j else M.outerValue j) =
        if ∀ᶠ ε : ℝ in 𝓝[>] 0,
            B.curve (M'.free (π j)) 0 + ε * w' ∈ Jordan.inside (M'.loopSet (π j))
          then M'.innerValue (π j) else M'.outerValue (π j) := by
  obtain ⟨g, hg⟩ := M.exists_valueMap M' hK hKc
    (by
      have hemp : (⋃ i, M.partSet i) ∩ K = ∅ :=
        disjoint_iff_inter_eq_empty.1 (disjoint_iUnion_left.2 hKd)
      rw [hemp]
      exact isPreconnected_empty)
    h h.continuous.continuousOn hmaps
  have hnearK : ∀ {i : ι ⊕ Fin L} {p : ℂ}, p ∈ M.partSet i → ∀ᶠ q in 𝓝 p, q ∉ K := fun hp =>
    hK.isClosed.isOpen_compl.mem_nhds fun hm => (hKd _).le_bot ⟨hp, hm⟩
  -- the image of a segment leaving a curve in the image direction
  have htend : ∀ (D : ℂ →L[ℝ] ℂ) (p w : ℂ), HasFDerivAt h D p →
      Tendsto (fun ε : ℝ => (h (p + ε * w) - h p) / ε) (𝓝[>] 0) (𝓝 (D w)) := fun D p w hD => by
    have h1 : HasDerivAt (fun ε : ℝ => h (p + ε * w)) (D w) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := h) (f := fun ε : ℝ => p + ε * w) 0 ?_ ?_
      · simpa using hD
      · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).const_add p
    refine (h1.tendsto_slope_zero_right).congr fun ε => ?_
    simp [Complex.real_smul, div_eq_inv_mul]
  have hvel : ∀ (i : Fin k) (t : ℝ) (D : ℂ →L[ℝ] ℂ), HasFDerivAt h D (A.curve i t) →
      D (A.velocity i t) = (φ' i t : ℂ) * B.velocity (e i) (φ i t) := fun i t D hD => by
    have h1 := hD.comp_hasDerivAt t (A.hasDerivAt i t)
    have h2 : HasDerivAt (fun s => B.curve (e i) (φ i s))
        (φ' i t • B.velocity (e i) (φ i t)) t :=
      (B.hasDerivAt (e i) (φ i t)).scomp t (H.hasDerivAt i t).1
    rw [show ⇑h ∘ A.curve i = fun s => B.curve (e i) (φ i s) from
      funext (H.curve i)] at h1
    rw [← Complex.real_smul]
    exact h1.unique h2
  refine ⟨g, hg, ?_, fun d => ?_, ?_⟩
  · -- the outer region
    have hfar : ∀ᶠ x in Bornology.cobounded ℂ, x ∉ K ∧ (∀ i, x ∉ M.partSet i) ∧
        (fun i => M.partWinding i x) = 0 :=
      (show ∀ᶠ x in Bornology.cobounded ℂ, x ∉ K from hK.isBounded).and
        ((eventually_all.2 fun i => (M.isPieceFamily.isCompact i).isBounded).and
          ((eventually_all.2 fun i => M.isPieceFamily.eventually_eq_zero i).mono
            fun x hx => funext hx))
    have hcob : Tendsto h (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact h.isClosedEmbedding.tendsto_cocompact
    obtain ⟨x, ⟨hxK, hx, hx0⟩, hx'⟩ := (hfar.and (hcob.eventually
      (eventually_all.2 fun i => M'.isPieceFamily.eventually_eq_zero i))).exists
    have := hg x hx hxK
    rw [hx0] at this
    exact this.trans (funext hx')
  · -- the side of a dart
    set i := A.comp d with hi
    set s := o.sgn d with hs
    obtain ⟨hc, m, hm⟩ := H.dart d
    have hθc : ContinuousAt (fun θ => s * (φ i (A.par d + s * θ) - φ i (A.par d))) 0 :=
      (continuous_const.mul (((H.continuous i).comp (by fun_prop)).sub
          continuous_const)).continuousAt
    have hI : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 (A.len d) := Ioo_mem_nhdsGT (A.len_pos d)
    obtain ⟨θ, hθ, hθlt⟩ := (hI.and
      (nhdsWithin_le_nhds (hθc.preimage_mem_nhds (Iio_mem_nhds
        (show s * (φ i (A.par d + s * 0) - φ i (A.par d)) < B.len (μ d) by
          simpa using B.len_pos (μ d)))))).exists
    set t := A.par d + s * θ with ht
    set θ' := s * (φ i t - φ i (A.par d)) with hθ'
    have hθ'0 : 0 < θ' := by
      rcases o.sgn_eq_or d with h1 | h1 <;> rw [hθ', ht, hs, h1] <;>
        [have := H.strictMono i (show A.par d < A.par d + 1 * θ from lt_add_of_pos_right _
            (mul_pos zero_lt_one hθ.1));
         have := H.strictMono i (show A.par d + -1 * θ < A.par d from add_lt_of_le_of_neg le_rfl
             (mul_neg_of_neg_of_pos (by norm_num) hθ.1))] <;>
        linarith
    have hsame : SameParam (B.comp (μ d)) (e i) (B.par (μ d) + o'.sgn (μ d) * θ') (φ i t) := by
      refine ⟨hc, m, ?_⟩
      rw [H.sgn, hθ', ← hs, ← mul_assoc, hs, o.sgn_mul_self, one_mul]
      linarith
    have hp : h (A.curve i t) = B.curve (B.comp (μ d)) (B.par (μ d) + o'.sgn (μ d) * θ') :=
      (H.curve i t).trans (B.curve_eq_of_sameParam hsame).symm
    obtain ⟨D, hD, hcr⟩ := H.exists_deriv (A.curve i t)
    set w : ℂ := -((s * A.velocity i t) * Complex.I) with hw
    have hs0 : s * A.velocity i t ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.2 fun h0 => zero_ne_one (α := ℝ)
        (((abs_zero (α := ℝ)).symm.trans (congrArg abs h0.symm)).trans (o.abs_sgn d)))
      (A.velocity_ne_zero i t)
    have hww : cross (s * A.velocity i t) w < 0 := by
      rw [hw, cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
      exact Complex.normSq_pos.2 hs0
    have hww' : cross (o'.sgn (μ d) * B.velocity (B.comp (μ d))
        (B.par (μ d) + o'.sgn (μ d) * θ')) (D w) < 0 := by
      have h1 := hcr w (s * A.velocity i t) (by rw [cross_swap]; exact neg_pos.2 hww)
      rw [cross_swap, neg_pos] at h1
      rw [B.velocity_eq_of_sameParam hsame, H.sgn, ← hs]
      rw [show D (s * A.velocity i t) = s * D (A.velocity i t) by
        rw [← Complex.real_smul, ← Complex.real_smul, map_smul], hvel i t D hD, mul_left_comm,
        cross_real_mul_left] at h1
      exact neg_of_mul_neg_right h1 (H.hasDerivAt i t).2.le
    have hp' : A.curve i t ∈ M.partSet (.inl (M.piece d.1)) :=
      curve_mem_pieceSet M.isPieceMap d (Ioo_subset_Icc_self hθ)
    have hεK : ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * w ∉ K :=
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
        (f := fun ε : ℝ => A.curve i t + ε * w) (by fun_prop) 0 _ (by simp))).eventually
          (hnearK hp')
    obtain ⟨ε, ⟨⟨hoff, hA⟩, hεK⟩, hoff', hB⟩ :=
      (((M.eventually_partWinding_eq_sideValue hθ hww).and hεK).and
      (M'.eventually_eq_sideValue_of_tendsto ⟨hθ'0, hθlt⟩ hww'
        (f := fun ε : ℝ => h (A.curve i t + ε * w)) (by rw [← hp]; exact htend D _ w hD))).exists
    rw [← funext hA, hg _ hoff hεK]
    exact hB
  · refine ⟨fun j => ?_, fun j w w' hw hw' => ?_⟩
    · -- the two regions next to a free curve
      have hin : ∀ v ∈ ({M.innerValue j, M.outerValue j} : Set _),
          g v ∈ ({M'.innerValue (π j), M'.outerValue (π j)} : Set _) := by
        have hev := ((h.continuous.tendsto' _ _ (H.curve (M.free j) 0)).eventually
          ((hfree j).symm ▸ M'.eventually_nhds_partWinding_eq_ite (π j) (φ (M.free j) 0))).and
            (hnearK (i := .inr j) (mem_range_self 0))
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
        have key : ∀ v q, dist q (A.curve (M.free j) 0) < δ → (∀ i, q ∉ M.partSet i) →
            (fun i => M.partWinding i q) = v →
            g v ∈ ({M'.innerValue (π j), M'.outerValue (π j)} : Set _) := by
          intro v q hd hoff hv
          rw [← hv, hg q hoff (hball hd).2, (hball hd).1 (hmaps q hoff (hball hd).2)]
          split_ifs
          exacts [.inl rfl, .inr rfl]
        rintro v (rfl | rfl)
        · obtain ⟨q, hd, -, hoff, hv⟩ := M.exists_dist_lt_partWinding_eq_innerValue j 0 hδ
          exact key _ q hd hoff (funext hv)
        · obtain ⟨q, hd, -, hoff, hv⟩ := M.exists_dist_lt_partWinding_eq_outerValue j 0 hδ
          exact key _ q hd hoff (funext hv)
      have hout : ∀ v' ∈ ({M'.innerValue (π j), M'.outerValue (π j)} : Set _),
          v' = g (M.innerValue j) ∨ v' = g (M.outerValue j) := by
        obtain ⟨t', ht'⟩ : ∃ t', B.curve (M'.free (π j)) t' = h (A.curve (M.free j) 0) :=
          ⟨_, by rw [hfree, H.curve]⟩
        have hother : ∀ᶠ q in 𝓝 (A.curve (M.free j) 0), ∀ i ≠ .inr j, q ∉ M.partSet i := by
          refine eventually_all.2 fun i => ?_
          by_cases hi : i = .inr j
          · exact .of_forall fun q h => absurd hi h
          filter_upwards [(M.isPieceFamily.isCompact i).isClosed.isOpen_compl.mem_nhds fun hq =>
            (M.isPieceFamily.disjoint i (.inr j) hi).le_bot ⟨hq, mem_range_self 0⟩] with q hq _
          exact hq
        have hev := (h.symm.continuous.tendsto'
          (B.curve (M'.free (π j)) t') _ (by rw [ht', h.symm_apply_apply])).eventually
          (((M.eventually_nhds_partWinding_eq_ite j 0).and hother).and
            (hnearK (i := .inr j) (mem_range_self 0)))
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
          (show ∀ᶠ q in 𝓝 (B.curve (M'.free (π j)) t'), _ from hev)
        have key : ∀ v' q, dist q (B.curve (M'.free (π j)) t') < δ →
            (∀ i, q ∉ M'.partSet i) → (fun i => M'.partWinding i q) = v' →
            v' = g (M.innerValue j) ∨ v' = g (M.outerValue j) := by
          intro v' q hd hoff' hv
          have hoff : ∀ i, h.symm q ∉ M.partSet i := fun i hi => by
            by_cases hij : i = .inr j
            · subst hij
              obtain ⟨u, hu⟩ := hi
              refine hoff' (.inr (π j)) ⟨φ (M.free j) u, ?_⟩
              rw [hfree, ← H.curve, hu, h.apply_symm_apply]
            · exact (hball hd).1.2 i hij hi
          have := hg _ hoff (hball hd).2
          rw [h.apply_symm_apply, hv, (hball hd).1.1 hoff] at this
          rw [← this]
          split_ifs
          exacts [.inl rfl, .inr rfl]
        rintro v' (rfl | rfl)
        · obtain ⟨q, hd, -, hoff, hv⟩ :=
            M'.exists_dist_lt_partWinding_eq_innerValue (π j) t' hδ
          exact key _ q hd hoff (funext hv)
        · obtain ⟨q, hd, -, hoff, hv⟩ :=
            M'.exists_dist_lt_partWinding_eq_outerValue (π j) t' hδ
          exact key _ q hd hoff (funext hv)
      have hne := M'.innerValue_ne_outerValue (π j)
      rcases hin _ (.inl rfl) with h1 | h1 <;> rcases hin _ (.inr rfl) with h2 | h2
      · rcases hout _ (.inr rfl) with h3 | h3
        exacts [absurd (h3.trans h1) hne.symm, absurd (h3.trans h2) hne.symm]
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · rcases hout _ (.inl rfl) with h3 | h3
        exacts [absurd (h3.trans h1) hne, absurd (h3.trans h2) hne]
    · -- the left side of a free curve
      obtain ⟨D, hD, hcr⟩ := H.exists_deriv (A.curve (M.free j) 0)
      set t' := φ (M.free j) 0
      have h1 := hcr _ _ hw
      rw [hvel _ _ D hD, cross_real_mul_left, ← hfree] at h1
      have hw1 : 0 < cross (B.velocity (M'.free (π j)) t') (D w) :=
        (pos_iff_pos_of_mul_pos h1).1 (H.hasDerivAt _ _).2
      set v' := if ∀ᶠ ε : ℝ in 𝓝[>] 0,
          B.curve (M'.free (π j)) 0 + ε * w' ∈ Jordan.inside (M'.loopSet (π j))
        then M'.innerValue (π j) else M'.outerValue (π j)
      have hcomp : ∀ S : Set ℂ, IsPreconnected S → S ⊆ B.supportᶜ → ∀ x ∈ S, ∀ y ∈ S,
          x ∈ {q | (∀ i, q ∉ M'.partSet i) ∧ (fun i => M'.partWinding i q) = v'} →
          y ∈ {q | (∀ i, q ∉ M'.partSet i) ∧ (fun i => M'.partWinding i q) = v'} := by
        intro S hS hsub x hx y hy hxs
        have hd : ∀ i, Disjoint S (M'.partSet i) := fun i =>
          disjoint_left.2 fun q hq hq' => hsub hq (M'.partSet_subset_support i hq')
        exact ⟨fun i h => (hd i).le_bot ⟨hy, h⟩,
          (M'.partWinding_eq_of_isPreconnected hS hd hy hx).trans hxs.2⟩
      have hmove := eventually_mem_iff_of_simple (A := B) (i := M'.free (π j))
        (a := min 0 t' - 1) (b := max 0 t' + 1) (fun u _ => M'.isSimple_free (π j) u) hcomp
        (σ := 1) (t := 0) (t' := t')
        ⟨sub_neg.2 ((min_le_left 0 t').trans_lt zero_lt_one), add_pos_of_nonneg_of_pos
            (le_max_left 0 t') zero_lt_one⟩
        ⟨sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos (min_le_right 0 t') zero_lt_one),
            lt_add_of_le_of_pos (le_max_right 0 t') zero_lt_one⟩
        (by rwa [one_mul]) (by rwa [one_mul])
        (M'.eventually_partWinding_eq_ite (π j) 0 hw'.ne')
      have hq : h (A.curve (M.free j) 0) = B.curve (M'.free (π j)) t' := by rw [hfree, H.curve]
      have hnear := eventually_mem_of_tendsto (A := B) (M'.isSimple_free (π j) t') hw1.ne' hcomp
        hmove (f := fun ε : ℝ => h (A.curve (M.free j) 0 + ε * w))
        (by rw [← hq]; exact htend D _ w hD)
      have hεK : ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (M.free j) 0 + ε * w ∉ K :=
        (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
          (f := fun ε : ℝ => A.curve (M.free j) 0 + ε * w) (by fun_prop) 0 _ (by simp))).eventually
            (hnearK (i := .inr j) (mem_range_self 0))
      obtain ⟨ε, ⟨⟨hoff, hA⟩, hεK⟩, -, hB⟩ :=
        (((M.eventually_partWinding_eq_ite j 0 hw.ne').and hεK).and hnear).exists
      rw [← hA, hg _ hoff hεK]
      exact hB

open Classical in
/-- **The map of the regions.** -/
theorem exists_regionMap (hπ : Function.Surjective π)
    (hfree : ∀ j, M'.free (π j) = e (M.free j)) :
    ∃ g : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ),
      g 0 = 0 ∧ (∀ d, g (M.sideValue d) = M'.sideValue (μ d)) ∧
      (∀ j, s(g (M.innerValue j), g (M.outerValue j)) =
        s(M'.innerValue (π j), M'.outerValue (π j))) ∧
      ∀ j (w w' : ℂ), 0 < cross (A.velocity (M.free j) 0) w →
        0 < cross (B.velocity (M'.free (π j)) 0) w' →
        g (if ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (M.free j) 0 + ε * w ∈ Jordan.inside (M.loopSet j)
          then M.innerValue j else M.outerValue j) =
        if ∀ᶠ ε : ℝ in 𝓝[>] 0,
            B.curve (M'.free (π j)) 0 + ε * w' ∈ Jordan.inside (M'.loopSet (π j))
          then M'.innerValue (π j) else M'.outerValue (π j) := by
  obtain ⟨g, -, hg⟩ := H.exists_regionMap_of_maps hfree isCompact_empty
    (by rw [compl_empty]; exact isPreconnected_univ) (fun _ => disjoint_bot_right)
    fun x hx _ i hi => let ⟨i', hi'⟩ := H.mem_partSet hπ hfree hi; hx i' hi'
  exact ⟨g, hg⟩

end IsCarriedBy

end Diagram.RawPD.ComplexDrawing

end
