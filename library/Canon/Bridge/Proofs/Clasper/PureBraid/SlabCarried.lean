/-
A link pushed inside the slab of a chart is the link with the pushed tangle read through it.
-/
import Canon.Bridge.Proofs.Clasper.PureBraid.SlabReading
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.BraidMove

/-!
# Links carried inside a slab chart

If a map of a manifold is the identity off a compact part of the open slab of a chart, and takes
the segments of a link there to the arcs of a tangle, then it takes the link to one isotopic to the
link with the tangle read through the chart.  So a rooted picture of a surgery gives
`C_k`-equivalence between a link and its image by the surgery.

## Main results

* `Canon.IsSlabChart.isIsotopic_linkOf_of_carried`
* `Canon.IsSlabChart.isCkEquivalent_of_carried`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

open BraidWord (strand geometricBraid componentSet)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A continuous function of period one takes some value twice in a period. -/
private lemma exists_eq_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f 1) :
    ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, s ≠ t ∧ f s = f t := by
  have h01 : f 1 = f 0 := by simpa using hp 0
  rcases eq_or_ne (f (1 / 2)) (f 0) with he | hne
  · exact ⟨0, by norm_num, 1 / 2, by norm_num, by norm_num, he.symm⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (f 0 + f (1 / 2)) / 2 := ⟨_, rfl⟩
  have hmid : y ∈ uIcc (f 0) (f (1 / 2)) := by
    rw [hy]
    rcases le_total (f 0) (f (1 / 2)) with hle | hle
    · rw [uIcc_of_le hle]; constructor <;> linarith
    · rw [uIcc_of_ge hle]; constructor <;> linarith
  obtain ⟨s, hs, hsy⟩ := intermediate_value_uIcc hf.continuousOn hmid
  obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc (a := 1) (b := 1 / 2) hf.continuousOn (h01 ▸ hmid)
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
  rw [uIcc_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
  have hy0 : y ≠ f 0 := fun e => hne (by rw [hy] at e; linarith)
  have hs1 : s < 1 / 2 := lt_of_le_of_ne hs.2 fun e => hne (by rw [e, hy] at hsy; linarith)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hy0 (by rw [← hty, e, h01])
  exact ⟨s, ⟨hs.1, by linarith⟩, t, ⟨by linarith [ht.1], ht1⟩, by linarith [ht.1],
    hsy.trans hty.symm⟩

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a n : ℕ}
  {o : ManifoldOrientation J M} {e : EuclideanSpace ℝ (Fin 3) → M} {L : ProperLink J M c a}

namespace IsSlabChart

variable (h : IsSlabChart o n e L)
include h

/-- No circle of the link lies in the segments. -/
lemma exists_circle_notMem (i : Fin c) :
    ∃ s, L.circle i s ∉ e '' geometricBraid ([] : BraidWord n) := by
  by_contra! hall
  have he := h.isPositiveEmbedding
  have hL := L.isProperLinkFamily
  set φ : V → ℝ := fun y => 3 * y 0 + y 2
  set f : ℝ → ℝ := fun t => φ (invFun e (L.circle i t))
  have hf : Continuous f := by
    have hi : Continuous fun t => invFun e (L.circle i t) :=
      continuous_iff_continuousAt.2 fun t => by
        obtain ⟨y, -, hy⟩ := hall t
        exact (hy ▸ (h.seesBraidIn.contMDiffAt_invFun y).continuousAt).comp
          (hL.circle_smooth i).continuous.continuousAt
    exact (show Continuous φ by fun_prop).comp hi
  obtain ⟨s, hs, t, ht, hst, hval⟩ :=
    exists_eq_of_periodic hf fun r => by simp only [f, hL.circle_periodic i r]
  obtain ⟨_, hy, hys⟩ := hall s
  obtain ⟨_, hy', hyt⟩ := hall t
  obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨q, v, hv, rfl⟩ := mem_iUnion.1 hy'
  simp only [f, φ, ← hys, ← hyt, leftInverse_invFun he.1.injective _, BraidWord.strand_nil,
    Matrix.cons_val_zero, Matrix.cons_val] at hval
  have hpq : p = q := by
    refine Fin.ext ?_
    have h1 : ((p : ℕ) : ℝ) < (q : ℕ) + 1 := by linarith [hu.1, hu.2, hv.1, hv.2]
    have h2 : ((q : ℕ) : ℝ) < (p : ℕ) + 1 := by linarith [hu.1, hu.2, hv.1, hv.2]
    have h1' : (p : ℕ) < q + 1 := by exact_mod_cast h1
    have h2' : (q : ℕ) < p + 1 := by exact_mod_cast h2
    omega
  subst hpq
  obtain rfl : u = v := by linarith
  obtain ⟨-, k, hk⟩ := hL.circle_injective i i s t (hys.symm.trans hyt)
  have h1 : (-1 : ℝ) < k := by linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : (k : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  exact hst (by simpa using hk.symm)

/-- A map that is the identity off a compact part of the open slab of the chart and takes the
segments to a tangle takes the link to one isotopic to the link with the tangle in it. -/
theorem isIsotopic_linkOf_of_carried {X : SlabTangle n 0} {L' : ProperLink J M c a} {g : M → M}
    {K : Set V} (hK : ∀ y ∈ K, y 2 ∈ Ioo (0 : ℝ) 1) (hout : ∀ x ∉ e '' K, g x = x)
    (hcar : ∀ p, g '' (e '' (strand ([] : BraidWord n) p '' Icc 0 1)) =
      e '' (X.toFun p '' Icc 0 1))
    (hcirc : ∀ i t, L'.circle i t = g (L.circle i t))
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L'.arc i t = g (L.arc i t)) :
    L'.IsIsotopic (h.linkOf X) := by
  have hL := L.isProperLinkFamily
  have hgK : ∀ x ∉ e '' {p : V | p 2 ∈ Icc (0 : ℝ) 1}, g x = x := fun x hx =>
    hout x fun hm => hx (image_mono (fun (y : V) hy => show y 2 ∈ Icc (0 : ℝ) 1 from
      Ioo_subset_Icc_self (hK y hy)) hm)
  have hseg : ∀ p, e '' (strand ([] : BraidWord n) p '' Icc 0 1) ⊆ L.image := fun p =>
    (image_mono (subset_iUnion (fun q => strand ([] : BraidWord n) q '' Icc (0 : ℝ) 1) p)).trans
      (h.inter_slab.symm.subset.trans inter_subset_left)
  have hconn : ∀ p, IsPreconnected (e '' (strand ([] : BraidWord n) p '' Icc 0 1)) := fun p =>
    (isPreconnected_Icc.image _ (BraidWord.contDiff_strand _ p).continuous.continuousOn).image _
      h.isPositiveEmbedding.2.1.continuous.continuousOn
  have hplace : ∀ p, place e X '' (e '' (strand ([] : BraidWord n) p '' Icc 0 1)) =
      e '' (X.toFun p '' Icc 0 1) := fun p => by
    simp only [image_image]
    exact image_congr fun z hz => h.place_strand X p hz
  -- both maps take each component to the same points
  have hS : ∀ i, g '' componentSet L i = place e X '' componentSet L i := fun i => by
    have key : ∀ f f' : M → M, (∀ x ∉ e '' {p : V | p 2 ∈ Icc (0 : ℝ) 1}, f x = x) →
        (∀ x ∉ e '' {p : V | p 2 ∈ Icc (0 : ℝ) 1}, f' x = x) →
        (∀ p, f '' (e '' (strand ([] : BraidWord n) p '' Icc 0 1)) =
          f' '' (e '' (strand ([] : BraidWord n) p '' Icc 0 1))) →
        f '' componentSet L i ⊆ f' '' componentSet L i := by
      rintro f f' hf hf' hff _ ⟨x, hx, rfl⟩
      rcases h.inside_or_outside (BraidWord.componentSet_subset_image i hx) with
        ⟨p, z, hz, rfl⟩ | hx'
      · refine image_mono (BraidWord.subset_componentSet (hconn p) (hseg p)
          ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hx) ?_
        rw [← hff]
        exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨x, hx, (hf' x hx').trans (hf x hx').symm⟩
    exact Subset.antisymm (key _ _ hgK (fun x => place_of_notMem X) fun p =>
        (hcar p).trans (hplace p).symm)
      (key _ _ (fun x => place_of_notMem X) hgK fun p => (hplace p).trans (hcar p).symm)
  refine ProperLink.isIsotopic_of_range_eq (fun i => ⟨?_, ?_⟩) fun i => ⟨?_, ?_, ?_⟩
  · have := hS (Sum.inl i)
    simp only [componentSet, Sum.elim_inl, ← range_comp] at this
    show range (L'.circle i) = range fun t => place e X (L.circle i t)
    rw [show L'.circle i = fun t => g (L.circle i t) from funext (hcirc i)]
    exact this
  · obtain ⟨s, hs⟩ := h.exists_circle_notMem i
    have hev : ∀ᶠ t in 𝓝 s, L'.circle i t = (h.linkOf X).circle i t := by
      have hcl : IsClosed (e '' geometricBraid ([] : BraidWord n)) :=
        ((isCompact_iUnion fun p => isCompact_Icc.image
          (BraidWord.contDiff_strand _ p).continuous).image
            h.isPositiveEmbedding.2.1.continuous).isClosed
      filter_upwards [(hL.circle_smooth i).continuous.continuousAt.eventually_mem
        (hcl.isOpen_compl.mem_nhds hs)] with t ht
      have hns : L.circle i t ∉ e '' {p : V | p 2 ∈ Icc (0 : ℝ) 1} := fun hm =>
        ht (h.inter_slab.subset ⟨BraidWord.circle_mem_image L i t, hm⟩)
      rw [hcirc i t, hgK _ hns]
      exact (place_of_notMem X hns).symm
    refine ⟨s, s, hev.self_of_nhds, ?_⟩
    rw [show (curveVelocity J (L'.circle i) s : V) = curveVelocity J ((h.linkOf X).circle i) s by
      simp only [curveVelocity, Filter.EventuallyEq.mfderiv_eq hev]; rfl]
    exact SameRay.rfl
  · have := hS (Sum.inr i)
    simp only [componentSet, Sum.elim_inr, image_image] at this
    exact (image_congr (harc i)).trans this
  all_goals
    rw [harc i _ (by simp)]
    show _ = place e X _
    rw [h.place_of_isBoundaryPoint X ((hL.arc_boundary i _ (by simp)).2 (by simp))]
    refine hout _ fun ⟨y, _, hy⟩ => ?_
    exact (J.isBoundaryPoint_iff_not_isInteriorPoint _).1
      ((hL.arc_boundary i _ (by simp)).2 (by simp)) (hy ▸ h.seesBraidIn.isInteriorPoint y)

/-- If the carried tangle is congruent to the straight one modulo box moves of weight `2 * k`,
the link and its image are `C_k`-equivalent. -/
theorem isCkEquivalent_of_carried {k w : ℕ} (hw : 2 * k ≤ w) {X : SlabTangle n 0}
    {S : SlabTangle n 0} (hS : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, S.toFun p t = strand [] p t)
    (hX : SlabTangle.IsCongruent w X S) {L' : ProperLink J M c a}
    {g : M → M} {K : Set V} (hK : ∀ y ∈ K, y 2 ∈ Ioo (0 : ℝ) 1) (hout : ∀ x ∉ e '' K, g x = x)
    (hcar : ∀ p, g '' (e '' (strand ([] : BraidWord n) p '' Icc 0 1)) =
      e '' (X.toFun p '' Icc 0 1))
    (hcirc : ∀ i t, L'.circle i t = g (L.circle i t))
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L'.arc i t = g (L.arc i t)) :
    L'.IsCkEquivalent o k L := by
  have hstr : (h.linkOf S).IsIsotopic L := by
    refine .symm _ _ (h.isIsotopic_linkOf_of_carried (g := id) (K := ∅) (by simp)
      (fun _ _ => rfl) (fun p => ?_) (fun _ _ => rfl) fun _ _ _ => rfl)
    rw [image_id]
    exact congrArg (image e) (image_congr fun z hz => (hS p z hz).symm)
  exact .trans _ _ _ (.rel _ _ (Or.inr (h.isIsotopic_linkOf_of_carried hK hout hcar hcirc harc)))
    (.trans _ _ _ (h.isCkEquivalent_of_isCongruent hw hX) (.rel _ _ (Or.inr hstr)))

end IsSlabChart

end Canon
