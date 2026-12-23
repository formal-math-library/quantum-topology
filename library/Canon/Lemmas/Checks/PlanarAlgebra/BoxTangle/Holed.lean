import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.HoleNetwork
import Canon.Lemmas.Planar.SimilarNetwork
import Canon.Lemmas.PlanarAlgebra.BoxTangleOperations

/-!
# The hole of an annular tangle is made a box

An annular tangle gives a tangle in the standard box with a box that has no label yet.

## Main results

* `Checks.BoxTangle.exists_isHoled`: the hole of an annular tangle can be made a box.
-/

open Set Filter Topology PlanarAlgebra PlanarAlgebraB PlanarAlgebra.LabelledAnnulusTangle

namespace PlanarAlgebra

theorem PlanarNetwork.endpoint_mem_boxUnion (M : PlanarNetwork) (x : Fin M.curves.m × Bool) :
    M.curves.endpoint x ∈ boxUnion M.size M.chart := by
  obtain ⟨i, n, h⟩ := M.ends.1 (mem_univ x)
  exact mem_iUnion_of_mem i ⟨_, standardBoxMark_mem _ n, h⟩

theorem PlanarNetwork.carrier_similar (M : PlanarNetwork) {a v : ℂ} {h : a ≠ 0} :
    (M.similar a v h).carrier = similarity a v h '' M.carrier := by
  rw [carrier, carrier, image_union, ← M.curves.support_similar, ← boxUnion_trans_similarity]
  rfl

end PlanarAlgebra

namespace Checks.BoxTangle

/-! ### The annulus and the standard box -/

section Annulus

variable {j k : ℕ} {z : ℂ}

/-- The map that makes the outer boundary of the annulus the boundary of the standard box is a
similarity. -/
theorem exists_similarity_rescale (j : ℕ) : ∃ (r : ℝ) (v : ℂ) (h : (r : ℂ) ≠ 0), 0 < r ∧
    ⇑(similarity r v h) = rescale j := by
  have h : (0 : ℝ) < ((j : ℝ) + 2)⁻¹ := by positivity
  refine ⟨_, ((j : ℝ) + 2)⁻¹ • ⟨1 / 2, 1 / 2⟩, Complex.ofReal_ne_zero.2 h.ne', h,
    funext fun z => ?_⟩
  simp only [similarity_apply, rescale, smul_add, Complex.real_smul]

/-- The coordinates of a rescaled point. -/
theorem eq_rescale_re (j : ℕ) (z : ℂ) : z.re = ((j : ℝ) + 2) * (rescale j z).re - 1 / 2 ∧
    z.im = ((j : ℝ) + 2) * (rescale j z).im - 1 / 2 := by
  have h : (j : ℝ) + 2 ≠ 0 := by positivity
  simp only [rescale, Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
    smul_eq_mul, mul_inv_cancel_left₀ h, add_sub_cancel_right, and_self]

/-- The corner of the annulus. -/
theorem rescale_corner (j : ℕ) : rescale j ⟨-1 / 2, -1 / 2⟩ = 0 := by
  rw [rescale, show (⟨-1 / 2, -1 / 2⟩ + ⟨1 / 2, 1 / 2⟩ : ℂ) = 0 by
    apply Complex.ext <;> norm_num, smul_zero]

/-- The rescaled hole. -/
theorem rescale_mem_interior (hz : z ∈ standardBox j) : rescale j z ∈ interior (standardBox k) := by
  obtain ⟨h1, h2⟩ := eq_rescale_re j z
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hz
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [show standardBox k = Icc 0 ((k : ℝ) + 1) ×ℂ Icc 0 1 from rfl, Complex.interior_reProdIm,
    interior_Icc, interior_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra h <;> nlinarith

/-- The points that lie on the boundary of the standard box when they are rescaled. -/
theorem mem_frontier_annulus_of_rescale (hz : rescale j z ∈ frontier (standardBox k)) :
    z ∈ frontier (annulus j k) ∧ z ∉ standardBox j := by
  refine ⟨?_, fun h => hz.2 (rescale_mem_interior h)⟩
  obtain ⟨h1, h2⟩ := eq_rescale_re j z
  obtain ⟨⟨⟨h3, h4⟩, h5, h6⟩, h7⟩ := (mem_frontier_standardBox' rfl).1 hz
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  refine mem_frontier_annulus.2
    (.inl ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩)
  rcases h7 with h | h | h | h
  · exact .inl (by rw [h1, h]; ring)
  · exact .inr (.inl (by rw [h1, h]))
  · exact .inr (.inr (.inl (by rw [h2, h]; ring)))
  · exact .inr (.inr (.inr (by rw [h2, h]; ring)))

/-- The annulus, seen from the standard box. -/
theorem mem_annulus_iff {j k : ℕ} {z : ℂ} :
    z ∈ annulus j k ↔ rescale j z ∈ standardBox k ∧ z ∉ interior (standardBox j) := by
  rw [show standardBox j = Icc 0 ((j : ℝ) + 1) ×ℂ Icc 0 1 from rfl, Complex.interior_reProdIm,
    interior_Icc, interior_Icc]
  rfl

/-- The origin lies on the boundary of the hole. -/
theorem zero_mem_closure_sdiff {P : Set ℂ} (h : P ∈ 𝓝 0) (j : ℕ) :
    (0 : ℂ) ∈ closure (P \ standardBox j) := by
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1 h, self_mem_nhdsWithin] with t ht ht' using ⟨ht, fun h => ht'.not_ge h.1.1⟩

end Annulus

/-! ### The tangle -/

section Network

variable {N M : PlanarNetwork} {j k : ℕ} {T P : Set ℂ}

/-- The network with the hole made a box gives a planar tangle in the standard box. -/
theorem isPlanarTangle_similar (hN : N.IsAnnularTangle j k T)
    (hs : M.curves.support = N.curves.support \ interior (standardBox j))
    (hb : boxUnion M.size M.chart ⊆ boxUnion N.size N.chart ∪ standardBox j)
    (hMN : M.curves.RunsAlong N.curves) (hP : M.curves.IsCoherent (boxUnion M.size M.chart) P)
    (h0 : (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ P) {r : ℝ} {v : ℂ} {hr0 : (r : ℂ) ≠ 0} (hr : 0 < r)
    (hv : ⇑(similarity r v hr0) = rescale j) :
    (M.similar r v hr0).IsPlanarTangle k ((M.similar r v hr0).carrier ∩ standardBox k) := by
  have hj : (j : ℝ) + 2 ≠ 0 := by positivity
  have hmark : ∀ i, rescale j (annulusOuterMark j k i) = standardBoxMark k i := fun i => by
    rw [rescale, annulusOuterMark, sub_add_cancel, inv_smul_smul₀ hj]
  have hout : ∀ i, annulusOuterMark j k i ∉ standardBox j := fun i =>
    (mem_frontier_annulus_of_rescale (hmark i ▸ standardBoxMark_mem_frontier k i)).2
  have hsupp : range (standardBoxMark k) ⊆
      (M.similar r v hr0).curves.support \ range (M.similar r v hr0).curves.endpoint := by
    rintro _ ⟨i, rfl⟩
    have h1 := hN.2.2.1 (.inr ⟨i, rfl⟩)
    have h2 : annulusOuterMark j k i ∈ M.curves.support :=
      hs ▸ ⟨h1.1, fun h => hout i (interior_subset h)⟩
    rw [← hmark i, ← hv]
    refine ⟨M.curves.support_similar ▸ mem_image_of_mem _ h2, ?_⟩
    rintro ⟨x, hx⟩
    have h3 : annulusOuterMark j k i ∈ boxUnion M.size M.chart :=
      (similarity r v hr0).injective hx ▸ M.endpoint_mem_boxUnion x
    exact (hb h3).elim (disjoint_left.1 N.interior h1) (hout i)
  refine ⟨rfl, Subset.antisymm ?_ fun z hz => ⟨?_, .inl (hsupp hz).1⟩, hsupp, fun s t ht hst => ?_,
    similarity r v hr0 '' P, ?_, _, h0, ?_⟩
  · rw [M.carrier_similar, hv]
    rintro _ ⟨h1, z, h2, rfl⟩
    obtain ⟨h3, h4⟩ := mem_frontier_annulus_of_rescale h1
    have h5 : z ∈ N.carrier := h2.elim (fun h => .inl (hs ▸ h).1) fun h =>
      .inr ((hb h).resolve_right h4)
    rcases hN.2.1.subset ⟨h3, h5⟩ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact absurd (standardBoxMark_mem i) h4
    · exact ⟨i, (hmark i).symm⟩
  · obtain ⟨i, rfl⟩ := hz
    exact standardBoxMark_mem_frontier k i
  · obtain ⟨i, hi⟩ := hst
    have h1 : M.curves.curve s t = annulusOuterMark j k i :=
      (similarity r v hr0).injective (hi.symm.trans (by rw [hv, hmark]))
    obtain ⟨s', t', ht', r', hr', h2, h3⟩ := hMN s t ht
    have h4 : deriv ((M.similar r v hr0).curves.curve s) t = _ :=
      M.curves.deriv_similar (ha := hr0) s t
    rw [h4, Complex.im_ofReal_mul, h3, Complex.smul_im, smul_eq_mul]
    exact mul_ne_zero hr.ne' (mul_ne_zero hr'.ne'
      (hN.2.2.2.1 s' t' ht' (h2 ▸ h1 ▸ .inr ⟨i, rfl⟩)))
  · exact (boxUnion_trans_similarity M.size M.chart).symm ▸ hP.similar
  · exact hv ▸ rescale_corner j

end Network

/-- Labels of boxes can be given together with the sizes of the boxes. -/
theorem exists_label {ι : Type*} {F : ℕ → Type*} {b : ℕ} (e : ι ≃ Fin b) (size : Fin b → ℕ)
    (l : ι → Sigma F) (hl : ∀ i, (l i).1 = size (e i)) :
    ∃ label : ∀ i, F (size i), ∀ i, (⟨size (e i), label (e i)⟩ : Sigma F) = l i := by
  have h : ∀ i, ∃ x : F (size i), (⟨size i, x⟩ : Sigma F) = l (e.symm i) := fun i => by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply, ← hl]
    exact ⟨_, rfl⟩
  choose label h using h
  exact ⟨label, fun i => (h (e i)).trans (congrArg l (e.symm_apply_apply i))⟩

/-- **The hole of an annular tangle can be made a box.** The region around this box is positive. -/
theorem exists_isHoled {L : ℕ → Type*} {j k : ℕ} (A : LabelledAnnulusTangle L j k) :
    ∃ (G : LabelledBoxTangle (Holed L) k) (h : G.Boxes), A.IsHoled G h ∧
      ∃ P, G.curves.IsCoherent (boxUnion G.size G.chart) P ∧ (0 : ℂ) ∈ P ∧
        (closure P ∩ G.box h).Nonempty := by
  classical
  have hN := A.isAnnularTangle
  obtain ⟨-, -, -, -, P, hP, hP1, hP0⟩ := id hN
  obtain ⟨M, e, hj, hc, he, hs, hr, hM⟩ := exists_hole_network hN hP hP0
  obtain ⟨r, v, hr0, hr1, hρ⟩ := exists_similarity_rescale j
  have hcorner : (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ P \ standardBox j := ⟨hP1, fun h => by
    have := h.1.1
    norm_num at this⟩
  have hb : boxUnion M.size M.chart ⊆ boxUnion A.size A.chart ∪ standardBox j := by
    refine iUnion_subset fun i => ?_
    obtain ⟨_ | i, rfl⟩ := e.surjective i
    · rw [hj, hc]
      exact (image_id _).subset.trans subset_union_right
    · rw [(he i).1, (he i).2]
      exact fun z hz => .inl (mem_iUnion_of_mem i.1 hz)
  have hT := isPlanarTangle_similar hN hs hb hr hM hcorner hr1 hρ
  obtain ⟨label, hl⟩ := exists_label (F := Holed L) e M.size (Option.elim · ⟨j, none⟩ fun i =>
    if h : A.chart i '' standardBox (A.size i) ⊆ annulus j k then
      LabelledBoxTangle.someLabel (A.boxLabel ⟨i, h⟩) else ⟨A.size i, none⟩) (by
    rintro (_ | i)
    · exact hj.symm
    · rw [(he i).1]
      dsimp only [Option.elim]
      split_ifs <;> rfl)
  let G : LabelledBoxTangle (Holed L) k :=
    ⟨⟨M.similar r v hr0, fun i _ => label i⟩, hT, fun _ _ => ⟨none⟩⟩
  have hbox : ∀ {i : Fin M.b} {n c}, M.size i = n → M.chart i = c →
      G.chart i '' standardBox (G.size i) = rescale j '' (c '' standardBox n) ∧
        ∀ (m : Fin (2 * n)) (m' : Fin (2 * G.size i)), (m : ℕ) = m' →
          G.chart i (standardBoxMark _ m') = rescale j (c (standardBoxMark n m)) := by
    rintro i _ _ rfl rfl
    rw [← image_comp, ← hρ]
    refine ⟨rfl, fun m m' hm => ?_⟩
    obtain rfl := Fin.ext hm
    rfl
  have hhole := hbox hj hc
  rw [show Homeomorph.refl ℂ '' standardBox j = standardBox j from image_id _] at hhole
  let h : G.Boxes := ⟨e none, hhole.1 ▸ image_subset_iff.2 fun z hz =>
    interior_subset (s := standardBox k) (rescale_mem_interior hz)⟩
  refine ⟨G, h, ⟨hl none, hhole.1, hhole.2, ?_, ?_⟩, similarity r v hr0 '' (P \ standardBox j),
    (boxUnion_trans_similarity M.size M.chart).symm ▸ hM.similar, ?_, ?_⟩
  · have h1 : G.curves.support = rescale j '' M.curves.support := hρ ▸ M.curves.support_similar
    rw [LabelledBoxTangle.strings, h1, hs, ← image_inter_preimage]
    refine congrArg _ (Set.ext fun z => ?_)
    rw [LabelledAnnulusTangle.strings, mem_inter_iff, mem_inter_iff, mem_annulus_iff,
      Set.mem_sdiff, mem_preimage]
    tauto
  · have h1 : ∀ i : A.Boxes, Disjoint (A.chart i.1 '' standardBox (A.size i.1)) (standardBox j) :=
      fun i => (box_subset_or_disjoint hN i.1).resolve_left fun h2 => by
        have h3 : A.chart i.1 0 ∈ A.chart i.1 '' standardBox (A.size i.1) :=
          mem_image_of_mem _ ⟨⟨le_rfl, by positivity⟩, le_rfl, zero_le_one⟩
        exact (mem_annulus_iff.1 (i.2 h3)).2 (h2 h3)
    have h2 : ∀ i, G.chart (e (some i)) '' standardBox (G.size (e (some i))) ⊆ standardBox k ↔
        A.chart i.1 '' standardBox (A.size i.1) ⊆ annulus j k := fun i => by
      rw [(hbox (he i).1 (he i).2).1, image_subset_iff]
      exact forall₂_congr fun z hz => (mem_annulus_iff.trans (and_iff_left fun h =>
        disjoint_left.1 i.2 hz (interior_subset h))).symm
    let σ (i : A.Boxes) : {i // i ≠ h} := ⟨⟨e (some ⟨i.1, h1 i⟩), (h2 _).2 i.2⟩, fun h3 =>
      Option.some_ne_none _ (e.injective (congrArg Subtype.val h3))⟩
    refine ⟨.ofBijective σ ⟨fun i i' hi => ?_, ?_⟩, fun i =>
      ⟨(hl (some ⟨i.1, h1 i⟩)).trans (dif_pos i.2), hbox (he _).1 (he _).2⟩⟩
    · have h3 : e (some ⟨i.1, h1 i⟩) = e (some ⟨i'.1, h1 i'⟩) := congrArg (fun i => i.1.1) hi
      exact Subtype.ext (Subtype.mk.inj (Option.some.inj (e.injective h3)))
    · rintro ⟨⟨i, hi⟩, hne⟩
      obtain ⟨_ | i, rfl⟩ := e.surjective i
      exacts [absurd rfl hne, ⟨⟨i.1, (h2 i).1 hi⟩, rfl⟩]
  · exact ⟨_, hcorner, hρ ▸ rescale_corner j⟩
  · exact ⟨similarity r v hr0 0, image_closure_subset_closure_image (similarity r v hr0).continuous
      (mem_image_of_mem _ (zero_mem_closure_sdiff (hP.mem_nhds (isClosed_boxUnion _ _) hP0) j)),
      hhole.1.superset (hρ ▸ mem_image_of_mem _ ⟨⟨le_rfl, by positivity⟩, le_rfl, zero_le_one⟩)⟩

end Checks.BoxTangle
