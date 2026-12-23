/-
Holomorphic curves over the strip that tend to crossings have ends.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Crossings
import Canon.Lemmas.FloerAnalysis.SheetCurves.EndPoints
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct

/-!
# Curves over the strip that tend to crossings

Let a holomorphic curve over the strip tend to the crossings of two families of circles at an end of
the strip. If these are finitely many, the curve tends to a tuple of them: it is enough that its
points over the middle of the strip lie near this tuple.

## Main result

* `FloerAnalysis.TendsToCrossings.isEndOf`
-/

open Complex Filter Manifold3 Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)

noncomputable section

namespace FloerAnalysis

/-- Tuples of points near a finite set lie near the tuples of its points. -/
theorem exists_isOpen_forall_mem {S : Type*} [TopologicalSpace S] {g : ℕ} {Z : Set S}
    (hZ : Z.Finite) {W : Set (SymmetricProductSpace S g)} (hW : IsOpen W)
    (h : ∀ w : SymmetricProductSpace S g, (∀ p ∈ points w, p ∈ Z) → w ∈ W) :
    ∃ B, IsOpen B ∧ Z ⊆ B ∧
      ∀ w : SymmetricProductSpace S g, (∀ p ∈ points w, p ∈ B) → w ∈ W := by
  have := hZ.to_subtype
  have h1 (f : Fin g → Z) : ∃ u : Fin g → Set S, (∀ i, IsOpen (u i) ∧ (f i : S) ∈ u i) ∧
      univ.pi u ⊆ SymmetricProductSpace.mk ⁻¹' W :=
    isOpen_pi_iff'.1 (hW.preimage mk.continuous) (fun i => (f i : S)) (h _ fun p hp => by
      obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
      exact (f i).2)
  choose u hu huW using h1
  refine ⟨⋃ z : Z, ⋂ (f) (i) (_ : f i = z), u f i, isOpen_iUnion fun z => isOpen_iInter_of_finite
    fun f => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => (hu f i).1,
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩, fun w hw => ?_⟩
  · simp only [mem_iInter]
    intro f i hi
    have h2 := (hu f i).2
    rwa [hi] at h2
  · obtain ⟨q, rfl⟩ := mk_surjective w
    choose f hf using fun i => mem_iUnion.1 (hw (q i) (mem_points_mk.2 ⟨i, rfl⟩))
    simp only [mem_iInter] at hf
    exact huW f fun i _ => hf i f i rfl

/-- There are finitely many tuples of points of a finite set. -/
theorem finite_setOf_forall_mem_points {S : Type*} [TopologicalSpace S] {g : ℕ} {Z : Set S}
    (hZ : Z.Finite) : {w : SymmetricProductSpace S g | ∀ p ∈ points w, p ∈ Z}.Finite := by
  refine ((Set.Finite.pi' fun _ : Fin g => hZ).image SymmetricProductSpace.mk).subset fun w hw => ?_
  obtain ⟨q, rfl⟩ := mk_surjective w
  exact ⟨q, fun i => hw _ (mem_points_mk.2 ⟨i, rfl⟩), rfl⟩

/-- A surface is infinite: it has a point outside a finite set. -/
theorem exists_notMem_of_finite {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S]
    {Z : Set S} (hZ : Z.Finite) : ∃ p, p ∉ Z := by
  by_contra! h
  let κ := chartAt ℂ (Classical.arbitrary S)
  refine infinite_of_mem_nhds _ (κ.open_target.mem_nhds (mem_chart_target ℂ _)) ?_
  rw [← κ.image_source_eq_target]
  exact (hZ.subset fun p _ => h p).image κ

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {g : ℕ} {a b : Fin g → Circle → S} {N : ℂ → S → ℕ∞}

open Classical in
/-- **Curves that tend to crossings** have an end, if they are near a tuple of crossings. -/
theorem TendsToCrossings.isEndOf {l : Filter ℝ} [NeBot l] (hN : TendsToCrossings a b N l)
    (hab : (circleSet a ∩ circleSet b).Finite)
    (h : ∀ ζ ∈ verticalStrip 0 1, ∀ p, IsSheetCurveAt N (ζ, p)) {x : SymmetricProductSpace S g}
    {V : Set (SymmetricProductSpace S g)}
    (hV : ∀ w ∈ closure V, (∀ p ∈ points w, p ∈ circleSet a ∩ circleSet b) → w = x)
    (hx : ∀ᶠ t : ℝ in l, ∃ w ∈ V, ∀ p, N (1 / 2 + t * I) p = (points w).count p) :
    IsEndOf a b N l x := by
  have half_mem (t : ℝ) : (1 / 2 + t * I : ℂ) ∈ verticalStrip 0 1 := by
    simpa using add_mul_I_mem_verticalStrip (s := 1 / 2) (t := t) |>.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨t₁, w₁, -, hw₁⟩ := hx.exists
  obtain ⟨u, hu, hcount⟩ := exists_mdifferentiableOn_of_eq_count
    (isOpen_Ioo.preimage continuous_re) ((convex_Ioo 0 1).linear_preimage reLm).isPreconnected h
    (half_mem t₁) hw₁
  refine ⟨fun U hU δ hδ => ?_, fun B hB hs => ⟨1 / 2, by norm_num, ?_⟩,
    fun B hB hs => ⟨1 / 2, by norm_num, ?_⟩⟩
  · obtain hδ' | hδ' := lt_or_ge (1 / 2) δ
    · exact Eventually.of_forall fun t s hs => absurd (hs.1.trans hs.2) (by linarith)
    -- a closed neighbourhood of `x` without other tuples of crossings
    have hF := finite_setOf_forall_mem_points (g := g) hab
    have : CompactSpace (SymmetricProductSpace S g) := mk_surjective.compactSpace mk.continuous
    obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (inter_mem hU
      ((hF.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds fun h1 => h1.2 rfl))
    obtain ⟨B, hB, hZB, hBW⟩ := exists_isOpen_forall_mem (g := g) hab
      (isOpen_interior.union (hKc.union (isClosed_closure (s := V))).isOpen_compl) fun w hw => by
        obtain rfl | hne := eq_or_ne w x
        · exact Or.inl (mem_interior_iff_mem_nhds.2 hK)
        · exact Or.inr fun h1 => h1.elim (fun h2 => (hKU h2).2 ⟨hw, hne⟩) fun h2 => hne (hV w h2 hw)
    obtain ⟨p₀, hp₀⟩ := exists_notMem_of_finite hab
    have h1 := hN (Icc δ (1 - δ) ×ˢ (B ∩ {p₀}ᶜ)ᶜ)
      (isCompact_Icc.prod (hB.inter isOpen_compl_singleton).isClosed_compl.isCompact)
      fun q hq => ⟨⟨hδ.le.trans hq.1.1, by linarith [hq.1.2]⟩, fun h2 => hq.2 ⟨hZB h2, fun h3 =>
        hp₀ (h3 ▸ h2)⟩, fun h2 => by linarith [hq.1.1], fun h2 => by linarith [hq.1.2]⟩
    filter_upwards [h1, hx] with t ht ⟨w, hwV, hw⟩
    have hs {s : ℝ} (hs : s ∈ Icc δ (1 - δ)) : (s + t * I : ℂ) ∈ verticalStrip 0 1 :=
      add_mul_I_mem_verticalStrip.2 ⟨hδ.trans_le hs.1, by linarith [hs.2]⟩
    have hc {s : ℝ} (hs' : s ∈ Icc δ (1 - δ)) (p) :
        ((points (u (s + t * I))).count p : ℕ∞) = N (s + t * I) p :=
      hcount _ (hs hs') ⟨p₀, by
        rw [ht (s, p₀) ⟨hs', fun h2 => h2.2 rfl⟩]; exact ENat.zero_ne_top⟩ p
    have h2 : ∀ s ∈ Icc δ (1 - δ), u (s + t * I) ∈ interior K ∪ (K ∪ closure V)ᶜ := by
      refine fun s hs' => hBW _ fun p hp => ?_
      by_contra hpB
      exact Multiset.count_ne_zero.2 hp (Nat.cast_eq_zero.1 ((hc hs' p).trans
        (ht (s, p) ⟨hs', fun h3 => hpB h3.1⟩)))
    have h3 : 1 / 2 ∈ Icc δ (1 - δ) := ⟨hδ', by linarith⟩
    have h4 : u ((1 / 2 : ℝ) + t * I) = w := SymmetricProductSpace.ext (Multiset.ext.2 fun p =>
      Nat.cast_injective (R := ℕ∞) ((hc h3 p).trans (by rw [← hw]; norm_num)))
    have h5 : (fun s : ℝ => u (s + t * I)) '' Icc δ (1 - δ) ⊆ interior K :=
      IsPreconnected.subset_left_of_subset_union isOpen_interior
        (hKc.union (isClosed_closure (s := V))).isOpen_compl
        (disjoint_compl_right_iff_subset.2 (interior_subset.trans subset_union_left))
        (image_subset_iff.2 h2) ⟨_, mem_image_of_mem _ h3, (h2 _ h3).resolve_right fun h6 =>
          h6 (Or.inr (h4 ▸ subset_closure hwV))⟩
        (isPreconnected_Icc.image _ (hu.continuousOn.comp (by fun_prop) fun s hs' => hs hs'))
    exact fun s hs' => ⟨_, (hKU (interior_subset (h5 ⟨s, hs', rfl⟩))).1, fun p => (hc hs' p).symm⟩
  · refine (hN (Icc 0 (1 / 2) ×ˢ Bᶜ) (isCompact_Icc.prod hB.isClosed_compl.isCompact)
      fun q hq => ?_).mono fun t ht s hs p hp => ht (s, p) ⟨⟨hs.1.le, hs.2.le⟩, hp⟩
    exact ⟨⟨hq.1.1, hq.1.2.trans (by norm_num)⟩, fun h1 => hq.2 (hs h1.2), fun _ h1 => hq.2 (hs h1),
      fun h1 => by linarith [hq.1.2]⟩
  · refine (hN (Icc (1 / 2) 1 ×ˢ Bᶜ) (isCompact_Icc.prod hB.isClosed_compl.isCompact)
      fun q hq => ?_).mono fun t ht s hs p hp => ht (s, p) ⟨⟨by linarith [hs.1], hs.2.le⟩, hp⟩
    exact ⟨⟨by linarith [hq.1.1], hq.1.2⟩, fun h1 => hq.2 (hs h1.1), fun h1 => by linarith [hq.1.1],
      fun _ h1 => hq.2 (hs h1)⟩

end FloerAnalysis
