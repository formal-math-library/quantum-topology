/-
The class of a glued decorated cobordism.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeGlue
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingExists.Joined
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.CGP.Transport

/-!
# The class of a glued decorated cobordism

A graph joined from the graphs of two decorated cobordisms in a gluing of their bordisms carries
a class, relative to the base points of the three surfaces, with the classes of the two pieces as
pull-backs: near the seam the complement of the graph retracts onto the seam along the bicollar.
With this class the graph is a decorated cobordism, which is a gluing of the two.

## Main results

* `CGP.GluingExists.exists_class_of_finite`: a common extension of classes of the pieces.
* `CGP.GluingExists.IsJoined.exists_class`: the class.
* `CGP.GluingExists.IsJoined.exists_isGluing`: the glued decorated cobordism.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB RibbonGraphB QuantumGroup.UnrolledSl2 CategoryTheory Set Filter

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

namespace CobordismGraph

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
  (T : CobordismGraph (S := S) (S' := S') W)

/-- An inner point of a ribbon is a point of the figure, with the colour of the ribbon. -/
private theorem exists_mem_figure_of_strand (h : T.nhd.Nonempty)
    (ρ : Fin T.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ z ∈ T.figure.1, z.1 = T.chart h (T.diagram.strand ρ s) ∧
      z.2.2.2 = T.diagram.colouring.ribbon ρ := by
  rw [show T.figure.1 = _ from Prod.fst_iSup _, Set.iSup_eq_iUnion]
  exact ⟨_, mem_iUnion.2 ⟨h, (T.diagram.strand ρ s,
    (1 * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) s,
    (1 : ℝ) • T.diagram.framing ρ s + (0 : ℝ) • deriv (T.diagram.strand ρ) s,
    T.diagram.colouring.ribbon ρ),
    ⟨⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1, one_pos, 0, rfl⟩,
      T.diagram.strand_mem_openCube_of_mem_Ioo ρ hs⟩, rfl⟩, rfl, rfl⟩

/-- A point of the figure has, in its component, the middle of a ribbon of its colour. -/
private theorem exists_strand_of_mem_figure
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) :
    ∃ (h : T.nhd.Nonempty) (ρ : Fin T.diagram.graph.ribbons), ∃ s ∈ Ioo (0 : ℝ) 1,
      T.chart h (T.diagram.strand ρ s) ∈ connectedComponent z.1 ∧
      z.2.2.2 = T.diagram.colouring.ribbon ρ := by
  rw [show T.figure.1 = _ from Prod.fst_iSup _, Set.iSup_eq_iUnion] at hz
  obtain ⟨h, z₀, ⟨⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hcube⟩, rfl⟩ := mem_iUnion.1 hz
  refine ⟨h, ρ, 1 / 2, by norm_num, ?_, rfl⟩
  have hmem : MapsTo (T.diagram.strand ρ) (uIcc s (1 / 2)) T.nhd := fun t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hs (by norm_num) ht
    refine T.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, t, ht', rfl⟩), ?_⟩
    rcases eq_or_ne t s with rfl | hne
    · exact hcube
    · refine T.diagram.strand_mem_openCube_of_mem_Ioo ρ ⟨lt_of_le_of_ne ht'.1 fun e => ?_,
        lt_of_le_of_ne ht'.2 fun e => ?_⟩ <;>
      rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (by linarith [hs.1, hs.2])
  exact (isPreconnected_uIcc.image _ ((T.contMDiffOn_chart h).continuousOn.comp
    (T.diagram.strand_contDiff ρ).continuous.continuousOn hmem)).subset_connectedComponent
    ⟨s, left_mem_uIcc, rfl⟩ ⟨1 / 2, right_mem_uIcc, rfl⟩

end CobordismGraph

namespace GluingExists

section Transfer

variable {R S S₀ S₀' : DecoratedSurface r} (P : DecoratedCobordism R S)
  {X : BordismB S₀.surface S₀'.surface} (G : CobordismGraph (S := S₀) (S' := S₀') X)
  {c : relativeCohomology ℤ ↥(G.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) G.basePoints 1}
  {j : P.toBordismB.carrier → X.carrier} {ι : C(↥(P.graph.support)ᶜ, ↥(G.support)ᶜ)}
  (hι : ∀ x, (ι x : X.carrier) = j x)
  (hloop : ∀ (y : ↥(P.graph.support)ᶜ) (γ : Path y y),
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (γ.map ι.continuous) c =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ P.cohomologyClass)

include hι hloop

/-- A shared disc shows that the colour of a ribbon has minus the value of the class on its
boundary as degree. -/
theorem exists_hasDegree_of_sharesDisc {h : G.nhd.Nonempty} {ρ : Fin G.diagram.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} (hd : G.diagram.IsMeridianDisc ρ p u v)
    (hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ G.nhd)
    (hS : SharesDisc P.graph j G h ρ p u v) :
    ∃ (y : ↥(G.support)ᶜ) (γ : Path y y), G.IsCircleImage h p u v γ ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ c)
        (G.diagram.colouring.ribbon ρ) := by
  obtain ⟨h', ρ', p', u', v', hd', hn', hcol, he⟩ := hS
  obtain ⟨s, -, hp, hav, -⟩ := id hd
  obtain ⟨y, γ, hγ⟩ := G.exists_isCircleImage h (p := p) (u := u) (v := v) fun a b hab =>
    ⟨hn a b hab.le, fun hm => by
      obtain ⟨rfl, rfl⟩ := hav a b hab.le hm
      norm_num at hab⟩
  obtain ⟨s', -, hp', hav', -⟩ := id hd'
  obtain ⟨y', γ', hγ'⟩ := P.graph.exists_isCircleImage h' (p := p') (u := u') (v := v')
    fun a b hab => ⟨hn' a b hab.le, fun hm => by
      obtain ⟨rfl, rfl⟩ := hav' a b hab.le hm
      norm_num at hab⟩
  refine ⟨y, γ, hγ, ?_⟩
  rw [relativeCohomology.evalLoop_congr _ γ (γ'.map ι.continuous) (fun t => Subtype.ext ?_) c,
    hloop, ← hcol]
  · exact P.hasDegree_of_isMeridianDisc h' hd' hn' hγ'
  · rw [Path.map_coe, Function.comp_apply, hι, hγ' t, hγ t]
    exact he _ _ (Real.cos_sq_add_sin_sq _).le

/-- A component which contains the image of a point of a piece and misses the incoming end of the
piece inherits admissibility from it. -/
theorem admissible_of_piece (hj : Continuous j) (x : X.carrier) (w : P.toBordismB.carrier)
    (hw : j w ∈ connectedComponent x)
    (hin : ∀ y, j (P.toBordismB.inEnd y) ∉ connectedComponent x)
    (hfig : ∀ z ∈ P.graph.figure.1, ∃ z' ∈ G.figure.1, z'.1 = j z.1 ∧ z'.2.2.2 = z.2.2.2) :
    (∃ (y : ↥(G.support)ᶜ) (γ : Path y y), (y : X.carrier) ∈ connectedComponent x ∧
        ∀ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          c ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) (s : ℝ),
        s ∈ Ioo (0 : ℝ) 1 ∧ G.chart h (G.diagram.strand ρ s) ∈ connectedComponent x ∧
        Projective (G.diagram.colouring.ribbon ρ) := by
  have himg : ∀ w' ∈ connectedComponent w, j w' ∈ connectedComponent x := fun w' hw' =>
    connectedComponent_eq hw ▸ hj.image_connectedComponent_subset w ⟨w', hw', rfl⟩
  have hdis : Disjoint (connectedComponent w) (range P.toBordismB.inEnd) :=
    Set.disjoint_left.2 fun w' hw' ⟨y, hy⟩ => hin y (hy ▸ himg w' hw')
  rcases P.admissible w hdis with ⟨y, γ, hy, hn⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
  · refine Or.inl ⟨ι y, γ.map ι.continuous, (hι y).symm ▸ himg _ hy, fun n => ?_⟩
    rw [hloop]
    exact hn n
  · obtain ⟨z, hz, hz1, hzc⟩ := P.graph.exists_mem_figure_of_strand h ρ hs
    obtain ⟨z', hz', hz'1, hz'c⟩ := hfig z hz
    obtain ⟨h', ρ', s', hs', hmem', hcol⟩ := G.exists_strand_of_mem_figure hz'
    refine Or.inr ⟨h', ρ', s', hs', ?_, ?_⟩
    · have : z'.1 ∈ connectedComponent x := by
        rw [hz'1, hz1]
        exact himg _ hmem
      exact connectedComponent_eq this ▸ hmem'
    · rwa [← hcol, hz'c, hzc]

end Transfer

variable {R S T : DecoratedSurface r} {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
  {X : BordismB R.surface T.surface} {j₁ : M.toBordismB.carrier → X.carrier}
  {j₂ : N.toBordismB.carrier → X.carrier} {G : CobordismGraph (S := R) (S' := T) X}

/-- The first piece of the complement is closed in it. -/
private theorem isClosedEmbedding_left
    (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
    (hG : G.support = j₁ '' M.graph.support ∪ j₂ '' N.graph.support)
    {ι : C(↥(M.graph.support)ᶜ, ↥(G.support)ᶜ)} (hι : ∀ x, (ι x : X.carrier) = j₁ x) :
    Topology.IsClosedEmbedding ι ∧ range ι = Subtype.val ⁻¹' range j₁ := by
  have hj := hg.continuous_left.isClosedEmbedding hg.injective_left
  have hr : range ι = Subtype.val ⁻¹' range j₁ := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨w, (hι w).symm⟩) ?_
    rintro u ⟨w, hw⟩
    exact ⟨⟨w, fun h => u.2 (hw ▸ hG ▸ (DecoratedCobordism.apply_left_mem_iff hg w).2 h)⟩,
      Subtype.ext ((hι _).trans hw)⟩
  refine ⟨⟨Topology.IsEmbedding.of_comp ι.continuous continuous_subtype_val ?_,
    hr ▸ hj.isClosed_range.preimage continuous_subtype_val⟩, hr⟩
  rw [show Subtype.val ∘ ι = j₁ ∘ Subtype.val from funext hι]
  exact hj.isEmbedding.comp Topology.IsEmbedding.subtypeVal

/-- The second piece of the complement is closed in it. -/
private theorem isClosedEmbedding_right
    (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
    (hG : G.support = j₁ '' M.graph.support ∪ j₂ '' N.graph.support)
    {ι : C(↥(N.graph.support)ᶜ, ↥(G.support)ᶜ)} (hι : ∀ x, (ι x : X.carrier) = j₂ x) :
    Topology.IsClosedEmbedding ι ∧ range ι = Subtype.val ⁻¹' range j₂ := by
  have hj := hg.continuous_right.isClosedEmbedding hg.injective_right
  have hr : range ι = Subtype.val ⁻¹' range j₂ := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨w, (hι w).symm⟩) ?_
    rintro u ⟨w, hw⟩
    exact ⟨⟨w, fun h => u.2 (hw ▸ hG ▸ (DecoratedCobordism.apply_right_mem_iff hg w).2 h)⟩,
      Subtype.ext ((hι _).trans hw)⟩
  refine ⟨⟨Topology.IsEmbedding.of_comp ι.continuous continuous_subtype_val ?_,
    hr ▸ hj.isClosed_range.preimage continuous_subtype_val⟩, hr⟩
  rw [show Subtype.val ∘ ι = j₂ ∘ Subtype.val from funext hι]
  exact hj.isEmbedding.comp Topology.IsEmbedding.subtypeVal

/-- Classes of the two pieces of a gluing have a common extension to the complement of a graph
made of their graphs, relative to every finite set which contains the images of the two sets of
distinguished points, when the class of the first piece restricts to the class of the seam. -/
theorem exists_class_of_finite (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
    (hsupp₁ : G.support = j₁ '' M.graph.support ∪ j₂ '' N.graph.support)
    {S₁ : Set ↥(M.graph.support)ᶜ}
    {c₁ : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) S₁ 1}
    (hout : relativeCohomology.IsPullbackOn ℤ _ 1 M.toBordismB.outEnd S.cohomologyClass c₁)
    {P : Set ↥(G.support)ᶜ} (hP : P.Finite)
    (hP₁ : ∀ w ∈ S₁, ∀ u : ↥(G.support)ᶜ, (u : X.carrier) = j₁ w → u ∈ P)
    (hP₂ : ∀ z ∈ N.graph.basePoints, ∀ u : ↥(G.support)ᶜ, (u : X.carrier) = j₂ z → u ∈ P) :
    ∃ c : relativeCohomology ℤ ↥(G.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) P 1,
      relativeCohomology.IsPullbackOn ℤ _ 1 j₁ c₁ c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 j₂ N.cohomologyClass c := by
  set b := bicollar M.toBordismB N.toBordismB j₁ j₂
  have hb : Topology.IsOpenEmbedding b :=
    hg.isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      hg.injective_bicollar
  have hb0 : ∀ y, b (0, y) = j₁ (M.toBordismB.outEnd y) := hg.bicollar_zero
  have hclosed : IsClosed G.support := G.isCompact_support.isClosed
  let ι₁ : C(↥(M.graph.support)ᶜ, ↥(G.support)ᶜ) :=
    ⟨fun w => ⟨j₁ w, fun h =>
        w.2 ((DecoratedCobordism.apply_left_mem_iff hg _).1 (hsupp₁ ▸ h))⟩,
      (hg.continuous_left.comp continuous_subtype_val).subtype_mk _⟩
  let ι₂ : C(↥(N.graph.support)ᶜ, ↥(G.support)ᶜ) :=
    ⟨fun z => ⟨j₂ z, fun h =>
        z.2 ((DecoratedCobordism.apply_right_mem_iff hg _).1 (hsupp₁ ▸ h))⟩,
      (hg.continuous_right.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨hce₁, hr₁⟩ := isClosedEmbedding_left hg hsupp₁ (ι := ι₁) fun _ => rfl
  obtain ⟨hce₂, hr₂⟩ := isClosedEmbedding_right hg hsupp₁ (ι := ι₂) fun _ => rfl
  -- the points joined to the seam outside the graph along the bicollar
  set U : Set (ℝ × S.surface.carrier) :=
    {q | ∀ t : unitInterval, b ((1 - (t : ℝ)) * q.1, q.2) ∉ G.support}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    exact isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (q : ℝ × S.surface.carrier) (t : unitInterval) =>
        b ((1 - (t : ℝ)) * q.1, q.2) ∉ G.support)
      (fun t _ => ((hb.continuous.comp (f := fun z : (ℝ × S.surface.carrier) × unitInterval =>
          ((1 - (z.2 : ℝ)) * z.1.1, z.1.2)) (by fun_prop)).continuousAt
        (x := (q, t))).preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds (hq t)))
      |>.mono fun z hz t => hz t (mem_univ t)
  let B : Set ↥(G.support)ᶜ := Subtype.val ⁻¹' (b '' U)
  let inv : C(B, ℝ × S.surface.carrier) :=
    ⟨fun x => hb.isEmbedding.toHomeomorph.symm ⟨x.1.1, image_subset_range _ _ x.2⟩,
      hb.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hinv : ∀ x : B, b (inv x) = x.1.1 := fun x =>
    congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hinvU : ∀ x : B, inv x ∈ U := fun x => by
    obtain ⟨q, hq, he⟩ := x.2
    rwa [← hb.injective (he.trans (hinv x).symm)]
  let H : C(unitInterval × B, ↥(G.support)ᶜ) :=
    ⟨fun z => ⟨b ((1 - (z.1 : ℝ)) * (inv z.2).1, (inv z.2).2), hinvU z.2 z.1⟩,
      (hb.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hπmem : ∀ x : B, (inv x).2 ∉ MarkedPoint.pt '' S.marks := fun x hx => by
    refine (hinvU x 1) ?_
    rw [show ((1 : ℝ) - ((1 : unitInterval) : ℝ)) * (inv x).1 = 0 by simp, hb0,
      Set.ext_iff.1 hsupp₁, DecoratedCobordism.apply_left_mem_iff hg,
      M.graph.outEnd_mem_support_iff]
    exact hx
  let π : C(B, ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
    ⟨fun x => ⟨(inv x).2, hπmem x⟩, (continuous_snd.comp inv.continuous).subtype_mk _⟩
  obtain ⟨ιM, hιM, hvM, hcM⟩ := hout
  obtain ⟨ιN, hιN, hvN, hcN⟩ := N.restrict_in
  have hseam : ∀ y, j₁ (M.toBordismB.outEnd y) = j₂ (N.toBordismB.inEnd y) := fun y =>
    (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hm₁ : MapsTo ι₁ S₁ P := fun w hw => hP₁ w hw _ rfl
  have hm₂ : MapsTo ι₂ N.graph.basePoints P := fun z hz => hP₂ z hz _ rfl
  obtain ⟨c, hc₁, hc₂⟩ := relativeCohomology.exists_map_eq_of_seam (S := P)
    hce₁ hce₂ hm₁ hm₂ (by
      rw [hr₁, hr₂, ← preimage_union, hg.range_union, preimage_univ])
    (fun x y h => by
      have := hP.to_subtype
      exact eq_of_joined_of_totallyDisconnectedSpace x y h) ιM ιN
    (fun y => Subtype.ext (by
      show j₁ (ιM y) = j₂ (ιN y)
      rw [hvM, hvN]; exact hseam y))
    ((hb.isOpenMap U hU).preimage continuous_subtype_val) (by
      rw [hr₁, hr₂]
      rintro x ⟨⟨w, hw⟩, ⟨z, hz⟩⟩
      obtain ⟨y, rfl, -⟩ := (hg.eq_iff w z).1 (hw.trans hz.symm)
      refine ⟨(0, y), fun t => ?_, (hb0 y).trans hw⟩
      rw [mul_zero, hb0, show j₁ (M.toBordismB.outEnd y) = _ from hw]
      exact x.2)
    H (fun x => Subtype.ext (by simp [H, hinv]))
    π (fun x => Subtype.ext (by
      show b _ = j₁ (ιM (π x))
      rw [hvM, ← hb0]
      simp [π]))
    (fun x hx t => by
      rw [hr₁] at hx ⊢
      show b _ ∈ range j₁
      rw [hg.bicollar_mem_range_left_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [t.2.2])
        ((hg.bicollar_mem_range_left_iff _).1 (show b (inv x) ∈ range j₁ by rw [hinv]; exact hx)))
    (fun x hx t => by
      rw [hr₂] at hx ⊢
      show b _ ∈ range j₂
      rw [hg.bicollar_mem_range_right_iff]
      exact mul_nonneg (by linarith [t.2.2])
        ((hg.bicollar_mem_range_right_iff _).1 (show b (inv x) ∈ range j₂ by rw [hinv]; exact hx)))
    (fun x hx hx' t => by
      rw [hr₁] at hx
      rw [hr₂] at hx'
      have h0 : (inv x).1 = 0 :=
        le_antisymm ((hg.bicollar_mem_range_left_iff _).1
            (show b (inv x) ∈ range j₁ by rw [hinv]; exact hx))
          ((hg.bicollar_mem_range_right_iff _).1
            (show b (inv x) ∈ range j₂ by rw [hinv]; exact hx'))
      refine Subtype.ext (Eq.trans ?_ (hinv x))
      show b _ = b (inv x)
      rw [show (1 - (t : ℝ)) * (inv x).1 = (inv x).1 by rw [h0, mul_zero]])
    (T := Subtype.val ⁻¹' range S.base) hιM hιN
    (fun y hy => by
      rcases hy with ⟨s, hs, e⟩ | ⟨s, -, e⟩
      · rw [hvN] at e
        have h2 : s = y.1 := (Prod.ext_iff.1 (N.toBordismB.injective_inCollar e)).2
        show y.1 ∈ range S.base
        exact h2 ▸ hs
      · rw [hvN] at e
        exact absurd e fun h =>
          disjoint_left.1 N.toBordismB.disjoint_range ⟨_, rfl⟩ ⟨_, h⟩)
    (fun y y' e => Subtype.ext (Prod.ext_iff.1 (N.toBordismB.injective_inCollar
      (((hvN y).symm.trans (congrArg Subtype.val e)).trans (hvN y')))).2)
    c₁ N.cohomologyClass (hcM.trans hcN.symm)
  exact ⟨c, ⟨ι₁, hm₁, fun _ => rfl, hc₁⟩, ι₂, hm₂, fun _ => rfl, hc₂⟩

/-- **The glued class**: a class of the complement of a joined graph, relative to the base points
of the three surfaces, whose pull-backs are the classes of the two pieces. -/
theorem IsJoined.exists_class (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
    (hG : IsJoined M N j₁ j₂ G) :
    ∃ c : relativeCohomology ℤ ↥(G.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (G.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S.base)) 1,
      relativeCohomology.IsPullbackOn ℤ _ 1 j₁ M.cohomologyClass c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 j₂ N.cohomologyClass c := by
  refine exists_class_of_finite hg hG.support M.restrict_out ?_ ?_ ?_
  · exact ((((finite_range R.base).image _).union ((finite_range T.base).image _)).preimage
      Subtype.val_injective.injOn).union
      (((finite_range S.base).image _).preimage Subtype.val_injective.injOn)
  · rintro w (⟨y, hy, e⟩ | ⟨y, hy, e⟩) u hu
    · exact Or.inl (Or.inl ⟨y, hy, ((hg.apply_inEnd y).symm.trans (congrArg j₁ e)).trans hu.symm⟩)
    · exact Or.inr ⟨y, hy, (congrArg j₁ e).trans hu.symm⟩
  · rintro z (⟨y, hy, e⟩ | ⟨y, hy, e⟩) u hu
    · exact Or.inr ⟨y, hy, (((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg j₂ e)).trans hu.symm⟩
    · exact Or.inl (Or.inr
        ⟨y, hy, ((hg.apply_outEnd y).symm.trans (congrArg j₂ e)).trans hu.symm⟩)

/-- **The glued cobordism** of a joined graph. -/
theorem IsJoined.exists_isGluing (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
    (hG : IsJoined M N j₁ j₂ G) : ∃ Y : DecoratedCobordism R T, M.IsGluing N Y := by
  obtain ⟨c, hp₁, hp₂⟩ := hG.exists_class hg
  obtain ⟨ι₁, hι₁, hv₁, hc₁⟩ := id hp₁
  obtain ⟨ι₂, hι₂, hv₂, hc₂⟩ := id hp₂
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  have hκ : MapsTo (ContinuousMap.id ↥(G.support)ᶜ) G.basePoints
      (G.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S.base)) :=
    fun x hx => Or.inl hx
  set cls := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (ContinuousMap.id ↥(G.support)ᶜ) hκ c with hcls
  have hloop₁ : ∀ (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          (γ.map ι₁.continuous) cls =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          M.cohomologyClass := fun y γ => by
    rw [hcls, relativeCohomology.evalLoop_map, ← hc₁, relativeCohomology.evalLoop_map]
    exact relativeCohomology.evalLoop_congr _ _ _ (fun _ => rfl) _
  have hloop₂ : ∀ (y : ↥(N.graph.support)ᶜ) (γ : Path y y),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          (γ.map ι₂.continuous) cls =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          N.cohomologyClass := fun y γ => by
    rw [hcls, relativeCohomology.evalLoop_map, ← hc₂, relativeCohomology.evalLoop_map]
    exact relativeCohomology.evalLoop_congr _ _ _ (fun _ => rfl) _
  have hin : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      X.inEnd R.cohomologyClass cls := by
    obtain ⟨ι, hι, hv, hc⟩ := M.restrict_in
    have hm : MapsTo (ι₁.comp ι) (Subtype.val ⁻¹' range R.base) G.basePoints := fun x hx =>
      Or.inl ⟨x, hx, by
        show _ = (ι₁ (ι x) : X.carrier)
        rw [hv₁, hv, hg.apply_inEnd]⟩
    refine ⟨ι₁.comp ι, hm, fun x => ?_, ?_⟩
    · show (ι₁ (ι x) : X.carrier) = _
      rw [hv₁, hv, hg.apply_inEnd]
    · rw [hcls, relativeCohomology.map_map ℤ _ 1 _ _ hκ hm _ (fun x hx => Or.inl (hm hx)), ← hc,
        ← hc₁, relativeCohomology.map_map ℤ _ 1 ι₁ ι hι₁ hι _ (fun x hx => Or.inl (hm hx))]
      rfl
  have hout : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      X.outEnd T.cohomologyClass cls := by
    obtain ⟨ι, hι, hv, hc⟩ := N.restrict_out
    have hm : MapsTo (ι₂.comp ι) (Subtype.val ⁻¹' range T.base) G.basePoints := fun x hx =>
      Or.inr ⟨x, hx, by
        show _ = (ι₂ (ι x) : X.carrier)
        rw [hv₂, hv, hg.apply_outEnd]⟩
    refine ⟨ι₂.comp ι, hm, fun x => ?_, ?_⟩
    · show (ι₂ (ι x) : X.carrier) = _
      rw [hv₂, hv, hg.apply_outEnd]
    · rw [hcls, relativeCohomology.map_map ℤ _ 1 _ _ hκ hm _ (fun x hx => Or.inl (hm hx)), ← hc,
        ← hc₂, relativeCohomology.map_map ℤ _ 1 ι₂ ι hι₂ hι _ (fun x hx => Or.inl (hm hx))]
      rfl
  have hfig₁ : ∀ z ∈ M.graph.figure.1,
      ∃ z' ∈ G.figure.1, z'.1 = j₁ z.1 ∧ z'.2.2.2 = z.2.2.2 :=
    fun z hz => ⟨_, (hG.points.ge (Or.inl ⟨z, hz, rfl⟩)).1, rfl, rfl⟩
  have hfig₂ : ∀ z ∈ N.graph.figure.1,
      ∃ z' ∈ G.figure.1, z'.1 = j₂ z.1 ∧ z'.2.2.2 = z.2.2.2 :=
    fun z hz => ⟨_, (hG.points.ge (Or.inr ⟨z, hz, rfl⟩)).1, rfl, rfl⟩
  let Y : DecoratedCobordism R T :=
    { toBordismB := X
      graph := G
      cohomologyClass := cls
      restrict_in := hin
      restrict_out := hout
      compatible := fun ρ => by
        obtain ⟨h, p, u, v, hd, hn, hS | hS⟩ := hG.meridian ρ
        · obtain ⟨y, γ, hγ, hdeg⟩ := exists_hasDegree_of_sharesDisc M G hv₁ hloop₁ hd hn hS
          exact ⟨h, p, u, v, y, γ, hd, hn, hγ, hdeg⟩
        · obtain ⟨y, γ, hγ, hdeg⟩ := exists_hasDegree_of_sharesDisc N G hv₂ hloop₂ hd hn hS
          exact ⟨h, p, u, v, y, γ, hd, hn, hγ, hdeg⟩
      weight := M.weight + N.weight -
        β.maslovIndexB (M.toBordismB.pushLagrangian R.lagrangian) S.lagrangian
          (N.toBordismB.pullLagrangian T.lagrangian)
      admissible := fun x hx => by
        by_cases hM : ∃ w, j₁ w ∈ connectedComponent x
        · obtain ⟨w, hw⟩ := hM
          exact admissible_of_piece M G hv₁ hloop₁ hg.continuous_left x w hw
            (fun y hy => Set.disjoint_left.1 hx hy ⟨y, (hg.apply_inEnd y).symm⟩) hfig₁
        · obtain ⟨z, hz⟩ := (hg.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂).resolve_left
            fun ⟨w, hw⟩ => hM ⟨w, hw.symm ▸ mem_connectedComponent⟩
          exact admissible_of_piece N G hv₂ hloop₂ hg.continuous_right x z
            (hz.symm ▸ mem_connectedComponent)
            (fun y hy => hM ⟨_, ((hg.eq_iff (M.toBordismB.outEnd y) (N.toBordismB.inEnd y)).2
              ⟨y, rfl, rfl⟩).symm ▸ hy⟩) hfig₂ }
  exact ⟨Y, j₁, j₂, hg, hG.support, hG.points, hG.squares,
    ⟨c, hp₁, hp₂, ⟨ContinuousMap.id _, hκ, fun _ => rfl, rfl⟩⟩, β, hβ, rfl⟩

end GluingExists

end CGP
