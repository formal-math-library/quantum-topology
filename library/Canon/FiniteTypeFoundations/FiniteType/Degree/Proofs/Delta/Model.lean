/-
A clasper in the window which moves the lines to a realised word.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.PureBraid.RealisedMove
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.Clasper.DiskLeafNormal.Leaves
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Puncture
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationBrunnian

/-!
# The model of a delta move

A tree clasper with `N` nodes which realises a word on `N + 2` slots has as many disc-leaves,
each crossed by one line.  With its discs opened into leaves it is a connected clasper with `N`
nodes in the window off the lines, a Y-graph for `N = 1`, and the map which carries out its
surgery moves the lines onto the strands of the word.

## Main results

* `FiniteTypeFoundations.exists_windowModel`.
-/

open Set Metric Topology
open Clasper (GraphClasper IsAtlas holedEquiv holedLeaf endConstituent endSlot slotRot slotDir
  stdAnnulus stdBand stdTube leafDomain chartDomain opensLift)
open Canon.SlabTangle (slot slotBox IsRealised)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- An inner point of the box is a point of the window. -/
theorem interior_slotBox_subset {m : ℕ} : interior (slotBox m) ⊆ window m := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have key : ∀ i : Fin 3, ∀ a : ℝ, |a| < r →
      x + EuclideanSpace.single i a ∈ slotBox m := fun i a ha => interior_subset (hball (by
    rw [mem_ball, dist_self_add_left, PiLp.norm_single]
    exact ha))
  have hr2 : |r / 2| < r := by rw [abs_of_pos (by linarith)]; linarith
  have hr2' : |-(r / 2)| < r := by rwa [abs_neg]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := (key 0 _ hr2').1.1
    simp at this
    linarith
  · have := (key 0 _ hr2).1.2
    simp at this
    linarith
  · have := (key 1 _ hr2').2.1.1
    simp at this
    linarith
  · have := (key 1 _ hr2).2.1.2
    simp at this
    linarith
  · have := (key 2 _ hr2').2.2.1
    simp at this
    linarith
  · have := (key 2 _ hr2).2.2.2
    simp at this
    linarith

/-- A point of the box off the slots is off the lines. -/
theorem lineCoord_ne_zero_of_notMem_slot {m : ℕ} {x : Space} (hx : x ∈ interior (slotBox m))
    {p : Fin m}
    (h : x ∉ slot p) : lineCoord p x ≠ 0 := fun e => h <| by
  obtain ⟨h0, h1, h2⟩ := interior_slotBox_subset hx
  refine ⟨x 2, ⟨h2.1.le, h2.2.le⟩, ?_⟩
  have e0 : x 0 - ((p : ℝ) + 1) = 0 := congrArg Complex.re e
  have e1 : x 1 = 0 := congrArg Complex.im e
  ext i
  fin_cases i <;> simp [Canon.BraidWord.strand, Canon.BraidWord.strandX,
    Canon.BraidWord.strandY] <;> linarith

/-- The point of the standard annulus at which it meets the band. -/
theorem annulus_band_point :
    ((0 : ℝ), (2 : ℂ)) ∈ stdAnnulus ∧ slotRot 0 ((0 : ℝ), (2 : ℂ)) = ((0 : ℝ), (2 : ℂ)) ∧
      ((0 : ℝ), (2 : ℂ)) ∈ stdBand := by
  refine ⟨⟨⟨rfl, by norm_num, fun k => ?_⟩, by norm_num⟩, ?_, rfl, by norm_num, by norm_num,
    by norm_num⟩
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, slotDir, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · simp [slotRot, slotDir]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) 1 M]

/-- **Disc-leaves opened into leaves keep a tree connected.** -/
theorem isConnected_holed {o : Manifold.Orientation (𝓡 3) M} {γ γ' : Set M}
    {G : GraphClasper o γ} (hT : G.IsTree)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {L : Fin (G.numLeaves + G.numDiskLeaves) → Set M}
    {ξ : Fin (G.numLeaves + G.numDiskLeaves) ⊕ Fin 0 ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ' L (fun i : Fin 0 => i.elim0) G.node G.edge
      ((holedEquiv (Fin G.numNodes × Fin 3)).trans ends) twist ξ) :
    IsConnected ((⋃ l, L l) ∪ (⋃ d : Fin 0, (fun i : Fin 0 => (i.elim0 : Set M)) d) ∪
      (⋃ v, G.node v) ∪ ⋃ e, G.edge e) := by
  set A := (⋃ v, G.node v) ∪ ⋃ e, G.edge e with hA
  have hAc : IsConnected A := by
    have : SimplyConnectedSpace A := hT.2
    exact isConnected_iff_connectedSpace.2 inferInstance
  obtain ⟨h1, -, h3, -, -, h6, -⟩ := h
  have hL : ∀ l, IsPreconnected (L l) ∧ (L l ∩ A).Nonempty := fun l => by
    rw [h3 l]
    refine ⟨Clasper.isPreconnected_stdAnnulus.image _ ((h1 (Sum.inl l)).continuousOn.mono
      (Clasper.stdPiece_subset_chartDomain (Sum.inl l))), ξ (Sum.inl l) (0, 2),
      mem_image_of_mem _ annulus_band_point.1, Or.inr (mem_iUnion.2 ⟨_, (h6 (Sum.inl l)).ge ?_⟩)⟩
    exact mem_image_of_mem _ ⟨_, annulus_band_point.2.2, annulus_band_point.2.1⟩
  have : IsPreconnected (⋃ o : Option (Fin (G.numLeaves + G.numDiskLeaves)),
      o.elim A fun l => L l ∪ A) := by
    refine isPreconnected_iUnion (hAc.nonempty.imp fun a ha => mem_iInter.2 fun o => ?_)
      fun o => ?_
    · rcases o with _ | l
      exacts [ha, Or.inr ha]
    · rcases o with _ | l
      exacts [hAc.isPreconnected, (hL l).1.union' (hL l).2 hAc.isPreconnected]
  refine ⟨hAc.nonempty.mono fun a ha => ?_, ?_⟩
  · rcases ha with ha | ha
    exacts [Or.inl (Or.inr ha), Or.inr ha]
  · convert this using 1
    ext a
    simp only [iUnion_of_empty, union_empty, mem_union, mem_iUnion, hA]
    constructor
    · rintro ((⟨l, hl⟩ | hv) | he)
      exacts [⟨some l, Or.inl hl⟩, ⟨none, Or.inl (mem_iUnion.2 hv)⟩,
        ⟨none, Or.inr (mem_iUnion.2 he)⟩]
    · rintro ⟨_ | l, ha⟩
      · rcases ha with hv | he
        exacts [Or.inl (Or.inr (mem_iUnion.1 hv)), Or.inr (mem_iUnion.1 he)]
      · rcases ha with hl | hv | he
        exacts [Or.inl (Or.inl ⟨l, hl⟩), Or.inl (Or.inr (mem_iUnion.1 hv)),
          Or.inr (mem_iUnion.1 he)]

/-- A map of three-space which carries out surgery along framed tori reglues them topologically. -/
theorem isTopologicalRegluing_of_isTubeExchange {ι : Type} {o : Manifold.Orientation (𝓡 3) Space}
    {κ ν : ι → ℝ × ℂ → Space} {F : Space → Space} (hκ : Clasper.IsFramedTubes o κ)
    (h : Clasper.IsTubeExchange o κ ν F) : IsTopologicalRegluing κ F ν := by
  obtain ⟨h1, h2, -, h4, -, h6, h7, h8, h9⟩ := h
  have hC : IsOpen (GraphClasper.tubeCores κ)ᶜ := hκ.isCompact_tubeCores.isClosed.isOpen_compl
  refine ⟨.of_continuous_injective_isOpenMap h1.continuousOn.domRestrict h2.injective
    fun V hV => ?_, isOpenSolidTori_of_injective
    (fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩)
    (fun x => (h4 x).continuousOn) h6, h7, h8, h9⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
  rw [image_domRestrict]
  exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hO.inter hC)
    (h1.continuousOn.mono inter_subset_right) (h2.mono inter_subset_right)

/-- **The model.** A realised word on `N + 2` slots is, up to a diffeomorphism fixed outside
the box, what surgery along a connected clasper with `N` nodes in the window off the lines makes of
the lines; its solid tori keep a distance from the lines. -/
theorem exists_windowModel {N : ℕ} {w : Canon.BraidWord (N + 2)} (h : IsRealised N w) :
    ∃ (G : GraphClasper ((Manifold.Orientation.euclidean 3).restrictOpens (punctured (N + 2)))
        (∅ : Set (punctured (N + 2)))) (U : Set (punctured (N + 2)))
      (κ : Fin G.numEdges × Bool → ℝ × ℂ → punctured (N + 2)),
      (IsConnected G.carrier ∧ G.numNodes = N ∧ (0 < N → G.IsAllowable) ∧ (N = 1 → G.IsYGraph)) ∧
        G.IsSurgeryTube U κ ∧
      (∃ R ∈ Ioc (0 : ℝ) (1 / 2), ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ∀ p : Fin (N + 2),
        R ≤ ‖lineCoord p (κ i q : Space)‖) ∧
      ∃ (f : Space → Space) (ν : Fin G.numEdges × Bool → ℝ × ℂ → Space)
        (Φ : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space),
        IsTopologicalRegluing (fun i q => (κ i q : Space)) f ν ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (GraphClasper.tubeCores fun i q => (κ i q : Space))ᶜ ∧
        (∀ x ∉ GraphClasper.tubeCores fun i q => (κ i q : Space),
          0 < (fderiv ℝ f x).det) ∧
        (∃ C, IsCompact C ∧ C ⊆ window (N + 2) ∧ ∀ x ∉ C, f x = x) ∧
        (∀ i, MapsTo (ν i) (univ ×ˢ ball 0 1) (window (N + 2))) ∧
        (∀ x ∉ slotBox (N + 2), Φ x = x) ∧
        ∀ p : Fin (N + 2), f '' slot p = Φ '' (Canon.BraidWord.strand w p '' Icc (-1) 2) := by
  obtain ⟨μ, hμ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  obtain ⟨G, f, U, κ, ν, Φ, hT, -, -, hdeg, hU, hUbox, ⟨C, hC, hCU, hfC⟩, hex, hΦ, hslot⟩ :=
    IsRealised.exists_simple_surgery (N := N) _ hμ Clasper.ModelBridge.backModel_axis
      Clasper.ModelBridge.forthModel h
  obtain ⟨ends, twist, χ, hχ, rfl, hκ⟩ := id hU
  obtain ⟨η, hη, hηim, hηtube, hηF⟩ := hχ.exists_isAtlas_crossings_le
  have hA := hη.holed (fun d => rfl) hηF
  let N' := ⋃ c, (η ∘ holedEquiv (Fin G.numNodes)) c '' chartDomain c
  have hN'U : N' ⊆ ⋃ c, χ c '' chartDomain c := by
    refine iUnion_subset fun c => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨holedEquiv _ c, (hηim _) ▸
      mem_image_of_mem _ (Clasper.chartDomain_subset_holedEquiv c hp)⟩
  have hN'p : N' ⊆ (punctured (N + 2)) := fun z hz => by
    have hzi := hUbox (hN'U hz)
    exact mem_punctured.2 ⟨interior_slotBox_subset hzi, fun p =>
      lineCoord_ne_zero_of_notMem_slot hzi fun hm =>
        hA.notMem_of_noDiskLeaf hz (mem_iUnion.2 ⟨p, hm⟩)⟩
  have hA₀ : IsAtlas (Manifold.Orientation.euclidean 3) (∅ : Set Space)
      (holedLeaf G.leaf G.diskLeaf fun d => η (Sum.inr (Sum.inl d)) '' Clasper.discHole)
      (fun i : Fin 0 => i.elim0) G.node G.edge ((holedEquiv (Fin G.numNodes × Fin 3)).trans ends)
      twist (η ∘ holedEquiv (Fin G.numNodes)) := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, -⟩ := hA
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun _ _ _ => id, fun _ _ _ => id, fun d => d.elim0⟩
  let G₀ : GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set Space) :=
    { numLeaves := G.numLeaves + G.numDiskLeaves
      numDiskLeaves := 0
      numNodes := G.numNodes
      numEdges := G.numEdges
      leaf := holedLeaf G.leaf G.diskLeaf fun d => η (Sum.inr (Sum.inl d)) '' Clasper.discHole
      diskLeaf := fun i => i.elim0
      node := G.node
      edge := G.edge
      exists_atlas' := ⟨_, _, _, hA₀⟩ }
  have hU₀ : G₀.IsSurgeryTube N' κ := by
    refine ⟨_, _, _, hA₀, rfl, fun x t v hv => ?_⟩
    show κ (ends (holedEquiv _ x)) (t, v) = η (holedEquiv _ (endConstituent x)) _
    rw [hκ _ t v hv, ← hηtube _ t v hv, Clasper.endConstituent_holedEquiv,
      Clasper.endSlot_holedEquiv]
  have hκp : ∀ i t v, ‖v‖ ≤ 1 → κ i (t, v) ∈ (punctured (N + 2)) := fun i t v hv =>
    hN'p (hU₀.apply_mem i t hv)
  have hlift : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ((opensLift (punctured (N + 2)) (κ i) q : punctured (N + 2)) : Space) = κ i q := fun i q hq =>
    Function.invFun_eq ⟨⟨_, hκp i q.1 q.2 (mem_ball_zero_iff.1 hq.2).le⟩, rfl⟩
  have hκf := hU₀.isFramedTubes
  -- the distance from the lines
  obtain ⟨R, hR, hfar⟩ : ∃ R ∈ Ioc (0 : ℝ) (1 / 2), ∀ i t v, ‖v‖ ≤ 1 → ∀ p : Fin (N + 2),
      R ≤ ‖lineCoord p (κ i (t, v))‖ := by
    let T : Set Space := ⋃ i, κ i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)
    have hTc : IsCompact T := isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((hκf.2.1 i).continuousOn.mono (prod_mono (subset_univ _) Subset.rfl))
    have hmem : ∀ i t v, ‖v‖ ≤ 1 → κ i (t, v) ∈ T := fun i t v hv => by
      have hper : Function.Periodic (fun t => κ i (t, v)) (2 * Real.pi) := fun s =>
        (hκf.2.2.2 i i _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _
          ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2 ⟨rfl, rfl, by
            push_cast
            rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
      obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
      exact mem_iUnion.2 ⟨i, (s, v), ⟨Ico_subset_Icc_self hs, mem_closedBall_zero_iff.2 hv⟩,
        e.symm⟩
    have hTp : ∀ x ∈ T, x ∈ (punctured (N + 2)) := fun x hx => by
      obtain ⟨i, ⟨t, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hx
      exact hκp i t v (mem_closedBall_zero_iff.1 hv)
    have hpos : ∀ p : Fin (N + 2), ∃ c > (0 : ℝ), ∀ x ∈ T, c ≤ ‖lineCoord p x‖ := fun p => by
      rcases T.eq_empty_or_nonempty with hT0 | hT0
      · exact ⟨1, one_pos, fun x hx => by simp [hT0] at hx⟩
      obtain ⟨x₀, hx₀, hmin⟩ := hTc.exists_isMinOn hT0 (continuous_lineCoord p).norm.continuousOn
      exact ⟨_, norm_pos_iff.2 ((mem_punctured.1 (hTp x₀ hx₀)).2 p),
        fun x hx => isMinOn_iff.1 hmin x hx⟩
    choose c hc hcT using hpos
    refine ⟨min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty c), ⟨?_, min_le_left _ _⟩,
      fun i t v hv p => le_trans ?_ (hcT p _ (hmem i t v hv))⟩
    · exact lt_min (by norm_num) ((Finset.lt_inf'_iff _).2 fun p _ => hc p)
    · exact (min_le_right _ _).trans (Finset.inf'_le c (Finset.mem_univ p))
  have hcores : GraphClasper.tubeCores (fun i q => ((opensLift (punctured (N + 2)) (κ i) q :
      (punctured (N + 2))) : Space)) = GraphClasper.tubeCores κ := by
    simp only [GraphClasper.tubeCores]
    exact iUnion_congr fun i => congrArg range
      (funext fun t => hlift i (t, 0) ⟨trivial, mem_ball_self one_pos⟩)
  refine ⟨G₀.restrictOpens (punctured (N + 2)) (hU₀.exists_isAtlas_of_subset hN'p), _, _, ?_,
    hU₀.restrictOpens hN'p, ⟨R, hR, fun i q hq p => ?_⟩, f, ν, Φ, ?_, ?_, fun x hx => ?_,
    ⟨C, hC, hCU.trans (hUbox.trans interior_slotBox_subset), hfC⟩, ?_, hΦ, hslot⟩
  · have e : G.numNodes + 1 = N + 1 := hdeg
    have hn : G.numNodes = N := by omega
    have hc : IsConnected G₀.carrier := isConnected_holed hT hA₀
    have hcl : IsConnected (G₀.restrictOpens (punctured (N + 2))
        (hU₀.exists_isAtlas_of_subset hN'p)).carrier := by
      rw [Clasper.GraphClasper.carrier_restrictOpens]
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := hc.nonempty
        exact ⟨⟨y, hN'p (hU₀.carrier_subset_tube hy)⟩, hy⟩
      · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        refine (congrArg IsPreconnected (image_preimage_eq_of_subset fun y hy => ?_)).mpr
          hc.isPreconnected
        exact ⟨⟨y, hN'p (hU₀.carrier_subset_tube hy)⟩, rfl⟩
    refine ⟨hcl, hn, fun hN => (GraphClasper.isAllowable_iff_of_isConnected hcl).2
      ⟨rfl, hN.trans_eq hn.symm⟩, fun hN => ⟨hn.trans hN, ?_, rfl, hcl⟩⟩
    show G.numLeaves + G.numDiskLeaves = 3
    rw [hT.numLeaves_add_numDiskLeaves]
    omega
  · rw [hlift i q hq]
    exact hfar i q.1 q.2 (mem_ball_zero_iff.1 hq.2).le p
  · obtain ⟨g1, g2, g3, g4, g5⟩ := isTopologicalRegluing_of_isTubeExchange hU.isFramedTubes hex
    refine ⟨hcores ▸ g1, g2, hcores ▸ g3, hcores ▸ g4, fun x t θ r hr => ?_⟩
    exact (congrArg f (hlift x (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      ⟨trivial, mem_ball_zero_iff.2 (by
        simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2)⟩)).trans
      (g5 x t θ r hr)
  · exact hcores.symm ▸ hex.1
  · replace hx : x ∉ GraphClasper.tubeCores κ := fun hm => hx (hcores.symm ▸ hm)
    exact Manifold.Orientation.det_pos_of_preservesAt_euclidean (hex.2.2.1 x hx)
  · intro i q hq
    have hreg := isTopologicalRegluing_of_isTubeExchange hU.isFramedTubes hex
    by_contra hw
    have hCw : ∀ x, x ∈ GraphClasper.tubeCores κ → x ∈ window (N + 2) := fun x hx => by
      obtain ⟨i, t, rfl⟩ : ∃ i t, κ i (t, (0 : ℂ)) = x := by
        simpa [GraphClasper.tubeCores, -Prod.exists] using hx
      exact (mem_punctured.1 (hκp i t 0 (by simp))).1
    have hyC : ν i q ∉ GraphClasper.tubeCores κ := fun hm => hw (hCw _ hm)
    have hfy : f (ν i q) = ν i q :=
      hfC _ fun hm => hw (interior_slotBox_subset (hUbox (hCU hm)))
    by_cases h0 : q.2 = 0
    · exact hreg.2.2.1 i q.1 ⟨ν i q, hyC, by rw [hfy, ← h0]⟩
    · obtain ⟨t, θ, r, hr, rfl⟩ := exists_polar h0 (mem_ball_zero_iff.1 hq.2)
      have hd : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
        simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2
      rw [← hreg.2.2.2.2 i t θ r hr] at hfy hyC hw
      refine hw ?_
      rw [hex.2.1 hyC (hκf.notMem_tubeCores i t (mul_ne_zero
        (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)) hd.le) hfy]
      exact (mem_punctured.1 (hκp i t _ hd.le)).1

end FiniteTypeFoundations

end
