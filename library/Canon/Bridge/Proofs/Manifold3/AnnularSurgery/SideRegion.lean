/-
The collared copy of a surface in the edge of the cut side.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Ends
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Parallel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryInjective
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The collared copy of a surface in the edge of the cut side

A level `1` or `-1` of the slab is a product along the collar a little beyond its depth, and what
is above the depth lies in the edge of the cut side. This copy of the surface is injective when the
surface is, the part above a height between is a compact region with collars round its rim circles,
and every loop of the surface slides into its open part. If the surface has a non-trivial group the
collars are injective as well.

## Main results

* `Canon.CutFrame.exists_sideRegion`
-/

noncomputable section

open Set Filter Function Topology unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff

namespace Canon

/-- Composites of maps injective on fundamental groups are injective. -/
private theorem injective_map_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : C(A, B)} {g : C(B, C)} {x : A}
    (hf : Injective (FundamentalGroup.map f x)) (hg : Injective (FundamentalGroup.map g (f x))) :
    Injective (FundamentalGroup.map (g.comp f) x) := by
  rw [fundamentalGroup_map_injective_iff] at *
  intro q hq
  rw [Path.Homotopic.Quotient.map_comp] at hq
  exact hf q (hg _ hq)

/-- The projection of a band on its core is injective on fundamental groups. -/
private theorem injective_map_fst (x : Circle × ℝ) :
    Injective (FundamentalGroup.map (⟨Prod.fst, continuous_fst⟩ : C(Circle × ℝ, Circle)) x) := by
  let i : C(Circle, Circle × ℝ) := ⟨fun u => (u, 0), by fun_prop⟩
  refine fundamentalGroup_map_injective_of_comp (g := i)
    (fundamentalGroup_map_injective_of_homotopic
      (f := ContinuousMap.id (Circle × ℝ)) ?_ (fundamentalGroup_map_id_injective x))
  exact ⟨{
    toFun := fun p => (p.2.1, (1 - (p.1 : ℝ)) * p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun y => by simp
    map_one_left := fun y => by simp [i] }⟩

namespace CutFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M} (D : CutFrame S)

omit [T2Space M] in
/-- Slightly beyond the depth a level is still the product of its rim with the heights. -/
private theorem exists_saturated {r : ℝ} (hcl : IsClosed (D.levelSurface r)) :
    ∃ d, D.depth < d ∧ d < 1 ∧ ∀ p, (p.2 : ℝ) ≤ d →
      (D.collar p ∈ D.levelSurface r ↔ (p.1 : M) ∈ D.levelSurface r) := by
  set L := D.levelSurface r
  have hco := D.isCollar.isOpenEmbedding.continuous
  have hfst : Continuous fun p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 => (p.1 : M) := by fun_prop
  set G : Set (manifoldBoundary 3 M × Ico (0 : ℝ) 1) :=
    {p | ∀ᶠ q in 𝓝 p, D.collar q ∈ L ↔ (q.1 : M) ∈ L}
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hdepth : ∀ p, (p.2 : ℝ) ≤ D.depth → p ∈ G := fun p hp => by
    by_cases h : (p.1 : M) ∈ range D.slab
    · have hcp := (D.collar_mem_slab p hp).2 h
      filter_upwards [(hco.continuousAt (x := p)).eventually (D.level_proj p hp h),
        (D.isOpenEmbedding.isOpen_range.preimage hco).mem_nhds hcp,
        (D.isOpenEmbedding.isOpen_range.preimage hfst).mem_nhds h] with q hq h1 h2
      rw [D.isCollar.proj_apply] at hq
      rw [D.mem_levelSurface_iff, D.mem_levelSurface_iff, hq]
      exact iff_of_eq (congrArg (· ∧ _) (propext ⟨fun _ => h2, fun _ => h1⟩))
    · have hn : D.collar p ∉ L ∧ (p.1 : M) ∉ L :=
        ⟨fun h' => h ((D.collar_mem_slab p hp).1 (D.mem_levelSurface_iff.1 h').1),
          fun h' => h (D.mem_levelSurface_iff.1 h').1⟩
      filter_upwards [(hcl.isOpen_compl.preimage hco).mem_nhds hn.1,
        (hcl.isOpen_compl.preimage hfst).mem_nhds hn.2] with q h1 h2
      exact iff_of_false h1 h2
  have : CompactSpace (manifoldBoundary 3 M) := compactSpace_boundary
  have hJc : IsCompact {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ D.depth} := by
    refine Subtype.isCompact_iff.2 ?_
    convert isCompact_Icc (a := (0 : ℝ)) (b := D.depth) using 1
    ext t
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2.1, hu⟩,
      fun ht => ⟨⟨t, ht.1, ht.2.trans_lt D.depth_lt⟩, ht.2, rfl⟩⟩
  obtain ⟨_, J, -, hJ, hU, hJ0, hsub⟩ := generalized_tube_lemma isCompact_univ hJc hG
    fun p hp => hdepth p hp.2
  obtain ⟨J', hJ', rfl⟩ := isOpen_induced_iff.1 hJ
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJ' D.depth
    (hJ0 (show (⟨D.depth, D.depth_pos.le, D.depth_lt⟩ : Ico (0 : ℝ) 1) ∈ _ from le_refl D.depth))
  refine ⟨min (D.depth + δ / 2) ((D.depth + 1) / 2),
    lt_min (by linarith) (by linarith [D.depth_lt]),
    (min_le_right _ _).trans_lt (by linarith [D.depth_lt]), fun p hp => ?_⟩
  rcases le_or_gt (p.2 : ℝ) D.depth with h | h
  · exact (hdepth p h).self_of_nhds
  refine (hsub (mk_mem_prod (hU (mem_univ p.1)) (hδJ ?_))).self_of_nhds
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h)]
  linarith [hp.trans (min_le_left _ _)]

/-- The push of the collar above a height: it keeps a saturated set and raises heights. -/
private theorem exists_push [Nonempty (manifoldBoundary 3 M)] {L : Set M} {d : ℝ} (hd1 : d < 1)
    (hsat : ∀ p, (p.2 : ℝ) ≤ d → (D.collar p ∈ L ↔ (p.1 : M) ∈ L)) {a : ℝ} (ha0 : 0 ≤ a)
    (had : a ≤ d) :
    ∃ H : C(I × M, M), (∀ x, H (0, x) = x) ∧ (∀ u, ∀ x ∈ L, H (u, x) ∈ L) ∧
      (∀ u x, x ∉ D.collar '' {q | (q.2 : ℝ) < a} → H (u, x) = x) ∧
      (∀ b u x, x ∉ D.collar '' {q | (q.2 : ℝ) ≤ b} →
        H (u, x) ∉ D.collar '' {q | (q.2 : ℝ) ≤ b}) ∧
      ∀ x, H (1, x) ∉ D.collar '' {q | (q.2 : ℝ) < a} := by
  classical
  have hco := D.isCollar.isOpenEmbedding
  have : Nonempty (manifoldBoundary 3 M × Ico (0 : ℝ) 1) :=
    ⟨(Classical.arbitrary _, ⟨0, by simp⟩)⟩
  let P := hco.toOpenPartialHomeomorph D.collar
  let up : I × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) → manifoldBoundary 3 M × Ico (0 : ℝ) 1 :=
    fun z => (z.2.1, ⟨max (z.2.2 : ℝ) ((z.1 : ℝ) * a), le_max_of_le_left z.2.2.2.1,
      max_lt z.2.2.2.2 ((mul_le_of_le_one_left ha0 z.1.2.2).trans_lt (had.trans_lt hd1))⟩)
  let H : I × M → M := fun z =>
    if z.2 ∈ D.collar '' {q | (q.2 : ℝ) ≤ a} then D.collar (up (z.1, P.symm z.2)) else z.2
  have hHc : ∀ u q, (q.2 : ℝ) ≤ a → H (u, D.collar q) = D.collar (up (u, q)) := fun u q hq => by
    simp only [H, if_pos (mem_image_of_mem D.collar (show q ∈ {q | (q.2 : ℝ) ≤ a} from hq))]
    rw [show P.symm (D.collar q) = q from P.left_inv (by simp [P])]
  have hHid : ∀ u x, x ∉ D.collar '' {q | (q.2 : ℝ) < a} → H (u, x) = x := fun u x hx => by
    by_cases h : x ∈ D.collar '' {q | (q.2 : ℝ) ≤ a}
    · obtain ⟨q, hq, rfl⟩ := h
      rw [hHc u q hq]
      refine congrArg D.collar (Prod.ext rfl (Subtype.ext (max_eq_left ?_)))
      exact (mul_le_of_le_one_left ha0 u.2.2).trans (not_lt.1 fun h => hx ⟨q, h, rfl⟩)
    · exact if_neg h
  have hcont : Continuous H := by
    have hK : IsClosed (D.collar '' {q | (q.2 : ℝ) ≤ a}) :=
      (D.isCompact_collar_le (had.trans_lt hd1)).isClosed
    have hO : IsOpen (D.collar '' {q | (q.2 : ℝ) < a}) :=
      hco.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
    rw [← continuousOn_univ, show (univ : Set (I × M)) =
      univ ×ˢ (D.collar '' {q | (q.2 : ℝ) ≤ a}) ∪ univ ×ˢ (D.collar '' {q | (q.2 : ℝ) < a})ᶜ by
        ext ⟨u, x⟩
        simp only [mem_univ, mem_union, mem_prod, true_and, mem_compl_iff, true_iff]
        exact (em _).imp (fun ⟨q, (hq : (q.2 : ℝ) < a), e⟩ => ⟨q, hq.le, e⟩) id]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hK)
      (isClosed_univ.prod hO.isClosed_compl)
    · have hmaps : MapsTo Prod.snd
          (univ ×ˢ (D.collar '' {q | (q.2 : ℝ) ≤ a}) : Set (I × M)) P.target := fun z hz => by
        simpa [P] using image_subset_range _ _ hz.2
      refine ((hco.continuous.comp (show Continuous up by fun_prop)).comp_continuousOn
        (continuousOn_fst.prodMk (P.continuousOn_symm.comp continuousOn_snd hmaps))).congr
          fun z hz => ?_
      exact if_pos hz.2
    · exact continuousOn_snd.congr fun z hz => hHid z.1 z.2 hz.2
  refine ⟨⟨H, hcont⟩, fun x => ?_, fun u x hx => ?_, hHid, fun b u x hx => ?_, fun x => ?_⟩
  · by_cases h : x ∈ D.collar '' {q | (q.2 : ℝ) < a}
    · obtain ⟨q, hq, rfl⟩ := h
      show H (0, _) = _
      rw [hHc 0 q (show (q.2 : ℝ) < a from hq).le]
      exact congrArg D.collar (Prod.ext rfl (Subtype.ext (by simp [up, q.2.2.1])))
    · exact hHid 0 x h
  · by_cases h : x ∈ D.collar '' {q | (q.2 : ℝ) < a}
    · obtain ⟨q, hq, rfl⟩ := h
      replace hq : (q.2 : ℝ) < a := hq
      show H (u, _) ∈ L
      rw [hHc u q hq.le]
      exact (hsat (up (u, q)) (max_le (hq.le.trans had)
        ((mul_le_of_le_one_left ha0 u.2.2).trans had))).2 ((hsat q (hq.le.trans had)).1 hx)
    · show H (u, x) ∈ L
      rwa [hHid u x h]
  · by_cases h : x ∈ D.collar '' {q | (q.2 : ℝ) < a}
    · obtain ⟨q, hq, rfl⟩ := h
      show H (u, _) ∉ _
      rw [hHc u q (show (q.2 : ℝ) < a from hq).le]
      rintro ⟨q', hq', he⟩
      obtain rfl := hco.injective he
      exact hx ⟨q, (le_max_left (q.2 : ℝ) ((u : ℝ) * a)).trans hq', rfl⟩
    · show H (u, x) ∉ _
      rwa [hHid u x h]
  · by_cases h : x ∈ D.collar '' {q | (q.2 : ℝ) < a}
    · obtain ⟨q, hq, rfl⟩ := h
      show H (1, _) ∉ _
      rw [hHc 1 q (show (q.2 : ℝ) < a from hq).le]
      rintro ⟨q', hq', he⟩
      obtain rfl := hco.injective he
      exact (show max (q.2 : ℝ) ((1 : I) * a) < a from hq').not_ge (by simp)
    · show H (1, x) ∉ _
      rwa [hHid 1 x h]

/-- **The collared copy of the surface in the edge of the cut side.** On either side the level of
height one, above the depth of the collar, has an injective open part of the edge of the cut side
with a compact region, collared round its rim circles, into whose open part all loops of the
surface slide within the slab between. The surface is to have a non-trivial fundamental group. -/
theorem exists_sideRegion (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S)
    (hb : (S ∩ manifoldBoundary 3 M).Nonempty) (hinj : IsPi1Injective S) {s₀ : S}
    (hnt : Nontrivial (FundamentalGroup S s₀)) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ (R R₀ Rp : Set M) (κ : Type) (c : κ → Circle × ℝ → M),
      Rp ⊆ D.slab '' {q | (q.2 : ℝ) = e} \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth} ∧
      IsOpen (Subtype.val ⁻¹' Rp : Set {x // D.cutFunction x = 1 / 2}) ∧
      IsOpen (Subtype.val ⁻¹' R₀ : Set {x // D.cutFunction x = 1 / 2}) ∧
      IsCompact R ∧ R₀ ⊆ R ∧ R ⊆ Rp ∧
      (∀ y : Rp, Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, M)) y)) ∧
      (∃ hce : ∀ i, IsEmbedding (c i),
        (∀ i, range (c i) ⊆ Rp) ∧
        (∀ i, IsOpen (Subtype.val ⁻¹' range (c i) : Set {x // D.cutFunction x = 1 / 2})) ∧
        (∀ i, Injective (FundamentalGroup.map
          (⟨c i, (hce i).continuous⟩ : C(Circle × ℝ, M)) (1, 0))) ∧
        (∀ i z, c i z ∈ R ↔ z.2 ≤ 0) ∧
        (∀ x ∈ R, (∃ i, x ∈ range (c i)) ∨
          ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ {x | D.cutFunction x = 1 / 2} ⊆ R) ∧
        (∀ y ∈ Rp, y ∈ R ∨ ∃ i, y ∈ range (c i)) ∧
        ∀ y ∈ Rp, ∃ i, (connectedComponentIn Rp y ∩ range (c i)).Nonempty) ∧
      ∀ (s : S) (l : Path (s : M) s), (∀ u, l u ∈ S) →
        ∃ (x : M) (l' : Path x x) (θ : Path (s : M) x), (∀ u, l' u ∈ R₀) ∧
          (∀ u, θ u ∈ D.slab '' {q | 0 ≤ e * q.2 ∧ e * q.2 ≤ 1}) ∧
          qmk l' = ((qmk θ).symm.trans (qmk l)).trans (qmk θ) := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have habs : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have he3 : |e| < 3 := by rw [habs]; norm_num
  have hec : e ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 he3
  have hco := D.isCollar.isOpenEmbedding
  obtain ⟨b₀, hb₀S, hb₀⟩ := hb
  have : Nonempty (manifoldBoundary 3 M) := ⟨⟨b₀, hb₀⟩⟩
  -- the level
  set L := D.levelSurface e with hLdef
  have hLsm : IsSmoothTwoSidedSurface L := D.isSmoothTwoSidedSurface_levelSurface hS.1 he3
  have hLp := hLsm.isProperlyEmbeddedSurface
  have hL2 := hLsm.isTopologicalManifoldWithBoundary
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLsm.1.isCompact
  let h := D.levelHomeomorph he3
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hc
  have : ConnectedSpace L := h.surjective.connectedSpace h.continuous
  have : LocallyPathConnectedSpace L := hL2.locallyPathConnectedSpace
  have : PathConnectedSpace L := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hLinj : IsPi1Injective L := by
    obtain ⟨G, -, hG⟩ := D.exists_slide hS.1 (habs.trans_le (by norm_num))
    rw [show L = G.symm '' S by rw [G.image_symm]; exact (Set.ext hG).symm]
    exact hinj.image G.symm
  -- the heights
  obtain ⟨d, hTd, hd1, hsat⟩ := D.exists_saturated (r := e) hLsm.1
  rw [← hLdef] at hsat
  set φ : ℝ → ℝ := fun s =>
    (d + D.depth) / 2 - (d - D.depth) / 2 * (orderIsoIooNegOneOne ℝ s : ℝ) with hφdef
  have hφmem : ∀ s, φ s ∈ Ioo D.depth d := fun s => by
    have h1 := (orderIsoIooNegOneOne ℝ s).2.1
    have h2 := (orderIsoIooNegOneOne ℝ s).2.2
    constructor <;> simp only [hφdef] <;> nlinarith
  have hφ01 : ∀ s, φ s ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨D.depth_pos.le.trans (hφmem s).1.le, (hφmem s).2.trans hd1⟩
  have hφle : ∀ s, φ 0 ≤ φ s ↔ s ≤ 0 := fun s => by
    rw [← (orderIsoIooNegOneOne ℝ).le_iff_le (x := s) (y := 0), ← Subtype.coe_le_coe]
    simp only [hφdef]
    constructor <;> intro <;> nlinarith
  set d₃ := φ 0
  obtain ⟨hT3, h3d⟩ : D.depth < d₃ ∧ d₃ < d := hφmem 0
  -- the sets
  set Rp := L \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
  set R := L \ D.collar '' {q | (q.2 : ℝ) < d₃}
  set R₀ := L \ D.collar '' {q | (q.2 : ℝ) ≤ d₃}
  have hR₀R : R₀ ⊆ R := sdiff_subset_sdiff_right
    (image_mono fun q (hq : (q.2 : ℝ) < d₃) => hq.le)
  have hRRp : R ⊆ Rp := sdiff_subset_sdiff_right (image_mono fun q (hq : (q.2 : ℝ) ≤ D.depth) =>
    hq.trans_lt hT3)
  have hRc : IsCompact R := hLsm.1.isCompact.diff (hco.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const))
  -- near the level the edge of the cut side is the level
  set O : Set M := D.slab '' {q | 0 < e * q.2} \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
  have hO : IsOpen O :=
    (D.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).sdiff
      (D.isCompact_collar_le D.depth_lt).isClosed
  have hhalf : slabProfile e = 1 / 2 := by
    have hne := (Real.smoothTransition.pos_denom (1 / 2)).ne'
    rw [slabProfile, sq, hee, Real.smoothTransition]
    norm_num at hne ⊢
    field_simp
    ring
  have hOB : ∀ x ∈ O, D.cutFunction x = 1 / 2 ↔ x ∈ L := fun x hx => by
    obtain ⟨⟨q, hq, rfl⟩, hxK⟩ := hx
    replace hq : 0 < e * (q.2 : ℝ) := hq
    rw [cutFunction, D.collarFactor_eq_one hxK, one_mul, ← hhalf,
      D.slabFactor_eq_iff (by rw [hhalf]; norm_num) (mem_range_self q), hLdef,
      D.mem_levelSurface_iff, and_iff_right (mem_range_self q), D.level_slab]
    refine ⟨fun h => (abs_eq_abs.1 h).resolve_right fun h' => ?_, fun h => by rw [h]⟩
    rw [h', mul_neg, hee] at hq
    linarith
  have hRpO : Rp ⊆ O := by
    rintro _ ⟨⟨q, hq, rfl⟩, hK⟩
    exact ⟨⟨q, show 0 < e * (q.2 : ℝ) by rw [hq, hee]; exact one_pos, rfl⟩, hK⟩
  have hopen : ∀ W : Set M, IsOpen W →
      IsOpen (Subtype.val ⁻¹' (Rp ∩ W) : Set {x // D.cutFunction x = 1 / 2}) := fun W hW => by
    convert (hO.inter hW).preimage continuous_subtype_val using 1
    ext ⟨x, hx⟩
    exact ⟨fun h => ⟨hRpO h.1, h.2⟩, fun h => ⟨⟨(hOB x h.1).1 hx, h.1.2⟩, h.2⟩⟩
  have hR₀eq : R₀ = Rp ∩ (D.collar '' {q | (q.2 : ℝ) ≤ d₃})ᶜ := by
    ext x
    exact ⟨fun h => ⟨hRRp (hR₀R h), h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hK3 : IsClosed (D.collar '' {q | (q.2 : ℝ) ≤ d₃}) :=
    (D.isCompact_collar_le (h3d.trans hd1)).isClosed
  -- the rim circles
  let Z : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' L
  have hA : HasArcs Z := hLp.hasArcs_preimage_boundary
  have : CompactSpace (manifoldBoundary 3 M) := compactSpace_boundary
  have : CompactSpace Z := isCompact_iff_compactSpace.1
    (hLsm.1.preimage continuous_subtype_val).isCompact
  let ψ := fun z : Z => ((hA.connectedComponent_circle z).2.some).symm
  let j : Z → Circle → Z := fun z u => (ψ z u : Z)
  have hj : ∀ z, IsEmbedding (j z) := fun z => IsEmbedding.subtypeVal.comp (ψ z).isEmbedding
  have hjr : ∀ z, range (j z) = connectedComponent z := fun z => by
    rw [show j z = Subtype.val ∘ ψ z from rfl, range_comp, (ψ z).surjective.range_eq, image_univ,
      Subtype.range_coe]
  have hjcl : ∀ z, IsClopen (range (j z)) := fun z => hjr z ▸ (hA.connectedComponent_circle z).1
  let c : Z → Circle × ℝ → M := fun z p =>
    D.collar ((j z p.1 : Z).1, ⟨φ p.2, hφ01 p.2⟩)
  have hφc : Continuous φ := continuous_const.sub (continuous_const.mul
    (continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.continuous))
  have hφe : IsEmbedding fun s => (⟨φ s, hφ01 s⟩ : Ico (0 : ℝ) 1) := by
    have hne : (d - D.depth) / 2 ≠ 0 := by linarith
    refine IsEmbedding.subtypeVal.of_comp_iff.1 ?_
    convert ((Homeomorph.mulLeft₀ _ (neg_ne_zero.2 hne)).trans
      (Homeomorph.addLeft ((d + D.depth) / 2))).isEmbedding.comp
        (IsEmbedding.subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding) using 1
    funext s
    simp [hφdef, sub_eq_add_neg]
  have hce : ∀ z, IsEmbedding (c z) := fun z =>
    hco.isEmbedding.comp ((IsEmbedding.subtypeVal.comp (hj z)).prodMap hφe)
  have hcL : ∀ z p, c z p ∈ Rp := fun z p => by
    refine ⟨(hsat _ (hφmem p.2).2.le).2 (j z p.1).2, ?_⟩
    rintro ⟨q, hq, hqe⟩
    obtain rfl := hco.injective hqe
    exact (show φ p.2 ≤ D.depth from hq).not_gt (hφmem p.2).1
  have hcR : ∀ z p, c z p ∈ R ↔ p.2 ≤ 0 := fun z p => by
    rw [← hφle]
    refine ⟨fun h => not_lt.1 fun h' => h.2 ⟨_, h', rfl⟩, fun h => ⟨(hcL z p).1, ?_⟩⟩
    rintro ⟨q, hq, hqe⟩
    obtain rfl := hco.injective hqe
    exact (show φ p.2 < d₃ from hq).not_ge h
  -- a point of the copy low in the collar lies in a collar
  have hlow : ∀ q, D.collar q ∈ Rp → (q.2 : ℝ) < d →
      ∃ hq : q.1 ∈ Z, D.collar q ∈ range (c ⟨q.1, hq⟩) := fun q hq hqd => by
    have hqZ : q.1 ∈ Z := (hsat q hqd.le).1 hq.1
    obtain ⟨u, hu⟩ : (⟨q.1, hqZ⟩ : Z) ∈ range (j ⟨q.1, hqZ⟩) :=
      (hjr _).symm ▸ mem_connectedComponent
    have hqT : D.depth < q.2 := lt_of_not_ge fun h => hq.2 ⟨q, h, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, φ s = q.2 := by
      have hδ : 0 < (d - D.depth) / 2 := by linarith
      have hy : ((d + D.depth) / 2 - q.2) / ((d - D.depth) / 2) ∈ Ioo (-1 : ℝ) 1 := by
        constructor
        · rw [lt_div_iff₀ hδ]; linarith
        · rw [div_lt_iff₀ hδ]; linarith
      refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨_, hy⟩, ?_⟩
      simp only [hφdef, OrderIso.apply_symm_apply]
      rw [mul_div_cancel₀ _ hδ.ne']
      ring
    exact ⟨hqZ, (u, s), congrArg D.collar (Prod.ext (congrArg Subtype.val hu) (Subtype.ext hs))⟩
  have hco' : ∀ z, IsOpen (Subtype.val ⁻¹' range (c z) : Set {x // D.cutFunction x = 1 / 2}) :=
    fun z => by
    obtain ⟨U, hU, hUj⟩ := isOpen_induced_iff.1 (hjcl z).isOpen
    convert hopen (D.collar '' {q | q.1 ∈ U ∧ (q.2 : ℝ) < d}) (hco.isOpenMap _
      ((hU.preimage continuous_fst).inter ((isOpen_Iio (a := d)).preimage
        (continuous_subtype_val.comp continuous_snd)))) using 2
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨hcL z p, ((j z p.1 : Z).1, ⟨φ p.2, hφ01 p.2⟩),
        ⟨(Set.ext_iff.1 hUj (j z p.1)).2 (mem_range_self _), (hφmem p.2).2⟩, rfl⟩
    · rintro ⟨hx, q, ⟨hqU, hqd⟩, rfl⟩
      obtain ⟨hqZ, ⟨u', s⟩, hus⟩ := hlow q hx hqd
      obtain ⟨u, hu⟩ := (Set.ext_iff.1 hUj ⟨q.1, hqZ⟩).1 hqU
      refine ⟨(u, s), congrArg D.collar (Prod.ext (congrArg Subtype.val hu) ?_)⟩
      exact congrArg (fun q => q.2) (hco.injective hus)
  -- the pushes
  obtain ⟨H, hH0, hHL, hHid, hHb, hH1⟩ :=
    D.exists_push hd1 hsat (D.depth_pos.le.trans hT3.le) h3d.le
  set d₄ := (d₃ + d) / 2 with hd4
  obtain ⟨H', hH'0, hH'L, -, -, hH'1⟩ := D.exists_push hd1 hsat (a := d₄)
    (by linarith [D.depth_pos]) (by linarith)
  have hPR : ∀ x ∈ L, H (1, x) ∈ R := fun x hx => ⟨hHL 1 x hx, hH1 x⟩
  let P : C(L, Rp) := ⟨fun x => ⟨H (1, x), hRRp (hPR x x.2)⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hRpre : IsPreconnected R := by
    have heq : R = range fun x : L => H (1, x) := by
      refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun x => hPR x x.2)
      exact ⟨⟨x, hx.1⟩, hHid 1 x hx.2⟩
    rw [heq]
    exact isPreconnected_range (by fun_prop)
  -- the group of the copy
  have hRpinj : ∀ y : Rp, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, M)) y) := fun y => by
    let i : C(Rp, L) := ⟨fun y => ⟨y, y.2.1⟩, by fun_prop⟩
    have hi : Injective (FundamentalGroup.map i y) := by
      refine fundamentalGroup_map_injective_of_comp (g := P)
        (fundamentalGroup_map_injective_of_homotopic (f := ContinuousMap.id Rp) ?_
          (fundamentalGroup_map_id_injective y))
      exact ⟨{
        toFun := fun p => ⟨H (p.1, p.2), hHL p.1 p.2 p.2.2.1, hHb D.depth p.1 p.2 p.2.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y => Subtype.ext (hH0 y)
        map_one_left := fun y => rfl }⟩
    exact injective_map_comp hi (hLinj (i y))
  -- the groups of the collars
  have hntL : ∀ x : L, Nontrivial (FundamentalGroup L x) := fun x => by
    have hi : Injective (FundamentalGroup.map (⟨h, h.continuous⟩ : C(S, L)) s₀) := by
      refine fundamentalGroup_map_injective_of_comp (g := ⟨h.symm, h.symm.continuous⟩) ?_
      rw [show (⟨h.symm, h.symm.continuous⟩ : C(L, S)).comp ⟨h, h.continuous⟩ =
        ContinuousMap.id S from ContinuousMap.ext h.symm_apply_apply]
      exact fundamentalGroup_map_id_injective s₀
    have := hi.nontrivial
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (h s₀) x).injective.nontrivial
  have hcinj : ∀ z, Injective (FundamentalGroup.map
      (⟨c z, (hce z).continuous⟩ : C(Circle × ℝ, M)) (1, 0)) := fun z => by
    let toB : Z ≃ₜ manifoldBoundary 2 L :=
      { toFun := fun w => ⟨⟨w.1.1, w.2⟩, (hLsm.mem_boundary_iff _).2 w.1.2⟩
        invFun := fun y => ⟨⟨y.1.1, (hLsm.mem_boundary_iff _).1 y.2⟩, y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let jB : C(Circle, manifoldBoundary 2 L) := ⟨toB ∘ j z, toB.continuous.comp (hj z).continuous⟩
    have hjB : IsClopen (range jB) := by
      rw [show range jB = toB '' range (j z) from range_comp toB (j z),
        toB.image_eq_preimage_symm]
      exact (hjcl z).preimage toB.symm.continuous
    have h1 : Injective (FundamentalGroup.map jB 1) :=
      (bijective_quotient_map_of_isClopen_range (toB.isEmbedding.comp (hj z)) hjB 1 1).1
    refine fundamentalGroup_map_injective_of_homotopic (f :=
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(L, M)).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 2 L, L))).comp
          (jB.comp ⟨Prod.fst, continuous_fst⟩)) ?_ ?_
    · exact ⟨{
        toFun := fun p => D.collar ((j z p.2.1 : Z).1, ⟨(p.1 : ℝ) * φ p.2.2,
          mul_nonneg p.1.2.1 (hφ01 _).1,
          (mul_le_of_le_one_left (hφ01 _).1 p.1.2.2).trans_lt (hφ01 _).2⟩)
        continuous_toFun := by
          have := (hj z).continuous
          fun_prop
        map_zero_left := fun p => by
          simp only [Icc.coe_zero, zero_mul]
          exact D.isCollar.apply_zero _
        map_one_left := fun p => congrArg D.collar (Prod.ext rfl (Subtype.ext (one_mul _))) }⟩
    · exact injective_map_comp (injective_map_comp (injective_map_fst _) h1)
        (injective_map_comp (hL2.isPi1Injective_manifoldBoundary_two hntL _) (hLinj _))
  refine ⟨R, R₀, Rp, Z, c, subset_rfl, ?_, ?_, hRc, hR₀R, hRRp, hRpinj,
    ⟨hce, fun z => range_subset_iff.2 (hcL z), hco', hcinj, hcR, fun x hx => ?_, fun y hy => ?_,
      fun y hy => ?_⟩, fun s l hl => ?_⟩
  · simpa using hopen univ isOpen_univ
  · rw [hR₀eq]
    exact hopen _ hK3.isOpen_compl
  · by_cases hxd : x ∈ D.collar '' {q | (q.2 : ℝ) < d}
    · obtain ⟨q, hq, rfl⟩ := hxd
      exact .inl ⟨_, (hlow q (hRRp hx) hq).2⟩
    · refine .inr ⟨O \ D.collar '' {q | (q.2 : ℝ) ≤ d₃}, hO.sdiff hK3,
        ⟨hRpO (hRRp hx), fun ⟨q, hq, e'⟩ => hxd ⟨q, hq.trans_lt h3d, e'⟩⟩, fun w hw => ?_⟩
      exact hR₀R ⟨(hOB w hw.1.1).1 hw.2, hw.1.2⟩
  · by_cases hyR : y ∈ R
    · exact .inl hyR
    · obtain ⟨q, hq, rfl⟩ := not_not.1 fun h => hyR ⟨hy.1, h⟩
      exact .inr ⟨_, (hlow q hy ((show (q.2 : ℝ) < d₃ from hq).trans h3d)).2⟩
  · let z₀ : Z := ⟨⟨(h ⟨b₀, hb₀S⟩ : M), (D.slab_mem_boundary _).2 hb₀⟩, (h ⟨b₀, hb₀S⟩).2⟩
    by_cases hyR : y ∈ R
    · exact ⟨z₀, c z₀ (1, 0), hRpre.subset_connectedComponentIn hyR hRRp ((hcR _ _).2 le_rfl),
        mem_range_self _⟩
    · obtain ⟨q, hq, rfl⟩ := not_not.1 fun h => hyR ⟨hy.1, h⟩
      obtain ⟨hqZ, hqc⟩ := hlow q hy ((show (q.2 : ℝ) < d₃ from hq).trans h3d)
      exact ⟨⟨q.1, hqZ⟩, D.collar q, mem_connectedComponentIn hy, hqc⟩
  -- the slide of a loop
  · let f : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let g₁ : C(S, M) := ⟨fun s => D.slab (s, ⟨e, hec⟩),
      D.isOpenEmbedding.continuous.comp (by fun_prop)⟩
    let g₂ : C(S, M) := ⟨fun s => H' (1, g₁ s), by fun_prop⟩
    have hmem : ∀ u : I, |(u : ℝ) * e| < 3 := fun u => by
      rw [abs_mul, habs, mul_one, abs_of_nonneg u.2.1]
      linarith [u.2.2]
    let F₁ : f.Homotopy g₁ :=
      { toFun := fun p => D.slab (p.2, ⟨(p.1 : ℝ) * e, abs_lt.1 (hmem p.1)⟩)
        continuous_toFun := D.isOpenEmbedding.continuous.comp (by fun_prop)
        map_zero_left := fun s => by simp [D.slab_zero, f]
        map_one_left := fun s => by simp [g₁] }
    let F₂ : g₁.Homotopy g₂ :=
      { toFun := fun p => H' (p.1, g₁ p.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun s => hH'0 _
        map_one_left := fun s => rfl }
    have hg₁ : ∀ s, g₁ s ∈ L := fun s => ⟨(s, ⟨e, hec⟩), rfl, rfl⟩
    let lS : Path s s :=
      { toFun := fun u => ⟨l u, hl u⟩
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    refine ⟨g₂ s, lS.map g₂.continuous, (F₁.trans F₂).evalAt s, fun u => ?_, fun u => ?_, ?_⟩
    · refine ⟨hH'L 1 _ (hg₁ _), fun ⟨q, hq, hqe⟩ => hH'1 _ ⟨q, ?_, hqe⟩⟩
      exact (show (q.2 : ℝ) ≤ d₃ from hq).trans_lt (by linarith)
    · show (F₁.trans F₂) (u, s) ∈ _
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · refine ⟨_, ?_, rfl⟩
        show 0 ≤ e * (_ * e) ∧ e * (_ * e) ≤ 1
        rw [mul_left_comm, hee, mul_one]
        constructor <;> (dsimp only; linarith [u.2.1, u.2.2])
      · obtain ⟨q, hq, hqe⟩ := hH'L _ _ (hg₁ s)
        exact ⟨q, by simp [show (q.2 : ℝ) = e from hq, hee], hqe⟩
    · have key := Path.Homotopic.Quotient.eq.2
        (Path.Homotopic.map_trans_evalAt (F₁.trans F₂) lS)
      rw [show lS.map f.continuous = l from Path.ext rfl, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans] at key
      rw [Path.Homotopic.Quotient.trans_assoc, key, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end CutFrame

end Canon

end
