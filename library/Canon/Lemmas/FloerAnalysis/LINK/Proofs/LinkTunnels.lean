/-
Tunnels between the tubes of a link whose exterior is a side of a middle surface.
-/
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkTubeFlow
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm

/-!
# Tunnels of links

A link with a tube in a connected closed oriented three-manifold has tunnels, thin enough to miss
a band about a meridian and a parallel of every boundary torus, such that the tubes with the
tunnels and the exterior are, up to a diffeomorphism, the two sides of a middle surface of a flow
with one source, one sink and one saddle of index one more than the tunnels.

## Main definitions and results

* `FloerAnalysis.Link.linkBody T φ`: the tubes with the tunnels;
* `FloerAnalysis.Link.markZone T a θ δ`: the bands and parallels;
* `FloerAnalysis.Link.exists_isCutBy_linkBody`: the tunnels of a flow;
* `FloerAnalysis.Link.exists_linkTunnels`: the tunnels and the middle surface.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Link

open Canon Canon.LinearZeroFlow Bridge Manifold3 Manifold3.TunnelFilling

variable {M : Canon.ClosedOrientedManifold 3} {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}

/-- The closed tubes with the tunnels. -/
def linkBody (T : Knot.Tube L) (φ : Fin t → E3 → M.carrier) : Set M.carrier :=
  T.closedTube ∪ ⋃ j, φ j '' tunnelModel

/-- On every boundary torus, the band of half width `δ` about the meridian at `a` and the parallel
at the angle `θ`. -/
def markZone (T : Knot.Tube L) (a θ : Fin n → ℝ) (δ : ℝ) : Set M.carrier :=
  ⋃ i, T i '' ((Icc (a i - δ) (a i + δ) ×ˢ Metric.sphere (0 : ℂ) 1) ∪
    Icc 0 (2 * π) ×ˢ {(Circle.exp (θ i) : ℂ)})

/-- The bands and parallels form a compact set. -/
theorem isCompact_markZone (T : Knot.Tube L) (a θ : Fin n → ℝ) (δ : ℝ) :
    IsCompact (markZone T a θ δ) :=
  isCompact_iUnion fun i =>
    ((isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).union
      (isCompact_Icc.prod isCompact_singleton)).image (T.continuous i)

/-- Finitely many points of the manifold leave room for bands and parallels which miss them. -/
theorem exists_markZone_disjoint (T : Knot.Tube L) {X : Set M.carrier} (hX : X.Finite) :
    ∃ (a θ : Fin n → ℝ) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ Disjoint (markZone T a θ δ) X := by
  -- the angles of the finitely many points are countable
  have hcount : ∀ i, ({s : ℝ | ∃ u : Circle, T i (s, u) ∈ X}.Countable) ∧
      {s : ℝ | ∃ b, T i (b, (Circle.exp s : ℂ)) ∈ X}.Countable := fun i => by
    have hsub : ∀ x ∈ X, ∀ p, T i p = x → {s : ℝ | ∃ u : Circle, T i (s, u) = x} ⊆
        range (fun k : ℤ => p.1 + k * (2 * π)) ∧
        {s : ℝ | ∃ b, T i (b, (Circle.exp s : ℂ)) = x} ⊆
        range (fun k : ℤ => Complex.arg p.2 + k * (2 * π)) := by
      rintro x - ⟨b, v⟩ rfl
      constructor
      · rintro s ⟨u, hu⟩
        obtain ⟨-, -, k, hk⟩ := T.injective hu
        exact ⟨k, by linarith⟩
      · rintro s ⟨b', hb⟩
        obtain ⟨-, hv, -⟩ := T.injective hb
        have h := congrArg Complex.arg hv
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s)).symm
        refine ⟨k, ?_⟩
        show Complex.arg v + _ = s
        rw [← h]
        exact hk.symm
    constructor
    · refine ((hX.countable.biUnion fun x _ => ?_) :
        (⋃ x ∈ X, {s : ℝ | ∃ u : Circle, T i (s, u) = x}).Countable).mono
          fun s hs => by
            obtain ⟨u, hu⟩ := hs
            exact mem_biUnion hu ⟨u, rfl⟩
      by_cases hp : ∃ p, T i p = x
      · obtain ⟨p, hp⟩ := hp
        rename_i hx
        exact (countable_range _).mono (hsub x hx p hp).1
      · rw [show {s : ℝ | ∃ u : Circle, T i (s, u) = x} = ∅ from
          eq_empty_of_forall_notMem fun s ⟨u, hu⟩ => hp ⟨_, hu⟩]
        exact countable_empty
    · refine ((hX.countable.biUnion fun x _ => ?_) :
        (⋃ x ∈ X, {s : ℝ | ∃ b, T i (b, (Circle.exp s : ℂ)) = x}).Countable).mono
          fun s hs => by
            obtain ⟨u, hu⟩ := hs
            exact mem_biUnion hu ⟨u, rfl⟩
      by_cases hp : ∃ p, T i p = x
      · obtain ⟨p, hp⟩ := hp
        rename_i hx
        exact (countable_range _).mono (hsub x hx p hp).2
      · rw [show {s : ℝ | ∃ b, T i (b, (Circle.exp s : ℂ)) = x} = ∅ from
          eq_empty_of_forall_notMem fun s ⟨u, hu⟩ => hp ⟨_, hu⟩]
        exact countable_empty
  choose a ha using fun i => (hcount i).1.dense_compl ℝ |>.nonempty
  choose θ hθ using fun i => (hcount i).2.dense_compl ℝ |>.nonempty
  have hband : ∀ i, ∀ᶠ s in 𝓝 (a i), ∀ u : Circle, T i (s, u) ∉ X := fun i => by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a i)
      (P := fun s (u : Circle) => T i (s, u) ∉ X) fun u _ =>
        (show Continuous fun z : ℝ × Circle => T i (z.1, (z.2 : ℂ)) from
          (T.continuous i).comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).continuousAt.preimage_mem_nhds
            (hX.isClosed.isOpen_compl.mem_nhds fun h => ha i ⟨u, h⟩)
    filter_upwards [h] with s hs u using hs u (mem_univ u)
  choose d hd hdX using fun i => Metric.eventually_nhds_iff.1 (hband i)
  obtain ⟨δ, hδ, hδd, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ < d i) ∧ δ < 1 := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ i, δ < d i) ∧ δ < 1 :=
      (eventually_all.2 fun i => Iio_mem_nhds (hd i) |> nhdsWithin_le_nhds).and
        (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    obtain ⟨δ, h1, h2⟩ := (h.and eventually_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1.1, h1.2⟩
  refine ⟨a, θ, δ, hδ, hδ1, disjoint_left.2 fun x hx hxX => ?_⟩
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  rcases hp with ⟨hb, hu⟩ | ⟨-, hv⟩
  · refine hdX i (y := p.1) ?_ ⟨p.2, hu⟩ hxX
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hb.1, hδd i], by linarith [hb.2, hδd i]⟩
  · exact hθ i ⟨p.1, by rw [← mem_singleton_iff.1 hv]; exact hxX⟩

open Classical in
/-- **Tunnels from a flow.**  Let the tubes be the sublevel of a cut of a flow with branches to
extrema whose sources are one on each core.  The branches into the saddles outside the tubes give
tunnels that miss bands about meridians and parallels, and the tubes with the tunnels are the part
below another cut of the flow, which has the zeros of index at most one below it. -/
theorem exists_isCutBy_linkBody {T : Knot.Tube L} {H : LinearZeroFlow M} {h : M.carrier → ℝ}
    (hH : H.HasBranchesToExtrema) (hT : IsLinkTubeCut H T h)
    (hsrc : H.zeros 0 = Finset.univ.image fun i => compZero T i 0) :
    ∃ (t : ℕ) (φ : Fin t → E3 → M.carrier) (a θ : Fin n → ℝ) (δ : ℝ) (P : Set M.carrier)
      (k : M.carrier → ℝ), IsTunnelCharts T.closedTube φ ∧ 0 < δ ∧ δ < 1 ∧
      IsCompact P ∧ linkBody T φ ⊆ T.closedTube ∪ P ∧ Disjoint (markZone T a θ δ) P ∧
      (∀ j, Disjoint (markZone T a θ δ) (range (φ j))) ∧
      H.IsCutBy k ∧ linkBody T φ = {x | k x ≤ 0} ∧ (H.zeros 1).card = t + n := by
  set sad : Finset M.carrier := Finset.univ.image fun i => compZero T i 1
  set S := H.zeros 1 \ sad
  set t := S.card
  set q : Fin t → M.carrier := fun j => S.equivFin.symm j
  have hq : ∀ j, q j ∈ H.zeros 1 := fun j => (Finset.mem_sdiff.1 (S.equivFin.symm j).2).1
  have hqS : ∀ j i, q j ≠ compZero T i 1 := fun j i e => by
    refine (Finset.mem_sdiff.1 (S.equivFin.symm j).2).2 ?_
    show q j ∈ sad
    rw [e]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hne : ∀ {b p}, p ∈ H.zeros b → h p ≠ 0 := fun hp =>
    hT.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp)
  have hlow : ∀ {i}, h (compZero T i 0) < 0 := fun {i} => by
    have := compZero_mem_closedTube T i 0
    rw [hT.sublevel] at this
    exact lt_of_le_of_ne this (hne (hT.source_mem i))
  have hhq : ∀ j, 0 < h (q j) := fun j => lt_of_le_of_ne (not_lt.1 fun hneg => by
    obtain ⟨i, e | e⟩ := hT.eq_or_eq 1 _ (hq j) hneg
    · exact LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one (hT.source_mem i) (hq j) e.symm
    · exact hqS j i e) (hne (hq j)).symm
  have hcross : ∀ j x, x ≠ q j → Tendsto (fun t => H.flow t x) atTop (𝓝 (q j)) →
      x ∈ IsFlowCut.crossed H.flow h := fun j x hx hlim => by
    obtain ⟨p, hp, hbot⟩ := hH.1 x (q j) (hq j) hx hlim
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsrc ▸ hp)
    exact (hT.cut.mem_crossed_iff H.isFlow (LinearZeroFlow.field_eq_zero hp)
      (LinearZeroFlow.field_eq_zero (hq j)) hbot hlim).2 ⟨hlow, hhq j⟩
  choose φ₀ W₀ hφ₀ using fun j => exists_isBranchParam hT.cut (hq j) (hhq j) (hcross j)
  -- room for the marks off the ends of the segments
  set X : Set M.carrier :=
    ⋃ j, {φ₀ j (EuclideanSpace.single 2 1), φ₀ j (EuclideanSpace.single 2 (-1))}
  obtain ⟨a, θ, δ, hδ, hδ1, hZX⟩ := exists_markZone_disjoint T (X := X)
    (finite_iUnion fun _ => (finite_singleton _).insert _)
  set Z := markZone T a θ δ
  have hZT : Z ⊆ T.closedTube := fun x hx => by
    obtain ⟨i, ⟨b, v⟩, hp, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨i, (b, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    rcases hp with ⟨-, hu⟩ | ⟨-, rfl⟩
    · exact (mem_sphere_zero_iff_norm.1 hu).le
    · simp
  have hZseg : ∀ j, Disjoint Z (φ₀ j '' axisSegment) := fun j => by
    refine disjoint_left.2 ?_
    rintro _ hzZ ⟨y, hy, rfl⟩
    have hle : h (φ₀ j y) ≤ 0 := by have := hZT hzZ; rwa [hT.sublevel] at this
    have h1 : |y 2| = 1 :=
      le_antisymm hy.2.2 (((hφ₀ j).sublevel_iff y ((hφ₀ j).segment_subset hy)).1 hle)
    refine disjoint_left.1 hZX hzZ (mem_iUnion.2 ⟨j, ?_⟩)
    rcases eq_or_eq_neg_of_abs_eq h1 with e | e
    · left
      congr 1
      ext l
      fin_cases l <;> simp [hy.1, hy.2.1, e]
    · right
      rw [mem_singleton_iff]
      congr 1
      ext l
      fin_cases l <;> simp [hy.1, hy.2.1, e]
  -- disjoint neighbourhoods of the segments, off the marks
  have hK : ∀ j, IsCompact (φ₀ j '' axisSegment) := fun j =>
    isCompact_axisSegment.image_of_continuousOn fun y hy => ((hφ₀ j).isLocalDiffeomorphAt y
      ((hφ₀ j).segment_subset hy)).contMDiffAt.continuousAt.continuousWithinAt
  have hsep : ∀ i j, i ≠ j → SeparatedNhds (φ₀ i '' axisSegment) (φ₀ j '' axisSegment) := by
    intro i j hij
    refine SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (disjoint_left.2 ?_)
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy⟩
    exact hij (S.equivFin.symm.injective (Subtype.ext
      (tendsto_nhds_unique ((hφ₀ i).tendsto_atTop y hy) (hyy ▸ (hφ₀ j).tendsto_atTop y' hy'))))
  choose U V hU hV hKU hKV hUV using hsep
  have hZo : IsOpen Zᶜ := (isCompact_markZone T a θ δ).isClosed.isOpen_compl
  set O : Fin t → Set M.carrier := fun i =>
    (⋂ (j : Fin t) (h : i ≠ j), U i j h ∩ V j i h.symm) ∩ Zᶜ
  have hO : ∀ i, IsOpen (O i) := fun i => IsOpen.inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h => (hU i j h).inter (hV j i _))
    hZo
  have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    (hUV i j hij).mono (fun x hx => (mem_iInter₂.1 hx.1 j hij).1)
      (fun x hx => (mem_iInter₂.1 hx.1 i hij.symm).2)
  choose φ₁ W hφ₁ hbox hinj hsub using fun i => (hφ₀ i).exists_thin (hO i)
    fun x hx => ⟨mem_iInter₂.2 fun j hj => ⟨hKU i j hj hx, hKV j i hj.symm hx⟩,
      fun hz => disjoint_left.1 (hZseg i) hz hx⟩
  choose β hβ hβi hβW hβid hβside using fun i =>
    exists_compression (hφ₁ i).isOpen (hbox i)
  set φ : Fin t → E3 → M.carrier := fun i => φ₁ i ∘ β i
  have hside : ∀ i, ∀ y ∈ W i, φ₁ i y ∈ T.closedTube ↔ 1 ≤ |y 2| := fun i y hy => by
    rw [hT.sublevel]; exact (hφ₁ i).sublevel_iff y hy
  have hpre : ∀ i, φ i ⁻¹' T.closedTube = {q | 1 ≤ |q 2|} := fun i => Set.ext fun y =>
    (hside i _ (hβW i y)).trans (hβside i y)
  have hcylW : ∀ i, tunnelCylinder ⊆ W i := fun i y hy =>
    hbox i y (abs_le_one_of_mem_tunnelCylinder hy)
  set N := linkBody T φ
  have hN : N = T.closedTube ∪ ⋃ i, φ₁ i '' (tunnelModel ∩ tunnelCylinder) := by
    refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun i => ?_))
      (union_subset subset_union_left (iUnion_subset fun i => ?_))
    · rintro _ ⟨y, hy, rfl⟩
      by_cases hy2 : 1 ≤ |y 2|
      · exact .inl (show y ∈ φ i ⁻¹' T.closedTube from (hpre i).symm ▸ hy2)
      · have hp : y ∈ tunnelPiece := ⟨hy, not_le.1 hy2⟩
        refine .inr (mem_iUnion.2 ⟨i, y, ⟨hy, (sq_add_sq_lt_one_of_mem_tunnelPiece hp).le,
          (not_le.1 hy2).le⟩, ?_⟩)
        exact congrArg (φ₁ i) (hβid i hp).symm
    · rintro _ ⟨y, ⟨hy, hc⟩, rfl⟩
      by_cases hy2 : 1 ≤ |y 2|
      · exact .inl ((hside i y (hcylW i hc)).2 hy2)
      · exact .inr (mem_iUnion.2 ⟨i, y, hy, congrArg (φ₁ i) (hβid i ⟨hy, not_le.1 hy2⟩)⟩)
  have hTc : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  have hφc : ∀ i, ContinuousOn (φ₁ i) (W i) := fun i y hy =>
    ((hφ₁ i).isLocalDiffeomorphAt y hy).contMDiffAt.continuousAt.continuousWithinAt
  set P := ⋃ i, φ₁ i '' tunnelCylinder with hPdef
  have hP : IsCompact P := isCompact_iUnion fun i =>
    isCompact_tunnelCylinder.image_of_continuousOn ((hφc i).mono (hcylW i))
  have hPO : ∀ i, φ₁ i '' tunnelCylinder ⊆ O i := fun i => (image_mono (hcylW i)).trans (hsub i)
  have hmodel : IsClosed (tunnelModel : Set E3) := by
    rw [show (tunnelModel : Set E3) = {y | tunnelDefect y ≤ 0} from
      Set.ext fun y => mem_tunnelModel_iff]
    exact isClosed_le contDiff_tunnelDefect.continuous continuous_const
  have hNc : IsClosed N := by
    rw [hN]
    exact hTc.union (isClosed_iUnion_of_finite fun i => ((isCompact_tunnelCylinder.inter_left
      hmodel).image_of_continuousOn ((hφc i).mono (inter_subset_right.trans (hcylW i)))).isClosed)
  have hiff : ∀ i, ∀ y ∈ W i, φ₁ i y ∈ N ↔ tunnelDefect y ≤ 0 := by
    intro i y hy
    rw [hN, ← mem_tunnelModel_iff]
    constructor
    · rintro (h1 | h1)
      · rw [tunnelModel_eq]
        exact .inl ((hside i y hy).1 h1)
      · obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 h1
        obtain rfl : j = i := by
          by_contra hji
          exact disjoint_left.1 (hOd j i hji) (hsub j (mem_image_of_mem _ (hcylW j hz.2)))
            (e ▸ hsub i (mem_image_of_mem _ hy))
        rw [← hinj j (hcylW j hz.2) hy e]
        exact hz.1
    · intro hm
      by_cases hy2 : 1 ≤ |y 2|
      · exact .inl ((hside i y hy).2 hy2)
      · exact .inr (mem_iUnion.2 ⟨i, y, ⟨hm, (sq_add_sq_lt_one_of_mem_tunnelPiece
          ⟨hm, not_le.1 hy2⟩).le, (not_le.1 hy2).le⟩, rfl⟩)
  obtain ⟨k, hk, hNk⟩ := exists_isFlowCut_eq H.isFlow hNc fun x _ => by
    by_cases hx : ∃ i, x ∈ φ₁ i '' W i
    · obtain ⟨i, hxi⟩ := hx
      have hdi : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (φ₁ i) (W i) := fun y =>
        (hφ₁ i).isLocalDiffeomorphAt y y.2
      have hopen := _root_.IsLocalDiffeomorphOn.isOpen_image hdi (hφ₁ i).isOpen subset_rfl
      have hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (tunnelDefect ∘ invFunOn (φ₁ i) (W i))
          (φ₁ i '' W i) := by
        rintro _ ⟨y, hy, rfl⟩
        exact (contDiff_tunnelDefect.contMDiff.contMDiffAt.comp _ (contMDiffAt_invFunOn_of_injOn
          (hφ₁ i).isOpen (hinj i) hy ((hφ₁ i).isLocalDiffeomorphAt y hy)).1).contMDiffWithinAt
      refine ⟨_, hopen, hxi, _, hu, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have he : ∀ z ∈ W i, (tunnelDefect ∘ invFunOn (φ₁ i) (W i)) (φ₁ i z) = tunnelDefect z :=
        fun z hz => congrArg tunnelDefect ((hinj i).leftInvOn_invFunOn hz)
      rw [he y hy]
      refine ⟨hiff i y hy, fun h0 => ?_⟩
      obtain ⟨c, hc0, hc⟩ := (hφ₁ i).exists_speed y hy
      have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) tunnelDefect y =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((tunnelDefect ∘ invFunOn (φ₁ i) (W i)) ∘ φ₁ i) y :=
        Filter.EventuallyEq.mfderiv_eq (eventually_of_mem ((hφ₁ i).isOpen.mem_nhds hy)
          fun z hz => (he z hz).symm)
      rw [mfderiv_eq_fderiv, mfderiv_comp y
        ((hu.contMDiffAt (hopen.mem_nhds (mem_image_of_mem _ hy))).mdifferentiableAt (by simp))
        (((hφ₁ i).isLocalDiffeomorphAt y hy).contMDiffAt.mdifferentiableAt (by simp))] at h1
      rw [← hc]
      refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun h1 (c • branchField y))
      show 0 < fderiv ℝ tunnelDefect y (c • branchField y)
      rw [map_smul, smul_eq_mul]
      exact mul_pos hc0 (fderiv_tunnelDefect_pos h0)
    · refine ⟨Pᶜ, hP.isClosed.isOpen_compl, fun hmem => hx ?_, h,
        hT.cut.contMDiff.contMDiffOn, fun y hy => ⟨?_, hT.cut.pos y⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        exact ⟨i, image_mono (hcylW i) hi⟩
      · rw [hN, hT.sublevel]
        refine ⟨fun h1 => h1.resolve_right fun h2 => hy ?_, Or.inl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        exact mem_iUnion.2 ⟨i, image_mono inter_subset_right hi⟩
  -- the division of the zeros
  have hcut : H.IsCutBy k := by
    refine ⟨hk, fun b p hp => ?_⟩
    have hkN : k p < 0 ↔ p ∈ N := by
      rw [hNk]
      exact ⟨fun h1 => h1.le, fun h1 => lt_of_le_of_ne h1
        (hk.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp))⟩
    have hi : ∀ {c}, p ∈ H.zeros c → b = c := fun hj =>
      (H.isLinearZero b p hp).unique (H.isLinearZero _ p hj)
    rw [hkN]
    constructor
    · intro hpN
      rw [hN] at hpN
      rcases hpN with hpT | hpT
      · rw [hT.sublevel] at hpT
        obtain ⟨i, rfl | rfl⟩ := hT.eq_or_eq b p hp (lt_of_le_of_ne hpT (hne hp))
        · exact (hi (hT.source_mem i)).trans_le zero_le_one
        · exact (hi (hT.saddle_mem i)).le
      · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hpT
        obtain ⟨c, hc0, hc⟩ := (hφ₁ j).exists_speed y (hcylW j hy.2)
        rw [LinearZeroFlow.field_eq_zero hp] at hc
        have hz : c • branchField y = 0 :=
          (((hφ₁ j).isLocalDiffeomorphAt y (hcylW j hy.2)).mfderivToContinuousLinearEquiv
            (by simp)).injective (hc.trans (map_zero _).symm)
        obtain rfl : y = 0 := by
          ext l
          have := congrArg (fun v : E3 => v l) ((smul_eq_zero.1 hz).resolve_left hc0.ne')
          fin_cases l <;> simpa [branchField] using this
        exact (hi ((hφ₁ j).map_zero.symm ▸ hq j)).le
    · intro hi1
      interval_cases b
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsrc ▸ hp)
        exact hN ▸ .inl (compZero_mem_closedTube T i 0)
      · by_cases hps : p ∈ sad
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hps
          exact .inl (compZero_mem_closedTube T i 1)
        · set j := S.equivFin ⟨p, Finset.mem_sdiff.2 ⟨hp, hps⟩⟩
          have hj : q j = p := by simp [q, j]
          rw [← hj, ← (hφ₁ j).map_zero]
          refine (hiff j 0 (hcylW j ?_)).2 ?_
          · simp [tunnelCylinder]
          · simp [tunnelDefect, smoothTransition.zero]
  refine ⟨t, φ, a, θ, δ, P, k, ⟨fun i => ⟨fun y =>
      (hβ i y).comp _ _ ((hφ₁ i).isLocalDiffeomorphAt _ (hβW i y)),
    fun x y e => hβi i (hinj i (hβW i x) (hβW i y) e)⟩, fun i j hij => ?_, hpre⟩, hδ, hδ1, hP, ?_,
    ?_, fun j => ?_, hcut, hNk, ?_⟩
  · refine (hOd i j hij).mono ?_ ?_ <;> rintro _ ⟨y, rfl⟩
    exacts [hsub i (mem_image_of_mem _ (hβW i y)), hsub j (mem_image_of_mem _ (hβW j y))]
  · rw [show linkBody T φ = N from rfl, hN]
    exact union_subset_union_right _ (iUnion_mono fun i => image_mono inter_subset_right)
  · exact disjoint_left.2 fun z hz hzP => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hzP
      exact (hPO i hi).2 hz
  · refine disjoint_left.2 ?_
    rintro _ hz ⟨y, rfl⟩
    exact (hsub j (mem_image_of_mem _ (hβW j y))).2 hz
  · have hsad : sad ⊆ H.zeros 1 := fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact hT.saddle_mem i
    have := Finset.card_sdiff_add_card_eq_card hsad
    rw [Finset.card_image_of_injective _ fun i i' e => ((compParam_eq_iff T).1 e).1,
      Finset.card_univ, Fintype.card_fin] at this
    exact this.symm

open Classical in
/-- **Tunnels of links.**  A tube about a non-empty link in a connected closed oriented manifold
has tunnels that miss bands about meridians and parallels, together with a flow with one source,
one sink and a middle surface whose sides go to the tubes with the tunnels and to the exterior. -/
theorem exists_linkTunnels [ConnectedSpace M.carrier] (T : Knot.Tube L) (hn : 0 < n) :
    ∃ (t : ℕ) (φ : Fin t → E3 → M.carrier) (a θ : Fin n → ℝ) (δ : ℝ) (P : Set M.carrier)
      (H : HeegaardFlow M) (m : H.MiddleSurface) (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier),
      IsTunnelCharts T.closedTube φ ∧ 0 < δ ∧ δ < 1 ∧
      IsCompact P ∧ linkBody T φ ⊆ T.closedTube ∪ P ∧ Disjoint (markZone T a θ δ) P ∧
      (∀ j, Disjoint (markZone T a θ δ) (range (φ j))) ∧
      (H.zeros 1).card = t + 1 ∧
      Φ '' m.sideBelow 0 = linkBody T φ ∧
      Φ '' m.reverse.sideBelow 0 = closure (linkBody T φ)ᶜ := by
  obtain ⟨H, h, hH, hT, hsrc⟩ := exists_linearZeroFlow_isLinkTubeCut T hn
  obtain ⟨t, φ, a, θ, δ, P, k, hφ, hδ, hδ1, hP, hNP, hZP, hZφ, hcut, hNk, h1⟩ :=
    exists_isCutBy_linkBody hH hT hsrc
  have hk := hcut.cut
  obtain ⟨H', hH', hg'⟩ := hcut.exists_heegaardFlow hH
  obtain ⟨m⟩ := H'.nonempty_middleSurface
  obtain ⟨f₀, k', -, -, hk', hset, -⟩ := m.exists_isSplittingSet
  have hmove : IsFlowMovable 3 {x | k x < 0} m.lowSide := by
    rw [← hset]
    refine hH'.cut.isFlowMovable H'.contMDiff_field H'.isFlow H'.exists_tendsto_atBot
      H'.exists_tendsto_atTop hk'.cut fun p hp => ?_
    obtain ⟨i, hi⟩ := H'.exists_mem_zeros p hp
    exact (hH'.neg_iff i p hi).trans ((mem_lowSide_iff_of_mem_zeros m hi).symm.trans
      (Set.ext_iff.1 hset p).symm)
  obtain ⟨f, -, hf⟩ := hmove.exists_diffeomorph
  have hlowSide : f.symm '' m.lowSide = {x | k x < 0} := by
    rw [← hf, ← image_comp, show ⇑f.symm ∘ ⇑f = id from funext f.symm_apply_apply, image_id]
  refine ⟨t, φ, a, θ, δ, P, H', m, f.symm, hφ, hδ, hδ1, hP, hNP, hZP, hZφ, ?_, ?_, ?_⟩
  · have h0 : (H.zeros 0).card = n := by
      rw [hsrc, Finset.card_image_of_injective _ fun i i' e => ((compParam_eq_iff T).1 e).1,
        Finset.card_univ, Fintype.card_fin]
    simp only [LinearZeroFlow.genus, H'.card_zeros_zero, h0, h1] at hg'
    push_cast at hg'
    omega
  · rw [Bridge.sideBelow_zero m,
      show f.symm '' closure m.lowSide = closure (f.symm '' m.lowSide) from
        f.symm.toHomeomorph.image_closure _, hlowSide, hNk]
    refine subset_antisymm (closure_minimal (fun x (hx : k x < 0) => hx.le)
      (isClosed_le hk.contMDiff.continuous continuous_const)) fun x hx => ?_
    refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun s => H.flow s x)
      (tendsto_nhdsWithin_of_tendsto_nhds ?_) ?_
    · exact (H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
        (H.isFlow.map_zero x)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      show k (H.flow s x) < 0
      by_contra! hpos
      have h' := hk.pos_of_lt H.isFlow (s := s) (t := 0) hpos hs
      rw [H.isFlow.map_zero] at h'
      exact h'.not_ge hx
  · rw [show m.reverse.sideBelow 0 = m.lowSideᶜ by simpa using Bridge.reverse_sideBelow_zero m,
      image_compl_eq (f := ⇑f.symm) f.symm.bijective, hlowSide, hNk,
      closure_compl_sublevel hk H.isFlow]
    exact Set.ext fun x => (not_lt : ¬k x < 0 ↔ 0 ≤ k x)

end FloerAnalysis.Link

end
