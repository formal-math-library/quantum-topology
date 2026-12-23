import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LocalParameter
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement

/-!
# The ribbons of a shown picture are arcs

What a graph shows in an embedded space consists near each point of one smooth arc. A continuous
path over the heights which stays in such arcs where they are not horizontal is smooth, as the
height is then a parameter of the arc.

## Main results

* `RibbonSkein.OtherBridge.exists_directedArc`: shown pictures consist of directed arcs of one
  colour, which stop only at coupons.
* `RibbonSkein.OtherBridge.hasArcs_spacePicture`: shown pictures, and their parts in regions,
  have arcs.
* `RibbonSkein.OtherBridge.HasArcs.exists_graph`: a path over the heights in arcs is a smooth
  graph.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph ManifoldOrientation
  contMDiffAt_invFun exists_contDiff_eqOn_Icc)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding coord)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A picture keeps its arcs when it is flattened. -/
theorem HasArcs.flatten {Q : SpacePicture κ Coupon} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (h : HasArcs Q U) :
    HasArcs (flatten Q) U := by
  have hset : (OtherBridge.flatten Q).ribbonSet = Q.ribbonSet := by
    simp only [RibbonPicture.ribbonSet, OtherBridge.flatten, RibbonPicture.ribbons, image_image]
    rfl
  intro q hq hqU
  obtain ⟨γ, J, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h q (hset ▸ hq) hqU
  refine ⟨γ, J, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hset.symm ▸ h11, ?_⟩
  rintro _ ⟨d, hd, rfl⟩ t ht he
  exact h12 d hd t ht he

variable {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- A decorated point of space that a graph shows lies over a parameter of a strand, and its
direction goes to a positive multiple of the velocity. -/
theorem exists_param_of_mem_ribbons {d : Canon.Skein.RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (spacePicture φ T).ribbons) :
    ∃ e, ∃ t ∈ T.1.domain e, ∃ r : ℝ, 0 < r ∧ T.1.curve e t = φ d.framed.proj ∧
      d.colour = T.1.strandColour e ∧
      φ d.direction.proj = T.1.curve e t ∧
      (mfderiv (𝓡 3) I φ d.direction.proj d.direction.2 : E) = r • T.1.velocity e t := by
  obtain ⟨e, t, ht, r, hr, h⟩ := hd
  exact ⟨e, t, ht, r, hr, congrArg (fun x => Bundle.TotalSpace.proj x.1) h.symm,
    congrArg (fun x => x.2.2) h, congrArg (fun x => Bundle.TotalSpace.proj x.2.1) h,
    congrArg (fun x => ((x.2.1).2 : E)) h⟩

omit [FiniteDimensional ℝ E] in
/-- The two base points of a decorated point of space that a graph shows are one. -/
theorem direction_proj_of_mem_ribbons (hinj : Injective φ)
    {d : Canon.Skein.RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (spacePicture φ T).ribbons) :
    d.direction.proj = d.framed.proj := by
  obtain ⟨e, t, -, r, -, h1, -, h2, -⟩ := exists_param_of_mem_ribbons hd
  exact hinj (h2.trans h1)

/-- The points that a graph shows are those of its strands. -/
theorem ribbonSet_spacePicture (hφ : IsPositiveEmbedding o φ) :
    (spacePicture φ T).ribbonSet = strandSet φ T := by
  ext q
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, t, ht, -, -, h, -⟩ := exists_param_of_mem_ribbons hd
    exact mem_iUnion.2 ⟨e, t, ht, h⟩
  · intro hq
    obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 (show φ q ∈ ⋃ e, T.1.curve e '' T.1.domain e from hq)
    obtain ⟨n, hn⟩ := (hφ.bijective_mfderiv q).2 ((T.1.band e t).2 : E)
    obtain ⟨v, hv⟩ := (hφ.bijective_mfderiv q).2 ((1 : ℝ) • T.1.velocity e t : E)
    refine ⟨(⟨q, n⟩, ⟨q, v⟩, T.1.strandColour e), ⟨e, t, ht, 1, one_pos, ?_⟩, rfl⟩
    exact Prod.ext (Bundle.TotalSpace.ext he.symm (heq_of_eq hn))
      (Prod.ext (Bundle.TotalSpace.ext he.symm (heq_of_eq hv)) rfl)

/-- **Shown pictures consist of directed arcs.** Near a point of a strand what the graph shows
is one smooth arc of one colour along its velocity, which stops at the point only at a coupon. -/
theorem exists_directedArc [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ (spacePicture φ T).ribbonSet) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (J : Set ℝ) (N : Set (EuclideanSpace ℝ (Fin 3))) (k : κ),
        ContDiff ℝ ∞ γ ∧ γ 0 = q ∧ deriv γ 0 ≠ 0 ∧
      Convex ℝ J ∧ IsCompact J ∧ (0 : ℝ) ∈ J ∧ J.Nontrivial ∧ (q ∉ couponSet φ T → J ∈ 𝓝 0) ∧
      IsOpen N ∧ q ∈ N ∧ InjOn γ J ∧
      (spacePicture φ T).ribbonSet ∩ N = γ '' J ∩ N ∧
      ∀ d ∈ (spacePicture φ T).ribbons, ∀ t ∈ J, d.framed.proj = γ t →
        d.colour = k ∧ ∃ r : ℝ, 0 < r ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3))
            = r • deriv γ t := by
  obtain ⟨d, hd, rfl⟩ := hq
  obtain ⟨e, u₀, hu₀, r, hr, hcurve, -⟩ := exists_param_of_mem_ribbons hd
  set q := d.framed.proj
  obtain ⟨L, N, hN, hmemN, hL, hLleft, honly⟩ := T.1.exists_localParameter e hu₀
  have hcont := (T.1.contMDiffOn_curve e).continuousOn
  set O := range φ ∩ N with hO_def
  have hO : IsOpen O := hφ.1.isOpen_range.inter hN
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem ((hcont u₀ hu₀).preimage_mem_nhdsWithin
      (hO.mem_nhds ⟨⟨q, hcurve.symm⟩, hmemN⟩)) hLleft)
  obtain ⟨α, β, hαβ, hu₀J, hJdom, hJball, hJnhds, hJint⟩ : ∃ α β : ℝ, α < β ∧ u₀ ∈ Icc α β ∧
      Icc α β ⊆ T.1.domain e ∧ Icc α β ⊆ Metric.ball u₀ δ ∧
      (∀ u ∈ T.1.domain e, |u - u₀| < δ / 2 → u ∈ Icc α β) ∧
      (q ∉ couponSet φ T → u₀ ∈ Ioo α β) := by
    rcases e with i | i
    · refine ⟨u₀ - δ / 2, u₀ + δ / 2, by linarith, ⟨by linarith, by linarith⟩,
        fun _ _ => mem_univ _, fun u hu => ?_, fun u _ hu => ?_,
        fun _ => ⟨by linarith, by linarith⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      · constructor <;> linarith [(abs_lt.1 hu).1, (abs_lt.1 hu).2]
    · have h01 : u₀ ∈ Icc (0 : ℝ) 1 := hu₀
      refine ⟨max 0 (u₀ - δ / 2), min 1 (u₀ + δ / 2), ?_, ⟨?_, ?_⟩, fun u hu => ?_, fun u hu => ?_,
        fun u hu hu' => ?_, fun hq => ?_⟩
      · refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_) <;> linarith [h01.1, h01.2]
      · exact max_le h01.1 (by linarith)
      · exact le_min h01.2 (by linarith)
      · exact ⟨(max_le_iff.1 hu.1).1, (le_min_iff.1 hu.2).1⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [(max_le_iff.1 hu.1).2, (le_min_iff.1 hu.2).2]
      · exact ⟨max_le hu.1 (by linarith [(abs_lt.1 hu').1]),
          le_min hu.2 (by linarith [(abs_lt.1 hu').2])⟩
      · have hend : ∀ b : Fin 2, u₀ ≠ ((b : ℕ) : ℝ) := fun b hb => by
          rcases he : T.1.endpoint (i, b) with ⟨c, p⟩ | j
          · refine hq
                (mem_iUnion.2 ⟨c, (T.1.label c).portPoint p, (T.1.label c).portPoint_mem p, ?_⟩)
            rw [← (T.1.attached i b c p he).2.2.1, ← hb]
            exact hcurve
          · exact Fin.elim0 (Fin.cast T.2 j)
        exact ⟨max_lt (h01.1.lt_of_ne' (by simpa using hend 0)) (by linarith),
          lt_min (h01.2.lt_of_ne (by simpa using hend 1)) (by linarith)⟩
  have hin : ∀ u ∈ Icc α β, T.1.curve e u ∈ O ∧ L (T.1.curve e u) = u := fun u hu =>
    hball ⟨hJball hu, hJdom hu⟩
  set g₀ : ℝ → (EuclideanSpace ℝ (Fin 3)) := fun s => invFun φ (T.1.curve e (u₀ + s))
  set a := α - u₀
  set b := β - u₀
  have hab : a < b := by simp only [a, b]; linarith
  have hmaps : ∀ s ∈ Icc a b, u₀ + s ∈ Icc α β := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg₀ : ∀ s ∈ Icc a b, φ (g₀ s) = T.1.curve e (u₀ + s) := fun s hs =>
    invFun_eq (hin _ (hmaps s hs)).1.1
  have hsmooth : ContDiffOn ℝ ∞ g₀ (Icc a b) := fun s hs => by
    refine contMDiffWithinAt_iff_contDiffWithinAt.1 ?_
    have hc : ContMDiffWithinAt 𝓘(ℝ) I ∞ (fun s => T.1.curve e (u₀ + s)) (Icc a b) s :=
      ((T.1.contMDiffOn_curve e) _ (hJdom (hmaps s hs))).comp s
        ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun s : ℝ => u₀ + s).contMDiff.contMDiffAt
          |>.contMDiffWithinAt)
        fun x hx => hJdom (hmaps x hx)
    have hi : ContMDiffAt I 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) ∞ (invFun φ) (T.1.curve e (u₀ + s)) :=
      hg₀ s hs ▸ contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv _)
    exact hi.comp_contMDiffWithinAt s hc
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_eqOn_Icc hab hsmooth
  have hφg : ∀ s ∈ Icc a b, φ (g s) = T.1.curve e (u₀ + s) := fun s hs => by
    rw [hgeq hs, hg₀ s hs]
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨by linarith [hu₀J.1], by linarith [hu₀J.2]⟩
  have hvel : ∀ s ∈ Icc a b,
      (mfderiv (𝓡 3) I φ (g s) (deriv g s) : E) = T.1.velocity e (u₀ + s) := fun s hs => by
    have hd := ((hg.differentiable (by simp)) s).hasDerivAt
    have h1 : HasMFDerivWithinAt 𝓘(ℝ) I (φ ∘ g) (Icc a b) s
        ((mfderiv (𝓡 3) I φ (g s)).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (deriv g s))) :=
      (((hφ.2.1 (g s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt)).hasMFDerivWithinAt
    have hT := ((T.1.contMDiffOn_curve e) _ (hJdom (hmaps s hs))).mdifferentiableWithinAt
      (n := ∞) (by simp)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ) I (fun x => T.1.curve e (u₀ + x)) (Icc a b) s
        ((mfderivWithin 𝓘(ℝ) I (T.1.curve e) (T.1.domain e) (u₀ + s)).comp
          (ContinuousLinearMap.id ℝ ℝ)) :=
      hT.hasMFDerivWithinAt.comp s
        (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
          ((hasFDerivAt_id s).const_add u₀).hasFDerivWithinAt)
        fun x hx => hJdom (hmaps x hx)
    have h3 := h2.congr_of_eventuallyEq (f₁ := φ ∘ g)
      (eventually_nhdsWithin_of_forall hφg) (hφg s hs)
    have key := (uniqueDiffOn_Icc hab).uniqueMDiffOn s hs |>.eq h1 h3
    have := DFunLike.congr_fun key (1 : ℝ)
    exact ((congrArg (mfderiv (𝓡 3) I φ (g s)) (one_smul ℝ (deriv g s)).symm).trans this)
  set N' := φ ⁻¹' (N ∩ L ⁻¹' Ioo (u₀ - δ / 2) (u₀ + δ / 2))
  have hg0 : g 0 = q := hφ.1.injective ((hφg 0 h0).trans (by rw [add_zero, hcurve]))
  refine ⟨g, Icc a b, N', T.1.strandColour e, hg, hg0, ?_, convex_Icc a b, isCompact_Icc, h0,
    ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩, fun hq => ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro hz
    refine (T.1.linearIndependent_band e hu₀).ne_zero (0 : Fin 2) ?_
    have := hvel 0 h0
    rw [add_zero] at this
    exact this.symm.trans ((congrArg (mfderiv (𝓡 3) I φ (g 0)) hz).trans (map_zero _))
  · exact Icc_mem_nhds (by linarith [(hJint hq).1]) (by linarith [(hJint hq).2])
  · exact (hL.continuousOn.isOpen_inter_preimage hN isOpen_Ioo).preimage hφ.1.continuous
  · refine ⟨?_, ?_⟩
    · exact hcurve ▸ hmemN
    · show L (φ q) ∈ Ioo (u₀ - δ / 2) (u₀ + δ / 2)
      rw [← hcurve, (hin u₀ hu₀J).2]
      exact ⟨by linarith, by linarith⟩
  · intro s hs t ht hst
    have := congrArg (L ∘ φ) hst
    simp only [comp_apply, hφg s hs, hφg t ht, (hin _ (hmaps s hs)).2,
      (hin _ (hmaps t ht)).2] at this
    linarith
  · rw [ribbonSet_spacePicture hφ]
    ext x
    constructor
    · rintro ⟨hx, hxN⟩
      obtain ⟨e', t', ht', he'⟩ :=
          mem_iUnion.1 (show φ x ∈ ⋃ e, T.1.curve e '' T.1.domain e from hx)
      obtain ⟨rfl, hLdom, hLband⟩ := honly e' t' ht' (he' ▸ hxN.1)
      rw [he'] at hLdom hLband
      have hm : L (φ x) ∈ Icc α β := hJnhds _ hLdom (abs_lt.2
        ⟨by linarith [hxN.2.1], by linarith [hxN.2.2]⟩)
      have hs : L (φ x) - u₀ ∈ Icc a b := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      refine ⟨⟨_, hs, hφ.1.injective ?_⟩, hxN⟩
      rw [hφg _ hs, add_sub_cancel, ← he']
      exact congrArg Bundle.TotalSpace.proj (by rw [he']; exact hLband)
    · rintro ⟨⟨s, hs, rfl⟩, hxN⟩
      exact ⟨mem_iUnion.2 ⟨e, _, hJdom (hmaps s hs), (hφg s hs).symm⟩, hxN⟩
  · intro d' hd' s hs hds
    obtain ⟨e', t', ht', r', hr', hc', hcol, -, hdir⟩ := exists_param_of_mem_ribbons hd'
    rw [hds, hφg s hs] at hc'
    obtain ⟨rfl, -⟩ := honly e' t' ht' (hc' ▸ (hin _ (hmaps s hs)).1.2)
    refine ⟨hcol, r', hr', (hφ.bijective_mfderiv (g s)).1 ?_⟩
    rw [direction_proj_of_mem_ribbons hφ.1.injective hd', hds] at hdir
    rw [T.1.velocity_eq_of_curve_eq ht' (hJdom (hmaps s hs)) hc', ← hvel s hs] at hdir
    exact hdir.trans (map_smul _ r' _).symm

omit [FiniteDimensional ℝ E] in
/-- The points that a picture shows in a region are its points there. -/
theorem ribbonSet_restrict (P : SpacePicture κ Coupon) (C : Set (EuclideanSpace ℝ (Fin 3))) :
    (P.restrict C).ribbonSet = P.ribbonSet ∩ C :=
  Canon.Skein.RibbonTangle.restrict_ribbonSet C

/-- **Shown pictures have arcs.** Near a point of a strand in the interior of a region what the
graph shows in the region is one smooth arc. -/
theorem hasArcs_spacePicture [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (C : Set (EuclideanSpace ℝ (Fin 3))) :
    HasArcs ((spacePicture φ T).restrict C) (interior C) := by
  intro q hq hqC
  rw [ribbonSet_restrict] at hq
  obtain ⟨γ, J, N, k, h1, h2, h3, h4, h5, h6, h7, -, h8, h9, h10, h11, h12⟩ :=
    exists_directedArc hφ T hq.1
  refine ⟨γ, J, N ∩ interior C, h1, h2, h3, h4, h5, h6, h7, h8.inter isOpen_interior,
    ⟨h9, hqC⟩, h10, ?_, fun d hd t ht he => ?_⟩
  · rw [ribbonSet_restrict, inter_assoc, inter_left_comm C, inter_eq_right.2 interior_subset,
      ← inter_assoc, h11, inter_assoc]
  · obtain ⟨-, r, hr, hdd⟩ := h12 d hd.1 t ht he
    exact ⟨r, hr.ne', hdd⟩

/-- What a graph shows has arcs everywhere, flattened or not. -/
theorem hasArcs_flatten_spacePicture [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) : HasArcs (flatten (spacePicture φ T)) univ := by
  have h := (hasArcs_spacePicture hφ T univ).flatten
  rw [interior_univ] at h
  have e : (spacePicture φ T).restrict univ = spacePicture φ T :=
    Prod.ext (Set.ext fun d => ⟨And.left, fun hd => ⟨hd, trivial⟩⟩)
      (Set.ext fun c => ⟨And.left, fun hc => ⟨hc, ⟨0, left_mem_Icc.2 zero_le_one⟩, trivial⟩⟩)
  rwa [e] at h

/-- **A path over the heights in arcs is a smooth graph**, and the ribbons run along it. -/
theorem HasArcs.exists_graph {Q : SpacePicture κ Coupon} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (h : HasArcs Q U)
    {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} {lo hi : ℝ} (hlh : lo < hi)
    (hγ : ContinuousOn γ (Icc lo hi))
    (hmem : ∀ y ∈ Icc lo hi, γ y ∈ Q.ribbonSet ∩ U) (hy : ∀ y ∈ Icc lo hi, γ y 1 = y)
    (hne : ∀ d ∈ Q.ribbons, ∀ y ∈ Icc lo hi, d.framed.proj = γ y → coord 1 d.direction ≠ 0) :
    ∃ g : ℝ → (EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ g ∧ (∀ y, g y 1 = y) ∧ EqOn g γ (Icc lo hi) ∧
      ∀ d ∈ Q.ribbons, ∀ y ∈ Icc lo hi, d.framed.proj = γ y →
        ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : (EuclideanSpace ℝ (Fin 3))) = r • deriv g y := by
  have hloc : ∀ y₀ ∈ Icc lo hi, ContDiffWithinAt ℝ ∞ γ (Icc lo hi) y₀ ∧
      ∀ d ∈ Q.ribbons, d.framed.proj = γ y₀ →
        ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : (EuclideanSpace ℝ (Fin 3)))
            = r • derivWithin γ (Icc lo hi) y₀ := by
    intro y₀ hy₀
    obtain ⟨c, J, N, hc, hc0, -, -, hJ, h0J, -, hN, hqN, hinj, hset, hdir⟩ :=
      h (γ y₀) (hmem y₀ hy₀).1 (hmem y₀ hy₀).2
    set p : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := EuclideanSpace.proj 1
    set f : ℝ → ℝ := fun s => c s 1
    have hf : ContDiffAt ℝ ∞ f 0 := (p.contDiff.comp hc).contDiffAt
    obtain ⟨d₀, hd₀, hd₀q⟩ := (hmem y₀ hy₀).1
    obtain ⟨r₀, hr₀, hd₀dir⟩ := hdir d₀ hd₀ 0 h0J (hd₀q.trans hc0.symm)
    set v : ℝ := (deriv c 0) 1
    have hv : v ≠ 0 := fun h0 => hne d₀ hd₀ y₀ hy₀ hd₀q (by
      show p d₀.direction.2 = 0
      rw [hd₀dir, map_smul, show p (deriv c 0) = v from rfl, h0, smul_zero])
    have hfd : HasDerivAt f v 0 :=
      p.hasFDerivAt.comp_hasDerivAt 0 ((hc.differentiable (by simp)) 0).hasDerivAt
    have hfe : HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 v hv) :
        ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
      refine hfd.hasFDerivAt.congr_fderiv ?_
      ext
      simp
    set k := hf.localInverse hfe (by simp)
    have hfy : f 0 = y₀ := by simp only [f, hc0, hy y₀ hy₀]
    have hk : ContDiffAt ℝ ∞ k y₀ := hfy ▸ hf.to_localInverse hfe (by simp)
    have hky : k y₀ = 0 := hfy ▸ hf.localInverse_apply_image hfe (by simp)
    obtain ⟨ε, hε, hleft⟩ := Metric.eventually_nhds_iff.1
      ((hf.hasStrictFDerivAt' hfe (by simp)).eventually_left_inverse : ∀ᶠ s in 𝓝 0, k (f s) = s)
    have hfar : IsClosed (c '' (J \ Metric.ball 0 ε)) :=
      ((hJ.diff Metric.isOpen_ball).image hc.continuous).isClosed
    have hfar' : γ y₀ ∉ c '' (J \ Metric.ball 0 ε) := by
      rintro ⟨s, ⟨hs, hsε⟩, he⟩
      exact hsε (hinj hs h0J (he.trans hc0.symm) ▸ Metric.mem_ball_self hε)
    have hev : γ =ᶠ[𝓝[Icc lo hi] y₀] c ∘ k := by
      filter_upwards [self_mem_nhdsWithin, (hγ y₀ hy₀).preimage_mem_nhdsWithin (hN.mem_nhds hqN),
        (hγ y₀ hy₀).preimage_mem_nhdsWithin (hfar.isOpen_compl.mem_nhds hfar')] with y hyI hyN hyf
      obtain ⟨⟨s, hs, hsy⟩, -⟩ := hset.subset ⟨(hmem y hyI).1, hyN⟩
      have hsε : s ∈ Metric.ball (0 : ℝ) ε := by_contra fun hn => hyf ⟨s, ⟨hs, hn⟩, hsy⟩
      have hky : k y = s := by
        have : f s = y := by simp only [f, hsy, hy y hyI]
        rw [← this]
        exact hleft hsε
      rw [comp_apply, hky, hsy]
    refine ⟨(hc.contDiffAt.comp y₀ hk).contDiffWithinAt.congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hy₀), fun d hd hdy => ?_⟩
    have hkd := (hk.differentiableAt (by simp)).hasDerivAt
    have hid : v * deriv k y₀ = 1 := by
      have h1 : HasDerivAt (f ∘ k) (v * deriv k y₀) y₀ := (hky.symm ▸ hfd).comp y₀ hkd
      have h2 : ∀ᶠ y in 𝓝 y₀, f (k y) = y :=
        hfy ▸ (hf.hasStrictFDerivAt' hfe (by simp)).eventually_right_inverse
      exact h1.unique ((hasDerivAt_id y₀).congr_of_eventuallyEq h2)
    have hc1 : HasDerivAt c (deriv c 0) (k y₀) := by
      rw [hky]; exact ((hc.differentiable (by simp)) 0).hasDerivAt
    have hcd : HasDerivAt (c ∘ k) (deriv k y₀ • deriv c 0) y₀ := hc1.scomp y₀ hkd
    have hd' : derivWithin γ (Icc lo hi) y₀ = deriv k y₀ • deriv c 0 := by
      rw [hev.derivWithin_eq (hev.self_of_nhdsWithin hy₀),
        hcd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlh y₀ hy₀)]
    obtain ⟨r, hr, hdd⟩ := hdir d hd 0 h0J (hdy.trans hc0.symm)
    refine ⟨r * v, mul_ne_zero hr hv, ?_⟩
    rw [hd', hdd, smul_smul, mul_assoc, hid, mul_one]
  obtain ⟨g₁, hg₁, hg₁eq⟩ := exists_contDiff_eqOn_Icc hlh fun y hy' => (hloc y hy').1
  set p : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := EuclideanSpace.proj 1
  set g : ℝ → (EuclideanSpace ℝ (Fin 3)) := fun y =>
      g₁ y + (y - p (g₁ y)) • EuclideanSpace.single 1 1
  have hgeq : EqOn g γ (Icc lo hi) := fun y hy' => by
    have : p (g₁ y) = y := by rw [hg₁eq hy']; exact hy y hy'
    simp only [g, this, sub_self, zero_smul, add_zero]
    exact hg₁eq hy'
  have hg : ContDiff ℝ ∞ g :=
    hg₁.add ((contDiff_id.sub (p.contDiff.comp hg₁)).smul contDiff_const)
  refine ⟨g, hg, fun y => by simp [g, p], hgeq, fun d hd y hy' hdy => ?_⟩
  obtain ⟨r, hr, hd'⟩ := (hloc y hy').2 d hd hdy
  refine ⟨r, hr, hd'.trans ?_⟩
  rw [← ((hg.differentiable (by simp)) y).derivWithin (uniqueDiffOn_Icc hlh y hy'),
    derivWithin_congr hgeq (hgeq hy')]

end RibbonSkein.OtherBridge
