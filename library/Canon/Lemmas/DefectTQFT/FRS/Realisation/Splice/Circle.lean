/-
Splices of networks along the circles of discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Arc
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Copy

/-!
# Splices along circles

A planar network which meets the circle of a disc in one point, where it leaves the disc, can be
cut along the circle.  A splice is in the region, planar and runs around a centre as the networks it
is made from.

## Main results

* `DefectTQFT.FRS.Network.isSpliceable_openPart`: networks which leave a disc once.
* `DefectTQFT.FRS.Network.IsSplice.strand_sq_lt`, `DefectTQFT.FRS.Network.IsSplice.isInRegion`: splices in the region.
* `DefectTQFT.FRS.Network.IsSplice.isPlanarIn`: planar splices.
* `DefectTQFT.FRS.Network.Heads.of_sameAt`: the sign of a copy of a ribbon point.
-/

open CategoryTheory MonoidalCategory Set Filter
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N N' H : Network X}

/-- **A network which leaves a disc once can be cut along its circle.** -/
theorem isSpliceable_openPart {W : Net.Disc X.carrier} {U : Set X.carrier} (hU : W.rim ⊆ U)
    (hband : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U →
      (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1))
    (hc : ∀ c, Disjoint (N.plaque c '' unitSquare) W.rim)
    (hend : ∀ r e, (N.strand r (level e)).1 ∉ W.rim)
    (honce : (N.trace ∩ W.rim).Subsingleton)
    (hout : ∀ x ∈ N.trace ∩ W.rim, x ∈ closure (N.trace \ W.carrier)) :
    N.IsSpliceable W.openPart U := by
  have hcl : closure W.openPart ⊆ W.openPart ∪ W.rim := fun x hx =>
    W.openPart_union_rim.symm ▸ W.closure_openPart_subset hx
  have hfr : ∀ {x}, x ∈ closure W.openPart → x ∉ W.openPart → x ∈ W.rim :=
    fun hx hn => (hcl hx).resolve_left hn
  -- one time on the circle
  have huniq : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ W.rim →
      (N.strand r' s').1 ∈ W.rim → r = r' ∧ s = s' := fun r r' s hs s' hs' h h' =>
    N.strand_injective r r' s hs s' hs' (Prod.ext
      (honce ⟨Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩), h⟩
        ⟨Or.inr (mem_iUnion.2 ⟨r', s', hs', rfl⟩), h'⟩)
      ((hband r s hs (hU h)).1.trans (hband r' s' hs' (hU h')).1.symm))
  -- between a time inside and one outside there is one on the circle
  have hcross : ∀ r, ∀ a ∈ N.outsideTimes W.openPart r, ∀ c ∈ Icc (0 : ℝ) 1,
      (N.strand r c).1 ∈ W.openPart →
      ∃ t ∈ Icc (min a c) (max a c), t ≠ c ∧ (N.strand r t).1 ∈ W.rim := by
    intro r a ha c hc' hin
    have hsub : uIcc a c ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ha.1 hc'
    by_contra hcon
    push Not at hcon
    have hne : ∀ t ∈ uIcc a c, (N.strand r t).1 ∈ W.openPart ∪ W.carrierᶜ := fun t ht => by
      by_cases h : (N.strand r t).1 ∈ W.carrier
      · rw [← W.openPart_union_rim] at h
        rcases h with h | h
        · exact Or.inl h
        · rcases eq_or_ne t c with rfl | htc
          · exact Or.inl hin
          · exact absurd h (hcon t ht htc)
      · exact Or.inr h
    have hpre := (isPreconnected_uIcc (a := a) (b := c)).image _
      ((N.continuousOn_fst_strand r).mono hsub)
    obtain ⟨y, -, h1, h2⟩ := hpre _ _ W.isOpen_openPart W.isClosed_carrier.isOpen_compl
      (image_subset_iff.2 hne) ⟨_, mem_image_of_mem _ right_mem_uIcc, hin⟩
      ⟨_, mem_image_of_mem _ left_mem_uIcc, ((hne a left_mem_uIcc).resolve_left ha.2)⟩
    exact h2 (W.openPart_subset_carrier h1)
  refine ⟨fun c => ?_, fun r => ⟨?_, ?_⟩, fun r => ⟨fun a ha b hb t ht => ?_⟩, fun r hne => ?_,
    hband⟩
  · by_cases h : ∃ q ∈ N.plaque c '' unitSquare, q ∈ W.openPart
    · refine Or.inl fun x hx => ?_
      by_contra hn
      obtain ⟨q, hq, hqO⟩ := h
      have hpre := ((isPreconnected_Icc.prod isPreconnected_Icc).image _
        (N.plaque_contMDiffOn c).continuousOn)
      obtain ⟨y, -, h1, h2⟩ := hpre W.openPart W.carrierᶜ W.isOpen_openPart
        W.isClosed_carrier.isOpen_compl
        (fun z hz => by
          by_cases hzc : z ∈ W.carrier
          · rw [← W.openPart_union_rim] at hzc
            exact Or.inl (hzc.resolve_right fun h' => disjoint_left.1 (hc c) hz h')
          · exact Or.inr hzc)
        ⟨q, hq, hqO⟩ ⟨x, hx, fun hxc => by
          rw [← W.openPart_union_rim] at hxc
          exact hxc.elim hn fun h' => disjoint_left.1 (hc c) hx h'⟩
      exact h2 (W.openPart_subset_carrier h1)
    · push Not at h
      exact Or.inr (disjoint_left.2 fun x hx hxc =>
        (hcl hxc).elim (h x hx) fun h' => disjoint_left.1 (hc c) hx h')
  · exact fun h => hend r false (W.frontier_openPart_subset h)
  · exact fun h => hend r true (W.frontier_openPart_subset h)
  · refine ⟨⟨ha.1.1.trans ht.1, ht.2.trans hb.1.2⟩, fun hin => ?_⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.1.trans ht.1, ht.2.trans hb.1.2⟩
    obtain ⟨t₁, h₁, hn₁, hr₁⟩ := hcross r a ha t htI hin
    obtain ⟨t₂, h₂, hn₂, hr₂⟩ := hcross r b hb t htI hin
    rw [min_eq_left ht.1, max_eq_right ht.1] at h₁
    rw [min_eq_right ht.2, max_eq_left ht.2] at h₂
    obtain ⟨-, e⟩ := huniq r r t₁ ⟨ha.1.1.trans h₁.1, h₁.2.trans htI.2⟩ t₂
      ⟨htI.1.trans h₂.1, h₂.2.trans hb.1.2⟩ hr₁ hr₂
    exact hn₁ (le_antisymm h₁.2 (e ▸ h₂.1))
  · obtain ⟨s₀, hs₀⟩ := hne
    by_cases hrim : (N.strand r s₀).1 ∈ W.rim
    · -- the ribbon goes on outside
      have hcomp : ∀ ρ, IsCompact (closure (Icc (0 : ℝ) 1 ∩
          (fun s => (N.strand ρ s).1) ⁻¹' W.carrierᶜ)) := fun ρ =>
        isCompact_Icc.of_isClosed_subset isClosed_closure
          (closure_minimal inter_subset_left isClosed_Icc)
      have hsub : N.trace \ W.carrier ⊆ (⋃ c, N.plaque c '' unitSquare) ∪ ⋃ ρ,
          (fun s => (N.strand ρ s).1) '' closure (Icc (0 : ℝ) 1 ∩
            (fun s => (N.strand ρ s).1) ⁻¹' W.carrierᶜ) := by
        rintro x ⟨hx | hx, hn⟩
        · exact Or.inl hx
        · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hx
          exact Or.inr (mem_iUnion.2 ⟨ρ, s, subset_closure ⟨hs, hn⟩, rfl⟩)
      have hcls : IsClosed ((⋃ c, N.plaque c '' unitSquare) ∪ ⋃ ρ,
          (fun s => (N.strand ρ s).1) '' closure (Icc (0 : ℝ) 1 ∩
            (fun s => (N.strand ρ s).1) ⁻¹' W.carrierᶜ)) :=
        (isClosed_iUnion_of_finite fun c => (N.isCompact_image_plaque c).isClosed).union
          (isClosed_iUnion_of_finite fun ρ => ((hcomp ρ).image_of_continuousOn
            ((N.continuousOn_fst_strand ρ).mono
              (closure_minimal inter_subset_left isClosed_Icc))).isClosed)
      rcases closure_minimal hsub hcls (hout _ ⟨Or.inr (mem_iUnion.2 ⟨r, s₀, hs₀.1, rfl⟩), hrim⟩)
        with h | h
      · obtain ⟨c, hx⟩ := mem_iUnion.1 h
        exact absurd hrim (disjoint_left.1 (hc c) hx)
      · obtain ⟨ρ, s', hs', e⟩ := mem_iUnion.1 h
        have hs'I : s' ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_left isClosed_Icc hs'
        have e' : (N.strand ρ s').1 = (N.strand r s₀).1 := e
        obtain ⟨rfl, rfl⟩ := huniq ρ r s' hs'I s₀ hs₀.1 (e'.symm ▸ hrim) hrim
        obtain ⟨u, hu, hu'⟩ := Set.nonempty_of_mem hs' |> closure_nonempty_iff.1
        exact ⟨s', hs₀, u, ⟨hu, fun h' => hu' (W.openPart_subset_carrier h')⟩, fun e₁ =>
          hu' (e₁ ▸ W.rim_subset_carrier hrim)⟩
    · -- a neighbourhood of times is outside
      have hn : (N.strand r s₀).1 ∉ W.carrier := fun h => by
        rw [← W.openPart_union_rim] at h
        exact h.elim hs₀.2 hrim
      have hev : ∀ᶠ u in 𝓝[Icc 0 1] s₀, (N.strand r u).1 ∈ W.carrierᶜ :=
        (N.continuousOn_fst_strand r s₀ hs₀.1).eventually_mem
          (W.isClosed_carrier.isOpen_compl.mem_nhds hn)
      have : (𝓝[Ioo (0 : ℝ) 1 \ {s₀}] s₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        rw [sdiff_eq]
        exact closure_minimal ((dense_compl_singleton s₀).open_subset_closure_inter isOpen_Ioo)
          isClosed_closure (closure_Ioo (zero_ne_one (α := ℝ)) ▸ hs₀.1)
      obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsWithin_mono _
        ((sdiff_subset (s := Ioo (0 : ℝ) 1) (t := {s₀})).trans Ioo_subset_Icc_self))).and
          self_mem_nhdsWithin).exists
      exact ⟨s₀, hs₀, u, ⟨Ioo_subset_Icc_self hu'.1, fun h => hu (W.openPart_subset_carrier h)⟩,
        fun e₁ => hu'.2 e₁.symm⟩

/-- **A splice is strictly in the region** between its ends when the two networks are. -/
theorem IsSplice.strand_sq_lt {h : X.carrier → ℝ} {O U : Set X.carrier} (hH : IsSplice O N N' H)
    (hN' : N'.IsSpliceable O U) (hO : IsOpen O)
    (hin : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).2 ^ 2 < h (N.strand r s).1)
    (hin' : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N'.strand r s).2 ^ 2 < h (N'.strand r s).1)
    (r : Fin H.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (H.strand r s).2 ^ 2 < h (H.strand r s).1 := by
  rcases hH.ribbon r with ⟨ρ, -, e, -, -⟩ | ⟨r', a, c, σ, -, hsp⟩
  · rw [e]
    exact hin ρ s hs
  · rcases hsp.exists_inner hO (fun i e => by
        cases e
        exacts [(hN'.ends i).1, (hN'.ends i).2]) hs with ⟨ρ, u, hu, e⟩ | ⟨i, u, hu, e⟩
    · rw [e]
      exact hin ρ u hu
    · rw [e]
      exact hin' i u hu

/-- **A splice is in the region** when the two networks are between their ends and their free
ends on the two sides are on the double. -/
theorem IsSplice.isInRegion {D : Double X} {O U : Set X.carrier} (hH : IsSplice O N N' H)
    (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U) (hO : IsOpen O)
    (hin : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).2 ^ 2 < D.height (N.strand r s).1)
    (hin' : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N'.strand r s).2 ^ 2 < D.height (N'.strand r s).1)
    (hfree : ∀ b, N.graph.IsFree b → (N.strand b.1 (level b.2)).1 ∈ O →
      (N.strand b.1 (level b.2)).2 ^ 2 = D.height (N.strand b.1 (level b.2)).1)
    (hfree' : ∀ b, N'.graph.IsFree b → (N'.strand b.1 (level b.2)).1 ∉ O →
      (N'.strand b.1 (level b.2)).2 ^ 2 = D.height (N'.strand b.1 (level b.2)).1) :
    H.IsInRegion D := by
  refine ⟨fun r s hs => hH.strand_sq_lt hN' hO hin hin' r hs, fun b hb => ?_⟩
  rcases hH.isFree_source hN hN' hb with ⟨hm, ρ, hf, e⟩ | ⟨hm, ρ, hf, e⟩
  · rw [e] at hm ⊢
    exact hfree (ρ, b.2) hf hm
  · rw [e] at hm ⊢
    exact hfree' (ρ, b.2) hf hm

/-- **A splice is planar** where the two networks are on their sides. -/
theorem IsSplice.isPlanarIn {O S S₁ S₂ : Set X.carrier} (hH : IsSplice O N N' H)
    (h₁ : S ∩ O = S₁ ∩ O) (h₂ : S \ O = S₂ \ O) (hN : N.IsPlanarIn S₁) (hN' : N'.IsPlanarIn S₂) :
    H.IsPlanarIn S := by
  have hin : ∀ {x}, x ∈ O → (x ∈ S ↔ x ∈ S₁) := fun {x} hx => by
    simpa [hx] using Set.ext_iff.1 h₁ x
  have hout : ∀ {x}, x ∉ O → (x ∈ S ↔ x ∈ S₂) := fun {x} hx => by
    simpa [hx] using Set.ext_iff.1 h₂ x
  refine ⟨fun c q hq hx => ?_, fun c q hq hx => ?_, fun r s hs hx => ?_, fun r s hs hx => ?_,
    fun r s hs hx => ?_⟩
  · rcases hH.coupon c with ⟨hsub, c₀, h⟩ | ⟨hd, c₀, h⟩
    · rw [h.plaque] at hx hsub ⊢
      have hm := hsub (mem_image_of_mem _ hq)
      exact fun y hy => (hin (hsub hy)).2 (hN.coupon_subset c₀ q hq ((hin hm).1 hx) hy)
    · rw [h.plaque] at hx hd ⊢
      have hn : ∀ y ∈ N'.plaque c₀ '' unitSquare, y ∉ O := fun y hy h' =>
        disjoint_left.1 hd hy (subset_closure h')
      exact fun y hy => (hout (hn y hy)).2
        (hN'.coupon_subset c₀ q hq ((hout (hn _ (mem_image_of_mem _ hq))).1 hx) hy)
  · by_cases hm : H.plaque c q ∈ O
    · obtain ⟨c₀, h⟩ := hH.exists_copy_in hq hm
      refine h.isFanOrEdge (hN.coupon c₀ q hq ?_)
      rw [← h.plaque]
      exact (hin hm).1 hx
    · obtain ⟨c₀, h⟩ := hH.exists_copy_out hq hm
      refine h.isFanOrEdge (hN'.coupon c₀ q hq ?_)
      rw [← h.plaque]
      exact (hout hm).1 hx
  all_goals
    by_cases hm : (H.strand r s).1 ∈ O
    · obtain ⟨ρ, u, hu, hcol, ep, ef, -⟩ := hH.exists_source_in r hs hm
      have hx' : (N.strand ρ u).1 ∈ S₁ := ep ▸ (hin hm).1 hx
      first
        | exact (congrArg Prod.snd ep).trans (hN.slice ρ u hu hx')
        | exact ef.trans (hN.framing ρ u hu hx')
        | exact hcol.trans (hN.colour ρ u hu hx')
    · obtain ⟨ρ, u, hu, hcol, ep, ef, -⟩ := hH.exists_source_out r hs hm
      have hx' : (N'.strand ρ u).1 ∈ S₂ := ep ▸ (hout hm).1 hx
      first
        | exact (congrArg Prod.snd ep).trans (hN'.slice ρ u hu hx')
        | exact ef.trans (hN'.framing ρ u hu hx')
        | exact hcol.trans (hN'.colour ρ u hu hx')

/-- The velocity of a ribbon point in coordinates. -/
theorem deriv_coord_strand (N : Network X) (W : Net.Disc X.carrier) {r : Fin N.graph.ribbons}
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hsrc : (N.strand r s).1 ∈ W.chart.source) :
    deriv (W.coord ∘ fun u => (N.strand r u).1) s =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N.strand r s).1
        (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ).1 : Net.Plane) := by
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N.strand r) s :=
    ((N.strand_contMDiffOn r).contMDiffAt hn).mdifferentiableAt (by simp)
  have hW : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N.strand r s).1 :=
    (W.chart.contMDiffAt_extend W.chart_mem hsrc).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hc := (hW.hasMFDerivAt.comp (f := fun u => (N.strand r u).1) s
    ((hasMFDerivAt_fst (N.strand r s)).comp s hf.hasMFDerivAt)).mfderiv
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, curveVelocity,
    mfderivWithin_of_mem_nhds hn]
  exact congrArg (fun L => L (1 : ℝ)) hc

/-- **The sign of a copy of a ribbon point.** -/
theorem Heads.of_sameAt {W : Net.Disc X.carrier} {x : X.carrier} {σ : ℝ}
    {r : Fin H.graph.ribbons} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hx : (H.strand r τ).1 = x)
    (hxW : x ∈ W.chart.source) {ρ : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : SameAt (H.strand r) (H.framing r) τ (N.strand ρ) (N.framing ρ) s)
    (hσ : 0 < σ * W.heading (fun u => (N.strand ρ u).1) s) : H.Heads W x σ := by
  obtain ⟨ep, -, y, hy, ev⟩ := h
  refine ⟨r, τ, hτ, hx, ?_⟩
  have hsrc : (N.strand ρ s).1 ∈ W.chart.source := by rw [← ep, hx]; exact hxW
  have hv : deriv (W.coord ∘ fun u => (H.strand r u).1) τ =
      y • deriv (W.coord ∘ fun u => (N.strand ρ u).1) s := by
    rw [H.deriv_coord_strand W hτ (hx ▸ hxW), N.deriv_coord_strand W hs hsrc]
    have key : ∀ (p q : X.carrier) (v : EuclideanSpace ℝ (Fin 2)), p = q →
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord p (y • v) : Net.Plane) =
          y • (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord q v : Net.Plane) := by
      rintro p _ v rfl
      exact map_smul _ _ _
    rw [congrArg Prod.fst ev]
    exact key _ _ _ (congrArg Prod.fst ep)
  rw [Net.Disc.heading, hv, real_inner_smul_left, show (H.strand r τ).1 = (N.strand ρ s).1 from
    congrArg Prod.fst ep, mul_left_comm]
  exact mul_pos hy hσ

end DefectTQFT.FRS.Network

end
