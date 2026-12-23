/-
Parts of networks which the figures show to lie flat in the slice.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Basic

/-!
# Level parts of networks

Figures know a framing only up to positive multiples and the direction of the ribbon.  A part of a
network is level when its ribbons lie in the slice, carry `A` and are framed upwards in this sense;
a network in the region which agrees over an open set with a level one is level there.

## Main definitions

* `DefectTQFT.FRS.Network.IsLevelIn`: level parts.

## Main results

* `DefectTQFT.FRS.Network.IsInRegion.isLevelIn_of_agreeOn`: the transfer.
* `DefectTQFT.FRS.Network.IsInRegion.exists_legs`: in a level part there are no free ends.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Over the set the ribbons lie in the slice, carry `A` and are framed upwards up to positive
multiples and the direction of the ribbon. -/
structure IsLevelIn (N : Network X) (S : Set X.carrier) : Prop where
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ S → (N.strand r s).2 = 0
  colour : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ S → N.colouring.ribbon r = A
  framing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ S → ∃ β γ : ℝ, 0 < β ∧
    N.framing r s = β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
      γ • (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ)

variable {N N' : Network X} {S T : Set X.carrier} {h : X.carrier → ℝ}

/-- A planar part is level. -/
theorem IsPlanarIn.isLevelIn (hN : N.IsPlanarIn S) : N.IsLevelIn S :=
  ⟨hN.slice, hN.colour, fun r s hs hx => ⟨1, 0, one_pos, by
    rw [hN.framing r s hs hx, one_smul, zero_smul, add_zero]⟩⟩

/-- Level parts join. -/
theorem IsLevelIn.union (hS : N.IsLevelIn S) (hT : N.IsLevelIn T) : N.IsLevelIn (S ∪ T) :=
  ⟨fun r s hs hx => hx.elim (hS.slice r s hs) (hT.slice r s hs),
    fun r s hs hx => hx.elim (hS.colour r s hs) (hT.colour r s hs),
    fun r s hs hx => hx.elim (hS.framing r s hs) (hT.framing r s hs)⟩

/-- A smaller part of a level part is level. -/
theorem IsLevelIn.mono (hS : N.IsLevelIn S) (hTS : T ⊆ S) : N.IsLevelIn T :=
  ⟨fun r s hs hx => hS.slice r s hs (hTS hx), fun r s hs hx => hS.colour r s hs (hTS hx),
    fun r s hs hx => hS.framing r s hs (hTS hx)⟩

/-- A point in the region of a ribbon over the set is one of the other network, in the same colour
and with the classes of framings. -/
theorem AgreeOn.exists_source (e : AgreeOn h N N' S) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hlt : (N.strand r s).2 ^ 2 < h (N.strand r s).1)
    (hx : (N.strand r s).1 ∈ S) :
    ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, N.strand r s = N'.strand r' s' ∧
      N.colouring.ribbon r = N'.colouring.ribbon r' ∧ ∃ a β γ : ℝ, 0 < a ∧ 0 < β ∧
        (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
          a • (curveVelocity (N'.strand r') s' : EuclideanSpace ℝ (Fin 2) × ℝ) ∧
        (N.framing r s : EuclideanSpace ℝ (Fin 2) × ℝ) =
          β • (N'.framing r' s' : EuclideanSpace ℝ (Fin 2) × ℝ) +
            γ • (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have hz : (⟨N.strand r s, (1 : ℝ) • curveVelocity (N.strand r) s,
      (1 : ℝ) • N.framing r s + (0 : ℝ) • curveVelocity (N.strand r) s,
      N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈
      {z ∈ N.strandFigure h | z.1.1 ∈ S} :=
    ⟨⟨r, s, hs, hlt, 1, one_pos, 1, one_pos, 0, rfl⟩, hx⟩
  rw [e.1] at hz
  obtain ⟨⟨r', s', hs', -, a, ha, b, hb, c, he⟩, -⟩ := hz
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he
  have h3 := eq_of_heq h2
  have hv : (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
      a • (curveVelocity (N'.strand r') s' : EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (one_smul ℝ _).symm.trans (congrArg Prod.fst h3)
  refine ⟨r', s', hs', h1, congrArg (fun z => z.2.2) h3, a, b, c / a, ha, hb, hv, ?_⟩
  rw [hv, smul_smul, div_mul_cancel₀ c ha.ne']
  refine Eq.trans ?_ (congrArg (fun z => z.2.1) h3)
  simp

/-- A coupon meeting the set has its points among those of one coupon of the other network. -/
theorem AgreeOn.exists_plaque (e : AgreeOn h N N' S) {c : Fin N.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (hx : N.plaque c q ∈ S) :
    ∃ c', N.plaque c '' RibbonGraphB.unitSquare ⊆ N'.plaque c' '' RibbonGraphB.unitSquare := by
  have hw : ((fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))),
      Arrow.mk (N.colouring.coupon c)) ∈ {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ S} :=
    ⟨⟨c, rfl, RibbonGraphB.IsSameCoupon.refl _⟩, ⟨q, hq⟩, hx⟩
  rw [e.2] at hw
  obtain ⟨c', hc'⟩ := exists_plaque_of_mem_couponFigure hw.1
  refine ⟨c', ?_⟩
  rintro _ ⟨q₁, hq₁, rfl⟩
  obtain ⟨q', hq', he⟩ := hc' ⟨q₁, hq₁⟩
  exact ⟨q', hq', (congrArg Prod.fst he).symm⟩

/-- Two networks agree over a set without points of either. -/
theorem AgreeOn.of_disjoint_trace (hN : Disjoint N.trace S) (hN' : Disjoint N'.trace S) :
    AgreeOn h N N' S := by
  have h1 : ∀ {M : Network X}, Disjoint M.trace S → {z ∈ M.strandFigure h | z.1.1 ∈ S} = ∅ ∧
      {w ∈ M.couponFigure | ∃ q, (w.1 q).1 ∈ S} = ∅ := by
    intro M hM
    refine ⟨eq_empty_of_forall_notMem ?_, eq_empty_of_forall_notMem ?_⟩
    · rintro z ⟨⟨r, s, hs, -, a, -, b, -, c, rfl⟩, hzS⟩
      exact disjoint_left.1 hM (Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) hzS
    · rintro w ⟨hw, q, hq⟩
      obtain ⟨c, hc⟩ := exists_plaque_of_mem_couponFigure hw
      obtain ⟨q', hq', he⟩ := hc q
      rw [he] at hq
      exact disjoint_left.1 hM (Or.inl (mem_iUnion.2 ⟨c, q', hq', rfl⟩)) hq
  exact ⟨(h1 hN).1.trans (h1 hN').1.symm, (h1 hN).2.trans (h1 hN').2.symm⟩

/-- Agreement over two sets is agreement over their union. -/
theorem AgreeOn.sup (e : AgreeOn h N N' S) (e' : AgreeOn h N N' T) : AgreeOn h N N' (S ∪ T) :=
  ⟨Set.ext fun z => ⟨fun hz => ⟨hz.2.elim (fun hm => ((Set.ext_iff.1 e.1 z).1 ⟨hz.1, hm⟩).1)
      (fun hm => ((Set.ext_iff.1 e'.1 z).1 ⟨hz.1, hm⟩).1), hz.2⟩,
    fun hz => ⟨hz.2.elim (fun hm => ((Set.ext_iff.1 e.1 z).2 ⟨hz.1, hm⟩).1)
      (fun hm => ((Set.ext_iff.1 e'.1 z).2 ⟨hz.1, hm⟩).1), hz.2⟩⟩,
    Set.ext fun w => ⟨fun ⟨hw, q, hq⟩ => ⟨hq.elim
      (fun hm => ((Set.ext_iff.1 e.2 w).1 ⟨hw, q, hm⟩).1)
      (fun hm => ((Set.ext_iff.1 e'.2 w).1 ⟨hw, q, hm⟩).1), q, hq⟩,
    fun ⟨hw, q, hq⟩ => ⟨hq.elim
      (fun hm => ((Set.ext_iff.1 e.2 w).2 ⟨hw, q, hm⟩).1)
      (fun hm => ((Set.ext_iff.1 e'.2 w).2 ⟨hw, q, hm⟩).1), q, hq⟩⟩⟩

variable {D : Double X}

/-- A ribbon of a network in the region is, over an open set inside where the figures agree with
those of a network in the slice, inside the region and in the slice. -/
theorem IsInRegion.lt_of_agreeOn (hN : N.IsInRegion D) (e : AgreeOn D.height N N' S)
    (hS : IsOpen S) (hpos : ∀ x ∈ S, 0 < D.height x)
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r s).1 ∈ S → (N'.strand r s).2 = 0)
    {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : (N.strand r s).1 ∈ S) :
    (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 ∧ (N.strand r s).2 = 0 := by
  have hzero : ∀ u ∈ Icc (0 : ℝ) 1, (N.strand r u).2 ^ 2 < D.height (N.strand r u).1 →
      (N.strand r u).1 ∈ S → (N.strand r u).2 = 0 := fun u hu hlt hu' => by
    obtain ⟨r', u', hu'', he, -⟩ := e.exists_source hu hlt hu'
    rw [he] at hu' ⊢
    exact hslice r' u' hu'' hu'
  have hcont : ContinuousWithinAt (N.strand r) (Icc 0 1) s :=
    (N.strand_contMDiffOn r).continuousOn s hs
  have h0 : (N.strand r s).2 = 0 := by
    by_contra hne
    have hev : ∀ᶠ u in 𝓝[Ioo 0 1] s, (N.strand r u).1 ∈ S ∧ (N.strand r u).2 ≠ 0 :=
      ((hcont.fst.eventually_mem (hS.mem_nhds hx)).and (hcont.snd.eventually_ne hne)).filter_mono
        (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have : (𝓝[Ioo (0 : ℝ) 1] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact hs
    obtain ⟨u, ⟨h1, h2⟩, hu⟩ := (hev.and self_mem_nhdsWithin).exists
    exact h2 (hzero u (Ioo_subset_Icc_self hu) (hN.inner r u hu) h1)
  exact ⟨by rw [h0, zero_pow two_ne_zero]; exact hpos _ hx, h0⟩

/-- **Transfer of level parts.**  A network in the region is level over an open set inside where it
agrees with a level network. -/
theorem IsInRegion.isLevelIn_of_agreeOn (hN : N.IsInRegion D) (e : AgreeOn D.height N N' S)
    (hS : IsOpen S) (hpos : ∀ x ∈ S, 0 < D.height x) (hN' : N'.IsLevelIn S) : N.IsLevelIn S := by
  have hlt := fun {r} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : (N.strand r s).1 ∈ S) =>
    hN.lt_of_agreeOn e hS hpos hN'.slice hs hx
  refine ⟨fun r s hs hx => (hlt hs hx).2, fun r s hs hx => ?_, fun r s hs hx => ?_⟩
  · obtain ⟨r', s', hs', he, hcol, -⟩ := e.exists_source hs (hlt hs hx).1 hx
    exact hcol.trans (hN'.colour r' s' hs' (he ▸ hx))
  · obtain ⟨r', s', hs', he, -, a, β, γ, ha, hβ, hv, hf⟩ := e.exists_source hs (hlt hs hx).1 hx
    obtain ⟨β', γ', hβ', hf'⟩ := hN'.framing r' s' hs' (he ▸ hx)
    refine ⟨β * β', β * (γ' / a) + γ, mul_pos hβ hβ', ?_⟩
    rw [hv] at hf
    rw [hv]
    refine hf.trans ?_
    rw [show (N'.framing r' s' : EuclideanSpace ℝ (Fin 2) × ℝ) = _ from hf']
    match_scalars <;> field_simp

/-- In a level part of a network in the region there are no free ends. -/
theorem IsInRegion.exists_legs (hN : N.IsInRegion D) (hl : N.IsLevelIn S)
    (hpos : ∀ x ∈ S, 0 < D.height x) (b : Fin N.graph.ribbons × Bool)
    (hb : (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈ S) : ∃ c top, b ∈ N.graph.legs c top := by
  have hfree : ¬ N.graph.IsFree b := fun hf => by
    have h1 := hN.free_end b hf
    rw [hl.slice b.1 _ (by cases b.2 <;> simp [RibbonGraphB.level]) hb, zero_pow two_ne_zero] at h1
    exact (hpos _ hb).ne h1
  simp only [RibbonGraphB.IsFree, N.annular_eq, true_and, not_forall, not_not] at hfree
  exact hfree

end DefectTQFT.FRS.Network

end
