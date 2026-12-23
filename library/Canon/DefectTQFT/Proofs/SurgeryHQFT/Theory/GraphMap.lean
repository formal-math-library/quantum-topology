/-
The linear map of the dual graph of a system.
-/
import Canon.DGGPR.GraphFunctor
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndSmoothing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Equivalence
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Regular

/-!
# The linear map of the dual graph

A coloured system with marked points is made regular by a homeomorphism that is, on each end, the
last map of a smoothing track.  The map that a graph functor gives to the dual graph of the
regular system does not depend on the homeomorphism: it is the linear map of the system.

## Main definitions

* `DefectTQFT.TetraSystem.DualData.IsGraphMap`: being the linear map of a coloured system.

## Main results

* `DefectTQFT.TetraSystem.DualData.IsGraphMap.eq`: there is at most one.
* `DefectTQFT.TetraSystem.DualData.exists_isGraphMap`: there is one, once the free faces are
  smooth at the barycentres.
* `DefectTQFT.TetraSystem.DualData.isGraphMap_map_iff`: homeomorphisms that fix the ends keep it.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB DGGPR Manifold

noncomputable section

universe w w' v u

namespace DefectTQFT.TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {K : Type w} [Category.{w'} K] {obj : DecoratedSurface C → K}

variable {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- `f` is **the map of the coloured system** `d` at the weight `n`: a homeomorphism which on each
end is the last map of a smoothing track makes the system regular with matching marked points,
and `f` is the map of the dual graph of the result. -/
def DualData.IsGraphMap
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (d : T.DualData C) (n : ℤ) (f : obj S ⟶ obj S') : Prop :=
  ∃ (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (q : ℝ → S.surface.carrier → S.surface.carrier)
    (q' : ℝ → S'.surface.carrier → S'.surface.carrier)
    (hT : (T.map e hB).IsRegular) (hd : (d.map e hB).MarksMatch)
    (G : CobordismGraph (S := S) (S' := S') V),
    IsSmoothingTrack S q ∧ IsSmoothingTrack S' q' ∧
      (∀ y, e (V.inEnd y) = V.inEnd (q 1 y)) ∧ (∀ y, e (V.outEnd y) = V.outEnd (q' 1 y)) ∧
      G.figure = ((d.map e hB).ribbons hT hd).figure ∧ f = map ⟨V, G, n⟩

section Ends

variable {V' : BordismB S.surface S'.surface}
  {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : V.carrier ≃ₜ V'.carrier}
  {hg : g '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier}

/-- A map of a surface that carries one smooth germ to another is smooth there. -/
theorem isLocalDiffeomorphAt_of_germs {F : ClosedOrientedManifold 2}
    {a b : ℝ × ℝ → F.carrier} {r : F.carrier → F.carrier}
    (ha : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ a 0)
    (hb : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ b 0) (h : ∀ᶠ z in 𝓝 0, r (a z) = b z) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ r (a 0) :=
  ha.of_comp_right (hb.congr_of_eventuallyEq h)

omit [RightRigidCategory C] in
/-- A homeomorphism between regular systems is smooth on the incoming end at the marked
points. -/
theorem isLocalDiffeomorphAt_inEnd {d : R.DualData C} (hd : d.MarksMatch) (hR : R.IsRegular)
    (hR' : (R.map g hg).IsRegular) {r : S.surface.carrier → S.surface.carrier}
    (hin : ∀ y, g (V.inEnd y) = V'.inEnd (r y)) (hfix : ∀ p ∈ S.marks, r p.pt = p.pt)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ r p.pt := by
  obtain ⟨a, hm, ha⟩ := hd.bottom p hp
  obtain ⟨⟨δ, hδ, a₁, ha₁, he₁⟩, -⟩ := collar_of_inEnd hR hm ha
  obtain ⟨⟨δ', hδ', a₂, ha₂, he₂⟩, -⟩ := collar_of_inEnd (y := p.pt) hR' hm
    ((R.legPoint_map g hg a 1).trans (by rw [ha, hin, hfix p hp]))
  have h0 : a₁ 0 = p.pt := congrArg Prod.snd (V.injective_inCollar
    ((he₁ 0 0 0 (by simpa) (by simpa) le_rfl hδ).symm.trans ((R.legPoint_one a).symm.trans ha)))
  rw [← h0]
  refine isLocalDiffeomorphAt_of_germs ha₁ ha₂ ?_
  filter_upwards [eventually_abs_lt (lt_min hδ hδ')] with z hz
  have h₁ := he₁ z.1 z.2 0 (hz.1.trans_le (min_le_left _ _)) (hz.2.trans_le (min_le_left _ _))
    le_rfl hδ
  have h₂ := he₂ z.1 z.2 0 (hz.1.trans_le (min_le_right _ _)) (hz.2.trans_le (min_le_right _ _))
    le_rfl hδ'
  rw [chart_map, h₁] at h₂
  exact congrArg Prod.snd (V'.injective_inCollar ((hin (a₁ z)).symm.trans h₂))

omit [RightRigidCategory C] in
/-- A homeomorphism between regular systems is smooth on the outgoing end at the marked
points. -/
theorem isLocalDiffeomorphAt_outEnd {d : R.DualData C} (hd : d.MarksMatch) (hR : R.IsRegular)
    (hR' : (R.map g hg).IsRegular) {r : S'.surface.carrier → S'.surface.carrier}
    (hout : ∀ y, g (V.outEnd y) = V'.outEnd (r y)) (hfix : ∀ p ∈ S'.marks, r p.pt = p.pt)
    {p : MarkedPoint C S'.surface} (hp : p ∈ S'.marks) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ r p.pt := by
  obtain ⟨a, hm, ha⟩ := hd.top p hp
  obtain ⟨⟨δ, hδ, a₁, ha₁, he₁⟩, -⟩ := collar_of_outEnd hR hm ha
  obtain ⟨⟨δ', hδ', a₂, ha₂, he₂⟩, -⟩ := collar_of_outEnd (y := p.pt) hR' hm
    ((R.legPoint_map g hg a 1).trans (by rw [ha, hout, hfix p hp]))
  have h0 : a₁ 0 = p.pt := congrArg Prod.snd (V.injective_outCollar
    ((he₁ 0 0 0 (by simpa) (by simpa) le_rfl hδ).symm.trans ((R.legPoint_one a).symm.trans ha)))
  rw [← h0]
  refine isLocalDiffeomorphAt_of_germs ha₁ ha₂ ?_
  filter_upwards [eventually_abs_lt (lt_min hδ hδ')] with z hz
  have h₁ := he₁ z.1 z.2 0 (hz.1.trans_le (min_le_left _ _)) (hz.2.trans_le (min_le_left _ _))
    le_rfl hδ
  have h₂ := he₂ z.1 z.2 0 (hz.1.trans_le (min_le_right _ _)) (hz.2.trans_le (min_le_right _ _))
    le_rfl hδ'
  rw [chart_map, h₁] at h₂
  exact congrArg Prod.snd (V'.injective_outCollar ((hout (a₁ z)).symm.trans h₂))

end Ends

namespace DualData

variable {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {d : T.DualData C} {n : ℤ}

/-- A homeomorphism that fixes the ends carries the maps of a system to maps of its image. -/
theorem isGraphMap_map_iff (e₀ : V.carrier ≃ₜ V.carrier)
    (hB₀ : e₀ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hin₀ : ∀ y, e₀ (V.inEnd y) = V.inEnd y) (hout₀ : ∀ y, e₀ (V.outEnd y) = V.outEnd y)
    (f : obj S ⟶ obj S') :
    (d.map e₀ hB₀).IsGraphMap map n f ↔ d.IsGraphMap map n f := by
  constructor
  · rintro ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, hG, hf⟩
    exact ⟨e₀.trans e, by
        show (e ∘ e₀) '' _ = _
        rw [image_comp, hB₀, hB], q, q', hT, hd, G, hq, hq',
      fun y => (congrArg e (hin₀ y)).trans (hin y),
      fun y => (congrArg e (hout₀ y)).trans (hout y), hG, hf⟩
  · rintro ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, hG, hf⟩
    obtain ⟨g, rfl⟩ : ∃ g : V.carrier ≃ₜ V.carrier, e = e₀.trans g :=
      ⟨e₀.symm.trans e, Homeomorph.ext fun x => by simp⟩
    have hg : g '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier := by
      change (g ∘ e₀) '' _ = _ at hB
      rw [image_comp, hB₀] at hB
      exact hB
    exact ⟨g, hg, q, q', hT, hd, G, hq, hq',
      fun y => (congrArg g (hin₀ y)).symm.trans (hin y),
      fun y => (congrArg g (hout₀ y)).symm.trans (hout y), hG, hf⟩

section Unique

variable [MonoidalCategory K] [BraidedCategory K] {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ K ≅ obj DecoratedSurface.empty} (hmap : IsGraphFunctor obj map μ ε)

include hmap in
/-- **A coloured system has at most one map.** -/
theorem IsGraphMap.eq {f f' : obj S ⟶ obj S'} (h : d.IsGraphMap map n f)
    (h' : d.IsGraphMap map n f') : f = f' := by
  obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, hG, rfl⟩ := h
  obtain ⟨e₂, hB₂, r, r', hT₂, hd₂, G₂, hr, hr', hin₂, hout₂, hG₂, rfl⟩ := h'
  obtain ⟨g, rfl⟩ : ∃ g : V.carrier ≃ₜ V.carrier, e₂ = e.trans g :=
    ⟨e.symm.trans e₂, Homeomorph.ext fun x => by simp⟩
  have hg : g '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier := by
    change (g ∘ e) '' _ = _ at hB₂
    rw [image_comp, hB] at hB₂
    exact hB₂
  have hT₂' : ((T.map e hB).map g hg).IsRegular := hT₂
  have hd₂' : ((d.map e hB).map g hg).MarksMatch := hd₂
  set s : ℝ → S.surface.carrier → S.surface.carrier :=
    fun t => r t ∘ (Equiv.ofBijective (q t) (hq.bijective t)).symm with hs
  set s' : ℝ → S'.surface.carrier → S'.surface.carrier :=
    fun t => r' t ∘ (Equiv.ofBijective (q' t) (hq'.bijective t)).symm with hs'
  have hsT : IsSmoothingTrack S s := hr.comp hq.symm
  have hsT' : IsSmoothingTrack S' s' := hr'.comp hq'.symm
  have hin' : ∀ y, g (V.inEnd y) = V.inEnd (s 1 y) := fun y => by
    conv_lhs => rw [← (Equiv.ofBijective (q 1) (hq.bijective 1)).apply_symm_apply y]
    rw [Equiv.ofBijective_apply, ← hin]
    exact hin₂ _
  have hout' : ∀ y, g (V.outEnd y) = V.outEnd (s' 1 y) := fun y => by
    conv_lhs => rw [← (Equiv.ofBijective (q' 1) (hq'.bijective 1)).apply_symm_apply y]
    rw [Equiv.ofBijective_apply, ← hout]
    exact hout₂ _
  obtain ⟨u, hu, hu1⟩ := hsT.exists_isEndTrack fun p hp =>
    isLocalDiffeomorphAt_inEnd hd hT hT₂' hin' (fun p hp => hsT.apply_pt p hp 1) hp
  obtain ⟨u', hu', hu1'⟩ := hsT'.exists_isEndTrack fun p hp =>
    isLocalDiffeomorphAt_outEnd hd hT hT₂' hout' (fun p hp => hsT'.apply_pt p hp 1) hp
  exact hmap.map_congr ⟨V, G, n⟩ ⟨V, G₂, n⟩ (isDiffeomorphic_of_homeomorph (M := ⟨V, G, n⟩)
    (M' := ⟨V, G₂, n⟩) g hg hT hT₂' hd hd₂' hG hG₂ hu hu'
    (fun y => by rw [hu1]; exact hin' y) (fun y => by rw [hu1']; exact hout' y) rfl)

end Unique

omit [RightRigidCategory C] in
/-- Marked points stay matched under a homeomorphism that keeps the framed ends of the free
legs. -/
theorem MarksMatch.map_of_legFrame_eq (hd : d.MarksMatch) (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hleg : ∀ a, T.mate a = none → (T.map e hB).legFrame a 1 = T.legFrame a 1) :
    (d.map e hB).MarksMatch where
  free a ha := by
    rw [hleg a ha]
    exact hd.free a ha
  bottom p hp := by
    obtain ⟨a, ha, hp'⟩ := hd.bottom p hp
    exact ⟨a, ha, (congrArg Bundle.TotalSpace.proj (hleg a ha)).trans hp'⟩
  top p hp := by
    obtain ⟨a, ha, hp'⟩ := hd.top p hp
    exact ⟨a, ha, (congrArg Bundle.TotalSpace.proj (hleg a ha)).trans hp'⟩

omit [RightRigidCategory C] in
/-- A coloured system whose free faces are smooth in the ends with matching marked points is
made regular without changing the homeomorphism on the ends. -/
theorem exists_regular_marksMatch {e : V.carrier ≃ₜ V.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {q : ℝ → S.surface.carrier → S.surface.carrier}
    {q' : ℝ → S'.surface.carrier → S'.surface.carrier}
    (hin : ∀ y, e (V.inEnd y) = V.inEnd (q 1 y))
    (hout : ∀ y, e (V.outEnd y) = V.outEnd (q' 1 y))
    (hT : (T.map e hB).IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none →
      (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (T.map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (T.map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z))
    (hd : (d.map e hB).MarksMatch) :
    ∃ (E : V.carrier ≃ₜ V.carrier)
      (hE : E '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      (T.map E hE).IsRegular ∧ (d.map E hE).MarksMatch ∧
        (∀ y, E (V.inEnd y) = V.inEnd (q 1 y)) ∧ ∀ y, E (V.outEnd y) = V.outEnd (q' 1 y) := by
  obtain ⟨h, hh, ⟨F, -, -, hF, hfix⟩, hreg⟩ := exists_regular hT hfree
  have hid : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, h x = x := fun x hx =>
    congrArg Prod.snd ((hF x).symm.trans (hfix 1 x hx))
  have hd' : ((d.map e hB).map h hh).MarksMatch := by
    refine hd.map_of_legFrame_eq h hh fun a ha => ?_
    have key : (fun z : ℝ × ℝ => ((T.map e hB).map h hh).chart a.1 (inward a.2 z.1 z.2 0)) =ᶠ[𝓝 0]
        fun z => (T.map e hB).chart a.1 (inward a.2 z.1 z.2 0) := by
      rcases hfree a ha with ⟨g, -, hg⟩ | ⟨g, -, hg⟩ <;> filter_upwards [hg] with z hz <;>
        rw [chart_map, hz]
      exacts [hid _ (BordismB.inEnd_mem_boundary V _), hid _ (BordismB.outEnd_mem_boundary V _)]
    exact (legFrame_one key).trans (legFrame_one .rfl).symm
  have hB' : e.trans h '' (𝓡∂ (2 + 1)).boundary V.carrier =
      (𝓡∂ (2 + 1)).boundary V.carrier := by
    show (h ∘ e) '' _ = _
    rw [image_comp, hB, hh]
  refine ⟨e.trans h, hB', hreg, hd', fun y => ?_, fun y => ?_⟩
  · show h (e _) = _
    rw [hin, hid _ (BordismB.inEnd_mem_boundary V _)]
  · show h (e _) = _
    rw [hout, hid _ (BordismB.outEnd_mem_boundary V _)]

/-- **A coloured system has a map**, once a homeomorphism that is the last map of smoothing
tracks on the ends has made its free faces smooth with matching marked points. -/
theorem exists_isGraphMap {e : V.carrier ≃ₜ V.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {q : ℝ → S.surface.carrier → S.surface.carrier}
    {q' : ℝ → S'.surface.carrier → S'.surface.carrier}
    (hq : IsSmoothingTrack S q) (hq' : IsSmoothingTrack S' q')
    (hin : ∀ y, e (V.inEnd y) = V.inEnd (q 1 y))
    (hout : ∀ y, e (V.outEnd y) = V.outEnd (q' 1 y))
    (hT : (T.map e hB).IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none →
      (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (T.map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (T.map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z))
    (hd : (d.map e hB).MarksMatch) :
    ∃ f, d.IsGraphMap map n f := by
  obtain ⟨E, hE, hT', hd', hin', hout'⟩ := exists_regular_marksMatch hin hout hT hfree hd
  obtain ⟨G, hG, -⟩ := ((d.map E hE).ribbons hT' hd').exists_cobordismGraph
  exact ⟨map ⟨V, G, n⟩, E, hE, q, q', hT', hd', G, hq, hq', hin', hout', hG, rfl⟩

end DualData

end DefectTQFT.TetraSystem

end
