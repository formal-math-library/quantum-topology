/-
What a spliced ribbon inherits from the ribbons it is made of.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# Along spliced ribbons

The ends of a spliced ribbon come from ends, and a property which the two networks give alike to
ribbons crossing the frontier together is constant along each spliced ribbon.

## Main results

* `DefectTQFT.FRS.Network.IsSplice.exists_source_level`: the sources of ends are ends.
* `DefectTQFT.FRS.Network.IsSplice.exists_iff_along`: inherited properties.
* `DefectTQFT.FRS.Network.IsSplice.isFree_source`: free ends come from free ends.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {O U : Set X.carrier} {N N' H : Network X}

/-- **The source of an end is an end**, at the same side. -/
theorem IsSplice.exists_source_level (hH : IsSplice O N N' H) (r : Fin H.graph.ribbons)
    (e : Bool) :
    ((H.strand r (RibbonGraphB.level e)).1 ∈ O ∧ ∃ ρ,
        H.colouring.ribbon r = N.colouring.ribbon ρ ∧
        SameAt (H.strand r) (H.framing r) (RibbonGraphB.level e) (N.strand ρ) (N.framing ρ)
          (RibbonGraphB.level e)) ∨
    ((H.strand r (RibbonGraphB.level e)).1 ∉ O ∧ ∃ r',
        H.colouring.ribbon r = N'.colouring.ribbon r' ∧
        SameAt (H.strand r) (H.framing r) (RibbonGraphB.level e) (N'.strand r') (N'.framing r')
          (RibbonGraphB.level e)) := by
  rcases hH.ribbon r with ⟨ρ, hT, e1, e2, ecol⟩ | ⟨r', a, b, σ, ecol, hs⟩
  · refine Or.inl ⟨by_contra fun h => ?_, ρ, ecol, ?_⟩
    · have : RibbonGraphB.level e ∈ N.outsideTimes O ρ := ⟨level_mem_Icc e, e1 ▸ h⟩
      rw [hT] at this
      exact this
    · rw [e1, e2]
      exact (N.isFramedCurve ρ).sameAt_refl _
  by_cases hin : (H.strand r (RibbonGraphB.level e)).1 ∈ O
  · have hnot : RibbonGraphB.level e ∉ Icc a b := fun h =>
      (hs.outside _ (level_mem_Icc e)).2 h hin
    cases e with
    | false =>
      have ha : 0 < a := lt_of_le_of_ne hs.nonneg fun h =>
        hnot ⟨h.symm.le, h.le.trans hs.lt.le⟩
      obtain ⟨ρ, π, hcol, -, -, hπ0, -, -, hπs⟩ := hs.entry ha
      have := hπs 0 (left_mem_Icc.2 hs.nonneg)
      rw [hπ0] at this
      exact Or.inl ⟨hin, ρ, ecol.trans hcol.symm, this⟩
    | true =>
      have hb : b < 1 := lt_of_le_of_ne hs.le_one fun h =>
        hnot ⟨hs.lt.le.trans h.le, h.symm.le⟩
      obtain ⟨ρ, π, hcol, -, -, hπ1, -, -, hπs⟩ := hs.exit hb
      have := hπs 1 (right_mem_Icc.2 hs.le_one)
      rw [hπ1] at this
      exact Or.inl ⟨hin, ρ, ecol.trans hcol.symm, this⟩
  · have hm := (hs.outside _ (level_mem_Icc e)).1 hin
    have hsame := hs.same _ hm
    suffices hσ : σ (RibbonGraphB.level e) = RibbonGraphB.level e by
      rw [hσ] at hsame
      exact Or.inr ⟨hin, r', ecol, hsame⟩
    cases e with
    | false =>
      have ha : a = 0 := le_antisymm hm.1 hs.nonneg
      show σ 0 = 0
      have := hs.start ha
      rwa [ha] at this
    | true =>
      have hb : b = 1 := le_antisymm hs.le_one hm.2
      show σ 1 = 1
      have := hs.finish hb
      rwa [hb] at this

/-- **Inherited properties.** A property which the two networks give alike to ribbons crossing
the frontier together is constant along each spliced ribbon. -/
theorem IsSplice.exists_iff_along (hH : IsSplice O N N' H) (hN : N.IsSpliceable O U)
    (hO : IsOpen O) (Q : Fin N.graph.ribbons → Prop) (Q' : Fin N'.graph.ribbons → Prop)
    (hQ : ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      (N.strand ρ u).1 ∈ frontier O → N.strand ρ u = N'.strand r' t → (Q ρ ↔ Q' r'))
    (r : Fin H.graph.ribbons) :
    ∃ p : Prop,
      (∀ τ ∈ Icc (0 : ℝ) 1, (H.strand r τ).1 ∈ O → ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1,
        H.strand r τ = N.strand ρ s → (Q ρ ↔ p)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (H.strand r τ).1 ∉ O → ∀ r', ∀ s ∈ Icc (0 : ℝ) 1,
        H.strand r τ = N'.strand r' s → (Q' r' ↔ p) := by
  rcases hH.ribbon r with ⟨ρ₀, hT, e1, -, -⟩ | ⟨r₀, a, b, σ, -, hs⟩
  · refine ⟨Q ρ₀, fun τ hτ _ ρ s hs' e => ?_, fun τ hτ h => ?_⟩
    · rw [(N.strand_injective ρ₀ ρ τ hτ s hs' (e1 ▸ e)).1]
    · have : τ ∈ N.outsideTimes O ρ₀ := ⟨hτ, e1 ▸ h⟩
      rw [hT] at this
      exact absurd this id
  refine ⟨Q' r₀, fun τ hτ hin ρ s hs' e => ?_, fun τ hτ hout r' s hs' e => ?_⟩
  · obtain ⟨ρ', s', hs'', -, -, hsame, hside⟩ := hs.exists_inside hτ hin
    obtain ⟨rfl, rfl⟩ := N.strand_injective ρ ρ' s hs' s' hs'' (e.symm.trans hsame.1)
    rcases hside with ⟨-, u, hu, hlt, hpu, hle⟩ | ⟨-, u, hu, hlt, hpu, hle⟩
    · obtain ⟨α, β, -, hαβ, -, hT⟩ := hN.exists_outsideTimes_eq hO ⟨u, hu⟩
      have hu' : u = α := le_antisymm (hle (hT ▸ left_mem_Icc.2 hαβ.le)) (hT ▸ hu : u ∈ Icc α β).1
      exact hQ ρ u hu.1 r₀ (σ a) (hs.mem_outsideTimes (left_mem_Icc.2 hs.lt.le)).1
        (hu' ▸ outsideTimes_start_mem_frontier hO hT hαβ.le (hu' ▸ hs'.1.trans_lt hlt)) hpu
    · obtain ⟨α, β, -, hαβ, -, hT⟩ := hN.exists_outsideTimes_eq hO ⟨u, hu⟩
      have hu' : u = β := le_antisymm (hT ▸ hu : u ∈ Icc α β).2 (hle (hT ▸ right_mem_Icc.2 hαβ.le))
      exact hQ ρ u hu.1 r₀ (σ b) (hs.mem_outsideTimes (right_mem_Icc.2 hs.lt.le)).1
        (hu' ▸ outsideTimes_end_mem_frontier hO hT hαβ.le (hu' ▸ hlt.trans_le hs'.2)) hpu
  · have hm := (hs.outside τ hτ).1 hout
    rw [(N'.strand_injective r' r₀ s hs' (σ τ) (hs.mem_outsideTimes hm).1
      (e.symm.trans (hs.same τ hm).1)).1]

/-- An attached end has its point on the coupon. -/
theorem point_mem_plaque_of_mem_legs {c : Fin N.graph.coupons} {top : Bool}
    {b : Fin N.graph.ribbons × Bool} (hb : b ∈ N.graph.legs c top) :
    (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈ N.plaque c '' RibbonGraphB.unitSquare := by
  obtain ⟨x, hx, hp⟩ := N.leg_point hb
  rw [hp]
  exact mem_image_of_mem _ (mk_level_mem_unitSquare hx top)

/-- An end which shares its point with the source of a leg of a copy is that leg. -/
theorem IsCopy.mem_legs {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}
    (h : IsCopy H c N c₀) {top : Bool} {b₀ : Fin N.graph.ribbons × Bool}
    (hb₀ : b₀ ∈ N.graph.legs c₀ top) {b : Fin H.graph.ribbons × Bool} (he : b.2 = b₀.2)
    (hp : H.strand b.1 (RibbonGraphB.level b.2) = N.strand b₀.1 (RibbonGraphB.level b₀.2)) :
    b ∈ H.graph.legs c top := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb₀
  have hl := (h.legs top).length_eq
  obtain ⟨e1, -, hsame⟩ := (h.legs top).get (hl ▸ hi) hi
  simp only [List.get_eq_getElem] at e1 hsame
  suffices hb : b = (H.graph.legs c top)[i]'(hl ▸ hi) from hb ▸ List.getElem_mem _
  refine Prod.ext (H.strand_injective b.1 _ (RibbonGraphB.level b.2) (level_mem_Icc _)
    (RibbonGraphB.level ((H.graph.legs c top)[i]'(hl ▸ hi)).2) (level_mem_Icc _) ?_).1
    (he.trans e1.symm)
  rw [hp, ← hsame.1]

/-- **Free ends come from free ends.** -/
theorem IsSplice.isFree_source (hH : IsSplice O N N' H) (hN : N.IsSpliceable O U)
    (hN' : N'.IsSpliceable O U) {b : Fin H.graph.ribbons × Bool} (hb : H.graph.IsFree b) :
    ((H.strand b.1 (RibbonGraphB.level b.2)).1 ∈ O ∧ ∃ ρ, N.graph.IsFree (ρ, b.2) ∧
        H.strand b.1 (RibbonGraphB.level b.2) = N.strand ρ (RibbonGraphB.level b.2)) ∨
    ((H.strand b.1 (RibbonGraphB.level b.2)).1 ∉ O ∧ ∃ r', N'.graph.IsFree (r', b.2) ∧
        H.strand b.1 (RibbonGraphB.level b.2) = N'.strand r' (RibbonGraphB.level b.2)) := by
  rcases hH.exists_source_level b.1 b.2 with ⟨hin, ρ, -, hsame⟩ | ⟨hout, r', -, hsame⟩
  · refine Or.inl ⟨hin, ρ, ⟨N.annular_eq ρ, fun c₀ top hmem => ?_⟩, hsame.1⟩
    have hp := point_mem_plaque_of_mem_legs hmem
    rw [← hsame.1] at hp
    rcases hN.coupon c₀ with hsub | hd
    · obtain ⟨c, hc⟩ := hH.coupon_in c₀ hsub
      exact hb.2 c top (hc.mem_legs hmem rfl hsame.1)
    · exact hd.notMem_of_mem_left hp (subset_closure hin)
  · refine Or.inr ⟨hout, r', ⟨N'.annular_eq r', fun c₀ top hmem => ?_⟩, hsame.1⟩
    have hp := point_mem_plaque_of_mem_legs hmem
    rw [← hsame.1] at hp
    rcases hN'.coupon c₀ with hsub | hd
    · exact hout (hsub hp)
    · obtain ⟨c, hc⟩ := hH.coupon_out c₀ hd
      exact hb.2 c top (hc.mem_legs hmem rfl hsame.1)

end DefectTQFT.FRS.Network

end
