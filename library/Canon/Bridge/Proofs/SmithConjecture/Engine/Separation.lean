/-
The arcs of a placed reduced pattern keep a distance.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Chart

/-!
# Separation of arcs

The straight arcs of a reduced pattern at strictly growing places are disjoint closed segments,
so they keep a positive distance, and they do so uniformly while the places change a little.

## Main definitions

* `SmithConjecture.Engine.onArc`, `SmithConjecture.Engine.IsSeparated`: distances between arcs.

## Main results

* `SmithConjecture.Engine.exists_isSeparated`: reduced placed patterns are separated.
-/

open Finset Filter Topology

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {u : Finset V × ℤ → ℝ} {F : Finset V} {x z : Finset V × ℤ}

/-- The point at the parameter `a` on the straight arc at `x`. -/
def onArc (P : K.Pattern) (u : Finset V × ℤ → ℝ) (F : Finset V) (x : Finset V × ℤ) (a : ℝ)
    (v : V) : ℝ :=
  (1 - a) * location x.1 (u x) v + a * location (P.partner F x).1 (u (P.partner F x)) v

/-- Different arcs of a placed pattern have distance at least `d`. -/
def IsSeparated (P : K.Pattern) (u : Finset V × ℤ → ℝ) (d : ℝ) : Prop :=
  ∀ F x z, P.IsIncidence F x → P.IsIncidence F z → z ≠ x → z ≠ P.partner F x →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      d ≤ chordLength F (onArc P u F x a) (onArc P u F z b)

/-- Reversing an arc reverses its parameter. -/
theorem onArc_partner (hi : P.IsIncidence F x) (a : ℝ) :
    onArc P u F (P.partner F x) a = onArc P u F x (1 - a) := by
  funext v
  simp only [onArc, hi.partner_partner]
  ring

/-- Two different arcs of a placed reduced pattern do not meet. -/
theorem onArc_ne (hR : HasNoReturn P) (hu : IsPlacing P u) (hx : P.IsIncidence F x)
    (hz : P.IsIncidence F z) (hne : z ≠ x) (hne' : z ≠ P.partner F x) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v ∈ F, onArc P u F x a v ≠ onArc P u F z b v := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  -- both arcs can be read from a common first side, the lower starting point first
  obtain ⟨x, z, a, b, hx, hz, hne, hne', ha, hb, hno, he, hlt⟩ :
      ∃ x z a b, P.IsIncidence F x ∧ P.IsIncidence F z ∧ z ≠ x ∧ z ≠ P.partner F x ∧
        a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ v ∈ F, onArc P u F x a v = onArc P u F z b v) ∧ x.1 = z.1 ∧ x.2 < z.2 := by
    have side : ∃ x' a', P.IsIncidence F x' ∧ z ≠ x' ∧ z ≠ P.partner F x' ∧
        a' ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ v ∈ F, onArc P u F x' a' v = onArc P u F z b v) ∧
        (x'.1 = z.1 ∨ x'.1 = (P.partner F z).1) := by
      obtain ⟨lo, hi, r, h₁, h₂, h₃, hxe, rfl⟩ :=
        exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
      by_cases h : x.1 = z.1 ∨ x.1 = (P.partner {lo, hi, r} z).1
      · exact ⟨x, a, hx, hne, hne', ha, hno, h⟩
      rw [not_or] at h
      refine ⟨P.partner {lo, hi, r} x, 1 - a, hx.partner, hne',
        by rwa [hx.partner_partner], ⟨by linarith [ha.2], by linarith [ha.1]⟩,
        fun v hv => by rw [onArc_partner hx, sub_sub_cancel]; exact hno v hv, ?_⟩
      have k₁ := other_side h₁.ne h₂ h₃ hz.2.2 (P.card_fst hz.2.1) (hxe ▸ Ne.symm h.1)
      have k₂ := other_side h₁.ne h₂ h₃ hz.partner.2.2 (P.card_fst hz.partner.2.1)
        (hxe ▸ Ne.symm h.2)
      have k₃ := other_side h₁.ne h₂ h₃ hx.partner.2.2 (P.card_fst hx.partner.2.1)
        (hxe ▸ hR.partner_fst_ne hx)
      have hzz := hR.partner_fst_ne hz
      rcases k₁ with e₁ | e₁ <;> rcases k₂ with e₂ | e₂ <;> rcases k₃ with e₃ | e₃ <;>
        simp_all
    obtain ⟨x, a, hx, hne, hne', ha, hno, he⟩ := side
    obtain ⟨z, b, hz, hne, hne', hb, hno, he⟩ : ∃ z' b', P.IsIncidence F z' ∧ z' ≠ x ∧
        z' ≠ P.partner F x ∧ b' ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ v ∈ F, onArc P u F x a v = onArc P u F z' b' v) ∧ x.1 = z'.1 := by
      rcases he with he | he
      · exact ⟨z, b, hz, hne, hne', hb, hno, he⟩
      · refine ⟨P.partner F z, 1 - b, hz.partner, fun e => hne' ?_, fun e => hne ?_,
          ⟨by linarith [hb.2], by linarith [hb.1]⟩,
          fun v hv => by rw [onArc_partner hz, sub_sub_cancel]; exact hno v hv, he⟩
        · rw [← e, hz.partner_partner]
        · exact hz.partner_inj hx e
    have hlevel : x.2 ≠ z.2 := fun e => hne (Prod.ext he.symm e.symm)
    rcases hlevel.lt_or_gt with hl | hl
    · exact ⟨x, z, a, b, hx, hz, hne, hne', ha, hb, hno, he, hl⟩
    · exact ⟨z, x, b, a, hz, hx, hne.symm, fun e => hne' (by rw [e, hz.partner_partner]), hb, ha,
        fun v hv => (hno v hv).symm, he.symm, hl⟩
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  have hze : z.1 = {lo, hi} := he.symm.trans hxe
  have hh := farHeight_le_of_lt hR hu.weak h₁ h₂ h₃ hx hz hxe hze hlt
  have arc : ∀ {w}, P.IsIncidence {lo, hi, r} w → w.1 = {lo, hi} →
      IsArc lo hi r (P.partner {lo, hi, r} w).1 (u w) (u (P.partner {lo, hi, r} w)) :=
    fun {w} hw e => ⟨hw.partner.2.2, P.card_fst hw.partner.2.1, e ▸ hR.partner_fst_ne hw,
      hu.pos w hw.2.1, hu.lt_one w hw.2.1, hu.pos _ hw.partner.2.1, hu.lt_one _ hw.partner.2.1⟩
  have hA := arc hx hxe
  have hB := arc hz hze
  have hs := hA.isSidePoint h₁ h₂ h₃
  have hs' := hB.isSidePoint h₁ h₂ h₃
  set f := (P.partner {lo, hi, r} x).1
  set g := (P.partner {lo, hi, r} z).1
  set X := location f (u (P.partner {lo, hi, r} x))
  set Z := location g (u (P.partner {lo, hi, r} z))
  have hab := hu.strictMono x hx.2.1 z hz.2.1 he hlt
  obtain ⟨ua, ra, -⟩ := base_coords h₁ h₂ h₃ (u x)
  obtain ⟨ub, rb, -⟩ := base_coords h₁ h₂ h₃ (u z)
  have hfar : ¬ (abscissa hi r X = abscissa hi r Z ∧ X r = Z r) := fun e => by
    obtain ⟨e₁, e₂⟩ := eq_of_farHeight_eq h₁ h₂ h₃ hA.subset hA.card_eq hA.ne hB.subset
      hB.card_eq hB.ne hA.pos' hA.lt_one' hB.pos' hB.lt_one'
      (show height (abscissa hi r X) (X r) = height (abscissa hi r Z) (Z r) by rw [e.1, e.2])
    exact hne.symm (hx.partner_inj hz (hu.eq_of_eq hx.partner.2.1 hz.partner.2.1 e₁ e₂))
  have er : a * X r = b * Z r := by
    have := hno r (by simp)
    rw [onArc, onArc, hxe, hze, ra, rb] at this
    simpa using this
  have key : ∀ (t c : ℝ) (Y : V → ℝ), Y r ≠ 0 → abscissa hi r (location {lo, hi} t) = t →
      location {lo, hi} t r = 0 →
      t + slope t (abscissa hi r Y) (Y r) * (c * Y r) =
        (1 - c) * location {lo, hi} t hi + c * Y hi + c * Y r / 2 := by
    intro t c Y hY ut rt
    rw [abscissa, rt] at ut
    rw [mul_left_comm, slope, div_mul_cancel₀ _ hY, abscissa]
    linear_combination -(1 - c) * ut
  have eline : u x + slope (u x) (abscissa hi r X) (X r) * (a * X r) =
      u z + slope (u z) (abscissa hi r Z) (Z r) * (a * X r) := by
    have := hno hi (by simp)
    rw [onArc, onArc, hxe, hze] at this
    rw [key _ _ _ hs.pos.ne' ua ra, er, key _ _ _ hs'.pos.ne' ub rb]
    linarith
  have hY₀ : 0 ≤ a * X r := mul_nonneg ha.1 hs.pos.le
  have hy : a * X r ≤ X r := mul_le_of_le_one_left hs.pos.le ha.2
  have hy' : a * X r ≤ Z r := er ▸ mul_le_of_le_one_left hs'.pos.le hb.2
  rcases hy.lt_or_eq with l | l
  · rcases hy'.lt_or_eq with l' | l'
    · exact (line_lt_line hA.pos hB.lt_one hab hs hs' hh hY₀ l l').ne eline
    · rw [l'] at eline
      exact meet_ne_top hA.pos hA.lt_one hs' hs (l' ▸ hy)
        (fun e => hfar ⟨e.1.symm, e.2.symm⟩) eline.symm
  · rw [l] at eline
    exact meet_ne_top hB.pos hB.lt_one hs hs' (l ▸ hy') hfar eline

/-- **Reduced placed patterns are separated**, uniformly for small changes of the places. -/
theorem exists_isSeparated (hR : HasNoReturn P) (hu : IsPlacing P u) (c : Finset V × ℤ → ℝ) :
    ∃ d, 0 < d ∧ d ≤ 1 ∧
      ∀ᶠ η in 𝓝 (0 : ℝ), IsSeparated P (fun p => u p + η * c p) d := by
  classical
  let S := (P.incidences ×ˢ P.incidences).filter fun p =>
    p.2.1 = p.1.1 ∧ p.2.2 ≠ p.1.2 ∧ p.2.2 ≠ P.partner p.1.1 p.1.2
  let I := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let h := fun (p : (Finset V × (Finset V × ℤ)) × (Finset V × (Finset V × ℤ))) (η : ℝ)
    (k : ℝ × ℝ) => chordLength p.1.1 (onArc P (fun q => u q + η * c q) p.1.1 p.1.2 k.1)
      (onArc P (fun q => u q + η * c q) p.1.1 p.2.2 k.2)
  have hcont : ∀ p, Continuous fun w : ℝ × ℝ × ℝ => h p w.1 w.2 := by
    intro p
    refine Real.continuous_sqrt.comp ((continuous_finsetSum _ fun v _ => ?_).div_const _)
    have hloc : ∀ q : Finset V × ℤ,
        Continuous fun w : ℝ × ℝ × ℝ => location q.1 (u q + w.1 * c q) v := fun q =>
      (continuous_location q.1 v).comp (by fun_prop)
    simp only [onArc]
    have := hloc p.1.2
    have := hloc (P.partner p.1.1 p.1.2)
    have := hloc p.2.2
    have := hloc (P.partner p.1.1 p.2.2)
    fun_prop
  have hpair : ∀ p ∈ S, ∃ d > 0, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ k ∈ I, d ≤ h p η k := by
    intro p hp
    obtain ⟨hp, he, hn, hn'⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.1 hp
    have hi₁ := Pattern.mem_incidences.1 hp₁
    have hi₂ := Pattern.mem_incidences.1 hp₂
    rw [he] at hi₂
    have hK : IsCompact I := isCompact_Icc.prod isCompact_Icc
    obtain ⟨k₀, hk₀, hmin⟩ := hK.exists_isMinOn ⟨(0, 0), by simp [I]⟩
      ((hcont p).comp (continuous_const (y := (0 : ℝ)).prodMk continuous_id)).continuousOn
    have hpos : 0 < h p 0 k₀ := by
      obtain ⟨v, hv, hv'⟩ := onArc_ne hR hu hi₁ hi₂ hn hn' hk₀.1 hk₀.2
      refine Real.sqrt_pos.2 (div_pos (lt_of_lt_of_le ?_
        (Finset.single_le_sum (fun w _ => sq_nonneg _) hv)) two_pos)
      refine sq_pos_of_ne_zero (sub_ne_zero.2 ?_)
      simpa [onArc] using hv'
    refine ⟨h p 0 k₀ / 2, half_pos hpos, hK.eventually_forall_of_forall_eventually fun k hk => ?_⟩
    exact ((hcont p).tendsto (0, k)).eventually_const_le
      ((half_lt_self hpos).trans_le (isMinOn_iff.1 hmin k hk))
  choose! d hd hev using hpair
  refine ⟨(insert 1 (S.image d)).min' (Finset.insert_nonempty _ _), ?_,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
  · simp only [Finset.lt_min'_iff, Finset.forall_mem_insert, Finset.forall_mem_image]
    exact ⟨one_pos, hd⟩
  filter_upwards [(Filter.eventually_all_finset S).2 hev] with η hη F x z hx hz hn hn' a ha b hb
  have hp : ((F, x), (F, z)) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨Pattern.mem_incidences.2 hx, Pattern.mem_incidences.2 hz⟩, rfl, hn, hn'⟩
  exact (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d hp))).trans
    (hη _ hp (a, b) ⟨ha, hb⟩)

end SmithConjecture.Engine
