/-
Potentials of patterns in a colourable complex.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Region
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting

/-!
# Colourings and coorientations

In a colourable complex the numbers mod 2 of the points of a full pattern on the edges are the
changes of a function on the vertices. With the number of points below it this gives the side of a
point, and the two ends of each arc have the sides of a coorientation, as for a closed surface in a
simply connected manifold.

## Main results

* `EquivariantSphere.sum_before_rim`: the points before a given one on a rim.
* `EquivariantSphere.IsFull.exists_coorientation`: full patterns are cooriented.
-/

open Finset

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V]

/-- In a colourable complex an edge function mod 2 which is even on each rim is the change of a
function of the vertices. -/
theorem IsColourable.exists_potential {T : Set (Finset V)} (hT : IsColourable T)
    (q : Finset V → ZMod 2)
    (hq : ∀ F : Finset V, (∃ s ∈ T, F ⊆ s) → F.card = 3 → ∑ e ∈ F.powersetCard 2, q e = 0) :
    ∃ f : V → ZMod 2, ∀ e : Finset V, (∃ s ∈ T, e ⊆ s) → e.card = 2 →
      q e = ∑ v ∈ e, f v := by
  obtain ⟨χ, hχ⟩ := hT q fun a b c hab hac hbc hs => by
    have h3 : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
    have n₁ : ({a, b} : Finset V) ≠ {b, c} := fun h => by
      simpa [hab, hac] using Finset.ext_iff.1 h a
    have n₂ : ({a, b} : Finset V) ≠ {a, c} := fun h => by
      simpa [hab.symm, hbc] using Finset.ext_iff.1 h b
    have n₃ : ({b, c} : Finset V) ≠ {a, c} := fun h => by
      simpa [hab.symm, hbc] using Finset.ext_iff.1 h b
    have hpair : ({{a, b}, {b, c}, {a, c}} : Finset (Finset V)) =
        ({a, b, c} : Finset V).powersetCard 2 := by
      refine Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;>
          simp [Finset.mem_powersetCard, Finset.insert_subset_iff, hab, hac, hbc]
      · simp [Finset.card_powersetCard, h3, n₁, n₂, n₃]
    have := hq _ hs h3
    rw [← hpair, Finset.sum_insert (by simp [n₁, n₂]), Finset.sum_pair n₃] at this
    rw [← this, add_assoc]
  refine ⟨χ, fun e hs he => ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  rw [Finset.sum_pair hab]
  exact hχ a b hab hs

/-- The value of a function at the lower end of an edge. -/
def lowValue (f : V → ZMod 2) (e : Finset V) : ZMod 2 :=
  ∑ v ∈ e, if ∀ w ∈ e, v ≤ w then f v else 0

/-- The lower end of an ordered pair. -/
theorem lowValue_pair (f : V → ZMod 2) {a b : V} (h : a < b) : lowValue f {a, b} = f a := by
  simp [lowValue, Finset.sum_pair h.ne, h.le, h.not_ge]

/-- **The points before a given one on a rim**: if the numbers mod 2 of the points on the sides
are the changes of `f`, then the number mod 2 of those before a point is given by the values of `f`
at the starts of the rim and of its edge, the points below it on its edge and, on the descending
side, the point itself. -/
theorem sum_before_rim {F : Finset V} (hF : F.card = 3) {U : Finset (Finset V × ℤ)}
    (hU : ∀ z ∈ U, z.1.card = 2) {f : V → ZMod 2}
    (hf : ∀ e ⊆ F, e.card = 2 → (({z ∈ U | z.1 = e}.card : ℕ) : ZMod 2) = ∑ v ∈ e, f v)
    {x : Finset V × ℤ} (hx : x.1 ⊆ F) (hx2 : x.1.card = 2) :
    ∑ z ∈ U with z.1 ⊆ F, before F z x = lowValue f F + lowValue f x.1 +
      (({z ∈ U | z.1 = x.1 ∧ z.2 < x.2}.card : ℕ) : ZMod 2) +
      descent F x.1 * (if x ∈ U then 1 else 0) := by
  classical
  obtain ⟨a, b, c, hab, hbc, rfl⟩ : ∃ a b c : V, a < b ∧ b < c ∧ F = {a, b, c} := by
    have h01 : (0 : Fin 3) < 1 := by decide
    have h12 : (1 : Fin 3) < 2 := by decide
    refine ⟨_, _, _, (F.orderEmbOfFin hF).strictMono h01, (F.orderEmbOfFin hF).strictMono h12, ?_⟩
    ext v
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin F hF, Set.mem_range, Fin.exists_fin_succ,
      Fin.exists_fin_succ, Fin.exists_fin_succ]
    simp [eq_comm]
  have hac := hab.trans hbc
  have sides : ∀ e ⊆ ({a, b, c} : Finset V), e.card = 2 →
      e ∈ ({{a, b}, {b, c}, {a, c}} : Finset (Finset V)) := by
    intro e he he2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show (({a, b, c} : Finset V) \ e).card = 1 by
      rw [Finset.card_sdiff_of_subset he, hF, he2])
    have he' : e = ({a, b, c} : Finset V) \ {r} := by
      rw [← hr, Finset.sdiff_sdiff_eq_self he]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hrF : r ∈ ({a, b, c} : Finset V) :=
      (Finset.mem_sdiff.1 (hr ▸ Finset.mem_singleton_self r)).1
    rcases (by simpa using hrF : r = a ∨ r = b ∨ r = c) with rfl | rfl | rfl
    all_goals rw [← Finset.erase_eq] at he'
    · exact .inr (.inl (by simpa [hab.ne, hac.ne] using he'))
    · refine .inr (.inr (he'.trans ?_))
      rw [Finset.erase_insert_of_ne hab.ne, Finset.erase_insert (by simp [hbc.ne])]
    · refine .inl (he'.trans ?_)
      rw [Finset.erase_insert_of_ne hac.ne, Finset.erase_insert_of_ne hbc.ne]
      simp
  -- the sum over one side
  have side : ∀ e ⊆ ({a, b, c} : Finset V), e.card = 2 →
      ∑ z ∈ {z ∈ U | z.1 ⊆ {a, b, c}} with z.1 = e, before {a, b, c} z x =
        if e = x.1 then (({z ∈ U | z.1 = x.1 ∧ z.2 < x.2}.card : ℕ) : ZMod 2) +
            descent {a, b, c} x.1 * (∑ v ∈ e, f v) +
            descent {a, b, c} x.1 * (if x ∈ U then 1 else 0)
          else (∑ v ∈ e, f v) * before {a, b, c} (e, 0) (x.1, 0) := by
    intro e he he2
    have heq : {z ∈ {z ∈ U | z.1 ⊆ ({a, b, c} : Finset V)} | z.1 = e} = {z ∈ U | z.1 = e} := by
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ he⟩, h.2⟩⟩
    rw [heq, ← hf e he he2]
    by_cases hex : e = x.1
    · rw [if_pos hex]
      subst hex
      have hb : ∀ z ∈ ({z ∈ U | z.1 = x.1} : Finset _), before {a, b, c} z x =
          (if z.2 < x.2 then 1 else 0) + descent {a, b, c} x.1 +
            (if z = x then descent {a, b, c} x.1 else 0) := by
        intro z hz
        obtain ⟨hz, hze⟩ := Finset.mem_filter.1 hz
        by_cases hzx : z = x
        · subst hzx
          simp [before, CharTwo.add_self_eq_zero]
        · have hne : z.2 ≠ x.2 := fun h => hzx (Prod.ext hze h)
          rw [if_neg hzx, add_zero, ← before_same_edge hF hx hx2 hne,
            show (x.1, z.2) = z from Prod.ext hze.symm rfl]
      rw [Finset.sum_congr rfl hb, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_ite_eq', nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_one, Finset.filter_filter]
      by_cases hxU : x ∈ U
      · simp [hxU, mul_comm]
      · simp [hxU, mul_comm]
    · have hb : ∀ z ∈ ({z ∈ U | z.1 = e} : Finset _),
          before {a, b, c} z x = before {a, b, c} (e, 0) (x.1, 0) := fun z hz => by
        obtain ⟨hz, hze⟩ := Finset.mem_filter.1 hz
        exact before_congr hF (hze.symm ▸ he) (hU z hz) hx hx2 (hze.symm ▸ hex) hze rfl
      rw [if_neg hex, Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul]
  have key : ∀ i : ℤ, rimKey {a, b, c} (({a, b} : Finset V), i) = toLex (0, i) ∧
      rimKey {a, b, c} (({b, c} : Finset V), i) = toLex (1, i) ∧
      rimKey {a, b, c} (({a, c} : Finset V), i) = toLex (2, -i) := fun i => by
    simp [rimKey, hab.ne, hab.ne', hbc.ne, hbc.ne', hac.ne, hac.ne', hab.le, hbc.le, hac.le,
      hab.not_ge, hbc.not_ge, hac.not_ge]
  obtain ⟨d₁, d₂, d₃⟩ := descent_sides hab hac.ne' hbc.ne'
  rw [Finset.pair_comm c a] at d₂
  rw [Finset.pair_comm c b] at d₃
  rw [if_pos hac, if_pos hbc] at d₁
  rw [if_neg hbc.not_gt, zero_add] at d₂
  rw [if_neg hac.not_gt] at d₃
  have n₁ : ({a, b} : Finset V) ≠ {b, c} := fun h => by
    simpa [hab.ne, hac.ne] using Finset.ext_iff.1 h a
  have n₂ : ({a, b} : Finset V) ≠ {a, c} := fun h => by
    simpa [hab.ne', hbc.ne] using Finset.ext_iff.1 h b
  have n₃ : ({b, c} : Finset V) ≠ {a, c} := fun h => by
    simpa [hab.ne', hbc.ne] using Finset.ext_iff.1 h b
  have hlow : lowValue f {a, b, c} = f a := by
    simp [lowValue, hab.ne, hac.ne, hbc.ne, hab.le, hac.le, hab.not_ge, hbc.not_ge, hac.not_ge]
  have hmaps : ∀ z ∈ ({z ∈ U | z.1 ⊆ {a, b, c}} : Finset _),
      z.1 ∈ ({{a, b}, {b, c}, {a, c}} : Finset (Finset V)) := fun z hz =>
    sides _ (Finset.mem_filter.1 hz).2 (hU z (Finset.mem_filter.1 hz).1)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fun z => before {a, b, c} z x,
    Finset.sum_insert (by simp [n₁, n₂]), Finset.sum_pair n₃]
  rw [side {a, b} (by simp [Finset.insert_subset_iff]) (Finset.card_pair hab.ne),
    side {b, c} (by simp) (Finset.card_pair hbc.ne),
    side {a, c} (by simp [Finset.insert_subset_iff]) (Finset.card_pair hac.ne), hlow]
  generalize (({z ∈ U | z.1 = x.1 ∧ z.2 < x.2}.card : ℕ) : ZMod 2) = L
  generalize (if x ∈ U then (1 : ZMod 2) else 0) = g
  rw [Finset.sum_pair hab.ne, Finset.sum_pair hbc.ne, Finset.sum_pair hac.ne]
  have h := sides _ hx hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h <;>
    simp [h, n₁, n₂, n₃, n₁.symm, n₂.symm, n₃.symm, before, key, Prod.Lex.lt_iff, d₁, d₂, d₃,
      lowValue_pair f hab, lowValue_pair f hbc, lowValue_pair f hac] <;>
    revert L g <;> generalize f a = A, f b = B, f c = C <;> revert A B C <;> decide

variable {K : TetraComplex V} {P : K.Pattern} {T : Set (Finset V)}

/-- **Full patterns of a colourable complex are cooriented.** -/
theorem IsFull.exists_coorientation (hfull : IsFull T P) (hcol : IsColourable T) :
    ∃ ψ : Finset V × ℤ → ZMod 2, ∀ F x, P.IsIncidence F x →
      ψ x + ψ (P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1 := by
  classical
  obtain ⟨f, hf⟩ := hcol.exists_potential
    (fun e => (({z ∈ P.pts | z.1 = e}.card : ℕ) : ZMod 2)) (by
    rintro F ⟨s, hs, hFs⟩ hF3
    rw [← Nat.cast_sum]
    have hfib : ∀ e ∈ F.powersetCard 2, ({z ∈ P.pts | z.1 = e} : Finset _) =
        {z ∈ {z ∈ P.pts | z.1 ⊆ F} | z.1 = e} := fun e he => by
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ (Finset.mem_powersetCard.1 he).1⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    rw [Finset.sum_congr rfl fun e he => congrArg Finset.card (hfib e he),
      ← Finset.card_eq_sum_card_fiberwise fun z hz => Finset.mem_powersetCard.2
        ⟨(Finset.mem_filter.1 hz).2, P.card_fst (Finset.mem_filter.1 hz).1⟩, Finset.cast_card]
    have hinc : ∀ z ∈ ({z ∈ P.pts | z.1 ⊆ F} : Finset _), P.IsIncidence F z := fun z hz => by
      obtain ⟨hzp, hzF⟩ := Finset.mem_filter.1 hz
      exact ⟨K.mem_triangles.2 ⟨s, hfull.complete z hzp s hs (hzF.trans hFs), hFs, hF3⟩, hzp, hzF⟩
    exact Finset.sum_involution (fun z _ => P.partner F z)
      (fun _ _ => CharTwo.add_self_eq_zero _) (fun z hz _ => (hinc z hz).partner_ne)
      (fun z hz => Finset.mem_filter.2 ⟨(hinc z hz).partner.2.1, (hinc z hz).partner.2.2⟩)
      fun z hz => (hinc z hz).partner_partner)
  refine ⟨fun y => lowValue f y.1 +
    (({z ∈ P.pts | z.1 = y.1 ∧ z.2 < y.2}.card : ℕ) : ZMod 2), fun F x hx => ?_⟩
  set y := P.partner F x with hy_def
  have hy : P.IsIncidence F y := hx.partner
  have hF := card_of_mem_triangles hx.1
  have hrim : ∀ {w}, P.IsIncidence F w → ∑ z ∈ P.pts with z.1 ⊆ F, before F z w =
      lowValue f F + lowValue f w.1 +
        (({z ∈ P.pts | z.1 = w.1 ∧ z.2 < w.2}.card : ℕ) : ZMod 2) + descent F w.1 := by
    intro w hw
    obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hw.1
    rw [sum_before_rim hF (fun z hz => P.card_fst hz)
      (fun e he he2 => hf e ⟨s, hfull.subset s hs, he.trans hFs⟩ he2) hw.2.2 (P.card_fst hw.2.1),
      if_pos hw.2.1, mul_one]
  -- the other arcs do not separate the two ends
  have hsum : ∑ z ∈ P.pts with z.1 ⊆ F, (before F z x + before F z y) = 1 := by
    rw [← Finset.sum_sdiff (s₁ := {x, y}) (by
      simp [Finset.insert_subset_iff, hx.2.1, hx.2.2, hy.2.1, hy.2.2])]
    rw [Finset.sum_pair hx.partner_ne.symm, show before F x x = 0 by simp [before],
      show before F y y = 0 by simp [before], zero_add, add_zero,
      before_add_before hF hx.2.2 (P.card_fst hx.2.1) hy.2.2 (P.card_fst hy.2.1)
        hx.partner_ne.symm, Finset.sum_involution (fun z _ => P.partner F z)]
    · exact zero_add 1
    all_goals intro z hz
    all_goals simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hz ⊢
    all_goals have hi : P.IsIncidence F z := ⟨hx.1, hz.1.1, hz.1.2⟩
    · have px : P.partner F z ≠ x := fun e => hz.2.2 (by rw [hy_def, ← e, hi.partner_partner])
      have py : P.partner F z ≠ y := fun e => hz.2.1 (hi.partner_inj hx e)
      have hnc := P.noncrossing F hx.1 x hx.2.1 hx.2.2 z hi.2.1 hi.2.2 hz.2.1 hz.2.2
      have flip : ∀ {p r}, P.IsIncidence F p → P.IsIncidence F r → p ≠ r →
          before F p r = 1 + before F r p := fun {p r} hp hr n =>
        (by decide : ∀ a b : ZMod 2, a + b = 1 → a = 1 + b) _ _
          (before_add_before hF hp.2.2 (P.card_fst hp.2.1) hr.2.2 (P.card_fst hr.2.1) n)
      rw [flip hx hi (Ne.symm hz.2.1), flip hy hi (Ne.symm hz.2.2), flip hx hi.partner px.symm,
        flip hy hi.partner py.symm] at hnc
      revert hnc
      generalize before F z x = a, before F z y = b, before F (P.partner F z) x = c,
        before F (P.partner F z) y = d
      revert a b c d
      decide
    · exact fun _ => hi.partner_ne
    · exact ⟨⟨hi.partner.2.1, hi.partner.2.2⟩,
        fun e => hz.2.2 (by rw [hy_def, ← e, hi.partner_partner]),
        fun e => hz.2.1 (hi.partner_inj hx e)⟩
    · exact hi.partner_partner
  rw [Finset.sum_add_distrib, hrim hx, hrim hy] at hsum
  dsimp only
  revert hsum
  generalize lowValue f F = A, lowValue f x.1 = B, lowValue f y.1 = B', descent F x.1 = D,
    descent F y.1 = D', (({z ∈ P.pts | z.1 = x.1 ∧ z.2 < x.2}.card : ℕ) : ZMod 2) = M,
    (({z ∈ P.pts | z.1 = y.1 ∧ z.2 < y.2}.card : ℕ) : ZMod 2) = M'
  grind

end EquivariantSphere

end
