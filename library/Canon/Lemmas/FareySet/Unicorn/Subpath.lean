/-
Unicorn paths are invariant under taking subpaths.
-/
import Canon.Lemmas.FareySet.Unicorn.Crossing

/-!
# Subpaths of unicorn paths

Let `c` be the unicorn arc next to `b`, oriented from the end of `b`. A unicorn arc of `a` and
`b` other than `c` is a unicorn arc of `a` and `c`, except possibly for one which misses both `a`
and `c`.

* `FareySet.Placement.Unicorn.subpath`.
* `FareySet.Placement.IsFirst.unicorn_mul`, `OnPath.of_corner`: the converse inclusion.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]

/-- The configuration in a strip between two crossing chords is impossible. -/
private theorem false_of_strip {α α' y y' z z' p p' q q' : C} (haJ : Cr (α, α') (y, y'))
    (haK : Cr (α, α') (z, z')) (hau : Cr (α, α') (y, q)) (hav : Cr (α, α') (z, p))
    (hgJ : Cr (q, q') (y, y')) (hkK : Cr (p, p') (z, z')) (hgk : ¬ Cr (q, q') (p, p'))
    (hne : ¬ ((z = y ∧ p = q) ∨ (z = q ∧ p = y)))
    (h1 : ¬ ((sbtw y α y' ∧ sbtw y z y') ∨ (sbtw y' α y ∧ sbtw y' z y)))
    (h2 : ¬ ((sbtw y α y' ∧ sbtw y z' y') ∨ (sbtw y' α y ∧ sbtw y' z' y)))
    (h3 : ¬ ((sbtw y α y' ∧ sbtw y p y') ∨ (sbtw y' α y ∧ sbtw y' p y)))
    (h4 : ¬ Cr (z, z') (α, q))
    (h5 : ¬ ((sbtw z α p ∧ sbtw z y p) ∨ (sbtw p α z ∧ sbtw p y z)))
    (h6 : ¬ ((sbtw z α p ∧ sbtw z q p) ∨ (sbtw p α z ∧ sbtw p q z))) : False := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw α
  -- crossings with `(α, α')` and sides with respect to chords off `α`
  have cut : ∀ {u v : C}, Cr (α, α') (u, v) →
      (α < u ∧ u < α' ∧ α' < v) ∨ (α < v ∧ v < α' ∧ α' < u) := fun {u v} h => by
    have := hbot u
    have := hbot v
    have := hbot α'
    simp only [Cr, crosses_iff, hL] at h
    grind
  have same : ∀ {u v x : C}, α < u → u < v →
      ¬ ((sbtw u α v ∧ sbtw u x v) ∨ (sbtw v α u ∧ sbtw v x u)) → u ≤ x ∧ x ≤ v := fun {u v x} => by
    have := hbot x
    simp only [hL]
    grind
  have same' : ∀ {u v x : C}, α < v → v < u →
      ¬ ((sbtw u α v ∧ sbtw u x v) ∨ (sbtw v α u ∧ sbtw v x u)) → v ≤ x ∧ x ≤ u := fun {u v x} => by
    have := hbot x
    simp only [hL]
    grind
  simp only [Cr, crosses_iff] at hgJ hkK hgk h4
  rcases cut haJ with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases cut haK with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rcases cut hau with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;>
    rcases cut hav with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
  all_goals first
    | (have r1 := same (u := y) (v := y') a1 (a2.trans a3) h1
       have r2 := same (u := y) (v := y') a1 (a2.trans a3) h2
       have r3 := same (u := y) (v := y') a1 (a2.trans a3) h3)
    | (have r1 := same' (u := y) (v := y') a1 (a2.trans a3) h1
       have r2 := same' (u := y) (v := y') a1 (a2.trans a3) h2
       have r3 := same' (u := y) (v := y') a1 (a2.trans a3) h3)
  all_goals first
    | (have r5 := same (u := z) (v := p) d1 (d2.trans d3) h5
       have r6 := same (u := z) (v := p) d1 (d2.trans d3) h6)
    | (have r5 := same' (u := z) (v := p) d1 (d2.trans d3) h5
       have r6 := same' (u := z) (v := p) d1 (d2.trans d3) h6)
  all_goals
    have := hbot q'
    have := hbot p'
    simp only [hL] at *
    grind

/-- A chord crossing two arms of a fixed end crosses a neighbouring translate. -/
private theorem cr_or_cr_between {n : G} {o x α u v : C} (ho : n • o = o)
    (hbet : Cr (n • α, o) (α, x)) (h1 : Cr (u, v) (o, α)) (h2 : Cr (u, v) (o, x)) :
    Cr (u, v) (o, n • x) ∨ Cr (u, v) (o, n⁻¹ • x) := by
  have ho' : n⁻¹ • o = o := inv_smul_eq_iff.2 ho.symm
  have t1 : sbtw o (n • x) (n • α) ↔ sbtw o x α := by
    conv_lhs => rw [← ho, sbtw_smul_iff]
  have t1' : sbtw o (n • α) (n • x) ↔ sbtw o α x := by
    conv_lhs => rw [← ho, sbtw_smul_iff]
  have t2 : sbtw o x (n • α) ↔ sbtw o (n⁻¹ • x) α := by
    conv_lhs => rw [← ho, ← sbtw_smul_iff n⁻¹]
    simp
  have t2' : sbtw o (n • α) x ↔ sbtw o α (n⁻¹ • x) := by
    conv_lhs => rw [← ho, ← sbtw_smul_iff n⁻¹]
    simp
  have t3 : sbtw o x (n • x) ↔ sbtw o (n⁻¹ • x) x := by
    conv_lhs => rw [← ho, ← sbtw_smul_iff n⁻¹]
    simp
  have t3' : sbtw o (n • x) x ↔ sbtw o x (n⁻¹ • x) := by
    conv_lhs => rw [← ho, ← sbtw_smul_iff n⁻¹]
    simp
  have d1 : n • x ≠ o := fun e => by
    rw [← ho] at e
    obtain rfl := smul_left_cancel n e
    exact h2.not_isDiag_right (by simp)
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw o
  have := hbot α
  have := hbot x
  have := hbot u
  have := hbot v
  have := hbot (n • α)
  have := hbot (n • x)
  have := hbot (n⁻¹ • x)
  simp only [Cr, crosses_iff, hL] at *
  grind

namespace Placement

variable {P : Placement G C} {a b : C × C} {h j : G}

/-- The first crossing is first on every translate. -/
theorem IsFirst.pos_le (hf : P.IsFirst a b h) {g k : G} (hk : Cr (g • a) (k • b)) :
    P.pos (g • a) ((g * h) • b) ≤ P.pos (g • a) (k • b) := by
  have := hf.2 (g⁻¹ * k) (by rw [mul_smul]; exact cr_smul_left_iff.1 hk)
  rw [← P.pos_le_pos_smul_iff g] at this
  simpa [smul_smul] using this

/-- Two translates of `a` with the same first end do not both cross a translate of `b` at the
first crossing of one of them. -/
theorem IsFirst.eq_of_smul_eq (hf : P.IsFirst a b h) (hb : IsSimplePair G s(b.1, b.2)) {g n : G}
    (hn : Cr (n • a) ((g * h) • b)) (he : n • a.1 = g • a.1) : n = g := by
  have hng : Cr (n • a) ((n * h) • b) := by rw [mul_smul]; exact (cr_smul_iff n).2 hf.1
  have hgg : Cr (g • a) ((g * h) • b) := by rw [mul_smul]; exact (cr_smul_iff g).2 hf.1
  rcases (hf.pos_le hn).eq_or_lt with e | hlt
  · exact mul_right_cancel (P.eq_of_pos_eq hb hng hn e)
  · obtain ⟨k1, k2⟩ := P.pos_lt_transfer_of_eq hng hn hgg (not_cr_smul hb _ _) hlt he.symm
    exact absurd (hf.pos_le k1) k2.not_ge

/-- A translate of the arc next to `b` which crosses `a` does so on the part from `b`. -/
theorem IsFirst.cr_of_cr_smul_corner (hf : P.IsFirst a b h) (ha : IsSimplePair G s(a.1, a.2))
    {k : G} (hk : Cr a (k • corner (h • b) a)) :
    Cr ((k * h) • b) a ∧ P.pos ((k * h) • b) a ≤ P.pos ((k * h) • b) (k • a) := by
  have hkc : k • corner (h • b) a = corner ((k * h) • b) (k • a) := by
    rw [smul_corner, smul_smul]
  have hkhb : Cr ((k * h) • b) (k • a) := by
    rw [mul_smul]
    exact (cr_smul_iff k).2 hf.1.symm
  rcases P.cr_of_cr_corner hkhb (hkc ▸ hk.symm) with k1 | k1
  · exact k1
  · exact absurd k1.1.symm (not_cr_smul_right ha k)

section CornerOrder

variable (ha : IsSimplePair G s(a.1, a.2)) (hb : IsSimplePair G s(b.1, b.2))
  (hf : P.IsFirst a b h)
include ha hb hf

/-- Translates of the arc next to `b` cross `a` in the order of the translates of `b` from which
they come. -/
private theorem pos_lt_of_pos_corner_lt {k g : G} (hk : Cr a (k • corner (h • b) a))
    (hc : Cr a (g • corner (h • b) a))
    (hlt : P.pos a (k • corner (h • b) a) < P.pos a (g • corner (h • b) a)) :
    P.pos a ((k * h) • b) < P.pos a ((g * h) • b) := by
  have hkhb : Cr ((k * h) • b) (k • a) := by
    rw [mul_smul]
    exact (cr_smul_iff k).2 hf.1.symm
  have hJg : Cr ((g * h) • b) (g • a) := by
    rw [mul_smul]
    exact (cr_smul_iff g).2 hf.1.symm
  obtain ⟨hKa, -⟩ := hf.cr_of_cr_smul_corner ha hk
  obtain ⟨hJa, -⟩ := hf.cr_of_cr_smul_corner ha hc
  have hkc : k • corner (h • b) a = corner ((k * h) • b) (k • a) := by
    rw [smul_corner, smul_smul]
  have hgc : g • corner (h • b) a = corner ((g * h) • b) (g • a) := by
    rw [smul_corner, smul_smul]
  have hkg : k ≠ g := by rintro rfl; exact hlt.false
  have hKJ : k * h ≠ g * h := fun e => hkg (mul_right_cancel e)
  have hcs : IsSimplePair G s((corner (h • b) a).1, (corner (h • b) a).2) := by
    have := hf.unicorn.isSimplePair ha hb
    rwa [Sym2.eq_swap] at this
  by_contra hcon
  have hlt' : P.pos a ((g * h) • b) < P.pos a ((k * h) • b) :=
    lt_of_le_of_ne (not_lt.1 hcon) fun e => hKJ (P.eq_of_pos_eq hb hKa.symm hJa.symm e.symm)
  have hJ0 := P.det_left_ne_zero hJa
  obtain ⟨o1, o2⟩ := P.opp_of_pos_lt hJa.symm hKa.symm (not_cr_smul hb _ _) hlt'
  obtain ⟨o5, o6⟩ := P.opp_of_pos_lt hk hc (not_cr_smul hcs _ _) hlt
  · have o3 : ¬ 0 < P.det ((g * h) • b).1 ((g * h) • b).2 a.1 * P.det ((g * h) • b).1 ((g * h) • b).2 (k • a).1 :=
      fun hs => by
        obtain ⟨k1, k2⟩ :=
          P.pos_lt_transfer hJa.symm hKa.symm hkhb.symm (not_cr_smul hb _ _) hlt' hs
        exact k2.not_ge (hf.pos_le k1)
    have o4 : ¬ Cr ((k * h) • b) (a.1, (g • a).1) := fun hs => by
      have hK2 : Cr a.swap ((k * h) • b) := cr_swap_left.2 hKa.symm
      have hJ2 : Cr a.swap ((g * h) • b) := cr_swap_left.2 hJa.symm
      have h1 := P.cr_iff.1 hKa
      have h2 := P.cr_iff.1 hs
      have hpos : 0 < P.det ((k * h) • b).1 ((k * h) • b).2 a.swap.1 *
          P.det ((k * h) • b).1 ((k * h) • b).2 (g • a).1 := by
        have h3 := mul_pos_of_neg_of_neg h1 h2
        have h4 : 0 < (P.det ((k * h) • b).1 ((k * h) • b).2 a.1 *
            P.det ((k * h) • b).1 ((k * h) • b).2 a.1) *
            (P.det ((k * h) • b).1 ((k * h) • b).2 a.2 *
            P.det ((k * h) • b).1 ((k * h) • b).2 (g • a).1) := by
          refine lt_of_lt_of_eq h3 ?_
          ring
        exact (pos_iff_pos_of_mul_pos h4).1 (mul_self_pos.2 (left_ne_zero_of_mul h1.ne))
      obtain ⟨k1, k2⟩ := P.pos_lt_transfer hK2 hJ2 hJg.symm (not_cr_smul hb _ _)
        ((P.pos_swap_lt_iff hKa.symm hJa.symm).2 hlt') hpos
      have := hf.pos_le k1
      exact k2.not_ge this
    rw [hgc] at hc o5 o6
    rw [hkc] at hk o5 o6
    refine false_of_strip (α := a.1) (α' := a.2) hJa.symm hKa.symm hc hk hJg.symm hkhb.symm
      (not_cr_smul ha g k) (fun e => ?_) (fun e => o1.not_gt (P.det_mul_pos_iff.2 e))
      (fun e => o2.not_gt (P.det_mul_pos_iff.2 e)) (fun e => o3 (P.det_mul_pos_iff.2 e)) o4
      (fun e => o5.not_gt (P.det_mul_pos_iff.2 e)) (fun e => o6.not_gt (P.det_mul_pos_iff.2 e))
    have hs : SamePair (k • corner (h • b) a) (g • corner (h • b) a) := by
      rw [hgc, hkc]
      exact Sym2.eq_iff.2 e
    exact hkg (eq_of_samePair hcs hs)

end CornerOrder

section Subpath

variable (ha : IsSimplePair G s(a.1, a.2)) (hb : IsSimplePair G s(b.1, b.2))
  (hu : P.Unicorn a b j) (hf : P.IsFirst a b h) (hjh : j ≠ h)
include ha hb hu hf hjh

/-- The translate is crossed beyond the lift, and crosses back beyond it. -/
private theorem beyond : P.pos a (h • b) < P.pos a (j • b) ∧ Cr (j • b) ((j * h⁻¹) • a) ∧
    P.pos (j • b) a < P.pos (j • b) ((j * h⁻¹) • a) := by
  have hlt : P.pos a (h • b) < P.pos a (j • b) :=
    lt_of_le_of_ne (hf.2 j hu.1) fun e => hjh (P.eq_of_pos_eq hb hf.1 hu.1 e).symm
  have hc : Cr (j • b) ((j * h⁻¹) • a) := by
    have := (cr_smul_iff (j * h⁻¹)).2 hf.1.symm
    simpa [smul_smul] using this
  refine ⟨hlt, hc, lt_of_le_of_ne (not_lt.1 (hu.2 h hf.1 hlt)) fun e => hjh ?_⟩
  have := P.eq_of_pos_eq ha (h := (1 : G)) (by rw [one_smul]; exact hu.1.symm) hc
    (by simpa using e)
  exact mul_inv_eq_one.1 this.symm

/-- The shifted element is a unicorn lift for the corner. -/
private theorem unicorn_subpath (hc : Cr a ((j * h⁻¹) • corner (h • b) a)) :
    P.Unicorn a (corner (h • b) a) (j * h⁻¹) := by
  obtain ⟨hlt0, hJg, -⟩ := beyond ha hb hu hf hjh
  refine ⟨hc, fun k hk hlt hlt2 => ?_⟩
  set g := j * h⁻¹ with hg
  have hgc : g • corner (h • b) a = corner (j • b) (g • a) := by
    rw [smul_corner, smul_smul, hg, inv_mul_cancel_right]
  have hkc : k • corner (h • b) a = corner ((k * h) • b) (k • a) := by
    rw [smul_corner, smul_smul]
  have hkhb : Cr ((k * h) • b) (k • a) := by
    rw [mul_smul]
    exact (cr_smul_iff k).2 hf.1.symm
  obtain ⟨hKa, -⟩ : Cr ((k * h) • b) a ∧
      P.pos ((k * h) • b) a ≤ P.pos ((k * h) • b) (k • a) := by
    rcases P.cr_of_cr_corner hkhb (hkc ▸ hk.symm) with k1 | k1
    · exact k1
    · exact absurd k1.1.symm (not_cr_smul_right ha k)
  have hkg : k ≠ g := by rintro rfl; exact hlt.false
  have hKJ : k * h ≠ j := fun e => hkg (by rw [hg, ← e]; simp)
  have hcs : IsSimplePair G s((corner (h • b) a).1, (corner (h • b) a).2) := by
    have := hf.unicorn.isSimplePair ha hb
    rwa [Sym2.eq_swap] at this
  have claimA : P.pos a ((k * h) • b) < P.pos a (j • b) := by
    have := pos_lt_of_pos_corner_lt ha hb hf hk hc hlt
    rwa [hg, inv_mul_cancel_right] at this
  refine hu.2 (k * h) hKa.symm claimA ?_
  have hm : j * (k * h)⁻¹ = g * k⁻¹ := by rw [hg]; group
  rw [hm]
  have e1 : Cr (g • corner (h • b) a) ((g * k⁻¹) • a) := by
    rw [← cr_smul_iff (g * k⁻¹)] at hk
    simp only [smul_smul, inv_mul_cancel_right] at hk
    exact hk.symm
  have e2 : Cr (j • b) ((g * k⁻¹) • a) := by
    rw [← cr_smul_iff (g * k⁻¹)] at hKa
    rw [smul_smul, ← mul_assoc, inv_mul_cancel_right, hg, inv_mul_cancel_right] at hKa
    exact hKa
  exact (P.pos_lt_transfer_of_eq e1 hc.symm hu.1.symm
    (fun hh => not_cr_smul_right ha _ hh.symm) hlt2 (by rw [hgc])).2

omit [IsFareyAction G C] hb hu hf hjh in
/-- A vanishing determinant puts the moved end at an end of `a`. -/
private theorem end_eq (hd : P.det a.1 a.2 ((j * h⁻¹) • a).1 = 0) :
    (j * h⁻¹) • a.1 = a.1 ∨ (j * h⁻¹) • a.1 = a.2 := by
  have := ne_of_simple ha
  rcases P.det_eq_zero_iff.1 hd with e | e | e
  · exact absurd e this
  · exact Or.inr e.symm
  · exact Or.inl e.symm

/-- In the exceptional case no translate is crossed between the two. -/
private theorem not_between (he : (j * h⁻¹) • a.1 = a.2) {n : G} (hn : Cr (j • b) (n • a))
    (h1 : P.pos (j • b) a < P.pos (j • b) (n • a))
    (h2 : P.pos (j • b) (n • a) < P.pos (j • b) ((j * h⁻¹) • a)) : False := by
  obtain ⟨-, hJg, -⟩ := beyond ha hb hu hf hjh
  set g := j * h⁻¹ with hg
  have hgj : g * h = j := by rw [hg, inv_mul_cancel_right]
  have hn1 : n ≠ 1 := by rintro rfl; rw [one_smul] at h1; exact h1.false
  have hng : n ≠ g := by rintro rfl; exact h2.false
  obtain ⟨o1, o2⟩ := P.opp_of_pos_lt hn hJg (not_cr_smul ha _ _) h2
  obtain ⟨o3, o4⟩ := P.opp_of_pos_lt (A := (j • b).swap) (H := n • a) (J := a)
    (cr_swap_left.2 hn) (cr_swap_left.2 hu.1.symm) (fun hh => not_cr_smul_right ha n hh.symm)
    ((P.pos_swap_lt_iff hn hu.1.symm).2 h1)
  have hop := P.cr_iff.1 hn.symm
  -- the middle translate ends at the common end of the two others
  have hz : P.det (n • a).1 (n • a).2 a.2 = 0 := by
    rw [show (g • a).1 = a.2 from he] at o1
    change P.det (n • a).1 (n • a).2 (j • b).2 * P.det (n • a).1 (n • a).2 a.2 ≤ 0 at o4
    by_contra hz
    set u := P.det (n • a).1 (n • a).2 (j • b).1
    set v := P.det (n • a).1 (n • a).2 (j • b).2
    set w := P.det (n • a).1 (n • a).2 a.2
    have h3 := mul_nonneg_of_nonpos_of_nonpos o1 o4
    have h4 : u * w * (v * w) = u * v * (w * w) := by ring
    have h5 := mul_neg_of_neg_of_pos hop (mul_self_pos.2 hz)
    linarith
  have hα : n • a.1 = a.2 ∨ n • a.2 = a.2 := by
    rcases P.det_eq_zero_iff.1 hz with e | e | e
    · exact absurd (smul_left_cancel n e) (ne_of_simple ha)
    · exact Or.inr e
    · exact Or.inl e
  rcases hα with e | e
  · refine hng (hf.eq_of_smul_eq hb ?_ (e.trans he.symm))
    rw [hgj]
    exact hn.symm
  · have hbet : Cr (n • a.1, a.2) (a.1, (g • a).2) := by
      refine P.cr_iff.2 ?_
      change P.det (n • a.1) a.2 a.1 * P.det (n • a.1) a.2 (g • a.2) < 0
      have e' : (n • a).2 = a.2 := e
      rw [e'] at o2 o3 hop
      change P.det (n • a.1) a.2 (j • b).1 * P.det (n • a.1) a.2 (g • a.2) ≤ 0 at o2
      change P.det (n • a.1) a.2 (j • b).2 * P.det (n • a.1) a.2 a.1 ≤ 0 at o3
      change P.det (n • a.1) a.2 (j • b).1 * P.det (n • a.1) a.2 (j • b).2 < 0 at hop
      set u := P.det (n • a.1) a.2 (j • b).1
      set v := P.det (n • a.1) a.2 (j • b).2
      set x := P.det (n • a.1) a.2 a.1 with hx
      set y := P.det (n • a.1) a.2 (g • a.2) with hy
      have hx0 : x ≠ 0 := fun hh => by
        rcases P.det_eq_zero_iff.1 hh with q | q | q
        · exact ne_of_simple ha (smul_left_cancel n (q.trans e.symm))
        · exact ne_of_simple ha q.symm
        · refine hn1 (eq_one_of_samePair ha ?_)
          show s(a.1, a.2) = s((n • a).1, (n • a).2)
          rw [e', Prod.smul_fst, q]
      have hy0 : y ≠ 0 := fun hh => by
        rcases P.det_eq_zero_iff.1 hh with q | q | q
        · exact ne_of_simple ha (smul_left_cancel n (q.trans e.symm))
        · exact ne_of_simple ha (smul_left_cancel g (he.trans q))
        · refine hng (eq_of_samePair ha ?_)
          show s((n • a).1, (n • a).2) = s((g • a).1, (g • a).2)
          rw [e', Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, he, q]
          exact Sym2.eq_swap
      by_contra hxy
      have h3 := mul_nonneg_of_nonpos_of_nonpos o2 o3
      have h4 : u * y * (v * x) = u * v * (x * y) := by ring
      have h5 := mul_neg_of_neg_of_pos hop (lt_of_le_of_ne (not_lt.1 hxy)
        (mul_ne_zero hx0 hy0).symm)
      linarith
    have key : ∀ m : G, m • a.2 = a.2 → Cr (j • b) (a.2, m • (g • a.2)) → m = 1 := by
      intro m hm hc
      refine mul_eq_right.1 (hf.eq_of_smul_eq hb (g := g) (n := m * g) ?_ ?_)
      · rw [hgj]
        have : (m * g) • a = (a.2, m • (g • a.2)) :=
          Prod.ext (by simp [mul_smul, he, hm]) (by simp [mul_smul])
        rw [this]
        exact hc.symm
      · rw [mul_smul, he, hm]
    have hga : g • a = (a.2, g • a.2) := Prod.ext he rfl
    rcases cr_or_cr_between (u := (j • b).1) (v := (j • b).2) (x := g • a.2) e hbet
      (cr_swap_right.2 hu.1.symm) (hga ▸ hJg) with k | k
    · exact hn1 (key n e k)
    · exact hn1 (inv_eq_one.1 (key n⁻¹ (inv_smul_eq_iff.2 e.symm) k))

/-- In the exceptional case the corner misses both arcs. -/
private theorem exception (he : (j * h⁻¹) • a.1 = a.2) :
    (∀ m : G, ¬ Cr (corner a (j • b)) (m • a)) ∧
      ∀ m : G, ¬ Cr (corner a (j • b)) (m • corner (h • b) a) := by
  obtain ⟨hlt0, hJg, hbey⟩ := beyond ha hb hu hf hjh
  refine ⟨fun m hc => ?_, fun m hc => ?_⟩
  · rcases P.cr_of_cr_corner hu.1 hc with ⟨k1, -⟩ | ⟨k1, k2⟩
    · exact not_cr_smul_right ha m k1
    · have hm : m ≠ 1 := by
        rintro rfl
        exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (by simp) hc
      have k2' : P.pos (j • b) (m • a) < P.pos (j • b) a := lt_of_le_of_ne k2 fun e => hm
        (P.eq_of_pos_eq ha k1 (k := 1) (by rw [one_smul]; exact hu.1.symm) (by simpa using e))
      have hk : Cr a ((m⁻¹ * j) • b) := by
        rw [mul_smul]; exact cr_smul_left_iff.1 k1.symm
      have hge : P.pos a (j • b) ≤ P.pos a ((m⁻¹ * j) • b) := not_lt.1 fun hlt =>
        hu.2 _ hk hlt (by simpa [mul_inv_rev] using k2')
      have hlt : P.pos a (j • b) < P.pos a ((m⁻¹ * j) • b) :=
        lt_of_le_of_ne hge fun e => hm (by simpa using P.eq_of_pos_eq hb hu.1 hk e)
      obtain ⟨q1, q2⟩ := P.pos_lt_transfer_of_eq (A' := (j * h⁻¹) • a) (cr_swap_left.2 hk)
        (cr_swap_left.2 hu.1) hJg.symm (not_cr_smul hb _ _)
        ((P.pos_swap_lt_iff hk hu.1).2 hlt) he
      have := hf.pos_le q1
      rw [inv_mul_cancel_right] at this
      exact q2.not_ge this
  · rw [smul_corner, smul_smul] at hc
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (by simp) hc
    have hmg : m ≠ j * h⁻¹ := by
      rintro rfl
      exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (by simp [mul_smul]) hc
    have hKma : Cr ((m * h) • b) (m • a) := by
      rw [mul_smul]; exact (cr_smul_iff m).2 hf.1.symm
    have hmh : m * h ≠ j := fun e => hmg (by rw [← e]; simp)
    rcases P.exists_hit_of_crosses hu.1 hKma hc with k | k | k | k
    · rcases k with e | ⟨k, k1, k2⟩
      · refine not_cr_smul hb (j) (m * h) ?_
        show Crosses _ s(((m * h) • b).1, ((m * h) • b).2)
        rw [← (e : s(a.1, a.2) = _)]
        exact hu.1.symm
      · have k1' : P.pos a ((m * h) • b) < P.pos a (j • b) :=
          lt_of_le_of_ne k1 fun e => hmh (P.eq_of_pos_eq hb k hu.1 e)
        have hn : Cr (j • b) ((j * (m * h)⁻¹) • a) := by
          rw [← cr_smul_iff (j * (m * h)⁻¹)] at k
          simp only [smul_smul, inv_mul_cancel_right] at k
          exact k.symm
        refine not_between ha hb hu hf hjh he hn
          (lt_of_le_of_ne (not_lt.1 (hu.2 _ k k1')) fun e => hmh ?_) ?_
        · have := P.eq_of_pos_eq ha (h := (1 : G)) (by rw [one_smul]; exact hu.1.symm) hn
            (by simpa using e)
          exact (mul_inv_eq_one.1 this.symm).symm
        · have k2' : P.pos ((m * h) • b) a < P.pos ((m * h) • b) (m • a) :=
            lt_of_le_of_ne k2 fun e => hm1 (P.eq_of_pos_eq ha (h := (1 : G))
              (by rw [one_smul]; exact k.symm) hKma (by simpa using e)).symm
          rw [← P.pos_lt_pos_smul_iff (j * (m * h)⁻¹)] at k2'
          simp only [smul_smul, inv_mul_cancel_right] at k2'
          convert k2' using 3
          group
    · rcases k with e | ⟨k, -⟩
      · exact hmh (eq_of_samePair hb e).symm
      · exact not_cr_smul hb _ _ k
    · rcases k with e | ⟨k, -⟩
      · exact hm1 (eq_one_of_samePair ha e)
      · exact not_cr_smul_right ha m k
    · rcases k with e | ⟨k, -, k2⟩
      · refine not_cr_smul_right ha m ?_
        show Crosses _ s((m • a).1, (m • a).2)
        rw [← (e : s((j • b).1, (j • b).2) = _)]
        exact hu.1
      · exact hmh (P.eq_of_pos_eq hb hKma.symm k.symm
          (le_antisymm (hf.pos_le k.symm) k2))

/-- **Invariance under subpaths.** -/
theorem Unicorn.subpath : (P.Unicorn a (corner (h • b) a) (j * h⁻¹) ∧
      (j * h⁻¹) • (corner (h • b) a).1 = (j • b).1) ∨
    ((∀ m : G, ¬ Cr (corner a (j • b)) (m • a)) ∧
      ∀ m : G, ¬ Cr (corner a (j • b)) (m • corner (h • b) a)) := by
  obtain ⟨hlt0, hJg, hbey⟩ := beyond ha hb hu hf hjh
  obtain ⟨o1, -⟩ := P.opp_of_pos_lt hu.1.symm hJg (not_cr_smul_right ha _) hbey
  rcases o1.lt_or_eq with hs | hs
  · refine Or.inl ⟨unicorn_subpath ha hb hu hf hjh ?_, by simp [smul_smul]⟩
    rw [smul_corner, smul_smul, inv_mul_cancel_right]
    exact P.cr_iff.2 hs
  · rw [mul_eq_zero, or_iff_right (P.det_left_ne_zero hu.1)] at hs
    rcases end_eq ha hs with he | he
    · obtain ⟨k1, k2⟩ :=
        P.pos_lt_transfer_of_eq hf.1 hu.1 hJg.symm (not_cr_smul hb _ _) hlt0 he
      have := hf.pos_le k1
      rw [inv_mul_cancel_right] at this
      exact absurd this k2.not_ge
    · exact Or.inr (exception ha hb hu hf hjh he)

end Subpath

/-- Conversely, the unicorn arcs of `a` and the arc next to `b` come from unicorn arcs of `a` and
`b`. -/
theorem IsFirst.unicorn_mul {g : G} (hf : P.IsFirst a b h) (ha : IsSimplePair G s(a.1, a.2))
    (hb : IsSimplePair G s(b.1, b.2)) (hg : P.Unicorn a (corner (h • b) a) g) :
    P.Unicorn a b (g * h) := by
  obtain ⟨hja, hle⟩ := hf.cr_of_cr_smul_corner ha hg.1
  refine ⟨hja.symm, fun k hk hlt hlt' => ?_⟩
  have hkh : k ≠ h := fun e => by
    rw [e, mul_inv_cancel_right] at hlt'
    exact hle.not_gt hlt'
  have hmul : k * h⁻¹ * h = k := inv_mul_cancel_right k h
  have hka : Cr (k • b) ((k * h⁻¹) • a) := by
    have := (cr_smul_iff (k * h⁻¹)).2 hf.1.symm
    rwa [smul_smul, inv_mul_cancel_right] at this
  -- along the translate of `b`, the chord `a` comes before the translate of `a`
  have hord : P.pos (k • b) a < P.pos (k • b) ((k * h⁻¹) • a) := by
    have h1 := hlt'.trans_le hle
    rw [← P.pos_lt_pos_smul_iff (k * (g * h)⁻¹)] at h1
    simpa [smul_smul, mul_assoc] using h1
  obtain ⟨o1, -⟩ := P.opp_of_pos_lt hk.symm hka (not_cr_smul_right ha _) hord
  have hkc : Cr a ((k * h⁻¹) • corner (h • b) a) := by
    rw [smul_corner, smul_smul, hmul]
    refine P.cr_iff.2 (lt_of_le_of_ne o1 fun e => ?_)
    rw [mul_eq_zero, or_iff_right (P.det_left_ne_zero hk)] at e
    change P.det a.1 a.2 ((k * h⁻¹) • a).1 = 0 at e
    rcases P.det_eq_zero_iff.1 e with q | q | q
    · exact ne_of_simple ha q
    · obtain ⟨q1, q2⟩ := P.pos_lt_transfer_of_eq (A' := (k * h⁻¹) • a)
        (cr_swap_left.2 hja.symm) (cr_swap_left.2 hk) hka.symm (not_cr_smul hb _ _)
        ((P.pos_swap_lt_iff hja.symm hk).2 hlt) q.symm
      have := hf.pos_le q1
      rw [hmul] at this
      exact q2.not_ge this
    · obtain ⟨q1, q2⟩ := P.pos_lt_transfer_of_eq (A' := (k * h⁻¹) • a) hf.1 hk hka.symm
        (not_cr_smul hb _ _)
        (lt_of_le_of_ne (hf.2 k hk) fun e => hkh (P.eq_of_pos_eq hb hf.1 hk e).symm) q.symm
      have := hf.pos_le q1
      rw [hmul] at this
      exact q2.not_ge this
  have hcs : IsSimplePair G s((corner (h • b) a).1, (corner (h • b) a).2) := by
    have := hf.unicorn.isSimplePair ha hb
    rwa [Sym2.eq_swap] at this
  refine hg.2 _ hkc ?_ ?_
  · rcases lt_trichotomy (P.pos a ((k * h⁻¹) • corner (h • b) a))
      (P.pos a (g • corner (h • b) a)) with h1 | h1 | h1
    · exact h1
    · have := P.eq_of_pos_eq hcs hkc hg.1 h1
      rw [← this, hmul] at hlt
      exact absurd hlt (lt_irrefl _)
    · have := pos_lt_of_pos_corner_lt ha hb hf hg.1 hkc h1
      rw [hmul] at this
      exact absurd hlt this.not_gt
  · rw [show g * (k * h⁻¹)⁻¹ = g * h * k⁻¹ by group]
    refine (P.pos_lt_transfer_of_eq ?_ hja hg.1.symm
      (fun hh => not_cr_smul_right ha _ hh.symm) hlt' ?_).2
    · have := (cr_smul_iff (g * h * k⁻¹)).2 hk.symm
      rwa [smul_smul, inv_mul_cancel_right] at this
    · rw [smul_corner, smul_smul]

/-- The path towards the arc next to `b` lies on the path towards `b`. -/
theorem OnPath.of_corner {x : C × C} (hx : P.OnPath a (corner (h • b) a) x)
    (hf : P.IsFirst a b h) (ha : IsSimplePair G s(a.1, a.2))
    (hb : IsSimplePair G s(b.1, b.2)) : P.OnPath a b x := by
  obtain ⟨g, e | e | ⟨k, hk, e⟩⟩ := hx
  · exact ⟨g, Or.inl e⟩
  · exact ⟨g, Or.inr (Or.inr ⟨h, hf.unicorn, e.trans Sym2.eq_swap⟩)⟩
  · refine ⟨g, Or.inr (Or.inr ⟨_, hf.unicorn_mul ha hb hk, e.trans ?_⟩)⟩
    simp [smul_smul]

end Placement

end FareySet
