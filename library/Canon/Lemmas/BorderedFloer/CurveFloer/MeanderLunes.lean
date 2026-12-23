/-
The complex of the lunes of a finite meander.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneMatrices
import Canon.Lemmas.BorderedFloer.CurveFloer.MeanderHomology
import Mathlib.Algebra.Ring.Parity

/-!
# The complex of the lunes of a finite meander

A finite meander walk whose two rays are under no arc of their sides has a matrix of lunes.  A
potential that grows along each step by its displacement, counted to the right above and to the
left below, grows along each lune at least by its width.  So the matrix squares to zero, and its
homology has dimension one for an odd number of crossings and is zero for an even number.

## Main definitions

* `BorderedFloer.CurveFloer.IsFiniteWalk`: finite meander walks with free rays.
* `BorderedFloer.CurveFloer.walkPotential`: the potential.

## Main results

* `BorderedFloer.CurveFloer.luneMatrix_mul_self`
* `BorderedFloer.CurveFloer.finrank_ker_luneMatrix`
-/

noncomputable section

open Matrix Module OrderDual

namespace BorderedFloer.CurveFloer

/-- A meander walk whose rays at the two ends lie under no step of their sides. -/
structure IsFiniteWalk (w : ℕ → ℝ) (m : ℕ) : Prop where
  /-- The walk is a meander walk. -/
  walk : IsMeanderWalk w 0 m
  /-- The first ray is free. -/
  first : ∀ a < m, Odd a → ¬ InGap w a (w 0)
  /-- The last ray is free. -/
  last : ∀ a < m, Even (a + m) → ¬ InGap w a (w m)

/-- A reflected finite walk is a finite walk. -/
theorem IsFiniteWalk.neg {w : ℕ → ℝ} {m : ℕ} (h : IsFiniteWalk w m) : IsFiniteWalk (-w) m :=
  ⟨h.walk.neg, fun a ha he hg => h.first a ha he (inGap_neg.1 hg),
    fun a ha he hg => h.last a ha he (inGap_neg.1 hg)⟩

/-- The signed displacement of the pair `i`, `j` seen from a side. -/
def displacement (w : ℕ → ℝ) (up : Bool) (i j : ℕ) : ℝ :=
  if up then w j - w i else w i - w j

/-- The potential of a walk. -/
def walkPotential (w : ℕ → ℝ) (s : Bool) : ℕ → ℝ
  | 0 => 0
  | k + 1 => walkPotential w s k + displacement w (sideAt s k) k (k + 1)

/-- Along a word a potential grows at least by the displacement. -/
theorem displacement_le_of_word {w φ : ℕ → ℝ} {s : Bool} {up b : Bool} {i j : ℕ}
    (h : IsLuneWord w up b i j) :
    (∀ k, i ≤ k → k < j → φ (k + 1) - φ k = displacement w (sideAt s k) k (k + 1)) →
      sideAt s i = up → displacement w up i j ≤ φ j - φ i := by
  induction h with
  | @peak up i _ =>
    intro hφ hs
    rw [hφ i le_rfl i.lt_succ_self, hs]
  | @side up i _ =>
    intro hφ hs
    rw [hφ i le_rfl i.lt_succ_self, hs]
  | @consPeak up i l j _ child hchild rest ihc ihr =>
    intro hφ hs
    obtain ⟨d, hd⟩ := child.exists_eq
    obtain ⟨e, he⟩ := rest.exists_eq
    have h1 := ihc (fun k hk hk' => hφ k (by omega) (by omega)) (by rw [sideAt_succ, hs])
    have h2 := ihr (fun k hk hk' => hφ k (by omega) hk')
      (by rw [← hs]; exact sideAt_eq_of_even_add (Nat.even_iff.2 (by omega)))
    have h3 := hφ i le_rfl (by omega)
    rw [hs] at h3
    cases up <;>
      simp only [displacement, Forward, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_true, if_false] at h1 h2 h3 hchild ⊢ <;> linarith
  | @consSide up b i l j _ child hchild rest ihc ihr =>
    intro hφ hs
    obtain ⟨d, hd⟩ := child.exists_eq
    obtain ⟨e, he⟩ := rest.exists_eq
    have h1 := ihc (fun k hk hk' => hφ k (by omega) (by omega)) (by rw [sideAt_succ, hs])
    have h2 := ihr (fun k hk hk' => hφ k (by omega) hk')
      (by rw [← hs]; exact sideAt_eq_of_even_add (Nat.even_iff.2 (by omega)))
    have h3 := hφ i le_rfl (by omega)
    rw [hs] at h3
    cases up <;>
      simp only [displacement, Forward, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_true, if_false] at h1 h2 h3 hchild ⊢ <;> linarith

/-- Along a lune a potential grows at least by the width. -/
theorem abs_le_of_isLune {w φ : ℕ → ℝ} {s : Bool} {i j : ℕ}
    (hφ : ∀ k, i ≤ k → k < j → φ (k + 1) - φ k = displacement w (sideAt s k) k (k + 1))
    (h : IsLune w (sideAt s i) i j) : |w j - w i| ≤ φ j - φ i := by
  have h1 := displacement_le_of_word h.1 hφ rfl
  have h2 := h.2
  cases hs : sideAt s i <;>
    simp only [hs, displacement, Forward, Bool.false_eq_true, if_true, if_false] at h1 h2
  · rwa [abs_of_neg (sub_neg.2 h2), neg_sub]
  · rwa [abs_of_pos (sub_pos.2 h2)]

/-- The reversed potential is one of the reversed walk. -/
theorem walkPotential_reverse (w : ℕ → ℝ) (s : Bool) {m k : ℕ} (hk : k < m) :
    walkPotential w s (m - (k + 1)) - walkPotential w s (m - k) =
      displacement (reverseWalk w m) (sideAt (sideAt s (m - 1)) k) k (k + 1) := by
  rw [sideAt_reverse s hk, show m - (k + 1) = m - 1 - k by omega,
    show m - k = (m - 1 - k) + 1 by omega]
  simp only [walkPotential, reverseWalk, displacement, show m - (k + 1) = m - 1 - k by omega,
    show m - k = (m - 1 - k) + 1 by omega]
  split_ifs <;> ring

variable {ι : Type*} [LinearOrder ι] {w : ℕ → ℝ} {s : Bool} {m : ℕ}
  {pt : Fin (m + 1) ≃ ι}

omit [LinearOrder ι] in
/-- Along an entry of the lunes the potential grows at least by the width. -/
theorem abs_le_of_luneMatrix {x y : ι} (h : luneMatrix w s pt x y ≠ 0) :
    |w (pointIndex pt y) - w (pointIndex pt x)| ≤
      walkPotential w s (pointIndex pt y) - walkPotential w s (pointIndex pt x) := by
  classical
  have hx := pointIndex_le pt x
  have hy := pointIndex_le pt y
  simp only [luneMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at h
  rcases h with ⟨-, h⟩ | ⟨hlt, h⟩
  · exact abs_le_of_isLune (fun k _ _ => by simp [walkPotential]) h
  · have := abs_le_of_isLune (φ := fun k => walkPotential w s (m - k))
      (fun k _ hk => walkPotential_reverse w s (by omega)) h
    simpa only [reverseWalk, show m - (m - pointIndex pt x) = pointIndex pt x by omega,
      show m - (m - pointIndex pt y) = pointIndex pt y by omega] using this

omit [LinearOrder ι] in
/-- A point with another foot above is an end of a step above. -/
theorem exists_step_of_partner {x : ι} (h : upperPartner s pt x ≠ x) :
    ∃ a < m, sideAt s a = true ∧
      ((pointIndex pt x = a ∧ pointIndex pt (upperPartner s pt x) = a + 1) ∨
        (pointIndex pt x = a + 1 ∧ pointIndex pt (upperPartner s pt x) = a)) := by
  have hne : pointIndex pt (upperPartner s pt x) ≠ pointIndex pt x :=
    fun e => h (pointIndex_injective pt e)
  rw [pointIndex_upperPartner] at hne ⊢
  have := pointIndex_le pt x
  split_ifs at hne ⊢ with h1 h2
  · exact ⟨_, h1.1, h1.2, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨pointIndex pt x - 1, by omega, h2.2, Or.inr ⟨by omega, rfl⟩⟩
  · exact absurd rfl hne

variable (hpt : ∀ x y, x < y ↔ w (pointIndex pt x) < w (pointIndex pt y))
include hpt

/-- The upper arcs form a noncrossing matching. -/
theorem exists_isMatching_upper [Fintype ι] (hw : IsFiniteWalk w m) :
    ∃ a b : Finset ι, IsMatching a b (Finset.univ.filter fun x => upperPartner s pt x = x)
        (arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ) ∧
      a ∪ b ∪ Finset.univ.filter (fun x => upperPartner s pt x = x) = Finset.univ := by
  refine exists_isMatching (upperPartner_upperPartner s pt) Finset.univ
    (fun _ _ => Finset.mem_univ _) fun x _ y _ hxy hyx => ?_
  obtain ⟨a, ha, hsa, hax⟩ := exists_step_of_partner (hxy.trans hyx).ne'
  set σ := upperPartner s pt
  have hgap : ∀ z, x < z ∧ z < σ x ↔ InGap w a (w (pointIndex pt z)) := fun z => by
    have hlt : w (pointIndex pt x) < w (pointIndex pt (σ x)) := (hpt _ _).1 (hxy.trans hyx)
    rw [hpt, hpt]
    rcases hax with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hlt ⊢ <;> simp only [InGap] <;>
      constructor
    · exact fun h => Or.inl h
    · exact fun h => h.resolve_right fun h' => by linarith [h'.1, h'.2]
    · exact fun h => Or.inr h
    · exact fun h => h.resolve_left fun h' => by linarith [h'.1, h'.2]
  have hy := (hgap y).1 ⟨hxy, hyx⟩
  by_cases hfix : σ y = y
  · exfalso
    have hidx : pointIndex pt (σ y) = pointIndex pt y := by rw [hfix]
    rw [pointIndex_upperPartner] at hidx
    have hle := pointIndex_le pt y
    set k := pointIndex pt y
    by_cases hk0 : k = 0
    · have h0 : sideAt s 0 = false := by
        by_contra h
        rw [if_pos ⟨by omega, by simpa [hk0] using h⟩] at hidx
        omega
      refine hw.first a ha ?_ (hk0 ▸ hy)
      by_contra hodd
      rw [Nat.not_odd_iff_even] at hodd
      rw [sideAt_eq_of_even_add (a := a) (b := 0) (by simpa using hodd), h0] at hsa
      exact Bool.false_ne_true hsa
    · have hk1 : sideAt s (k - 1) = false := by
        by_contra h
        split_ifs at hidx with h1 h2
        · omega
        · omega
        · exact h2 ⟨by omega, by simpa using h⟩
      have hsk : sideAt s k = true := by
        rw [sideAt_pred (by omega)] at hk1
        simpa using hk1
      have hkm : k = m := by
        by_contra h
        rw [if_pos ⟨by omega, hsk⟩] at hidx
        omega
      refine hw.last a ha ?_ (hkm ▸ hy)
      by_contra hodd
      have : sideAt s a = sideAt s (k + 1) :=
        sideAt_eq_of_even_add (Nat.even_iff.2 (by
          rw [Nat.not_even_iff] at hodd; omega))
      rw [sideAt_succ, hsk, hsa] at this
      simp at this
  obtain ⟨b, hb, hsb, hby⟩ := exists_step_of_partner hfix
  refine ⟨hfix, (hgap (σ y)).2 ?_⟩
  have hab : a ≠ b := by
    rintro rfl
    rcases hby with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hy
    · exact not_inGap_left w a hy
    · exact not_inGap_right w a hy
  have heven : Even (a + b) := by
    by_contra h
    have : sideAt s a = sideAt s (b + 1) :=
      sideAt_eq_of_even_add (Nat.even_iff.2 (by rw [Nat.not_even_iff] at h; omega))
    rw [sideAt_succ, hsa, hsb] at this
    simp at this
  have h := hw.walk.noncrossing a b (Nat.zero_le _) ha (Nat.zero_le _) hb hab heven
  rcases hby with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2]; exact h.1 (e1 ▸ hy)
  · rw [e2]; exact h.2 (e1 ▸ hy)

omit hpt

omit [LinearOrder ι] in
/-- The lunes of the reflected walk are those of the walk. -/
theorem luneMatrix_neg :
    luneMatrix (-w) (!s) (pt.trans toDual) = dualMatrix (luneMatrix w s pt) := by
  classical
  ext x y
  simp only [luneMatrix, dualMatrix, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  have hs : ∀ c a, sideAt (!c) a = !sideAt c a := fun c a => by
    by_cases h : Even a <;> simp [sideAt, h]
  have hneg : ∀ {v : ℕ → ℝ} {b : Bool} {i j : ℕ}, IsLune (-v) (!b) i j ↔ IsLune v b i j :=
    fun {v b i j} => ⟨fun h => by simpa using h.neg, IsLune.neg⟩
  simp only [luneRel, hs, show reverseWalk (-w) m = -(reverseWalk w m) from rfl, hneg]
  rfl

omit [LinearOrder ι] in
/-- No lune joins a point to itself. -/
theorem luneMatrix_self (x : ι) : luneMatrix w s pt x x = 0 := by
  simp [luneMatrix, luneRel]

omit [LinearOrder ι] in
/-- Along an arc above, the potential changes by the displacement. -/
theorem potential_of_arc {x y : ι} (hy : upperPartner s pt x = y) (hne : x ≠ y) :
    walkPotential w s (pointIndex pt y) - walkPotential w s (pointIndex pt x) =
      w (pointIndex pt y) - w (pointIndex pt x) := by
  obtain ⟨a, -, hsa, hax⟩ := exists_step_of_partner (x := x) (by rw [hy]; exact hne.symm)
  rw [hy] at hax
  rcases hax with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
    simp [walkPotential, displacement, hsa]

include hpt

/-- The matrix of the lunes of a finite meander squares to zero. -/
theorem luneMatrix_mul_self [Fintype ι] (hw : IsFiniteWalk w m) :
    luneMatrix w s pt * luneMatrix w s pt = 0 := by
  obtain ⟨a, b, hR, hs⟩ := exists_isMatching_upper (s := s) hpt hw
  have hpt' : ∀ x y : ιᵒᵈ, x < y ↔
      (-w) (pointIndex (pt.trans toDual) x) < (-w) (pointIndex (pt.trans toDual) y) := fun x y => by
    rw [Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff]
    exact hpt _ _
  obtain ⟨a', b', hR', hs'⟩ := exists_isMatching_upper (s := !s) hpt' hw.neg
  have hD := upperPart_luneMatrix (s := s) hpt hR.isLower_transpose hw.walk
  have hD' := upperPart_luneMatrix (s := !s) hpt' hR'.isLower_transpose hw.walk.neg
  rw [luneMatrix_neg] at hD'
  refine mul_self_eq_zero_of_matchings hR hs hR' hs' luneMatrix_self hD hD'
    (v := fun x => w (pointIndex pt x)) (φ := fun x => walkPotential w s (pointIndex pt x))
    (fun x y h => (hpt x y).1 h) (fun x y h => abs_le_of_luneMatrix h) (fun x y h => ?_)
    fun x y h => ?_
  · simp only [arcMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    exact potential_of_arc h.2.2.symm fun e => h.2.1.ne (e.trans h.2.2)
  · simp only [arcMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    obtain ⟨c, -, hsc, hax⟩ := exists_step_of_partner (x := x) h.2.1.ne'
    rw [← h.2.2] at hax
    have hsc' : sideAt s c = false := by
      by_cases he : Even c <;> simpa [sideAt, he] using hsc
    change walkPotential w s (pointIndex (pt.trans toDual) y) -
        walkPotential w s (pointIndex (pt.trans toDual) x) =
      w (pointIndex (pt.trans toDual) x) - w (pointIndex (pt.trans toDual) y)
    rcases hax with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
      simp [walkPotential, displacement, hsc']

omit hpt [LinearOrder ι] in
/-- The points without an arc above are the ends whose ray is above. -/
theorem card_unmatched [Fintype ι] [DecidableEq ι] :
    (Finset.univ.filter fun x => upperPartner s pt x = x).card =
      if m = 0 then 1 else
        (if sideAt s 0 = true then 0 else 1) + if sideAt s (m - 1) = true then 0 else 1 := by
  have hiff : ∀ x, upperPartner s pt x = x ↔ ¬ (pointIndex pt x < m ∧
      sideAt s (pointIndex pt x) = true) ∧
        ¬ (0 < pointIndex pt x ∧ sideAt s (pointIndex pt x - 1) = true) := fun x => by
    rw [← (pointIndex_injective pt).eq_iff, pointIndex_upperPartner]
    split_ifs with h1 h2
    · exact ⟨fun h => by omega, fun h => absurd h1 h.1⟩
    · exact ⟨fun h => by omega, fun h => absurd h2 h.2⟩
    · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, Finset.filter_true_of_mem (fun x _ => (hiff x).2 (by
      have := pointIndex_le pt x; omega)), Finset.card_univ, ← Fintype.card_congr pt]
    simp
  obtain ⟨p, hp⟩ := exists_pointIndex pt (k := 0) (Nat.zero_le m)
  obtain ⟨q, hq⟩ := exists_pointIndex pt (k := m) le_rfl
  have hpq : p ≠ q := fun e => hm (by rw [← hq, ← e, hp])
  have hset : (Finset.univ.filter fun x => upperPartner s pt x = x) =
      (if sideAt s 0 = true then ∅ else {p}) ∪ if sideAt s (m - 1) = true then ∅ else {q} := by
    ext x
    have hx := pointIndex_le pt x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_union]
    have hxp : x = p ↔ pointIndex pt x = 0 :=
      ⟨fun e => by rw [e, hp], fun e => pointIndex_injective pt (e.trans hp.symm)⟩
    have hxq : x = q ↔ pointIndex pt x = m :=
      ⟨fun e => by rw [e, hq], fun e => pointIndex_injective pt (e.trans hq.symm)⟩
    constructor
    · intro h
      by_cases h0 : pointIndex pt x = 0
      · left
        rw [if_neg fun e => h.1 ⟨by omega, h0.symm ▸ e⟩]
        simpa using hxp.2 h0
      · have hpre : sideAt s (pointIndex pt x - 1) = false := by
          by_contra e; exact h.2 ⟨by omega, by simpa using e⟩
        have hcur : sideAt s (pointIndex pt x) = true := by
          rw [sideAt_pred (by omega)] at hpre; simpa using hpre
        have hxm : pointIndex pt x = m := by
          by_contra e; exact h.1 ⟨by omega, hcur⟩
        right
        rw [if_neg (by rw [← hxm, hpre]; simp)]
        simpa using hxq.2 hxm
    · rintro (h | h) <;> split_ifs at h with e <;>
        simp only [Finset.notMem_empty, Finset.mem_singleton] at h
      · rw [hxp] at h
        exact ⟨fun h' => e (h ▸ h'.2), fun h' => by omega⟩
      · rw [hxq] at h
        exact ⟨fun h' => by omega, fun h' => e (h ▸ h'.2)⟩
  rw [hset, if_neg hm]
  split_ifs <;> simp [hpq]

/-- The homology of the lunes of a finite meander: a line for an odd number of crossings and zero
for an even number. -/
theorem finrank_ker_luneMatrix [Fintype ι] (hw : IsFiniteWalk w m) :
    finrank (ZMod 2) (LinearMap.ker (luneMatrix w s pt).vecMulLinear) =
      finrank (ZMod 2) (LinearMap.range (luneMatrix w s pt).vecMulLinear) + (m + 1) % 2 := by
  classical
  have hsq := luneMatrix_mul_self (s := s) hpt hw
  have hcard := card_unmatched (s := s) (pt := pt)
  by_cases hgood : m = 0 ∨ Even m ∨ sideAt s 0 = true
  · obtain ⟨a, b, hR, hs⟩ := exists_isMatching_upper (s := s) hpt hw
    have hc : (Finset.univ.filter fun x => upperPartner s pt x = x).card = (m + 1) % 2 := by
      rw [hcard]
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      rw [if_neg h.ne']
      rcases Nat.even_or_odd m with he | ho
      · have : sideAt s (m - 1) = !sideAt s 0 := by
          rw [← sideAt_succ]
          exact sideAt_eq_of_even_add (Nat.even_iff.2 (by rw [Nat.even_iff] at he; omega))
        rw [this]
        cases sideAt s 0 <;> simp [Nat.even_iff.1 he, Nat.add_mod]
      · have h0 : sideAt s 0 = true := by
          rcases hgood with h' | h' | h'
          · omega
          · exact absurd ho (Nat.not_odd_iff_even.2 h')
          · exact h'
        have : sideAt s (m - 1) = sideAt s 0 :=
          sideAt_eq_of_even_add (Nat.even_iff.2 (by rw [Nat.odd_iff] at ho; omega))
        simp [this, h0, Nat.odd_iff.1 ho, Nat.add_mod]
    rw [← hc]
    exact finrank_ker_eq_of_matching hR hs (by rw [hc]; omega) luneMatrix_self
      (upperPart_luneMatrix hpt hR.isLower_transpose hw.walk) hsq
  · simp only [not_or, Nat.not_even_iff_odd, Bool.not_eq_true] at hgood
    obtain ⟨hm, ho, h0⟩ := hgood
    have hpt' : ∀ x y : ιᵒᵈ, x < y ↔
        (-w) (pointIndex (pt.trans toDual) x) < (-w) (pointIndex (pt.trans toDual) y) :=
      fun x y => by
        rw [Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff]
        exact hpt _ _
    obtain ⟨a, b, hR, hs⟩ := exists_isMatching_upper (s := !s) hpt' hw.neg
    have hc : (Finset.univ.filter fun x => upperPartner (!s) (pt.trans toDual) x = x).card = 0 := by
      rw [card_unmatched (s := !s) (pt := pt.trans toDual), if_neg hm]
      have : sideAt (!s) (m - 1) = sideAt (!s) 0 :=
        sideAt_eq_of_even_add (Nat.even_iff.2 (by rw [Nat.odd_iff] at ho; omega))
      have h1 : sideAt (!s) 0 = true := by simpa [sideAt] using h0
      simp [this, h1]
    have h := finrank_ker_eq_of_matching hR hs (by omega)
      (D := dualMatrix (luneMatrix w s pt)) (fun x => luneMatrix_self (pt := pt) (ofDual x))
      (luneMatrix_neg (w := w) (s := s) (pt := pt) ▸ upperPart_luneMatrix hpt' hR.isLower_transpose
        hw.walk.neg)
      (by rw [← dualMatrix_mul, hsq]; rfl)
    rw [hc] at h
    rw [show (m + 1) % 2 = 0 by rw [Nat.odd_iff] at ho; omega]
    exact h

end BorderedFloer.CurveFloer

end
