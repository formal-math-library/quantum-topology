/-
Unicorn arcs of two arcs on a Farey set.
-/
import Canon.Lemmas.FareySet.ArcOrbit
import Canon.Lemmas.FareySet.Unicorn.Placement

/-!
# Unicorn arcs

Two arcs are given by oriented chords `a` and `b`; their first ends are the chosen ends of the
arcs. A translate `h • b` which crosses `a` is a unicorn lift when the two halves, of `a` up to
the crossing and of `h • b` up to the crossing, have no other intersection in the surface. The
arc of the pair `(a.1, (h • b).1)` is then the unicorn arc of Hensel, Przytycki and Webb.

* `FareySet.Placement.Unicorn`, `Unicorn.isSimplePair`, `Unicorn.symm`.
* `FareySet.Placement.exists_isFirst`, `IsFirst.not_cr`, `IsFirst.crossCount_lt`: the unicorn
  arc next to `b` misses `b` and crosses `a` less often than `b`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

omit [CircularOrder C] in
/-- The image of an unordered chord under a group element. -/
theorem map_smul_pair (g : G) (a : C × C) :
    Sym2.map (fun c => g • c) s(a.1, a.2) = s((g • a).1, (g • a).2) := rfl

/-- The corner chord of two oriented chords joins their first ends. -/
abbrev corner (a b : C × C) : C × C := (a.1, b.1)

omit [CircularOrder C] in
/-- The group commutes with corners. -/
theorem smul_corner (g : G) (a b : C × C) : g • corner a b = corner (g • a) (g • b) := rfl

/-- The number of translates of `b` which cross `a`. -/
noncomputable def crossCount (G : Type*) [Group G] [MulAction G C] (a b : C × C) : ℕ :=
  {g : G | Cr a (g • b)}.ncard

section Simple

variable [IsFareyAction G C] {a b : C × C}

/-- The group keeps crossings. -/
theorem cr_smul_iff (g : G) {s t : C × C} : Cr (g • s) (g • t) ↔ Cr s t := by
  have := crosses_map_smul_iff g (s := s(s.1, s.2)) (t := s(t.1, t.2))
  rwa [map_smul_pair, map_smul_pair] at this

/-- A group element moves across a crossing as its inverse. -/
theorem cr_smul_left_iff {g : G} {s t : C × C} : Cr (g • s) t ↔ Cr s (g⁻¹ • t) := by
  rw [← cr_smul_iff g (t := g⁻¹ • t), smul_inv_smul]

/-- The number of crossings is symmetric. -/
theorem crossCount_comm (a b : C × C) : crossCount G a b = crossCount G b a := by
  unfold crossCount
  rw [← Set.ncard_image_of_injective {g : G | Cr b (g • a)} inv_injective, Set.image_inv_eq_inv]
  congr 1
  ext g
  simp only [Set.mem_inv, Set.mem_ofPred_eq]
  rw [← cr_smul_left_iff]
  exact crosses_comm

variable (ha : IsSimplePair G s(a.1, a.2))
include ha

omit [IsFareyAction G C] in
/-- The ends of a simple chord differ. -/
theorem ne_of_simple : a.1 ≠ a.2 := by simpa using ha.1

/-- Translates of a simple chord do not cross. -/
theorem not_cr_smul (g k : G) : ¬ Cr (g • a) (k • a) := by
  rw [cr_smul_left_iff, smul_smul]
  have := ha.2 (g⁻¹ * k)
  rwa [map_smul_pair] at this

/-- A simple chord crosses none of its translates. -/
theorem not_cr_smul_right (k : G) : ¬ Cr a (k • a) := by
  simpa using not_cr_smul ha 1 k

/-- A translate with the same ends is the translate by the same element. -/
theorem eq_of_samePair {g k : G} (h : SamePair (g • a) (k • a)) : g = k := by
  unfold SamePair at h
  rw [← map_smul_pair, ← map_smul_pair] at h
  have := congrArg (Sym2.map (fun c => k⁻¹ • c)) h
  rw [map_smul_map_smul, map_smul_map_smul, inv_mul_cancel] at this
  exact inv_mul_eq_one.1 (eq_one_of_map_smul_eq ha.1 (this.trans (by simp))) |>.symm

/-- Only the identity carries a simple chord to itself. -/
theorem eq_one_of_samePair {g : G} (h : SamePair a (g • a)) : g = 1 :=
  (eq_of_samePair ha (g := (1 : G)) (k := g) (by simpa using h)).symm

end Simple

namespace Placement

variable (P : Placement G C)

/-- The translate `h • b` gives a unicorn arc of the chords `a` and `b`. -/
def Unicorn (a b : C × C) (h : G) : Prop :=
  Cr a (h • b) ∧ ∀ k : G, Cr a (k • b) → P.pos a (k • b) < P.pos a (h • b) →
    ¬ P.pos (h • b) ((h * k⁻¹) • a) < P.pos (h • b) a

/-- Among the translates of `b` which cross `a`, the translate by `h` does so first. -/
def IsFirst (a b : C × C) (h : G) : Prop :=
  Cr a (h • b) ∧ ∀ k : G, Cr a (k • b) → P.pos a (h • b) ≤ P.pos a (k • b)

/-- A first crossing is a unicorn lift. -/
theorem IsFirst.unicorn {a b : C × C} {h : G} (hf : P.IsFirst a b h) : P.Unicorn a b h :=
  ⟨hf.1, fun k hk hlt _ => (hf.2 k hk).not_gt hlt⟩

/-- When there are finitely many crossings, one is first. -/
theorem exists_isFirst {a b : C × C} (hfin : {g : G | Cr a (g • b)}.Finite)
    (hne : ∃ g : G, Cr a (g • b)) : ∃ h, P.IsFirst a b h := by
  obtain ⟨g, hg⟩ := hne
  obtain ⟨h, hh, hmin⟩ := hfin.exists_minimalFor (fun k => P.pos a (k • b)) _ ⟨g, hg⟩
  exact ⟨h, hh, fun k hk => le_of_not_gt fun hlt => (hmin hk hlt.le).not_gt hlt⟩

/-- A chord linked with the ends of a broken path meets one of its halves. -/
theorem cr_of_cr_corner {p q t : C × C} (hpq : Cr p q) (h : Cr (corner p q) t) :
    (Cr p t ∧ P.pos p t ≤ P.pos p q) ∨ (Cr q t ∧ P.pos q t ≤ P.pos q p) := by
  have hop := P.cr_iff.1 h.symm
  -- the side of the corner point is opposite to, or none of, the side of one of the two ends
  have key : ∀ {p q : C × C}, Cr p q → P.det t.1 t.2 p.1 ≠ 0 →
      P.side t (P.meet p q) * P.det t.1 t.2 p.1 ≤ 0 →
      Cr p t ∧ P.pos p t ≤ P.pos p q := by
    intro p q hpq h0 hle
    have hA := abs_pos.2 (P.det_right_ne_zero hpq.symm)
    have hB := abs_pos.2 (P.det_left_ne_zero hpq.symm)
    have hpt : Cr p t := by
      refine (P.cr_iff.2 ?_).symm
      rw [side_meet] at hle
      have := mul_pos hA (mul_self_pos.2 h0)
      refine neg_of_mul_neg_right (a := |P.det q.1 q.2 p.1|) ?_ hB.le
      linarith
    refine ⟨hpt, le_of_not_gt fun hlt => ?_⟩
    have := (P.side_meet_pos_iff hpq hpt).2 hlt
    linarith
  rcases le_or_gt (P.side t (P.meet p q) * P.det t.1 t.2 p.1) 0 with hle | hgt
  · exact Or.inl (key hpq (left_ne_zero_of_mul hop.ne) hle)
  · rw [P.meet_comm hpq] at hgt
    refine Or.inr (key hpq.symm (right_ne_zero_of_mul hop.ne) ?_)
    rcases mul_neg_iff.1 hop with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact (mul_neg_of_pos_of_neg ((mul_pos_iff_of_pos_right k1).1 hgt) k2).le
    · exact (mul_neg_of_neg_of_pos (neg_of_mul_pos_left hgt k1.le) k2).le

variable [IsFareyAction G C] {P} {a b : C × C} {h : G}

/-- Exchanging the two arcs. -/
theorem Unicorn.symm (hu : P.Unicorn a b h) : P.Unicorn b a h⁻¹ := by
  refine ⟨cr_smul_left_iff.1 hu.1.symm, fun k hk hlt => ?_⟩
  intro hlt'
  refine hu.2 k⁻¹ (cr_smul_left_iff.1 hk.symm) ?_ ?_
  · have := (P.pos_lt_pos_smul_iff h).2 hlt'
    simpa [smul_smul, mul_assoc] using this
  · have := (P.pos_lt_pos_smul_iff h).2 hlt
    simpa [smul_smul] using this

/-- The crossings of a chord with translates of a simple chord are at different places. -/
theorem eq_of_pos_eq (P : Placement G C) (hb : IsSimplePair G s(b.1, b.2)) {k : G} (hh : Cr a (h • b))
    (hk : Cr a (k • b)) (e : P.pos a (h • b) = P.pos a (k • b)) : h = k :=
  (P.concurrent hh hk e).elim (eq_of_samePair hb) fun hc => absurd hc.1 (not_cr_smul hb h k)

/-- The halves of a unicorn lift have no intersection with their translates. -/
theorem Unicorn.not_hit (hu : P.Unicorn a b h) (ha : IsSimplePair G s(a.1, a.2))
    (hb : IsSimplePair G s(b.1, b.2)) {g : G} (hg : g ≠ 1) :
    ¬ P.Hit (h • b) a (g • a) ((g * h) • b) := by
  rintro (e | ⟨hc, h1, h2⟩)
  · refine not_cr_smul_right ha g ?_
    show Crosses s(a.1, a.2) s((g • a).1, (g • a).2)
    rw [← (e : s((h • b).1, (h • b).2) = _)]
    exact hu.1
  · have h1' : P.pos (h • b) (g • a) < P.pos (h • b) a := by
      refine lt_of_le_of_ne h1 fun e => hg ?_
      have := P.eq_of_pos_eq ha (h := g) (k := 1) hc (by rw [one_smul]; exact hu.1.symm)
        (by simpa using e)
      exact this
    have h2' : P.pos (g • a) (h • b) < P.pos (g • a) ((g * h) • b) := by
      refine lt_of_le_of_ne h2 fun e => hg ?_
      have hgh : Cr (g • a) ((g * h) • b) := by
        rw [mul_smul]
        exact (cr_smul_iff g).2 hu.1
      simpa using P.eq_of_pos_eq hb hc.symm hgh e
    refine hu.2 (g⁻¹ * h) ?_ ?_ ?_
    · rw [mul_smul]
      exact cr_smul_left_iff.1 hc.symm
    · rw [← P.pos_lt_pos_smul_iff g]
      simpa [smul_smul] using h2'
    · simpa using h1'

/-- **Unicorn arcs are simple.** -/
theorem Unicorn.isSimplePair (hu : P.Unicorn a b h) (ha : IsSimplePair G s(a.1, a.2))
    (hb : IsSimplePair G s(b.1, b.2)) :
    IsSimplePair G s((corner a (h • b)).1, (corner a (h • b)).2) := by
  refine ⟨fun hd => ?_, fun g hc => ?_⟩
  · have e : a.1 = (h • b).1 := by simpa using hd
    exact not_crosses_of_mem (e ▸ Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hu.1
  · have hg : g ≠ 1 := by
      rintro rfl
      simp [not_crosses_self] at hc
    rw [map_smul_pair, smul_corner, smul_smul] at hc
    have hgh : Cr (g • a) ((g * h) • b) := by
      rw [mul_smul]
      exact (cr_smul_iff g).2 hu.1
    rcases P.exists_hit_of_crosses hu.1 hgh hc with k | k | k | k
    · rcases k with e | ⟨k, -⟩
      · exact hg (eq_one_of_samePair ha e)
      · exact not_cr_smul_right ha g k
    · exact hu.not_hit ha hb hg k
    · -- the same intersection, moved back by the element
      refine hu.not_hit ha hb (g := g⁻¹) (inv_ne_one.2 hg) ?_
      rcases k with e | ⟨k, k1, k2⟩
      · refine absurd ?_ (not_cr_smul ha g 1)
        show Crosses s((g • a).1, (g • a).2) s(((1 : G) • a).1, ((1 : G) • a).2)
        rw [one_smul, (e : s(a.1, a.2) = _)]
        exact hgh
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [← cr_smul_iff g]
          rw [smul_smul, smul_smul, mul_inv_cancel, one_smul]
          exact k.symm
        · rw [← P.pos_le_pos_smul_iff g]
          simpa [smul_smul] using k2
        · rw [← P.pos_le_pos_smul_iff g]
          simpa [smul_smul] using k1
    · rcases k with e | ⟨k, -⟩
      · exact hg (mul_eq_right.1 (eq_of_samePair hb e).symm)
      · exact not_cr_smul hb _ _ k

/-- The unicorn arc at the first crossing misses `b`. -/
theorem IsFirst.not_cr (hf : P.IsFirst a b h) (hb : IsSimplePair G s(b.1, b.2)) (k : G) :
    ¬ Cr (corner a (h • b)) (k • b) := by
  intro hc
  rcases P.cr_of_cr_corner hf.1 hc with ⟨hk, hle⟩ | ⟨hk, -⟩
  · have e := P.eq_of_pos_eq hb hf.1 hk (le_antisymm (hf.2 k hk) hle)
    subst e
    exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hc
  · exact not_cr_smul hb _ _ hk

/-- The unicorn arc at the first crossing crosses `a` less often than `b`. -/
theorem IsFirst.crossCount_lt (hf : P.IsFirst a b h) (ha : IsSimplePair G s(a.1, a.2))
    (hfin : {g : G | Cr a (g • b)}.Finite) :
    crossCount G a (corner a (h • b)) < crossCount G a b := by
  let S : Set G := {g | Cr a (g • corner a (h • b))}
  have hne : ∀ g ∈ S, g ≠ 1 := fun g hg e => by
    subst e
    exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (by simp) hg
  have hmap : ∀ g ∈ S, Cr a ((g * h) • b) := by
    intro g hg
    have hc : Cr (corner (g • a) (g • h • b)) a := (hg : Cr a _).symm
    rcases P.cr_of_cr_corner ((cr_smul_iff g).2 hf.1) hc with ⟨k, -⟩ | ⟨k, -⟩
    · exact absurd k.symm (not_cr_smul_right ha g)
    · rw [mul_smul]
      exact k.symm
  refine lt_of_le_of_lt ?_ (Set.ncard_sdiff_singleton_lt_of_mem (a := h) hf.1 hfin)
  refine Set.ncard_le_ncard_of_injOn (fun g => g * h) (fun g hg => ⟨hmap g hg, ?_⟩)
    (fun g _ g' _ e => mul_right_cancel e) hfin.sdiff
  simpa using hne g hg

end Placement

end FareySet
