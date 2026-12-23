/-
Cobordisms with at most one component that is not a disk are linearly independent.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Values

/-!
# The component of a marked circle

Let `O` and `O'` be smoothings and mark one of the circles of the closed curve made of `O`, `O'` and
the vertical lines.  The cobordisms from `O` to `O'` in which the marked circle and some others
bound one component, every other circle bounds a disk and there is nothing else, are linearly
independent in `BarNatan.Cob3l k`.

## Main definitions and results

* `BarNatan.BoundaryCircle O O'`: the circles of the boundary curve.
* `BarNatan.Cobordism.gather s n`: the circles in `s` bound one component of genus `n`, every other
  circle bounds a disk.
* `BarNatan.linearIndependent_gather`: these cobordisms are linearly independent.
-/

open CategoryTheory Finset Polynomial Published3

namespace BarNatan

open ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {O O' : Smoothing k}

/-- The circles of the closed curve made of `O`, `O'` and the vertical lines. -/
abbrev BoundaryCircle (O O' : Smoothing k) : Type := Quotient (circleSetoid O O')

/-- It is decidable whether two ports lie on one circle. -/
instance instDecidableRelCircleSetoid : DecidableRel (circleSetoid O O').r :=
  O.instDecidableRelOnCircle O'

/-- It is decidable whether two circles are equal. -/
instance BoundaryCircle.instDecidableEq : DecidableEq (BoundaryCircle O O') :=
  @Quotient.decidableEq _ (circleSetoid O O') (instDecidableRelCircleSetoid (O := O) (O' := O'))

/-- The circles are finite in number. -/
instance BoundaryCircle.instFintype : Fintype (BoundaryCircle O O') :=
  @Quotient.fintype _ _ (circleSetoid O O') (instDecidableRelCircleSetoid (O := O) (O' := O'))

namespace Cobordism

/-- The circle through a port. -/
def circleOf (x : Port O O') : BoundaryCircle O O' := Quotient.mk _ x

/-- The two ends of an arc of the bottom lie on one circle. -/
theorem circleOf_pair (i : Fin k) :
    circleOf (Sum.inl (O.pair i) : Port O O') = circleOf (Sum.inl i) :=
  (Quotient.sound (O.sameCircle_pair O' i)).symm

/-- The two ends of an arc of the top lie on one circle. -/
theorem circleOf_pair' (i : Fin k) :
    circleOf (Sum.inl (O'.pair i) : Port O O') = circleOf (Sum.inl i) :=
  (Quotient.sound (O.sameCircle_pair' O' i)).symm

/-- Ports on one circle lie on one component. -/
theorem rel_of_circleOf_eq (C : Cobordism O O') {x y : Port O O'} (h : circleOf x = circleOf y) :
    C.rel.r x y :=
  (DottedCobordism.ofCobordism C).rel_of_onCircle (Quotient.exact h)

/-- The component of `gather s n` through a port: one for all circles in `s`, another one for each
of the other circles. -/
def gatherLabel (s : Finset (BoundaryCircle O O')) (x : Port O O') :
    Option (BoundaryCircle O O') :=
  if circleOf x ∈ s then none else some (circleOf x)

/-- The cobordism in which the circles in `s` bound one component of genus `n`, and every other
circle bounds a disk. -/
def gather (s : Finset (BoundaryCircle O O')) (n : ℕ) : Cobordism O O' where
  rel := Setoid.ker (gatherLabel s)
  decRel := fun x y => inferInstanceAs (Decidable (gatherLabel s x = gatherLabel s y))
  rel_pair := fun i => by
    change gatherLabel s _ = gatherLabel s _
    rw [gatherLabel, gatherLabel, circleOf_pair]
  rel_pair' := fun i => by
    change gatherLabel s _ = gatherLabel s _
    rw [gatherLabel, gatherLabel, circleOf_pair']
  genus := fun x => (gatherLabel s x).elim n fun _ => 0
  genus_congr := fun x y h => congrArg (fun c => Option.elim c n fun _ => 0) h
  closed := 0

/-- The label of one of the circles that are not gathered. -/
theorem gatherLabel_eq_some {s : Finset (BoundaryCircle O O')} {x : Port O O'}
    {c : BoundaryCircle O O'} : gatherLabel s x = some c ↔ circleOf x = c ∧ c ∉ s := by
  unfold gatherLabel
  split_ifs with h
  · simp only [false_iff, not_and, not_not]
    rintro rfl
    exact h
  · simp only [Option.some.injEq]
    exact ⟨fun h' => ⟨h', h' ▸ h⟩, fun h' => h'.1⟩

/-- The label of the gathered circles. -/
theorem gatherLabel_eq_none {s : Finset (BoundaryCircle O O')} {x : Port O O'} :
    gatherLabel s x = none ↔ circleOf x ∈ s := by
  unfold gatherLabel
  split_ifs with h <;> simp [h]

/-- The components of `gather s n`. -/
theorem gather_rel (s : Finset (BoundaryCircle O O')) (n : ℕ) (x y : Port O O') :
    (gather s n).rel.r x y ↔ circleOf x = circleOf y ∨ circleOf x ∈ s ∧ circleOf y ∈ s := by
  change gatherLabel s x = gatherLabel s y ↔ _
  by_cases hx : circleOf x ∈ s
  · rw [gatherLabel_eq_none.2 hx, eq_comm, gatherLabel_eq_none]
    exact ⟨fun h => Or.inr ⟨hx, h⟩, fun h => h.elim (fun h => h ▸ hx) And.right⟩
  · rw [gatherLabel_eq_some.2 ⟨rfl, hx⟩, eq_comm, gatherLabel_eq_some]
    exact ⟨fun h => Or.inl h.1.symm, fun h => ⟨(h.resolve_right fun h => hx h.1).symm, hx⟩⟩

/-- The component of the gathered circles. -/
theorem gather_rel_of_mem {s : Finset (BoundaryCircle O O')} {n : ℕ} {m x : Port O O'}
    (hm : circleOf m ∈ s) : (gather s n).rel.r m x ↔ circleOf x ∈ s := by
  rw [gather_rel]
  exact ⟨fun h => h.elim (fun h => h ▸ hm) And.right, fun h => Or.inr ⟨hm, h⟩⟩

/-- The genera of `gather s n`. -/
theorem gather_genus (s : Finset (BoundaryCircle O O')) (n : ℕ) (x : Port O O') :
    (gather s n).genus x = if circleOf x ∈ s then n else 0 := by
  change (gatherLabel s x).elim n (fun _ => 0) = _
  split_ifs with hx
  · rw [gatherLabel_eq_none.2 hx]
    rfl
  · rw [gatherLabel_eq_some.2 ⟨rfl, hx⟩]
    rfl

/-- One port on each circle that is not in `t`. -/
noncomputable def outside (t : Finset (BoundaryCircle O O')) : Finset (Port O O') :=
  univ.filter fun x => circleOf x ∉ t ∧ (circleOf x).out = x

/-- The value of a cobordism in which the circle `m` and those in `s` bound one component, when the
circles in `t` are closed by disks without dots and the others by disks with a dot. -/
theorem closeValue_gather {m : BoundaryCircle O O'} {s t : Finset (BoundaryCircle O O')}
    (hs : m ∉ s) (ht : m ∉ t) (n : ℕ) :
    closeValue (outside t) (gather (insert m s) n) =
      if t ⊆ s then (X : ℤ[X]) ^ (n + #(s \ t)) else 0 := by
  have hout : ∀ c : BoundaryCircle O O', circleOf c.out = c := Quotient.out_eq
  have hsub : t ⊆ s ↔ t ⊆ insert m s := (subset_insert_iff_of_notMem ht).symm
  have hcard : #(insert m s \ t) = #(s \ t) + 1 := by
    rw [insert_sdiff_of_notMem s ht, card_insert_of_notMem fun h => hs (mem_sdiff.1 h).1]
  have hm : m ∈ insert m s := mem_insert_self m s
  rw [if_congr hsub rfl rfl]
  generalize insert m s = s' at hcard hm
  rw [closeValue_eq_prod (outside t) (gather s' n) (gatherLabel s') (fun c => c.elim n fun _ => 0)
    (fun _ _ => Iff.rfl) fun _ => rfl]
  have hone : ∀ c : BoundaryCircle O O', c ∉ s' →
      #{x ∈ outside t | gatherLabel s' x = some c} = if c ∈ t then 0 else 1 := by
    intro c hc
    split_ifs with hct
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => ?_)
      exact (mem_filter.1 hx).2.1 ((gatherLabel_eq_some.1 h).1 ▸ hct)
    · refine card_eq_one.2 ⟨c.out, ext fun x => ?_⟩
      rw [mem_filter, mem_singleton, gatherLabel_eq_some, outside, mem_filter]
      constructor
      · rintro ⟨⟨-, -, h⟩, rfl, -⟩
        exact h.symm
      · rintro rfl
        rw [hout]
        exact ⟨⟨mem_univ _, hct, rfl⟩, rfl, hc⟩
  have hmany : #{x ∈ outside t | gatherLabel s' x = none} = #(s \ t) + 1 := by
    rw [← hcard]
    refine card_bij' (fun x _ => circleOf x) (fun c _ => c.out) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter, outside, mem_filter, gatherLabel_eq_none] at hx
      exact mem_sdiff.2 ⟨hx.2, hx.1.2.1⟩
    · intro c hc
      rw [mem_filter, outside, mem_filter, gatherLabel_eq_none, hout]
      exact ⟨⟨mem_univ _, (mem_sdiff.1 hc).2, rfl⟩, (mem_sdiff.1 hc).1⟩
    · intro x hx
      exact (mem_filter.1 (mem_filter.1 hx).1).2.2
    · exact fun c _ => hout c
  have hmem : none ∈ univ.image (gatherLabel s') :=
    mem_image.2 ⟨m.out, mem_univ _, gatherLabel_eq_none.2 ((hout m).symm ▸ hm)⟩
  have hcl : (gather s' n).closed = 0 := rfl
  rw [hcl, Multiset.map_zero, Multiset.prod_zero, mul_one, ← mul_prod_erase _ _ hmem, hmany]
  change componentValue X 0 n _ 0 * _ = _
  rw [componentValue_succ]
  split_ifs with h
  · refine (congrArg (_ * ·) (prod_eq_one fun c hc => ?_)).trans (mul_one _)
    obtain ⟨hc0, hc⟩ := mem_erase.1 hc
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hc0
    have hcs := (gatherLabel_eq_some.1 hc).2
    rw [hc, hone c hcs, if_neg fun h' => hcs (h h')]
    exact componentValue_zero_one_zero _ _
  · obtain ⟨c, hct, hcs⟩ := not_subset.1 h
    refine mul_eq_zero_of_right _ (prod_eq_zero (i := some c) (mem_erase.2 ⟨by simp,
      mem_image.2 ⟨c.out, mem_univ _, gatherLabel_eq_some.2 ⟨hout c, hcs⟩⟩⟩) ?_)
    rw [hone c hcs, if_pos hct]
    exact componentValue_zero_zero_zero _ _

end Cobordism

/-- A criterion for the linear independence of morphisms that are numbered by a set of circles
without `m` and a number, by their values. -/
theorem linearIndependent_of_closeValue (m : BoundaryCircle O O')
    (v : Finset (BoundaryCircle O O') → ℕ → (Cob3l.of O ⟶ Cob3l.of O'))
    (hv : ∀ φ : Finset (BoundaryCircle O O') → (Cob3l.of O ⟶ Cob3l.of O') →+ ℤ[X],
      (∀ t C, φ t (Cob3l.homMk C) = closeValue (Cobordism.outside t) C) →
      ∀ s t n, m ∉ s → m ∉ t → t ⊆ s ∧ s ≠ t ∨ φ t (v s n) = if s = t then X ^ n else 0) :
    LinearIndependent ℤ fun p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ =>
      v p.1.1 p.2 := by
  choose φ hφ using fun t : Finset (BoundaryCircle O O') =>
    (respectsFourTube_closeValue (O := O) (O' := O') (Cobordism.outside t)).exists_addMonoidHom
  refine linearIndependent_iff'.2 fun P g h => ?_
  suffices H : ∀ (c : ℕ) (p), p ∈ P → #(p.1.1ᶜ) = c → g p = 0 from fun p hp => H _ p hp rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro p hp hc
    have key : ∀ q : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ, q ∈ P →
        (φ p.1.1 (g q • v q.1.1 q.2)).coeff p.2 = if q = p then g q else 0 := by
      intro q hq
      rcases hv φ hφ q.1.1 p.1.1 q.2 q.1.2 p.1.2 with ⟨h1, h2⟩ | h1
      · rw [ih _ (hc ▸ card_lt_card (compl_ssubset_compl.2 (ssubset_of_subset_of_ne h1 h2.symm)))
          q hq rfl, zero_smul, map_zero, coeff_zero, ite_self]
      · rw [map_zsmul, h1, coeff_smul]
        by_cases h2 : q.1.1 = p.1.1
        · rw [if_pos h2, coeff_X_pow]
          by_cases h3 : p.2 = q.2
          · rw [if_pos h3, if_pos (Prod.ext (Subtype.ext h2) h3.symm), smul_eq_mul, mul_one]
          · rw [if_neg h3, if_neg fun h => h3 (congrArg Prod.snd h).symm, smul_zero]
        · rw [if_neg h2, coeff_zero, smul_zero, if_neg fun h => h2 (congrArg (fun r => r.1.1) h)]
    have h1 := congrArg (fun x => (φ p.1.1 x).coeff p.2) h
    simpa only [map_sum, map_zero, finsetSum_coeff, coeff_zero, sum_congr rfl key, sum_ite_eq',
      if_pos hp] using h1

/-- **The cobordisms in which a marked circle and some others bound one component, every other
circle bounding a disk, are linearly independent.** -/
theorem linearIndependent_gather (m : BoundaryCircle O O') :
    LinearIndependent ℤ fun p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ =>
      Cob3l.homMk (Cobordism.gather (insert m p.1.1) p.2) := by
  refine linearIndependent_of_closeValue m
    (fun s n => Cob3l.homMk (Cobordism.gather (insert m s) n)) fun φ hφ s t n hs ht => ?_
  rw [hφ, Cobordism.closeValue_gather hs ht]
  by_cases hst : s = t
  · rw [if_pos hst, hst, if_pos subset_rfl, sdiff_self]
    exact Or.inr (congrArg _ (add_zero n))
  · by_cases h : t ⊆ s
    · exact Or.inl ⟨h, hst⟩
    · exact Or.inr (by rw [if_neg h, if_neg hst])

end BarNatan
