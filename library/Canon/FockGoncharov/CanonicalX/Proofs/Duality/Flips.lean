import Canon.FockGoncharov.Flip
import Canon.FockGoncharov.Atlas
import Canon.Lemmas.FockGoncharov.Cycles
import Canon.Lemmas.FockGoncharov.HoleRescaling

/-!
# Flips of trivalent ribbon graphs along a list of edges

General lemmas on the vertices, face paths, holes and connectivity of a flipped graph, the
invariance of a sum over a face path, and for a sequence of flips the graph reached with the
bijection of the holes.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section Ribbon

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The three edge ends at a vertex are pairwise different. -/
theorem rot_rot_ne (d : E × Bool) : Γ.rot (Γ.rot d) ≠ d := fun h =>
  Γ.rot_ne d (by
    have h3 := Γ.rot_rot_rot d
    rw [h] at h3
    exact h3)

/-- The two ends of an edge are different. -/
theorem otherEnd_ne (d : E × Bool) : otherEnd d ≠ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [otherEnd]

/-- A path turns left at a vertex when it arrives along the edge end that comes next, in the
cyclic order, after the end along which it leaves. -/
theorem rot_left (d : E × Bool) : Γ.rot (Γ.left d) = otherEnd d := by
  simp [TrivalentRibbonGraph.left]

/-- A path turns right at a vertex when it leaves along the edge end that comes next after the
end along which it arrives. -/
theorem right_apply (d : E × Bool) : Γ.right d = Γ.rot (otherEnd d) :=
  rfl

/-- Every hole has an oriented edge on its boundary. -/
theorem hole_surjective : Function.Surjective Γ.hole :=
  Quotient.mk_surjective

end Ribbon

section Flip

/-- The product of three transpositions used in the flip is the cyclic permutation of four
different things. -/
theorem fourCycle_apply {D : Type*} [DecidableEq D] {p q r s : D} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) p = q ∧
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) q = r ∧
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) r = s ∧
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) s = p ∧
    ∀ x, x ≠ p → x ≠ q → x ≠ r → x ≠ s →
      (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) x = x := by
  have hqp := hpq.symm
  have hrp := hpr.symm
  have hsp := hps.symm
  have hrq := hqr.symm
  have hsq := hqs.symm
  have hsr := hrs.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Equiv.swap_apply_def, *]
  · simp [Equiv.swap_apply_def, *]
  · simp [Equiv.swap_apply_def, *]
  · simp [*]
  · intro x hxp hxq hxr hxs
    simp [Equiv.swap_apply_def, *]

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- A loop cannot be flipped: the flip at a loop is the graph itself. -/
theorem flip_of_isLoop (h : Γ.IsLoop k) : Γ.flip k = Γ :=
  if_pos h

omit [DecidableEq E] in
/-- The six edge ends at the two vertices of an edge that is not a loop are pairwise
different. -/
theorem ends_ne (h : ¬ Γ.IsLoop k) :
    (Γ.rot (k, false) ≠ Γ.rot (Γ.rot (k, false)) ∧ Γ.rot (k, false) ≠ Γ.rot (k, true) ∧
      Γ.rot (k, false) ≠ Γ.rot (Γ.rot (k, true)) ∧
      Γ.rot (Γ.rot (k, false)) ≠ Γ.rot (k, true) ∧
      Γ.rot (Γ.rot (k, false)) ≠ Γ.rot (Γ.rot (k, true)) ∧
      Γ.rot (k, true) ≠ Γ.rot (Γ.rot (k, true))) ∧
    ((k, false) ≠ Γ.rot (k, false) ∧ (k, false) ≠ Γ.rot (Γ.rot (k, false)) ∧
      (k, false) ≠ Γ.rot (k, true) ∧ (k, false) ≠ Γ.rot (Γ.rot (k, true))) ∧
    ((k, true) ≠ Γ.rot (k, false) ∧ (k, true) ≠ Γ.rot (Γ.rot (k, false)) ∧
      (k, true) ≠ Γ.rot (k, true) ∧ (k, true) ≠ Γ.rot (Γ.rot (k, true))) := by
  have hab : ((k, false) : E × Bool) ≠ (k, true) := by simp
  have h1 : Γ.rot (k, false) ≠ (k, true) := fun e => h (Or.inl e)
  have h2 : Γ.rot (k, true) ≠ (k, false) := fun e => h (Or.inr e)
  have h3 : Γ.rot (Γ.rot (k, false)) ≠ (k, true) := fun e => h2 (by rw [← e, Γ.rot_rot_rot])
  have h4 : Γ.rot (Γ.rot (k, true)) ≠ (k, false) := fun e => h1 (by rw [← e, Γ.rot_rot_rot])
  refine ⟨⟨(Γ.rot_ne _).symm, fun e => hab (Γ.rot.injective e),
    fun e => h2 (Γ.rot.injective e).symm,
    fun e => h1 (Γ.rot.injective e), fun e => hab (Γ.rot.injective (Γ.rot.injective e)),
    (Γ.rot_ne _).symm⟩, ⟨(Γ.rot_ne _).symm, (rot_rot_ne Γ _).symm, h2.symm, h4.symm⟩,
    ⟨h1.symm, h3.symm, (Γ.rot_ne _).symm, (rot_rot_ne Γ _).symm⟩⟩

/-- The vertices of the flipped graph. Let the ends at the two vertices of an edge `k` that is
not a loop be `(k, false), p, q` and `(k, true), r, s` counterclockwise. Then the flipped graph
has the vertices `(k, false), q, r` and `(k, true), s, p`. -/
theorem flip_rot (h : ¬ Γ.IsLoop k) :
    (Γ.flip k).rot (k, false) = Γ.rot (Γ.rot (k, false)) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot (k, false))) = Γ.rot (k, true) ∧
    (Γ.flip k).rot (Γ.rot (k, true)) = (k, false) ∧
    (Γ.flip k).rot (k, true) = Γ.rot (Γ.rot (k, true)) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot (k, true))) = Γ.rot (k, false) ∧
    (Γ.flip k).rot (Γ.rot (k, false)) = (k, true) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  have hflip : Γ.flip k = Γ.conj (Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true)))) := if_neg h
  rw [hflip]
  obtain ⟨gp, gq, gr, gs, gx⟩ := fourCycle_apply hpq hpr hps hqr hqs hrs
  have ga := gx _ hap haq har has
  have gb := gx _ hbp hbq hbr hbs
  generalize Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) = g at gp gq gr gs ga gb ⊢
  have hconj : ∀ x : E × Bool, (Γ.conj g).rot (g x) = g (Γ.rot x) := by
    intro x
    simp [TrivalentRibbonGraph.conj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hconj (k, false)
    rwa [ga, gp] at h
  · have h := hconj (Γ.rot (k, false))
    rwa [gp, gq] at h
  · have h := hconj (Γ.rot (Γ.rot (k, false)))
    rwa [gq, Γ.rot_rot_rot, ga] at h
  · have h := hconj (k, true)
    rwa [gb, gr] at h
  · have h := hconj (Γ.rot (k, true))
    rwa [gr, gs] at h
  · have h := hconj (Γ.rot (Γ.rot (k, true)))
    rwa [gs, Γ.rot_rot_rot, gb] at h

/-- All the other vertices of the flipped graph are those of the given graph. -/
theorem flip_rot_of_ne (d : E × Bool) (hda : d ≠ (k, false)) (hdb : d ≠ (k, true))
    (hdp : d ≠ Γ.rot (k, false)) (hdq : d ≠ Γ.rot (Γ.rot (k, false)))
    (hdr : d ≠ Γ.rot (k, true)) (hds : d ≠ Γ.rot (Γ.rot (k, true))) :
    (Γ.flip k).rot d = Γ.rot d := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h]
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k h
  have hflip : Γ.flip k = Γ.conj (Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true)))) := if_neg h
  rw [hflip]
  obtain ⟨-, -, -, -, gx⟩ := fourCycle_apply hpq hpr hps hqr hqs hrs
  have gd := gx d hdp hdq hdr hds
  have grd := gx (Γ.rot d) (fun e => hda (Γ.rot.injective e)) (fun e => hdp (Γ.rot.injective e))
    (fun e => hdb (Γ.rot.injective e)) (fun e => hdr (Γ.rot.injective e))
  generalize Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) = g at gd grd ⊢
  have hconj : (Γ.conj g).rot (g d) = g (Γ.rot d) := by
    simp [TrivalentRibbonGraph.conj]
  rwa [gd, grd] at hconj

omit [DecidableEq E] in
/-- Two trivalent ribbon graphs with the same rotation are equal. -/
theorem eq_of_rot_eq {Γ Γ' : TrivalentRibbonGraph E} (h : Γ.rot = Γ'.rot) : Γ = Γ' := by
  cases Γ
  cases Γ'
  cases h
  rfl

/-- The edge that was flipped is not a loop of the flipped graph. -/
theorem not_isLoop_flip (h : ¬ Γ.IsLoop k) : ¬ (Γ.flip k).IsLoop k := by
  obtain ⟨-, ⟨-, -, -, has⟩, ⟨-, hbq, -, -⟩⟩ := ends_ne Γ k h
  obtain ⟨h1, -, -, h4, -, -⟩ := flip_rot Γ k h
  rintro (h' | h')
  · rw [h1] at h'
    exact hbq h'.symm
  · rw [h4] at h'
    exact has h'.symm

/-- Flipping twice at an edge that is not a loop gives back the graph, with the two ends of the
edge exchanged. -/
theorem flip_flip (h : ¬ Γ.IsLoop k) :
    (Γ.flip k).flip k = Γ.conj (Equiv.swap (k, false) (k, true)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  have hab : ((k, false) : E × Bool) ≠ (k, true) := by simp
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have h' := not_isLoop_flip Γ k h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := flip_rot (Γ.flip k) k h'
  simp only [f1, f2, f4, f5] at e1 e2 e3 e4 e5 e6
  have hconj : ∀ d, (Γ.conj (Equiv.swap (k, false) (k, true))).rot d =
      Equiv.swap (k, false) (k, true) (Γ.rot (Equiv.swap (k, false) (k, true) d)) := by
    intro d
    simp [TrivalentRibbonGraph.conj]
  refine eq_of_rot_eq (Equiv.ext fun d => ?_)
  rw [hconj]
  by_cases hda : d = (k, false)
  · rw [hda, e1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm]
  by_cases hdb : d = (k, true)
  · rw [hdb, e4, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm]
  by_cases hdp : d = Γ.rot (k, false)
  · rw [hdp, e5, Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm,
      Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm]
  by_cases hdq : d = Γ.rot (Γ.rot (k, false))
  · rw [hdq, e6, Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm, Γ.rot_rot_rot,
      Equiv.swap_apply_left]
  by_cases hdr : d = Γ.rot (k, true)
  · rw [hdr, e2, Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm,
      Equiv.swap_apply_of_ne_of_ne has.symm hbs.symm]
  by_cases hds : d = Γ.rot (Γ.rot (k, true))
  · rw [hds, e3, Equiv.swap_apply_of_ne_of_ne has.symm hbs.symm, Γ.rot_rot_rot,
      Equiv.swap_apply_right]
  have hd' : (Γ.flip k).rot d = Γ.rot d := flip_rot_of_ne Γ k d hda hdb hdp hdq hdr hds
  have hd'' : ((Γ.flip k).flip k).rot d = (Γ.flip k).rot d := by
    refine flip_rot_of_ne (Γ.flip k) k d hda hdb ?_ ?_ ?_ ?_
    · rw [f1]; exact hdq
    · rw [f1, f2]; exact hdr
    · rw [f4]; exact hds
    · rw [f4, f5]; exact hdp
  rw [hd'', hd', Equiv.swap_apply_of_ne_of_ne hda hdb, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => hdq (by rw [← e, Γ.rot_rot_rot])
  · exact fun e => hds (by rw [← e, Γ.rot_rot_rot])

omit [DecidableEq E] in
/-- Renaming the edge ends by a permutation that respects the pairing into edges conjugates the
left turn. -/
theorem left_conj (σ : Equiv.Perm (E × Bool)) (hσ : σ * otherEnd = otherEnd * σ) :
    (Γ.conj σ).left = σ * Γ.left * σ⁻¹ := by
  have h : σ⁻¹ * otherEnd = otherEnd * σ⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hσ, mul_assoc, mul_inv_cancel, mul_one]
  simp only [TrivalentRibbonGraph.left, TrivalentRibbonGraph.conj, mul_inv_rev, inv_inv, mul_assoc]
  rw [h]

omit [DecidableEq E] in
/-- Passing to the next end at a vertex and to the other end of an edge can be undone by more
such steps. -/
theorem reach_symm {d d' : E × Bool}
    (h : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d d') :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d' d := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with rfl | rfl
    · have h1 : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) (Γ.rot b)
          (Γ.rot (Γ.rot b)) := Relation.ReflTransGen.single (Or.inl rfl)
      exact h1.tail (Or.inl (Γ.rot_rot_rot b).symm)
    · exact Relation.ReflTransGen.single (Or.inr (otherEnd_otherEnd_eq b).symm)

/-- A flip keeps a connected graph connected. -/
theorem isConnected_flip (hΓ : Γ.IsConnected) : (Γ.flip k).IsConnected := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h]
    exact hΓ
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have hrot : ∀ x y : E × Bool, y = (Γ.flip k).rot x →
      Relation.ReflTransGen (fun a b => b = (Γ.flip k).rot a ∨ b = otherEnd a) x y :=
    fun x y hxy => Relation.ReflTransGen.single (Or.inl hxy)
  have hab : Relation.ReflTransGen (fun a b => b = (Γ.flip k).rot a ∨ b = otherEnd a)
      (k, false) (k, true) := Relation.ReflTransGen.single (Or.inr rfl)
  have haq := hrot _ _ f1.symm
  have hqr := hrot _ _ f2.symm
  have hbs := hrot _ _ f4.symm
  have hsp := hrot _ _ f5.symm
  have hpb := hrot _ _ f6.symm
  have hra := hrot _ _ f3.symm
  have step : ∀ x : E × Bool,
      Relation.ReflTransGen (fun a b => b = (Γ.flip k).rot a ∨ b = otherEnd a) x (Γ.rot x) := by
    intro x
    by_cases hda : x = (k, false)
    · rw [hda]
      exact hab.trans (hbs.trans hsp)
    by_cases hdb : x = (k, true)
    · rw [hdb]
      exact (reach_symm _ hab).trans (haq.trans hqr)
    by_cases hdp : x = Γ.rot (k, false)
    · rw [hdp]
      exact hpb.trans ((reach_symm _ hab).trans haq)
    by_cases hdq : x = Γ.rot (Γ.rot (k, false))
    · rw [hdq, Γ.rot_rot_rot]
      exact hqr.trans hra
    by_cases hdr : x = Γ.rot (k, true)
    · rw [hdr]
      exact hra.trans (hab.trans hbs)
    by_cases hds : x = Γ.rot (Γ.rot (k, true))
    · rw [hds, Γ.rot_rot_rot]
      exact hsp.trans hpb
    exact hrot _ _ (flip_rot_of_ne Γ k x hda hdb hdp hdq hdr hds).symm
  refine ⟨hΓ.1, fun d d' => ?_⟩
  have hdd := hΓ.2 d d'
  induction hdd with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (step _)
    · exact ih.tail (Or.inr rfl)

/-- The new vertices at either end `u` of a flipped edge that is not a loop. -/
theorem flip_vertices {u : E × Bool} (hu : u.1 = k) (h : ¬ Γ.IsLoop k) :
    ((Γ.flip k).rot u = Γ.rot (Γ.rot u) ∧
      (Γ.flip k).rot (Γ.rot (Γ.rot u)) = Γ.rot (otherEnd u) ∧
      (Γ.flip k).rot (Γ.rot (otherEnd u)) = u) ∧
    ((Γ.flip k).rot (otherEnd u) = Γ.rot (Γ.rot (otherEnd u)) ∧
      (Γ.flip k).rot (Γ.rot (Γ.rot (otherEnd u))) = Γ.rot u ∧
      (Γ.flip k).rot (Γ.rot u) = otherEnd u) := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ e h
  cases b
  · exact ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩
  · exact ⟨⟨f4, f5, f6⟩, f1, f2, f3⟩

variable {Γ} in
/-- The flipped graph has the same vertices away from the two vertices of the flipped edge, read
at either of its ends `K`. -/
theorem flip_rot_of_end_ne {K x : E × Bool} (h : ∀ y ∈ [K, otherEnd K, Γ.rot K, Γ.rot (Γ.rot K),
      Γ.rot (otherEnd K), Γ.rot (Γ.rot (otherEnd K))], x ≠ y) :
    (Γ.flip K.1).rot x = Γ.rot x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k, b⟩ := K
  cases b
  · exact flip_rot_of_ne Γ k x h1 h2 h3 h4 h5 h6
  · exact flip_rot_of_ne Γ k x h2 h1 h5 h6 h3 h4

omit [DecidableEq E] in
/-- The left turn after the oriented edge `d` leads to the edge end `y` exactly when `d` arrives
at the end that follows `y` counterclockwise. -/
theorem left_eq_iff (d y : E × Bool) : Γ.left d = y ↔ Γ.rot y = otherEnd d := by
  constructor
  · rintro rfl
    exact rot_left Γ d
  · intro h
    exact Γ.rot.injective ((rot_left Γ d).trans h.symm)

omit [DecidableEq E] in
/-- An edge end that is not one of the two ends of the edge `k` is an end of another edge. -/
theorem fst_ne_of_ne (d : E × Bool) (h1 : d ≠ (k, false)) (h2 : d ≠ (k, true)) : d.1 ≠ k := by
  obtain ⟨e, b⟩ := d
  rintro rfl
  cases b
  · exact h1 rfl
  · exact h2 rfl

omit [DecidableEq E] in
/-- The face paths along an edge `k` that is not a loop: with the ends `(k, false), p, q` and
`(k, true), r, s` at its two vertices, the path along `k` from the first vertex leaves along
`s`, and the path along `k` from the second vertex leaves along `q`. -/
theorem left_ends :
    Γ.left (k, false) = Γ.rot (Γ.rot (k, true)) ∧ Γ.left (k, true) = Γ.rot (Γ.rot (k, false)) :=
  ⟨(left_eq_iff Γ _ _).2 (Γ.rot_rot_rot _), (left_eq_iff Γ _ _).2 (Γ.rot_rot_rot _)⟩

/-- The face paths along the new edge of a flipped graph: the path along `k` from its first
vertex leaves along `p`, and the path from its second vertex leaves along `r`. -/
theorem flip_left_ends (h : ¬ Γ.IsLoop k) :
    (Γ.flip k).left (k, false) = Γ.rot (k, false) ∧
      (Γ.flip k).left (k, true) = Γ.rot (k, true) := by
  obtain ⟨-, -, f3, -, -, f6⟩ := flip_rot Γ k h
  exact ⟨(left_eq_iff _ _ _).2 f6, (left_eq_iff _ _ _).2 f3⟩

/-- Away from the flipped edge the flip does not change the turns of the face paths. If the
oriented edge `d` other than `k` arrives at none of the four other ends at the two vertices of
the edge `k`, then the next oriented edge of its face path and the third edge at its end are
the same before and after the flip, and they are not `k`. -/
theorem flip_left_of_ne (d : E × Bool) (hd : d.1 ≠ k)
    (hp : otherEnd d ≠ Γ.rot (k, false)) (hq : otherEnd d ≠ Γ.rot (Γ.rot (k, false)))
    (hr : otherEnd d ≠ Γ.rot (k, true)) (hs : otherEnd d ≠ Γ.rot (Γ.rot (k, true))) :
    (Γ.flip k).left d = Γ.left d ∧ (Γ.left d).1 ≠ k ∧
      (Γ.flip k).right d = Γ.right d ∧ (Γ.right d).1 ≠ k := by
  have hda : otherEnd d ≠ (k, false) := fun e => hd (congrArg Prod.fst e)
  have hdb : otherEnd d ≠ (k, true) := fun e => hd (congrArg Prod.fst e)
  have hy := rot_left Γ d
  have hya : Γ.left d ≠ (k, false) := fun e => hp (by rw [← hy, e])
  have hyb : Γ.left d ≠ (k, true) := fun e => hr (by rw [← hy, e])
  have hyp : Γ.left d ≠ Γ.rot (k, false) := fun e => hq (by rw [← hy, e])
  have hyq : Γ.left d ≠ Γ.rot (Γ.rot (k, false)) := fun e => hda (by rw [← hy, e, Γ.rot_rot_rot])
  have hyr : Γ.left d ≠ Γ.rot (k, true) := fun e => hs (by rw [← hy, e])
  have hys : Γ.left d ≠ Γ.rot (Γ.rot (k, true)) := fun e => hdb (by rw [← hy, e, Γ.rot_rot_rot])
  refine ⟨(left_eq_iff _ _ _).2 ((flip_rot_of_ne Γ k _ hya hyb hyp hyq hyr hys).trans hy),
    fst_ne_of_ne k _ hya hyb, flip_rot_of_ne Γ k _ hda hdb hp hq hr hs, fst_ne_of_ne k _ ?_ ?_⟩
  · exact fun e => hq ((Γ.rot_rot_rot (otherEnd d)).symm.trans
      (congrArg (fun x => Γ.rot (Γ.rot x)) e))
  · exact fun e => hs ((Γ.rot_rot_rot (otherEnd d)).symm.trans
      (congrArg (fun x => Γ.rot (Γ.rot x)) e))

/-- The face paths near a flipped edge. Let the ends at the two vertices of an edge `k` that is
not a loop be `(k, false), p, q` and `(k, true), r, s`, and let `d` be an oriented edge other
than `k`. If `d` arrives at `p` or at `r`, the face path of `d` runs along `k` before the flip
and not after it; if `d` arrives at `q` or at `s`, it runs along `k` after the flip and not
before it; otherwise `d` arrives at none of these four ends, and the flip does not change the
turns after `d`. -/
theorem flip_left_cases (h : ¬ Γ.IsLoop k) {p q r s : E × Bool}
    (hp : Γ.rot (k, false) = p) (hq : Γ.rot p = q) (hr : Γ.rot (k, true) = r) (hs : Γ.rot r = s)
    (d : E × Bool) :
    (otherEnd d = p ∧ Γ.left d = (k, false) ∧ (Γ.flip k).left d = s) ∨
    (otherEnd d = q ∧ Γ.left d = p ∧ (Γ.flip k).left d = (k, false)) ∨
    (otherEnd d = r ∧ Γ.left d = (k, true) ∧ (Γ.flip k).left d = q) ∨
    (otherEnd d = s ∧ Γ.left d = r ∧ (Γ.flip k).left d = (k, true)) ∨
    (otherEnd d ≠ p ∧ otherEnd d ≠ q ∧ otherEnd d ≠ r ∧ otherEnd d ≠ s) := by
  subst hp hq hr hs
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  by_cases hp : otherEnd d = Γ.rot (k, false)
  · exact Or.inl ⟨hp, (left_eq_iff Γ _ _).2 hp.symm, (left_eq_iff _ _ _).2 (f5.trans hp.symm)⟩
  by_cases hq : otherEnd d = Γ.rot (Γ.rot (k, false))
  · exact Or.inr (Or.inl ⟨hq, (left_eq_iff Γ _ _).2 hq.symm,
      (left_eq_iff _ _ _).2 (f1.trans hq.symm)⟩)
  by_cases hr : otherEnd d = Γ.rot (k, true)
  · exact Or.inr (Or.inr (Or.inl ⟨hr, (left_eq_iff Γ _ _).2 hr.symm,
      (left_eq_iff _ _ _).2 (f2.trans hr.symm)⟩))
  by_cases hs : otherEnd d = Γ.rot (Γ.rot (k, true))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, (left_eq_iff Γ _ _).2 hs.symm,
      (left_eq_iff _ _ _).2 (f4.trans hs.symm)⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hq, hr, hs⟩)))

omit [DecidableEq E] in
/-- The other four ends at the two vertices of an edge that is not a loop are ends of other
edges. -/
theorem fst_ne_of_not_isLoop (h : ¬ Γ.IsLoop k) :
    (Γ.rot (k, false)).1 ≠ k ∧ (Γ.rot (Γ.rot (k, false))).1 ≠ k ∧ (Γ.rot (k, true)).1 ≠ k ∧
      (Γ.rot (Γ.rot (k, true))).1 ≠ k := by
  obtain ⟨-, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ := ends_ne Γ k h
  exact ⟨fst_ne_of_ne k _ hap.symm hbp.symm, fst_ne_of_ne k _ haq.symm hbq.symm,
    fst_ne_of_ne k _ har.symm hbr.symm, fst_ne_of_ne k _ has.symm hbs.symm⟩

omit [DecidableEq E] in
/-- A face path does not run twice in a row along an edge that is not a loop. -/
theorem fst_left_ne (h : ¬ Γ.IsLoop k) (d : E × Bool) (hd : d.1 = k) : (Γ.left d).1 ≠ k := by
  obtain ⟨-, hq, -, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨e, b⟩ := d
  obtain rfl : e = k := hd
  cases b
  · rw [(left_ends Γ e).1]
    exact hs
  · rw [(left_ends Γ e).2]
    exact hq

/-- Before and after a flip, a face path that leaves an oriented edge other than the flipped one
comes to the same next oriented edge other than the flipped one. -/
theorem flip_left_return (d : E × Bool) (hd : ¬ (d.1 = k ∧ ¬ Γ.IsLoop k)) :
    (if (Γ.left d).1 = k ∧ ¬ Γ.IsLoop k then Γ.left (Γ.left d) else Γ.left d) =
      if ((Γ.flip k).left d).1 = k ∧ ¬ Γ.IsLoop k then (Γ.flip k).left ((Γ.flip k).left d)
      else (Γ.flip k).left d := by
  by_cases h : Γ.IsLoop k
  · rw [if_neg fun h' => h'.2 h, if_neg fun h' => h'.2 h, flip_of_isLoop Γ k h]
  have hd' : d.1 ≠ k := fun e => hd ⟨e, h⟩
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨la, lb⟩ := left_ends Γ k
  obtain ⟨la', lb'⟩ := flip_left_ends Γ k h
  rcases flip_left_cases Γ k h rfl rfl rfl rfl d with
    ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨n1, n2, n3, n4⟩
  · rw [e, e', if_pos ⟨rfl, h⟩, if_neg fun h' => hs h'.1, la]
  · rw [e, e', if_neg fun h' => hp h'.1, if_pos ⟨rfl, h⟩, la']
  · rw [e, e', if_pos ⟨rfl, h⟩, if_neg fun h' => hq h'.1, lb]
  · rw [e, e', if_neg fun h' => hr h'.1, if_pos ⟨rfl, h⟩, lb']
  · obtain ⟨e', e, -, -⟩ := flip_left_of_ne Γ k d hd' n1 n2 n3 n4
    rw [e', if_neg fun h' => e h'.1, if_neg fun h' => e h'.1]

/-- The holes of the flipped graph are those of the given graph: the hole on the left of an
oriented edge other than the flipped one is the same hole before and after the flip. -/
def flipHole : Γ.Hole ≃ (Γ.flip k).Hole :=
  cycleEquivOfReturn Γ.left (Γ.flip k).left (fun d => d.1 = k ∧ ¬ Γ.IsLoop k)
    (fun d hd hd' => fst_left_ne Γ k hd.2 d hd.1 hd'.1)
    (fun d hd hd' => fst_left_ne (Γ.flip k) k (not_isLoop_flip Γ k hd.2) d hd.1 hd'.1)
    (flip_left_return Γ k)

/-- The hole on the left of an oriented edge other than the flipped one is the same hole before
and after the flip. -/
theorem flipHole_hole (d : E × Bool) (hd : d.1 ≠ k) :
    flipHole Γ k (Γ.hole d) = (Γ.flip k).hole d :=
  cycleEquivOfReturn_mk _ _ _ _ _ _ d fun h => hd h.1

/-- At a loop, where the flip is the graph itself, the holes correspond to themselves. -/
theorem flipHole_hole_of_isLoop (h : Γ.IsLoop k) (d : E × Bool) :
    flipHole Γ k (Γ.hole d) = (Γ.flip k).hole d :=
  cycleEquivOfReturn_mk _ _ _ _ _ _ d fun h' => h'.2 h

end Flip

section Lists

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The graph obtained from `Γ` by flipping the edges of a list one after the other. -/
def flips (Γ : TrivalentRibbonGraph E) (w : List E) : TrivalentRibbonGraph E :=
  w.foldl (fun Γ' k => Γ'.flip k) Γ

/-- No flip leaves the graph as it is. -/
@[simp] theorem flips_nil : flips Γ [] = Γ := rfl

/-- The first flip of a list is made first. -/
@[simp] theorem flips_cons (w : List E) : flips Γ (k :: w) = flips (Γ.flip k) w := rfl

/-- Flipping along a concatenation is flipping along the two lists in turn. -/
theorem flips_append (v w : List E) : flips Γ (v ++ w) = flips (flips Γ v) w :=
  List.foldl_append

/-- The last flip of a sequence is applied to the graph reached before it. -/
theorem flips_concat (w : List E) : flips Γ (w ++ [k]) = (flips Γ w).flip k := by
  rw [flips_append]
  rfl

/-- The holes of the graph reached by a sequence of flips are the holes of the graph. -/
def flipsHole : (Γ : TrivalentRibbonGraph E) → (w : List E) → Γ.Hole ≃ (flips Γ w).Hole
  | _, [] => Equiv.refl _
  | Γ, k :: w => (flipHole Γ k).trans (flipsHole (Γ.flip k) w)

/-- No flip leaves the holes as they are. -/
theorem flipsHole_nil (P : Γ.Hole) : flipsHole Γ [] P = P := rfl

/-- The holes follow the first flip of a list first. -/
theorem flipsHole_cons (w : List E) (P : Γ.Hole) :
    flipsHole Γ (k :: w) P = flipsHole (Γ.flip k) w (flipHole Γ k P) := rfl

variable [Fintype E]

/-- **Sums over face paths across a flip.** Two functions on the edge ends have the same sum over
corresponding holes when they agree off the flipped edge after the value at that edge has been
added to the value at the end before it on the face path. -/
theorem sum_hole_flip {M : Type*} [AddCommMonoid M] (h : ¬ Γ.IsLoop k) (c c' : E × Bool → M)
    (hc : ∀ d : E × Bool, d.1 ≠ k →
      c d + (if (Γ.left d).1 = k then c (Γ.left d) else 0) =
        c' d + if ((Γ.flip k).left d).1 = k then c' ((Γ.flip k).left d) else 0)
    (P : Γ.Hole) :
    (∑ d, if Γ.hole d = P then c d else 0) =
      ∑ d, if (Γ.flip k).hole d = flipHole Γ k P then c' d else 0 := by
  refine (sum_cycle_eq_of_return (dσ := inferInstanceAs (DecidableEq Γ.Hole))
    (dτ := inferInstanceAs (DecidableEq (Γ.flip k).Hole)) Γ.left (Γ.flip k).left
    (fun d : E × Bool => d.1 = k ∧ ¬ Γ.IsLoop k)
    (fun d hd hd' => fst_left_ne Γ k hd.2 d hd.1 hd'.1)
    (fun d hd hd' => fst_left_ne (Γ.flip k) k (not_isLoop_flip Γ k hd.2) d hd.1 hd'.1)
    (flip_left_return Γ k) c c' (fun d hd => ?_) P).symm
  have hd' : d.1 ≠ k := fun e => hd ⟨e, h⟩
  simpa [h] using hc d hd'

end Lists

end ConjectureProofs.FGDuality
