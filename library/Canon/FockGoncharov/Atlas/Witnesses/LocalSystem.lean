import Canon.FockGoncharov.Flip.Sanity

/-!
# Local systems with flags on a trivalent ribbon graph

A local system on a surface that retracts onto a trivalent ribbon graph is given by its parallel
transport along the oriented edges of the graph, a framing by an invariant flag at every hole.
This file contains such systems in the form in which both moduli spaces of Fock and Goncharov
use them, and their passage to the graph after a flip, which is another graph on the same surface.

## Main definitions

* `FockGoncharov.AtlasSanity.FlaggedSystem Γ G X s`: a `G`-local system on `Γ` with flags in `X`.
* `FockGoncharov.AtlasSanity.FlaggedSystem.IsIsomorphic`: isomorphic systems.
* `FockGoncharov.AtlasSanity.FlaggedSystem.flip`: the same system on the graph flipped at an edge.
-/

namespace FockGoncharov.AtlasSanity

open TrivalentRibbonGraph RibbonGraphSanity FlipSanity

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {G X : Type*} [Group G] [MulAction G X]
  {s : Subgroup.center G}

/-- The three ends at every vertex can be numbered in the cyclic order. -/
theorem exists_position (Γ : TrivalentRibbonGraph E) :
    ∃ n : E × Bool → ZMod 3, ∀ d, n (Γ.rot d) = n d + 1 := by
  classical
  let S : Setoid (E × Bool) :=
    { r := fun a b => a = b ∨ a = Γ.rot b ∨ a = Γ.rot (Γ.rot b)
      iseqv :=
        { refl := fun a => Or.inl rfl
          symm := by
            rintro a b (rfl | rfl | rfl) <;> simp [Γ.rot_rot_rot]
          trans := by
            rintro a b c (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [Γ.rot_rot_rot] } }
  let o : E × Bool → E × Bool := fun d => (Quotient.mk S d).out
  have ho : ∀ d, d = o d ∨ d = Γ.rot (o d) ∨ d = Γ.rot (Γ.rot (o d)) := fun d =>
    S.symm (Quotient.exact (Quotient.out_eq (Quotient.mk S d)))
  have hr : ∀ d, o (Γ.rot d) = o d := fun d =>
    congrArg Quotient.out (Quotient.sound (Or.inr (Or.inl rfl) : S (Γ.rot d) d))
  refine ⟨fun d => if d = o d then 0 else if d = Γ.rot (o d) then 1 else 2, fun d => ?_⟩
  dsimp only
  rw [hr]
  have h := ho d
  generalize o d = c at h ⊢
  have h1 := Γ.rot_ne c
  have h2 := rot_rot_ne Γ c
  have h3 := Γ.rot_ne (Γ.rot c)
  rcases h with rfl | rfl | rfl
  · simp [h1]
  · simp only [h1, h2, h3, if_false, if_true]
    rfl
  · simp only [Γ.rot_rot_rot, h2, h3, if_false, if_true]
    rfl

/-- A `G`-local system on the trivalent ribbon graph `Γ` with a flag at every hole, an element of
the space `X` on which `G` acts. The fibres at the vertices are trivialised, and `transport d` is
the parallel transport along the oriented edge `d`. Running along an edge and back is the central
element `s`, which is `1` for a local system and `-1` for a twisted `SL₂`-local system.

The corner between the ends `d` and `Γ.rot d` at a vertex belongs to the hole on the left of the
oriented edge `d`, and `flag d` is the flag of this hole in the fibre at that vertex. It is
carried along by the transport along `d`, at the end of which the same hole is on the left of the
next edge of the face path. -/
structure FlaggedSystem (Γ : TrivalentRibbonGraph E) (G X : Type*) [Group G] [MulAction G X]
    (s : Subgroup.center G) where
  /-- The parallel transport along an oriented edge. -/
  transport : E × Bool → G
  /-- Running along an edge and back. -/
  transport_otherEnd : ∀ d, transport (otherEnd d) * transport d = s
  /-- The flag of the hole on the left of an oriented edge, at its start. -/
  flag : E × Bool → X
  /-- The flag of a hole is invariant along its face path. -/
  flag_left : ∀ d, flag (Γ.left d) = transport d • flag d

namespace FlaggedSystem

/-- Two systems are isomorphic when a change of the trivialisations of the fibres at the vertices
carries the transports and the flags of the first to those of the second. -/
def IsIsomorphic (L L' : FlaggedSystem Γ G X s) : Prop :=
  ∃ η : E × Bool → G, (∀ d, η (Γ.rot d) = η d) ∧
    (∀ d, L'.transport d = η (otherEnd d) * L.transport d * (η d)⁻¹) ∧
    ∀ d, L'.flag d = η d • L.flag d

variable (L : FlaggedSystem Γ G X s)

/-- The flag of the hole on the right of an oriented edge, at its start. -/
theorem transport_smul_flag_otherEnd (d : E × Bool) :
    L.transport (otherEnd d) • L.flag (otherEnd d) = L.flag (Γ.rot (Γ.rot d)) := by
  rw [← L.flag_left, (left_eq_iff Γ _ _).2]
  rw [Γ.rot_rot_rot, otherEnd_otherEnd]

variable [DecidableEq E]

/-- The transport from the fibre at the vertex of the edge end `d` to the fibre at the first
vertex of the edge `k`, for the two other ends at the second vertex of `k`: along `k` for the
first of them, against it for the second. -/
def slide (k : E) (d : E × Bool) : G :=
  if d = Γ.rot (k, true) then L.transport (k, true)
  else if d = Γ.rot (Γ.rot (k, true)) then (L.transport (k, false))⁻¹
  else 1

/-- The transports of the system on the flipped graph. -/
def flipTransport (k : E) (d : E × Bool) : G :=
  if Γ.IsLoop k then L.transport d
  else if d = (k, false) then 1
  else if d = (k, true) then s
  else L.slide k (otherEnd d) * L.transport d * (L.slide k d)⁻¹

/-- The flags of the system on the flipped graph. -/
def flipFlag (k : E) (d : E × Bool) : X :=
  if Γ.IsLoop k then L.flag d
  else if d = (k, false) then L.flag (Γ.rot (k, false))
  else if d = (k, true) then (L.transport (k, false))⁻¹ • L.flag (Γ.rot (k, true))
  else L.slide k d • L.flag d

/-- The transports from the four other ends at the vertices of `k`. -/
theorem slide_ends {k : E} (h : ¬ Γ.IsLoop k) :
    L.slide k (Γ.rot (k, false)) = 1 ∧ L.slide k (Γ.rot (Γ.rot (k, false))) = 1 ∧
      L.slide k (Γ.rot (k, true)) = L.transport (k, true) ∧
      L.slide k (Γ.rot (Γ.rot (k, true))) = (L.transport (k, false))⁻¹ := by
  obtain ⟨⟨-, hpr, hps, hqr, hqs, -⟩, -, -⟩ := ends_ne Γ k h
  simp only [slide, if_neg hpr, if_neg hps, if_neg hqr, if_neg hqs, if_neg (Γ.rot_ne _), if_true,
    and_self]

theorem flipFlag_of_ne {k : E} (h : ¬ Γ.IsLoop k) {d : E × Bool} (hd : d.1 ≠ k) :
    L.flipFlag k d = L.slide k d • L.flag d := by
  rw [flipFlag, if_neg h, if_neg fun e => hd (congrArg Prod.fst e),
    if_neg fun e => hd (congrArg Prod.fst e)]

theorem flipTransport_of_ne {k : E} (h : ¬ Γ.IsLoop k) {d : E × Bool} (hd : d.1 ≠ k) :
    L.flipTransport k d = L.slide k (otherEnd d) * L.transport d * (L.slide k d)⁻¹ := by
  rw [flipTransport, if_neg h, if_neg fun e => hd (congrArg Prod.fst e),
    if_neg fun e => hd (congrArg Prod.fst e)]

/-- The flags on the flipped graph are invariant along its face paths. -/
theorem flipFlag_left (k : E) (d : E × Bool) :
    L.flipFlag k ((Γ.flip k).left d) = L.flipTransport k d • L.flipFlag k d := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, flipFlag, if_pos h, flipTransport, if_pos h, flipFlag, if_pos h]
    exact L.flag_left d
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨sp, sq, sr, ss⟩ := L.slide_ends h
  by_cases h1 : d = (k, false)
  · subst h1
    rw [(flip_left_ends Γ k h).1, L.flipFlag_of_ne h hp, sp, flipTransport, if_neg h,
      if_pos rfl, flipFlag, if_neg h, if_pos rfl]
  by_cases h2 : d = (k, true)
  · subst h2
    have e : L.transport (k, true) = s * (L.transport (k, false))⁻¹ :=
      eq_mul_inv_of_mul_eq (L.transport_otherEnd (k, false))
    rw [(flip_left_ends Γ k h).2, L.flipFlag_of_ne h hr, sr, flipTransport, if_neg h,
      if_neg h1, if_pos rfl, flipFlag, if_neg h, if_neg h1, if_pos rfl, smul_smul, e]
  have hd : d.1 ≠ k := fst_ne_of_ne k d h1 h2
  have key : L.flipTransport k d • L.flipFlag k d =
      L.slide k (otherEnd d) • L.flag (Γ.left d) := by
    rw [L.flipTransport_of_ne h hd, L.flipFlag_of_ne h hd, smul_smul, inv_mul_cancel_right,
      mul_smul, L.flag_left]
  rw [key]
  rcases flip_left_cases Γ k h rfl rfl rfl rfl d with
    ⟨e, e', e''⟩ | ⟨e, e', e''⟩ | ⟨e, e', e''⟩ | ⟨e, e', e''⟩ | ⟨n1, n2, n3, n4⟩
  · rw [e, e', e'', L.flipFlag_of_ne h hs, ss, sp, one_smul, ← (left_ends Γ k).1, L.flag_left,
      inv_smul_smul]
  · rw [e, e', e'', sq, flipFlag, if_neg h, if_pos rfl, one_smul]
  · rw [e, e', e'', L.flipFlag_of_ne h hq, sq, sr, one_smul, ← (left_ends Γ k).2, L.flag_left]
  · rw [e, e', e'', ss, flipFlag, if_neg h, if_neg (by simp), if_pos rfl]
  · obtain ⟨e, e', -, -⟩ := flip_left_of_ne Γ k d hd n1 n2 n3 n4
    have hy := rot_left Γ d
    have hyr : Γ.left d ≠ Γ.rot (k, true) := fun e => n4 (by rw [← hy, e])
    have hys : Γ.left d ≠ Γ.rot (Γ.rot (k, true)) := fun e => h1 (by
      rw [← otherEnd_otherEnd d, ← hy, e, Γ.rot_rot_rot]; rfl)
    rw [e, L.flipFlag_of_ne h e', slide, if_neg hyr, if_neg hys, slide, if_neg n3, if_neg n4]

/-- The same local system with the same flags, on the graph flipped at the edge `k`. The fibres
at both vertices of the new edge are the fibre at the first vertex of `k`. The hole that was
opposite to `k` at its first vertex is on the left of the new edge, the one that was opposite to
`k` at its second vertex on the right. -/
def flip (k : E) : FlaggedSystem (Γ.flip k) G X s where
  transport := L.flipTransport k
  transport_otherEnd d := by
    have hs := Subgroup.mem_center_iff.1 s.2
    by_cases h : Γ.IsLoop k
    · rw [flipTransport, if_pos h, flipTransport, if_pos h]
      exact L.transport_otherEnd d
    by_cases h1 : d = (k, false)
    · subst h1
      show L.flipTransport k (k, true) * L.flipTransport k (k, false) = s
      simp [flipTransport, h]
    by_cases h2 : d = (k, true)
    · subst h2
      show L.flipTransport k (k, false) * L.flipTransport k (k, true) = s
      simp [flipTransport, h]
    have hd : d.1 ≠ k := fst_ne_of_ne k d h1 h2
    rw [L.flipTransport_of_ne h hd, L.flipTransport_of_ne h (d := otherEnd d) hd,
      otherEnd_otherEnd]
    calc L.slide k d * L.transport (otherEnd d) * (L.slide k (otherEnd d))⁻¹ *
          (L.slide k (otherEnd d) * L.transport d * (L.slide k d)⁻¹)
        = L.slide k d * (L.transport (otherEnd d) * L.transport d) * (L.slide k d)⁻¹ := by group
      _ = s := by rw [L.transport_otherEnd, hs, mul_inv_cancel_right]
  flag := L.flipFlag k
  flag_left := L.flipFlag_left k

variable {k : E}

/-- At a loop nothing changes. -/
theorem flip_eq_of_isLoop (h : Γ.IsLoop k) (d : E × Bool) :
    (L.flip k).transport d = L.transport d ∧ (L.flip k).flag d = L.flag d :=
  ⟨if_pos h, if_pos h⟩

/-- The transports and the flags at the other edges. -/
theorem flip_eq_of_ne (h : ¬ Γ.IsLoop k) {d : E × Bool} (hd : d.1 ≠ k) :
    (L.flip k).transport d = L.slide k (otherEnd d) * L.transport d * (L.slide k d)⁻¹ ∧
      (L.flip k).flag d = L.slide k d • L.flag d :=
  ⟨L.flipTransport_of_ne h hd, L.flipFlag_of_ne h hd⟩

/-- The flags of the four holes around the new edge, at its two vertices. -/
theorem flip_flag_ends (h : ¬ Γ.IsLoop k) :
    (L.flip k).flag (k, false) = L.flag (Γ.rot (k, false)) ∧
      (L.flip k).flag (k, true) = (L.transport (k, false))⁻¹ • L.flag (Γ.rot (k, true)) ∧
      (L.flip k).flag (Γ.rot (k, false)) = L.flag (Γ.rot (k, false)) ∧
      (L.flip k).flag (Γ.rot (Γ.rot (k, false))) = L.flag (Γ.rot (Γ.rot (k, false))) ∧
      (L.flip k).flag (Γ.rot (k, true)) = L.transport (k, true) • L.flag (Γ.rot (k, true)) ∧
      (L.flip k).flag (Γ.rot (Γ.rot (k, true))) = L.flag (k, false) := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨sp, sq, sr, ss⟩ := L.slide_ends h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (if_neg h).trans (if_pos rfl)
  · exact (if_neg h).trans ((if_neg (by simp)).trans (if_pos rfl))
  · rw [(L.flip_eq_of_ne h hp).2, sp, one_smul]
  · rw [(L.flip_eq_of_ne h hq).2, sq, one_smul]
  · rw [(L.flip_eq_of_ne h hr).2, sr]
  · rw [(L.flip_eq_of_ne h hs).2, ss, ← (left_ends Γ k).1, L.flag_left, inv_smul_smul]

end FlaggedSystem

end FockGoncharov.AtlasSanity
