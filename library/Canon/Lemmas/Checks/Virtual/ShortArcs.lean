/-
The short arcs of a virtual link diagram, and the cycle that they form for a virtual knot.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.StandardForms.VirtualAlexander.Numbering
import Canon.Lemmas.Virtual.Alexander.Bridge
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The short arcs of a virtual knot diagram

The relations of a virtual link diagram have a `1` at a short arc and the one after it, found by
pulling the strands straight at the virtual crossings.  Here a short arc is followed dart by dart,
straight on at every virtual crossing and up to the next classical one, and the two short arcs that
arrive at a numbered crossing are the left and the right one.  The cycles of the short arcs are the
components that meet a classical crossing.  So for a virtual knot with a classical crossing the
matrix `P` is that of one cycle through all short arcs, and the generalised Alexander polynomial is
`det (M - P)`.

## Main results

* `Checks.ShortArcs.joinedTo_iff`: one short arc follows another along the link.
* `Checks.ShortArcs.out_rot_inDart_shortArc`: left and right.
* `Checks.ShortArcs.card_cycles`: the components of a link and the cycles of its short arcs.
* `Checks.ShortArcs.exists_cycle`, `Checks.ShortArcs.generalizedAlexanderPolynomial_eq_det`: the
  matrices of a virtual knot.
-/

open Diagram Equiv Reidemeister StandardForms.VirtualAlexander Virtual Virtual.Alexander

namespace Checks.ShortArcs

variable (X : OrientedDiagram)

/-! ### Following a short arc -/

/-- The short arc that starts at the dart `d` ends at the dart `e`: it runs along the strand,
straight on at every virtual crossing, until it arrives at a classical one. -/
inductive ShortArc : X.code.Dart → X.code.Dart → Prop
  | arrive {d : X.code.Dart} (h : X.isVirtual (X.code.edge d).1 = false) :
      ShortArc d (X.code.edge d)
  | pass {d e : X.code.Dart} (h : X.isVirtual (X.code.edge d).1 = true)
      (he : ShortArc (X.code.opp (X.code.edge d)) e) : ShortArc d e

/-- The dart at which a passage leaves its crossing. -/
def outDart (u : X.Passage) : X.code.Dart := pdOutDart X.code X.orientation (u.1.1, u.2)

/-- The dart at which a passage arrives at its crossing. -/
def inDart (u : X.Passage) : X.code.Dart := pdInDart X.code X.orientation (u.1.1, u.2)

/-- The list of virtual crossings has them all. -/
theorem mem_virtualCrossings (c : X.code.Crossing) :
    c ∈ X.virtualCrossings ↔ X.isVirtual c = true := by
  simp [OrientedDiagram.virtualCrossings]

/-- A short arc leads where the strands lead that are pulled straight at the virtual crossings. -/
theorem ShortArc.straightened_eq {d e : X.code.Dart} (h : ShortArc X d e)
    (hd : X.isVirtual d.1 = false) : X.code.straightened X.virtualCrossings d = e := by
  refine PD.straightened_eq_of_exits (cs := X.virtualCrossings)
    ((List.nodup_finRange _).filter _) ?_ ?_
  · rw [mem_virtualCrossings, hd]
    exact Bool.false_ne_true
  · clear hd
    induction h with
    | arrive h => exact .done (by rw [mem_virtualCrossings, h]; exact Bool.false_ne_true)
    | pass h _ ih => exact .step ((mem_virtualCrossings X _).2 h) ih

/-- A strand that comes to a classical crossing has run through a short arc. -/
theorem exists_shortArc (n : ℕ) (d : X.code.Dart)
    (h : X.isVirtual (((X.code.oppPerm * X.code.edgePerm) ^ (n + 1)) d).1 = false) :
    ∃ e, ShortArc X d e := by
  induction n generalizing d with
  | zero => exact ⟨_, .arrive h⟩
  | succ n ih =>
    cases hd : X.isVirtual (X.code.edge d).1
    · exact ⟨_, .arrive hd⟩
    · rw [pow_succ, Perm.mul_apply] at h
      obtain ⟨e, he⟩ := ih _ h
      exact ⟨e, .pass hd he⟩

/-- **One short arc follows another.**  The short arc that enters the passage `v` follows the one
that enters the passage `u` when it starts where `u` leaves its crossing. -/
theorem joinedTo_iff (u v : X.Passage) :
    X.JoinedTo u v ↔ ShortArc X (outDart X u) (inDart X v) := by
  have hu : X.isVirtual (outDart X u).1 = false := by
    have : (outDart X u).1 = u.1.1 :=
      congrArg Prod.fst (pdPassage_pdOutDart X.code X.orientation (u.1.1, u.2))
    rw [this]
    simpa using u.1.2
  refine ⟨fun h => ?_, fun h => h.straightened_eq X hu⟩
  obtain ⟨e, he⟩ := exists_shortArc X (orderOf (X.code.oppPerm * X.code.edgePerm) - 1)
    (outDart X u) (by rwa [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one])
  have := he.straightened_eq X hu
  rw [← show X.code.straightened X.virtualCrossings (outDart X u) = inDart X v from h, this]
  exact he

/-! ### The components and the cycles of the short arcs -/

section Components

variable (P : PD) (o : P.Orientation)

/-- A passage leaves its crossing across from where it arrives. -/
theorem opp_pdInDart (p : P.Crossing × Bool) : P.opp (pdInDart P o p) = pdOutDart P o p := by
  unfold pdInDart pdOutDart
  split_ifs
  · exact P.opp_opp (p.1, _)
  · rfl

/-- One arc further, the strand that leaves along a passage leaves along the next one. -/
theorem walk_pdOutDart (p : P.Crossing × Bool) :
    (P.oppPerm * P.edgePerm) (pdOutDart P o p) = pdOutDart P o ((gaussOfPD P o).nxt p) := by
  have h : o.out (P.edge (pdOutDart P o p)) = false := by
    rw [o.out_edge, out_pdOutDart]; rfl
  rw [gaussOfPD_nxt, ← opp_pdInDart P o (pdPassage P _), pdInDart_pdPassage P o _ h]
  rfl

/-- Two passages are on one cycle when they are on one component. -/
theorem sameCycle_nxt_iff (p q : P.Crossing × Bool) :
    (gaussOfPD P o).nxt.SameCycle p q ↔
      P.componentOf (pdOutDart P o p) = P.componentOf (pdOutDart P o q) := by
  have hinj : Function.Injective (pdOutDart P o) := fun p q h => by
    rw [← pdPassage_pdOutDart P o p, h, pdPassage_pdOutDart]
  have hpow : ∀ (k : ℕ) (p), ((P.oppPerm * P.edgePerm) ^ k) (pdOutDart P o p) =
      pdOutDart P o (((gaussOfPD P o).nxt ^ k) p) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro p
      rw [pow_succ, Perm.mul_apply, walk_pdOutDart, ih, pow_succ, Perm.mul_apply]
  rw [P.componentOf_eq_iff_sameCycle]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact .inl ⟨k, by rw [zpow_natCast, hpow]⟩
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [hpow] at hk
      exact ⟨k, by rw [zpow_natCast]; exact hinj hk⟩
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [hpow] at hk
      have := out_pdOutDart P o (((gaussOfPD P o).nxt ^ k) p)
      rw [hk, o.out_edge, out_pdOutDart] at this
      exact absurd this Bool.false_ne_true

/-- The components of a link are the cycles of its passages and the curves without crossings. -/
theorem card_cycles_gaussOfPD :
    numCycles (gaussOfPD P o).nxt + P.loops = P.numComponentsB := by
  rw [← P.card_component, numCycles_eq_natCard]
  change _ = Fintype.card (Quotient P.componentSetoid ⊕ Fin P.loops)
  rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  congr 1
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map (pdOutDart P o) fun p q h =>
    (P.componentOf_eq_iff_rel _ _).1 ((sameCycle_nxt_iff P o p q).1 h)) ⟨?_, ?_⟩)
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quotient.sound ((sameCycle_nxt_iff P o p q).2
      ((P.componentOf_eq_iff_rel _ _).2 (Quotient.exact h)))
  · rintro ⟨d⟩
    cases hd : o.out d
    · refine ⟨Quotient.mk _ (pdPassage P (P.edge d)), Quotient.sound ?_⟩
      rw [pdOutDart_pdPassage P o _ (by rw [o.out_edge, hd]; rfl)]
      exact (P.componentOf_eq_iff_rel _ _).1 (P.componentOf_edge d)
    · refine ⟨Quotient.mk _ (pdPassage P d), Quotient.sound ?_⟩
      rw [pdOutDart_pdPassage P o d hd]

end Components

/-- The components of a link that meet a classical crossing are the cycles of its short arcs. -/
theorem card_cycles :
    numCycles (Arrow.diagramCode X).nxt + X.numCrossingFreeComponents = X.code.numComponentsB := by
  rw [numCrossingFreeComponents_eq, ← card_cycles_gaussOfPD X.code X.orientation]
  refine (Arrow.componentCount_of_deletion (GaussCode.classicalCode_embeds _ _)
    (Finset.nodup_toList _) fun c => ?_).symm
  rw [GaussCode.mem_virtualList]
  refine ⟨fun h b hb => ?_, fun h => ?_⟩
  · rw [← hb, b.2] at h
    exact Bool.false_ne_true h
  · by_contra hc
    exact h ⟨c, by simpa using hc⟩ rfl

/-! ### The numbered short arcs -/

variable {n : ℕ} (ν : Numbering X n)

/-- **Left and right.**  With both strands running down, the first of the two short arcs that arrive
at a crossing is on the left: the next end counterclockwise is one at which a strand leaves.  The
second is on the right: the next end counterclockwise is the other one at which a strand arrives. -/
theorem out_rot_inDart_shortArc (i : Fin n) (k : Fin 2) :
    X.orientation.out (X.code.rot (inDart X (shortArc X ν (i, k)))) = decide (k = 0) := by
  set w := X.code.oddOver (ν i).1 with hw
  obtain ⟨x₀, x₁, hloc⟩ : ∃ x₀ x₁, ∀ j, X.orientation.out ((ν i).1, j) = localOut x₀ x₁ j :=
    ⟨_, _, out_eq_localOut X.code X.orientation (ν i).1⟩
  have hs : IsPositiveAt X ν i ↔ ((x₀ == x₁) != w) = true := by
    rw [IsPositiveAt, PD.sign, hloc, hloc]
    change (if ((x₀ == x₁) != w) = true then (1 : ℤ) else -1) = 1 ↔ _
    cases (x₀ == x₁) != w <;> decide
  have hin : ∀ b, X.orientation.out (X.code.rot (pdInDart X.code X.orientation ((ν i).1, b))) =
      localOut x₀ x₁ ((if localOut x₀ x₁ (strandSlot w b) = true then strandSlot w b + 2
        else strandSlot w b) + 1) := fun b => by
    unfold pdInDart
    simp only [hloc, ← hw]
    split_ifs <;> exact hloc _
  have key : ∀ (w x₀ x₁ : Bool) (k : Fin 2),
      let b := if ((x₀ == x₁) != w) = true then k == 1 else k == 0
      localOut x₀ x₁ ((if localOut x₀ x₁ (strandSlot w b) = true then strandSlot w b + 2
        else strandSlot w b) + 1) = decide (k = 0) := by decide
  have hb : (shortArc X ν (i, k)).2 =
      if ((x₀ == x₁) != w) = true then k == 1 else k == 0 := if_congr hs rfl rfl
  refine Eq.trans ?_ (key w x₀ x₁ k)
  rw [← hb, ← hin]
  rfl

/-- **A virtual knot is one cycle of short arcs.**  The matrix `P` is that of a permutation with a
single cycle through all short arcs. -/
theorem exists_cycle (R : Type*) [CommRing R] (hX : X.code.numComponentsB = 1) :
    ∃ σ : Perm (Fin n × Fin 2), σ.IsCycleOn Set.univ ∧ successorMatrix X ν = σ.permMatrix R := by
  set τ := (Arrow.diagramCode X).nxt with hτ
  let e : Fin n × Fin 2 ≃ X.Passage := Equiv.ofBijective _ (bijective_shortArc X ν)
  have hone : Subsingleton (Quotient (Perm.SameCycle.setoid τ)) := by
    have h := card_cycles X
    rw [hX, numCycles_eq_natCard, ← hτ] at h
    exact Finite.card_le_one_iff_subsingleton.1 (by omega)
  refine ⟨e.trans (τ.trans e.symm), ⟨(e.trans (τ.trans e.symm)).bijective.bijOn_univ,
    fun j _ k _ => ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ : τ.SameCycle (e j) (e k) := Quotient.exact (hone.elim _ _)
    refine ⟨m, (DFunLike.congr_fun (map_zpow e.symm.permCongrHom τ m) j).symm.trans ?_⟩
    change e.symm ((τ ^ m) (e j)) = k
    rw [hm, Equiv.symm_apply_apply]
  · ext j k
    refine Eq.trans (if_congr ((Alexander.joinedTo_iff X _ _).trans ?_) rfl rfl)
      (PEquiv.toMatrix_apply _ _ _).symm
    change τ (e j) = e k ↔ k ∈ some (e.symm (τ (e j)))
    rw [Option.mem_some_iff, Equiv.symm_apply_eq]

/-- **The generalised Alexander polynomial of a virtual knot** with a classical crossing is
`det (M - P)` in every numbering. -/
theorem generalizedAlexanderPolynomial_eq_det {R : Type*} [CommRing R]
    (hX : X.code.numComponentsB = 1) (hn : 0 < n) (s t : Rˣ) :
    X.generalizedAlexanderPolynomial s t = (crossingBlocks X ν s t - successorMatrix X ν).det := by
  have h := card_cycles X
  have : Nonempty (Quotient (Perm.SameCycle.setoid (Arrow.diagramCode X).nxt)) :=
    ⟨Quotient.mk _ (ν ⟨0, hn⟩, true)⟩
  have hpos := Nat.card_pos (α := Quotient (Perm.SameCycle.setoid (Arrow.diagramCode X).nxt))
  rw [hX, numCycles_eq_natCard] at h
  rw [det_crossingBlocks_sub_successorMatrix, OrientedDiagram.generalizedAlexanderPolynomial,
    if_pos (by omega)]

end Checks.ShortArcs
