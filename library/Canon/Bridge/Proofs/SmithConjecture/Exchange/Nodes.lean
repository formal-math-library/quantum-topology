/-
The selected pieces of the arcs of one pattern.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Loci
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Pieces

/-!
# Selected pieces

A colour whose jumps are a set of crossings selects the pieces of the arcs where it is one. Their
nodes are the selected ends and the crossings of the set, and along each arc these nodes bound the
pieces in pairs. Weights mod 2 of the nodes that are equal at the two nodes of each piece give a
step function along each arc that vanishes off the selected pieces.

## Main definitions

* `SmithConjecture.Exchange.nodesIn`, `SmithConjecture.Exchange.pieceEnd`: nodes and pieces.
* `SmithConjecture.Exchange.nodePoint`: where a node lies.
* `SmithConjecture.Exchange.weightEnd`, `SmithConjecture.Exchange.weightJump`: steps of weights.

## Main results

* `SmithConjecture.Exchange.IsColour.pieceEnd_spec`: pieces have two different nodes.
* `SmithConjecture.Exchange.IsColour.before_weight`,
  `SmithConjecture.Exchange.IsColour.weight_pieceEnd`: weights and steps.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

/-- A node: an end of an arc or a crossing. -/
abbrev Node (V : Type*) := (Finset V × ℤ) ⊕ ArcPair V

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {F : Finset V} {x y : Finset V × ℤ} {γ : Finset (ArcPair V)}
  {a : Finset V × ℤ → ZMod 2} {c : ArcPair V} {n : Node V}

/-- Equality of pairs of arcs is decidable. -/
local instance : DecidableEq (ArcPair V) := inferInstance

/-- The end that stands for the arc at a point. -/
def arcRep (P : K.Pattern) (F : Finset V) (x : Finset V × ℤ) : Finset V × ℤ :=
  if (F, x) ∈ P.arcs then x else P.partner F x

/-- The end that stands for the arc at a node. -/
def nodeRep (P : K.Pattern) (F : Finset V) : Node V → Finset V × ℤ :=
  Sum.elim (arcRep P F) fun c => c.2.1

/-- The height of a node on the arc at `y`. -/
def nodeKey (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (y : Finset V × ℤ) : Node V → ℝ :=
  Sum.elim (fun x => if x = y then 0 else 1) (meetParam P t Q s)

/-- The nodes on the arc at `y`. -/
def arcNodes (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (γ : Finset (ArcPair V)) (a : Finset V × ℤ → ZMod 2) (F : Finset V) (y : Finset V × ℤ) :
    Finset (Node V) :=
  ({x ∈ ({y, P.partner F y} : Finset _) | a x = 1}).disjSum {c ∈ onChord P t Q s F y | c ∈ γ}

/-- The nodes in a triangle. -/
def nodesIn (P : K.Pattern) (γ : Finset (ArcPair V)) (a : Finset V × ℤ → ZMod 2) (F : Finset V) :
    Finset (Node V) :=
  ({x ∈ P.pts | x.1 ⊆ F ∧ a x = 1}).disjSum {c ∈ γ | c.1 = F}

/-- The other node of the piece at a node. -/
def pieceEnd (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (γ : Finset (ArcPair V)) (a : Finset V × ℤ → ZMod 2) (F : Finset V) (n : Node V) : Node V :=
  pairUp (arcNodes P t Q s γ a F (nodeRep P F n)) (nodeKey P t Q s (nodeRep P F n)) n

/-- Where a node lies. -/
def nodePoint (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ) :
    Node V → V → ℝ :=
  Sum.elim (fun x => location x.1 (t x)) (meetPoint P t Q s)

/-- The step of weights at the ends. -/
def weightEnd (a : Finset V × ℤ → ZMod 2) (W : Node V → ZMod 2) (x : Finset V × ℤ) : ZMod 2 :=
  a x * W (Sum.inl x)

/-- The step of weights at the crossings. -/
def weightJump (γ : Finset (ArcPair V)) (W : Node V → ZMod 2) (c : ArcPair V) : ZMod 2 :=
  jumpOf γ c * W (Sum.inr c)

/-- The end that stands for an arc is one of its ends. -/
theorem arcRep_spec (hi : P.IsIncidence F x) :
    (F, arcRep P F x) ∈ P.arcs ∧ (x = arcRep P F x ∨ x = P.partner F (arcRep P F x)) := by
  unfold arcRep
  split_ifs with h
  · exact ⟨h, Or.inl rfl⟩
  · exact ⟨(Pattern.mem_arcs_partner_iff hi).2 h, Or.inr hi.partner_partner.symm⟩

/-- The ends of an arc have its representative. -/
theorem arcRep_eq (hy : (F, y) ∈ P.arcs) (hx : x = y ∨ x = P.partner F y) : arcRep P F x = y := by
  have hi := isIncidence_of_mem_arcs hy
  rcases hx with rfl | rfl
  · exact if_pos hy
  · rw [arcRep, if_neg ((Pattern.mem_arcs_partner_iff hi.partner).1 (by rwa [hi.partner_partner])),
      hi.partner_partner]

/-- A node of a triangle is one of its arc. -/
theorem mem_nodesIn_iff (hγ : γ ⊆ crossings P t Q s) :
    n ∈ nodesIn P γ a F ∧ F ∈ K.triangles ↔
      (F, nodeRep P F n) ∈ P.arcs ∧ n ∈ arcNodes P t Q s γ a F (nodeRep P F n) := by
  rcases n with x | c
  · simp only [nodesIn, arcNodes, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, nodeRep, Sum.elim_inl]
    constructor
    · rintro ⟨⟨hx, hxF, ha⟩, hF⟩
      exact ⟨(arcRep_spec ⟨hF, hx, hxF⟩).1, (arcRep_spec ⟨hF, hx, hxF⟩).2, ha⟩
    · rintro ⟨hr, hx, ha⟩
      have hi := isIncidence_of_mem_arcs hr
      rcases hx with e | e <;> rw [e]
      exacts [⟨⟨hi.2.1, hi.2.2, e ▸ ha⟩, hi.1⟩, ⟨⟨hi.partner.2.1, hi.partner.2.2, e ▸ ha⟩, hi.1⟩]
  · simp only [nodesIn, arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, nodeRep, Sum.elim_inr,
      mem_onChord]
    constructor
    · rintro ⟨⟨hc, rfl⟩, -⟩
      exact ⟨(mem_crossings.1 (hγ hc)).2.2.1, ⟨hγ hc, rfl, trivial⟩, hc⟩
    · rintro ⟨hr, ⟨-, hF, -⟩, hc⟩
      exact ⟨⟨hc, hF⟩, (isIncidence_of_mem_arcs hr).1⟩

/-- The nodes of an arc have it as their arc. -/
theorem nodeRep_eq (hy : (F, y) ∈ P.arcs) (hn : n ∈ arcNodes P t Q s γ a F y) :
    nodeRep P F n = y := by
  rcases n with x | c
  · simp only [arcNodes, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hn
    exact arcRep_eq hy hn.1
  · simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, mem_onChord] at hn
    exact hn.1.2.2

/-- The nodes of an arc are at different heights in the unit interval. -/
theorem nodeKey_injOn (h : Setting P t Q s) (hy : (F, y) ∈ P.arcs) :
    Set.InjOn (nodeKey P t Q s y) (arcNodes P t Q s γ a F y) := by
  have hi := isIncidence_of_mem_arcs hy
  have inner : ∀ {d}, Sum.inr d ∈ arcNodes P t Q s γ a F y →
      meetParam P t Q s d ∈ Set.Ioo (0 : ℝ) 1 ∧ d ∈ crossings P t Q s ∧ d.1 = F ∧ d.2.1 = y := by
    intro d hd
    simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, mem_onChord] at hd
    exact ⟨(h.meet_spec hd.1.1).1, hd.1⟩
  rintro (u | u) hu (v | v) hv e
  · simp only [Finset.mem_coe, arcNodes, Finset.inl_mem_disjSum, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu.1 with rfl | rfl <;> rcases hv.1 with rfl | rfl <;>
      simp [nodeKey, hi.partner_ne] at e ⊢
  · have := (inner hv).1
    rw [← show nodeKey P t Q s y (Sum.inl u) = meetParam P t Q s v from e] at this
    simp only [nodeKey, Sum.elim_inl] at this
    split_ifs at this <;> simp at this
  · have := (inner hu).1
    rw [show meetParam P t Q s u = nodeKey P t Q s y (Sum.inl v) from e] at this
    simp only [nodeKey, Sum.elim_inl] at this
    split_ifs at this <;> simp at this
  · obtain ⟨-, h₁, h₂, h₃⟩ := inner hu
    obtain ⟨-, k₁, k₂, k₃⟩ := inner hv
    exact congrArg Sum.inr (h.meetParam_inj h₁ k₁ (h₂.trans k₂.symm) (h₃.trans k₃.symm) e)

/-- A node lies on its arc at its height. -/
theorem nodePoint_eq (hy : (F, y) ∈ P.arcs) (hn : n ∈ arcNodes P t Q s γ a F y) :
    nodePoint P t Q s n = onArc P t F y (nodeKey P t Q s y n) := by
  rcases n with x | c
  · simp only [arcNodes, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hn
    funext v
    rcases hn.1 with rfl | rfl
    · simp [nodePoint, nodeKey, onArc]
    · simp [nodePoint, nodeKey, onArc, (isIncidence_of_mem_arcs hy).partner_ne]
  · simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, mem_onChord] at hn
    simp [nodePoint, nodeKey, meetPoint, hn.1.2.1, hn.1.2.2]

/-- Weights of the nodes below a crossing make the step of the weights. -/
theorem sum_nodes_below (h : Setting P t Q s) (hy : (F, y) ∈ P.arcs) (W : Node V → ZMod 2)
    (hc : c ∈ onChord P t Q s F y) :
    ∑ n ∈ arcNodes P t Q s γ a F y with nodeKey P t Q s y n < meetParam P t Q s c, W n =
      before P t Q s (weightEnd a W) (weightJump γ W) c := by
  obtain ⟨hcc, hcF, hcy⟩ := mem_onChord.1 hc
  have hne := (isIncidence_of_mem_arcs hy).partner_ne
  obtain ⟨h0, h1⟩ := (h.meet_spec hcc).1
  rw [Finset.sum_filter, arcNodes, Finset.sum_disjSum, before, hcF, hcy]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_filter, Finset.sum_pair hne.symm]
    simp only [nodeKey, Sum.elim_inl, if_true, h0, if_neg hne, not_lt.2 h1.le, if_false, ite_self,
      add_zero, weightEnd]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a y) with e | e <;> simp [e]
  · rw [Finset.sum_filter (s := onChord P t Q s F y), Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [weightJump, jumpOf]
    by_cases h₁ : meetParam P t Q s d < meetParam P t Q s c <;>
      by_cases h₂ : d ∈ γ <;> simp [nodeKey, h₁, h₂]

/-- All weights of the nodes of an arc make the change of the step. -/
theorem sum_nodes (hy : (F, y) ∈ P.arcs) (W : Node V → ZMod 2) :
    ∑ n ∈ arcNodes P t Q s γ a F y, W n = weightEnd a W y + weightEnd a W (P.partner F y) +
      ∑ d ∈ onChord P t Q s F y, weightJump γ W d := by
  rw [arcNodes, Finset.sum_disjSum, Finset.sum_filter,
    Finset.sum_pair (isIncidence_of_mem_arcs hy).partner_ne.symm, Finset.sum_filter]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun d _ => ?_)
  · simp only [weightEnd]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a y) with e | e <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a (P.partner F y)) with e' | e' <;>
        simp [e, e']
  · simp only [weightJump, jumpOf]
    split_ifs <;> simp

omit [LinearOrder V] in
/-- The step of the constant weight is the colour. -/
theorem weightEnd_one (a : Finset V × ℤ → ZMod 2) : weightEnd a (fun _ => 1) = a :=
  funext fun _ => mul_one _

/-- The jumps of the constant weight are the set of crossings. -/
theorem weightJump_one (γ : Finset (ArcPair V)) : weightJump γ (fun _ => 1) = jumpOf γ :=
  funext fun _ => mul_one _

variable (h : Setting P t Q s) (ha : IsColour P t Q s a (jumpOf γ)) (hy : (F, y) ∈ P.arcs)

include ha hy in
/-- An arc has an even number of nodes. -/
theorem IsColour.even_arcNodes : Even (arcNodes P t Q s γ a F y).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← nsmul_one, ← Finset.sum_const,
    sum_nodes hy fun _ => (1 : ZMod 2), weightEnd_one, weightJump_one, ha F y hy]
  have solve : ∀ p q : ZMod 2, p + (p + q) + q = 0 := by decide
  exact solve _ _

include h hy in
/-- The parity of the nodes below a crossing is the colour there. -/
theorem rank_cast (hc : c ∈ onChord P t Q s F y) :
    (rankBelow (arcNodes P t Q s γ a F y) (nodeKey P t Q s y) (meetParam P t Q s c) : ZMod 2) =
      before P t Q s a (jumpOf γ) c := by
  rw [rankBelow, ← nsmul_one, ← Finset.sum_const, sum_nodes_below h hy (fun _ => (1 : ZMod 2)) hc,
    weightEnd_one, weightJump_one]

variable {W : Node V → ZMod 2}

include h ha in
/-- **Pieces have two different nodes.** -/
theorem IsColour.pieceEnd_spec (hγ : γ ⊆ crossings P t Q s) (hF : F ∈ K.triangles)
    (hn : n ∈ nodesIn P γ a F) :
    pieceEnd P t Q s γ a F n ∈ nodesIn P γ a F ∧
      nodeRep P F (pieceEnd P t Q s γ a F n) = nodeRep P F n ∧
        pieceEnd P t Q s γ a F (pieceEnd P t Q s γ a F n) = n ∧
          pieceEnd P t Q s γ a F n ≠ n := by
  obtain ⟨hy, hn⟩ := (mem_nodesIn_iff hγ).1 ⟨hn, hF⟩
  have hkey := nodeKey_injOn (γ := γ) (a := a) h hy
  have hev := ha.even_arcNodes hy
  have hm := (pairUp_spec hkey hev hn).1
  have hrep : nodeRep P F (pieceEnd P t Q s γ a F n) = nodeRep P F n := nodeRep_eq hy hm
  obtain ⟨h₁, h₂⟩ := pairUp_pairUp hkey hev hn
  refine ⟨((mem_nodesIn_iff hγ).2 ⟨hrep ▸ hy, hrep ▸ hm⟩).1, hrep, ?_, h₂⟩
  rw [pieceEnd, hrep]
  exact h₁

include h ha hy in
/-- **The step of weights equal on pieces**: it has the values at both ends, vanishes off the
selected pieces and next to the crossings of weight zero. -/
theorem IsColour.before_weight
    (hW : ∀ n ∈ arcNodes P t Q s γ a F y, W (pieceEnd P t Q s γ a F n) = W n) :
    weightEnd a W (P.partner F y) = weightEnd a W y + ∑ d ∈ onChord P t Q s F y, weightJump γ W d ∧
      ∀ d ∈ onChord P t Q s F y,
        (before P t Q s a (jumpOf γ) d = 0 →
          before P t Q s (weightEnd a W) (weightJump γ W) d = 0) ∧
        (d ∈ γ → W (Sum.inr d) = 0 →
          before P t Q s (weightEnd a W) (weightJump γ W) d = 0) := by
  have hkey := nodeKey_injOn (γ := γ) (a := a) h hy
  have hev := ha.even_arcNodes hy
  have hW' : ∀ n ∈ arcNodes P t Q s γ a F y,
      W (pairUp (arcNodes P t Q s γ a F y) (nodeKey P t Q s y) n) = W n := fun n hn => by
    simpa [pieceEnd, nodeRep_eq hy hn] using hW n hn
  refine ⟨?_, fun d hd => ⟨fun h0 => ?_, fun hdγ h0 => ?_⟩⟩
  · have e := sum_all hkey hev W hW'
    rw [sum_nodes hy] at e
    have solve : ∀ p q r : ZMod 2, p + q + r = 0 → q = p + r := by decide
    exact solve _ _ _ e
  · rw [← sum_nodes_below h hy W hd]
    refine sum_below_even hkey hev W hW' (ZMod.natCast_eq_zero_iff_even.1 ?_)
    rw [rank_cast h hy hd, h0]
  · have hn : Sum.inr d ∈ arcNodes P t Q s γ a F y :=
      Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hd, hdγ⟩)
    rw [← sum_nodes_below h hy W hd,
      show meetParam P t Q s d = nodeKey P t Q s y (Sum.inr d) from rfl,
      sum_below_node hkey hev W hW' hn, h0, ite_self]

include h ha hy in
/-- Weights whose step changes by them and vanishes off the selected pieces are equal on pieces. -/
theorem IsColour.weight_pieceEnd
    (hend : weightEnd a W (P.partner F y) =
      weightEnd a W y + ∑ d ∈ onChord P t Q s F y, weightJump γ W d)
    (hoff : ∀ d ∈ onChord P t Q s F y, d ∈ γ → before P t Q s a (jumpOf γ) d = 0 →
      before P t Q s (weightEnd a W) (weightJump γ W) d = 0)
    (hn : n ∈ arcNodes P t Q s γ a F y) : W (pieceEnd P t Q s γ a F n) = W n := by
  have hkey := nodeKey_injOn (γ := γ) (a := a) h hy
  have hev := ha.even_arcNodes hy
  rw [pieceEnd, nodeRep_eq hy hn]
  refine (pairUp_invariant_iff hkey hev W).2 ⟨fun m hm he => ?_, ?_⟩ n hn
  · rcases m with x | d
    · simp only [arcNodes, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm.1 with rfl | rfl
      · refine Finset.sum_eq_zero fun v hv => absurd (Finset.mem_filter.1 hv).2 (not_lt.2 ?_)
        obtain ⟨hv, -⟩ := Finset.mem_filter.1 hv
        simp only [nodeKey, Sum.elim_inl, if_true]
        rcases v with v | v
        · simp only [Sum.elim_inl]
          split_ifs <;> norm_num
        · simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, mem_onChord] at hv
          exact (h.meet_spec hv.1.1).1.1.le
      · -- the far end is the highest node
        exfalso
        have hmem : Sum.inl (P.partner F y) ∈ arcNodes P t Q s γ a F y :=
          Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨by simp, hm.2⟩)
        have htop : ∀ v ∈ arcNodes P t Q s γ a F y, v ≠ Sum.inl (P.partner F y) →
            nodeKey P t Q s y v < nodeKey P t Q s y (Sum.inl (P.partner F y)) := by
          intro v hv hne
          simp only [nodeKey, Sum.elim_inl, if_neg (isIncidence_of_mem_arcs hy).partner_ne]
          rcases v with v | v
          · simp only [arcNodes, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hv
            rcases hv.1 with rfl | rfl
            · simp
            · exact absurd rfl hne
          · simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, mem_onChord] at hv
            exact (h.meet_spec hv.1.1).1.2
        have e : rankBelow (arcNodes P t Q s γ a F y) (nodeKey P t Q s y)
            (nodeKey P t Q s y (Sum.inl (P.partner F y))) + 1 =
              (arcNodes P t Q s γ a F y).card := by
          rw [rankBelow, ← Finset.card_erase_add_one hmem]
          congr 2
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun hv => ⟨fun e => hv.2.ne (congrArg _ e), hv.1⟩,
            fun hv => ⟨hv.2, htop v hv.2 hv.1⟩⟩
        rw [← e, Nat.even_add_one] at hev
        exact hev he
    · simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter] at hm
      rw [show nodeKey P t Q s y (Sum.inr d) = meetParam P t Q s d from rfl] at he ⊢
      rw [sum_nodes_below h hy W hm.1]
      exact hoff d hm.1 hm.2 (by rw [← rank_cast h hy hm.1, ZMod.natCast_eq_zero_iff_even.2 he])
  · rw [sum_nodes hy, hend]
    have solve : ∀ p r : ZMod 2, p + (p + r) + r = 0 := by decide
    exact solve _ _

end SmithConjecture.Exchange
