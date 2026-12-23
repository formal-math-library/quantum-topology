/-
Admissible configurations of the half space without fusion multiplicities.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.LatticeEnds

/-!
# Configurations without fusion multiplicities

The configurations of the Walker–Wang model on the half space label the edges and hold a splitting
at each node. When three labels have at most one splitting, an admissible configuration of a finite
volume is given by the labels of its edges, and the labels that occur are those that can be fused
at every node.

## Main results

* `ChecksEdgeLabels.isAdmissibleAt_iff`: admissibility at a node is one equation.
* `ChecksEdgeLabels.existsUnique_isAdmissibleAt_iff`: the labels of the edges extend to an
  admissible configuration in exactly one way when they can be fused at every node, and in no way
  otherwise.
-/

open HigherFusion.WalkerWang

namespace ChecksEdgeLabels

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  {X : Finset Site}

/-- The ends `r`, `a`, `b` of a node in the order in which its splitting is read: the odd end
first, the two others counterclockwise after it. -/
def IsOddFirst (x : Node) (t : End × End × End) : Prop :=
  t.1 ∈ S.ends x ∧ t.2.1 ∈ S.ends x ∧ t.2.2 ∈ S.ends x ∧
    S.IsCounterclockwise (S.endVec t.1) (S.endVec t.2.1) (S.endVec t.2.2) ∧
    S.leaves t.2.1 = S.leaves t.2.2 ∧ S.leaves t.1 ≠ S.leaves t.2.1

/-- The labels of the three edges at a node, the two parts first and the whole last. -/
noncomputable def nodeLabels (c : ∀ x : X, Fin (localDim T x)) (x : Node) (t : End × End × End) :
    M × M × M :=
  if S.leaves t.1 then (flowLabel S T c (endEdge x t.2.1), flowLabel S T c (endEdge x t.2.2),
    flowLabel S T c (endEdge x t.1))
  else (flowLabel S T c (endEdge x t.2.2), flowLabel S T c (endEdge x t.2.1),
    flowLabel S T c (endEdge x t.1))

/-- A configuration is admissible at a node when the node holds a splitting of these labels. -/
theorem isAdmissibleAt_iff (c : ∀ x : X, Fin (localDim T x)) {x : Node} {t : End × End × End}
    (ht : IsOddFirst S x t) :
    IsAdmissibleAt S T c x ↔
      ∃ s, nodeState T c x = some s ∧ (s.1, s.2.1, s.2.2.1) = nodeLabels S T c x t := by
  refine exists_congr fun s => and_congr_right fun _ =>
    ⟨fun h => ?_, fun h r a b hr ha hb h₁ h₂ h₃ => ?_⟩
  · exact h _ _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
  · obtain rfl : t = (r, a, b) := (S.existsUnique_odd_end x).unique ht ⟨hr, ha, hb, h₁, h₂, h₃⟩
    exact h

/-- The labels at a node depend on the edges only. -/
theorem nodeLabels_congr {c c' : ∀ x : X, Fin (localDim T x)}
    (h : ∀ (e : Edge) (he : Sum.inl e ∈ X), c' ⟨_, he⟩ = c ⟨_, he⟩) (x : Node)
    (t : End × End × End) : nodeLabels S T c' x t = nodeLabels S T c x t := by
  have hf : ∀ e, flowLabel S T c' e = flowLabel S T c e := fun e => by
    unfold flowLabel
    split_ifs with he hf
    · simp only [stateOn, h e he]
    · simp only [stateOn, h e he]
    · rfl
  simp only [nodeLabels, hf]

/-- Without fusion multiplicities the admissible configurations of a finite volume are those of
the labels of its edges: labels of the edges, here those of a configuration `c`, extend to an
admissible configuration in exactly one way if at every node the three labels have a splitting,
and in no way otherwise. -/
theorem existsUnique_isAdmissibleAt_iff (hN : ∀ a b u, Subsingleton (T.V a b u))
    (c : ∀ x : X, Fin (localDim T x)) :
    (∃! c' : ∀ x : X, Fin (localDim T x),
        (∀ (e : Edge) (he : Sum.inl e ∈ X), c' ⟨_, he⟩ = c ⟨_, he⟩) ∧
          ∀ x : Node, Sum.inr x ∈ X → IsAdmissibleAt S T c' x) ↔
      ∀ x : Node, Sum.inr x ∈ X → ∀ t, IsOddFirst S x t →
        Nonempty (T.V (nodeLabels S T c x t).1 (nodeLabels S T c x t).2.1
          (nodeLabels S T c x t).2.2) := by
  constructor
  · rintro ⟨c', ⟨he, hc'⟩, -⟩ x hx t ht
    obtain ⟨⟨a, b, u, v⟩, -, hs⟩ := (isAdmissibleAt_iff S T c' ht).1 (hc' x hx)
    rw [nodeLabels_congr S T he] at hs
    rw [← hs]
    exact ⟨v⟩
  · intro h
    choose t ht using fun x => (S.existsUnique_odd_end x).exists
    let v := fun x : {x : Node // Sum.inr x ∈ X} => (h x.1 x.2 (t x.1) (ht x.1)).some
    let c₀ : ∀ x : X, Fin (localDim T x) := fun y => match y with
      | ⟨Sum.inl e, he⟩ => c ⟨Sum.inl e, he⟩
      | ⟨Sum.inr x, hx⟩ => Fintype.equivFin (SiteState T (Sum.inr x)) ⟨_, _, _, v ⟨x, hx⟩⟩
    have hc₀ : ∀ (e : Edge) (he : Sum.inl e ∈ X), c₀ ⟨_, he⟩ = c ⟨_, he⟩ := fun _ _ => rfl
    refine ⟨c₀, ⟨hc₀, fun x hx => ?_⟩, fun c' ⟨he, hc'⟩ => funext fun y => ?_⟩
    · refine (isAdmissibleAt_iff S T c₀ (ht x)).2 ⟨⟨_, _, _, v ⟨x, hx⟩⟩, ?_, ?_⟩
      · rw [nodeState, dif_pos hx]
        exact congrArg some (Equiv.symm_apply_apply _ _)
      · rw [nodeLabels_congr S T hc₀]
    · obtain ⟨e | x, hy⟩ := y
      · exact he e hy
      · obtain ⟨⟨a, b, u, w⟩, hs, hs'⟩ := (isAdmissibleAt_iff S T c' (ht x)).1 (hc' x hy)
        rw [nodeLabels_congr S T he] at hs'
        rw [nodeState, dif_pos hy] at hs
        have hw : (⟨a, b, u, w⟩ : Σ a b u, T.V a b u) = ⟨_, _, _, v ⟨x, hy⟩⟩ := by
          generalize v ⟨x, hy⟩ = v'
          revert v'
          rw [← hs']
          exact fun v' => by rw [Subsingleton.elim w v']
        refine (Fintype.equivFin (SiteState T (Sum.inr x))).symm.injective ?_
        exact ((Option.some.inj hs).trans hw).trans (Equiv.symm_apply_apply _ _).symm

end ChecksEdgeLabels
