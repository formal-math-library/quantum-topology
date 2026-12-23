/-
Planarity of a crossing added to a tangle code, and of the arcs of the closures of a tangle code.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Detach
import Canon.Lemmas.Diagram.LastCrossing
import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.Tangle.Pieces
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Planarity of the pairings of rational tangle diagrams

The diagrams of rational tangles (`Canon/Diagram/RationalTangle.lean`) are built from a diagram
without crossings by adding crossings between two neighbouring end points.  This file proves that
the pairing of the darts so obtained can be drawn in the strip when the pairing before could, in
the form in which the code `TangleB.PD` of a tangle diagram asks for it: the condition
`TangleB.PD.IsPlanar` on the pairing alone.  Moreover the arcs that remain when the four end
points of a tangle code are joined in two pairs of neighbours satisfy Euler's count of the faces,
so they are the arcs of a link diagram in the plane.

Planarity is carried in the form "every rational one-cycle has a face potential"
(`CombinatorialMapB.HasFacePotentials`), for the combinatorial map of a tangle code on the
sphere, the region outside the strip being contracted to a vertex about which the end points
follow each other.  A crossing added between two neighbouring end points is first a piece of its
own, then joined to one end point (a connected sum of two spheres) and to the next one inside the
face between the two end points; joining two neighbouring end points closes a corner of a face.
All three steps keep the face potentials (`Canon/Lemmas/CombinatorialMap/EdgeSurgery.lean`).

## Main results

* `TangleB.PD.isPlanar_iff_hasFacePotentials`: planar pairings in terms of one-cycles and face
  potentials.
* `Diagram.hasFacePotentials_detach_detach_extendEdge`: a crossing added at two neighbouring end
  points.
* `Diagram.isPlanar_detach_detach_extendEdge`: a crossing added at two neighbouring end points of
  a planar pairing with four end points gives a planar pairing;
  `Diagram.isPlanar_detach_detach_extendEdge_right`,
  `Diagram.isPlanar_detach_detach_extendEdge_top`: the crossings added on the right and on top.
* `Diagram.faceCount_eq_of_hasFacePotentials`: face potentials give Euler's count of the faces
  for the arcs between the crossings of a link code.
* `Diagram.hasFacePotentials_of_closure`, `Diagram.faceCount_eq_of_closure`: the arcs of a
  closure of a tangle code with four end points.
-/

open CombinatorialMapB

namespace TangleB

namespace PD

/-- A pairing of the darts of `n` crossings and of `a` bottom and `b` top end points is planar
exactly when every rational one-cycle of its combinatorial map on the sphere, the region outside
the strip being contracted to a vertex, has a face potential. -/
theorem isPlanar_iff_hasFacePotentials {n a b : ℕ}
    {edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)}
    (h1 : ∀ d, edge (edge d) = d) (h2 : ∀ d, edge d ≠ d) :
    PD.IsPlanar edge ↔ CombinatorialMapB.HasFacePotentials (rotPerm n a b) edge :=
  (RawPD.isPlanar_iff ⟨n, edge, h1, h2, fun _ => false, 0⟩).symm.trans
    ((RawPD.isPlanar_iff_euler ⟨n, edge, h1, h2, fun _ => false, 0⟩).trans
      (hasFacePotentials_iff_euler _ _ h1 h2).symm)

/-- About a crossing the turn goes from each end to the next one counterclockwise. -/
theorem rotPerm_apply_inl (n a b : ℕ) (x : Fin n × ZMod 4) :
    rotPerm n a b (Sum.inl x) = Sum.inl (x.1, x.2 + 1) := by
  have h : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide
  exact congrArg (fun j => Sum.inl (x.1, j)) (h x.2)

/-- About the region outside the strip the turn goes from each end point to the one before it on
the boundary. -/
theorem rotPerm_apply_inr (n : ℕ) {a b : ℕ} (p : Fin a ⊕ Fin b) :
    rotPerm n a b (Sum.inr p) =
      Sum.inr ((boundaryEquiv a b).symm ((finRotate (a + b)).symm (boundaryEquiv a b p))) :=
  rfl

end PD

end TangleB

namespace Diagram

/-- **A crossing added at two neighbouring end points**, for the pairing alone.  Let `σ` pair the
darts of `n` crossings and four end points, and let `ρ` and `ρ'` be rotations of these darts and
of the darts with one crossing more: both turn about the crossings, and they agree on the end
points.  Suppose that the one-cycles of `ρ`, `σ` have face potentials.  Pair the four darts of
the new crossing by `κ`, in a way that can be drawn in the plane; then join the end point `b₁`
to the dart `i₁` of the new crossing and the end point `b₂` to its dart `i₂`.  If `b₂` comes next
after `b₁` in the rotation, `i₁` next after `i₂`, and `i₁`, `i₂` are not paired by `κ`, then the
one-cycles of `ρ'` and the new pairing have face potentials. -/
theorem hasFacePotentials_detach_detach_extendEdge {n : ℕ}
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hσ : ∀ d, σ (σ d) = d) (hσ' : ∀ d, σ d ≠ d)
    (ρ : Equiv.Perm ((Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)))
    (ρ' : Equiv.Perm ((Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)))
    (hρl : ∀ x, ρ (Sum.inl x) = Sum.inl (x.1, x.2 + 1))
    (hρ'l : ∀ x, ρ' (Sum.inl x) = Sum.inl (x.1, x.2 + 1))
    (hρr : ∀ p, ∃ q, ρ (Sum.inr p) = Sum.inr q ∧ ρ' (Sum.inr p) = Sum.inr q)
    {κ : ZMod 4 → ZMod 4} (hκ : ∀ i, κ (κ i) = i) (hκ' : ∀ i, κ i ≠ i)
    (hκP : HasFacePotentials (fun i : ZMod 4 => i + 1) κ) {b₁ b₂ : Fin 2 ⊕ Fin 2}
    {i₁ i₂ : ZMod 4} (hi : i₂ + 1 = i₁) (hκi : κ i₂ ≠ i₁) (hb : ρ (Sum.inr b₁) = Sum.inr b₂)
    (hbb : b₁ ≠ b₂) (h : HasFacePotentials ρ σ) :
    HasFacePotentials ρ' (detach (detach (extendEdge σ κ) (Sum.inr b₁) (Sum.inl (Fin.last n, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last n, i₂))) := by
  -- the code before the new crossing is joined to the end points
  have he0 : ∀ d, extendEdge σ κ (extendEdge σ κ d) = d := extendEdge_extendEdge hσ hκ
  have hne0 : ∀ d, extendEdge σ κ d ≠ d := extendEdge_ne hσ' hκ'
  have hext : ∀ x, extendEdge σ κ (lastCrossingEquiv x) = lastCrossingEquiv (Sum.map σ κ x) := by
    intro x
    show joinLastCrossing (Sum.map σ κ (splitLastCrossing (joinLastCrossing x))) =
      joinLastCrossing (Sum.map σ κ x)
    rw [splitLastCrossing_joinLastCrossing]
  have h0 : HasFacePotentials ρ' (extendEdge σ κ) := by
    refine (h.sumMap hκP).of_equiv lastCrossingEquiv (fun x => ?_) hext
    rcases x with (⟨c, i⟩ | p) | i
    · show ρ' (Sum.inl (c.castSucc, i)) = joinLastCrossing (Sum.inl (ρ (Sum.inl (c, i))))
      rw [hρ'l, hρl]
      rfl
    · show ρ' (Sum.inr p) = joinLastCrossing (Sum.inl (ρ (Sum.inr p)))
      obtain ⟨q, hq, hq'⟩ := hρr p
      rw [hq, hq']
      rfl
    · show ρ' (Sum.inl (Fin.last _, i)) = joinLastCrossing (Sum.inr (i + 1))
      rw [hρ'l]
      rfl
  -- the new crossing is a piece of its own
  set χ : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℚ :=
    Sum.elim (fun x => if x.1 = Fin.last n then 1 else 0) (fun _ => 0) with hχ
  have hχl : ∀ i : ZMod 4, χ (Sum.inl (Fin.last n, i)) = 1 := fun i => if_pos rfl
  have hχr : ∀ p : Fin 2 ⊕ Fin 2, χ (Sum.inr p) = 0 := fun p => rfl
  have hχρ : ∀ d, χ (ρ' d) = χ d := by
    rintro (x | p)
    · rw [hρ'l]
      rfl
    · obtain ⟨q, -, hq'⟩ := hρr p
      rw [hq', hχr, hχr]
  have hχj : ∀ y, χ (lastCrossingEquiv y) = Sum.elim (fun _ => 0) (fun _ => 1) y := by
    rintro ((⟨c, i⟩ | p) | i)
    · show (if c.castSucc = Fin.last n then (1 : ℚ) else 0) = 0
      rw [if_neg (Fin.castSucc_lt_last c).ne]
    · rfl
    · exact hχl i
  have hχe : ∀ d, χ (extendEdge σ κ d) = χ d := by
    intro d
    obtain ⟨y, rfl⟩ := (lastCrossingEquiv (n := n) (B := Fin 2 ⊕ Fin 2)).surjective d
    rw [hext, hχj, hχj]
    rcases y with y | i <;> rfl
  have h1 := h0.detach_of_invariant he0 hne0 χ hχρ hχe (hχr b₁) (hχl i₁)
  -- the second end point is joined inside the face between the two end points
  set e₁ := detach (extendEdge σ κ) (Sum.inr b₁) (Sum.inl (Fin.last n, i₁)) with he₁
  have he1 : ∀ d, e₁ (e₁ d) = d := detach_detach he0 _ _
  have hne1 : ∀ d, e₁ d ≠ d := detach_ne hne0 _ _
  have hi12 : i₂ ≠ i₁ := by
    rw [← hi]
    intro h'
    have h'' : (1 : ZMod 4) = 0 := by simpa using h'
    exact absurd h'' (by decide)
  have f1 : e₁ (Sum.inl (Fin.last n, i₁)) = Sum.inr b₁ := detach_right hne0 (by simp)
  have hext2 : ∀ i : ZMod 4, extendEdge σ κ (Sum.inl (Fin.last n, i)) =
      Sum.inl (Fin.last n, κ i) := fun i => hext (Sum.inr i)
  have f2 : e₁ (Sum.inl (Fin.last n, i₂)) = Sum.inl (Fin.last n, κ i₂) := by
    rw [he₁, detach_of_ne he0 (by simp) (by simp [hi12]) ?_ ?_, hext2]
    · intro h'
      have h2 := hχe (Sum.inr b₁)
      rw [← h', hχl, hχr] at h2
      exact one_ne_zero h2
    · rw [hext2]
      intro h'
      have h2 : i₂ = κ i₁ := by simpa using h'
      exact hκi (by rw [h2, hκ])
  have f3 : ρ' (Sum.inr b₁) = Sum.inr b₂ := by
    obtain ⟨q, hq, hq'⟩ := hρr b₁
    rw [hq] at hb
    rw [hq', Sum.inr_injective hb]
  have f4 : ρ' (Sum.inl (Fin.last n, i₂)) = Sum.inl (Fin.last n, i₁) := by
    rw [hρ'l, hi]
  have hab : (Sum.inr b₂ : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) ≠
      Sum.inl (Fin.last n, i₂) := by simp
  have g1 : detach e₁ (Sum.inr b₂) (Sum.inl (Fin.last n, i₂)) (Sum.inr b₂) =
      Sum.inl (Fin.last n, i₂) := detach_left he1 hne1 hab
  have g2 : detach e₁ (Sum.inr b₂) (Sum.inl (Fin.last n, i₂)) (Sum.inl (Fin.last n, i₁)) =
      Sum.inr b₁ :=
    detach_of_pair he1 f1 (by simp) (by simp [hbb]) (by simp [hi12.symm]) (by simp)
  refine h1.detach_of_face ρ'.bijective he1 hne1 hab
    {Sum.inr b₂, Sum.inl (Fin.last n, i₁)} (by simp) (by simp [hi12]) ?_ ?_ ?_ 1 ?_
  · intro h'
    rcases Finset.mem_insert.1 h' with h' | h'
    · exact hne1 _ h'
    · rw [Finset.mem_singleton] at h'
      have h2 := he1 (Sum.inr b₂)
      rw [h', f1] at h2
      exact hbb (Sum.inr_injective h2)
  · rw [f2]
    simp [hκi]
  · intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · rw [g1, f4]
      simp
    · rw [Finset.mem_singleton] at hd
      rw [hd, g2, f3]
      simp
  · show ρ' (e₁ (ρ' (Sum.inl (Fin.last n, i₂)))) = Sum.inr b₂
    rw [f4, f1, f3]

/-- A property of the four ends at a crossing holds for all of them when it holds for each. -/
private theorem rationalPlanar_forall_zmod_four {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1)
    (h2 : P 2) (h3 : P 3) (i : ZMod 4) : P i := by
  have key : ∀ j : Fin 4, P j := by
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact key i

/-- A crossing whose ends `0`, `3` and `1`, `2` are joined by two arcs is a map of genus zero. -/
theorem hasFacePotentials_three_sub :
    HasFacePotentials (fun i : ZMod 4 => i + 1) (fun i => 3 - i) := by
  intro z hz
  have e0 : z 3 = -z 0 := hz.1 0
  have e2 : z 1 = -z 2 := hz.1 2
  refine ⟨fun i => if i = 0 then z 0 else if i = 2 then z 2 else 0, fun d => ?_, fun d => ?_⟩
  · revert d
    refine rationalPlanar_forall_zmod_four ?_ ?_ ?_ ?_ <;> rfl
  · revert d
    refine rationalPlanar_forall_zmod_four ?_ ?_ ?_ ?_
    · show z 0 = (if (0 : ZMod 4) = 0 then z 0 else if (0 : ZMod 4) = 2 then z 2 else 0) -
        (if (3 : ZMod 4) = 0 then z 0 else if (3 : ZMod 4) = 2 then z 2 else 0)
      rw [if_pos rfl, if_neg (by decide), if_neg (by decide)]
      ring
    · show z 1 = (if (1 : ZMod 4) = 0 then z 0 else if (1 : ZMod 4) = 2 then z 2 else 0) -
        (if (2 : ZMod 4) = 0 then z 0 else if (2 : ZMod 4) = 2 then z 2 else 0)
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, e2]
      ring
    · show z 2 = (if (2 : ZMod 4) = 0 then z 0 else if (2 : ZMod 4) = 2 then z 2 else 0) -
        (if (1 : ZMod 4) = 0 then z 0 else if (1 : ZMod 4) = 2 then z 2 else 0)
      rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide)]
      ring
    · show z 3 = (if (3 : ZMod 4) = 0 then z 0 else if (3 : ZMod 4) = 2 then z 2 else 0) -
        (if (0 : ZMod 4) = 0 then z 0 else if (0 : ZMod 4) = 2 then z 2 else 0)
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl, e0]
      ring

/-- A crossing whose ends `0`, `1` and `2`, `3` are joined by two arcs is a map of genus zero. -/
theorem hasFacePotentials_one_sub :
    HasFacePotentials (fun i : ZMod 4 => i + 1) (fun i => 1 - i) := by
  intro z hz
  have e1 : z 0 = -z 1 := hz.1 1
  have e3 : z 2 = -z 3 := hz.1 3
  refine ⟨fun i => if i = 1 then z 1 else if i = 3 then z 3 else 0, fun d => ?_, fun d => ?_⟩
  · revert d
    refine rationalPlanar_forall_zmod_four ?_ ?_ ?_ ?_ <;> rfl
  · revert d
    refine rationalPlanar_forall_zmod_four ?_ ?_ ?_ ?_
    · show z 0 = (if (0 : ZMod 4) = 1 then z 1 else if (0 : ZMod 4) = 3 then z 3 else 0) -
        (if (1 : ZMod 4) = 1 then z 1 else if (1 : ZMod 4) = 3 then z 3 else 0)
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl, e1]
      ring
    · show z 1 = (if (1 : ZMod 4) = 1 then z 1 else if (1 : ZMod 4) = 3 then z 3 else 0) -
        (if (0 : ZMod 4) = 1 then z 1 else if (0 : ZMod 4) = 3 then z 3 else 0)
      rw [if_pos rfl, if_neg (by decide), if_neg (by decide)]
      ring
    · show z 2 = (if (2 : ZMod 4) = 1 then z 1 else if (2 : ZMod 4) = 3 then z 3 else 0) -
        (if (3 : ZMod 4) = 1 then z 1 else if (3 : ZMod 4) = 3 then z 3 else 0)
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, e3]
      ring
    · show z 3 = (if (3 : ZMod 4) = 1 then z 1 else if (3 : ZMod 4) = 3 then z 3 else 0) -
        (if (2 : ZMod 4) = 1 then z 1 else if (2 : ZMod 4) = 3 then z 3 else 0)
      rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide)]
      ring

/-- About the region outside the strip of a tangle code with four end points the turn goes from
NE to SE, from SE to SW, from SW to NW and from NW to NE. -/
theorem rotPerm_ends (n : ℕ) :
    TangleB.PD.rotPerm n 2 2 (Sum.inr (Sum.inr 1)) = Sum.inr (Sum.inl 1) ∧
      TangleB.PD.rotPerm n 2 2 (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inl 0) ∧
      TangleB.PD.rotPerm n 2 2 (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inr 0) ∧
      TangleB.PD.rotPerm n 2 2 (Sum.inr (Sum.inr 0)) = Sum.inr (Sum.inr 1) := by
  have key : ∀ p : Fin 2 ⊕ Fin 2, (TangleB.PD.boundaryEquiv 2 2).symm
      ((finRotate (2 + 2)).symm (TangleB.PD.boundaryEquiv 2 2 p)) =
        Sum.elim (fun i : Fin 2 => if i = 0 then Sum.inr 0 else Sum.inl 0)
          (fun i : Fin 2 => if i = 0 then Sum.inr 1 else Sum.inl 1) p := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [TangleB.PD.rotPerm_apply_inr, key]
    rfl

/-- **A crossing added at two neighbouring end points of a planar pairing gives a planar
pairing.**  Let `σ` pair the darts of `n` crossings and four end points as in a diagram drawn in
the strip.  Pair the four darts of a new crossing by `κ`, in a way that can be drawn in the
plane; then join the end point `b₁` to the dart `i₁` of the new crossing and the end point `b₂`
to its dart `i₂`.  If `b₂` comes next after `b₁` in the turn about the region outside the strip,
`i₁` next after `i₂` in the turn about the crossing, and `i₁`, `i₂` are not paired by `κ`, then
the new pairing is that of a diagram drawn in the strip. -/
theorem isPlanar_detach_detach_extendEdge {n : ℕ}
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hσ : ∀ d, σ (σ d) = d) (hσ' : ∀ d, σ d ≠ d) (h : TangleB.PD.IsPlanar σ)
    {κ : ZMod 4 → ZMod 4} (hκ : ∀ i, κ (κ i) = i) (hκ' : ∀ i, κ i ≠ i)
    (hκP : HasFacePotentials (fun i : ZMod 4 => i + 1) κ) {b₁ b₂ : Fin 2 ⊕ Fin 2}
    {i₁ i₂ : ZMod 4} (hi : i₂ + 1 = i₁) (hκi : κ i₂ ≠ i₁)
    (hb : TangleB.PD.rotPerm n 2 2 (Sum.inr b₁) = Sum.inr b₂) (hbb : b₁ ≠ b₂) :
    TangleB.PD.IsPlanar (detach (detach (extendEdge σ κ) (Sum.inr b₁) (Sum.inl (Fin.last n, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last n, i₂))) :=
  (TangleB.PD.isPlanar_iff_hasFacePotentials
    (detach_detach (detach_detach (extendEdge_extendEdge hσ hκ) _ _) _ _)
    (detach_ne (detach_ne (extendEdge_ne hσ' hκ') _ _) _ _)).2
    (hasFacePotentials_detach_detach_extendEdge hσ hσ' (TangleB.PD.rotPerm n 2 2)
      (TangleB.PD.rotPerm (n + 1) 2 2) (TangleB.PD.rotPerm_apply_inl n 2 2)
      (TangleB.PD.rotPerm_apply_inl (n + 1) 2 2) (fun _ => ⟨_, rfl, rfl⟩) hκ hκ' hκP hi hκi hb hbb
      ((TangleB.PD.isPlanar_iff_hasFacePotentials hσ hσ').1 h))

/-- **A crossing added on the right of a planar pairing gives a planar pairing.**  Let `σ` pair
the darts of `n` crossings and four end points as in a diagram drawn in the strip.  Pair the
darts `0`, `3` and `1`, `2` of a new crossing, then join the top right end point to its dart `3`
and the bottom right end point to its dart `2`: the new pairing is that of a diagram drawn in the
strip. -/
theorem isPlanar_detach_detach_extendEdge_right {n : ℕ}
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hσ : ∀ d, σ (σ d) = d) (hσ' : ∀ d, σ d ≠ d) (h : TangleB.PD.IsPlanar σ) :
    TangleB.PD.IsPlanar (detach (detach (extendEdge σ fun i => 3 - i)
      (Sum.inr (Sum.inr 1)) (Sum.inl (Fin.last n, 3))) (Sum.inr (Sum.inl 1))
      (Sum.inl (Fin.last n, 2))) :=
  isPlanar_detach_detach_extendEdge hσ hσ' h (by decide) (by decide) hasFacePotentials_three_sub
    (by decide) (by decide) (rotPerm_ends n).1 (by decide)

/-- **A crossing added on top of a planar pairing gives a planar pairing.**  Let `σ` pair the
darts of `n` crossings and four end points as in a diagram drawn in the strip.  Pair the darts
`0`, `1` and `2`, `3` of a new crossing, then join the top left end point to its dart `0` and the
top right end point to its dart `3`: the new pairing is that of a diagram drawn in the strip. -/
theorem isPlanar_detach_detach_extendEdge_top {n : ℕ}
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hσ : ∀ d, σ (σ d) = d) (hσ' : ∀ d, σ d ≠ d) (h : TangleB.PD.IsPlanar σ) :
    TangleB.PD.IsPlanar (detach (detach (extendEdge σ fun i => 1 - i)
      (Sum.inr (Sum.inr 0)) (Sum.inl (Fin.last n, 0))) (Sum.inr (Sum.inr 1))
      (Sum.inl (Fin.last n, 3))) :=
  isPlanar_detach_detach_extendEdge hσ hσ' h (by decide) (by decide) hasFacePotentials_one_sub
    (by decide) (by decide) (rotPerm_ends n).2.2.2 (by decide)

/-! ### The arcs of a closure -/

/-- **Face potentials give Euler's count.**  If every rational one-cycle of the map of `n`
crossings with the arcs `edge` has a face potential, then the faces number
`n + 2 * pieceCount edge`: the arcs are those of a link diagram in the plane. -/
theorem faceCount_eq_of_hasFacePotentials {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (h1 : ∀ d, edge (edge d) = d) (h2 : ∀ d, edge d ≠ d)
    (h : HasFacePotentials (fun d : Fin n × ZMod 4 => (d.1, d.2 + 1)) edge) :
    faceCount edge h1 = n + 2 * pieceCount edge := by
  refine faceCount_eq_of_flows edge h1 h2 fun z hz hc => ?_
  have hcyc : IsOneCycle (fun d : Fin n × ZMod 4 => (d.1, d.2 + 1)) edge (fun d => (z d : ℚ)) := by
    refine ⟨fun d => ?_, fun u hu => ?_⟩
    · show ((z (edge d) : ℤ) : ℚ) = -(z d : ℚ)
      rw [hz d, Int.cast_neg]
    · have hu' : ∀ (c : Fin n) (i : ZMod 4), u (c, i) = u (c, 0) := by
        intro c
        have e1 : u (c, 1) = u (c, 0) := hu (c, 0)
        have e2 : u (c, 2) = u (c, 1) := hu (c, 1)
        have e3 : u (c, 3) = u (c, 2) := hu (c, 2)
        exact rationalPlanar_forall_zmod_four rfl e1 (e2.trans e1) (e3.trans (e2.trans e1))
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun c _ => ?_
      have h3 : ∑ i : ZMod 4, u (c, i) * ((z (c, i) : ℤ) : ℚ) =
          u (c, 0) * ∑ i : ZMod 4, ((z (c, i) : ℤ) : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hu' c i]
      rw [h3, ← Int.cast_sum, hc c, Int.cast_zero, mul_zero]
  obtain ⟨g, hg1, hg2⟩ := h _ hcyc
  exact ⟨g, hg1, hg2⟩

/-- Among four different ends of a tangle code with four end points, if the second is not
opposite the first on the boundary of the strip, then the ends of the first pair follow each
other in the turn about the region outside the strip, and so do the ends of the second pair. -/
theorem next_end_of_nodup : ∀ e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2, [e₁, e₁', e₂, e₂'].Nodup →
    TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2 →
    ((TangleB.PD.boundaryEquiv 2 2).symm
        ((finRotate (2 + 2)).symm (TangleB.PD.boundaryEquiv 2 2 e₁)) = e₁' ∨
      (TangleB.PD.boundaryEquiv 2 2).symm
        ((finRotate (2 + 2)).symm (TangleB.PD.boundaryEquiv 2 2 e₁')) = e₁) ∧
    ((TangleB.PD.boundaryEquiv 2 2).symm
        ((finRotate (2 + 2)).symm (TangleB.PD.boundaryEquiv 2 2 e₂)) = e₂' ∨
      (TangleB.PD.boundaryEquiv 2 2).symm
        ((finRotate (2 + 2)).symm (TangleB.PD.boundaryEquiv 2 2 e₂')) = e₂) := by
  decide

/-- **Closing a tangle code**, for the arcs alone.  Let `T` be a tangle code with four end points.
Join the end `e₁` to the end `e₁'` and the end `e₂` to the end `e₂'`, where the two ends of each
pair follow each other in the turn about the region outside the strip, and let `X` pair the darts
at the crossings as the arcs then do.  Then the one-cycles of the map of the crossings with the
arcs `X` have face potentials. -/
theorem hasFacePotentials_of_closure (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (h₁ : TangleB.PD.rotPerm T.numCrossings 2 2 (Sum.inr e₁) = Sum.inr e₁' ∨
      TangleB.PD.rotPerm T.numCrossings 2 2 (Sum.inr e₁') = Sum.inr e₁)
    (h₂ : TangleB.PD.rotPerm T.numCrossings 2 2 (Sum.inr e₂) = Sum.inr e₂' ∨
      TangleB.PD.rotPerm T.numCrossings 2 2 (Sum.inr e₂') = Sum.inr e₂)
    {X : Fin T.numCrossings × ZMod 4 → Fin T.numCrossings × ZMod 4}
    (hX : ∀ d, detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂')
      (Sum.inl d) = Sum.inl (X d)) :
    HasFacePotentials (fun d : Fin T.numCrossings × ZMod 4 => (d.1, d.2 + 1)) X := by
  have hT : HasFacePotentials (TangleB.PD.rotPerm T.numCrossings 2 2) T.edge :=
    (TangleB.PD.isPlanar_iff_hasFacePotentials T.edge_edge T.edge_ne).1 T.planar
  set ρ := TangleB.PD.rotPerm T.numCrossings 2 2 with hρ
  have hn := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  have hab₁ : (Sum.inr e₁ : T.Dart) ≠ Sum.inr e₁' := fun h' => hn.1.1 (Sum.inr_injective h')
  have hab₂ : (Sum.inr e₂ : T.Dart) ≠ Sum.inr e₂' := fun h' => hn.2.2.1 (Sum.inr_injective h')
  have he1 : ∀ d, detach T.edge (Sum.inr e₁) (Sum.inr e₁') (detach T.edge (Sum.inr e₁)
      (Sum.inr e₁') d) = d := detach_detach T.edge_edge _ _
  have hne1 : ∀ d, detach T.edge (Sum.inr e₁) (Sum.inr e₁') d ≠ d := detach_ne T.edge_ne _ _
  have h1 : HasFacePotentials ρ (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) := by
    rcases h₁ with h₁ | h₁
    · exact hT.detach_of_rot' ρ.bijective T.edge_edge T.edge_ne hab₁ h₁
    · exact hT.detach_of_rot ρ.bijective T.edge_edge T.edge_ne hab₁ h₁
  have h2 : HasFacePotentials ρ
      (detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂')) := by
    rcases h₂ with h₂ | h₂
    · exact h1.detach_of_rot' ρ.bijective he1 hne1 hab₂ h₂
    · exact h1.detach_of_rot ρ.bijective he1 hne1 hab₂ h₂
  have hrot : (ρ : T.Dart → T.Dart) =
      Sum.map (fun d : Fin T.numCrossings × ZMod 4 => (d.1, d.2 + 1))
        (fun p => (TangleB.PD.boundaryEquiv 2 2).symm
          ((finRotate (2 + 2)).symm (TangleB.PD.boundaryEquiv 2 2 p))) := by
    funext d
    rcases d with x | p
    · exact TangleB.PD.rotPerm_apply_inl T.numCrossings 2 2 x
    · rfl
  rw [hrot] at h2
  exact h2.of_sum_inl (detach_detach he1 _ _) hX

/-- **The arcs of a closure of a tangle code satisfy Euler's count.**  Let `T` be a tangle code
with four end points.  Join the end `e₁` to the end `e₁'` and the end `e₂` to the end `e₂'`,
where `e₁'` is not opposite `e₁` on the boundary of the strip, and let `X` pair the darts at the
crossings as the arcs then do.  Then the faces of the crossings with the arcs `X` number
`T.numCrossings + 2 * pieceCount X`: the code so obtained is that of a link diagram in the
plane. -/
theorem faceCount_eq_of_closure (T : TangleB.PD 2 2)
    {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    {X : Fin T.numCrossings × ZMod 4 → Fin T.numCrossings × ZMod 4}
    (hX : ∀ d, detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂')
      (Sum.inl d) = Sum.inl (X d)) (hXX : ∀ d, X (X d) = d) :
    faceCount X hXX = T.numCrossings + 2 * pieceCount X := by
  obtain ⟨h₁, h₂⟩ := next_end_of_nodup e₁ e₁' e₂ e₂' h hadj
  refine faceCount_eq_of_hasFacePotentials X hXX (fun d hd => ?_)
    (hasFacePotentials_of_closure T h
      (h₁.imp (congrArg Sum.inr) (congrArg Sum.inr)) (h₂.imp (congrArg Sum.inr) (congrArg Sum.inr))
      hX)
  have h3 := hX d
  rw [hd] at h3
  exact detach_ne (detach_ne T.edge_ne _ _) _ _ (Sum.inl d) h3

end Diagram
