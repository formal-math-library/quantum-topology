/-
Cutting two arcs that lie between the same two regions.
-/
import Canon.Diagram.Isthmus
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Diagram.Raw.Bridge
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Two arcs between the same two regions cut a code in two

Let `x` and `y` be darts of a code `D` whose arcs have the same region on the right and the same
region on the left.  A closed curve through these two regions meets the two arcs only.  Cutting
both arcs along it and joining the four ends on either side pairs `x` with `D.edge y` and `y`
with `D.edge x`.  For a code in one piece the arcs so obtained have two more faces, hence exactly
two pieces, and each of them is planar.

* `Diagram.PD.pairCutPerm`: the arcs after the cut.
* `Diagram.PD.IsArcPair.numCycles_pairCutPerm`: the cut makes two more faces.
-/

namespace Diagram

namespace PD

open Equiv

variable (D : PD)

/-- The region on the right of an arc is not the region on its left. -/
theorem not_sameCycle_nextCorner_edge (x : D.Dart) :
    ¬ D.nextCorner.SameCycle x (D.edge x) := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  intro h
  have h' := CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := χ) h1 h
  rw [h2] at h'
  cases χ x <;> simp_all

/-- The arcs after the arcs at `x` and at `y` are cut and their ends joined the other way: `x`
with the far end of the arc at `y`, and `y` with the far end of the arc at `x`. -/
def pairCutPerm (x y : D.Dart) : Perm D.Dart :=
  swap x y * swap (D.edge x) (D.edge y) * D.edgePerm

variable {D} {x y : D.Dart}

/-- The conditions on two darts under which their arcs form a cut: the arcs are different, and
have the same region on the right and the same region on the left. -/
structure IsArcPair (D : PD) (x y : D.Dart) : Prop where
  ne : x ≠ y
  right : D.nextCorner.SameCycle x y
  left : D.nextCorner.SameCycle (D.edge x) (D.edge y)

/-- Two darts of an arc pair are not the two ends of one arc. -/
theorem IsArcPair.ne_edge (h : D.IsArcPair x y) : x ≠ D.edge y := fun e =>
  D.not_sameCycle_nextCorner_edge y (e ▸ h.right.symm)

/-- The pair of the other ends of two arcs of an arc pair is an arc pair. -/
theorem IsArcPair.edge (h : D.IsArcPair x y) : D.IsArcPair (D.edge x) (D.edge y) where
  ne e := h.ne (by rw [← D.edge_edge x, e, D.edge_edge])
  right := h.left
  left := by rw [D.edge_edge, D.edge_edge]; exact h.right

/-- Exchanging the two darts of an arc pair gives an arc pair. -/
theorem IsArcPair.symm (h : D.IsArcPair x y) : D.IsArcPair y x :=
  ⟨h.ne.symm, h.right.symm, h.left.symm⟩

/-- The other end of the first arc is not the second dart. -/
theorem IsArcPair.edge_ne_other (h : D.IsArcPair x y) : D.edge x ≠ y := fun e =>
  h.symm.ne_edge e.symm

/-- After the cut the dart `x` is joined to the far end of the arc at `y`. -/
theorem IsArcPair.pairCutPerm_fst (h : D.IsArcPair x y) : D.pairCutPerm x y x = D.edge y := by
  simp [pairCutPerm, edgePerm_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h.ne_edge.symm (D.edge_ne y)]

/-- After the cut the dart `y` is joined to the far end of the arc at `x`. -/
theorem IsArcPair.pairCutPerm_snd (h : D.IsArcPair x y) : D.pairCutPerm x y y = D.edge x := by
  simp [pairCutPerm, edgePerm_apply, Perm.mul_apply, swap_apply_of_ne_of_ne (D.edge_ne x) h.edge_ne_other]

/-- After the cut the far end of the arc at `x` is joined to `y`. -/
theorem IsArcPair.pairCutPerm_edge_fst (h : D.IsArcPair x y) :
    D.pairCutPerm x y (D.edge x) = y := by
  simp [pairCutPerm, edgePerm_apply, Perm.mul_apply, D.edge_edge,
    swap_apply_of_ne_of_ne (D.edge_ne x).symm h.ne_edge]

/-- After the cut the far end of the arc at `y` is joined to `x`. -/
theorem IsArcPair.pairCutPerm_edge_snd (h : D.IsArcPair x y) :
    D.pairCutPerm x y (D.edge y) = x := by
  simp [pairCutPerm, edgePerm_apply, Perm.mul_apply, D.edge_edge,
    swap_apply_of_ne_of_ne h.edge_ne_other.symm (D.edge_ne y).symm]

/-- The arcs other than the two cut arcs are kept. -/
theorem pairCutPerm_of_ne {d : D.Dart} (h1 : d ≠ x) (h2 : d ≠ y) (h3 : d ≠ D.edge x)
    (h4 : d ≠ D.edge y) : D.pairCutPerm x y d = D.edge d := by
  have e1 : D.edge d ≠ D.edge x := fun e => h1 (by rw [← D.edge_edge d, e, D.edge_edge])
  have e2 : D.edge d ≠ D.edge y := fun e => h2 (by rw [← D.edge_edge d, e, D.edge_edge])
  have e3 : D.edge d ≠ x := fun e => h3 (by rw [← D.edge_edge d, e])
  have e4 : D.edge d ≠ y := fun e => h4 (by rw [← D.edge_edge d, e])
  simp [pairCutPerm, edgePerm_apply, Perm.mul_apply, swap_apply_of_ne_of_ne e1 e2, swap_apply_of_ne_of_ne e3 e4]

/-- Following an arc after the cut twice returns to its first end. -/
theorem IsArcPair.pairCutPerm_pairCutPerm (h : D.IsArcPair x y) (d : D.Dart) :
    D.pairCutPerm x y (D.pairCutPerm x y d) = d := by
  by_cases h1 : d = x
  · rw [h1, h.pairCutPerm_fst, h.pairCutPerm_edge_snd]
  by_cases h2 : d = y
  · rw [h2, h.pairCutPerm_snd, h.pairCutPerm_edge_fst]
  by_cases h3 : d = D.edge x
  · rw [h3, h.pairCutPerm_edge_fst, h.pairCutPerm_snd]
  by_cases h4 : d = D.edge y
  · rw [h4, h.pairCutPerm_edge_snd, h.pairCutPerm_fst]
  rw [pairCutPerm_of_ne h1 h2 h3 h4, pairCutPerm_of_ne (d := D.edge d), D.edge_edge]
  · exact fun e => h3 (by rw [← D.edge_edge d, e])
  · exact fun e => h4 (by rw [← D.edge_edge d, e])
  · exact fun e => h1 (by rw [← D.edge_edge d, e, D.edge_edge])
  · exact fun e => h2 (by rw [← D.edge_edge d, e, D.edge_edge])

/-- The two ends of an arc after the cut are different darts. -/
theorem IsArcPair.pairCutPerm_ne (h : D.IsArcPair x y) (d : D.Dart) :
    D.pairCutPerm x y d ≠ d := by
  by_cases h1 : d = x
  · rw [h1, h.pairCutPerm_fst]; exact h.ne_edge.symm
  by_cases h2 : d = y
  · rw [h2, h.pairCutPerm_snd]; exact h.edge_ne_other
  by_cases h3 : d = D.edge x
  · rw [h3, h.pairCutPerm_edge_fst]; exact h.edge_ne_other.symm
  by_cases h4 : d = D.edge y
  · rw [h4, h.pairCutPerm_edge_snd]; exact h.ne_edge
  rw [pairCutPerm_of_ne h1 h2 h3 h4]
  exact D.edge_ne d

/-- The cut makes two more faces: each of the two regions is cut in two. -/
theorem IsArcPair.numCycles_pairCutPerm (h : D.IsArcPair x y) :
    numCycles (D.rotPerm * D.pairCutPerm x y) = D.numFaces + 2 := by
  have hφ : ∀ d, D.nextCorner d = D.rot (D.edge d) := fun d => rfl
  have hE : ∀ d, D.edgePerm d = D.edge d := fun d => rfl
  have hfac : D.rotPerm * D.pairCutPerm x y =
      swap (D.nextCorner (D.edge x)) (D.nextCorner (D.edge y)) *
        (swap (D.nextCorner x) (D.nextCorner y) * D.nextCorner) := by
    rw [hφ, hφ, hφ, hφ, D.edge_edge, D.edge_edge]
    ext1 d
    show D.rot (swap x y (swap (D.edge x) (D.edge y) (D.edge d))) =
      swap (D.rot x) (D.rot y) (swap (D.rot (D.edge x)) (D.rot (D.edge y)) (D.rot (D.edge d)))
    have hinj : Function.Injective D.rot := D.rotPerm.injective
    rw [← hinj.map_swap, ← hinj.map_swap]
  have hp : D.nextCorner.SameCycle (D.nextCorner x) (D.nextCorner y) :=
    Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h.right)
  have hq : D.nextCorner.SameCycle (D.nextCorner (D.edge x)) (D.nextCorner (D.edge y)) :=
    Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h.left)
  have hne : ∀ {u w : D.Dart}, u ≠ w → D.nextCorner u ≠ D.nextCorner w := fun hn e =>
    hn (D.nextCorner.injective e)
  have hoff : ¬ D.nextCorner.SameCycle (D.nextCorner (D.edge x)) (D.nextCorner x) := fun e =>
    D.not_sameCycle_nextCorner_edge x
      (Perm.sameCycle_apply_left.1 (Perm.sameCycle_apply_right.1 e)).symm
  have hq' := InvolutionPair.sameCycle_swap_mul_of_sameCycle_of_not _ hp (hne h.ne) hoff hq
  have c1 := Perm.card_cycles_swap_mul_of_sameCycle D.nextCorner hp (hne h.ne)
  have c2 := Perm.card_cycles_swap_mul_of_sameCycle _ hq' (hne h.edge.ne)
  rw [numFaces, numCycles_eq_numOrbits, numCycles_eq_numOrbits, CombinatorialMapB.numOrbits_singleton,
    CombinatorialMapB.numOrbits_singleton, hfac]
  show _ = Nat.card (Quotient (Perm.SameCycle.setoid D.nextCorner)) + 2
  omega

/-- The raw code with the arcs after the cut. -/
def IsArcPair.cutRaw (h : D.IsArcPair x y) : RawPD :=
  ⟨D.numCrossings, D.pairCutPerm x y, h.pairCutPerm_pairCutPerm, h.pairCutPerm_ne, D.isOver,
    D.isOver_rot, 0⟩

/-- Every crossing is joined after the cut to the crossing of `x` or to that of `y`, when the
code is in one piece. -/
theorem IsArcPair.reflTransGen_cut (h : D.IsArcPair x y)
    (hD : ∀ c, Relation.ReflTransGen D.Adj x.1 c) (c : D.Crossing) :
    Relation.ReflTransGen h.cutRaw.Adj x.1 c ∨ Relation.ReflTransGen h.cutRaw.Adj y.1 c := by
  have step : ∀ d : D.Dart, h.cutRaw.Adj d.1 (D.pairCutPerm x y d).1 := fun d => ⟨d.2, rfl⟩
  have s1 : h.cutRaw.Adj x.1 (D.edge y).1 := by simpa [h.pairCutPerm_fst] using step x
  have s2 : h.cutRaw.Adj y.1 (D.edge x).1 := by simpa [h.pairCutPerm_snd] using step y
  induction hD c with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail c c' _ hcc ih =>
    obtain ⟨i, rfl⟩ := hcc
    by_cases h1 : ((c, i) : D.Dart) = x
    · rw [h1]; exact Or.inr (Relation.ReflTransGen.single s2)
    by_cases h2 : ((c, i) : D.Dart) = y
    · rw [h2]; exact Or.inl (Relation.ReflTransGen.single s1)
    by_cases h3 : ((c, i) : D.Dart) = D.edge x
    · rw [h3, D.edge_edge]; exact Or.inl Relation.ReflTransGen.refl
    by_cases h4 : ((c, i) : D.Dart) = D.edge y
    · rw [h4, D.edge_edge]; exact Or.inr Relation.ReflTransGen.refl
    have s := step (c, i)
    rw [pairCutPerm_of_ne h1 h2 h3 h4] at s
    exact ih.imp (fun a => a.tail s) fun a => a.tail s

/-- **Two arcs between the same two regions cut a code in one piece in two**: the arcs after the
cut satisfy Euler's formula for the sphere, the crossings of `x` and of `y` are in different
pieces, and every crossing is in one of these two. -/
theorem IsArcPair.cutRaw_isPlanar (h : D.IsArcPair x y)
    (hD : ∀ c, Relation.ReflTransGen D.Adj x.1 c) :
    h.cutRaw.IsPlanar ∧ ¬ Relation.ReflTransGen h.cutRaw.Adj x.1 y.1 := by
  classical
  set R := h.cutRaw with hR
  have hF : R.numFaces = D.numFaces + 2 := by
    have e1 : R.edgePerm = D.pairCutPerm x y := Equiv.ext fun _ => rfl
    have e2 : R.rotPerm = D.rotPerm := Equiv.ext fun _ => rfl
    rw [RawPD.numFaces, e1, e2]
    exact h.numCycles_pairCutPerm
  have hD1 : D.numPieces = 1 := by
    rw [D.numPieces_eq_card, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk'' x.1⟩⟩
    induction a using Quotient.inductionOn' with
    | h a =>
      induction b using Quotient.inductionOn' with
      | h b => exact Quotient.sound' ((D.reflTransGen_adj_symm (hD a)).trans (hD b))
  have hD2 := D.numFaces_eq
  have hle := CombinatorialMapB.euler_le R.rotPerm R.edgePerm R.edge_edge R.edge_ne
  rw [RawPD.numOrbits_rotPerm, RawPD.numOrbits_edgePerm, RawPD.numOrbits_rotPerm_edgePerm] at hle
  have hF' : CombinatorialMapB.numOrbits ({R.rotPerm * R.edgePerm} : Set (Perm R.Dart)) =
      R.numFaces := (RawPD.numCycles_eq_numOrbits _).symm
  rw [hF'] at hle
  have hn : R.numCrossings = D.numCrossings := rfl
  have hp2 : R.numPieces ≤ 2 ∧ (Relation.ReflTransGen R.Adj x.1 y.1 → R.numPieces ≤ 1) := by
    rw [RawPD.numPieces_eq_card]
    let f : Bool → Quotient R.pieceSetoid := fun b => Quotient.mk'' (if b then x.1 else y.1)
    have hf : Function.Surjective f := by
      intro q
      induction q using Quotient.inductionOn' with
      | h c =>
        rcases h.reflTransGen_cut hD c with hc | hc
        · exact ⟨true, Quotient.sound' hc⟩
        · exact ⟨false, Quotient.sound' hc⟩
    refine ⟨(Nat.card_le_card_of_surjective f hf).trans_eq (by simp), fun hxy => ?_⟩
    have hf' : Function.Surjective fun _ : Unit => f true := by
      intro q
      obtain ⟨b, rfl⟩ := hf q
      refine ⟨(), ?_⟩
      cases b
      · exact Quotient.sound' hxy
      · rfl
    exact (Nat.card_le_card_of_surjective _ hf').trans_eq (by simp)
  refine ⟨?_, fun hxy => ?_⟩
  · show R.numFaces = R.numCrossings + 2 * R.numPieces
    have := hp2.1
    omega
  · have := hp2.2 hxy
    omega

end PD

end Diagram
