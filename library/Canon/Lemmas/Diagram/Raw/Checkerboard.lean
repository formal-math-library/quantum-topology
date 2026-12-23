/-
Orbit counts on a raw code: crossings, arcs and connected pieces.
-/
import Canon.Lemmas.Diagram.Raw.Basic
import Canon.Lemmas.CombinatorialMap.Orbits
import Canon.Lemmas.CombinatorialMap.Orientation

/-!
# Orbit counts on a raw code

For a raw code `D : Diagram.RawPD` the darts with the rotation `D.rotPerm` and the arcs
`D.edgePerm` form a four-valent combinatorial map.  This file identifies the counts that enter
`Diagram.RawPD.IsPlanar` with numbers of orbits:

* `Diagram.RawPD.numOrbits_rotPerm`: the rotation has one orbit for each crossing;
* `Diagram.RawPD.numOrbits_edgePerm`: the arcs have two orbits for each crossing;
* `Diagram.RawPD.numOrbits_rotPerm_edgePerm`: the rotation and the arcs together have one orbit
  for each connected piece.
-/

open CombinatorialMapB

namespace Diagram

namespace RawPD

/-- The number of cycles of a permutation is the number of orbits of the subgroup it generates. -/
theorem numCycles_eq_numOrbits {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) :
    numCycles g = numOrbits ({g} : Set (Equiv.Perm α)) := by
  rw [numOrbits_singleton]
  unfold numCycles
  exact Fintype.card_eq_nat_card

variable (D : RawPD)

/-- Two darts at the same crossing lie in one orbit of the rotation. -/
theorem sameCycle_rotPerm (c : D.Crossing) (i : ZMod 4) :
    D.rotPerm.SameCycle (c, 0) (c, i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, ((k : ℕ) : ZMod 4) = i := ⟨i.val, ZMod.natCast_zmod_val i⟩
  refine ⟨k, ?_⟩
  rw [zpow_natCast]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, rotPerm_apply]
    change (c, (k : ZMod 4) + 1) = (c, ((k + 1 : ℕ) : ZMod 4))
    rw [Nat.cast_succ]

/-- The rotation has one orbit for each crossing. -/
theorem numOrbits_rotPerm :
    numOrbits ({D.rotPerm} : Set (Equiv.Perm D.Dart)) = D.numCrossings := by
  classical
  rw [numOrbits_singleton]
  have e : Quotient (Equiv.Perm.SameCycle.setoid D.rotPerm) ≃ D.Crossing :=
    { toFun := fun q => Quotient.liftOn' q (fun d => d.1) (by
        intro a b hab
        exact eq_of_sameCycle (θ := D.rotPerm) (o := fun d => d.1) (fun d => rfl) hab)
      invFun := fun c => Quotient.mk'' (c, 0)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn' with
        | h d =>
          obtain ⟨c, i⟩ := d
          exact Quotient.sound' (D.sameCycle_rotPerm c i)
      right_inv := fun c => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The arcs have two orbits for each crossing. -/
theorem numOrbits_edgePerm :
    numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) = 2 * D.numCrossings := by
  have h := two_mul_numOrbits_involution D.edgePerm D.edge_edge D.edge_ne
  have h2 : Fintype.card D.Dart = D.numCrossings * 4 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  omega

/-- Two crossings are adjacent when an arc joins them. -/
def Adj (c c' : D.Crossing) : Prop := ∃ i, (D.edge (c, i)).1 = c'

/-- Adjacency of crossings is symmetric. -/
theorem adj_symm {c c' : D.Crossing} (h : D.Adj c c') : D.Adj c' c := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨(D.edge (c, i)).2, ?_⟩
  change (D.edge (D.edge (c, i))).1 = c
  rw [D.edge_edge]

/-- Membership in a ball of radius `k + 1`. -/
theorem mem_ball_succ (c x : D.Crossing) (k : ℕ) :
    x ∈ D.ball c (k + 1) ↔ x ∈ D.ball c k ∨ ∃ c' ∈ D.ball c k, D.Adj c' x := by
  simp only [ball, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and, Adj]

/-- Balls grow with the radius. -/
theorem ball_subset_succ (c : D.Crossing) (k : ℕ) : D.ball c k ⊆ D.ball c (k + 1) :=
  fun x hx => (D.mem_ball_succ c x k).2 (Or.inl hx)

/-- The centre lies in every ball. -/
theorem self_mem_ball (c : D.Crossing) (k : ℕ) : c ∈ D.ball c k := by
  induction k with
  | zero => simp [ball]
  | succ k ih => exact D.ball_subset_succ c k ih

/-- Once a ball stops growing it is stable. -/
theorem ball_stable (c : D.Crossing) (k : ℕ) (h : D.ball c (k + 1) = D.ball c k) (m : ℕ) :
    D.ball c (k + m) = D.ball c k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    rw [← add_assoc, mem_ball_succ, ih, ← mem_ball_succ, h]

/-- A ball that keeps growing has more than `k` elements at radius `k`. -/
theorem lt_card_ball (c : D.Crossing) (k : ℕ) (h : ∀ j < k, D.ball c (j + 1) ≠ D.ball c j) :
    k < (D.ball c k).card := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    have h1 := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h2 : D.ball c k ⊂ D.ball c (k + 1) :=
      Finset.ssubset_iff_subset_ne.2 ⟨D.ball_subset_succ c k, (h k (Nat.lt_succ_self k)).symm⟩
    have h3 := Finset.card_lt_card h2
    omega

/-- The ball of radius `numCrossings` is closed under adjacency. -/
theorem ball_closed (c : D.Crossing) {x y : D.Crossing} (hx : x ∈ D.ball c D.numCrossings)
    (hxy : D.Adj x y) : y ∈ D.ball c D.numCrossings := by
  have hex : ∃ j < D.numCrossings, D.ball c (j + 1) = D.ball c j := by
    by_contra hne
    have hne : ∀ j < D.numCrossings, D.ball c (j + 1) ≠ D.ball c j :=
      fun j hj hjj => hne ⟨j, hj, hjj⟩
    have h1 := D.lt_card_ball c D.numCrossings hne
    have h2 := Finset.card_le_univ (D.ball c D.numCrossings)
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨j, hj, hstab⟩ := hex
  have e1 : D.ball c D.numCrossings = D.ball c j := by
    have := D.ball_stable c j hstab (D.numCrossings - j)
    rwa [Nat.add_sub_cancel' hj.le] at this
  have e2 : D.ball c (D.numCrossings + 1) = D.ball c j := by
    have := D.ball_stable c j hstab (D.numCrossings + 1 - j)
    rwa [Nat.add_sub_cancel' (by omega : j ≤ D.numCrossings + 1)] at this
  rw [← e1] at e2
  rw [← e2, mem_ball_succ]
  exact Or.inr ⟨x, hx, hxy⟩

/-- The ball of radius `numCrossings` consists of the crossings joined to the centre by a chain of
arcs. -/
theorem mem_ball_iff (c y : D.Crossing) :
    y ∈ D.ball c D.numCrossings ↔ Relation.ReflTransGen D.Adj c y := by
  constructor
  · have key : ∀ k, ∀ y, y ∈ D.ball c k → Relation.ReflTransGen D.Adj c y := by
      intro k
      induction k with
      | zero =>
        intro y hy
        simp only [ball, Finset.mem_singleton] at hy
        rw [hy]
      | succ k ih =>
        intro y hy
        rcases (D.mem_ball_succ c y k).1 hy with h | ⟨c', hc', hadj⟩
        · exact ih y h
        · exact (ih c' hc').tail hadj
    exact key _ y
  · intro h
    induction h with
    | refl => exact D.self_mem_ball c _
    | tail _ hbc ih => exact D.ball_closed c ih hbc

/-- Being joined by a chain of arcs is a symmetric relation. -/
theorem reflTransGen_adj_symm {a b : D.Crossing} (h : Relation.ReflTransGen D.Adj a b) :
    Relation.ReflTransGen D.Adj b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (D.adj_symm hbc)).trans ih

/-- The equivalence relation on crossings of being joined by a chain of arcs. -/
def pieceSetoid : Setoid D.Crossing where
  r := Relation.ReflTransGen D.Adj
  iseqv :=
    { refl := fun _ => Relation.ReflTransGen.refl
      symm := fun h => D.reflTransGen_adj_symm h
      trans := fun h1 h2 => h1.trans h2 }

/-- The number of pieces of a code is the number of classes of crossings joined by chains of
arcs. -/
theorem numPieces_eq_card : D.numPieces = Nat.card (Quotient D.pieceSetoid) := by
  classical
  have : Fintype (Quotient D.pieceSetoid) := Fintype.ofFinite _
  let f : Quotient D.pieceSetoid → Finset D.Crossing := fun q =>
    Quotient.liftOn' q (fun c => D.ball c D.numCrossings) (by
      intro a b hab
      ext y
      rw [mem_ball_iff, mem_ball_iff]
      exact ⟨fun h => (D.reflTransGen_adj_symm hab).trans h,
        fun h => Relation.ReflTransGen.trans hab h⟩)
  have hf : Function.Injective f := by
    intro q q' h
    induction q using Quotient.inductionOn' with
    | h a =>
      induction q' using Quotient.inductionOn' with
      | h b =>
        apply Quotient.sound'
        have hb : b ∈ D.ball b D.numCrossings := D.self_mem_ball b _
        have h' : D.ball a D.numCrossings = D.ball b D.numCrossings := h
        rw [← h'] at hb
        exact (D.mem_ball_iff a b).1 hb
  have himage : (Finset.univ.image fun c => D.ball c D.numCrossings) = Finset.univ.image f := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Quotient.mk'' c, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn' with
      | h c => exact ⟨c, rfl⟩
  rw [numPieces, himage, Finset.card_image_of_injective _ hf, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- The rotation and the arcs together have one orbit for each piece of the code. -/
theorem numOrbits_rotPerm_edgePerm :
    numOrbits ({D.rotPerm, D.edgePerm} : Set (Equiv.Perm D.Dart)) = D.numPieces := by
  rw [numPieces_eq_card]
  let s : Setoid D.Dart :=
    MulAction.orbitRel (Subgroup.closure ({D.rotPerm, D.edgePerm} : Set (Equiv.Perm D.Dart))) D.Dart
  have hrot : ∀ (c : D.Crossing) (i : ZMod 4), s.r (c, i) (c, 0) := by
    intro c i
    obtain ⟨k, hk⟩ := D.sameCycle_rotPerm c i
    change (MulAction.orbitRel _ _).r _ _
    rw [MulAction.orbitRel_apply]
    exact ⟨⟨D.rotPerm ^ k, zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) k⟩, hk⟩
  have hedge : ∀ d : D.Dart, s.r (D.edge d) d := by
    intro d
    change (MulAction.orbitRel _ _).r _ _
    rw [MulAction.orbitRel_apply]
    exact ⟨⟨D.edgePerm, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
  refine Nat.card_congr
    { toFun := fun q => Quotient.liftOn' q (fun d => (Quotient.mk'' d.1 : Quotient D.pieceSetoid))
        (by
          intro a b hab
          rw [MulAction.orbitRel_apply] at hab
          obtain ⟨g, rfl⟩ := hab
          refine apply_closure_eq (f := fun d : D.Dart =>
            (Quotient.mk'' d.1 : Quotient D.pieceSetoid)) ?_ g.2 b
          intro g hg d
          rcases hg with rfl | hg
          · rfl
          · rw [Set.mem_singleton_iff] at hg
            subst hg
            apply Quotient.sound'
            exact D.reflTransGen_adj_symm (Relation.ReflTransGen.single ⟨d.2, rfl⟩))
      invFun := fun q => Quotient.liftOn' q (fun c => Quotient.mk'' (c, (0 : ZMod 4))) (by
          intro a b hab
          apply Quotient.sound'
          induction hab with
          | refl => exact s.iseqv.refl _
          | @tail b c _ hbc ih =>
            obtain ⟨i, hi⟩ := hbc
            refine s.iseqv.trans ih ?_
            refine s.iseqv.trans (s.iseqv.symm (hrot b i)) ?_
            refine s.iseqv.trans (s.iseqv.symm (hedge (b, i))) ?_
            have h2 : s.r (D.edge (b, i)) ((D.edge (b, i)).1, 0) := hrot _ _
            rw [hi] at h2
            exact h2)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn' with
        | h d =>
          obtain ⟨c, i⟩ := d
          exact Quotient.sound' (s.iseqv.symm (hrot c i))
      right_inv := by
        intro q
        induction q using Quotient.inductionOn' with
        | h c => rfl }

end RawPD

end Diagram
