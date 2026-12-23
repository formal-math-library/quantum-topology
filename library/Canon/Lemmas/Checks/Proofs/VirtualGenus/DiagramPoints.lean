/-
The genus of a virtual link diagram from paired points that present its Gauss diagram.
-/
import Canon.Lemmas.Diagram.TriangleSmoothings
import Canon.Lemmas.FurtherTheory.VirtualGenus
import Canon.Lemmas.Links3.Proofs.Virtual.PairedPointFaces
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Complexity
import Canon.Published3.Virtual.GaussOfDiagram

/-!
# The passages of a virtual link diagram as paired points

The passages of the strands through the crossings of a virtual link diagram are points on circles.
The two passages through a classical crossing are paired, and those through a virtual crossing are
points on no crossing.  The faces and pieces of these paired points give the genus of the diagram.

## Main results

* `Checks.VirtualGenus.numPieces_eq_card_ends`: the pieces of paired points, counted by ends.
* `Checks.VirtualGenus.exists_presents_two_mul_genus`: paired points that present the Gauss diagram
  of the classical crossings, with the genus of the diagram.
-/

noncomputable section

open Equiv Equiv.Perm Canon Virtual FurtherTheory.TwoValent
open Published3 (gaussDiagramOf passageEquiv)
open Published3.Links.GaussDiagrams Published3.Links.PairedPointMoves

namespace Checks.VirtualGenus

/-- The pieces of paired points are the classes of the ends of edges under turns and edges. -/
theorem numPieces_eq_card_ends {P : Type*} [Finite P] (A : PairedPoints P) (τ : Perm P) :
    A.numPieces τ = Nat.card (Quotient
      (SameCycle.setoid A.turnPerm ⊔ SameCycle.setoid (PairedPoints.edgeEnd τ))) := by
  set S := SameCycle.setoid A.turnPerm ⊔ SameCycle.setoid (PairedPoints.edgeEnd τ)
  have ht : ∀ s, S s (A.turn s) := fun s => (le_sup_left : SameCycle.setoid A.turnPerm ≤ S)
    (⟨1, by rw [zpow_one]; rfl⟩ : A.turnPerm.SameCycle s (A.turn s))
  have he : ∀ s, S s (PairedPoints.edgeEnd τ s) := fun s =>
    (le_sup_right : SameCycle.setoid (PairedPoints.edgeEnd τ) ≤ S)
      (⟨1, by rw [zpow_one]⟩ : (PairedPoints.edgeEnd τ).SameCycle s _)
  have hnot : ∀ q b, S (q, b) (q, !b) := fun q b => by
    by_cases h : A.mate q = q
    · have := ht (q, b)
      rwa [PairedPoints.turn, if_pos h] at this
    · have := S.trans' (ht (q, b)) (ht _)
      rwa [A.turn_turn, if_neg h] at this
  have hb : ∀ q b b', S (q, b) (q, b') := fun q b b' => by
    rcases eq_or_ne b' b with rfl | h
    · exact S.refl' _
    · exact (Bool.eq_not_of_ne h) ▸ hnot q b
  refine (card_quotient_eq_of_classifier S (fun s => Quotient.mk (A.pieceSetoid τ) s.1)
    (Quotient.ind fun q => ⟨(q, true), rfl⟩) fun s s' => ⟨fun h => ?_, fun h => ?_⟩).symm
  · have hle : A.pieceSetoid τ ≤ S.comap fun q => (q, true) := A.pieceSetoid_le τ
      (fun q => S.trans' (he (q, true)) (hb _ _ _))
      fun q => S.trans' (ht (q, true)) (by rw [← A.turn_fst (q, true)]; exact hb _ _ _)
    exact S.trans' (hb _ _ _) (S.trans' (hle (Quotient.exact h)) (hb _ _ _))
  · refine (sup_le (sameCycle_setoid_le_of_step A.turnPerm (Setoid.ker _) fun s => ?_)
      (sameCycle_setoid_le_of_step (PairedPoints.edgeEnd τ) (Setoid.ker _) fun s => ?_) :
        S ≤ Setoid.ker fun s => Quotient.mk (A.pieceSetoid τ) s.1) h
    · exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (A.turn_fst s).symm))
    · obtain ⟨q, _ | _⟩ := s
      · exact Quotient.sound (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel (τ.symm q) q (Or.inl (τ.apply_symm_apply q))))
      · exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-- The directions of the two strands at a crossing differ as its sign and the levels say. -/
theorem out_rot (D : Diagram.PD) (o : D.Orientation) (c : D.Crossing) (i : ZMod 4) :
    o.out (c, i + 1) = xor (o.out (c, i)) (decide (D.sign o c = 1) != D.isOver (c, i)) := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rw [D.isOver_eq, Diagram.PD.sign]
  rcases hi with rfl | rfl | rfl | rfl
  · show o.out (c, 1) = _
    generalize o.out (c, 0) = x, o.out (c, 1) = y, D.oddOver c = z
    revert x y z; decide
  · show o.out (c, 2) = _
    rw [h2]
    generalize o.out (c, 0) = x, o.out (c, 1) = y, D.oddOver c = z
    revert x y z; decide
  · show o.out (c, 3) = _
    rw [h2, h3]
    generalize o.out (c, 0) = x, o.out (c, 1) = y, D.oddOver c = z
    revert x y z; decide
  · show o.out (c, 0) = _
    rw [h3]
    generalize o.out (c, 0) = x, o.out (c, 1) = y, D.oddOver c = z
    revert x y z; decide

variable (Y : OrientedDiagram)

/-- **The genus from the passages.**  Some paired points present the Gauss diagrams that are left
when the arrows of the virtual crossings are deleted from that of all crossings.  Two of them are on
each classical crossing, and twice the genus of the diagram is the number of classical crossings and
twice the pieces of these points, less their faces. -/
theorem exists_presents_two_mul_genus :
    ∃ (P : Type) (_ : Finite P) (τ : Perm P) (A : PairedPoints P),
      (∀ B, Presents A τ B ↔ (gaussDiagramOf Y.code Y.orientation).IsDeletion
        ({c | Y.isVirtual c = true} : Finset Y.code.Crossing) B) ∧
      Nat.card {q // A.mate q ≠ q} = 2 * Y.numClassical ∧
      2 * Y.genus + Nat.card (Quotient (SameCycle.setoid (A.face τ))) =
        Y.numClassical + 2 * A.numPieces τ := by
  classical
  let G := linkGaussEquiv (gaussDiagramOf Y.code Y.orientation)
  obtain ⟨D, hD⟩ := exists_realises_inl G
  have hm : ∀ a b, D.mate (Sum.inl (a, b)) = Sum.inl (a, !b) := hD.mate_apply
  have hm' : ∀ i, D.mate (Sum.inr i) = Sum.inr i := fun i => hD.mate_of_not_mem (by simp)
  let p : Ends G → Prop := Sum.elim (fun x => Y.isVirtual x.1 = false) fun _ => True
  have hp : ∀ q, p (D.mate q) ↔ p q := by
    rintro (⟨a, b⟩ | i)
    · rw [hm]; rfl
    · rw [hm']
  let A := D.keep p hp
  have hc : ∀ (a : Y.code.Crossing) (b : Bool), Y.isVirtual a = false →
      A.mate (Sum.inl (a, b)) = Sum.inl (a, !b) := fun a b h => (if_pos h).trans (hm a b)
  have hv : ∀ (a : Y.code.Crossing) (b : Bool), Y.isVirtual a = true →
      A.mate (Sum.inl (a, b)) = Sum.inl (a, b) := fun a b h => if_neg (by simp [p, h])
  have hr : ∀ i, A.mate (Sum.inr i) = Sum.inr i := fun i => (if_pos trivial).trans (hm' i)
  refine ⟨Ends G, inferInstance, nextEnd G, A, fun B => ?_, ?_, ?_⟩
  · rw [Published3.Links.PairedPointFaces.presents_keep_iff hD p hp]
    refine iff_of_eq (congrArg (fun S => LinkGaussDiagram.IsDeletion _ S B)
      (Finset.ext fun c => ?_))
    exact (Finset.mem_filter_univ c).trans
      ((iff_of_eq (Bool.not_eq_false _)).trans
        (Finset.mem_filter_univ (p := fun c : Y.code.Crossing => Y.isVirtual c = true) c).symm)
  · let f : Y.ClassicalCrossing × Bool → {q // A.mate q ≠ q} := fun x =>
      ⟨Sum.inl (x.1.1, x.2), fun h => Bool.not_ne_self _ (congrArg Prod.snd (Sum.inl_injective
        ((hc _ _ x.1.2).symm.trans h) :))⟩
    have hf : Function.Bijective f := by
      refine ⟨fun x y h => ?_, ?_⟩
      · have h' : (x.1.1, x.2) = (y.1.1, y.2) := Sum.inl_injective (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg Prod.snd h' :)
      · rintro ⟨⟨a, b⟩ | i, hq⟩
        · exact ⟨(⟨a, (Bool.not_eq_true _).mp fun h => hq (hv a b h)⟩, b), rfl⟩
        · exact absurd (hr i) hq
    rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  let g : Y.code.Dart ⊕ (Fin Y.code.loops × Bool) → Ends G × Bool :=
    Sum.elim (fun d => (Sum.inl (d.1, Y.code.isOver d), Y.orientation.out d))
      fun k => (Sum.inr k.1, k.2)
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, ?_⟩
    · rintro (⟨c, i⟩ | k) (⟨c', i'⟩ | k') h
      · have h1 : (c, Y.code.isOver (c, i)) = (c', Y.code.isOver (c', i')) :=
          Sum.inl_injective (congrArg Prod.fst h :)
        obtain rfl : c = c' := congrArg Prod.fst h1
        have h2 : Y.code.isOver (c, i) = Y.code.isOver (c, i') := congrArg Prod.snd h1
        have h3 : Y.orientation.out (c, i) = Y.orientation.out (c, i') := congrArg Prod.snd h
        rw [Diagram.PD.isOver_eq, Diagram.PD.isOver_eq] at h2
        have key : ∀ (b : Bool) (i i' : ZMod 4), (decide (i = 1 ∨ i = 3) == b) =
            (decide (i' = 1 ∨ i' = 3) == b) → i = i' ∨ i' = i + 2 := by decide
        rcases key _ _ _ h2 with rfl | rfl
        · rfl
        · exact absurd (h3.trans (Y.orientation.out_opp (c, i))) (Bool.not_ne_self _).symm
      · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
      · exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
      · exact congrArg Sum.inr (Prod.ext (Sum.inr_injective (congrArg Prod.fst h :))
          (congrArg Prod.snd h :))
    · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      change Y.code.numCrossings * 4 + Y.code.loops * 2 =
        (Y.code.numCrossings * 2 + Y.code.loops) * 2
      omega
  let J : Perm (Fin Y.code.loops × Bool) := (Equiv.refl _).prodCongr boolNot
  have hturn : ∀ x, A.turnPerm (g x) = g (Perm.sumCongr Y.turn J x) := by
    rintro (⟨c, i⟩ | ⟨k, b⟩)
    · cases h : Y.isVirtual c
      · have h1 := hc c (Y.code.isOver (c, i)) h
        have h2 : Y.turn (c, i) = (c, i + 1) := if_neg (by simp [h])
        have h3 : D.positive (Sum.inl (c, Y.code.isOver (c, i))) = G.isPositive c :=
          hD.positive_apply _ _
        have h4 : D.over (Sum.inl (c, Y.code.isOver (c, i))) = Y.code.isOver (c, i) :=
          hD.over_apply _ _
        have h5 : G.isPositive c = decide (Y.code.sign Y.orientation c = 1) := by
          change decide ((if Y.code.sign Y.orientation c = 1 then (1 : ℤˣ) else -1) = 1) = _
          split_ifs with h <;> simp [h]
        refine (if_neg fun h => Bool.not_ne_self _ (congrArg Prod.snd (Sum.inl_injective
          (h1.symm.trans h) :))).trans (Eq.trans ?_ (congrArg (fun d => g (Sum.inl d)) h2).symm)
        refine Prod.ext (h1.trans (congrArg (fun b => Sum.inl (c, b)) (Y.code.isOver_rot c i).symm))
          (Eq.trans ?_ (out_rot Y.code Y.orientation c i).symm)
        exact congrArg (xor _) (congrArg₂ (· != ·) (h3.trans h5) h4)
      · have h2 : Y.turn (c, i) = (c, i + 2) := if_pos h
        refine (if_pos (hv c (Y.code.isOver (c, i)) h)).trans
          (Eq.trans ?_ (congrArg (fun d => g (Sum.inl d)) h2).symm)
        exact Prod.ext (congrArg (fun b => Sum.inl (c, b)) (Y.code.isOver_opp (c, i)).symm)
          (Y.orientation.out_opp (c, i)).symm
    · exact if_pos (hr k)
  have hedge : ∀ x, PairedPoints.edgeEnd (nextEnd G) (g x) =
      g (Perm.sumCongr Y.code.edgePerm J x) := by
    have hn : ∀ d, Y.orientation.out d = true → nextEnd G (Sum.inl (d.1, Y.code.isOver d)) =
        Sum.inl ((Y.code.edge d).1, Y.code.isOver (Y.code.edge d)) := fun d hd => by
      have h1 := linkGaussEquiv_next (gaussDiagramOf Y.code Y.orientation)
        (passageEquiv Y.code Y.orientation ⟨d, hd⟩)
      have h2 := (passageEquiv Y.code Y.orientation).symm_apply_apply ⟨d, hd⟩
      have h3 : (gaussDiagramOf Y.code Y.orientation).next
          (passageEquiv Y.code Y.orientation ⟨d, hd⟩) =
            ((Y.code.edge d).1, !Y.code.isOver (Y.code.edge d)) := by
        rw [← Y.code.isOver_opp (Y.code.edge d)]
        exact congrArg (fun x : {d : Y.code.Dart // Y.orientation.out d = true} =>
          ((Y.code.edge x.1).1, !Y.code.isOver (Y.code.opp (Y.code.edge x.1)))) h2
      have h4 : G.next (d.1, !!Y.code.isOver d) =
          ((Y.code.edge d).1, !!Y.code.isOver (Y.code.edge d)) := h1.trans (congrArg _ h3)
      rw [Bool.not_not, Bool.not_not] at h4
      exact congrArg Sum.inl h4
    rintro (d | ⟨k, b⟩)
    · have ho := Y.orientation.out_edge d
      cases hd : Y.orientation.out d
      · rw [hd] at ho
        have h := hn _ ho
        rw [Y.code.edge_edge] at h
        refine (congrArg (fun b => PairedPoints.edgeEnd (nextEnd G) (Sum.inl _, b)) hd).trans ?_
        exact Prod.ext ((Equiv.symm_apply_eq _).2 h.symm) ho.symm
      · rw [hd] at ho
        refine (congrArg (fun b => PairedPoints.edgeEnd (nextEnd G) (Sum.inl _, b)) hd).trans ?_
        exact Prod.ext (hn d hd) ho.symm
    · cases b <;> rfl
  have h1 := excess_congr (Equiv.ofBijective g hg) hturn hedge
  rw [excess_sum_circles _ _ J (fun k => Prod.ext rfl (Bool.not_not k.2))
    fun k h => Bool.not_ne_self k.2 (congrArg Prod.snd h)] at h1
  have h2 := FurtherTheory.VirtualGenus.two_mul_genus Y.toLinkDiagram
  rw [← h1, excess, ← numPieces_eq_card_ends] at h2
  change _ = _ + (_ - (Nat.card (Quotient (SameCycle.setoid (A.face (nextEnd G)))) : ℤ)) at h2
  omega

end Checks.VirtualGenus

end
