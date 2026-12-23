/-
Strands of the blackboard cable with `k` copies of every component, and the signs of the
crossings between two of them.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.DartBase
import Canon.Lemmas.StateCircles.CableStrands

/-!
# Strands of a blackboard cable and the crossings between them

In the blackboard cable with `k` copies of every component of an oriented diagram, every strand
is one of the `k` parallel copies of a strand of the diagram.

* `StateCircles.Cable.sameCycle_strandPerm_iff`: in the model of the cable on darts, two darts
  lie on one oriented strand of the cable exactly when their darts of the base diagram lie on one
  oriented strand and the numbers of their parallel copies agree.
* `Diagram.PD.cableCopy`: the number of the parallel copy on which a dart of the cable lies.
* `Diagram.PD.componentOf_cable_const_eq_iff`: two darts of the cable lie on one component
  exactly when they lie beside the same component of the diagram, on the same parallel copy.
* `Diagram.PD.sum_sign_cable_const`: the crossings at which a given copy of one component passes
  over a given copy of a component correspond to the crossings of the diagram at which the first
  component passes over the second, with the same signs; so the two signed counts agree.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)
  {out : H → Bool}

include h in
/-- **Strands of the cable.**  For an oriented base diagram, two darts of the `m`-th cable lie
on one oriented strand of the cable exactly when their darts of the base diagram lie on one
oriented strand and they lie on the same one of its `m` parallel copies. -/
theorem sameCycle_strandPerm_iff (ho_α : ∀ d, out (α d) = !out d)
    (ho_ab : ∀ d, out (a (b d)) = !out d) (x y : H × Fin m × Fin m) :
    (strandPerm h m).SameCycle x y ↔
      (baseStrandPerm h).SameCycle x.1 y.1 ∧
        strandIdx t out m x.1 x.2.1 = strandIdx t out m y.1 y.2.1 := by
  have key := Perm.sameCycle_iff_of_semiconj (strandPerm h m)
    ((baseStrandPerm h).prodCongr (Equiv.refl (Fin m))) (strandOf t out m) (strandDart t out m)
    ?_ ?_ ?_ x y
  · rw [key, Perm.sameCycle_prodCongr_refl]
    rfl
  · rintro ⟨d, r, s⟩
    by_cases hs : (s : ℕ) = 0
    · rw [strandPerm_of_eq_zero h m d r s hs]
      refine ⟨1, ?_⟩
      rw [zpow_one]
      show (a (b (α d)), strandIdx t out m d r) =
        (a (b (α d)), strandIdx t out m (a (b (α d))) (flip α t m d r).rev)
      rw [strandIdx_flip_rev h m ho_α ho_ab]
    · rw [strandPerm_of_ne_zero h m d r s hs]
      exact Perm.SameCycle.refl _ _
  · rintro ⟨d, k⟩
    have h1 : (strandPerm h m).SameCycle (strandDart t out m (d, k))
        (strandPerm h m (strandDart t out m (d, k))) := ⟨1, by rw [zpow_one]⟩
    refine h1.trans ?_
    show (strandPerm h m).SameCycle (strandPerm h m (d, strandIdx t out m d k, ⟨0, k.pos⟩))
      (a (b (α d)), strandIdx t out m (a (b (α d))) k, ⟨0, k.pos⟩)
    rw [strandPerm_of_eq_zero h m d _ _ rfl]
    have e : (flip α t m d (strandIdx t out m d k)).rev = strandIdx t out m (a (b (α d))) k := by
      have e1 := strandIdx_flip_rev h m ho_α ho_ab d (strandIdx t out m d k)
      rw [strandIdx_strandIdx] at e1
      have e2 := congrArg (strandIdx t out m (a (b (α d)))) e1
      rw [strandIdx_strandIdx] at e2
      exact e2
    rw [e]
    exact sameCycle_strandPerm_side h m _ _ _
  · rintro ⟨d, r, s⟩
    show (strandPerm h m).SameCycle (d, r, s)
      (d, strandIdx t out m d (strandIdx t out m d r), ⟨0, _⟩)
    rw [strandIdx_strandIdx]
    exact sameCycle_strandPerm_side h m d r s

end Cable

end StateCircles

namespace Diagram

namespace PD

open StateCircles

/-- The number of the parallel copy on which a dart of the cable with `k` copies of every
component lies, counted from a fixed side of the oriented strand of the diagram beside which it
runs. -/
noncomputable def cableCopy (D : PD) (o : D.Orientation) (k : ℕ)
    (x : (D.cable fun _ => k).Dart) : Fin k :=
  Cable.strandIdx (fun d => !D.isOver d) o.out k (D.cableEquiv k x).1 (D.cableEquiv k x).2.1

/-- The dart of the diagram beside which a dart of the cable runs is the dart with the same
number at the crossing whose grid contains it. -/
theorem cableEquiv_fst (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    (D.cableEquiv k x).1 = ((D.cableTriple (fun _ => k) x.1).1, x.2) :=
  rfl

/-- Passing straight across a crossing of the cable, in coordinates. -/
theorem cableEquiv_opp (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableEquiv k ((D.cable fun _ => k).opp x) =
      (D.opp (D.cableEquiv k x).1, (D.cableEquiv k x).2.1.rev, (D.cableEquiv k x).2.2.rev) := by
  rw [← smooth_false_smooth_true, cableEquiv_smooth_false, cableEquiv_smooth_true,
    ← smooth_false_smooth_true]
  rfl

/-- One step along a strand of the cable is one step of the model of the cable. -/
theorem cableEquiv_strandStep (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableEquiv k (((D.cable fun _ => k).oppPerm * (D.cable fun _ => k).edgePerm) x) =
      Cable.strandPerm D.isBase k (D.cableEquiv k x) := by
  change D.cableEquiv k ((D.cable fun _ => k).opp ((D.cable fun _ => k).edge x)) = _
  rw [← smooth_false_smooth_true, cableEquiv_smooth_false, cableEquiv_smooth_true,
    cableEquiv_edge]
  rfl

/-- The number of the parallel copy does not change along an arc of the cable. -/
theorem cableCopy_edge (D : PD) (o : D.Orientation) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableCopy o k ((D.cable fun _ => k).edge x) = D.cableCopy o k x := by
  unfold cableCopy
  rw [cableEquiv_edge]
  by_cases hs : ((D.cableEquiv k x).2.2 : ℕ) = 0
  · have e : Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k (D.cableEquiv k x) =
        (D.edge (D.cableEquiv k x).1,
          Cable.flip D.edge (fun d => !D.isOver d) k (D.cableEquiv k x).1
            (D.cableEquiv k x).2.1, (D.cableEquiv k x).2.2) := dif_pos hs
    rw [e]
    exact Cable.strandIdx_flip k o.out_edge _ _
  · have e : Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k (D.cableEquiv k x) =
        (D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.cableEquiv k x).1),
          (D.cableEquiv k x).2.1.rev,
          ⟨k - (D.cableEquiv k x).2.2,
            Nat.sub_lt (D.cableEquiv k x).2.2.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e]
    exact Cable.strandIdx_ab_rev D.isBase k
      (fun d => by rw [smooth_false_smooth_true]; exact o.out_opp d) _ _

/-- The number of the parallel copy does not change across a crossing of the cable. -/
theorem cableCopy_opp (D : PD) (o : D.Orientation) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableCopy o k ((D.cable fun _ => k).opp x) = D.cableCopy o k x := by
  unfold cableCopy
  rw [cableEquiv_opp, ← smooth_false_smooth_true]
  exact Cable.strandIdx_ab_rev D.isBase k
    (fun d => by rw [smooth_false_smooth_true]; exact o.out_opp d) _ _

/-- The strand of the diagram beside which the far end of an arc of the cable runs is reached
from a dart of the diagram exactly when the far end of the arc of the diagram is. -/
theorem sameCycle_cableEquiv_edge_fst (D : PD) (k : ℕ) (d : D.Dart)
    (y : (D.cable fun _ => k).Dart) :
    (D.oppPerm * D.edgePerm).SameCycle d (D.cableEquiv k ((D.cable fun _ => k).edge y)).1 ↔
      (D.oppPerm * D.edgePerm).SameCycle d (D.edge (D.cableEquiv k y).1) := by
  rw [cableEquiv_edge]
  by_cases hs : ((D.cableEquiv k y).2.2 : ℕ) = 0
  · have e : Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k (D.cableEquiv k y) =
        (D.edge (D.cableEquiv k y).1,
          Cable.flip D.edge (fun d => !D.isOver d) k (D.cableEquiv k y).1
            (D.cableEquiv k y).2.1, (D.cableEquiv k y).2.2) := dif_pos hs
    rw [e]
  · have e : Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k (D.cableEquiv k y) =
        (D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.cableEquiv k y).1),
          (D.cableEquiv k y).2.1.rev,
          ⟨k - (D.cableEquiv k y).2.2,
            Nat.sub_lt (D.cableEquiv k y).2.2.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e]
    have e2 : D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.cableEquiv k y).1) =
        (D.oppPerm * D.edgePerm) (D.edge (D.cableEquiv k y).1) := by
      rw [smooth_false_smooth_true]
      change _ = D.opp (D.edge (D.edge (D.cableEquiv k y).1))
      rw [D.edge_edge]
    rw [e2, Equiv.Perm.sameCycle_apply_right]

/-- **The components of a cable.**  In the cable with `k` copies of every component of an
oriented diagram, two darts lie on one component exactly when the darts of the diagram beside
which they run lie on one component and the two darts lie on the same parallel copy of it. -/
theorem componentOf_cable_const_eq_iff (D : PD) (o : D.Orientation) (k : ℕ)
    (x y : (D.cable fun _ => k).Dart) :
    (D.cable fun _ => k).componentOf x = (D.cable fun _ => k).componentOf y ↔
      D.componentOf (D.cableEquiv k x).1 = D.componentOf (D.cableEquiv k y).1 ∧
        D.cableCopy o k x = D.cableCopy o k y := by
  have hconj : ∀ u v : (D.cable fun _ => k).Dart,
      ((D.cable fun _ => k).oppPerm * (D.cable fun _ => k).edgePerm).SameCycle u v ↔
        (Cable.strandPerm D.isBase k).SameCycle (D.cableEquiv k u) (D.cableEquiv k v) := by
    intro u v
    refine Equiv.Perm.sameCycle_iff_of_semiconj _ _ (D.cableEquiv k) (D.cableEquiv k).symm
      ?_ ?_ ?_ u v
    · intro z
      exact ⟨1, by rw [zpow_one, cableEquiv_strandStep]⟩
    · intro z
      refine ⟨1, ?_⟩
      rw [zpow_one, Equiv.eq_symm_apply, cableEquiv_strandStep, Equiv.apply_symm_apply]
    · intro z
      rw [Equiv.symm_apply_apply]
  have hmodel := Cable.sameCycle_strandPerm_iff D.isBase k o.out_edge
    (fun d => by rw [smooth_false_smooth_true]; exact o.out_opp d)
  have hb : Cable.baseStrandPerm D.isBase = D.oppPerm * D.edgePerm :=
    Equiv.ext fun d => D.smooth_false_smooth_true (D.edge d)
  rw [componentOf_eq_iff_sameCycle, componentOf_eq_iff_sameCycle, hconj, hconj, hmodel, hmodel,
    hb, sameCycle_cableEquiv_edge_fst]
  have h3 : Cable.strandIdx (fun d => !D.isOver d) o.out k
      (D.cableEquiv k ((D.cable fun _ => k).edge y)).1
      (D.cableEquiv k ((D.cable fun _ => k).edge y)).2.1 =
      Cable.strandIdx (fun d => !D.isOver d) o.out k (D.cableEquiv k y).1
        (D.cableEquiv k y).2.1 := D.cableCopy_edge o k y
  rw [h3]
  exact or_and_right.symm

/-- At a crossing of the cable, the row of the dart on the under strand is the column of the dart
on the over strand, read in the same order or in the opposite order according to which of the two
strands of the crossing of the diagram is the over strand. -/
theorem cableEquiv_under (D : PD) (k : ℕ) (q : (D.cable fun _ => k).Crossing) :
    (D.cableEquiv k (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 0 else 1)).2.1 =
      if D.oddOver (D.cableTriple (fun _ => k) q).1 then
        (D.cableEquiv k (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 1 else 0)).2.2
      else
        (D.cableEquiv k
          (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 1 else 0)).2.2.rev := by
  have hodd : (D.cable fun _ => k).isOver (q, 1) = D.oddOver (D.cableTriple (fun _ => k) q).1 :=
    rfl
  cases h : D.oddOver (D.cableTriple (fun _ => k) q).1
  · have h0 : (D.cable fun _ => k).isOver (q, 0) = true := by
      have h1 := (D.cable fun _ => k).isOver_rot q 0
      rw [zero_add, hodd, h] at h1
      revert h1
      cases (D.cable fun _ => k).isOver (q, 0) <;> simp
    have e : (q, (1 : ZMod 4)) = (D.cable fun _ => k).smooth (fun _ => true) (q, 0) := by
      unfold smooth
      rw [if_pos h0]
      rfl
    simp only [Bool.false_eq_true, if_false]
    rw [e, cableEquiv_smooth_true]
    rfl
  · have e : (q, (0 : ZMod 4)) = (D.cable fun _ => k).smooth (fun _ => false) (q, 1) := by
      unfold smooth
      rw [if_neg (by rw [hodd, h]; simp)]
      rfl
    simp only [if_true]
    rw [e, cableEquiv_smooth_false]
    rfl

/-- **Crossings between two parallel copies.**  Let the cable with `k` copies of every component
of an oriented diagram be directed so that every copy runs in the direction of its strand.  The
crossings of the cable at which the strand through the dart `x` passes over the strand through
the dart `y` correspond to the crossings of the diagram at which the component beside which `x`
runs passes over the component beside which `y` runs, and corresponding crossings have the same
sign; so the signs add up to the same number.  This holds also when `x` and `y` lie on one strand
of the cable or on two copies of one component. -/
theorem sum_sign_cable_const (D : PD) (o : D.Orientation) (k : ℕ)
    (oE : (D.cable fun _ => k).Orientation)
    (hoE : ∀ z : (D.cable fun _ => k).Dart,
      oE.out z = o.out ((D.cableTriple (fun _ => k) z.1).1, z.2))
    (x y : (D.cable fun _ => k).Dart) :
    (∑ q with
        (D.cable fun _ => k).componentOf (q, if (D.cable fun _ => k).oddOver q then 1 else 0) =
            (D.cable fun _ => k).componentOf x ∧
          (D.cable fun _ => k).componentOf (q, if (D.cable fun _ => k).oddOver q then 0 else 1) =
            (D.cable fun _ => k).componentOf y,
        (D.cable fun _ => k).sign oE q) =
      ∑ c with
        D.componentOf (c, if D.oddOver c then 1 else 0) =
            D.componentOf ((D.cableTriple (fun _ => k) x.1).1, x.2) ∧
          D.componentOf (c, if D.oddOver c then 0 else 1) =
            D.componentOf ((D.cableTriple (fun _ => k) y.1).1, y.2),
        D.sign o c := by
  classical
  -- the copy on which a dart lies, and the order in which the columns are read
  have hidx : ∀ (d : D.Dart) (r : Fin k),
      Cable.strandIdx (fun d => !D.isOver d) o.out k d
        (Cable.strandIdx (fun d => !D.isOver d) o.out k d r) = r :=
    fun d r => Cable.strandIdx_strandIdx _ _ k d r
  have hG : ∀ (c : D.Crossing) (s : Fin k),
      (if D.oddOver c then (if D.oddOver c then s else s.rev)
        else (if D.oddOver c then s else s.rev).rev) = s := by
    intro c s
    cases D.oddOver c <;> simp
  -- the copy of the strand under a crossing of the cable
  have hunder : ∀ q : (D.cable fun _ => k).Crossing,
      D.cableCopy o k (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 0 else 1) =
        Cable.strandIdx (fun d => !D.isOver d) o.out k
          ((D.cableTriple (fun _ => k) q).1,
            if D.oddOver (D.cableTriple (fun _ => k) q).1 then 0 else 1)
          (if D.oddOver (D.cableTriple (fun _ => k) q).1 then
            (D.cableEquiv k
              (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 1 else 0)).2.2
          else
            (D.cableEquiv k
              (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 1 else 0)).2.2.rev) := by
    intro q
    rw [← D.cableEquiv_under k q]
    rfl
  -- when a crossing of the cable is counted on the left
  have hmem : ∀ q : (D.cable fun _ => k).Crossing,
      ((D.cable fun _ => k).componentOf (q, if (D.cable fun _ => k).oddOver q then 1 else 0) =
            (D.cable fun _ => k).componentOf x ∧
          (D.cable fun _ => k).componentOf (q, if (D.cable fun _ => k).oddOver q then 0 else 1) =
            (D.cable fun _ => k).componentOf y) ↔
        (D.componentOf ((D.cableTriple (fun _ => k) q).1,
              if D.oddOver (D.cableTriple (fun _ => k) q).1 then 1 else 0) =
            D.componentOf ((D.cableTriple (fun _ => k) x.1).1, x.2) ∧
          D.componentOf ((D.cableTriple (fun _ => k) q).1,
              if D.oddOver (D.cableTriple (fun _ => k) q).1 then 0 else 1) =
            D.componentOf ((D.cableTriple (fun _ => k) y.1).1, y.2)) ∧
          D.cableCopy o k (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 1 else 0) =
            D.cableCopy o k x ∧
          D.cableCopy o k (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 0 else 1) =
            D.cableCopy o k y := by
    intro q
    rw [D.componentOf_cable_const_eq_iff o, D.componentOf_cable_const_eq_iff o]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  -- the crossing of the cable in the grid of `c` between the two copies
  let X : D.Crossing → (D.cable fun _ => k).Dart := fun c =>
    (D.cableEquiv k).symm ((c, if D.oddOver c then 1 else 0),
      Cable.strandIdx (fun d => !D.isOver d) o.out k (c, if D.oddOver c then 1 else 0)
        (D.cableCopy o k x),
      if D.oddOver c then
        Cable.strandIdx (fun d => !D.isOver d) o.out k (c, if D.oddOver c then 0 else 1)
          (D.cableCopy o k y)
      else
        (Cable.strandIdx (fun d => !D.isOver d) o.out k (c, if D.oddOver c then 0 else 1)
          (D.cableCopy o k y)).rev)
  have hX : ∀ c, D.cableEquiv k (X c) = ((c, if D.oddOver c then 1 else 0),
      Cable.strandIdx (fun d => !D.isOver d) o.out k (c, if D.oddOver c then 1 else 0)
        (D.cableCopy o k x),
      if D.oddOver c then
        Cable.strandIdx (fun d => !D.isOver d) o.out k (c, if D.oddOver c then 0 else 1)
          (D.cableCopy o k y)
      else
        (Cable.strandIdx (fun d => !D.isOver d) o.out k (c, if D.oddOver c then 0 else 1)
          (D.cableCopy o k y)).rev) :=
    fun c => (D.cableEquiv k).apply_symm_apply _
  have hX1 : ∀ c, (D.cableTriple (fun _ => k) (X c).1).1 = c := fun c =>
    congrArg (fun z => z.1.1) (hX c)
  have hX2 : ∀ c, (X c).2 = if D.oddOver c then 1 else 0 := fun c =>
    congrArg (fun z => z.1.2) (hX c)
  have hX3 : ∀ c, X c = ((X c).1, if D.oddOver c then 1 else 0) := fun c =>
    Prod.ext rfl (hX2 c)
  refine Finset.sum_nbij' (fun q => (D.cableTriple (fun _ => k) q).1) (fun c => (X c).1)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, ((hmem q).1 hq.2).1⟩
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, (hmem (X c).1).2 ?_⟩
    rw [hunder, hX1 c, ← hX3 c, hX c]
    refine ⟨hc.2, ?_, ?_⟩
    · change Cable.strandIdx (fun d => !D.isOver d) o.out k (D.cableEquiv k (X c)).1
        (D.cableEquiv k (X c)).2.1 = _
      rw [hX c]
      exact hidx _ _
    · dsimp only
      rw [hG c]
      exact hidx _ _
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨-, h3, h4⟩ := (hmem q).1 hq.2
    have key : X (D.cableTriple (fun _ => k) q).1 =
        (q, if D.oddOver (D.cableTriple (fun _ => k) q).1 then 1 else 0) := by
      rw [Equiv.symm_apply_eq]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only
        rw [← h3]
        exact hidx _ _
      · dsimp only
        rw [hunder] at h4
        rw [← h4, hidx]
        exact hG _ _
    exact congrArg Prod.fst key
  · intro c _
    exact hX1 c
  · intro q _
    unfold sign
    rw [hoE, hoE]
    rfl

end PD

end Diagram
