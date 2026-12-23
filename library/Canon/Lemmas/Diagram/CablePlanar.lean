/-
The blackboard cables of a planar diagram are planar.
-/
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Diagram.TurnSmoothing

/-!
# Cables of planar diagrams are planar

The cable of a code with `k` copies of every component is drawn on the same surface as the code:
each crossing becomes a grid of `k * k` crossings and each arc a band of `k` parallel arcs.  In
particular the cable of a planar code is planar.  The count of the faces of the cable is taken
from its model by darts in `Canon.Lemmas.StateCircles.CablePlanar`.

* `StateCircles.Cable.card_cycles_facePerm_of_genus_zero`: the cable of a diagram of genus zero
  has as many faces as crossings plus twice its number of connected components.
* `Diagram.PD.cableEquiv_rotPerm_mul_edgePerm`: the faces of the cable are the faces of its
  model by darts.
* `Diagram.PD.IsPlanar.cable_const`: the cable of a planar code with `k` copies of every
  component is planar.
-/

namespace StateCircles

/-- A map of darts that commutes with the arcs and with two smoothings sends darts in one
connected component to darts in one connected component. -/
theorem connSetoid_map {G H : Type*} (Ψ : G → H) {e p q : G → G} {α a b : H → H}
    (he : ∀ x, Ψ (e x) = α (Ψ x)) (hp : ∀ x, Ψ (p x) = a (Ψ x)) (hq : ∀ x, Ψ (q x) = b (Ψ x))
    {x y : G} (hxy : connSetoid e p q x y) : connSetoid α a b (Ψ x) (Ψ y) := by
  induction hxy with
  | rel u v huv =>
    rcases huv with rfl | rfl | rfl
    · rw [he]
      exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · rw [hp]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    · rw [hq]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  | refl u => exact Setoid.refl' _ _
  | symm u v _ ih => exact Setoid.symm' _ ih
  | trans u v w _ _ ih1 ih2 => exact Setoid.trans' _ ih1 ih2

/-- A bijection of darts that commutes with the arcs and with two smoothings keeps the number of
connected components. -/
theorem card_connSetoid_eq_of_equiv {G H : Type*} (Ψ : G ≃ H) {e p q : G → G} {α a b : H → H}
    (he : ∀ x, Ψ (e x) = α (Ψ x)) (hp : ∀ x, Ψ (p x) = a (Ψ x)) (hq : ∀ x, Ψ (q x) = b (Ψ x)) :
    Nat.card (Quotient (connSetoid e p q)) = Nat.card (Quotient (connSetoid α a b)) := by
  refine Nat.card_congr (Quotient.congr Ψ fun x y => ⟨connSetoid_map Ψ he hp hq, fun hxy => ?_⟩)
  have h1 := connSetoid_map Ψ.symm (e := α) (p := a) (q := b) (α := e) (a := p) (b := q)
    (fun z => by rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply])
    (fun z => by rw [Equiv.symm_apply_eq, hp, Equiv.apply_symm_apply])
    (fun z => by rw [Equiv.symm_apply_eq, hq, Equiv.apply_symm_apply]) hxy
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1

namespace Cable

open Equiv

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ) {o : H → Bool}
  (ho_α : ∀ d, o (α d) = !o d) (ho_a : ∀ d, o (a d) = !o d) (ho_b : ∀ d, o (b d) = !o d)

include ho_α ho_a ho_b in
/-- **The faces of the cable of a diagram of genus zero.**  If four times the number of faces of
the base diagram is its number of darts plus eight times its number of connected components, the
cable with `m ≥ 1` copies has as many faces as crossings plus twice its number of connected
components. -/
theorem card_cycles_facePerm_of_genus_zero [Finite H] {C : Type*} [Fintype C] [DecidableEq C]
    {cr : H × Fin m × Fin m → C}
    (hcr : IsSmoothingPair (edge α a b t m) (pairB b m) (pairA a m) cr) (hm : 0 < m)
    (hg : 4 * Nat.card (Quotient (Perm.SameCycle.setoid (baseFacePerm h))) =
      Nat.card H + 8 * Nat.card (Quotient (connSetoid α a b)))
    (hC : 4 * Fintype.card C = Nat.card H * (m * m)) :
    Nat.card (Quotient (Perm.SameCycle.setoid (facePerm h m))) =
      Fintype.card C +
        2 * Nat.card (Quotient (connSetoid (edge α a b t m) (pairB b m) (pairA a m))) := by
  obtain ⟨U, hmem, hU⟩ := exists_genus_zero_state h m ho_α ho_a ho_b hcr hm hg hC
  have e1 : statePairing (pairB b m) (pairA a m) cr U = sortB a b t m o := by
    funext x
    unfold sortB
    by_cases hx : cr x ∈ U
    · rw [statePairing_of_mem hx, if_pos ((hmem x).mp hx)]
    · rw [statePairing_of_notMem hx, if_neg fun he => hx ((hmem x).mpr he)]
  have e2 : statePairing (pairA a m) (pairB b m) cr U = sortA a b t m o := by
    funext x
    unfold sortA
    by_cases hx : cr x ∈ U
    · rw [statePairing_of_mem hx, if_pos ((hmem x).mp hx)]
    · rw [statePairing_of_notMem hx, if_neg fun he => hx ((hmem x).mpr he)]
  rw [e1, e2] at hU
  rw [card_cycles_facePerm h m ho_α ho_a ho_b]
  omega

end Cable

end StateCircles

namespace Diagram

namespace PD

open StateCircles

/-- A step around a face of the cable with `k` copies of every component is a face step of the
cable of the dart model. -/
theorem cableEquiv_rotPerm_mul_edgePerm (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableEquiv k (((D.cable fun _ => k).rotPerm * (D.cable fun _ => k).edgePerm) x) =
      Cable.facePerm D.isBase k (D.cableEquiv k x) := by
  change D.cableEquiv k ((D.cable fun _ => k).rot ((D.cable fun _ => k).edge x)) = _
  rw [Cable.facePerm_apply, ← cableEquiv_edge, rot_eq_ite_smooth]
  unfold Cable.rot
  beta_reduce
  rw [← cableEquiv_isOver]
  cases (D.cable fun _ => k).isOver ((D.cable fun _ => k).edge x)
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
    exact D.cableEquiv_smooth_false k _
  · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
    exact D.cableEquiv_smooth_true k _

/-- **The blackboard cables of a planar diagram are planar.**  The cable of a planar code with
`k` copies of every component is a planar code. -/
theorem IsPlanar.cable_const {D : PD} (hD : D.IsPlanar) (k : ℕ) :
    (D.cable fun _ => k).IsPlanar := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : (D.cable fun _ => 0).numCrossings = 0 := by
      rw [D.numCrossings_cable_const]
      ring
    have hempty : IsEmpty (D.cable fun _ => 0).Dart := by
      refine ⟨fun d => ?_⟩
      have := d.1.isLt
      omega
    unfold IsPlanar
    rw [(numPieces_eq_zero_iff _).2 h0, h0]
    unfold numFaces
    rw [numCycles_eq_natCard]
    simp
  · obtain ⟨χ, h1, h2⟩ := hD.exists_checkerboard
    have hcr := (D.cable fun _ => k).isSmoothingPair.symm.of_equiv (D.cableEquiv k)
      (D.cableEquiv_edge k) (D.cableEquiv_smooth_true k) (D.cableEquiv_smooth_false k)
    have hfaces := Cable.card_cycles_facePerm_of_genus_zero D.isBase k h2
      (D.checkerboard_smooth h1 h2 _) (D.checkerboard_smooth h1 h2 _) hcr hk
      hD.card_cycles_baseFacePerm
      (by rw [Fintype.card_fin, D.numCrossings_cable_const, Nat.card_eq_fintype_card,
        D.fintype_card_dart]; ring)
    have hconn := card_connSetoid_eq_of_equiv (D.cableEquiv k) (D.cableEquiv_edge k)
      (D.cableEquiv_smooth_true k) (D.cableEquiv_smooth_false k)
    rw [connSetoid_comm, (D.cable fun _ => k).card_connSetoid] at hconn
    have e := D.cableEquiv_rotPerm_mul_edgePerm k
    have key := Equiv.Perm.card_cycles_eq_of_semiconj
      ((D.cable fun _ => k).rotPerm * (D.cable fun _ => k).edgePerm)
      (Cable.facePerm D.isBase k) (D.cableEquiv k) (D.cableEquiv k).symm ?_ ?_ ?_ ?_
    · unfold IsPlanar numFaces
      rw [numCycles_eq_natCard, key, hfaces, Fintype.card_fin, ← hconn]
    · intro x
      exact ⟨1, by rw [zpow_one, e]⟩
    · intro y
      refine ⟨1, ?_⟩
      rw [zpow_one, Equiv.eq_symm_apply, e, Equiv.apply_symm_apply]
    · intro y
      rw [Equiv.apply_symm_apply]
    · intro x
      rw [Equiv.symm_apply_apply]

end PD

end Diagram
