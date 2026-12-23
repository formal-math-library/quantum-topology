/-
The circles of the states of the blackboard cables of a link diagram.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.DartBase
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.StateCount
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.StateCircles.CableDeleteCount
import Canon.Lemmas.StateCircles.CablePlanar
import Canon.Lemmas.StateSum.TopCoeff

/-!
# Circles of the states of blackboard cables

The model-free results on the cable of a diagram recorded by darts
(`Canon.Lemmas.StateCircles.Cable` and the files after it) are brought to the codes of link
diagrams and their blackboard cables `Diagram.PD.cable`.

* `Diagram.PD.isWeight_strandMult`: numbers of copies of the components that are at most `N` and
  of the parity of `N` give a weight in the sense of `StateCircles.Cable.IsWeight`.
* `StateCircles.Cable.not_circleSetoid_of_model`, `StateCircles.Cable.numCircles_of_model`,
  `StateCircles.Cable.exists_numCircles_insert_of_model`: the results on the model of the cable,
  for darts named through a bijection with the model.
* `Diagram.PD.circleSetoid_smooth_true_iff`: the loops of the all-`A` state graph in terms of
  darts.
* `Diagram.PD.coeff_kauffmanBracket_top`, `Diagram.PD.coeff_kauffmanBracket_top_ne_zero`: the
  top coefficient of the bracket of an `A`-adequate diagram.
* `Diagram.PD.IsPlanar.card_cycles_baseFacePerm`: the face count of a planar code.
* `Diagram.PD.dartCircle_cable_ne`: the blackboard cables of an `A`-adequate diagram are
  `A`-adequate.
* `Diagram.PD.coeff_kauffmanBracket_cable_top_eq_zero`: the bracket of the `k`-th cable, `k ≥ 2`,
  of a planar diagram that is not `A`-adequate has no term of the highest possible exponent.
* `Diagram.PD.numCircles_cable_const`, `Diagram.PD.numComponents_cable_const`: the cable with `k`
  copies of every component has `k` times the circles of the all-`A` state and `k` times the
  components of the diagram.
-/

namespace StateCircles

/-- A map of darts that commutes with the arcs and with the smoothing sends darts on one closed
curve to darts on one closed curve. -/
theorem circleSetoid_map {G H : Type*} (Ψ : G → H) {e p : G → G} {α τ : H → H}
    (he : ∀ x, Ψ (e x) = α (Ψ x)) (hp : ∀ x, Ψ (p x) = τ (Ψ x)) {x y : G}
    (hxy : circleSetoid e p x y) : circleSetoid α τ (Ψ x) (Ψ y) := by
  induction hxy with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · rw [he]
      exact circleSetoid_apply_left α τ _
    · rw [hp]
      exact circleSetoid_apply_right α τ _
  | refl u => exact Setoid.refl' _ _
  | symm u v _ ih => exact Setoid.symm' _ ih
  | trans u v w _ _ ih1 ih2 => exact Setoid.trans' _ ih1 ih2

/-- A bijection of darts that commutes with the arcs and with the smoothing identifies the closed
curves of the two smoothings. -/
theorem circleSetoid_equiv_iff {G H : Type*} (Ψ : G ≃ H) {e p : G → G} {α τ : H → H}
    (he : ∀ x, Ψ (e x) = α (Ψ x)) (hp : ∀ x, Ψ (p x) = τ (Ψ x)) (x y : G) :
    circleSetoid e p x y ↔ circleSetoid α τ (Ψ x) (Ψ y) := by
  refine ⟨circleSetoid_map Ψ he hp, fun hxy => ?_⟩
  have h1 := circleSetoid_map Ψ.symm (e := α) (p := τ) (α := e) (τ := p)
    (fun z => by rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply])
    (fun z => by rw [Equiv.symm_apply_eq, hp, Equiv.apply_symm_apply]) hxy
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1

/-- A bijection of darts that commutes with the arcs and with the smoothing keeps the number of
closed curves. -/
theorem numCircles_eq_of_equiv {G H : Type*} (Ψ : G ≃ H) {e p : G → G} {α τ : H → H}
    (he : ∀ x, Ψ (e x) = α (Ψ x)) (hp : ∀ x, Ψ (p x) = τ (Ψ x)) :
    numCircles e p = numCircles α τ :=
  Nat.card_congr (Quotient.congr Ψ fun x y => circleSetoid_equiv_iff Ψ he hp x y)

/-- A smoothing pair is carried along a bijection of darts that commutes with the arcs and the
two smoothings. -/
theorem IsSmoothingPair.of_equiv {G H C : Type*} {e p q : G → G} {α a b : H → H} {crG : G → C}
    (hG : IsSmoothingPair e p q crG) (Ψ : G ≃ H) (he : ∀ x, Ψ (e x) = α (Ψ x))
    (hp : ∀ x, Ψ (p x) = a (Ψ x)) (hq : ∀ x, Ψ (q x) = b (Ψ x)) :
    IsSmoothingPair α a b (fun z => crG (Ψ.symm z)) where
  α_α d := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← he, ← he, hG.α_α]
  α_ne d hd := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← he] at hd
    exact hG.α_ne x (Ψ.injective hd)
  a_a d := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← hp, ← hp, hG.a_a]
  a_ne d hd := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← hp] at hd
    exact hG.a_ne x (Ψ.injective hd)
  b_b d := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← hq, ← hq, hG.b_b]
  b_ne d hd := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← hq] at hd
    exact hG.b_ne x (Ψ.injective hd)
  a_b d := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← hq, ← hp, ← hp, ← hq, hG.a_b]
  cr_a d := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← hp, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hG.cr_a]
  cr_b d := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    rw [← hq, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hG.cr_b]
  fibre d d' hc := by
    obtain ⟨x, rfl⟩ := Ψ.surjective d
    obtain ⟨x', rfl⟩ := Ψ.surjective d'
    simp only [Equiv.symm_apply_apply] at hc
    rcases hG.fibre x x' hc with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hp x))
    · exact Or.inr (Or.inr (Or.inl (hq x)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hp, hq])))

namespace Cable

open Equiv

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)
  {G : Type*} {e p q : G → G} (Ψ : G ≃ H × Fin m × Fin m)
  (he : ∀ x, Ψ (e x) = edge α a b t m (Ψ x)) (hp : ∀ x, Ψ (p x) = pairA a m (Ψ x))
  (hq : ∀ x, Ψ (q x) = pairB b m (Ψ x))

include h he hp hq in
/-- **The cable of a diagram without loops has no loops**, for darts named through a bijection
with the model of the cable: if at no crossing of the base diagram the two `a`-arcs lie on one
closed curve, the same holds for the cable. -/
theorem not_circleSetoid_of_model (hD : ∀ d, ¬ circleSetoid α a d (b d)) (x : G) :
    ¬ circleSetoid e p x (q x) := by
  rw [circleSetoid_equiv_iff Ψ he hp, hq]
  exact not_circleSetoid_pairB h m hD (Ψ x)

include h he hp in
/-- The smoothing by `a` of the cable has `m` closed curves for every closed curve of the
smoothing by `a` of the base diagram, for darts named through a bijection with the model of the
cable. -/
theorem numCircles_of_model [Finite H] : numCircles e p = numCircles α a * m := by
  rw [numCircles_eq_of_equiv Ψ he hp]
  have h1 := card_sameCycle_quotient (α := edgePerm h m) (τ := pairAPerm h m) (edge_edge h m)
    (edge_ne h m) (pairA_pairA h m) (pairA_ne h m)
  have h2 := card_sameCycle_quotient (α := baseEdgePerm h) (τ := baseAPerm h) h.α_α h.α_ne
    h.a_a h.a_ne
  have h3 := card_cycles h m
  have e1 : numCircles (edgePerm h m) (pairAPerm h m) = numCircles (edge α a b t m) (pairA a m) :=
    rfl
  have e2 : numCircles (baseEdgePerm h) (baseAPerm h) = numCircles α a := rfl
  have e3 : pairAPerm h m * edgePerm h m = stepPerm h m := rfl
  have e4 : baseAPerm h * baseEdgePerm h = baseStepPerm h := rfl
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  rw [h1, h2, mul_assoc] at h3
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h3

include h he hp hq in
/-- **A loop of a planar base diagram splits a curve in every extreme state of the cable**, for
darts named through a bijection with the model of the cable.  Let the base diagram have genus
zero and a two-colouring reversed by the arcs and the smoothings, let `m ≥ 2`, and let the two
`a`-arcs at some crossing of the base diagram lie on one closed curve.  Then there is a crossing
`y` of the cable such that, in every state not smoothing `y` by `q` whose number of closed curves
exceeds that of the smoothing by `p` by the number of its crossings smoothed by `q`, smoothing `y`
by `q` as well gives one more closed curve. -/
theorem exists_numCircles_insert_of_model [Finite H] {C : Type*} [Fintype C] [DecidableEq C]
    {crG : G → C} (hG : IsSmoothingPair e q p crG) (hm : 2 ≤ m) {o : H → Bool}
    (ho_α : ∀ d, o (α d) = !o d) (ho_a : ∀ d, o (a d) = !o d) (ho_b : ∀ d, o (b d) = !o d)
    (hg : 4 * Nat.card (Quotient (Perm.SameCycle.setoid (baseFacePerm h))) =
      Nat.card H + 8 * Nat.card (Quotient (connSetoid α a b)))
    (hC : 4 * Fintype.card C = Nat.card H * (m * m)) (d : H) (hl : circleSetoid α a d (b d)) :
    ∃ y : C, ∀ S : Finset C, y ∉ S →
      numCircles e (statePairing q p crG S) = numCircles e p + S.card →
      numCircles e (statePairing q p crG (insert y S)) =
        numCircles e (statePairing q p crG S) + 1 := by
  have hcr := hG.of_equiv Ψ he hq hp
  have hst : ∀ S : Finset C, numCircles e (statePairing q p crG S) =
      numCircles (edge α a b t m)
        (statePairing (pairB b m) (pairA a m) (fun z => crG (Ψ.symm z)) S) := by
    intro S
    refine numCircles_eq_of_equiv Ψ he fun x => ?_
    unfold statePairing
    simp only [Equiv.symm_apply_apply]
    split_ifs
    · exact hq x
    · exact hp x
  have h0 : numCircles e p = numCircles (edge α a b t m) (pairA a m) :=
    numCircles_eq_of_equiv Ψ he hp
  have hm0 : 0 < m := by omega
  refine ⟨crG (Ψ.symm (d, ⟨0, hm0⟩, ⟨m - 1, by omega⟩)), fun S hy hS => ?_⟩
  rw [hst, hst]
  rw [hst, h0] at hS
  exact numCircles_insert_of_base_loop h m ho_α ho_a ho_b hcr hm hg hC d hl ⟨0, hm0⟩
    ⟨m - 1, by omega⟩ (by simp only; omega) S hy hS

end Cable

end StateCircles

namespace Diagram

namespace PD

open StateCircles LinkPoly

/-- Numbers of copies of the components that are at most `N` and have the parity of `N` give a
weight on the darts: the number of copies of the strand through a dart. -/
theorem isWeight_strandMult (D : PD) (m : D.Component → ℕ) (N : ℕ) (hm : ∀ i, m i ≤ N)
    (hpar : ∀ i, Even (N - m i)) :
    Cable.IsWeight D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
      (D.strandMult m) N where
  w_α := D.strandMult_edge m
  w_ab d := by rw [smooth_false_smooth_true, strandMult_opp]
  w_le _ := hm _
  w_even _ := hpar _

/-- The two arcs of the `A`-smoothing at a crossing lie on one circle of the all-`A` state
exactly when a dart at the crossing lies on one closed curve with the dart joined to it by the
`B`-smoothing; this does not depend on the dart. -/
theorem circleSetoid_smooth_true_iff (D : PD) (d : D.Dart) :
    StateCircles.circleSetoid D.edge (D.smooth fun _ => false) d (D.smooth (fun _ => true) d) ↔
      D.dartCircle (fun _ => false) (d.1, 0) = D.dartCircle (fun _ => false) (d.1, 2) := by
  rw [dartCircle_eq_iff_circleSetoid]
  have hP := D.isSmoothingPair
  have hA : ∀ x, StateCircles.circleSetoid D.edge (D.smooth fun _ => false) x
      (D.smooth (fun _ => false) x) := fun x => circleSetoid_apply_right _ _ x
  have key : ∀ x x' : D.Dart, x'.1 = x.1 →
      StateCircles.circleSetoid D.edge (D.smooth fun _ => false) x (D.smooth (fun _ => true) x) →
      StateCircles.circleSetoid D.edge (D.smooth fun _ => false) x'
        (D.smooth (fun _ => true) x') := by
    intro x x' hx hl
    have h1 : StateCircles.circleSetoid D.edge (D.smooth fun _ => false)
        (D.smooth (fun _ => false) x)
        (D.smooth (fun _ => true) (D.smooth (fun _ => false) x)) := by
      rw [← hP.a_b]
      exact Setoid.trans' _ (Setoid.symm' _ (hA x)) (Setoid.trans' _ hl (hA _))
    rcases hP.fibre x x' hx with rfl | rfl | rfl | rfl
    · exact hl
    · exact h1
    · rw [hP.b_b]
      exact Setoid.symm' _ hl
    · rw [hP.a_b, hP.b_b]
      exact Setoid.symm' _ h1
  have e2 : D.smooth (fun _ => false) (D.smooth (fun _ => true) (d.1, 0)) = (d.1, 2) := by
    rw [smooth_false_smooth_true]
    rfl
  constructor
  · intro hl
    have h0 := key d (d.1, 0) rfl hl
    rw [← e2]
    exact Setoid.trans' _ h0 (hA _)
  · intro hl
    refine key (d.1, 0) d rfl ?_
    rw [← e2] at hl
    exact Setoid.trans' _ hl (Setoid.symm' _ (hA _))

/-- **The top coefficient of the bracket of an `A`-adequate diagram.**  If at every crossing the
two arcs of the `A`-smoothing lie on different circles of the all-`A` state, the coefficient of
the Kauffman bracket at the exponent `c + 2 v_A` is `(-1) ^ v_A`. -/
theorem coeff_kauffmanBracket_top (E : PD)
    (hE : ∀ c : E.Crossing,
      E.dartCircle (fun _ => false) (c, 0) ≠ E.dartCircle (fun _ => false) (c, 2)) :
    (kauffmanBracket E).coeff
        ((E.numCrossings : ℤ) + 2 * (E.numCircles (fun _ => false) : ℤ)) =
      (-1) ^ E.numCircles (fun _ => false) := by
  have hA : ∀ x : E.Crossing,
      E.numCircles (stateOf E {x}) < E.numCircles (stateOf E ∅) := by
    intro x
    have h1 := (E.dartCircle_ne_iff_numCircles (fun _ => false) x).mp (hE x)
    have e1 : stateOf E {x} = Function.update (fun _ => false) x (!false) := by
      funext c
      by_cases hc : c = x
      · subst hc
        simp [stateOf]
      · simp [stateOf, hc]
    rw [e1, stateOf_empty]
    omega
  have h2 := StateSum.coeff_stateSum_top E.lipschitz_numCircles hA
  rw [stateOf_empty, Fintype.card_fin] at h2
  rw [kauffmanBracket_eq_stateSum, h2]

/-- If at every crossing the two arcs of the `A`-smoothing lie on different circles of the
all-`A` state, the Kauffman bracket has a nonzero coefficient at the exponent `c + 2 v_A`. -/
theorem coeff_kauffmanBracket_top_ne_zero (E : PD)
    (hE : ∀ c : E.Crossing,
      E.dartCircle (fun _ => false) (c, 0) ≠ E.dartCircle (fun _ => false) (c, 2)) :
    (kauffmanBracket E).coeff
      ((E.numCrossings : ℤ) + 2 * (E.numCircles (fun _ => false) : ℤ)) ≠ 0 := by
  rw [E.coeff_kauffmanBracket_top hE]
  exact pow_ne_zero _ (by norm_num)

/-- The faces of a planar code, counted through the data of `Diagram.PD.isBase`: four times their
number is the number of darts plus eight times the number of pieces. -/
theorem IsPlanar.card_cycles_baseFacePerm {D : PD} (hD : D.IsPlanar) :
    4 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Cable.baseFacePerm D.isBase))) =
      Nat.card D.Dart + 8 * Nat.card (Quotient (connSetoid D.edge (D.smooth fun _ => false)
        (D.smooth fun _ => true))) := by
  have e1 : Cable.baseFacePerm D.isBase = D.rotPerm * D.edgePerm := by
    ext1 d
    rw [Cable.baseFacePerm_apply]
    show Cable.baseRot _ _ _ (D.edge d) = D.rot (D.edge d)
    unfold Cable.baseRot smooth
    cases hd : D.isOver (D.edge d) <;> simp [hd, rot]
  have h1 : D.numFaces = D.numCrossings + 2 * D.numPieces := hD
  rw [e1, ← numCycles_eq_natCard, D.card_connSetoid, Nat.card_eq_fintype_card,
    D.fintype_card_dart]
  unfold numFaces at h1
  omega

/-- **The cable of an `A`-adequate diagram is `A`-adequate**, for a diagram `E` whose darts are
named by the darts of the model of the `k`-th cable of `D`: if at every crossing of `D` the two
arcs of the `A`-smoothing lie on different circles of the all-`A` state, the same holds for
`E`. -/
theorem dartCircle_ne_of_cable_model (D E : PD) (k : ℕ) (Ψ : E.Dart ≃ D.Dart × Fin k × Fin k)
    (he : ∀ x, Ψ (E.edge x) = Cable.edge D.edge (D.smooth fun _ => false)
      (D.smooth fun _ => true) (fun d => !D.isOver d) k (Ψ x))
    (hp : ∀ x, Ψ (E.smooth (fun _ => false) x) = Cable.pairA (D.smooth fun _ => false) k (Ψ x))
    (hq : ∀ x, Ψ (E.smooth (fun _ => true) x) = Cable.pairB (D.smooth fun _ => true) k (Ψ x))
    (hD : ∀ c : D.Crossing,
      D.dartCircle (fun _ => false) (c, 0) ≠ D.dartCircle (fun _ => false) (c, 2))
    (c : E.Crossing) :
    E.dartCircle (fun _ => false) (c, 0) ≠ E.dartCircle (fun _ => false) (c, 2) := by
  rw [Ne, ← circleSetoid_smooth_true_iff E (c, 0)]
  refine Cable.not_circleSetoid_of_model D.isBase k Ψ he hp hq (fun d hd => ?_) (c, 0)
  exact hD d.1 ((D.circleSetoid_smooth_true_iff d).mp hd)

/-- **The top coefficient of the bracket of the cable of a planar diagram that is not
`A`-adequate vanishes**, for a diagram `E` whose darts are named by the darts of the model of the
`k`-th cable of `D`, `k ≥ 2`: if at some crossing of the planar diagram `D` the two arcs of the
`A`-smoothing lie on one circle of the all-`A` state, the Kauffman bracket of `E` has no term of
exponent `c(E) + 2 v_A(E)`. -/
theorem coeff_kauffmanBracket_top_eq_zero_of_cable_model (D E : PD) (k : ℕ)
    (Ψ : E.Dart ≃ D.Dart × Fin k × Fin k)
    (he : ∀ x, Ψ (E.edge x) = Cable.edge D.edge (D.smooth fun _ => false)
      (D.smooth fun _ => true) (fun d => !D.isOver d) k (Ψ x))
    (hp : ∀ x, Ψ (E.smooth (fun _ => false) x) = Cable.pairA (D.smooth fun _ => false) k (Ψ x))
    (hq : ∀ x, Ψ (E.smooth (fun _ => true) x) = Cable.pairB (D.smooth fun _ => true) k (Ψ x))
    (hD : D.IsPlanar) (hk : 2 ≤ k) (hE : E.numCrossings = k * k * D.numCrossings)
    (c : D.Crossing)
    (hc : D.dartCircle (fun _ => false) (c, 0) = D.dartCircle (fun _ => false) (c, 2)) :
    (kauffmanBracket E).coeff
      ((E.numCrossings : ℤ) + 2 * (E.numCircles (fun _ => false) : ℤ)) = 0 := by
  obtain ⟨χ, h1, h2⟩ := hD.exists_checkerboard
  obtain ⟨y, hy⟩ := Cable.exists_numCircles_insert_of_model D.isBase k Ψ he hp hq
    (crG := Prod.fst) E.isSmoothingPair.symm hk h2 (D.checkerboard_smooth h1 h2 _)
    (D.checkerboard_smooth h1 h2 _) hD.card_cycles_baseFacePerm
    (by rw [Fintype.card_fin, hE, Nat.card_eq_fintype_card, D.fintype_card_dart]; ring) (c, 0)
    ((D.circleSetoid_smooth_true_iff (c, 0)).mpr hc)
  have h3 := StateSum.coeff_stateSum_top_eq_zero E.lipschitz_numCircles y (fun S hyS hS => ?_)
  · rw [stateOf_empty, Fintype.card_fin] at h3
    rw [kauffmanBracket_eq_stateSum]
    exact h3
  · simp only [E.numCircles_stateOf] at hS ⊢
    have h0 : statePairing (E.smooth fun _ => true) (E.smooth fun _ => false) Prod.fst ∅ =
        E.smooth fun _ => false := statePairing_empty
    rw [h0] at hS
    have := hy S hyS (by omega)
    omega

/-- **The blackboard cables of an `A`-adequate diagram are `A`-adequate.**  If at every crossing
of `D` the two arcs of the `A`-smoothing lie on different circles of the all-`A` state, the same
holds for the cable of `D` with `k` copies of every component. -/
theorem dartCircle_cable_ne (D : PD) (k : ℕ)
    (hD : ∀ c : D.Crossing,
      D.dartCircle (fun _ => false) (c, 0) ≠ D.dartCircle (fun _ => false) (c, 2))
    (c : (D.cable fun _ => k).Crossing) :
    (D.cable fun _ => k).dartCircle (fun _ => false) (c, 0) ≠
      (D.cable fun _ => k).dartCircle (fun _ => false) (c, 2) :=
  D.dartCircle_ne_of_cable_model _ k (D.cableEquiv k) (D.cableEquiv_edge k)
    (D.cableEquiv_smooth_false k) (D.cableEquiv_smooth_true k) hD c

/-- **The bracket of a cable of a planar diagram that is not `A`-adequate.**  If at some crossing
of the planar diagram `D` the two arcs of the `A`-smoothing lie on one circle of the all-`A`
state, then for `k ≥ 2` the Kauffman bracket of the cable `E` of `D` with `k` copies of every
component has no term of exponent `c(E) + 2 v_A(E)`. -/
theorem coeff_kauffmanBracket_cable_top_eq_zero (D : PD) (hD : D.IsPlanar) (k : ℕ) (hk : 2 ≤ k)
    (c : D.Crossing)
    (hc : D.dartCircle (fun _ => false) (c, 0) = D.dartCircle (fun _ => false) (c, 2)) :
    (kauffmanBracket (D.cable fun _ => k)).coeff
      (((D.cable fun _ => k).numCrossings : ℤ) +
        2 * ((D.cable fun _ => k).numCircles (fun _ => false) : ℤ)) = 0 :=
  D.coeff_kauffmanBracket_top_eq_zero_of_cable_model _ k (D.cableEquiv k) (D.cableEquiv_edge k)
    (D.cableEquiv_smooth_false k) (D.cableEquiv_smooth_true k) hD hk
    (D.numCrossings_cable_const k) c hc

/-- Following the circles of the all-`A` state, the cable with `k` copies of every component has
`k` times as many cycles as the diagram. -/
theorem numCycles_smoothPerm_cable_const (D : PD) (k : ℕ) :
    numCycles ((D.cable fun _ => k).smoothPerm (fun _ => false) *
        (D.cable fun _ => k).edgePerm) =
      numCycles (D.smoothPerm (fun _ => false) * D.edgePerm) * k := by
  have e : ∀ x, D.cableEquiv k (((D.cable fun _ => k).smoothPerm (fun _ => false) *
      (D.cable fun _ => k).edgePerm) x) = Cable.stepPerm D.isBase k (D.cableEquiv k x) := by
    intro x
    change D.cableEquiv k ((D.cable fun _ => k).smooth (fun _ => false)
      ((D.cable fun _ => k).edge x)) = _
    rw [cableEquiv_smooth_false, cableEquiv_edge]
    rfl
  have key := Equiv.Perm.card_cycles_eq_of_semiconj
    ((D.cable fun _ => k).smoothPerm (fun _ => false) * (D.cable fun _ => k).edgePerm)
    (Cable.stepPerm D.isBase k) (D.cableEquiv k) (D.cableEquiv k).symm ?_ ?_ ?_ ?_
  · rw [numCycles_eq_natCard, numCycles_eq_natCard, key, Cable.card_cycles D.isBase k]
    rfl
  · intro x
    exact ⟨1, by rw [zpow_one, e]⟩
  · intro y
    refine ⟨1, ?_⟩
    rw [zpow_one, Equiv.eq_symm_apply, e, Equiv.apply_symm_apply]
  · intro y
    rw [Equiv.apply_symm_apply]
  · intro x
    rw [Equiv.symm_apply_apply]

/-- **The all-`A` state of a cable.**  The all-`A` state of the cable with `k` copies of every
component has `k` circles for every circle of the all-`A` state of the diagram. -/
theorem numCircles_cable_const (D : PD) (k : ℕ) :
    (D.cable fun _ => k).numCircles (fun _ => false) = k * D.numCircles fun _ => false := by
  have h2 : numCycles (D.smoothPerm (fun _ => false) * D.edgePerm) =
      2 * StateCircles.numCircles D.edgePerm (D.smoothPerm fun _ => false) :=
    numCycles_mul_eq (α := D.edgePerm) (τ := D.smoothPerm fun _ => false) D.edge_edge D.edge_ne
      (D.smooth_involutive fun _ => false) (D.smooth_ne fun _ => false)
  unfold numCircles
  rw [D.numCycles_smoothPerm_cable_const k, D.loops_cable_const k, h2, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  ring

/-- Following the strands, the cable with `k` copies of every component has `k` times as many
cycles as the diagram. -/
theorem numCycles_oppPerm_cable_const (D : PD) (k : ℕ) :
    numCycles ((D.cable fun _ => k).oppPerm * (D.cable fun _ => k).edgePerm) =
      numCycles (D.oppPerm * D.edgePerm) * k := by
  obtain ⟨o⟩ := D.nonempty_orientation
  have e : ∀ x, D.cableEquiv k (((D.cable fun _ => k).oppPerm *
      (D.cable fun _ => k).edgePerm) x) = Cable.strandPerm D.isBase k (D.cableEquiv k x) := by
    intro x
    change D.cableEquiv k ((D.cable fun _ => k).opp ((D.cable fun _ => k).edge x)) = _
    rw [← smooth_false_smooth_true, cableEquiv_smooth_false, cableEquiv_smooth_true,
      cableEquiv_edge]
    rfl
  have hb : Cable.baseStrandPerm D.isBase = D.oppPerm * D.edgePerm :=
    Equiv.ext fun d => D.smooth_false_smooth_true (D.edge d)
  have key := Equiv.Perm.card_cycles_eq_of_semiconj
    ((D.cable fun _ => k).oppPerm * (D.cable fun _ => k).edgePerm)
    (Cable.strandPerm D.isBase k) (D.cableEquiv k) (D.cableEquiv k).symm ?_ ?_ ?_ ?_
  · rw [numCycles_eq_natCard, numCycles_eq_natCard, key,
      Cable.card_cycles_strandPerm D.isBase k o.out_edge
        (fun d => by rw [smooth_false_smooth_true]; exact o.out_opp d), hb]
  · intro x
    exact ⟨1, by rw [zpow_one, e]⟩
  · intro y
    refine ⟨1, ?_⟩
    rw [zpow_one, Equiv.eq_symm_apply, e, Equiv.apply_symm_apply]
  · intro y
    rw [Equiv.apply_symm_apply]
  · intro x
    rw [Equiv.symm_apply_apply]

/-- **The components of a cable.**  The cable with `k` copies of every component has `k`
components for every component of the diagram. -/
theorem numComponents_cable_const (D : PD) (k : ℕ) :
    (D.cable fun _ => k).numComponentsB = k * D.numComponentsB := by
  have h2 : numCycles (D.oppPerm * D.edgePerm) =
      2 * StateCircles.numCircles D.edgePerm D.oppPerm :=
    numCycles_mul_eq (α := D.edgePerm) (τ := D.oppPerm) D.edge_edge D.edge_ne D.opp_opp D.opp_ne
  unfold numComponentsB
  rw [D.numCycles_oppPerm_cable_const k, D.loops_cable_const k, h2, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  ring

end PD

end Diagram
