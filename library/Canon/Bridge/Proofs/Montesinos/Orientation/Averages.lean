/-
Averaged orientations and the height dependence of the averaged cochain.
-/
import Canon.Bridge.Proofs.Montesinos.Orientation.Shadow
import Canon.Lemmas.Montesinos.Turning.Euler

/-!
# Averaged orientations on the fibred boundary

The averaged orientation is a cocycle and is equivariant.  The averaged cochain depends on the
heights in its first argument only through their mean.  The elements that keep the projections of
a multiset form a subgroup; the orbit of the point of the second of two reflections under their
rotation is kept by both.

## Main definitions

* `FibredBoundary.keeping`, `FibredBoundary.orbitPoints`

## Main results

* `FibredBoundary.pairCochain_sub_eq`
* `FibredBoundary.mem_keeping_orbitPoints`, `FibredBoundary.orient_orbitPoints`
-/

noncomputable section

open scoped LinearAlgebra.Projectivization

namespace FibredBoundary

namespace Points

/-- The averaged orientation is a cocycle. -/
theorem orient_cocycle (P Q R S : Points) :
    orient Q R S - orient P R S + orient P Q S - orient P Q R = 0 := by
  have h : avg (fun a => avg (fun b => avg (fun c => avg (fun d =>
      orientation b.1 c.1 d.1 - orientation a.1 c.1 d.1 + orientation a.1 b.1 d.1 -
        orientation a.1 b.1 c.1) S) R) Q) P = 0 := by
    simp only [orientation_cocycle, avg_const]
  simp only [avg_add, avg_sub, avg_const] at h
  exact h

variable {κ : ℝ} {ξ : Line}

/-- The averaged orientation is equivariant. -/
theorem orient_smul {g : group κ ξ} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (hg : IsOver κ ξ (g : Equiv.Perm (Line × ℝ)) L) (P Q R : Points) :
    orient (g • P) (g • Q) (g • R) = sgn (areaFactor L) * orient P Q R := by
  simp only [orient, avg_smul, hg.1, orientation_smul, avg_const_mul]

/-- The projections of an image. -/
theorem map_fst_smul {g : group κ ξ} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (hg : IsOver κ ξ (g : Equiv.Perm (Line × ℝ)) L) (P : Points) :
    (g • P).1.map Prod.fst = (P.1.map Prod.fst).map (L • ·) := by
  rw [coe_smul, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun p _ => hg.1 p

end Points

open Points

variable {κ : ℝ} {ξ : Line}

/-- Moving points along the fibres changes the averaged cochain only through the mean height. -/
theorem pairCochain_eq_mean (P Q R S : Points) :
    pairCochain κ ξ P Q R S = avg (fun a => avg (fun b => avg (fun c =>
        avg (cochain κ ξ (a.1, 0) b c) S) R) Q) P -
      8 * avg (fun a => a.2) P * orient Q R S := by
  have h : ∀ a b c d : Line × ℝ, cochain κ ξ a b c d =
      cochain κ ξ (a.1, 0) b c d - 8 * a.2 * orientation b.1 c.1 d.1 := fun a b c d => by
    have := cochain_shift_first κ ξ (a.1, 0) b c d a.2
    rw [zero_add] at this
    exact this
  have e : pairCochain κ ξ P Q R S = avg (fun a => avg (fun b => avg (fun c => avg (fun d =>
      cochain κ ξ (a.1, 0) b c d - 8 * a.2 * orientation b.1 c.1 d.1) S) R) Q) P :=
    congrArg (avg · P) (funext fun a => congrArg (avg · Q) (funext fun b =>
      congrArg (avg · R) (funext fun c => congrArg (avg · S) (funext fun d => h a b c d))))
  rw [e]
  simp only [avg_sub, avg_const_mul]
  congr 1
  rw [show avg (fun a => 8 * a.2 * avg (fun b => avg (fun c => avg (fun d =>
      orientation b.1 c.1 d.1) S) R) Q) P =
    avg (fun a => 8 * avg (fun b => avg (fun c => avg (fun d =>
      orientation b.1 c.1 d.1) S) R) Q * a.2) P from
    congrArg (avg · P) (funext fun a => by ring), avg_const_mul]
  simp only [orient]
  ring

/-- For two multisets with equal projections the difference is that of the mean heights. -/
theorem pairCochain_sub_eq {P P' : Points} (h : P'.1.map Prod.fst = P.1.map Prod.fst)
    (Q R S : Points) : pairCochain κ ξ P' Q R S - pairCochain κ ξ P Q R S =
      -8 * (avg (fun a => a.2) P' - avg (fun a => a.2) P) * orient Q R S := by
  rw [pairCochain_eq_mean, pairCochain_eq_mean P,
    avg_eq_of_map_fst h (fun u => avg (fun b => avg (fun c => avg (cochain κ ξ (u, 0) b c) S) R) Q)]
  ring

/-- The elements that keep the projections of a multiset. -/
def keeping (Q : Points) : Subgroup (group κ ξ) where
  carrier := {g | (g • Q).1.map Prod.fst = Q.1.map Prod.fst}
  one_mem' := by simp
  mul_mem' {g g'} hg hg' := by
    obtain ⟨L, hL⟩ := g.2
    show ((g * g') • Q).1.map Prod.fst = _
    rw [mul_smul, map_fst_smul hL, (show (g' • Q).1.map Prod.fst = _ from hg'), ← map_fst_smul hL]
    exact hg
  inv_mem' {g} hg := by
    obtain ⟨L, hL⟩ := g⁻¹.2
    show (g⁻¹ • Q).1.map Prod.fst = _
    rw [map_fst_smul hL, ← (show (g • Q).1.map Prod.fst = _ from hg), ← map_fst_smul hL,
      inv_smul_smul]
    exact hg.symm

/-- Membership. -/
theorem mem_keeping {Q : Points} {g : group κ ξ} :
    g ∈ keeping Q ↔ (g • Q).1.map Prod.fst = Q.1.map Prod.fst :=
  Iff.rfl

/-- The translations keep every multiset. -/
theorem shift_mem_keeping (Q : Points) (s : ℝ) : shift κ ξ s ∈ keeping Q :=
  map_fst_shift κ ξ s Q

/-- An involution over `L` fixes exactly the points of the pair of `L`. -/
theorem map_fst_axisPoint {m : group κ ξ} (hm : m ∈ (involutions κ ξ).carrier)
    {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (hg : IsOver κ ξ (m : Equiv.Perm (Line × ℝ)) L)
    {P : Line × Line} (hL : IsReflection L P) (hne : P.1 ≠ P.2) :
    (axisPoint κ ξ m).1.map Prod.fst = {P.1, P.2} := by
  obtain ⟨p, q, hpq, h⟩ := hm.2.exists_fixed_pair κ ξ
  obtain ⟨x, y, -, hfix⟩ := exists_fixed_line_pair L hL.reversing
  have hp : L • p.1 = p.1 := by rw [← hg.1, (h p).2 (Or.inl rfl)]
  have hq : L • q.1 = q.1 := by rw [← hg.1, (h q).2 (Or.inr rfl)]
  rw [axisPoint_eq κ ξ (fun e => hpq (congrArg Prod.fst e)) h]
  show Multiset.map Prod.fst {p, q} = _
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rcases (hfix _).1 hp with a | a <;> rcases (hfix _).1 hq with b | b <;>
    rcases (hfix _).1 hL.fst with c | c <;> rcases (hfix _).1 hL.snd with d | d <;>
    first
    | exact absurd (a.trans b.symm) hpq
    | exact absurd (c.trans d.symm) hne
    | (rw [a, b, c, d]; done)
    | (rw [a, b, c, d]; exact Multiset.pair_comm _ _)

/-- The orbit of the point of `t'` under the powers of `t t'`. -/
def orbitPoints (t t' : group κ ξ) (q : ℕ) [NeZero q] : Points :=
  Points.union fun i : Fin q => (t * t') ^ (i : ℕ) • axisPoint κ ξ t'

/-- The projections of the powers of a rotation. -/
theorem isOver_pow_fst {t t' : group κ ξ} {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (ht : IsOver κ ξ (t : Equiv.Perm (Line × ℝ)) L)
    (ht' : IsOver κ ξ (t' : Equiv.Perm (Line × ℝ)) L') (i : ℕ) (p : Line × ℝ) :
    ((((t * t') ^ i : group κ ξ) : Equiv.Perm (Line × ℝ)) p).1 = (rotate L L')^[i] p.1 := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, Function.iterate_succ_apply, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih,
      Subgroup.coe_mul, Equiv.Perm.mul_apply, ht.1, ht'.1]
    rfl

section Orbit

variable {t t' : group κ ξ} {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
  (ht : IsOver κ ξ (t : Equiv.Perm (Line × ℝ)) L)
  (ht' : IsOver κ ξ (t' : Equiv.Perm (Line × ℝ)) L')
  {q : ℕ} [NeZero q] (hR : ∀ x, (rotate L L')^[q] x = x)
  {b : Line × Line} (hb : (axisPoint κ ξ t').1.map Prod.fst = {b.1, b.2})

include ht ht' hb in
/-- The projections of the orbit. -/
theorem map_fst_orbitPoints : (orbitPoints t t' q).1.map Prod.fst =
    ∑ i ∈ Finset.range q, ({(rotate L L')^[i] b.1, (rotate L L')^[i] b.2} : Multiset Line) := by
  rw [orbitPoints, Points.union]
  refine (map_sum (Multiset.mapAddMonoidHom Prod.fst) (fun i : Fin q =>
    (((t * t') ^ (i : ℕ) • axisPoint κ ξ t' : Points)).1) Finset.univ).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    ({(rotate L L')^[i] b.1, (rotate L L')^[i] b.2} : Multiset Line))]
  refine Finset.sum_congr rfl fun i _ => ?_
  show Multiset.map Prod.fst _ = _
  rw [coe_smul, Multiset.map_map, show (Prod.fst ∘ fun p : Line × ℝ =>
    (((t * t') ^ (i : ℕ) : group κ ξ) : Equiv.Perm (Line × ℝ)) p) =
    (rotate L L')^[i] ∘ Prod.fst from funext (isOver_pow_fst ht ht' i), ← Multiset.map_map, hb]
  simp

include ht ht' hR hb in
/-- **Both reflections keep the projections of the orbit.** -/
theorem mem_keeping_orbitPoints (hL : ∀ x : Line, L • L • x = x) (hL' : IsReflection L' b) :
    t ∈ keeping (orbitPoints t t' q) ∧ t' ∈ keeping (orbitPoints t t' q) := by
  set f : ℕ → Multiset Line := fun i => {(rotate L L')^[i] b.1, (rotate L L')^[i] b.2} with hf
  have hper : f q = f 0 := by simp [hf, hR]
  have hmap : ∀ g : Line → Line, (∑ i ∈ Finset.range q, f i).map g =
      ∑ i ∈ Finset.range q,
        ({g ((rotate L L')^[i] b.1), g ((rotate L L')^[i] b.2)} : Multiset Line) :=
    fun g => (map_sum (Multiset.mapAddMonoidHom g) f _).trans
      (Finset.sum_congr rfl fun i _ => by simp [hf])
  have hshift : ∑ i ∈ Finset.range q, f (i + 1) = ∑ i ∈ Finset.range q, f i := by
    have h2 := (Finset.sum_range_succ' f q).symm.trans (Finset.sum_range_succ f q)
    rw [hper] at h2
    exact add_right_cancel h2
  have hconj : ∀ (i : ℕ) (x : Line), (rotate L L')^[i] (L' • (rotate L L')^[i] x) = L' • x := by
    intro i
    induction i with
    | zero => exact fun x => rfl
    | succ i ih =>
      intro x
      rw [Function.iterate_succ_apply _ i (L' • _), Function.iterate_succ_apply' _ i x]
      refine Eq.trans (congrArg _ ?_) (ih x)
      show L • L' • L' • L • L' • _ = _
      rw [hL'.involutive, hL]
  have hinv : ∀ i ≤ q, ∀ x : Line,
      L' • (rotate L L')^[i] x = (rotate L L')^[q - i] (L' • x) := fun i hi x => by
    conv_rhs => rw [← hconj i x, ← Function.iterate_add_apply, Nat.sub_add_cancel hi, hR]
  have hT' : (∑ i ∈ Finset.range q, f i).map (L' • ·) = ∑ i ∈ Finset.range q, f i := by
    rw [hmap]
    refine Eq.trans ?_ ((Finset.sum_range_reflect (fun i => f (i + 1)) q).trans hshift)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hinv i hi'.le, hinv i hi'.le, hL'.fst, hL'.snd]
    simp only [hf, show q - 1 - i + 1 = q - i by omega]
  have hrot : (∑ i ∈ Finset.range q, f i).map (rotate L L') = ∑ i ∈ Finset.range q, f i := by
    rw [hmap]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hshift
    simp only [hf, Function.iterate_succ_apply']
  constructor
  · rw [mem_keeping, map_fst_smul ht, map_fst_orbitPoints ht ht' hb]
    have : (fun x : Line => L • x) = rotate L L' ∘ (L' • ·) := funext fun x => by
      show L • x = L • L' • L' • x
      rw [hL'.involutive]
    rw [this, ← Multiset.map_map]
    exact (congrArg _ hT').trans hrot
  · rw [mem_keeping, map_fst_smul ht', map_fst_orbitPoints ht ht' hb]
    exact hT'

include ht ht' hb in
/-- The averaged orientation of the orbit against the two pairs. -/
theorem orient_orbitPoints {a : Line × Line} (ha : (axisPoint κ ξ t).1.map Prod.fst = {a.1, a.2}) :
    orient (orbitPoints t t' q) (axisPoint κ ξ t') (axisPoint κ ξ t) =
      orbitOrientation L L' q a b := by
  have key : ∀ Q : Points, ∀ {b : Line × Line}, Q.1.map Prod.fst = {b.1, b.2} → ∀ f : Line → ℝ,
      avg (fun x => f x.1) Q = (f b.1 + f b.2) / 2 := by
    intro Q b hQ f
    rw [avg_eq_of_map_fst (Q := pair (b.1, 0) (b.2, 0)) (by simp [hQ, pair]) f, avg_pair]
  have inner : ∀ u : Line, avg (fun x => avg (fun y => orientation u x.1 y.1) (axisPoint κ ξ t))
      (axisPoint κ ξ t') = pairOrientation u b a := by
    intro u
    rw [key _ hb (fun x => avg (fun y => orientation u x y.1) (axisPoint κ ξ t)),
      key _ ha (orientation u b.1), key _ ha (orientation u b.2)]
    simp only [pairOrientation]
    ring
  have hcard : ∀ Q : Points, ∀ {b : Line × Line}, Q.1.map Prod.fst = {b.1, b.2} →
      Q.1.card = 2 := fun Q b hQ => by simpa using congrArg Multiset.card hQ
  rw [orient, orbitPoints, avg_union _ (fun i j => by
    simp [coe_smul, hcard _ hb])]
  simp only [avg_smul, inner, isOver_pow_fst ht ht']
  rw [orbitOrientation, ← Fin.sum_univ_eq_sum_range (fun i =>
    pairOrientation ((rotate L L')^[i] b.1) b a + pairOrientation ((rotate L L')^[i] b.2) b a)]
  rw [Finset.sum_congr rfl fun (i : Fin q) _ =>
    key _ hb (fun x => pairOrientation ((rotate L L')^[(i : ℕ)] x) b a), ← Finset.sum_div]
  rw [div_div]

end Orbit

end FibredBoundary

end
