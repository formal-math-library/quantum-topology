/-
Pointed matched circles as they are drawn.
-/
import Canon.Lemmas.BorderedFloer.SurgeredCircle
import Canon.Lemmas.Checks.ChordDiagram.CircleThrough
import Mathlib.Topology.Separation.Connected

/-!
# Pointed matched circles as they are drawn

A pointed matched circle is drawn as an oriented circle with a basepoint and `4k` further points,
matched in pairs, such that surgery along the pairs gives a single circle. The pairs, listed in the
order in which the points are met after the basepoint, form the pointed matched circle of
`BorderedFloer.PointedMatchedCircle`.

## Main definitions

* `BorderedFloer.DrawnMatchedCircle`: pointed matched circles as they are drawn.
* `BorderedFloer.PointedMatchedCircle.IsReadFrom`: the list of the pairs of a drawing.

## Main results

* `BorderedFloer.DrawnMatchedCircle.existsUnique_isReadFrom`: every drawing has one list.
* `BorderedFloer.PointedMatchedCircle.exists_isReadFrom`: every list has a drawing.
* `BorderedFloer.PointedMatchedCircle.IsReadFrom.eq_iff`: two drawings have the same list exactly
  when an orientation-preserving diffeomorphism of the circle carries one to the other.
-/

open Filter Set Topology

open scoped ContDiff Manifold

namespace BorderedFloer

/-- A pointed matched circle as it is drawn on the oriented circle. -/
structure DrawnMatchedCircle (k : ℕ) where
  /-- The basepoint. -/
  base : Circle
  /-- The matched points. -/
  points : Finset Circle
  /-- There are `4k` matched points. -/
  card_points : points.card = 4 * k
  /-- The basepoint is none of them. -/
  base_notMem : base ∉ points
  /-- The pair of a point. -/
  matching : points → Fin (2 * k)
  /-- Every pair has two points. -/
  card_fiber : ∀ i, (Finset.univ.filter fun p => matching p = i).card = 2
  /-- Surgery along the pairs, with small arcs, gives a single circle. -/
  nonempty_homeomorph : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Nonempty (SurgeredCircle matching ε ≃ₜ Circle)

/-- The map `φ` of the circle carries the drawing `D` to the drawing `D'`. -/
structure DrawnMatchedCircle.IsCarried {k : ℕ} (D : DrawnMatchedCircle k) (φ : Circle → Circle)
    (D' : DrawnMatchedCircle k) : Prop where
  base_eq : φ D.base = D'.base
  matching_eq : ∀ p : D.points, ∃ h : φ p ∈ D'.points, D'.matching ⟨φ p, h⟩ = D.matching p

/-- The pointed matched circle `Z` lists the pairs of the drawing `D` in the order in which the
points are met after the basepoint. -/
def PointedMatchedCircle.IsReadFrom {k : ℕ} (Z : PointedMatchedCircle k)
    (D : DrawnMatchedCircle k) : Prop :=
  ∃ p : Fin (4 * k) ≃ D.points, (StrictMono fun i => D.base.angleDiff (p i)) ∧
    ∀ i, Z.matching i = D.matching (p i)

namespace DrawnMatchedCircle

/-- The angle from one point of the circle to another determines the other. -/
theorem angleDiff_injective (b : Circle) : b.angleDiff.Injective := fun x y h => by
  rw [← Circle.exp_angleDiff_mul (x := b) (y := x), h, Circle.exp_angleDiff_mul]

/-- The angle from one point of the circle to another is the only one within one turn. -/
theorem angleDiff_eq {x y : Circle} {a : ℝ} (h : a ∈ Ico 0 (2 * Real.pi))
    (ha : Circle.exp a * x = y) : x.angleDiff y = a :=
  Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    ⟨Circle.angleDiff_nonneg x y, Circle.angleDiff_lt_two_pi x y⟩ h
    (mul_right_cancel (Circle.exp_angleDiff_mul.trans ha.symm))

/-- Finitely many points of the circle are met in exactly one order. -/
theorem existsUnique_order {n : ℕ} {P : Finset Circle} (h : P.card = n) (b : Circle) :
    ∃! p : Fin n ≃ P, StrictMono fun i => b.angleDiff (p i) := by
  let : LinearOrder P := .lift' (fun q => b.angleDiff q)
    ((angleDiff_injective b).comp Subtype.val_injective)
  let e := Fintype.orderIsoFinOfCardEq P ((Fintype.card_coe P).trans h)
  refine ⟨e.toEquiv, e.strictMono, fun p hp => ?_⟩
  let e' : Fin n ≃o P := ⟨p, hp.le_iff_le⟩
  exact congrArg RelIso.toEquiv (Subsingleton.elim e' e)

/-- Points that are met in their order on one trip round the circle are carried to as many other
such points by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph {n : ℕ} {b b' : Circle} {x y : Fin n → Circle}
    (hx : StrictMono fun i => b.angleDiff (x i)) (hy : StrictMono fun i => b'.angleDiff (y i)) :
    ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧ ∀ i, φ (x i) = y i := by
  have h : ∀ (b u v : Circle),
      b.angleDiff u + Complex.arg b < b.angleDiff v + Complex.arg b + 2 * Real.pi := fun b u v => by
    linarith [Circle.angleDiff_lt_two_pi b u, Circle.angleDiff_nonneg b v]
  obtain ⟨φ, hφ, hφe⟩ := Checks.ChordPicture.exists_diffeomorph_through
    (hx.add_const (Complex.arg b)) (hy.add_const (Complex.arg b')) (fun i j => h b _ _)
    fun i j => h b' _ _
  exact ⟨φ, hφ, fun i => by simpa [Circle.exp_add] using hφe i⟩

variable {k : ℕ}

/-- The basepoint and the points are met in this order. -/
theorem strictMono_cons (D : DrawnMatchedCircle k) {p : Fin (4 * k) ≃ D.points}
    (hp : StrictMono fun i => D.base.angleDiff (p i)) :
    StrictMono fun i : Fin (4 * k + 1) =>
      D.base.angleDiff (Fin.cons (α := fun _ => Circle) D.base (fun i => p i) i) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j =>
    induction i using Fin.cases with
    | zero =>
      have h : D.base ≠ p j := fun h => D.base_notMem (by rw [h]; exact (p j).2)
      simpa [Circle.angleDiff] using Circle.angleDiff_pos h
    | succ i => simpa using hp (Fin.succ_lt_succ_iff.1 hij)

/-- **Every drawing has one list.** A drawn pointed matched circle determines a pointed matched
circle in the sense of the definition. -/
theorem existsUnique_isReadFrom (D : DrawnMatchedCircle k) :
    ∃! Z : PointedMatchedCircle k, Z.IsReadFrom D := by
  obtain ⟨p, hp, hu⟩ := existsUnique_order D.card_points D.base
  have hM : ∀ i, (Finset.univ.filter fun q => D.matching (p q) = i).card = 2 := fun i =>
    Eq.trans (Finset.card_bij (fun q _ => p q) (by simp) (by simp) fun q hq =>
      ⟨p.symm q, by simpa using hq⟩) (D.card_fiber i)
  obtain ⟨ε, h1, h2⟩ :=
    ((SurgeredCircle.eventually_nonempty_homeomorph_iff hp hM).and D.nonempty_homeomorph).exists
  refine ⟨⟨fun i => D.matching (p i), hM, h1.1 h2⟩, ⟨p, hp, fun _ => rfl⟩, ?_⟩
  rintro Z ⟨p', hp', hZ⟩
  obtain rfl := hu p' hp'
  exact PointedMatchedCircle.ext (funext hZ)

end DrawnMatchedCircle

namespace PointedMatchedCircle

open DrawnMatchedCircle

variable {k : ℕ} {Z Z' : PointedMatchedCircle k} {D D' : DrawnMatchedCircle k}

/-- **Every list has a drawing.** -/
theorem exists_isReadFrom (Z : PointedMatchedCircle k) : ∃ D, Z.IsReadFrom D := by
  have : Nontrivial Circle := ⟨1, -1, (Circle.neg_ne_self 1).symm⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨P, hP, hcard⟩ := (toFinite {(1 : Circle)}).infinite_compl.exists_subset_card_eq (4 * k)
  obtain ⟨p, hp, -⟩ := existsUnique_order hcard 1
  have hM : ∀ i, (Finset.univ.filter fun q => Z.matching (p.symm (p q)) = i).card = 2 := by
    simpa using Z.card_fiber
  refine ⟨⟨1, P, hcard, fun h => hP h rfl, fun q => Z.matching (p.symm q), fun i =>
    Eq.trans (Finset.card_bij (fun q _ => p.symm q) (by simp) (by simp) fun q hq =>
      ⟨p q, by simpa using hq, by simp⟩) (Z.card_fiber i), ?_⟩, p, hp, fun i => by simp⟩
  filter_upwards [SurgeredCircle.eventually_nonempty_homeomorph_iff
    (M := fun q => Z.matching (p.symm q)) hp hM] with ε h
  exact h.2 (by simpa using Z.connected)

/-- **Pointed matched circles are drawings up to orientation-preserving diffeomorphism.** Two
drawings have the same list exactly when an orientation-preserving diffeomorphism of the circle
carries one to the other. -/
theorem IsReadFrom.eq_iff (h : Z.IsReadFrom D) (h' : Z'.IsReadFrom D') :
    Z = Z' ↔ ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧ D.IsCarried φ D' := by
  obtain ⟨p, hp, hZ⟩ := h
  obtain ⟨p', hp', hZ'⟩ := h'
  constructor
  · rintro rfl
    obtain ⟨φ, hφ, he⟩ := exists_diffeomorph (D.strictMono_cons hp) (D'.strictMono_cons hp')
    have hpp : ∀ i, φ (p i) = p' i := fun i => by simpa using he i.succ
    refine ⟨φ, hφ, by simpa using he 0, fun x => ?_⟩
    obtain ⟨i, rfl⟩ := p.surjective x
    refine ⟨hpp i ▸ (p' i).2, ?_⟩
    rw [← hZ, hZ']
    exact congrArg _ (Subtype.ext (hpp i))
  · rintro ⟨φ, hφ, hb, hm⟩
    obtain ⟨F, -, hF, hF1, hF'⟩ := Circle.exists_lift_of_preserves φ hφ
    have hFm : StrictMono F := strictMono_of_deriv_pos hF'
    choose hmem hmat using hm
    -- the points are met in the same order after the diffeomorphism
    have hang : ∀ x, D'.base.angleDiff (φ x) =
        F (D.base.angleDiff x + Complex.arg D.base) - F (Complex.arg D.base) := fun x => by
      refine angleDiff_eq ⟨sub_nonneg.2 (hFm.monotone (by simp)), ?_⟩ ?_
      · have h1 := hF1 (Complex.arg D.base) 1
        rw [Int.cast_one, one_mul] at h1
        rw [sub_lt_iff_lt_add', ← h1]
        exact hFm (by linarith [Circle.angleDiff_lt_two_pi D.base x])
      · rw [Circle.exp_sub, hF, hF, ← hb]
        simp [Circle.exp_add]
    let q : Fin (4 * k) → D'.points := fun i => ⟨φ (p i), hmem (p i)⟩
    have hq : q.Bijective := (Fintype.bijective_iff_injective_and_card q).2
      ⟨fun i j hij => p.injective (Subtype.ext (φ.injective (congrArg Subtype.val hij))), by
        rw [Fintype.card_fin, Fintype.card_coe, D'.card_points]⟩
    have hqm : StrictMono fun i => D'.base.angleDiff (Equiv.ofBijective q hq i) := fun i j hij => by
      simp only [Equiv.ofBijective_apply, q, hang]
      exact sub_lt_sub_right (hFm (by simpa using hp hij)) _
    have h1 := (existsUnique_order D'.card_points D'.base).unique hqm hp'
    refine PointedMatchedCircle.ext (funext fun i => ?_)
    rw [hZ, hZ', ← h1]
    exact (hmat (p i)).symm

end PointedMatchedCircle

end BorderedFloer
