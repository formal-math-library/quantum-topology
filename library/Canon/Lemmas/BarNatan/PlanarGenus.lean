/-
The genus of a component of cobordisms placed into the holes of an arc diagram.
-/
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.Genus
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Canon.Lemmas.BarNatan.Through
import Canon.Lemmas.Perm.CycleEmbedding
import Canon.Lemmas.Perm.FirstReturn
import Canon.Lemmas.Perm.GluingGenus

/-!
# The genus of a component of a planar composition

Cobordisms `C i` placed into the holes of an arc diagram `D` are joined by the curtains over the
arcs of `D`, and the cylinders over the closed arcs of `D` are added.  The genus of a component
`K` of the resulting surface is read off from its Euler characteristic:
`BarNatan.ArcDiagram.mapGenus` halves the number

`2 - (boundary circles of K) - (half the boundary points of K) - (weights of the pieces of K)`.

This file proves that this number is even and non-negative, for a diagram with a checkerboard
typing of its marked points, which is how planarity enters, and for smoothings of the result
whose arcs are the composed curves.

## Main results

* `BarNatan.ArcDiagram.two_mul_mapGenus`: the number above is twice the genus that `mapGenus`
  attaches to the component.
* `BarNatan.ArcDiagram.cls_map`, `BarNatan.ArcDiagram.weight_map`: the components of the planar
  composition, and the additivity of the weight.
* `BarNatan.ArcDiagram.mapGlue_seamVertex_of_curveSetoid` and its primed version: the vertical
  lines over two marked points on one curve of the bottom, or of the top, of the result lie on
  the same component.
* `BarNatan.ArcDiagram.exists_mapGlue_outPort`: every place of the surface lies on the component
  of a port of the result.

## Outline

The surface is cut into pieces: the components of the `C i`, the curtains and the cylinders.  The
sides of the pieces (`BarNatan.ArcDiagram.Side`) are the seam points, a marked point of a hole
counting once for the curtain and once for the cobordism in the hole, and the loops.  Three data
on the sides describe the surface.

* `BarNatan.ArcDiagram.sideTurn` follows the boundary circles of the pieces: from a seam point of
  type `true` along the arc of the bottom, from a seam point of type `false` along the arc of the
  top.  The checkerboard typing makes this a permutation.
* `BarNatan.ArcDiagram.sideSeam` exchanges the two sides of every vertical line inside the
  surface.
* `BarNatan.ArcDiagram.pieceSetoid` relates the sides on one piece.

Two sides are glued by these data exactly when the places they carry lie on one component
(`BarNatan.ArcDiagram.sideGlue_iff`), and the cycles of `sideTurn * sideSeam` are the boundary
circles of the result (`BarNatan.ArcDiagram.natCard_boundaryCycles`): they are followed through
two layers, the bottom and the top, joined at the marked points of the outer circle
(`BarNatan.sameCycle_altPerm_mul_iff`).  The genus formula for a surface glued from planar pieces
(`Equiv.Perm.exists_gluing_genus`) then gives the statement, once the sides, the vertical lines,
the pieces and their boundary circles have been counted.
-/

namespace BarNatan

/-! ### Counting classes and cycles -/

/-- An equivalence relation has as many classes as any family of representatives has members:
points `f q`, pairwise inequivalent, such that every point is equivalent to one of them. -/
theorem natCard_quotient_eq_of_reps {α Q : Type*} (s : Setoid α) (f : Q → α)
    (hinj : ∀ q q', s (f q) (f q') → q = q') (hsurj : ∀ x, ∃ q, s x (f q)) :
    Nat.card (Quotient s) = Nat.card Q := by
  refine (Nat.card_congr (Equiv.ofBijective (fun q => Quotient.mk s (f q)) ⟨?_, ?_⟩)).symm
  · intro q q' h
    exact hinj q q' (Quotient.exact h)
  · intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      obtain ⟨q, hq⟩ := hsurj x
      exact ⟨q, Quotient.sound (s.symm hq)⟩

/-- Counting the elements of a dependent sum that satisfy a condition, summand by summand. -/
theorem card_filter_sigma {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    (p : (Σ i, α i) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ i, (Finset.univ.filter fun a => p ⟨i, a⟩).card := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm

/-- The classes of two points for an equivalence relation on a finite type, as finite sets, are
equal exactly when the points are related. -/
theorem filter_eq_filter_iff_of_equivalence {α : Type*} [Fintype α] {r : α → α → Prop}
    [DecidableRel r] (hr : Equivalence r) {x y : α} :
    Finset.univ.filter (r x) = Finset.univ.filter (r y) ↔ r x y := by
  constructor
  · intro h
    have h1 : y ∈ Finset.univ.filter (r y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr.refl y
    rw [← h] at h1
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h1
  · intro h
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => hr.trans (hr.symm h) h', fun h' => hr.trans h h'⟩

section SumCongr

variable {α β : Type*}

/-- A permutation extended by the identity on a second summand has the same cycles on the first
summand. -/
theorem sameCycle_sumCongr_one_inl (f : Equiv.Perm α) (x y : α) :
    (Equiv.Perm.sumCongr f (1 : Equiv.Perm β)).SameCycle (Sum.inl x) (Sum.inl y) ↔
      f.SameCycle x y :=
  Equiv.Perm.sameCycle_iff_of_embedding (f := Equiv.Perm.sumCongr f (1 : Equiv.Perm β)) (g := f)
    (ι := Sum.inl) (fun _ => rfl) Sum.inl_injective x y

/-- A permutation extended by the identity on a second summand fixes the points of that summand,
which are alone on their cycles. -/
theorem eq_of_sameCycle_sumCongr_one_inr (f : Equiv.Perm α) (y : β) (s : α ⊕ β)
    (h : (Equiv.Perm.sumCongr f (1 : Equiv.Perm β)).SameCycle (Sum.inr y) s) : s = Sum.inr y :=
  (h.eq_of_left rfl).symm

end SumCongr

/-! ### Alternating between two involutions -/

section Alternate

variable {X : Type*} {e a : X → X} {χ : X → Bool}

/-- The permutation that follows the involution `e` from the points of colour `true` and the
involution `a` from the points of colour `false`, for a colouring that both involutions
reverse. -/
def altPerm (he : Function.Involutive e) (ha : Function.Involutive a)
    (hχe : ∀ x, χ (e x) = !χ x) (hχa : ∀ x, χ (a x) = !χ x) : Equiv.Perm X where
  toFun x := if χ x then e x else a x
  invFun x := if χ x then a x else e x
  left_inv x := by
    cases h : χ x <;> simp [h, hχe, hχa, he x, ha x]
  right_inv x := by
    cases h : χ x <;> simp [h, hχe, hχa, he x, ha x]

/-- The value of `altPerm`. -/
theorem altPerm_apply (he : Function.Involutive e) (ha : Function.Involutive a)
    (hχe : ∀ x, χ (e x) = !χ x) (hχa : ∀ x, χ (a x) = !χ x) (x : X) :
    altPerm he ha hχe hχa x = if χ x then e x else a x := rfl

/-- Two points lie on one cycle of `altPerm` exactly when one is reached from the other by
applying the two involutions. -/
theorem sameCycle_altPerm_iff (he : Function.Involutive e) (ha : Function.Involutive a)
    (hχe : ∀ x, χ (e x) = !χ x) (hχa : ∀ x, χ (a x) = !χ x) (x y : X) :
    (altPerm he ha hχe hχa).SameCycle x y ↔
      Relation.EqvGen (fun u v => v = e u ∨ v = a u) x y := by
  constructor
  · intro h
    refine Equiv.Perm.SameCycle.rel_of_forall_rel_apply (Relation.EqvGen.is_equivalence _) ?_ h
    intro u
    refine Relation.EqvGen.rel _ _ ?_
    rw [altPerm_apply]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · by_cases hu : χ u = true
        · have h1 : altPerm he ha hχe hχa u = e u := by rw [altPerm_apply, if_pos hu]
          rw [← h1]
          exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
        · have h1 : altPerm he ha hχe hχa (e u) = u := by
            rw [altPerm_apply, if_pos (by rw [hχe]; simpa using hu), he u]
          have h2 : (altPerm he ha hχe hχa).SameCycle (e u) (altPerm he ha hχe hχa (e u)) :=
            Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
          rw [h1] at h2
          exact h2.symm
      · by_cases hu : χ u = true
        · have h1 : altPerm he ha hχe hχa (a u) = u := by
            rw [altPerm_apply, if_neg (by rw [hχa]; simpa using hu), ha u]
          have h2 : (altPerm he ha hχe hχa).SameCycle (a u) (altPerm he ha hχe hχa (a u)) :=
            Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
          rw [h1] at h2
          exact h2.symm
        · have h1 : altPerm he ha hχe hχa u = a u := by rw [altPerm_apply, if_neg hu]
          rw [← h1]
          exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    | refl u => exact Equiv.Perm.SameCycle.refl _ _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'

end Alternate

/-! ### Curves through a seam -/

section Curve

variable {Z : Type*} {a b : Z → Z}

/-- Lying on one curve made of arcs `a` and seam crossings `b` is the equivalence relation
generated by passing to the other end of an arc and by crossing the seam. -/
theorem curveSetoid_iff_eqvGen (ha : Function.Involutive a) (hb : Function.Involutive b)
    (x y : Z) :
    (curveSetoid ha hb).r x y ↔ Relation.EqvGen (fun u v => v = a u ∨ v = b u) x y :=
  (Equiv.Perm.eqvGen_involutions_iff (ε := ha.toPerm) (σ := hb.toPerm) ha hb x y).symm

end Curve

/-! ### Curves in two layers -/

section Layer

variable {Z : Type*} {arc : Bool → Z → Z} {b : Z → Z} {χ : Z → Bool}

/-- One step along the curves of two layers over `Z`, where `arc τ` joins the two ends of every
arc of the layer `τ`: follow an arc of the layer, or cross the seam `b` inside the layer, or
change the layer at a point that `b` does not move. -/
def LayerStep (arc : Bool → Z → Z) (b : Z → Z) (x y : Z × Bool) : Prop :=
  y = (arc x.2 x.1, x.2) ∨ y = (b x.1, x.2) ∨ (b x.1 = x.1 ∧ y = (x.1, !x.2))

/-- The cycles of the permutation that crosses the seam and then follows an arc, of the layer
`false` from a point of colour `true` and of the layer `true` from a point of colour `false`, are
the curves of the two layers joined at the points that the seam does not move: two points lie on
one cycle exactly when they are joined by steps through the layers, each point being placed in
the layer of its colour. -/
theorem sameCycle_altPerm_mul_iff (harc : ∀ τ, Function.Involutive (arc τ))
    (hb : Function.Involutive b) (hχ : ∀ τ z, χ (arc τ z) = !χ z)
    (hχb : ∀ z, b z ≠ z → χ (b z) = !χ z) (z z' : Z) :
    (altPerm (harc false) (harc true) (hχ false) (hχ true) * hb.toPerm).SameCycle z z' ↔
      Relation.EqvGen (LayerStep arc b) (z, χ z) (z', χ z') := by
  set φ := altPerm (harc false) (harc true) (hχ false) (hχ true) * hb.toPerm with hφ
  have hφ_apply : ∀ w, φ w = arc (!χ (b w)) (b w) := by
    intro w
    rw [hφ, Equiv.Perm.mul_apply, altPerm_apply]
    change (if χ (b w) = true then arc false (b w) else arc true (b w)) = _
    cases χ (b w) <;> rfl
  constructor
  · intro h
    refine Equiv.Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun w w' => Relation.EqvGen (LayerStep arc b) (w, χ w) (w', χ w'))
      ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
        fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩ ?_ h
    intro w
    rw [hφ_apply, hχ]
    by_cases hw : b w = w
    · rw [hw]
      exact Relation.EqvGen.trans _ (w, !χ w) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hw, rfl⟩)))
        (Relation.EqvGen.rel _ _ (Or.inl rfl))
    · rw [hχb w hw, Bool.not_not]
      exact Relation.EqvGen.trans _ (b w, χ w) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
        (Relation.EqvGen.rel _ _ (Or.inl rfl))
  · intro h
    have key : ∀ x y : Z × Bool, Relation.EqvGen (LayerStep arc b) x y →
        φ.SameCycle (if x.2 = χ x.1 then x.1 else b x.1) (if y.2 = χ y.1 then y.1 else b y.1) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        obtain ⟨w, τ⟩ := x
        rcases hxy with rfl | rfl | ⟨hw, rfl⟩
        · by_cases hτ : τ = χ w
          · have h1 : ¬ τ = χ (arc τ w) := by
              rw [hχ, ← hτ]
              cases τ <;> simp
            simp only [if_pos hτ, if_neg h1]
            have h2 : φ (b (arc τ w)) = w := by
              rw [hφ_apply, hb (arc τ w), hχ, Bool.not_not, ← hτ, harc τ w]
            have h3 : φ.SameCycle (b (arc τ w)) (φ (b (arc τ w))) :=
              Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
            rw [h2] at h3
            exact h3.symm
          · have hτ' : τ = !χ w := by
              revert hτ
              cases τ <;> cases χ w <;> simp
            have h1 : τ = χ (arc τ w) := by rw [hχ, ← hτ']
            simp only [if_neg hτ, if_pos h1]
            have h2 : φ (b w) = arc τ w := by
              rw [hφ_apply, hb w, ← hτ']
            rw [← h2]
            exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
        · by_cases hw : b w = w
          · simp only [hw]
            exact Equiv.Perm.SameCycle.refl _ _
          · by_cases hτ : τ = χ w
            · have h1 : ¬ τ = χ (b w) := by
                rw [hχb w hw, ← hτ]
                cases τ <;> simp
              simp only [if_pos hτ, if_neg h1, hb w]
              exact Equiv.Perm.SameCycle.refl _ _
            · have hτ' : τ = !χ w := by
                revert hτ
                cases τ <;> cases χ w <;> simp
              have h1 : τ = χ (b w) := by rw [hχb w hw, ← hτ']
              simp only [if_neg hτ, if_pos h1]
              exact Equiv.Perm.SameCycle.refl _ _
        · simp only [hw, ite_self]
          exact Equiv.Perm.SameCycle.refl _ _
      | refl x => exact Equiv.Perm.SameCycle.refl _ _
      | symm x y _ ih => exact ih.symm
      | trans x y w _ _ ih ih' => exact ih.trans ih'
    have := key _ _ h
    simpa using this

end Layer

/-! ### The free ends of a curve -/

section Ends

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {a b : Z → Z}

/-- A curve that starts at a free end passes through its other free end. -/
theorem curveSetoid_through (ha : Function.Involutive a) (hb : Function.Involutive b) {z : Z}
    (hz : b z = z) : (curveSetoid ha hb).r z (through a b z) := by
  obtain ⟨t, -, h, -, -⟩ := through_eq_pow ha hb hz
  rw [h]
  exact Or.inl ⟨t, by rw [zpow_natCast]⟩

/-- A curve with a free end `z` has no free end besides `z` and `through a b z`. -/
theorem eq_or_eq_through_of_curveSetoid (ha : Function.Involutive a)
    (hb : Function.Involutive b) {z y : Z} (hz : b z = z) (hy : b y = y)
    (h : (curveSetoid ha hb).r z y) : y = z ∨ y = through a b z := by
  obtain ⟨t, ht, hthr, hR, hmin⟩ := through_eq_pow ha hb hz
  have h1 : (throughPerm ha hb).SameCycle z y := by
    rcases h with h | h
    · exact h
    · rwa [hz] at h
  obtain ⟨n, hn⟩ := h1.exists_nat_pow_eq
  have key := fun j (hj : j ≤ t) => throughPerm_pow_return ha hb hR hj
  have h2t : ((throughPerm ha hb) ^ (2 * t)) z = z := by
    have h3 := key t le_rfl
    rw [Nat.sub_self, pow_zero, Equiv.Perm.one_apply, hz] at h3
    rw [two_mul, pow_add, Equiv.Perm.mul_apply]
    exact h3
  have hmod : ((throughPerm ha hb) ^ (n % (2 * t))) z = y := by
    have h3 : ((throughPerm ha hb) ^ n) z = ((throughPerm ha hb) ^ (n % (2 * t))) z := by
      conv_lhs => rw [← Nat.mod_add_div n (2 * t), pow_add, pow_mul, Equiv.Perm.mul_apply,
        Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h2t]
    rw [← h3, hn]
  have hm : n % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
  generalize n % (2 * t) = m at hmod hm
  rcases Nat.lt_or_ge m t with hlt | hge
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · left
      rw [← hmod, h0, pow_zero, Equiv.Perm.one_apply]
    · exfalso
      exact hmin m hpos hlt (by rw [hmod]; exact hy)
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · right
      rw [hthr, ← hmod, ← heq]
    · exfalso
      have h3 := key (m - t) (by omega)
      have h4 : ((throughPerm ha hb) ^ m) z =
          b (((throughPerm ha hb) ^ (t - (m - t))) z) := by
        rw [← h3, ← Equiv.Perm.mul_apply, ← pow_add]
        congr 2
        omega
      rw [hmod] at h4
      refine hmin (t - (m - t)) (by omega) (by omega) ?_
      have h5 : b (b (((throughPerm ha hb) ^ (t - (m - t))) z)) =
          b (((throughPerm ha hb) ^ (t - (m - t))) z) := by
        rw [← h4]
        exact hy
      rw [hb] at h5
      exact h5.symm

end Ends

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {O O' : ∀ i, Smoothing (ks i)}

/-- A checkerboard typing of the marked points of an arc diagram: the type changes along every
arc and alternates around every hole. -/
def IsCheckerboard (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool) : Prop :=
  (∀ x, t (D.pair x) = !t x) ∧
    ∀ (i : ι) (p q : Fin (ks i)),
      t (Sum.inr ⟨i, p⟩) = t (Sum.inr ⟨i, q⟩) ↔ (Even (p : ℕ) ↔ Even (q : ℕ))

/-- The two sides of a seam point carry the same vertical line. -/
theorem seamVertex_substSeam (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.seamVertex O O' (substSeam z) = D.seamVertex O O' z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · rfl
  · rfl
  · rfl
  · exact y.1.elim0

/-- The vertical lines over the two ends of an arc of `D` or of a bottom smoothing lie on the
same component. -/
theorem mapGlue_seamVertex_substArc (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.mapGlue C).r (D.seamVertex O O' z)
      (D.seamVertex O O' (substArc D (fun i => (O i).toArcDiagram) z)) := by
  rcases z with x | ⟨i, (p | y)⟩
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, Sum.inl p, Sum.inl ((O i).pair p), rfl, rfl,
      (C i).rel_pair p⟩)
  · exact y.1.elim0

/-- The vertical lines over the two ends of an arc of `D` or of a top smoothing lie on the same
component. -/
theorem mapGlue_seamVertex_substArc' (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.mapGlue C).r (D.seamVertex O O' z)
      (D.seamVertex O O' (substArc D (fun i => (O' i).toArcDiagram) z)) := by
  rcases z with x | ⟨i, (p | y)⟩
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, Sum.inl p, Sum.inl ((O' i).pair p), rfl, rfl,
      (C i).rel_pair' p⟩)
  · exact y.1.elim0

/-- **Walking along a bottom curve.**  The vertical lines over two marked points on one curve of
the bottom of the result lie on the same component of the surface. -/
theorem mapGlue_seamVertex_of_curveSetoid (D : ArcDiagram ι ks k)
    (C : ∀ i, Cobordism (O i) (O' i))
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive).r z z') :
    (D.mapGlue C).r (D.seamVertex O O' z) (D.seamVertex O O' z') := by
  rw [curveSetoid_iff_eqvGen] at h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact D.mapGlue_seamVertex_substArc C x
    · rw [seamVertex_substSeam]
  | refl x => exact (D.mapGlue C).refl _
  | symm x y _ ih => exact (D.mapGlue C).symm ih
  | trans x y w _ _ ih ih' => exact (D.mapGlue C).trans ih ih'

/-- **Walking along a top curve.**  The vertical lines over two marked points on one curve of
the top of the result lie on the same component of the surface. -/
theorem mapGlue_seamVertex_of_curveSetoid' (D : ArcDiagram ι ks k)
    (C : ∀ i, Cobordism (O i) (O' i))
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (substArc_involutive D fun i => (O' i).toArcDiagram)
      substSeam_involutive).r z z') :
    (D.mapGlue C).r (D.seamVertex O O' z) (D.seamVertex O O' z') := by
  rw [curveSetoid_iff_eqvGen] at h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact D.mapGlue_seamVertex_substArc' C x
    · rw [seamVertex_substSeam]
  | refl x => exact (D.mapGlue C).refl _
  | symm x y _ ih => exact (D.mapGlue C).symm ih
  | trans x y w _ _ ih ih' => exact (D.mapGlue C).trans ih ih'

omit [Fintype ι] [DecidableEq ι] in
/-- A seam point that the seam does not move is a marked point of the outer circle. -/
theorem exists_eq_inl_inl_of_substSeam_eq
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)} (hz : substSeam z = z) :
    ∃ q : Fin k, z = Sum.inl (Sum.inl q) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact ⟨q, rfl⟩
  · exact absurd hz Sum.inr_ne_inl
  · exact absurd hz Sum.inl_ne_inr
  · exact y.1.elim0

/-- The vertical line over every seam point lies on the component of a port of the result: the
bottom curve through the point ends on the outer circle or is closed. -/
theorem exists_mapGlue_outPort_seamVertex (D : ArcDiagram ι ks k)
    (C : ∀ i, Cobordism (O i) (O' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    ∃ x, (D.mapGlue C).r (D.seamVertex O O' z) (D.outPort O O' x) := by
  by_cases hc : ∀ y, Quotient.mk (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive) y = Quotient.mk _ z → substSeam y ≠ y
  · refine ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr ⟨Quotient.mk _ z, hc⟩))), ?_⟩
    exact (D.mapGlue C).symm (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨⟨Quotient.mk _ z, hc⟩, z, rfl, rfl, rfl⟩))
  · obtain ⟨y, hy⟩ := not_forall.1 hc
    obtain ⟨hy, hfix⟩ := Classical.not_imp.1 hy
    obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq (not_not.1 hfix)
    exact ⟨Sum.inl q, (D.mapGlue C).symm
      (D.mapGlue_seamVertex_of_curveSetoid C (Quotient.exact hy))⟩

/-- **Every place of the surface lies on the component of a port of the result.** -/
theorem exists_mapGlue_outPort (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (v : D.MapVertex O O') : ∃ x, (D.mapGlue C).r v (D.outPort O O' x) := by
  rcases v with x | ⟨i, (p | l | l)⟩
  · exact ⟨x, (D.mapGlue C).refl _⟩
  · exact D.exists_mapGlue_outPort_seamVertex C (Sum.inr ⟨i, Sum.inl p⟩)
  · exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩))), (D.mapGlue C).symm
      (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩))⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, l⟩))), (D.mapGlue C).symm
      (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩))⟩

/-! ### Types of seam points and the two layers -/

/-- The type of a seam point, for a typing `t` of the marked points of the arc diagram: a marked
point of the diagram keeps its type, and a marked point of the outer circle of a smoothing in a
hole gets the type opposite to that of the marked point of the hole it is glued to. -/
def seamType (t : ArcEnd ι ks k → Bool) :
    SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) → Bool
  | Sum.inl x => t x
  | Sum.inr ⟨i, Sum.inl p⟩ => !t (Sum.inr ⟨i, p⟩)
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

omit [Fintype ι] [DecidableEq ι] in
/-- Crossing the seam changes the type. -/
theorem seamType_substSeam (t : ArcEnd ι ks k → Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) (hz : substSeam z ≠ z) :
    seamType t (substSeam z) = !seamType t z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact absurd rfl hz
  · rfl
  · exact (Bool.not_not _).symm
  · exact y.1.elim0

/-- The arcs of the layer `τ`: the arcs of `D` together with the arcs of the bottom smoothings
for the layer `false`, with the arcs of the top smoothings for the layer `true`. -/
def layerArc (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    Bool → SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) →
      SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)
  | false => substArc D fun i => (O i).toArcDiagram
  | true => substArc D fun i => (O' i).toArcDiagram

omit [Fintype ι] [DecidableEq ι] in
/-- Following an arc of a layer twice returns to the start. -/
theorem layerArc_involutive (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) (τ : Bool) :
    Function.Involutive (D.layerArc O O' τ) := by
  cases τ
  · exact substArc_involutive D fun i => (O i).toArcDiagram
  · exact substArc_involutive D fun i => (O' i).toArcDiagram

omit [Fintype ι] [DecidableEq ι] in
/-- For a checkerboard typing, the two ends of an arc of `D` or of a smoothing in a hole have
different types. -/
theorem seamType_substArc {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (O : ∀ i, Smoothing (ks i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    seamType t (substArc D (fun i => (O i).toArcDiagram) z) = !seamType t z := by
  rcases z with x | ⟨i, (p | y)⟩
  · exact ht.1 x
  · change (!t (Sum.inr ⟨i, (O i).pair p⟩)) = !!t (Sum.inr ⟨i, p⟩)
    have h := ht.2 i ((O i).pair p) p
    have h2 := (O i).even_pair_iff p
    have h3 : t (Sum.inr ⟨i, (O i).pair p⟩) ≠ t (Sum.inr ⟨i, p⟩) := fun h4 => by
      have := h.1 h4
      tauto
    revert h3
    cases t (Sum.inr ⟨i, (O i).pair p⟩) <;> cases t (Sum.inr ⟨i, p⟩) <;> simp
  · exact y.1.elim0

omit [Fintype ι] [DecidableEq ι] in
/-- For a checkerboard typing, the two ends of an arc of a layer have different types. -/
theorem seamType_layerArc {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (τ : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    seamType t (D.layerArc O O' τ z) = !seamType t z := by
  cases τ
  · exact seamType_substArc ht O z
  · exact seamType_substArc ht O' z

/-- The vertical lines over the two ends of an arc of a layer lie on the same component. -/
theorem mapGlue_seamVertex_layerArc (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (τ : Bool) (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.mapGlue C).r (D.seamVertex O O' z) (D.seamVertex O O' (D.layerArc O O' τ z)) := by
  cases τ
  · exact D.mapGlue_seamVertex_substArc C z
  · exact D.mapGlue_seamVertex_substArc' C z

/-- The vertical lines over two marked points on one curve of a layer lie on the same
component. -/
theorem mapGlue_seamVertex_of_layerCurve (D : ArcDiagram ι ks k)
    (C : ∀ i, Cobordism (O i) (O' i)) (τ : Bool)
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r z z') :
    (D.mapGlue C).r (D.seamVertex O O' z) (D.seamVertex O O' z') := by
  cases τ
  · exact D.mapGlue_seamVertex_of_curveSetoid C h
  · exact D.mapGlue_seamVertex_of_curveSetoid' C h

/-- The permutation of the seam points that follows the boundary of the pieces: from a point of
type `true` along the arc of the bottom layer, from a point of type `false` along the arc of the
top layer. -/
def turnPerm (D : ArcDiagram ι ks k) {t : ArcEnd ι ks k → Bool} (ht : D.IsCheckerboard t)
    (O O' : ∀ i, Smoothing (ks i)) :
    Equiv.Perm (SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :=
  altPerm (D.layerArc_involutive O O' false) (D.layerArc_involutive O O' true)
    (seamType_layerArc ht false) (seamType_layerArc ht true)

omit [Fintype ι] [DecidableEq ι] in
/-- The value of `turnPerm`. -/
theorem turnPerm_apply (D : ArcDiagram ι ks k) {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (O O' : ∀ i, Smoothing (ks i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.turnPerm ht O O' z = D.layerArc O O' (!seamType t z) z := by
  change (if seamType t z = true then _ else _) = _
  cases seamType t z <;> rfl

/-! ### The sides of the pieces -/

/-- The loops among the sides of the pieces: the loops of the bottoms and of the tops of the
cobordisms in the holes, and the closed arcs of the diagram. -/
abbrev LoopSide (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) : Type :=
  (Σ i, (O i).Loop ⊕ (O' i).Loop) ⊕ Fin D.loops

/-- The sides of the pieces of the surface obtained by placing cobordisms into the holes of `D`:
the seam points, each standing for a side of a vertical line, on a curtain or on a cobordism in a
hole, and the loops. -/
abbrev Side (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) : Type :=
  SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) ⊕ D.LoopSide O O'

/-- The place of the surface that carries a side. -/
def sideVertex (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    D.Side O O' → D.MapVertex O O'
  | Sum.inl z => D.seamVertex O O' z
  | Sum.inr (Sum.inl ⟨i, l⟩) => D.holePort O O' i (Sum.inr l)
  | Sum.inr (Sum.inr l) => D.botLoop O O' (Sum.inl l)

/-- The end of type `true` of the arc of `D` at a marked point. -/
def arcBase (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool) (x : ArcEnd ι ks k) :
    ArcEnd ι ks k :=
  if t x = true then x else D.pair x

omit [Fintype ι] [DecidableEq ι] in
/-- The two ends of an arc have the same end of type `true`. -/
theorem arcBase_pair {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (x : ArcEnd ι ks k) : D.arcBase t (D.pair x) = D.arcBase t x := by
  unfold arcBase
  rw [ht.1 x, D.pair_pair]
  cases t x <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- The chosen end of an arc has type `true`. -/
theorem t_arcBase {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (x : ArcEnd ι ks k) : t (D.arcBase t x) = true := by
  unfold arcBase
  split_ifs with h
  · exact h
  · rw [ht.1 x]
    simpa using h

/-- The vertical lines over a marked point and over the end of type `true` of its arc lie on the
same component. -/
theorem mapGlue_endVertex_arcBase (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) (x : ArcEnd ι ks k) :
    (D.mapGlue C).r (D.endVertex O O' x) (D.endVertex O O' (D.arcBase t x)) := by
  unfold arcBase
  split_ifs
  · exact (D.mapGlue C).refl _
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩))

/-- The piece on which a side lies: a component of a cobordism in a hole, named by its set of
ports, or the curtain over an arc of `D`, named by the end of type `true` of the arc, or the
cylinder over a closed arc of `D`. -/
def pieceLabel (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) :
    D.Side O O' → (Σ i, Finset (Port (O i) (O' i))) ⊕ (ArcEnd ι ks k ⊕ Fin D.loops)
  | Sum.inl (Sum.inl x) => Sum.inr (Sum.inl (D.arcBase t x))
  | Sum.inl (Sum.inr ⟨i, Sum.inl p⟩) => Sum.inl ⟨i, (C i).cls (Sum.inl p)⟩
  | Sum.inl (Sum.inr ⟨_, Sum.inr y⟩) => y.1.elim0
  | Sum.inr (Sum.inl ⟨i, l⟩) => Sum.inl ⟨i, (C i).cls (Sum.inr l)⟩
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)

/-- Two sides are related when they lie on the same piece. -/
def pieceSetoid (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) : Setoid (D.Side O O') :=
  Setoid.ker (D.pieceLabel t C)

/-- The permutation of the sides that follows the boundary of the pieces; it fixes the loops. -/
def sideTurn (D : ArcDiagram ι ks k) {t : ArcEnd ι ks k → Bool} (ht : D.IsCheckerboard t)
    (O O' : ∀ i, Smoothing (ks i)) : Equiv.Perm (D.Side O O') :=
  Equiv.Perm.sumCongr (D.turnPerm ht O O') 1

/-- The permutation of the sides that exchanges the two sides of every vertical line over a
marked point of a hole; it fixes the marked points of the outer circle and the loops. -/
def sideSeam (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) : Equiv.Perm (D.Side O O') :=
  Equiv.Perm.sumCongr (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
    (ls := fun _ i => i.elim0)).toPerm 1

omit [Fintype ι] [DecidableEq ι] in
/-- The two ends of an arc of a layer lie on the same piece. -/
theorem pieceLabel_layerArc {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (C : ∀ i, Cobordism (O i) (O' i)) (τ : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.pieceLabel t C (Sum.inl (D.layerArc O O' τ z)) = D.pieceLabel t C (Sum.inl z) := by
  rcases z with x | ⟨i, (p | y)⟩
  · have h1 : D.layerArc O O' τ (Sum.inl x) = Sum.inl (D.pair x) := by cases τ <;> rfl
    rw [h1]
    change Sum.inr (Sum.inl (D.arcBase t (D.pair x))) = Sum.inr (Sum.inl (D.arcBase t x))
    rw [arcBase_pair ht]
  · have h1 : ∃ p', D.layerArc O O' τ (Sum.inr ⟨i, Sum.inl p⟩) = Sum.inr ⟨i, Sum.inl p'⟩ ∧
        (C i).rel.r (Sum.inl p) (Sum.inl p') := by
      cases τ
      · exact ⟨(O i).pair p, rfl, (C i).rel_pair p⟩
      · exact ⟨(O' i).pair p, rfl, (C i).rel_pair' p⟩
    obtain ⟨p', h2, h3⟩ := h1
    rw [h2]
    change (Sum.inl ⟨i, (C i).cls (Sum.inl p')⟩ :
      (Σ i, Finset (Port (O i) (O' i))) ⊕ (ArcEnd ι ks k ⊕ Fin D.loops)) =
        Sum.inl ⟨i, (C i).cls (Sum.inl p)⟩
    rw [(C i).cls_eq_of_rel h3]
  · exact y.1.elim0

omit [Fintype ι] [DecidableEq ι] in
/-- Following the boundary of a piece stays on the piece. -/
theorem pieceSetoid_sideTurn {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (C : ∀ i, Cobordism (O i) (O' i)) (s : D.Side O O') :
    (D.pieceSetoid t C) s (D.sideTurn ht O O' s) := by
  rcases s with z | y
  · change D.pieceLabel t C (Sum.inl z) = D.pieceLabel t C (Sum.inl (D.turnPerm ht O O' z))
    rw [turnPerm_apply, pieceLabel_layerArc ht]
  · rfl

/-- The two sides of a vertical line lie on that line. -/
theorem sideVertex_sideSeam (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (s : D.Side O O') : D.sideVertex O O' (D.sideSeam O O' s) = D.sideVertex O O' s := by
  rcases s with z | y
  · exact D.seamVertex_substSeam O O' z
  · rfl

/-! ### Gluing the sides -/

/-- Two sides are glued when they are joined by a chain of sides that lie on one piece or on one
vertical line. -/
def sideGlue (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) : Setoid (D.Side O O') :=
  D.pieceSetoid t C ⊔ Equiv.Perm.SameCycle.setoid (D.sideSeam O O')

omit [Fintype ι] [DecidableEq ι] in
/-- Sides on one piece are glued. -/
theorem sideGlue_of_pieceLabel_eq (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) {s s' : D.Side O O'}
    (h : D.pieceLabel t C s = D.pieceLabel t C s') : D.sideGlue t C s s' :=
  (le_sup_left : D.pieceSetoid t C ≤ D.sideGlue t C) h

omit [Fintype ι] [DecidableEq ι] in
/-- The two sides of a vertical line are glued. -/
theorem sideGlue_sideSeam (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) (s : D.Side O O') :
    D.sideGlue t C s (D.sideSeam O O' s) :=
  (le_sup_right : Equiv.Perm.SameCycle.setoid (D.sideSeam O O') ≤ D.sideGlue t C)
    ⟨1, by rw [zpow_one]⟩

/-- Sides on one piece carry places of one component. -/
theorem mapGlue_sideVertex_of_pieceLabel_eq (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) {s s' : D.Side O O'}
    (h : D.pieceLabel t C s = D.pieceLabel t C s') :
    (D.mapGlue C).r (D.sideVertex O O' s) (D.sideVertex O O' s') := by
  have key : ∀ s : D.Side O O',
      (∃ i p, D.sideVertex O O' s = D.holePort O O' i p ∧
        D.pieceLabel t C s = Sum.inl ⟨i, (C i).cls p⟩) ∨
      (∃ x, D.sideVertex O O' s = D.endVertex O O' x ∧
        D.pieceLabel t C s = Sum.inr (Sum.inl (D.arcBase t x))) ∨
      ∃ l, D.sideVertex O O' s = D.botLoop O O' (Sum.inl l) ∧
        D.pieceLabel t C s = Sum.inr (Sum.inr l) := by
    rintro ((x | ⟨i, (p | y)⟩) | (⟨i, l⟩ | l))
    · exact Or.inr (Or.inl ⟨x, rfl, rfl⟩)
    · exact Or.inl ⟨i, Sum.inl p, rfl, rfl⟩
    · exact y.1.elim0
    · exact Or.inl ⟨i, Sum.inr l, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨l, rfl, rfl⟩)
  rcases key s with ⟨i, p, h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨l, h1, h2⟩ <;>
    rcases key s' with ⟨i', p', h1', h2'⟩ | ⟨x', h1', h2'⟩ | ⟨l', h1', h2'⟩ <;>
    rw [h2, h2'] at h <;> rw [h1, h1']
  · have h3 := Sum.inl_injective h
    obtain rfl : i = i' := congrArg Sigma.fst h3
    have h4 : (C i).cls p = (C i).cls p' := eq_of_heq (Sigma.mk.inj h3).2
    have h5 : p' ∈ (C i).cls p := by
      rw [h4, Cobordism.mem_cls]
    exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, p, p', rfl, rfl, (C i).mem_cls.1 h5⟩)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h3 : D.arcBase t x = D.arcBase t x' := Sum.inl_injective (Sum.inr_injective h)
    refine (D.mapGlue C).trans (D.mapGlue_endVertex_arcBase t C x) ?_
    rw [h3]
    exact (D.mapGlue C).symm (D.mapGlue_endVertex_arcBase t C x')
  · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
  · obtain rfl : l = l' := Sum.inr_injective (Sum.inr_injective h)
    exact (D.mapGlue C).refl _

/-- Glued sides carry places of one component. -/
theorem mapGlue_sideVertex_of_sideGlue (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) {s s' : D.Side O O'} (h : D.sideGlue t C s s') :
    (D.mapGlue C).r (D.sideVertex O O' s) (D.sideVertex O O' s') := by
  have hle : D.sideGlue t C ≤ Setoid.comap (D.sideVertex O O') (D.mapGlue C) := by
    refine sup_le (fun s s' h => D.mapGlue_sideVertex_of_pieceLabel_eq t C h) ?_
    refine Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun s => ?_
    change (D.mapGlue C).r (D.sideVertex O O' s) (D.sideVertex O O' (D.sideSeam O O' s))
    rw [sideVertex_sideSeam]
  exact hle h

/-- A side attached to a place of the surface: the seam point or the loop that stands for it;
for a closed curve made of arcs of `D` and of the smoothings in the holes, a chosen marked point
on the curve. -/
noncomputable def vertexSide (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    D.MapVertex O O' → D.Side O O'
  | Sum.inl (Sum.inl q) => Sum.inl (Sum.inl (Sum.inl q))
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl l))) => Sum.inr (Sum.inr l)
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))) => Sum.inr (Sum.inl ⟨i, Sum.inl l⟩)
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr γ)))) => Sum.inl (Quotient.out γ.1)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl l))) => Sum.inr (Sum.inr l)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, l⟩)))) => Sum.inr (Sum.inl ⟨i, Sum.inr l⟩)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ)))) => Sum.inl (Quotient.out γ.1)
  | Sum.inr ⟨i, Sum.inl p⟩ => Sum.inl (Sum.inr ⟨i, Sum.inl p⟩)
  | Sum.inr ⟨i, Sum.inr l⟩ => Sum.inr (Sum.inl ⟨i, l⟩)

/-- The side attached to a place carries a place of the same component. -/
theorem mapGlue_sideVertex_vertexSide (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (v : D.MapVertex O O') :
    (D.mapGlue C).r v (D.sideVertex O O' (D.vertexSide O O' v)) := by
  rcases v with (q | (l | ⟨i, l⟩ | γ) | (l | ⟨i, l⟩ | γ)) | ⟨i, (p | l)⟩
  · exact (D.mapGlue C).refl _
  · exact (D.mapGlue C).refl _
  · exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨γ, Quotient.out γ.1, Quotient.out_eq γ.1, rfl, rfl⟩)
  · exact (D.mapGlue C).symm (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inl ⟨l, rfl, rfl⟩))
  · exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨i, l, rfl, rfl⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨γ, Quotient.out γ.1, Quotient.out_eq γ.1, rfl, rfl⟩)
  · exact (D.mapGlue C).refl _
  · exact (D.mapGlue C).refl _

/-- Every side is glued to the side attached to the place it carries. -/
theorem sideGlue_vertexSide_sideVertex (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (C : ∀ i, Cobordism (O i) (O' i)) (s : D.Side O O') :
    D.sideGlue t C (D.vertexSide O O' (D.sideVertex O O' s)) s := by
  rcases s with ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) | (⟨i, l⟩ | l)
  · exact (D.sideGlue t C).refl _
  · exact (D.sideGlue t C).symm (D.sideGlue_sideSeam t C _)
  · exact (D.sideGlue t C).refl _
  · exact y.1.elim0
  · exact (D.sideGlue t C).refl _
  · exact (D.sideGlue t C).refl _

omit [Fintype ι] [DecidableEq ι] in
/-- Seam points on one curve of a layer are glued as sides. -/
theorem sideGlue_of_layerCurve {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (C : ∀ i, Cobordism (O i) (O' i)) (τ : Bool)
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r z z') :
    D.sideGlue t C (Sum.inl z) (Sum.inl z') := by
  rw [curveSetoid_iff_eqvGen] at h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact D.sideGlue_of_pieceLabel_eq t C (pieceLabel_layerArc ht C τ x).symm
    · exact D.sideGlue_sideSeam t C (Sum.inl x)
  | refl x => exact (D.sideGlue t C).refl _
  | symm x y _ ih => exact (D.sideGlue t C).symm ih
  | trans x y w _ _ ih ih' => exact (D.sideGlue t C).trans ih ih'

/-- The curve of the bottom of the result that starts at a marked point of the outer circle ends
at its partner for the composed pairing. -/
theorem through_inl_inl (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    through (substArc D fun i => (O i).toArcDiagram) substSeam (Sum.inl (Sum.inl q)) =
      Sum.inl (Sum.inl (D.smoothingPair O q)) := by
  have : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  have h1 := substIncl_subst_pair D (fun i => (O i).toArcDiagram) (Sum.inl q)
  rw [← inl_outerPair] at h1
  exact h1.symm

/-- The two ends of a composed arc of a layer lie on one curve of that layer. -/
theorem layerCurve_inl_inl_pair (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q) (τ : Bool) (q : Fin k) :
    (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r (Sum.inl (Sum.inl q))
      (Sum.inl (Sum.inl ((if τ = true then D.smoothing O' else D.smoothing O).pair q))) := by
  cases τ
  · have h := curveSetoid_through (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive (z := Sum.inl (Sum.inl q)) rfl
    rw [through_inl_inl, ← hO] at h
    exact h
  · have h := curveSetoid_through (substArc_involutive D fun i => (O' i).toArcDiagram)
      substSeam_involutive (z := Sum.inl (Sum.inl q)) rfl
    rw [through_inl_inl, ← hO'] at h
    exact h

/-- Adjacent places of the surface have glued sides attached. -/
theorem sideGlue_vertexSide_of_mapAdj {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (C : ∀ i, Cobordism (O i) (O' i)) {v v' : D.MapVertex O O'} (h : D.mapAdj C v v') :
    D.sideGlue t C (D.vertexSide O O' v) (D.vertexSide O O' v') := by
  have hport : ∀ i p, D.pieceLabel t C (D.vertexSide O O' (D.holePort O O' i p)) =
      Sum.inl ⟨i, (C i).cls p⟩ := by
    intro i p
    rcases p with a | l <;> rfl
  have hseam : ∀ z, D.sideGlue t C (D.vertexSide O O' (D.seamVertex O O' z)) (Sum.inl z) :=
    fun z => D.sideGlue_vertexSide_sideVertex t C (Sum.inl z)
  rcases h with ⟨i, p, p', rfl, rfl, hpp⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · refine D.sideGlue_of_pieceLabel_eq t C ?_
    rw [hport, hport, (C i).cls_eq_of_rel hpp]
  · refine (D.sideGlue t C).trans (hseam (Sum.inl x)) ((D.sideGlue t C).trans ?_
      ((D.sideGlue t C).symm (hseam (Sum.inl (D.pair x)))))
    refine D.sideGlue_of_pieceLabel_eq t C ?_
    change Sum.inr (Sum.inl (D.arcBase t x)) = Sum.inr (Sum.inl (D.arcBase t (D.pair x)))
    rw [arcBase_pair ht]
  · exact (D.sideGlue t C).refl _
  · exact (D.sideGlue t C).refl _
  · exact (D.sideGlue t C).refl _
  · refine (D.sideGlue t C).trans ?_ ((D.sideGlue t C).symm (hseam z))
    exact sideGlue_of_layerCurve ht C false (Quotient.exact ((Quotient.out_eq γ.1).trans hz.symm))
  · refine (D.sideGlue t C).trans ?_ ((D.sideGlue t C).symm (hseam z))
    exact sideGlue_of_layerCurve ht C true (Quotient.exact ((Quotient.out_eq γ.1).trans hz.symm))
  · exact sideGlue_of_layerCurve ht C false (D.layerCurve_inl_inl_pair hO hO' false q)
  · exact sideGlue_of_layerCurve ht C true (D.layerCurve_inl_inl_pair hO hO' true q)

/-- **Two sides are glued exactly when the places they carry lie on one component.** -/
theorem sideGlue_iff {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (C : ∀ i, Cobordism (O i) (O' i)) (s s' : D.Side O O') :
    D.sideGlue t C s s' ↔ (D.mapGlue C).r (D.sideVertex O O' s) (D.sideVertex O O' s') := by
  refine ⟨D.mapGlue_sideVertex_of_sideGlue t C, fun h => ?_⟩
  have hle : D.mapGlue C ≤ Setoid.comap (D.vertexSide O O') (D.sideGlue t C) :=
    Setoid.eqvGen_le fun v v' hvv' => sideGlue_vertexSide_of_mapAdj ht hO hO' C hvv'
  exact (D.sideGlue t C).trans ((D.sideGlue t C).symm (D.sideGlue_vertexSide_sideVertex t C s))
    ((D.sideGlue t C).trans (hle h) (D.sideGlue_vertexSide_sideVertex t C s'))

/-! ### Counting the sides of a component -/

/-- The sides that carry places of a set `K`: the marked points of `D`, then the marked points
of the holes a second time, then the loops. -/
theorem natCard_sides (D : ArcDiagram ι ks k) (K : Finset (D.MapVertex O O'))
    (P : D.Side O O' → Prop) (hP : ∀ s, P s ↔ D.sideVertex O O' s ∈ K) :
    Nat.card {s // P s} =
      (Finset.univ.filter fun x : ArcEnd ι ks k => D.endVertex O O' x ∈ K).card +
        ∑ i, (Finset.univ.filter fun p : Fin (ks i) =>
          D.holePort O O' i (Sum.inl p) ∈ K).card +
        (Finset.univ.filter fun y : D.LoopSide O O' => D.sideVertex O O' (Sum.inr y) ∈ K).card := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight hP), Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_filter_sum, card_filter_sum, card_filter_sigma]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [card_filter_sum]
  have h0 : (Finset.univ.filter fun b : (Σ j : Fin 0, Fin (j.elim0 : ℕ)) =>
      D.sideVertex O O' (Sum.inl (Sum.inr ⟨i, Sum.inr b⟩)) ∈ K) = ∅ := by
    ext b
    exact b.1.elim0
  rw [h0, Finset.card_empty, add_zero]
  rfl

/-- The marked point of `D`, or the loop, under a side: the two sides of a vertical line lie over
one marked point. -/
def sideBase (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    D.Side O O' → ArcEnd ι ks k ⊕ D.LoopSide O O'
  | Sum.inl (Sum.inl x) => Sum.inl x
  | Sum.inl (Sum.inr ⟨i, Sum.inl p⟩) => Sum.inl (Sum.inr ⟨i, p⟩)
  | Sum.inl (Sum.inr ⟨_, Sum.inr y⟩) => y.1.elim0
  | Sum.inr y => Sum.inr y

omit [Fintype ι] [DecidableEq ι] in
/-- The two sides of a vertical line lie over the same marked point. -/
theorem sideBase_sideSeam (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (s : D.Side O O') : D.sideBase O O' (D.sideSeam O O' s) = D.sideBase O O' s := by
  rcases s with ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) | y
  · rfl
  · rfl
  · rfl
  · exact y.1.elim0
  · rfl

/-- The vertical lines of a set `K` of places, counted by the sides: there is one cycle of the
exchange of sides for every marked point of `D` with its vertical line in `K`, and one for every
loop. -/
theorem natCard_seamCycles (D : ArcDiagram ι ks k) (K : Finset (D.MapVertex O O'))
    (P : D.Side O O' → Prop) (hP : ∀ s, P s ↔ D.sideVertex O O' s ∈ K) :
    Nat.card (Quotient ((Equiv.Perm.SameCycle.setoid (D.sideSeam O O')).comap
        (Subtype.val : {s // P s} → D.Side O O'))) =
      (Finset.univ.filter fun x : ArcEnd ι ks k => D.endVertex O O' x ∈ K).card +
        (Finset.univ.filter fun y : D.LoopSide O O' => D.sideVertex O O' (Sum.inr y) ∈ K).card := by
  classical
  have hle : Equiv.Perm.SameCycle.setoid (D.sideSeam O O') ≤ Setoid.ker (D.sideBase O O') :=
    Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun s => (D.sideBase_sideSeam O O' s).symm
  rw [natCard_quotient_eq_of_reps _
    (fun q : {x : ArcEnd ι ks k // D.endVertex O O' x ∈ K} ⊕
        {y : D.LoopSide O O' // D.sideVertex O O' (Sum.inr y) ∈ K} =>
      (Sum.elim (fun x => ⟨Sum.inl (Sum.inl x.1), (hP _).2 x.2⟩)
        (fun y => ⟨Sum.inr y.1, (hP _).2 y.2⟩) q : {s // P s}))]
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  · intro q q' h
    have h1 : D.sideBase O O' _ = D.sideBase O O' _ := hle h
    rcases q with x | y <;> rcases q' with x' | y'
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h1))
    · exact absurd h1 Sum.inl_ne_inr
    · exact absurd h1 Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h1))
  · rintro ⟨s, hs⟩
    rcases s with ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) | y
    · exact ⟨Sum.inl ⟨Sum.inl q, (hP _).1 hs⟩, Equiv.Perm.SameCycle.refl _ _⟩
    · exact ⟨Sum.inl ⟨Sum.inr ⟨i, p⟩, (hP _).1 hs⟩, Equiv.Perm.SameCycle.refl _ _⟩
    · exact ⟨Sum.inl ⟨Sum.inr ⟨i, p⟩, (hP _).1 hs⟩, ⟨1, by rw [zpow_one]; rfl⟩⟩
    · exact y.1.elim0
    · exact ⟨Sum.inr ⟨y, (hP _).1 hs⟩, Equiv.Perm.SameCycle.refl _ _⟩

/-- The pieces inside a set `K` of places closed under gluing, counted by the sides: the
components of the cobordisms in the holes, the curtains and the cylinders over closed arcs. -/
theorem natCard_pieces {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (C : ∀ i, Cobordism (O i) (O' i)) (K : Finset (D.MapVertex O O'))
    (hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ K → v' ∈ K)
    (P : D.Side O O' → Prop) (hP : ∀ s, P s ↔ D.sideVertex O O' s ∈ K) :
    Nat.card (Quotient ((D.pieceSetoid t C).comap (Subtype.val : {s // P s} → D.Side O O'))) =
      ∑ i, ((Finset.univ.filter fun p => D.holePort O O' i p ∈ K).image (C i).cls).card +
        ((Finset.univ.filter fun x : ArcEnd ι ks k => t x = true ∧ D.endVertex O O' x ∈ K).card +
          (Finset.univ.filter fun l : Fin D.loops => D.botLoop O O' (Sum.inl l) ∈ K).card) := by
  classical
  have hport : ∀ i p, D.pieceLabel t C (D.vertexSide O O' (D.holePort O O' i p)) =
      Sum.inl ⟨i, (C i).cls p⟩ := by
    intro i p
    rcases p with a | l <;> rfl
  have hportV : ∀ i p, D.sideVertex O O' (D.vertexSide O O' (D.holePort O O' i p)) =
      D.holePort O O' i p := by
    intro i p
    rcases p with a | l <;> rfl
  have hch : ∀ (i : ι) (r : {r // r ∈ (Finset.univ.filter fun p =>
      D.holePort O O' i p ∈ K).image (C i).cls}),
      ∃ p, D.holePort O O' i p ∈ K ∧ (C i).cls p = r.1 := by
    intro i r
    obtain ⟨p, hp, hpr⟩ := Finset.mem_image.1 r.2
    exact ⟨p, (Finset.mem_filter.1 hp).2, hpr⟩
  have hbase : ∀ x : {x : ArcEnd ι ks k // t x = true ∧ D.endVertex O O' x ∈ K},
      D.arcBase t x.1 = x.1 := fun x => if_pos x.2.1
  rw [natCard_quotient_eq_of_reps _
    (fun q : (Σ i, {r // r ∈ (Finset.univ.filter fun p =>
        D.holePort O O' i p ∈ K).image (C i).cls}) ⊕
        ({x : ArcEnd ι ks k // t x = true ∧ D.endVertex O O' x ∈ K} ⊕
          {l : Fin D.loops // D.botLoop O O' (Sum.inl l) ∈ K}) =>
      (Sum.elim (fun y => ⟨D.vertexSide O O' (D.holePort O O' y.1 (hch y.1 y.2).choose),
          (hP _).2 (by rw [hportV]; exact (hch y.1 y.2).choose_spec.1)⟩)
        (Sum.elim (fun x => ⟨Sum.inl (Sum.inl x.1), (hP _).2 x.2.2⟩)
          (fun l => ⟨Sum.inr (Sum.inr l.1), (hP _).2 l.2⟩)) q : {s // P s}))]
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_subtype, Fintype.card_subtype]
    simp only [Fintype.card_coe]
  · intro q q' h
    have h1 : D.pieceLabel t C _ = D.pieceLabel t C _ := h
    rcases q with ⟨i, r⟩ | x | l <;> rcases q' with ⟨i', r'⟩ | x' | l'
    · simp only [Sum.elim_inl] at h1
      rw [hport, hport, (hch i r).choose_spec.2, (hch i' r').choose_spec.2] at h1
      have h3 := Sum.inl_injective h1
      obtain rfl : i = i' := congrArg Sigma.fst h3
      have h4 : r.1 = r'.1 := eq_of_heq (Sigma.mk.inj h3).2
      rw [Subtype.ext h4]
    · simp only [Sum.elim_inl, Sum.elim_inr] at h1
      rw [hport] at h1
      exact absurd h1 Sum.inl_ne_inr
    · simp only [Sum.elim_inl, Sum.elim_inr] at h1
      rw [hport] at h1
      exact absurd h1 Sum.inl_ne_inr
    · simp only [Sum.elim_inl, Sum.elim_inr] at h1
      rw [hport] at h1
      exact absurd h1 Sum.inr_ne_inl
    · have h2 : D.arcBase t x.1 = D.arcBase t x'.1 := Sum.inl_injective (Sum.inr_injective h1)
      rw [hbase, hbase] at h2
      rw [Subtype.ext h2]
    · exact absurd (Sum.inr_injective h1) Sum.inl_ne_inr
    · simp only [Sum.elim_inl, Sum.elim_inr] at h1
      rw [hport] at h1
      exact absurd h1 Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
    · have h2 : l.1 = l'.1 := Sum.inr_injective (Sum.inr_injective h1)
      rw [Subtype.ext h2]
  · rintro ⟨s, hs⟩
    have hs' := (hP _).1 hs
    rcases s with (x | ⟨i, (p | y)⟩) | (⟨i, l⟩ | l)
    · have hmem : D.endVertex O O' (D.arcBase t x) ∈ K :=
        hK _ _ (D.mapGlue_endVertex_arcBase t C x) hs'
      refine ⟨Sum.inr (Sum.inl ⟨D.arcBase t x, t_arcBase ht x, hmem⟩), ?_⟩
      change Sum.inr (Sum.inl (D.arcBase t x)) = Sum.inr (Sum.inl (D.arcBase t (D.arcBase t x)))
      rw [show D.arcBase t (D.arcBase t x) = D.arcBase t x from if_pos (t_arcBase ht x)]
    · have hmem : (C i).cls (Sum.inl p) ∈ (Finset.univ.filter fun p =>
          D.holePort O O' i p ∈ K).image (C i).cls :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩)
      refine ⟨Sum.inl ⟨i, ⟨_, hmem⟩⟩, ?_⟩
      change D.pieceLabel t C (Sum.inl (Sum.inr ⟨i, Sum.inl p⟩)) = D.pieceLabel t C _
      simp only [Sum.elim_inl]
      rw [hport, (hch i ⟨_, hmem⟩).choose_spec.2]
      rfl
    · exact y.1.elim0
    · have hmem : (C i).cls (Sum.inr l) ∈ (Finset.univ.filter fun p =>
          D.holePort O O' i p ∈ K).image (C i).cls :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩)
      refine ⟨Sum.inl ⟨i, ⟨_, hmem⟩⟩, ?_⟩
      change D.pieceLabel t C (Sum.inr (Sum.inl ⟨i, l⟩)) = D.pieceLabel t C _
      simp only [Sum.elim_inl]
      rw [hport, (hch i ⟨_, hmem⟩).choose_spec.2]
      rfl
    · exact ⟨Sum.inr (Sum.inr ⟨l, hs'⟩), rfl⟩

/-- The boundary circle of a piece through a side: for a side on a curtain the arc of `D`, named
by its end of type `true`; for a side on a cobordism in a hole the circle of its bottom and top
through the marked point; a loop for itself. -/
def turnMark (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool) (O O' : ∀ i, Smoothing (ks i)) :
    D.Side O O' → (ArcEnd ι ks k ⊕ Σ i, Finset (Fin (ks i))) ⊕ D.LoopSide O O'
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (D.arcBase t x))
  | Sum.inl (Sum.inr ⟨i, Sum.inl p⟩) =>
    Sum.inl (Sum.inr ⟨i, Finset.univ.filter ((O i).SameCircle (O' i) p)⟩)
  | Sum.inl (Sum.inr ⟨_, Sum.inr y⟩) => y.1.elim0
  | Sum.inr y => Sum.inr y

omit [Fintype ι] [DecidableEq ι] in
/-- The two ends of an arc of a layer lie on the same boundary circle of a piece. -/
theorem turnMark_layerArc {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (τ : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.turnMark t O O' (Sum.inl (D.layerArc O O' τ z)) = D.turnMark t O O' (Sum.inl z) := by
  rcases z with x | ⟨i, (p | y)⟩
  · have h1 : D.layerArc O O' τ (Sum.inl x) = Sum.inl (D.pair x) := by cases τ <;> rfl
    rw [h1]
    change Sum.inl (Sum.inl (D.arcBase t (D.pair x))) = Sum.inl (Sum.inl (D.arcBase t x))
    rw [arcBase_pair ht]
  · have h1 : ∃ p', D.layerArc O O' τ (Sum.inr ⟨i, Sum.inl p⟩) = Sum.inr ⟨i, Sum.inl p'⟩ ∧
        (O i).SameCircle (O' i) p p' := by
      cases τ
      · exact ⟨(O i).pair p, rfl, (O i).sameCircle_pair (O' i) p⟩
      · exact ⟨(O' i).pair p, rfl, (O i).sameCircle_pair' (O' i) p⟩
    obtain ⟨p', h2, h3⟩ := h1
    rw [h2]
    change (Sum.inl (Sum.inr ⟨i, Finset.univ.filter ((O i).SameCircle (O' i) p')⟩) :
      (ArcEnd ι ks k ⊕ Σ i, Finset (Fin (ks i))) ⊕ D.LoopSide O O') =
        Sum.inl (Sum.inr ⟨i, Finset.univ.filter ((O i).SameCircle (O' i) p)⟩)
    rw [(filter_eq_filter_iff_of_equivalence (Smoothing.sameCircle_equivalence _ _)).2 h3]
  · exact y.1.elim0

omit [Fintype ι] [DecidableEq ι] in
/-- Following the boundary of a piece stays on one boundary circle. -/
theorem turnMark_sideTurn {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (s : D.Side O O') :
    D.turnMark t O O' (D.sideTurn ht O O' s) = D.turnMark t O O' s := by
  rcases s with z | y
  · change D.turnMark t O O' (Sum.inl (D.turnPerm ht O O' z)) = _
    rw [turnPerm_apply, turnMark_layerArc ht]
  · rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Marked points of a hole on one circle of the bottom and the top of the cobordism placed there
lie on one cycle of the boundary permutation. -/
theorem sameCycle_turnPerm_of_sameCircle {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (i : ι) {p p' : Fin (ks i)}
    (h : (O i).SameCircle (O' i) p p') :
    (D.turnPerm ht O O').SameCycle (Sum.inr ⟨i, Sum.inl p⟩) (Sum.inr ⟨i, Sum.inl p'⟩) := by
  rw [Smoothing.sameCircle_iff_circleRel,
    InvolutionPair.circleRel_iff_eqvGen (O i).pair_pair (O' i).pair_pair] at h
  refine (sameCycle_altPerm_iff _ _ _ _ _ _).2 ?_
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y w _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

omit [Fintype ι] [DecidableEq ι] in
/-- A marked point of `D` and the end of type `true` of its arc lie on one cycle of the boundary
permutation. -/
theorem sameCycle_turnPerm_arcBase {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (x : ArcEnd ι ks k) :
    (D.turnPerm ht O O').SameCycle (Sum.inl x) (Sum.inl (D.arcBase t x)) := by
  refine (sameCycle_altPerm_iff _ _ _ _ _ _).2 ?_
  unfold arcBase
  split_ifs
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The boundary circles of the pieces inside a set `K` of places closed under gluing, counted by
the sides: the arcs of `D`, the circles of the bottoms and tops of the cobordisms in the holes
through marked points, and the loops. -/
theorem natCard_turnCycles {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (C : ∀ i, Cobordism (O i) (O' i)) (K : Finset (D.MapVertex O O'))
    (hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ K → v' ∈ K)
    (P : D.Side O O' → Prop) (hP : ∀ s, P s ↔ D.sideVertex O O' s ∈ K) :
    Nat.card (Quotient ((Equiv.Perm.SameCycle.setoid (D.sideTurn ht O O')).comap
        (Subtype.val : {s // P s} → D.Side O O'))) =
      (Finset.univ.filter fun x : ArcEnd ι ks k => t x = true ∧ D.endVertex O O' x ∈ K).card +
        ∑ i, ((Finset.univ.filter fun p : Fin (ks i) =>
          D.holePort O O' i (Sum.inl p) ∈ K).image
            fun p => Finset.univ.filter ((O i).SameCircle (O' i) p)).card +
        (Finset.univ.filter fun y : D.LoopSide O O' => D.sideVertex O O' (Sum.inr y) ∈ K).card := by
  classical
  have hle : Equiv.Perm.SameCycle.setoid (D.sideTurn ht O O') ≤ Setoid.ker (D.turnMark t O O') :=
    Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun s => (turnMark_sideTurn ht s).symm
  have hch : ∀ (i : ι) (F : {F // F ∈ (Finset.univ.filter fun p : Fin (ks i) =>
      D.holePort O O' i (Sum.inl p) ∈ K).image
        fun p => Finset.univ.filter ((O i).SameCircle (O' i) p)}),
      ∃ p, D.holePort O O' i (Sum.inl p) ∈ K ∧
        Finset.univ.filter ((O i).SameCircle (O' i) p) = F.1 := by
    intro i F
    obtain ⟨p, hp, hpF⟩ := Finset.mem_image.1 F.2
    exact ⟨p, (Finset.mem_filter.1 hp).2, hpF⟩
  have hbase : ∀ x : {x : ArcEnd ι ks k // t x = true ∧ D.endVertex O O' x ∈ K},
      D.arcBase t x.1 = x.1 := fun x => if_pos x.2.1
  rw [natCard_quotient_eq_of_reps _
    (fun q : ({x : ArcEnd ι ks k // t x = true ∧ D.endVertex O O' x ∈ K} ⊕
        Σ i, {F // F ∈ (Finset.univ.filter fun p : Fin (ks i) =>
          D.holePort O O' i (Sum.inl p) ∈ K).image
            fun p => Finset.univ.filter ((O i).SameCircle (O' i) p)}) ⊕
        {y : D.LoopSide O O' // D.sideVertex O O' (Sum.inr y) ∈ K} =>
      (match q with
        | Sum.inl (Sum.inl x) => ⟨Sum.inl (Sum.inl x.1), (hP _).2 x.2.2⟩
        | Sum.inl (Sum.inr y) => ⟨Sum.inl (Sum.inr ⟨y.1, Sum.inl (hch y.1 y.2).choose⟩),
            (hP _).2 (hch y.1 y.2).choose_spec.1⟩
        | Sum.inr y => ⟨Sum.inr y.1, (hP _).2 y.2⟩ : {s // P s}))]
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_subtype, Fintype.card_subtype]
    simp only [Fintype.card_coe]
  · intro q q' h
    have h1 : D.turnMark t O O' _ = D.turnMark t O O' _ := hle h
    rcases q with (x | ⟨i, F⟩) | y <;> rcases q' with (x' | ⟨i', F'⟩) | y'
    · have h2 : D.arcBase t x.1 = D.arcBase t x'.1 := Sum.inl_injective (Sum.inl_injective h1)
      rw [hbase, hbase] at h2
      rw [Subtype.ext h2]
    · exact absurd (Sum.inl_injective h1) Sum.inl_ne_inr
    · exact absurd h1 Sum.inl_ne_inr
    · exact absurd (Sum.inl_injective h1) Sum.inr_ne_inl
    · have h3 : (⟨i, Finset.univ.filter ((O i).SameCircle (O' i) (hch i F).choose)⟩ :
          Σ i, Finset (Fin (ks i))) =
            ⟨i', Finset.univ.filter ((O i').SameCircle (O' i') (hch i' F').choose)⟩ :=
        Sum.inr_injective (Sum.inl_injective h1)
      rw [(hch i F).choose_spec.2, (hch i' F').choose_spec.2] at h3
      obtain rfl : i = i' := congrArg Sigma.fst h3
      have h4 : F.1 = F'.1 := eq_of_heq (Sigma.mk.inj h3).2
      rw [Subtype.ext h4]
    · exact absurd h1 Sum.inl_ne_inr
    · exact absurd h1 Sum.inr_ne_inl
    · exact absurd h1 Sum.inr_ne_inl
    · have h2 : y.1 = y'.1 := Sum.inr_injective h1
      rw [Subtype.ext h2]
  · rintro ⟨s, hs⟩
    have hs' := (hP _).1 hs
    rcases s with (x | ⟨i, (p | y)⟩) | y
    · have hmem : D.endVertex O O' (D.arcBase t x) ∈ K :=
        hK _ _ (D.mapGlue_endVertex_arcBase t C x) hs'
      refine ⟨Sum.inl (Sum.inl ⟨D.arcBase t x, t_arcBase ht x, hmem⟩), ?_⟩
      exact (sameCycle_sumCongr_one_inl _ _ _).2 (sameCycle_turnPerm_arcBase ht x)
    · have hmem : Finset.univ.filter ((O i).SameCircle (O' i) p) ∈
          (Finset.univ.filter fun p : Fin (ks i) => D.holePort O O' i (Sum.inl p) ∈ K).image
            fun p => Finset.univ.filter ((O i).SameCircle (O' i) p) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩)
      refine ⟨Sum.inl (Sum.inr ⟨i, ⟨_, hmem⟩⟩), ?_⟩
      refine (sameCycle_sumCongr_one_inl _ _ _).2 (sameCycle_turnPerm_of_sameCircle ht i ?_)
      exact (filter_eq_filter_iff_of_equivalence (Smoothing.sameCircle_equivalence _ _)).1
        (hch i ⟨_, hmem⟩).choose_spec.2.symm
    · exact y.1.elim0
    · exact ⟨Sum.inr ⟨y, hs'⟩, Equiv.Perm.SameCycle.refl _ _⟩

/-! ### The boundary circles of the result -/

/-- The curve of a layer that starts at a marked point of the outer circle ends at its partner
for the smoothing of that layer. -/
theorem through_layerArc_inl_inl (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q) (τ : Bool) (q : Fin k) :
    through (D.layerArc O O' τ) substSeam (Sum.inl (Sum.inl q)) =
      Sum.inl (Sum.inl ((if τ = true then D.smoothing O' else D.smoothing O).pair q)) := by
  cases τ
  · exact (D.through_inl_inl O q).trans (by rw [← hO]; rfl)
  · exact (D.through_inl_inl O' q).trans (by rw [← hO']; rfl)

/-- The marks of a point of a layer.  The marks of the first kind are the marked points of the
outer circle on the circles of the result through the free ends of the curve of the layer
through the point.  The marks of the second kind, present when that curve is closed, are the
points of the curve together with the layer. -/
def layerMark (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (x : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool) :
    Set (Fin k ⊕ SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool) :=
  {m | (∃ q q', m = Sum.inl q' ∧
        (curveSetoid (D.layerArc_involutive O O' x.2) substSeam_involutive).r x.1
          (Sum.inl (Sum.inl q)) ∧ (D.smoothing O).SameCircle (D.smoothing O') q q') ∨
      ∃ y, m = Sum.inr (y, x.2) ∧
        (curveSetoid (D.layerArc_involutive O O' x.2) substSeam_involutive).r x.1 y ∧
        ∀ w, (curveSetoid (D.layerArc_involutive O O' x.2) substSeam_involutive).r x.1 w →
          substSeam w ≠ w}

/-- Two points on one curve of a layer have the same marks. -/
theorem layerMark_eq_of_layerCurve (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (τ : Bool) {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r z z') :
    D.layerMark O O' (z, τ) = D.layerMark O O' (z', τ) := by
  have key : ∀ z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0),
      (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r z z' →
      D.layerMark O O' (z, τ) ⊆ D.layerMark O O' (z', τ) := by
    intro z z' h m hm
    rcases hm with ⟨q, q', rfl, hc, hs⟩ | ⟨y, rfl, hc, hcl⟩
    · exact Or.inl ⟨q, q', rfl, Setoid.trans' _ (Setoid.symm' _ h) hc, hs⟩
    · exact Or.inr ⟨y, rfl, Setoid.trans' _ (Setoid.symm' _ h) hc,
        fun w hw => hcl w (Setoid.trans' _ h hw)⟩
  exact Set.Subset.antisymm (key z z' h) (key z' z (Setoid.symm' _ h))

/-- The marks of a marked point of the outer circle, in either layer: the marked points on its
circle of the result. -/
theorem layerMark_inl_inl (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q) (q₀ : Fin k) (τ : Bool) :
    D.layerMark O O' (Sum.inl (Sum.inl q₀), τ) =
      {m | ∃ q', m = Sum.inl q' ∧ (D.smoothing O).SameCircle (D.smoothing O') q₀ q'} := by
  ext m
  constructor
  · rintro (⟨q, q', rfl, hc, hs⟩ | ⟨y, rfl, hc, hcl⟩)
    · refine ⟨q', rfl, ?_⟩
      rcases eq_or_eq_through_of_curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive
        (z := Sum.inl (Sum.inl q₀)) (y := Sum.inl (Sum.inl q)) rfl rfl hc with h | h
      · obtain rfl : q = q₀ := Sum.inl_injective (Sum.inl_injective h)
        exact hs
      · rw [D.through_layerArc_inl_inl hO hO'] at h
        obtain rfl := Sum.inl_injective (Sum.inl_injective h)
        refine (Smoothing.sameCircle_equivalence _ _).trans ?_ hs
        cases τ
        · exact (D.smoothing O).sameCircle_pair (D.smoothing O') q₀
        · exact (D.smoothing O).sameCircle_pair' (D.smoothing O') q₀
    · exact absurd rfl (hcl (Sum.inl (Sum.inl q₀)) (Setoid.refl' _ _))
  · rintro ⟨q', rfl, hs⟩
    exact Or.inl ⟨q₀, q', rfl, Setoid.refl' _ _, hs⟩

/-- The marks of a point on a closed curve of a layer: the points of the curve. -/
theorem layerMark_of_closed (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) (τ : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0))
    (hcl : ∀ w, (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r z w →
      substSeam w ≠ w) :
    D.layerMark O O' (z, τ) = {m | ∃ y, m = Sum.inr (y, τ) ∧
      (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r z y} := by
  ext m
  constructor
  · rintro (⟨q, q', rfl, hc, hs⟩ | ⟨y, rfl, hc, -⟩)
    · exact absurd rfl (hcl _ hc)
    · exact ⟨y, rfl, hc⟩
  · rintro ⟨y, rfl, hc⟩
    exact Or.inr ⟨y, rfl, hc, hcl⟩

/-- A step through the layers does not change the marks. -/
theorem layerMark_eq_of_layerStep (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    {x y : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool}
    (h : LayerStep (D.layerArc O O') substSeam x y) :
    D.layerMark O O' x = D.layerMark O O' y := by
  obtain ⟨z, τ⟩ := x
  rcases h with rfl | rfl | ⟨hz, rfl⟩
  · exact D.layerMark_eq_of_layerCurve O O' τ
      ((curveSetoid_iff_eqvGen _ _ _ _).2 (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  · exact D.layerMark_eq_of_layerCurve O O' τ
      ((curveSetoid_iff_eqvGen _ _ _ _).2 (Relation.EqvGen.rel _ _ (Or.inr rfl)))
  · obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hz
    rw [D.layerMark_inl_inl hO hO', D.layerMark_inl_inl hO hO']

/-- Points joined by steps through the layers have the same marks. -/
theorem layerMark_eq_of_eqvGen (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    {x y : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool}
    (h : Relation.EqvGen (LayerStep (D.layerArc O O') substSeam) x y) :
    D.layerMark O O' x = D.layerMark O O' y := by
  induction h with
  | rel x y hxy => exact D.layerMark_eq_of_layerStep hO hO' hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y w _ _ ih ih' => exact ih.trans ih'

omit [Fintype ι] [DecidableEq ι] in
/-- Points on one curve of a layer are joined by steps through the layers. -/
theorem eqvGen_layerStep_of_layerCurve (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (τ : Bool) {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r z z') :
    Relation.EqvGen (LayerStep (D.layerArc O O') substSeam) (z, τ) (z', τ) := by
  rw [curveSetoid_iff_eqvGen] at h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y w _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

omit [Fintype ι] [DecidableEq ι] in
/-- At a marked point of the outer circle the two layers are joined. -/
theorem eqvGen_layerStep_inl_inl (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (q : Fin k) (τ τ' : Bool) :
    Relation.EqvGen (LayerStep (D.layerArc O O') substSeam)
      ((Sum.inl (Sum.inl q) : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)), τ)
      (Sum.inl (Sum.inl q), τ') := by
  by_cases h : τ' = τ
  · rw [h]
    exact Relation.EqvGen.refl _
  · have h' : τ' = !τ := by
      revert h
      cases τ <;> cases τ' <;> simp
    rw [h']
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Marked points of the outer circle on one circle of the result are joined by steps through
the layers. -/
theorem eqvGen_layerStep_of_sameCircle (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q) {q q' : Fin k}
    (h : (D.smoothing O).SameCircle (D.smoothing O') q q') (τ τ' : Bool) :
    Relation.EqvGen (LayerStep (D.layerArc O O') substSeam)
      ((Sum.inl (Sum.inl q) : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)), τ)
      (Sum.inl (Sum.inl q'), τ') := by
  have key : Relation.EqvGen (LayerStep (D.layerArc O O') substSeam)
      ((Sum.inl (Sum.inl q) : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)), false)
      (Sum.inl (Sum.inl q'), false) := by
    rw [Smoothing.sameCircle_iff_circleRel, InvolutionPair.circleRel_iff_eqvGen
      (D.smoothing O).pair_pair (D.smoothing O').pair_pair] at h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact D.eqvGen_layerStep_of_layerCurve O O' false
          (D.layerCurve_inl_inl_pair hO hO' false x)
      · exact Relation.EqvGen.trans _ _ _ (D.eqvGen_layerStep_inl_inl O O' x false true)
          (Relation.EqvGen.trans _ _ _ (D.eqvGen_layerStep_of_layerCurve O O' true
            (D.layerCurve_inl_inl_pair hO hO' true x))
            (D.eqvGen_layerStep_inl_inl O O' _ true false))
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y w _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  exact Relation.EqvGen.trans _ _ _ (D.eqvGen_layerStep_inl_inl O O' q τ false)
    (Relation.EqvGen.trans _ _ _ key (D.eqvGen_layerStep_inl_inl O O' q' false τ'))

/-- The side of type `τ` of the vertical line over a seam point. -/
def layerPoint (t : ArcEnd ι ks k → Bool) (τ : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) :=
  if seamType t z = τ then z else substSeam z

omit [Fintype ι] [DecidableEq ι] in
/-- Away from the outer circle, the side of type `τ` has type `τ`. -/
theorem seamType_layerPoint (t : ArcEnd ι ks k → Bool) (τ : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) (hz : substSeam z ≠ z) :
    seamType t (layerPoint t τ z) = τ := by
  unfold layerPoint
  split_ifs with h
  · exact h
  · rw [seamType_substSeam t z hz]
    revert h
    cases seamType t z <;> cases τ <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- The two sides of a vertical line lie on the same curve of every layer. -/
theorem layerCurve_layerPoint (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (t : ArcEnd ι ks k → Bool) (τ τ' : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (curveSetoid (D.layerArc_involutive O O' τ') substSeam_involutive).r z (layerPoint t τ z) := by
  unfold layerPoint
  split_ifs
  · exact Setoid.refl' _ _
  · exact (curveSetoid_iff_eqvGen _ _ _ _).2 (Relation.EqvGen.rel _ _ (Or.inr rfl))

/-- The two sides of a vertical line carry that line. -/
theorem seamVertex_layerPoint (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (t : ArcEnd ι ks k → Bool) (τ : Bool)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.seamVertex O O' (layerPoint t τ z) = D.seamVertex O O' z := by
  unfold layerPoint
  split_ifs
  · rfl
  · exact D.seamVertex_substSeam O O' z

/-- The place of the surface that stands for a closed curve of a layer. -/
def layerLoop (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    (τ : Bool) → ClosedCurve (D.layerArc_involutive O O' τ)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0)) → D.MapVertex O O'
  | false, γ => D.botLoop O O' (Sum.inr (Sum.inr γ))
  | true, γ => D.topLoop O O' (Sum.inr (Sum.inr γ))

/-- A closed curve of a layer lies on the component of the vertical lines over its points. -/
theorem mapGlue_layerLoop_seamVertex (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (τ : Bool) (γ : ClosedCurve (D.layerArc_involutive O O' τ)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0)))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) (hz : Quotient.mk _ z = γ.1) :
    (D.mapGlue C).r (D.layerLoop O O' τ γ) (D.seamVertex O O' z) := by
  cases τ
  · exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨γ, z, hz, rfl, rfl⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨γ, z, hz, rfl, rfl⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- Crossing a vertical line and then following the boundary of a piece, on the seam points. -/
theorem sideTurn_mul_sideSeam (D : ArcDiagram ι ks k) {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (O O' : ∀ i, Smoothing (ks i)) :
    D.sideTurn ht O O' * D.sideSeam O O' =
      Equiv.Perm.sumCongr (D.turnPerm ht O O' * (substSeam_involutive (ι := ι) (ks := ks)
        (k := k) (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)).toPerm) 1 := by
  unfold sideTurn sideSeam
  rw [Equiv.Perm.sumCongr_mul, one_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Two seam points lie on one cycle of the permutation that crosses a vertical line and then
follows the boundary of a piece exactly when they are joined by steps through the layers, each
point being placed in the layer of its type. -/
theorem sameCycle_sideTurn_mul_sideSeam_iff (D : ArcDiagram ι ks k) {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (O O' : ∀ i, Smoothing (ks i))
    (z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.sideTurn ht O O' * D.sideSeam O O').SameCycle (Sum.inl z) (Sum.inl z') ↔
      Relation.EqvGen (LayerStep (D.layerArc O O') substSeam) (z, seamType t z)
        (z', seamType t z') := by
  rw [sideTurn_mul_sideSeam, sameCycle_sumCongr_one_inl]
  exact sameCycle_altPerm_mul_iff (D.layerArc_involutive O O') substSeam_involutive
    (fun τ z => seamType_layerArc ht τ z) (seamType_substSeam t) z z'

/-- The boundary circles of the result inside a set `K` of places closed under gluing, counted
by the sides: the circles through marked points of the outer circle, the closed curves of the
bottom and of the top made of arcs of `D` and of the smoothings in the holes, and the loops. -/
theorem natCard_boundaryCycles {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (C : ∀ i, Cobordism (O i) (O' i)) (K : Finset (D.MapVertex O O'))
    (hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ K → v' ∈ K)
    (P : D.Side O O' → Prop) (hP : ∀ s, P s ↔ D.sideVertex O O' s ∈ K) :
    Nat.card (Quotient ((Equiv.Perm.SameCycle.setoid (D.sideTurn ht O O' *
        D.sideSeam O O')).comap (Subtype.val : {s // P s} → D.Side O O'))) =
      ((Finset.univ.filter fun q : Fin k => D.outPort O O' (Sum.inl q) ∈ K).image
          fun q => Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O') q)).card +
        ((Finset.univ.filter fun γ : D.SubstLoop fun i => (O i).toArcDiagram =>
            D.botLoop O O' (Sum.inr (Sum.inr γ)) ∈ K).card +
          (Finset.univ.filter fun γ : D.SubstLoop fun i => (O' i).toArcDiagram =>
            D.topLoop O O' (Sum.inr (Sum.inr γ)) ∈ K).card) +
        (Finset.univ.filter fun y : D.LoopSide O O' => D.sideVertex O O' (Sum.inr y) ∈ K).card := by
  classical
  have hch : ∀ F : {F // F ∈ (Finset.univ.filter fun q : Fin k =>
      D.outPort O O' (Sum.inl q) ∈ K).image
        fun q => Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O') q)},
      ∃ q, D.outPort O O' (Sum.inl q) ∈ K ∧
        Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O') q) = F.1 := by
    intro F
    obtain ⟨q, hq, hqF⟩ := Finset.mem_image.1 F.2
    exact ⟨q, (Finset.mem_filter.1 hq).2, hqF⟩
  -- the chosen point on a closed curve of a layer
  have hfix : ∀ (τ : Bool) (γ : ClosedCurve (D.layerArc_involutive O O' τ)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0))), substSeam (Quotient.out γ.1) ≠ Quotient.out γ.1 :=
    fun τ γ => γ.2 _ (Quotient.out_eq _)
  have hcl : ∀ (τ : Bool) (γ : ClosedCurve (D.layerArc_involutive O O' τ)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0))) (w : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)),
      (curveSetoid (D.layerArc_involutive O O' τ) substSeam_involutive).r
        (layerPoint t τ (Quotient.out γ.1)) w → substSeam w ≠ w := by
    intro τ γ w hw
    refine γ.2 w ?_
    rw [← Quotient.out_eq γ.1]
    exact Quotient.sound (Setoid.symm' _
      (Setoid.trans' _ (D.layerCurve_layerPoint O O' t τ τ _) hw))
  have hloop : ∀ (τ : Bool) (γ : {γ : ClosedCurve (D.layerArc_involutive O O' τ)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0)) // D.layerLoop O O' τ γ ∈ K}),
      D.sideVertex O O' (Sum.inl (layerPoint t τ (Quotient.out γ.1.1))) ∈ K := by
    intro τ γ
    change D.seamVertex O O' (layerPoint t τ (Quotient.out γ.1.1)) ∈ K
    rw [seamVertex_layerPoint]
    exact hK _ _ (D.mapGlue_layerLoop_seamVertex C τ γ.1 _ (Quotient.out_eq _)) γ.2
  have hmark : ∀ z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0),
      (D.sideTurn ht O O' * D.sideSeam O O').SameCycle (Sum.inl z) (Sum.inl z') →
      D.layerMark O O' (z, seamType t z) = D.layerMark O O' (z', seamType t z') :=
    fun z z' h => D.layerMark_eq_of_eqvGen hO hO'
      ((D.sameCycle_sideTurn_mul_sideSeam_iff ht O O' z z').1 h)
  have hSL : ∀ (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0))
      (y : D.LoopSide O O'),
      ¬ (D.sideTurn ht O O' * D.sideSeam O O').SameCycle (Sum.inl z) (Sum.inr y) := by
    intro z y h
    rw [sideTurn_mul_sideSeam] at h
    exact Sum.inl_ne_inr (eq_of_sameCycle_sumCongr_one_inr _ y _ h.symm)
  let _ : ∀ τ : Bool, Fintype {γ : ClosedCurve (D.layerArc_involutive O O' τ)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0)) // D.layerLoop O O' τ γ ∈ K} := fun τ => inferInstance
  rw [natCard_quotient_eq_of_reps _
    (fun q : ({F // F ∈ (Finset.univ.filter fun q : Fin k =>
        D.outPort O O' (Sum.inl q) ∈ K).image
          fun q => Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O') q)} ⊕
        Σ τ : Bool, {γ : ClosedCurve (D.layerArc_involutive O O' τ)
          (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
            (ls := fun _ i => i.elim0)) // D.layerLoop O O' τ γ ∈ K}) ⊕
        {y : D.LoopSide O O' // D.sideVertex O O' (Sum.inr y) ∈ K} =>
      (match q with
        | Sum.inl (Sum.inl F) => ⟨Sum.inl (Sum.inl (Sum.inl (hch F).choose)),
            (hP _).2 (hch F).choose_spec.1⟩
        | Sum.inl (Sum.inr y) => ⟨Sum.inl (layerPoint t y.1 (Quotient.out y.2.1.1)),
            (hP _).2 (hloop y.1 y.2)⟩
        | Sum.inr y => ⟨Sum.inr y.1, (hP _).2 y.2⟩ : {s // P s}))]
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
      Fintype.sum_bool, Fintype.card_coe, Fintype.card_subtype, Fintype.card_subtype,
      Fintype.card_subtype]
    change _ + (Finset.card (Finset.univ.filter fun γ : D.SubstLoop fun i =>
        (O' i).toArcDiagram => D.topLoop O O' (Sum.inr (Sum.inr γ)) ∈ K) +
      Finset.card (Finset.univ.filter fun γ : D.SubstLoop fun i => (O i).toArcDiagram =>
        D.botLoop O O' (Sum.inr (Sum.inr γ)) ∈ K)) + _ = _
    omega
  · intro q q' h
    have h1 : (D.sideTurn ht O O' * D.sideSeam O O').SameCycle _ _ := h
    rcases q with (F | ⟨τ, γ⟩) | y <;> rcases q' with (F' | ⟨τ', γ'⟩) | y'
    · have hm := hmark _ _ h1
      rw [D.layerMark_inl_inl hO hO', D.layerMark_inl_inl hO hO'] at hm
      have h2 : (Sum.inl (hch F').choose :
          Fin k ⊕ SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool) ∈
          {m | ∃ q', m = Sum.inl q' ∧ (D.smoothing O).SameCircle (D.smoothing O')
            (hch F').choose q'} :=
        ⟨_, rfl, (Smoothing.sameCircle_equivalence _ _).refl _⟩
      rw [← hm] at h2
      obtain ⟨q', e, hs⟩ := h2
      obtain rfl := Sum.inl_injective e
      have h3 := (filter_eq_filter_iff_of_equivalence
        (Smoothing.sameCircle_equivalence (D.smoothing O) (D.smoothing O'))).2 hs
      rw [(hch F).choose_spec.2, (hch F').choose_spec.2] at h3
      rw [Subtype.ext h3]
    · have hm := hmark _ _ h1
      rw [seamType_layerPoint t τ' _ (hfix τ' γ'.1), D.layerMark_inl_inl hO hO',
        D.layerMark_of_closed O O' τ' _ (hcl τ' γ'.1)] at hm
      have h2 : (Sum.inl (hch F).choose :
          Fin k ⊕ SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool) ∈
          {m | ∃ q', m = Sum.inl q' ∧ (D.smoothing O).SameCircle (D.smoothing O')
            (hch F).choose q'} :=
        ⟨_, rfl, (Smoothing.sameCircle_equivalence _ _).refl _⟩
      rw [hm] at h2
      obtain ⟨y, e, -⟩ := h2
      exact absurd e Sum.inl_ne_inr
    · exact absurd h1 (hSL _ _)
    · have hm := hmark _ _ h1
      rw [seamType_layerPoint t τ _ (hfix τ γ.1), D.layerMark_inl_inl hO hO',
        D.layerMark_of_closed O O' τ _ (hcl τ γ.1)] at hm
      have h2 : (Sum.inl (hch F').choose :
          Fin k ⊕ SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool) ∈
          {m | ∃ q', m = Sum.inl q' ∧ (D.smoothing O).SameCircle (D.smoothing O')
            (hch F').choose q'} :=
        ⟨_, rfl, (Smoothing.sameCircle_equivalence _ _).refl _⟩
      rw [← hm] at h2
      obtain ⟨y, e, -⟩ := h2
      exact absurd e Sum.inl_ne_inr
    · have hm := hmark _ _ h1
      rw [seamType_layerPoint t τ _ (hfix τ γ.1), seamType_layerPoint t τ' _ (hfix τ' γ'.1),
        D.layerMark_of_closed O O' τ _ (hcl τ γ.1),
        D.layerMark_of_closed O O' τ' _ (hcl τ' γ'.1)] at hm
      have h2 : (Sum.inr (layerPoint t τ' (Quotient.out γ'.1.1), τ') :
          Fin k ⊕ SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) × Bool) ∈
          {m | ∃ y, m = Sum.inr (y, τ') ∧
            (curveSetoid (D.layerArc_involutive O O' τ') substSeam_involutive).r
              (layerPoint t τ' (Quotient.out γ'.1.1)) y} :=
        ⟨_, rfl, Setoid.refl' _ _⟩
      rw [← hm] at h2
      obtain ⟨y, e, hc⟩ := h2
      have e' := Sum.inr_injective e
      obtain rfl : τ' = τ := (Prod.mk.inj e').2
      obtain rfl := (Prod.mk.inj e').1
      have h3 : γ.1.1 = γ'.1.1 := by
        rw [← Quotient.out_eq γ.1.1, ← Quotient.out_eq γ'.1.1]
        exact Quotient.sound (Setoid.trans' _ (D.layerCurve_layerPoint O O' t τ' τ' _)
          (Setoid.trans' _ hc (Setoid.symm' _ (D.layerCurve_layerPoint O O' t τ' τ' _))))
      rw [Subtype.ext (Subtype.ext h3)]
    · exact absurd h1 (hSL _ _)
    · exact absurd h1.symm (hSL _ _)
    · exact absurd h1.symm (hSL _ _)
    · rw [sideTurn_mul_sideSeam] at h1
      have h2 := eq_of_sameCycle_sumCongr_one_inr _ _ _ h1
      rw [Subtype.ext (Sum.inr_injective h2)]
  · rintro ⟨s, hs⟩
    have hs' := (hP _).1 hs
    rcases s with z | y
    · by_cases hc : ∀ w, Quotient.mk (curveSetoid (D.layerArc_involutive O O' (seamType t z))
          substSeam_involutive) w = Quotient.mk _ z → substSeam w ≠ w
      · have hmem : D.layerLoop O O' (seamType t z) ⟨Quotient.mk _ z, hc⟩ ∈ K :=
          hK _ _ ((D.mapGlue C).symm
            (D.mapGlue_layerLoop_seamVertex C (seamType t z) ⟨Quotient.mk _ z, hc⟩ z rfl)) hs'
        refine ⟨Sum.inl (Sum.inr ⟨seamType t z, ⟨⟨Quotient.mk _ z, hc⟩, hmem⟩⟩), ?_⟩
        refine (D.sameCycle_sideTurn_mul_sideSeam_iff ht O O' _ _).2 ?_
        rw [seamType_layerPoint t _ _ (hfix _ ⟨Quotient.mk _ z, hc⟩)]
        refine D.eqvGen_layerStep_of_layerCurve O O' _ ?_
        exact Setoid.trans' _ (Setoid.symm' _ (Quotient.mk_out z))
          (D.layerCurve_layerPoint O O' t _ _ _)
      · obtain ⟨w, hw⟩ := not_forall.1 hc
        obtain ⟨hw, hfixw⟩ := Classical.not_imp.1 hw
        obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq (not_not.1 hfixw)
        have hzq : (curveSetoid (D.layerArc_involutive O O' (seamType t z))
            substSeam_involutive).r z (Sum.inl (Sum.inl q)) :=
          Setoid.symm' _ (Quotient.exact hw)
        have hq : D.outPort O O' (Sum.inl q) ∈ K :=
          hK _ _ (D.mapGlue_seamVertex_of_layerCurve C _ hzq) hs'
        have hmem : Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O') q) ∈
            (Finset.univ.filter fun q : Fin k => D.outPort O O' (Sum.inl q) ∈ K).image
              fun q => Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O') q) :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
        refine ⟨Sum.inl (Sum.inl ⟨_, hmem⟩), ?_⟩
        refine (D.sameCycle_sideTurn_mul_sideSeam_iff ht O O' _ _).2 ?_
        refine Relation.EqvGen.trans _ _ _ (D.eqvGen_layerStep_of_layerCurve O O' _ hzq) ?_
        refine D.eqvGen_layerStep_of_sameCircle hO hO' ?_ _ _
        exact (filter_eq_filter_iff_of_equivalence (Smoothing.sameCircle_equivalence _ _)).1
          (hch ⟨_, hmem⟩).choose_spec.2.symm
    · exact ⟨Sum.inr ⟨y, hs'⟩, Equiv.Perm.SameCycle.refl _ _⟩

/-! ### The genus of a component -/

/-- A place lies on the component through `u` exactly when it is glued to `u`. -/
theorem mem_mapCls (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    {u v : D.MapVertex O O'} : v ∈ D.mapCls C u ↔ (D.mapGlue C).r u v := by
  simp only [mapCls, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The genus formula for a component of a planar composition.**  On the component `K` through
a place `u`: twice a natural number `G`, plus the circles of the result through marked points of
the outer circle, plus the closed curves of its bottom and top made of arcs of `D` and of the
smoothings in the holes, plus twice the number of pieces (components of the cobordisms in the
holes, curtains, cylinders over closed arcs), is the number of marked points of the holes, plus
the number of arcs of `D`, plus the circles of the cobordisms in the holes through marked points,
plus `2`. -/
theorem exists_genus_mapCls {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (C : ∀ i, Cobordism (O i) (O' i)) (u : D.MapVertex O O') :
    ∃ G : ℕ, 2 * G +
        ((Finset.univ.filter fun q : Fin k => D.outPort O O' (Sum.inl q) ∈ D.mapCls C u).image
          fun q => Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O') q)).card +
        ((Finset.univ.filter fun γ : D.SubstLoop fun i => (O i).toArcDiagram =>
            D.botLoop O O' (Sum.inr (Sum.inr γ)) ∈ D.mapCls C u).card +
          (Finset.univ.filter fun γ : D.SubstLoop fun i => (O' i).toArcDiagram =>
            D.topLoop O O' (Sum.inr (Sum.inr γ)) ∈ D.mapCls C u).card) +
        2 * (∑ i, ((Finset.univ.filter fun p =>
            D.holePort O O' i p ∈ D.mapCls C u).image (C i).cls).card +
          ((Finset.univ.filter fun x : ArcEnd ι ks k =>
              t x = true ∧ D.endVertex O O' x ∈ D.mapCls C u).card +
            (Finset.univ.filter fun l : Fin D.loops =>
              D.botLoop O O' (Sum.inl l) ∈ D.mapCls C u).card)) =
      ∑ i, (Finset.univ.filter fun p : Fin (ks i) =>
          D.holePort O O' i (Sum.inl p) ∈ D.mapCls C u).card +
        (Finset.univ.filter fun x : ArcEnd ι ks k =>
          t x = true ∧ D.endVertex O O' x ∈ D.mapCls C u).card +
        ∑ i, ((Finset.univ.filter fun p : Fin (ks i) =>
          D.holePort O O' i (Sum.inl p) ∈ D.mapCls C u).image
            fun p => Finset.univ.filter ((O i).SameCircle (O' i) p)).card + 2 := by
  have hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ D.mapCls C u → v' ∈ D.mapCls C u :=
    fun v v' h hv => (D.mem_mapCls C).2 ((D.mapGlue C).trans ((D.mem_mapCls C).1 hv) h)
  have hP : ∀ s, (D.pieceSetoid t C ⊔ Equiv.Perm.SameCycle.setoid (D.sideSeam O O'))
      (D.vertexSide O O' u) s ↔ D.sideVertex O O' s ∈ D.mapCls C u := fun s =>
    (sideGlue_iff ht hO hO' C (D.vertexSide O O' u) s).trans
      ⟨fun h => (D.mem_mapCls C).2
          ((D.mapGlue C).trans (D.mapGlue_sideVertex_vertexSide C u) h),
        fun h => (D.mapGlue C).trans ((D.mapGlue C).symm (D.mapGlue_sideVertex_vertexSide C u))
          ((D.mem_mapCls C).1 h)⟩
  obtain ⟨G, hG⟩ := Equiv.Perm.exists_gluing_genus (D.sideTurn ht O O') (D.sideSeam O O')
    (D.pieceSetoid t C) (pieceSetoid_sideTurn ht C) (D.vertexSide O O' u)
  rw [natCard_seamCycles D _ _ hP, natCard_boundaryCycles ht hO hO' C _ hK _ hP,
    natCard_pieces ht C _ hK _ hP, natCard_sides D _ _ hP, natCard_turnCycles ht C _ hK _ hP]
    at hG
  exact ⟨G, by omega⟩

/-- The loops of the bottom of the result inside a set `K` of places closed under gluing: the
closed arcs of `D` whose cylinder lies in `K`, the loops of the bottoms of the cobordisms in the
holes, and the closed curves made of arcs of `D` and of the bottom smoothings. -/
theorem card_filter_botLoop (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O'))
    (hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ K → v' ∈ K) :
    (Finset.univ.filter fun l : D.SmoothingLoop O => D.botLoop O O' l ∈ K).card =
      (Finset.univ.filter fun l : Fin D.loops => D.botLoop O O' (Sum.inl l) ∈ K).card +
        (∑ i, (Finset.univ.filter fun l : (O i).Loop =>
            D.holePort O O' i (Sum.inr (Sum.inl l)) ∈ K).card +
          (Finset.univ.filter fun γ : D.SubstLoop fun i => (O i).toArcDiagram =>
            D.botLoop O O' (Sum.inr (Sum.inr γ)) ∈ K).card) := by
  rw [card_filter_sum, card_filter_sum, card_filter_sigma]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.filter_congr fun l _ => ⟨hK _ _ ?_, hK _ _ ((D.mapGlue C).symm ?_)⟩ <;>
    exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩)

/-- The loops of the top of the result inside a set `K` of places closed under gluing: the closed
arcs of `D` whose cylinder lies in `K`, the loops of the tops of the cobordisms in the holes, and
the closed curves made of arcs of `D` and of the top smoothings. -/
theorem card_filter_topLoop (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O'))
    (hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ K → v' ∈ K) :
    (Finset.univ.filter fun l : D.SmoothingLoop O' => D.topLoop O O' l ∈ K).card =
      (Finset.univ.filter fun l : Fin D.loops => D.botLoop O O' (Sum.inl l) ∈ K).card +
        (∑ i, (Finset.univ.filter fun l : (O' i).Loop =>
            D.holePort O O' i (Sum.inr (Sum.inr l)) ∈ K).card +
          (Finset.univ.filter fun γ : D.SubstLoop fun i => (O' i).toArcDiagram =>
            D.topLoop O O' (Sum.inr (Sum.inr γ)) ∈ K).card) := by
  rw [card_filter_sum, card_filter_sum, card_filter_sigma]
  congr 2
  · refine Finset.filter_congr fun l _ => ⟨hK _ _ ((D.mapGlue C).symm ?_), hK _ _ ?_⟩ <;>
      exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inl ⟨l, rfl, rfl⟩)
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.filter_congr fun l _ => ⟨hK _ _ ?_, hK _ _ ((D.mapGlue C).symm ?_)⟩ <;>
      exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨i, l, rfl, rfl⟩)

/-- The marked points of `D` with their vertical line in a set `K` of places closed under
gluing are twice the arcs of `D` with their curtain in `K`. -/
theorem card_filter_endVertex {D : ArcDiagram ι ks k} {t : ArcEnd ι ks k → Bool}
    (ht : D.IsCheckerboard t) (C : ∀ i, Cobordism (O i) (O' i)) (K : Finset (D.MapVertex O O'))
    (hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ K → v' ∈ K) :
    (Finset.univ.filter fun q : Fin k => D.outPort O O' (Sum.inl q) ∈ K).card +
        ∑ i, (Finset.univ.filter fun p : Fin (ks i) =>
          D.holePort O O' i (Sum.inl p) ∈ K).card =
      2 * (Finset.univ.filter fun x : ArcEnd ι ks k =>
        t x = true ∧ D.endVertex O O' x ∈ K).card := by
  have h0 : (Finset.univ.filter fun x : ArcEnd ι ks k => D.endVertex O O' x ∈ K).card =
      (Finset.univ.filter fun q : Fin k => D.outPort O O' (Sum.inl q) ∈ K).card +
        ∑ i, (Finset.univ.filter fun p : Fin (ks i) =>
          D.holePort O O' i (Sum.inl p) ∈ K).card := by
    rw [card_filter_sum, card_filter_sigma]
    rfl
  have hP : ∀ x, D.endVertex O O' x ∈ K → D.endVertex O O' (D.pair x) ∈ K := fun x =>
    hK _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩)))
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun x : ArcEnd ι ks k => D.endVertex O O' x ∈ K)
    (fun x => t x = true)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have h2 : (Finset.univ.filter fun x : ArcEnd ι ks k =>
      D.endVertex O O' x ∈ K ∧ ¬ t x = true).card =
      (Finset.univ.filter fun x : ArcEnd ι ks k => D.endVertex O O' x ∈ K ∧ t x = true).card := by
    refine Finset.card_nbij' D.pair D.pair ?_ ?_ (fun x _ => D.pair_pair x)
      (fun x _ => D.pair_pair x)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hP x hx.1, by rw [ht.1]; simpa using hx.2⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hP x hx.1, by rw [ht.1]; simp [hx.2]⟩
  have h3 : (Finset.univ.filter fun x : ArcEnd ι ks k =>
      t x = true ∧ D.endVertex O O' x ∈ K).card =
      (Finset.univ.filter fun x : ArcEnd ι ks k => D.endVertex O O' x ∈ K ∧ t x = true).card :=
    congrArg Finset.card (Finset.filter_congr fun x _ => and_comm)
  omega

/-- The marked points of the holes with their vertical line in a set `K` of places closed under
gluing are twice those of even index. -/
theorem sum_card_filter_holePort (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O'))
    (hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ K → v' ∈ K) :
    ∑ i, (Finset.univ.filter fun p : Fin (ks i) => D.holePort O O' i (Sum.inl p) ∈ K).card =
      2 * ∑ i, (Finset.univ.filter fun p : Fin (ks i) =>
        Even (p : ℕ) ∧ D.holePort O O' i (Sum.inl p) ∈ K).card := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(O i).card_filter_eq_two_mul (fun p => D.holePort O O' i (Sum.inl p) ∈ K)
    (fun p => hK _ _ (Relation.EqvGen.rel _ _
      (Or.inl ⟨i, Sum.inl p, Sum.inl ((O i).pair p), rfl, rfl, (C i).rel_pair p⟩)))]
  simp only [and_comm]

/-- **The genus of a component of a planar composition is a natural number.**  Let `D` carry a
checkerboard typing, and let the arcs of the bottom and of the top of the result be the composed
curves.  For the component `K` through a place `u` of the surface obtained by placing the
cobordisms `C i` into the holes of `D`, the number `2 - (boundary circles of K) - (half the number
of boundary points of K) - (sum of the weights of the pieces of K)` is even and non-negative: it
is twice the genus that `mapGenus` attaches to `K`. -/
theorem two_mul_mapGenus (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (ht : D.IsCheckerboard t) (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (C : ∀ i, Cobordism (O i) (O' i)) (u : D.MapVertex O O') :
    (2 * D.mapGenus C (D.mapCls C u) : ℤ) =
      2 - circleCount (D.smoothing O) (D.smoothing O')
          (Finset.univ.filter fun x => D.outPort O O' x ∈ D.mapCls C u)
        - (pointCount (Finset.univ.filter fun x => D.outPort O O' x ∈ D.mapCls C u) / 2 : ℕ)
        - D.mapWeight C (D.mapCls C u) := by
  suffices h : ∃ m : ℕ, (2 - (circleCount (D.smoothing O) (D.smoothing O')
      (Finset.univ.filter fun x => D.outPort O O' x ∈ D.mapCls C u) : ℤ)
        - (pointCount (Finset.univ.filter fun x => D.outPort O O' x ∈ D.mapCls C u) / 2 : ℕ)
        - D.mapWeight C (D.mapCls C u)) = 2 * (m : ℤ) by
    obtain ⟨m, hm⟩ := h
    unfold mapGenus mapEuler
    omega
  obtain ⟨G, hG⟩ := exists_genus_mapCls ht hO hO' C u
  have hK : ∀ v v', (D.mapGlue C).r v v' → v ∈ D.mapCls C u → v' ∈ D.mapCls C u :=
    fun v v' h hv => (D.mem_mapCls C).2 ((D.mapGlue C).trans ((D.mem_mapCls C).1 hv) h)
  have hW : ∀ i, ∑ r ∈ (Finset.univ.filter fun p => D.holePort O O' i p ∈ D.mapCls C u).image
      (C i).cls, partWeight (O i) (O' i) (r.sup (C i).genus) r = _ := fun i =>
    (C i).sum_partWeight (Finset.univ.filter fun p => D.holePort O O' i p ∈ D.mapCls C u)
      (fun x hx y hxy => by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hK _ _ (Relation.EqvGen.rel _ _
          (Or.inl ⟨i, x, y, rfl, rfl, hxy⟩)) hx.2⟩)
  have hA := card_filter_endVertex ht C _ hK
  have hE := D.sum_card_filter_holePort C _ hK
  have hLb := D.card_filter_botLoop C _ hK
  have hLt := D.card_filter_topLoop C _ hK
  have hLL : ∑ i, (Finset.univ.filter fun l : (O i).Loop ⊕ (O' i).Loop =>
      D.holePort O O' i (Sum.inr l) ∈ D.mapCls C u).card =
      ∑ i, (Finset.univ.filter fun l : (O i).Loop =>
          D.holePort O O' i (Sum.inr (Sum.inl l)) ∈ D.mapCls C u).card +
        ∑ i, (Finset.univ.filter fun l : (O' i).Loop =>
          D.holePort O O' i (Sum.inr (Sum.inr l)) ∈ D.mapCls C u).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => card_filter_sum _
  have hLout : (Finset.univ.filter fun l : (D.smoothing O).Loop ⊕ (D.smoothing O').Loop =>
      D.outPort O O' (Sum.inr l) ∈ D.mapCls C u).card =
      (Finset.univ.filter fun l : D.SmoothingLoop O => D.botLoop O O' l ∈ D.mapCls C u).card +
        (Finset.univ.filter fun l : D.SmoothingLoop O' =>
          D.topLoop O O' l ∈ D.mapCls C u).card :=
    card_filter_sum _
  unfold circleCount pointCount mapWeight
  rw [Finset.sum_congr rfl fun i _ => hW i]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Nat.cast_sum]
  rw [hLout, hLb, hLt, hLL]
  refine ⟨G + ∑ i, ∑ r ∈ (Finset.univ.filter fun p =>
    D.holePort O O' i p ∈ D.mapCls C u).image (C i).cls, r.sup (C i).genus, ?_⟩
  omega

/-- The ports of the planar composition on the component through `x`: those whose place lies on
the component of the surface through `x`. -/
theorem cls_map (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (x : Port (D.smoothing O) (D.smoothing O')) :
    (D.map C).cls x =
      Finset.univ.filter fun y => D.outPort O O' y ∈ D.mapCls C (D.outPort O O' x) := by
  ext y
  simp only [Cobordism.cls, Finset.mem_filter, Finset.mem_univ, true_and, mem_mapCls]
  exact Iff.rfl

/-- **The weight is additive under planar composition**: the weight of a component of the planar
composition is the sum of the weights of the components of the cobordisms in the holes that it is
made of. -/
theorem weight_map (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (ht : D.IsCheckerboard t) (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (C : ∀ i, Cobordism (O i) (O' i)) (x : Port (D.smoothing O) (D.smoothing O')) :
    (D.map C).weight x = D.mapWeight C (D.mapCls C (D.outPort O O' x)) := by
  have h := D.two_mul_mapGenus t ht hO hO' C (D.outPort O O' x)
  unfold Cobordism.weight partWeight
  rw [cls_map]
  change (2 : ℤ) - 2 * ((D.mapGenus C (D.mapCls C (D.outPort O O' x)) : ℕ) : ℤ)
      - circleCount (D.smoothing O) (D.smoothing O')
          (Finset.univ.filter fun y => D.outPort O O' y ∈ D.mapCls C (D.outPort O O' x))
      - (pointCount (Finset.univ.filter fun y =>
          D.outPort O O' y ∈ D.mapCls C (D.outPort O O' x)) / 2 : ℕ) = _
  omega

/-- **Checkerboard typing of a planar arc diagram.** A planar code with an even number of marked
points on every hole has a checkerboard typing which, moreover, alternates around the outer
circle. -/
theorem IsDrawable.exists_isCheckerboard_outer {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    {k : ℕ} {D : ArcDiagram ι ks k} (h : D.IsDrawable) (hks : ∀ i, Even (ks i)) :
    ∃ t : ArcEnd ι ks k → Bool, D.IsCheckerboard t ∧
      ∀ p q : Fin k, t (Sum.inl p) = t (Sum.inl q) ↔ (Even (p : ℕ) ↔ Even (q : ℕ)) := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard hks
  refine ⟨χ, ⟨h1, fun i p q => ?_⟩, fun p q => ?_⟩
  · exact eq_iff_even_of_finRotate (fun p => χ (Sum.inr ⟨i, p⟩)) (fun p => h2 (Sum.inr ⟨i, p⟩)) p q
  · refine eq_iff_even_of_finRotate (fun p => χ (Sum.inl p)) (fun p => ?_) p q
    have h3 := h2 (Sum.inl (finRotate k p))
    have h4 : rotPerm ι ks k (Sum.inl (finRotate k p)) = Sum.inl p :=
      congrArg Sum.inl ((finRotate k).symm_apply_apply p)
    rw [h4] at h3
    rw [h3, Bool.not_not]

/-- **Checkerboard typing of a planar arc diagram.** A planar code with an even number of marked
points on every hole has a checkerboard typing: a two-colouring of its marked points that changes
along every arc and alternates around every hole. -/
theorem IsDrawable.exists_isCheckerboard {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    {k : ℕ} {D : ArcDiagram ι ks k} (h : D.IsDrawable) (hks : ∀ i, Even (ks i)) :
    ∃ t : ArcEnd ι ks k → Bool, D.IsCheckerboard t := by
  obtain ⟨t, ht, _⟩ := h.exists_isCheckerboard_outer hks
  exact ⟨t, ht⟩

end ArcDiagram

end BarNatan
