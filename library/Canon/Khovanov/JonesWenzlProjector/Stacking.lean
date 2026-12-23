/-
Temperley–Lieb diagrams as smoothings, and the stacking of tangles as a planar composition.
-/
import Canon.BarNatan.BoundedAboveOperation
import Canon.BarNatan.DottedOperation
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.PlanarEuler
import Canon.Lemmas.TemperleyLieb.CapAt

/-!
# Stacking crossingless tangles

A crossingless `(m, n)`-tangle in a square, with `m` points on the bottom edge and `n` on the top
edge, is a smoothing with `m + n` boundary points: the points are numbered counterclockwise from
the bottom left corner, the bottom ones from left to right and then the top ones from right to
left.  Placing one tangle on top of another is the operation of a planar arc diagram with two
holes, and so acts on dotted cobordisms and on degree shifts as every planar composition does.

## Main definitions

* `BarNatan.Smoothing.ofDiagram`, `BarNatan.Smoothing.toDiagram`: a Temperley–Lieb diagram as a
  smoothing without loops, and the diagram left when the loops of a smoothing are removed.
* `BarNatan.ShiftedDotted.shift`: the shift `m` of `O{m}`.
* `BarNatan.stackArcs a b c`: the arc diagram that puts a `(b, c)`-tangle, in the hole `0`, on
  top of an `(a, b)`-tangle, in the hole `1`.
* `BarNatan.stackOp R a b c`: stacking of shifted smoothings and of dotted cobordisms of degree
  `0`, as a functor of the two factors.
* `BarNatan.stackComplex`: the tensor product of two complexes bounded above, by stacking.
* `BarNatan.diagramComplex`: a smoothing as a complex in degree `0`.
-/

open CategoryTheory

namespace BarNatan

open TemperleyLiebB (boundaryPos)

variable {m n : ℕ}

/-- The points of the two horizontal edges of a square numbered counterclockwise from the bottom
left corner: first the bottom points from left to right, then the top points from right to
left. -/
def boundaryEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

/-- The numbering of the points of the edges is the position along the boundary by which
Temperley–Lieb diagrams are crossingless. -/
theorem val_boundaryEquiv (x : Fin m ⊕ Fin n) : (boundaryEquiv m n x : ℕ) = boundaryPos x := by
  rcases x with i | j
  · rfl
  · simp [boundaryEquiv, boundaryPos, Fin.val_rev]
    omega

/-- The positions along the boundary recover the numbering. -/
theorem boundaryPos_symm (q : Fin (m + n)) : boundaryPos ((boundaryEquiv m n).symm q) = (q : ℕ) := by
  rw [← val_boundaryEquiv, Equiv.apply_symm_apply]

/-- The smoothing with `m + n` boundary points drawn by a Temperley–Lieb diagram with `m` bottom
and `n` top points: the same arcs, and no loop. -/
def Smoothing.ofDiagram (D : TemperleyLiebB.Diagram m n) : Smoothing (m + n) where
  pair q := boundaryEquiv m n (D.1 ((boundaryEquiv m n).symm q))
  pair_pair q := by simp [D.2.1]
  pair_ne q h := D.2.2.1 ((boundaryEquiv m n).symm q)
    ((boundaryEquiv m n).injective (h.trans ((boundaryEquiv m n).apply_symm_apply q).symm))
  noncrossing i j hij hj := by
    have key := D.2.2.2 ((boundaryEquiv m n).symm i) ((boundaryEquiv m n).symm j)
    rw [boundaryPos_symm, boundaryPos_symm, ← val_boundaryEquiv (D.1 _),
      ← val_boundaryEquiv (D.1 _)] at key
    rcases lt_trichotomy
        (boundaryEquiv m n (D.1 ((boundaryEquiv m n).symm j)))
        (boundaryEquiv m n (D.1 ((boundaryEquiv m n).symm i))) with h | h | h
    · exact h
    · have h2 := congrArg D.1 ((boundaryEquiv m n).injective h)
      rw [D.2.1, D.2.1] at h2
      exact absurd ((boundaryEquiv m n).symm.injective h2) hij.ne'
    · exact (key hij hj h).elim
  Loop := Fin 0

/-- The Temperley–Lieb diagram `D°` left when the loops of a smoothing `D` are removed. -/
def Smoothing.toDiagram (O : Smoothing (m + n)) : TemperleyLiebB.Diagram m n :=
  ⟨fun x => (boundaryEquiv m n).symm (O.pair (boundaryEquiv m n x)),
    fun x => by simp [O.pair_pair],
    fun x h => O.pair_ne (boundaryEquiv m n x) (((boundaryEquiv m n).symm_apply_eq).1 h),
    fun x y h1 h2 h3 => by
      simp only [boundaryPos_symm, ← val_boundaryEquiv x, ← val_boundaryEquiv y] at h1 h2 h3
      exact absurd (O.noncrossing _ _ h1 h2) (not_lt.2 h3.le)⟩

/-- The number of loops of a smoothing. -/
def Smoothing.loopCount {k : ℕ} (O : Smoothing k) : ℕ := Fintype.card O.Loop

variable {R : Type} [CommRing R]

/-- The smoothing of a shifted smoothing. -/
def ShiftedDotted.smoothing {k : ℕ} (X : ShiftedDotted R k) : Smoothing k :=
  Cob3Dotl.smoothing R X.obj.obj

/-- The **degree shift** `m` of a shifted smoothing `O{m}`, its quantum shift.

See more: bar-natan-tangles-cobordisms p.47 -/
def ShiftedDotted.shift {k : ℕ} (X : ShiftedDotted R k) : ℤ := X.obj.shift

section Arcs

variable (a b c : ℕ)

/-- The numbers of points on the two holes of `stackArcs a b c`: `b + c` on the upper hole `0`,
`a + b` on the lower hole `1`. -/
abbrev stackSizes : Fin 2 → ℕ := ![b + c, a + b]

/-- The partner of a marked point in `stackArcs a b c`: the bottom points of the outer square go
to those of the lower hole, the top points of the lower hole to the bottom points of the upper
hole, and the top points of the upper hole to those of the outer square. -/
def stackPair : ArcEnd (Fin 2) (stackSizes a b c) (a + c) → ArcEnd (Fin 2) (stackSizes a b c) (a + c)
  | Sum.inl q =>
    if h : (q : ℕ) < a then
      Sum.inr ⟨1, ⟨q, show (q : ℕ) < a + b by omega⟩⟩
    else Sum.inr ⟨0, ⟨b + (q - a), show b + ((q : ℕ) - a) < b + c by omega⟩⟩
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    if h : (p : ℕ) < b then
      Sum.inr ⟨1, ⟨a + (b - 1 - p), show a + (b - 1 - (p : ℕ)) < a + b by omega⟩⟩
    else Sum.inl ⟨a + (p - b), by have : (p : ℕ) < b + c := p.isLt; omega⟩
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    if h : (p : ℕ) < a then Sum.inl ⟨p, by omega⟩
    else Sum.inr ⟨0, ⟨a + b - 1 - p, show a + b - 1 - (p : ℕ) < b + c by
      have : (p : ℕ) < a + b := p.isLt; omega⟩⟩

/-- A marked point of `stackArcs a b c` as the number of its circle and its number there. -/
def stackKey : ArcEnd (Fin 2) (stackSizes a b c) (a + c) → ℕ × ℕ
  | Sum.inl q => (0, q)
  | Sum.inr ⟨i, p⟩ => (i + 1, p)

theorem stackKey_injective : Function.Injective (stackKey a b c) := by
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) h <;> simp only [stackKey, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext h.2)
  · omega
  · omega
  · obtain rfl : i = i' := Fin.ext (by omega)
    exact congrArg _ (congrArg (Sigma.mk i) (Fin.ext h.2))

theorem stackKey_stackPair (x : ArcEnd (Fin 2) (stackSizes a b c) (a + c)) :
    stackKey a b c (stackPair a b c x) =
      if (stackKey a b c x).1 = 0 then
        if (stackKey a b c x).2 < a then (2, (stackKey a b c x).2)
        else (1, b + ((stackKey a b c x).2 - a))
      else if (stackKey a b c x).1 = 1 then
        if (stackKey a b c x).2 < b then (2, a + (b - 1 - (stackKey a b c x).2))
        else (0, a + ((stackKey a b c x).2 - b))
      else if (stackKey a b c x).2 < a then (0, (stackKey a b c x).2)
        else (1, a + b - 1 - (stackKey a b c x).2) := by
  rcases x with q | ⟨i, p⟩
  · simp only [stackPair, stackKey]
    split_ifs <;> simp_all
  · fin_cases i <;> simp only [stackPair, stackKey] <;> split_ifs <;> simp_all

theorem stackKey_bounds (x : ArcEnd (Fin 2) (stackSizes a b c) (a + c)) :
    (stackKey a b c x).1 = 0 ∧ (stackKey a b c x).2 < a + c ∨
      (stackKey a b c x).1 = 1 ∧ (stackKey a b c x).2 < b + c ∨
        (stackKey a b c x).1 = 2 ∧ (stackKey a b c x).2 < a + b := by
  rcases x with q | ⟨i, p⟩
  · exact Or.inl ⟨rfl, q.isLt⟩
  · fin_cases i
    · exact Or.inr (Or.inl ⟨rfl, p.isLt⟩)
    · exact Or.inr (Or.inr ⟨rfl, p.isLt⟩)

/-- The **stacking diagram**: the arc diagram in a square with two holes which puts a
`(b, c)`-tangle, in the hole `0`, on top of an `(a, b)`-tangle, in the hole `1`, giving an
`(a, c)`-tangle.  All three squares have their points numbered counterclockwise from the bottom
left corner, and the diagram has no closed arc. -/
def stackArcs : ArcDiagram (Fin 2) (stackSizes a b c) (a + c) where
  pair := stackPair a b c
  pair_pair x := by
    refine stackKey_injective a b c ?_
    rw [stackKey_stackPair, stackKey_stackPair]
    generalize stackKey a b c x = y, stackKey_bounds a b c x = hy
    obtain ⟨i, p⟩ := y
    rcases hy with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩ <;> simp only at h hp <;> subst h <;>
      simp only [show ((1 : ℕ) = 0) = False by simp, show ((2 : ℕ) = 0) = False by simp,
        show ((2 : ℕ) = 1) = False by simp, if_true, if_false] <;>
      split_ifs <;> simp_all <;> omega
  pair_ne x h := by
    have h1 := congrArg (fun y => (stackKey a b c y).1) h
    simp only [stackKey_stackPair] at h1
    rcases stackKey_bounds a b c x with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;>
      rw [h0] at h1 <;> simp at h1 <;> split_ifs at h1 <;> simp at h1
  loops := 0

/-- The stacking diagram can be drawn in the square: an integer flow along its arcs with no
sources on the three circles is the difference of a potential on its regions, given by the partial
sums of the flow along each circle. -/
theorem isDrawable_stackArcs : (stackArcs a b c).IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz hout hin => ?_
  -- the flow as a function of the circle and of the number of the point on it
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ × ℕ → ℚ, ∀ x, Z (stackKey a b c x) = z x :=
    ⟨Function.extend (stackKey a b c) (fun x => (z x : ℚ)) 0, fun x =>
      (stackKey_injective a b c).extend_apply _ _ x⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℚ, ∀ i p, F i p = ∑ l ∈ Finset.range p, Z (i, l) :=
    ⟨_, fun _ _ => rfl⟩
  have F0 (i : ℕ) : F i 0 = 0 := by rw [hF]; simp
  have Fs (i p : ℕ) : F i (p + 1) = F i p + Z (i, p) := by
    rw [hF, hF, Finset.sum_range_succ]
  have tO : F 0 (a + c) = 0 := by
    rw [hF, Finset.sum_range]
    exact (Finset.sum_congr rfl fun q _ => hZ (Sum.inl q)).trans
      (((Int.cast_sum _ _).symm.trans (congrArg _ hout)).trans Int.cast_zero)
  have tX : F 1 (b + c) = 0 := by
    rw [hF, Finset.sum_range]
    exact (Finset.sum_congr rfl fun p _ => hZ (Sum.inr ⟨0, p⟩)).trans
      (((Int.cast_sum _ _).symm.trans (congrArg _ (hin 0))).trans Int.cast_zero)
  have tY : F 2 (a + b) = 0 := by
    rw [hF, Finset.sum_range]
    exact (Finset.sum_congr rfl fun p _ => hZ (Sum.inr ⟨1, p⟩)).trans
      (((Int.cast_sum _ _).symm.trans (congrArg _ (hin 1))).trans Int.cast_zero)
  -- the values of the flow at the two ends of an arc of each kind
  have hA (q : ℕ) (h : q < a) : Z (2, q) = -Z (0, q) := by
    have h1 := hZ (stackPair a b c (Sum.inl ⟨q, by omega⟩))
    rw [stackKey_stackPair, show ((z (stackPair a b c (Sum.inl ⟨q, by omega⟩)) : ℤ) : ℚ) =
      -Z (0, q) by rw [show z (stackPair a b c _) = _ from hz _, Int.cast_neg, ← hZ]; rfl] at h1
    simpa [stackKey, h] using h1
  have hB (q : ℕ) (h : q < b) : Z (2, a + (b - 1 - q)) = -Z (1, q) := by
    have h1 := hZ (stackPair a b c (Sum.inr ⟨0, ⟨q, show q < b + c by omega⟩⟩))
    rw [stackKey_stackPair, show ((z (stackPair a b c
      (Sum.inr ⟨0, ⟨q, show q < b + c by omega⟩⟩)) : ℤ) : ℚ) = -Z (1, q) by
        rw [show z (stackPair a b c _) = _ from hz _, Int.cast_neg, ← hZ]; rfl] at h1
    simpa [stackKey, h] using h1
  have hC (t : ℕ) (h : t < c) : Z (1, b + t) = -Z (0, a + t) := by
    have h1 := hZ (stackPair a b c (Sum.inl ⟨a + t, by omega⟩))
    rw [stackKey_stackPair, show ((z (stackPair a b c (Sum.inl ⟨a + t, by omega⟩)) : ℤ) : ℚ) =
      -Z (0, a + t) by rw [show z (stackPair a b c _) = _ from hz _, Int.cast_neg, ← hZ]; rfl] at h1
    simpa [stackKey] using h1
  -- the partial sums along the three kinds of arcs
  have eA : ∀ q ≤ a, F 2 q = -F 0 q := fun q hq => by
    induction q with
    | zero => simp [F0]
    | succ q ih => rw [Fs, Fs, ih (by omega), hA q (by omega)]; ring
  have eB' : ∀ t ≤ b, F 2 (a + t) = F 2 a - F 1 b + F 1 (b - t) := fun t ht => by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hB (b - 1 - t) (by omega)
      have h2 := Fs 1 (b - 1 - t)
      rw [show b - 1 - (b - 1 - t) = t by omega] at h1
      rw [show b - 1 - t + 1 = b - t by omega] at h2
      rw [← add_assoc, Fs, ih (by omega), h1, h2, show b - 1 - t = b - (t + 1) by omega]
      ring
  have hab : F 2 a = F 1 b := by
    have h1 := eB' b le_rfl
    rw [Nat.sub_self, F0, tY] at h1
    linarith
  have eB : ∀ t ≤ b, F 2 (a + t) = F 1 (b - t) := fun t ht => by rw [eB' t ht, hab]; ring
  have eC : ∀ t ≤ c, F 1 (b + t) = -F 0 (a + t) := fun t ht => by
    induction t with
    | zero => simp [← hab, eA a le_rfl]
    | succ t ih => rw [← add_assoc, Fs, ih (by omega), hC t (by omega), ← add_assoc, Fs]; ring
  let G : ℕ × ℕ → ℚ := fun y => if y.1 = 0 then F 0 (y.2 + 1) else -F y.1 y.2
  -- along an arc the potential drops by the flow
  have hpot : ∀ y, (z y : ℚ) =
      G (stackKey a b c y) - G (stackKey a b c ((stackArcs a b c).pair y)) := by
    intro y
    change _ = _ - G (stackKey a b c (stackPair a b c y))
    rw [← hZ y, stackKey_stackPair]
    generalize stackKey a b c y = w, stackKey_bounds a b c y = hw
    obtain ⟨i, p⟩ := w
    rcases hw with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩ <;> simp only at h hp <;> subst h
    · by_cases hpa : p < a
      · simp only [G, hpa, if_true, OfNat.ofNat_ne_zero, if_false]
        rw [Fs, eA p hpa.le]
        ring
      · obtain ⟨t, rfl⟩ : ∃ t, p = a + t := ⟨p - a, by omega⟩
        simp only [G, hpa, if_true, if_false, one_ne_zero, Nat.add_sub_cancel_left]
        rw [Fs, eC t (by omega)]
        ring
    · by_cases hpb : p < b
      · simp only [G, hpb, if_true, OfNat.ofNat_ne_zero, one_ne_zero, if_false]
        rw [eB (b - 1 - p) (by omega), show b - (b - 1 - p) = p + 1 by omega, Fs]
        ring
      · obtain ⟨t, rfl⟩ : ∃ t, p = b + t := ⟨p - b, by omega⟩
        simp only [G, hpb, if_true, one_ne_zero, if_false, Nat.add_sub_cancel_left]
        rw [Fs, eC t (by omega), hC t (by omega)]
        ring
    · by_cases hpa : p < a
      · simp only [G, hpa, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
        rw [Fs, eA p hpa.le, hA p hpa]
        ring
      · obtain ⟨t, rfl⟩ : ∃ t, p = a + t := ⟨p - a, by omega⟩
        simp only [G, hpa, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, if_false]
        have h1 := hB (b - 1 - t) (by omega)
        have h2 := Fs 1 (b - 1 - t)
        rw [show b - 1 - (b - 1 - t) = t by omega] at h1
        rw [show b - 1 - t + 1 = b - t by omega] at h2
        rw [eB t (by omega), h1, h2, show a + b - 1 - (a + t) = b - 1 - t by omega]
        ring
  -- around a circle it drops by the flow as well
  have hval : ∀ {k : ℕ} (p : Fin k), (finRotate k p : ℕ) = if (p : ℕ) + 1 = k then 0 else (p : ℕ) + 1 := by
    intro k p
    rcases k with - | k
    · exact p.elim0
    · rw [coe_finRotate]
      simp [Fin.ext_iff]
  have hrot : ∀ y, G (stackKey a b c (ArcDiagram.rotPerm _ _ _ y)) =
      G (stackKey a b c y) - z y := by
    rintro (q | ⟨i, p⟩)
    · obtain ⟨q', rfl⟩ : ∃ q', finRotate (a + c) q' = q := (finRotate _).surjective q
      rw [← hZ, show ArcDiagram.rotPerm (Fin 2) (stackSizes a b c) (a + c)
        (Sum.inl (finRotate (a + c) q')) = Sum.inl q' from
          congrArg Sum.inl ((finRotate (a + c)).symm_apply_apply q')]
      simp only [G, stackKey, hval, if_true]
      split_ifs with h
      · rw [h, tO, Fs, F0]; ring
      · rw [Fs 0 ((q' : ℕ) + 1)]; ring
    · rw [← hZ]
      change G (i + 1, (finRotate (stackSizes a b c i) p : ℕ)) = G (i + 1, p) - Z (i + 1, p)
      simp only [G, hval, Nat.succ_ne_zero, if_false]
      have e := Fs (i + 1) p
      split_ifs with h
      · have ht : F (i + 1) (stackSizes a b c i) = 0 := by
          fin_cases i
          · exact tX
          · exact tY
        rw [← h, e] at ht
        rw [F0]
        linarith
      · rw [e]; ring
  refine ⟨fun x => G (stackKey a b c x), fun x => ?_, hpot⟩
  beta_reduce
  rw [hrot, hz x]
  push_cast
  linarith [hpot x]

/-- Stacking of tangles on the categories of shifted smoothings and dotted cobordisms of degree
`0`: the functor that sends a `(b, c)`-tangle and an `(a, b)`-tangle, each with its shift, to the
first on top of the second, with the sum of the shifts, and two cobordisms to the cobordism that
they make up side by side in height.

Convention: the factor with index `0` is the upper one, so that the value at `(D, D')` is the product `D ⊗ D'` with `D` on top, as `x * y` in the Temperley–Lieb algebra.

See more: rozansky-infinite-torus-braid p.6
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.6 -/
noncomputable def stackOp (R : Type) [CommRing R] :
    (∀ i : Fin 2, ShiftedDotted R (stackSizes a b c i)) ⥤ ShiftedDotted R (a + c) :=
  (stackArcs a b c).shiftedDotOp (isDrawable_stackArcs a b c)

end Arcs

section Complexes

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ}

/-- Stacking is additive in each of the two factors. -/
theorem isSlotAdditive_stackOp : IsSlotAdditive (stackOp a b c R) :=
  ArcDiagram.isSlotAdditive_shiftedDotOp R (stackArcs a b c) (isDrawable_stackArcs a b c)

/-- The complexes `X`, on `(b, c)`-tangles, and `Y`, on `(a, b)`-tangles, as the contents of the
two holes of `stackArcs a b c`. -/
def stackFamily (X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh) :
    ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (stackSizes a b c i))) sh
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y

/-- The two factors of a product are bounded above. -/
theorem boundedAbove_stackFamily {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) : ∀ i, boundedAbove (stackFamily X Y i) := by
  intro i
  fin_cases i
  · exact hX
  · exact hY

/-- The **tensor product `X ⊗ Y` of complexes of tangles** by vertical stacking, for complexes
bounded above: `X`, of formal sums of shifted `(b, c)`-tangles, is put on top of `Y`, of formal
sums of shifted `(a, b)`-tangles.  It is the total complex: in each degree the finite sum over the
pairs of degrees with that total of the stacked tangles, the shifts added, and the differential
is that of `X` plus `(-1) ^ p` times that of `Y` on the part of degree `p` in `X`.

Convention: in `X ⊗ Y` the first factor is on top, as in a product in the Temperley–Lieb algebra; the sign is `(-1)` to the degree in the first factor.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.12
See more: rozansky-infinite-torus-braid p.6 -/
noncomputable def stackComplex (hc : StepsByOne sh)
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh) (hX : boundedAbove X)
    (hY : boundedAbove Y) : HomologicalComplex (Mat_ (ShiftedDotted R (a + c))) sh :=
  boundedAboveOperation (stackOp a b c R) isSlotAdditive_stackOp hc (stackFamily X Y)
    (boundedAbove_stackFamily hX hY)

/-- The product of two complexes bounded above is bounded above. -/
theorem boundedAbove_stackComplex (hc : StepsByOne sh)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) : boundedAbove (stackComplex hc X Y hX hY) :=
  boundedAbove_boundedAboveOperation _ _ _ _ _

variable (R sh)

/-- A smoothing, with no shift, as a complex whose only term is in degree `0`. -/
noncomputable def diagramComplex {k : ℕ} (O : Smoothing k) :
    HomologicalComplex (Mat_ (ShiftedDotted R k)) sh :=
  (HomologicalComplex.single (Mat_ (ShiftedDotted R k)) sh 0).obj
    ((Mat_.embedding (ShiftedDotted R k)).obj (ShiftedDotted.of R O 0))

/-- The complex of a single smoothing is bounded above. -/
theorem boundedAbove_diagramComplex {k : ℕ} (O : Smoothing k) :
    boundedAbove (diagramComplex R sh O) :=
  ⟨0, fun _ hi => HomologicalComplex.isZero_single_obj_X sh 0 _ _ hi.ne'⟩

end Complexes

end BarNatan
