/-
The partial trace of tangles over their rightmost strands.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.Model
import Canon.Lemmas.BarNatan.PlanarEuler

/-!
# Partial traces

Joining the rightmost `l` top points of a tangle with `a + l` bottom and `b + l` top points to the
bottom points below them, around the right side, gives a tangle with `a` bottom and `b` top
points.  This is the operation of a planar arc diagram with one hole.

## Main definitions

* `BarNatan.traceArcs a b l`: the arc diagram; it can be drawn (`BarNatan.isDrawable_traceArcs`).
* `BarNatan.traceFunctor a b l R`: the functor on shifted smoothings, which is additive.
* `BarNatan.traceComplex`: the functor applied to a complex.
-/

open CategoryTheory

namespace BarNatan

section Arcs

variable (a b l : ℕ)

/-- The number of points on the hole of a partial trace. -/
abbrev traceSizes : Fin 1 → ℕ := fun _ => (a + l) + (b + l)

/-- A marked point of a partial trace as the number of its circle and its number there. -/
def traceKey : ArcEnd (Fin 1) (traceSizes a b l) (a + b) → ℕ × ℕ
  | Sum.inl q => (0, q)
  | Sum.inr ⟨_, p⟩ => (1, p)

/-- The coordinates of an arc end in the trace diagram determine it. -/
theorem traceKey_injective : Function.Injective (traceKey a b l) := by
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) h <;> simp only [traceKey, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext h.2)
  · omega
  · omega
  · obtain rfl : i = i' := Subsingleton.elim _ _
    exact congrArg _ (congrArg (Sigma.mk i) (Fin.ext h.2))

/-- Coordinates of arc ends are outer points below `a + b` or inner points below `(a + l) + (b +
l)`. -/
theorem traceKey_bounds (x : ArcEnd (Fin 1) (traceSizes a b l) (a + b)) :
    (traceKey a b l x).1 = 0 ∧ (traceKey a b l x).2 < a + b ∨
      (traceKey a b l x).1 = 1 ∧ (traceKey a b l x).2 < (a + l) + (b + l) := by
  rcases x with q | ⟨i, p⟩
  · exact Or.inl ⟨rfl, q.isLt⟩
  · exact Or.inr ⟨rfl, p.isLt⟩

/-- The partner of a marked point in a partial trace: the points of the square go to the points
of the hole on their strands, and the traced top points to the bottom points below them. -/
def tracePair : ArcEnd (Fin 1) (traceSizes a b l) (a + b) →
    ArcEnd (Fin 1) (traceSizes a b l) (a + b)
  | Sum.inl q =>
    if h : (q : ℕ) < a then
      Sum.inr ⟨0, ⟨q, show (q : ℕ) < (a + l) + (b + l) by omega⟩⟩
    else Sum.inr ⟨0, ⟨q + 2 * l, show (q : ℕ) + 2 * l < (a + l) + (b + l) by omega⟩⟩
  | Sum.inr ⟨_, p⟩ =>
    if h : (p : ℕ) < a then Sum.inl ⟨p, by omega⟩
    else if h' : (p : ℕ) < a + 2 * l then
      Sum.inr ⟨0, ⟨2 * a + 2 * l - 1 - p, show 2 * a + 2 * l - 1 - (p : ℕ) < (a + l) + (b + l) by
        omega⟩⟩
    else Sum.inl ⟨p - 2 * l, by have : (p : ℕ) < (a + l) + (b + l) := p.isLt; omega⟩

/-- The pairing of the trace diagram in coordinates. -/
theorem traceKey_tracePair (x : ArcEnd (Fin 1) (traceSizes a b l) (a + b)) :
    traceKey a b l (tracePair a b l x) =
      if (traceKey a b l x).1 = 0 then
        if (traceKey a b l x).2 < a then (1, (traceKey a b l x).2)
        else (1, (traceKey a b l x).2 + 2 * l)
      else if (traceKey a b l x).2 < a then (0, (traceKey a b l x).2)
      else if (traceKey a b l x).2 < a + 2 * l then
        (1, 2 * a + 2 * l - 1 - (traceKey a b l x).2)
      else (0, (traceKey a b l x).2 - 2 * l) := by
  rcases x with q | ⟨i, p⟩
  · by_cases h : (q : ℕ) < a <;> simp [tracePair, traceKey, h]
  · by_cases h : (p : ℕ) < a
    · simp [tracePair, traceKey, h]
    · by_cases h' : (p : ℕ) < a + 2 * l <;> simp [tracePair, traceKey, h, h']

/-- The **partial trace diagram**: the arc diagram in a square with one hole which joins the
rightmost `l` top points of the hole to the bottom points below them, around the right side, and
the other points to the points of the square on their strands. -/
def traceArcs : ArcDiagram (Fin 1) (traceSizes a b l) (a + b) where
  pair := tracePair a b l
  pair_pair x := by
    refine traceKey_injective a b l ?_
    rw [traceKey_tracePair, traceKey_tracePair]
    generalize traceKey a b l x = y, traceKey_bounds a b l x = hy
    obtain ⟨i, p⟩ := y
    rcases hy with ⟨h, hp⟩ | ⟨h, hp⟩ <;> simp only at h hp <;> subst h <;>
      simp only [one_ne_zero, if_true, if_false] <;> split_ifs <;> simp_all <;> omega
  pair_ne x h := by
    have h1 := congrArg (traceKey a b l) h
    rw [traceKey_tracePair] at h1
    generalize traceKey a b l x = y, traceKey_bounds a b l x = hy at h1
    obtain ⟨i, p⟩ := y
    rcases hy with ⟨h0, hp⟩ | ⟨h0, hp⟩ <;> simp only at h0 hp <;> subst h0 <;>
      simp only [one_ne_zero, if_true, if_false] at h1 <;> split_ifs at h1 <;>
      simp only [Prod.mk.injEq] at h1 <;> omega
  loops := 0

/-- The partial trace diagram can be drawn in the square. -/
theorem isDrawable_traceArcs : (traceArcs a b l).IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz hout hin => ?_
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ × ℕ → ℚ, ∀ x, Z (traceKey a b l x) = z x :=
    ⟨Function.extend (traceKey a b l) (fun x => (z x : ℚ)) 0, fun x =>
      (traceKey_injective a b l).extend_apply _ _ x⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℚ, ∀ c p, F c p = ∑ j ∈ Finset.range p, Z (c, j) :=
    ⟨_, fun _ _ => rfl⟩
  have F0 (c : ℕ) : F c 0 = 0 := by rw [hF]; simp
  have Fs (c p : ℕ) : F c (p + 1) = F c p + Z (c, p) := by
    rw [hF, hF, Finset.sum_range_succ]
  have tO : F 0 (a + b) = 0 := by
    rw [hF, Finset.sum_range]
    exact (Finset.sum_congr rfl fun q _ => hZ (Sum.inl q)).trans
      (((Int.cast_sum _ _).symm.trans (congrArg _ hout)).trans Int.cast_zero)
  have tH : F 1 ((a + l) + (b + l)) = 0 := by
    rw [hF, Finset.sum_range]
    exact (Finset.sum_congr rfl fun p _ => hZ (Sum.inr ⟨0, p⟩)).trans
      (((Int.cast_sum _ _).symm.trans (congrArg _ (hin 0))).trans Int.cast_zero)
  have hflow (y : ArcEnd (Fin 1) (traceSizes a b l) (a + b)) :
      Z (traceKey a b l (tracePair a b l y)) = -Z (traceKey a b l y) := by
    rw [hZ, hZ, show z (tracePair a b l y) = _ from hz y, Int.cast_neg]
  -- the flow at the two ends of an arc of each kind
  have hA (q : ℕ) (h : q < a) : Z (1, q) = -Z (0, q) := by
    have h1 := hflow (Sum.inl ⟨q, by omega⟩)
    rw [traceKey_tracePair] at h1
    simpa [traceKey, h] using h1
  have hB (t : ℕ) (h : t < l) : Z (1, a + 2 * l - 1 - t) = -Z (1, a + t) := by
    have h1 := hflow (Sum.inr ⟨0, ⟨a + t, show a + t < (a + l) + (b + l) by omega⟩⟩)
    rw [traceKey_tracePair] at h1
    simpa [traceKey, show a + t < a + 2 * l by omega,
      show 2 * a + 2 * l - 1 - (a + t) = a + 2 * l - 1 - t by omega] using h1
  have hC (t : ℕ) (h : t < b) : Z (1, a + 2 * l + t) = -Z (0, a + t) := by
    have h1 := hflow (Sum.inl ⟨a + t, by omega⟩)
    rw [traceKey_tracePair] at h1
    simpa [traceKey, show a + t + 2 * l = a + 2 * l + t by omega] using h1
  -- the partial sums
  have eA : ∀ q ≤ a, F 1 q = -F 0 q := fun q hq => by
    induction q with
    | zero => simp [F0]
    | succ q ih => rw [Fs, Fs, ih (by omega), hA q (by omega)]; ring
  have eB : ∀ s ≤ l, F 1 (a + l + s) = F 1 (a + l - s) := fun s hs => by
    induction s with
    | zero => rfl
    | succ s ih =>
      have h1 := hB (l - 1 - s) (by omega)
      have h2 := Fs 1 (a + (l - 1 - s))
      rw [show a + 2 * l - 1 - (l - 1 - s) = a + l + s by omega] at h1
      rw [show a + (l - 1 - s) + 1 = a + l - s by omega] at h2
      rw [← add_assoc, Fs, ih (by omega), h1, h2,
        show a + (l - 1 - s) = a + l - (s + 1) by omega]
      ring
  have eC : ∀ t ≤ b, F 1 (a + 2 * l + t) = -F 0 (a + t) := fun t ht => by
    induction t with
    | zero =>
      have h1 := eB l le_rfl
      rw [show a + l + l = a + 2 * l by omega, Nat.add_sub_cancel] at h1
      simp [h1, eA a le_rfl]
    | succ t ih =>
      rw [← add_assoc, Fs, ih (by omega), hC t (by omega), ← add_assoc, Fs]
      ring
  let G : ℕ × ℕ → ℚ := fun y => if y.1 = 0 then F 0 (y.2 + 1) else -F y.1 y.2
  have hpot : ∀ y, (z y : ℚ) =
      G (traceKey a b l y) - G (traceKey a b l ((traceArcs a b l).pair y)) := by
    intro y
    change _ = _ - G (traceKey a b l (tracePair a b l y))
    rw [← hZ y, traceKey_tracePair]
    generalize traceKey a b l y = w, traceKey_bounds a b l y = hw
    obtain ⟨i, p⟩ := w
    rcases hw with ⟨h, hp⟩ | ⟨h, hp⟩ <;> simp only at h hp <;> subst h
    · by_cases hpa : p < a
      · simp only [G, hpa, if_true, one_ne_zero, if_false]
        rw [Fs, eA p hpa.le]
        ring
      · obtain ⟨t, rfl⟩ : ∃ t, p = a + t := ⟨p - a, by omega⟩
        simp only [G, hpa, if_true, if_false, one_ne_zero]
        rw [show a + t + 2 * l = a + 2 * l + t by omega, eC t (by omega), Fs]
        ring
    · by_cases hpa : p < a
      · simp only [G, hpa, if_true, one_ne_zero, if_false]
        rw [Fs, eA p hpa.le, hA p hpa]
        ring
      by_cases hpl : p < a + 2 * l
      · simp only [G, hpa, hpl, if_true, one_ne_zero, if_false]
        have e := Fs 1 p
        suffices h : F 1 (2 * a + 2 * l - 1 - p) = F 1 (p + 1) by linarith
        by_cases hs : p < a + l
        · have h1 := eB (a + l - 1 - p) (by omega)
          rwa [show a + l + (a + l - 1 - p) = 2 * a + 2 * l - 1 - p by omega,
            show a + l - (a + l - 1 - p) = p + 1 by omega] at h1
        · have h1 := eB (p + 1 - (a + l)) (by omega)
          rw [show a + l + (p + 1 - (a + l)) = p + 1 by omega,
            show a + l - (p + 1 - (a + l)) = 2 * a + 2 * l - 1 - p by omega] at h1
          exact h1.symm
      · obtain ⟨t, rfl⟩ : ∃ t, p = a + 2 * l + t := ⟨p - (a + 2 * l), by omega⟩
        simp only [G, hpa, hpl, if_true, one_ne_zero, if_false,
          show a + 2 * l + t - 2 * l = a + t by omega]
        rw [Fs, eC t (by omega), hC t (by omega)]
        ring
  have hval : ∀ {k : ℕ} (p : Fin k),
      (finRotate k p : ℕ) = if (p : ℕ) + 1 = k then 0 else (p : ℕ) + 1 := by
    intro k p
    rcases k with - | k
    · exact p.elim0
    · rw [coe_finRotate]
      simp [Fin.ext_iff]
  have hrot : ∀ y, G (traceKey a b l (ArcDiagram.rotPerm _ _ _ y)) =
      G (traceKey a b l y) - z y := by
    rintro (q | ⟨i, p⟩)
    · obtain ⟨q', rfl⟩ : ∃ q', finRotate (a + b) q' = q := (finRotate _).surjective q
      rw [← hZ, show ArcDiagram.rotPerm (Fin 1) (traceSizes a b l) (a + b)
        (Sum.inl (finRotate (a + b) q')) = Sum.inl q' from
          congrArg Sum.inl ((finRotate (a + b)).symm_apply_apply q')]
      simp only [G, traceKey, hval, if_true]
      split_ifs with h
      · rw [h, tO, Fs, F0]; ring
      · rw [Fs 0 ((q' : ℕ) + 1)]; ring
    · rw [← hZ]
      change G (1, (finRotate ((a + l) + (b + l)) p : ℕ)) = G (1, p) - Z (1, p)
      simp only [G, hval, one_ne_zero, if_false]
      have e := Fs 1 p
      split_ifs with h
      · rw [h, tH] at e
        rw [F0]
        linarith
      · rw [e]; ring
  refine ⟨fun x => G (traceKey a b l x), fun x => ?_, hpot⟩
  beta_reduce
  rw [hrot, hz x]
  push_cast
  linarith [hpot x]

end Arcs

section Functor

variable (a b l : ℕ) (R : Type) [CommRing R]

/-- The **partial trace** over the rightmost `l` strands, on shifted smoothings. -/
noncomputable def traceFunctor : ShiftedDotted R ((a + l) + (b + l)) ⥤ ShiftedDotted R (a + b) :=
  Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R ((a + l) + (b + l)))) ⋙
    (traceArcs a b l).shiftedDotOp (isDrawable_traceArcs a b l)

/-- The partial trace is additive. -/
instance traceFunctor_additive : (traceFunctor a b l R).Additive where
  map_add {X Y} f g := WideSubcategory.hom_ext _ (by
    have h := (traceArcs a b l).dotlMap_update_add R (isDrawable_traceArcs a b l)
      (fun _ : Fin 1 => f.hom) 0 f.hom g.hom
    have e : ∀ x : X.obj.obj ⟶ Y.obj.obj,
        Function.update (fun _ : Fin 1 => f.hom) 0 x = fun _ => x := by
      intro x
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Function.update_self _ _ _
    rw [e, e, e] at h
    exact h)

variable {a b l R} {sh : ComplexShape ℤ}

/-- The partial trace of a complex, summand by summand. -/
noncomputable def traceComplex
    (K : HomologicalComplex (Mat_ (ShiftedDotted R ((a + l) + (b + l)))) sh) :
    HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh :=
  haveI : (traceFunctor a b l R).mapMat_.Additive := additive_mapMat _
  ((traceFunctor a b l R).mapMat_.mapHomologicalComplex sh).obj K

end Functor

end BarNatan
