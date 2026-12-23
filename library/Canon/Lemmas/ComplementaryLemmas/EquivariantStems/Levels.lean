import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Reflection

/-!
# Stable maps act on finitely many coordinates

A map of level `(P, N)` is determined by a based map between spheres of finite dimension: the first
`N` coordinates of its values are a function of the first `P` coordinates of the argument, and all
later coordinates are passed on unchanged.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {F : BasedMap Coordinates Coordinates}

/-- The map that puts the entries of two lists in front of the two sequences of coordinates. -/
def places (l l' : List ℝ) : BasedMap Coordinates Coordinates :=
  (l.map (place false)).prod * (l'.map (place true)).prod

lemma place_comm (s u : ℝ) : place false s * place true u = place true u * place false s := rfl

lemma places_cons_left (s : ℝ) (l l' : List ℝ) :
    places (s :: l) l' = place false s * places l l' := by
  simp [places, mul_assoc]

lemma places_cons_right (s : ℝ) (l l' : List ℝ) :
    places l (s :: l') = place true s * places l l' := by
  have h : (l.map (place false)).prod * place true s =
      place true s * (l.map (place false)).prod := by
    induction l with
    | nil => simp
    | cons u l ih => simp [mul_assoc, ih]; rw [← mul_assoc, place_comm, mul_assoc]
  simp only [places, List.map_cons, List.prod_cons]
  rw [← mul_assoc, h, mul_assoc]

lemma places_nil : places [] [] = 1 := by simp [places]

/-- A map behind the first coordinates is the map after these coordinates have been split off. -/
lemma tail_mul_places (K : BasedMap Coordinates Coordinates) (l l' : List ℝ) :
    tail (l.length, l'.length) K * places l l' = places l l' * K := by
  induction l with
  | nil =>
    induction l' with
    | nil => rw [places_nil, one_mul, mul_one]; exact tail_zero K
    | cons s l' ih =>
      have e : (([] : List ℝ).length, (s :: l').length) =
          unit true + (([] : List ℝ).length, l'.length) := by ext <;> simp [add_comm, unit]
      rw [e, tail_add, tail_unit, places_cons_right, ← mul_assoc, shift_mul_place, mul_assoc, ih,
        mul_assoc]
  | cons s l ih =>
    have e : ((s :: l).length, l'.length) = unit false + (l.length, l'.length) := by
      ext <;> simp [add_comm, unit]
    rw [e, tail_add, tail_unit, places_cons_left, ← mul_assoc, shift_mul_place, mul_assoc, ih,
      mul_assoc]

lemma exists_places (P : ℕ × ℕ) (e : Coordinates) :
    ∃ (l l' : List ℝ) (e' : Coordinates),
      l.length = P.1 ∧ l'.length = P.2 ∧ places l l' e' = e := by
  obtain ⟨p, q⟩ := P
  induction p generalizing e with
  | zero =>
    induction q generalizing e with
    | zero => exact ⟨[], [], e, rfl, rfl, by rw [places_nil]; rfl⟩
    | succ q ih =>
      obtain ⟨⟨s, e⟩, rfl⟩ := signDir.surjective e
      obtain ⟨l, l', e', h1, h2, h3⟩ := ih e
      exact ⟨l, s :: l', e', h1, by simpa using h2, by
        rw [places_cons_right, mul_apply, h3]; rfl⟩
  | succ p ih =>
    obtain ⟨⟨s, e⟩, rfl⟩ := trivDir.surjective e
    obtain ⟨l, l', e', h1, h2, h3⟩ := ih e
    exact ⟨s :: l, l', e', by simpa using h1, h2, by
      rw [places_cons_left, mul_apply, h3]; rfl⟩

lemma ext_places {G : BasedMap Coordinates Coordinates} (P : ℕ × ℕ)
    (h : ∀ l l' : List ℝ, l.length = P.1 → l'.length = P.2 → F * places l l' = G * places l l') :
    F = G := BasedMap.ext fun e => by
  obtain ⟨l, l', e', h1, h2, h3⟩ := exists_places P e
  have h4 := congrArg (fun K : BasedMap Coordinates Coordinates => K e') (h l l' h1 h2)
  simpa only [mul_apply, h3, extend_coe] using h4

/-- **Finite levels.** For a map of level `(P, N)`, the value at a point with the first coordinates
`l, l'` is `∞`, or its first coordinates only depend on `l, l'` and the others are those of the
point. -/
theorem IsLevel.mul_places {N : ℕ × ℕ} {l l' : List ℝ}
    (h : IsLevel (l.length, l'.length) N F) :
    F * places l l' = 0 ∨ ∃ m m' : List ℝ, m.length = N.1 ∧ m'.length = N.2 ∧
      F * places l l' = places m m' := by
  have key (K : BasedMap Coordinates Coordinates) :
      F * places l l' * K = tail N K * (F * places l l') := by
    rw [mul_assoc, ← tail_mul_places, ← mul_assoc, h, mul_assoc]
  obtain h0 | ⟨e, h0⟩ := (F * places l l').eq_infty_or 0
  · left
    refine BasedMap.ext fun e => ?_
    have h1 := congrArg (fun G : BasedMap Coordinates Coordinates => G 0) (key (ofFun fun _ => e))
    simp only [mul_apply (tail N _), h0, extend_infty] at h1
    exact h1
  · right
    obtain ⟨m, m', e', h1, h2, h3⟩ := exists_places N e
    refine ⟨m, m', h1, h2, BasedMap.ext fun a => ?_⟩
    have h4 := congrArg (fun G : BasedMap Coordinates Coordinates => G 0) (key (ofFun fun _ => a))
    have h5 := congrArg (fun G : BasedMap Coordinates Coordinates => G e')
      (tail_mul_places (ofFun fun _ => a) m m')
    rw [h1, h2] at h5
    simp only [mul_apply (tail N _), h0, extend_coe] at h4
    simp only [mul_apply, h3, extend_coe] at h5
    exact h4.trans h5

end ComplementaryLemmas.EquivariantStems
