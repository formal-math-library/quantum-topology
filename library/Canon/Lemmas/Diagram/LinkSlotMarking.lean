/-
Placing a code on a link diagram whose crossing parameters are listed component by component.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.Raw.SlotMarking

/-!
# Codes of link diagrams with listed crossing parameters

A link diagram passes through its crossings at finitely many points of the parametrizing circles.
Let these points be listed: the `a`-th one lies on the component `q a` and has the parameter `p a`,
the parameters of one component increasing within one period.  Then a code is the code of the
diagram if a table that sends each dart to the index of its point satisfies finitely many
conditions.  For a knot this is `Diagram.PD.isDiagramOf_of_slots`.

## Main definitions and results

* `Diagram.PD.IsNextPassage q a b`: the index `b` follows the index `a` on their component.
* `Diagram.PD.isDiagramOf_of_passages`: a code with such a table is a diagram of the link.
-/

open scoped Manifold ContDiff

open Real

namespace Diagram

namespace PD

variable {k m : ℕ}

/-- In a list of points on circles, the `a`-th point lying on the circle `q a` and the points of one
circle being listed in their order, the `b`-th point follows the `a`-th one on their circle. -/
def IsNextPassage (q : Fin m → Fin k) (a b : Fin m) : Prop :=
  q b = q a ∧ ((a < b ∧ ∀ c, q c = q a → c ≤ a ∨ b ≤ c) ∨ ∀ c, q c = q a → b ≤ c ∧ c ≤ a)

instance (q : Fin m → Fin k) (a b : Fin m) : Decidable (IsNextPassage q a b) := by
  unfold IsNextPassage; infer_instance

/-- Listed points with the same parameter point are the same. -/
theorem passage_eq_of_sameParam {q : Fin m → Fin k} {p : Fin m → ℝ}
    (hp : ∀ a b, q a = q b → a < b → p a < p b) (hw : ∀ a b, q a = q b → p a - p b < 2 * π)
    {a b : Fin m} (h : SameParam (q a) (q b) (p a) (p b)) : a = b := by
  obtain ⟨hq, l, hl⟩ := h
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  have h1 : (l : ℝ) < 1 := by
    by_contra hc
    have := hw a b hq
    nlinarith [not_lt.1 hc]
  have h2 : (-1 : ℝ) < l := by
    by_contra hc
    have := hw b a hq.symm
    nlinarith [not_lt.1 hc]
  have h3 : l = 0 := by
    have h1' : l < 1 := by exact_mod_cast h1
    have h2' : -1 < l := by exact_mod_cast h2
    omega
  rw [h3] at hl
  have hl' : p a = p b := by simpa [sub_eq_zero] using hl
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hl' (hp a b hq h).ne
  · exact h
  · exact absurd hl' (hp b a hq.symm h).ne'

/-- After a listed point the curve meets no other one before the next. -/
theorem exists_pos_of_isNextPassage {q : Fin m → Fin k} {p : Fin m → ℝ}
    (hp : ∀ a b, q a = q b → a < b → p a < p b) (hw : ∀ a b, q a = q b → p a - p b < 2 * π)
    {a b : Fin m} (h : IsNextPassage q a b) :
    ∃ δ > 0, SameParam (q b) (q a) (p b) (p a + δ) ∧
      ∀ θ ∈ Set.Ioo 0 δ, ∀ c, ¬ SameParam (q a) (q c) (p a + θ) (p c) := by
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  obtain ⟨hq, ⟨hab, hn⟩ | hn⟩ := h
  · have hlt := hp a b hq.symm hab
    refine ⟨p b - p a, sub_pos.2 hlt, ⟨hq, 0, by simp⟩, ?_⟩
    rintro θ ⟨h0, h1⟩ c ⟨hqc, l, hl⟩
    rcases lt_trichotomy l 0 with hl0 | hl0 | hl0
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
      have := hw c a hqc.symm
      nlinarith
    · rw [hl0, Int.cast_zero, zero_mul] at hl
      rcases hn c hqc.symm with h | h
      · rcases h.lt_or_eq with h | h
        · linarith [hp c a hqc.symm h]
        · rw [h] at hl; linarith
      · rcases h.lt_or_eq with h | h
        · linarith [hp b c (hq.trans hqc) h]
        · rw [← h] at hl; linarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
      have := hw b c (hq.trans hqc)
      nlinarith
  · refine ⟨p b + 2 * π - p a, by linarith [hw a b hq.symm], ⟨hq, -1, by push_cast; ring⟩, ?_⟩
    rintro θ ⟨h0, h1⟩ c ⟨hqc, l, hl⟩
    obtain ⟨hbc, hca⟩ := hn c hqc.symm
    have hbc' : p b ≤ p c := by
      rcases hbc.lt_or_eq with h | h
      · exact (hp b c (hq.trans hqc) h).le
      · rw [h]
    have hca' : p c ≤ p a := by
      rcases hca.lt_or_eq with h | h
      · exact (hp c a hqc.symm h).le
      · rw [h]
    rcases lt_trichotomy l 0 with hl0 | hl0 | hl0
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
      nlinarith
    · rw [hl0, Int.cast_zero, zero_mul] at hl
      linarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
      nlinarith

/-- **A table of listed points is a marking.**  The links and diagrams may have any number of
components; the conditions are those of `Diagram.PD.isMarking_of_slots`. -/
theorem isMarking_of_passages {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
    {q : Fin m → Fin k} {p : Fin m → ℝ} (hp : ∀ a b, q a = q b → a < b → p a < p b)
    (hw : ∀ a b, q a = q b → p a - p b < 2 * π) (hq : ∀ i, ∃ a, q a = i)
    (hcl : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → ∃ a, SameParam i (q a) s (p a))
    {slot : P.Dart → Fin m} (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpair : ∀ c, D (q (slot (c, 0))) (p (slot (c, 0))) = D (q (slot (c, 1))) (p (slot (c, 1))) ∧
      slot (c, 0) ≠ slot (c, 1))
    (hover : ∀ c, P.oddOver c = true ↔ D.IsOver (q (slot (c, 1))) (p (slot (c, 1))))
    (hsign : ∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D (q (slot (c, 0)))) (p (slot (c, 0))))
        (deriv (D (q (slot (c, 1)))) (p (slot (c, 1)))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ a, ∃ c, slot (c, 0) = a ∨ slot (c, 1) = a)
    (hedge : ∀ d, o.out d = true → IsNextPassage q (slot d) (slot (P.edge d)))
    (hloops : P.loops = 0) :
    P.IsMarking o D (fun d => q (slot d)) (fun d => p (slot d)) := by
  have hne : ∀ c, ¬ SameParam (q (slot (c, 0))) (q (slot (c, 1))) (p (slot (c, 0)))
      (p (slot (c, 1))) := fun c h => (hpair c).2 (passage_eq_of_sameParam hp hw h)
  have hcross : ∀ a, D (q a) (p a) ∈ D.crossings := fun a => by
    obtain ⟨c, rfl | rfl⟩ := hsurj a
    · exact D.mem_crossings (hpair c).1 (hne c)
    · exact (hpair c).1 ▸ D.mem_crossings (hpair c).1 (hne c)
  -- a parameter at which the diagram passes through a crossing is a listed one
  have hmem : ∀ i u, D i u ∈ D.crossings → ∃ a, SameParam i (q a) u (p a) := by
    rintro i u ⟨j, j', s, t, hs, ht, hst⟩
    by_cases hus : SameParam i j u s
    · obtain ⟨a, ha⟩ := hcl j j' s t (hs.trans ht.symm) hst
      exact ⟨a, hus.trans ha⟩
    · exact hcl i j u s hs.symm hus
  refine ⟨fun d => ⟨congrArg q (hopp d), congrArg p (hopp d)⟩, fun c => ⟨(hpair c).1, hne c⟩,
    hover, hsign, ⟨fun c _ => hcross _, fun c _ c' _ h => ?_, fun r hr => ?_⟩, fun d hd => ?_, ?_⟩
  · have h' : D (q (slot (c, 0))) (p (slot (c, 0))) = D (q (slot (c', 0))) (p (slot (c', 0))) := h
    rcases D.sameParam_or_sameParam (hpair c').1 h' (hne c') with h1 | h1
    · exact hinj c c' (Or.inl (passage_eq_of_sameParam hp hw h1))
    · exact hinj c c' (Or.inr (passage_eq_of_sameParam hp hw h1))
  · obtain ⟨i, j, s, t, hs, ht, hst⟩ := hr
    obtain ⟨a, ha⟩ := hcl i j s t (hs.trans ht.symm) hst
    obtain ⟨c, rfl | rfl⟩ := hsurj a
    · exact ⟨c, Set.mem_univ _, (D.apply_eq_of_sameParam ha).symm.trans hs⟩
    · exact ⟨c, Set.mem_univ _, (hpair c).1.trans ((D.apply_eq_of_sameParam ha).symm.trans hs)⟩
  · obtain ⟨δ, hδ, hsame, hfree⟩ := exists_pos_of_isNextPassage hp hw (hedge d hd)
    refine ⟨δ, hδ, hsame, fun θ hθ hc => ?_⟩
    obtain ⟨a, ha⟩ := hmem _ _ hc
    exact hfree θ hθ a ha
  · rw [hloops, eq_comm, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨i, hi⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := hq i
    exact hi _ (hcross a)

/-- **The code of the projection of a link given by coordinates is a diagram of the link.**  Let
`L` be a link in `ℝ³` whose component `i` has the coordinate functions `x i`, `y i`, `z i` and a
planar velocity `(dx i, dy i)` that vanishes nowhere.  Let the `a`-th listed point have the
parameter `p a` on the component `q a`, the parameters of one component increasing within one
period, and let `τ` be an involution of the indices such that two different points of the circles
have the same vertical projection exactly when they are the listed points `a` and `τ a` for some
`a`.  Let `ov` tell which of the two is the higher one and let `sgn` tell whether the crossing is
positive.  Finally let `slot` send the darts of a code `P` with orientation `o` to indices,
compatibly with `τ`, `ov`, `sgn` and the order along the components.  Then `(P, o)` is a diagram of
`L`. -/
theorem isDiagramOf_of_passages
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    {x y z dx dy : Fin k → ℝ → ℝ} (hL : ∀ i t, L i t = !₂[x i t, y i t, z i t])
    (hdx : ∀ i t, HasDerivAt (x i) (dx i t) t) (hdy : ∀ i t, HasDerivAt (y i) (dy i t) t)
    (himm : ∀ i t, dx i t ≠ 0 ∨ dy i t ≠ 0)
    {q : Fin m → Fin k} {p : Fin m → ℝ} (hp : ∀ a b, q a = q b → a < b → p a < p b)
    (hw : ∀ a b, q a = q b → p a - p b < 2 * π) (hq : ∀ i, ∃ a, q a = i)
    {τ : Fin m → Fin m} (hτ : ∀ a, τ (τ a) = a)
    (hcl : ∀ i j s t, x i s = x j t → y i s = y j t →
      ¬ (i = j ∧ sin s = sin t ∧ cos s = cos t) →
      ∃ a, (i = q a ∧ sin s = sin (p a) ∧ cos s = cos (p a)) ∧
        j = q (τ a) ∧ sin t = sin (p (τ a)) ∧ cos t = cos (p (τ a)))
    {ov sgn : Fin m → Bool} (hov' : ∀ a, ov (τ a) = !ov a) (hsgn' : ∀ a, sgn (τ a) = sgn a)
    (hxy : ∀ a, ov a = true → x (q a) (p a) = x (q (τ a)) (p (τ a)) ∧
      y (q a) (p a) = y (q (τ a)) (p (τ a)))
    (hov : ∀ a, ov a = true → z (q (τ a)) (p (τ a)) < z (q a) (p a))
    (hsgn : ∀ a, ov a = true →
      (sgn a = true → 0 < dx (q a) (p a) * dy (q (τ a)) (p (τ a)) -
        dy (q a) (p a) * dx (q (τ a)) (p (τ a))) ∧
      (sgn a = false → dx (q a) (p a) * dy (q (τ a)) (p (τ a)) -
        dy (q a) (p a) * dx (q (τ a)) (p (τ a)) < 0))
    {P : PD} {o : P.Orientation} {slot : P.Dart → Fin m} (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = τ (slot (c, 0))) (hover : ∀ c, P.oddOver c = ov (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ a, ∃ c, slot (c, 0) = a ∨ slot (c, 1) = a)
    (hedge : ∀ d, o.out d = true → IsNextPassage q (slot d) (slot (P.edge d)))
    (hloops : P.loops = 0) : P.IsDiagramOf o L := by
  have hproj : ∀ i t, vertProj (L i t) = Witness.planeCurve (x i) (y i) t := fun i t => by
    rw [hL]
    rfl
  have hz : ∀ i t, L i t 2 = z i t := fun i t => by
    rw [hL]
    rfl
  have hvel : ∀ i t, deriv (fun s => vertProj (L i s)) t = !₂[dx i t, dy i t] := fun i t => by
    rw [funext (hproj i)]
    exact Witness.deriv_planeCurve (hdx i t) (hdy i t)
  have hderiv : ∀ i t, vertProj (deriv (L i) t) = !₂[dx i t, dy i t] := fun i t => by
    rw [← deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)]
    exact hvel i t
  have hτne : ∀ a, τ a ≠ a := fun a h => by
    have := hov' a
    rw [h] at this
    cases ha : ov a <;> simp [ha] at this
  have hlow : ∀ a, ov a = false → ov (τ a) = true := fun a ha => by rw [hov', ha]; rfl
  -- the two parameters of a double point have the same planar coordinates
  have hxy' : ∀ a, x (q a) (p a) = x (q (τ a)) (p (τ a)) ∧
      y (q a) (p a) = y (q (τ a)) (p (τ a)) := fun a => by
    cases ha : ov a
    · have h1 := hxy (τ a) (hlow a ha)
      rw [hτ] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩
    · exact hxy a ha
  -- the sign of the determinant of the planar velocities at the two parameters of a double point
  have hdetpos : ∀ a, (ov a == sgn a) = true →
      0 < dx (q a) (p a) * dy (q (τ a)) (p (τ a)) -
        dy (q a) (p a) * dx (q (τ a)) (p (τ a)) := fun a ha => by
    cases ha' : ov a
    · have hs : sgn (τ a) = false := by
        rw [hsgn']
        simpa [ha'] using ha
      have h1 := (hsgn (τ a) (hlow a ha')).2 hs
      rw [hτ] at h1
      linarith
    · exact (hsgn a ha').1 (by simpa [ha'] using ha)
  have hdetneg : ∀ a, (ov a == sgn a) = false →
      dx (q a) (p a) * dy (q (τ a)) (p (τ a)) -
        dy (q a) (p a) * dx (q (τ a)) (p (τ a)) < 0 := fun a ha => by
    cases ha' : ov a
    · have hs : sgn (τ a) = true := by
        rw [hsgn']
        simpa [ha'] using ha
      have h1 := (hsgn (τ a) (hlow a ha')).1 hs
      rw [hτ] at h1
      linarith
    · exact (hsgn a ha').2 (by simpa [ha'] using ha)
  -- the double points of the projection
  have hcl' : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      ∃ a, SameParam i (q a) s (p a) ∧ SameParam j (q (τ a)) t (p (τ a)) := by
    intro i j s t h hne
    rw [hproj, hproj, Witness.planeCurve_eq_iff] at h
    obtain ⟨a, ha, ha'⟩ := hcl i j s t h.1 h.2 fun hst =>
      hne (Witness.sameParam_iff_sin_cos.2 hst)
    exact ⟨a, Witness.sameParam_iff_sin_cos.2 ha, Witness.sameParam_iff_sin_cos.2 ha'⟩
  have hsame : ∀ {i j s t}, SameParam i j s t → deriv (L i) s = deriv (L j) t := by
    rintro i j s t ⟨rfl, l, hl⟩
    exact RawPD.deriv_eq_of_sub_eq_int_mul (L.periodic i) hl
  have himm' : ∀ i t, vertProj (deriv (L i) t) ≠ 0 := fun i t => by
    rw [hderiv]
    exact Witness.mk_ne_zero (himm i t)
  have htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] := by
    intro i j s t h hne
    obtain ⟨a, ha, hb⟩ := hcl' i j s t h hne
    rw [hsame ha, hsame hb, hderiv, hderiv]
    refine Witness.linearIndependent_of_planeDet_ne_zero ?_
    rw [Witness.planeDet_mk]
    cases ha' : ov a == sgn a
    · exact (hdetneg a ha').ne
    · exact (hdetpos a ha').ne'
  have htriple : ∀ i j l s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L l u) →
      SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u := by
    intro i j l s t u h1 h2
    by_cases hst : SameParam i j s t
    · exact Or.inl hst
    by_cases htu : SameParam j l t u
    · exact Or.inr (Or.inl htu)
    obtain ⟨a, ha, hb⟩ := hcl' i j s t h1 hst
    obtain ⟨b, hc, hd⟩ := hcl' j l t u h2 htu
    obtain rfl : τ a = b := passage_eq_of_sameParam hp hw (hb.symm.trans hc)
    rw [hτ] at hd
    exact Or.inr (Or.inr (ha.trans hd.symm))
  have hpair : ∀ c, vertProj (L (q (slot (c, 0))) (p (slot (c, 0)))) =
      vertProj (L (q (slot (c, 1))) (p (slot (c, 1)))) ∧ slot (c, 0) ≠ slot (c, 1) := fun c => by
    rw [hproj, hproj, hpartner c, Witness.planeCurve_eq_iff]
    exact ⟨hxy' _, (hτne _).symm⟩
  refine ⟨PlaneDiagram.ofLink L himm' htrans htriple, ⟨_, _,
    isMarking_of_passages hp hw hq (fun i j s t h hne => (hcl' i j s t h hne).imp fun a ha => ha.1)
      hopp hpair (fun c => ?_) (fun c => ?_) hinj hsurj hedge hloops⟩,
    L, ⟨fun _ => L, fun i => (L.contMDiff i).comp contMDiff_snd, rfl, rfl⟩,
    PlaneDiagram.isProjectionOf_ofLink L himm' htrans htriple⟩
  · have hne : ¬ SameParam (q (slot (c, 1))) (q (slot (c, 0))) (p (slot (c, 1)))
        (p (slot (c, 0))) := fun h => (hpair c).2 (passage_eq_of_sameParam hp hw h).symm
    rw [(PlaneDiagram.isProjectionOf_ofLink L himm' htrans htriple).2 _ _ _ _ (hpair c).1.symm hne,
      hz, hz, hover c]
    have e : τ (slot (c, 1)) = slot (c, 0) := by rw [hpartner c, hτ]
    constructor
    · intro h
      have := hov _ h
      rwa [e] at this
    · intro h
      by_contra hc
      rw [Bool.not_eq_true] at hc
      have h1 := hov (τ (slot (c, 1))) (hlow _ hc)
      rw [hτ, e] at h1
      exact lt_asymm h h1
  · have e1 : planeDet (deriv (PlaneDiagram.ofLink L himm' htrans htriple (q (slot (c, 0))))
        (p (slot (c, 0)))) (deriv (PlaneDiagram.ofLink L himm' htrans htriple (q (slot (c, 1))))
        (p (slot (c, 1)))) =
        dx (q (slot (c, 0))) (p (slot (c, 0))) * dy (q (slot (c, 1))) (p (slot (c, 1))) -
          dy (q (slot (c, 0))) (p (slot (c, 0))) * dx (q (slot (c, 1))) (p (slot (c, 1))) := by
      have e2 : ∀ i t, deriv (PlaneDiagram.ofLink L himm' htrans htriple i) t =
          !₂[dx i t, dy i t] := hvel
      rw [e2, e2, Witness.planeDet_mk]
    rw [e1, ← beq_iff_eq, hsign c, hpartner c]
    cases h : ov (slot (c, 0)) == sgn (slot (c, 0))
    · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h' (hdetneg _ h).not_gt⟩
    · exact ⟨fun _ => hdetpos _ h, fun _ => rfl⟩

end PD

end Diagram
