/-
Placing a raw code on a knot diagram whose crossing parameters are listed in increasing order.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.Raw.Marking
import Canon.Lemmas.Diagram.WitnessTools

/-!
# Raw codes on knot diagrams with listed crossing parameters

A knot diagram passes through its crossings at finitely many points of the parametrizing circle.
When these points are listed in increasing order within one period, as the values of a strictly
increasing map `p : Fin m → ℝ`, placing a raw code on the diagram amounts to a table that sends
each dart of the raw code to the index of its parameter, and the conditions of
`Diagram.RawPD.IsMarking` become conditions on this table.  A raw code with such a table is
planar, since a raw code marked on a plane diagram is.

## Main results

* `Diagram.RawPD.isMarking_of_slots`: a table of indices satisfying these conditions is a marking.
* `Diagram.RawPD.exists_isProjectionOf_isMarking_of_slots`: the same for the vertical projection
  of a knot in `ℝ³` given by three coordinate functions, with all conditions stated for these
  functions.
* `Diagram.RawPD.isPlanar_of_slots`: under these conditions the raw code is planar.
-/

open scoped Manifold ContDiff

open Real

namespace Diagram

namespace RawPD

variable {m : ℕ}

/-- Parameters listed in increasing order within one period are different points of the
circle. -/
theorem slot_eq_of_sameParam {p : Fin m → ℝ} (hp : StrictMono p)
    (hw : ∀ i j, p i - p j < 2 * π) {i j : Fin m}
    (h : SameParam (0 : Fin 1) 0 (p i) (p j)) : i = j := by
  obtain ⟨-, k, hk⟩ := h
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  have h1 : (k : ℝ) < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := hw i j
    nlinarith
  have h2 : (-1 : ℝ) < k := by
    by_contra hc
    rw [not_lt] at hc
    have := hw j i
    nlinarith
  have h3 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [h3] at hk
  exact hp.injective (by simpa [sub_eq_zero] using hk)

/-- No listed parameter lies, modulo the period, strictly between two consecutive ones. -/
theorem not_sameParam_of_between {p : Fin m → ℝ} (hp : StrictMono p)
    (hw : ∀ i j, p i - p j < 2 * π) {i j l : Fin m}
    (hij : j.val = i.val + 1 ∨ (i.val + 1 = m ∧ j.val = 0)) {u : ℝ}
    (h1 : p i < u) (h2 : (u < p j ∧ j.val = i.val + 1) ∨ (u < p j + 2 * π ∧ j.val = 0)) :
    ¬ SameParam (0 : Fin 1) 0 u (p l) := by
  rintro ⟨-, k, hk⟩
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  have hu : u = p l + k * (2 * π) := by linarith
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have := hw l i
    nlinarith
  · subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at hu
    subst hu
    have hil : i < l := hp.lt_iff_lt.1 h1
    rcases h2 with ⟨h2, hj⟩ | ⟨h2, hj⟩
    · have hlj : l < j := hp.lt_iff_lt.1 h2
      have : i.val < l.val := hil
      have : l.val < j.val := hlj
      omega
    · rcases hij with hij | ⟨hij, -⟩
      · omega
      · have : i.val < l.val := hil
        have := l.isLt
        omega
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    rcases h2 with ⟨h2, -⟩ | ⟨h2, hj⟩
    · have := hw j l
      nlinarith
    · have hjl : p j ≤ p l := hp.monotone (Fin.le_def.2 (by omega))
      nlinarith

/-- **A table of parameter indices is a marking.**  Let `D` be a knot diagram and let
`p : Fin m → ℝ` list, in increasing order within one period, parameters such that the diagram
passes through a crossing only at these parameters modulo `2π`.  Let `slot` send every dart of a
raw code `P` with orientation `o` to an index so that: the two darts of a strand have the same index;
the indices of the darts `0` and `1` of a crossing are different and their parameters have the
same image; the strand through the dart `1` is the overcrossing of `P` exactly when the branch at
its parameter is the overcrossing of `D`; the darts `0` and `1` are directed alike exactly when
the tangent vectors at their parameters form a positive pair; different crossings of `P` have
different indices, and every index is used; the dart joined by an arc to a dart along which the
curve leaves has the next index in the cyclic order; and `P` has a crossing and no loops.  Then
the darts of `P`, placed at the parameters of their indices, form a marking of `P` on `D`. -/
theorem isMarking_of_slots {P : RawPD} {o : P.Orientation} {D : PlaneDiagram 1}
    {p : Fin m → ℝ} (hp : StrictMono p) (hw : ∀ i j, p i - p j < 2 * π)
    (hcl : ∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t →
      ∃ i, SameParam (0 : Fin 1) 0 s (p i))
    {slot : P.Dart → Fin m} (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpair : ∀ c, D 0 (p (slot (c, 0))) = D 0 (p (slot (c, 1))) ∧ slot (c, 0) ≠ slot (c, 1))
    (hover : ∀ c, P.oddOver c = true ↔ D.IsOver 0 (p (slot (c, 1))))
    (hsign : ∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D 0) (p (slot (c, 0)))) (deriv (D 0) (p (slot (c, 1)))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsMarking o D (fun _ => 0) (fun d => p (slot d)) := by
  have hne : ∀ c, ¬ SameParam (0 : Fin 1) 0 (p (slot (c, 0))) (p (slot (c, 1))) := fun c h =>
    (hpair c).2 (slot_eq_of_sameParam hp hw h)
  -- a parameter at which the diagram passes through a crossing is a listed one
  have hmem : ∀ u, D 0 u ∈ D.crossings → ∃ l, SameParam (0 : Fin 1) 0 u (p l) := by
    rintro u ⟨i, j, s, t, hs, ht, hst⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    by_cases hus : SameParam (0 : Fin 1) 0 u s
    · obtain ⟨l, hl⟩ := hcl s t (hs.trans ht.symm) hst
      exact ⟨l, hus.trans hl⟩
    · exact hcl u s hs.symm hus
  refine ⟨fun d => ⟨rfl, congrArg p (hopp d)⟩, fun c => ⟨(hpair c).1, hne c⟩, hover, hsign,
    ⟨fun c _ => D.mem_crossings (hpair c).1 (hne c), fun c _ c' _ h => ?_, fun q hq => ?_⟩,
    fun d hd => ?_, ?_⟩
  · have h' : D 0 (p (slot (c, 0))) = D 0 (p (slot (c', 0))) := h
    rcases D.sameParam_or_sameParam (hpair c').1 h' (hne c') with h1 | h1
    · exact hinj c c' (Or.inl (slot_eq_of_sameParam hp hw h1))
    · exact hinj c c' (Or.inr (slot_eq_of_sameParam hp hw h1))
  · obtain ⟨i, j, s, t, hs, ht, hst⟩ := hq
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨l, hl⟩ := hcl s t (hs.trans ht.symm) hst
    obtain ⟨c, hc | hc⟩ := hsurj l
    · refine ⟨c, Set.mem_univ _, ?_⟩
      show D 0 (p (slot (c, 0))) = q
      rw [hc, ← D.apply_eq_of_sameParam hl, hs]
    · refine ⟨c, Set.mem_univ _, ?_⟩
      show D 0 (p (slot (c, 0))) = q
      rw [(hpair c).1, hc, ← D.apply_eq_of_sameParam hl, hs]
  · have hpi : (0 : ℝ) < 2 * π := two_pi_pos
    rcases hedge d hd with hj | ⟨hi, hj⟩
    · have hlt : p (slot d) < p (slot (P.edge d)) := hp (Fin.lt_def.2 (by omega))
      refine ⟨p (slot (P.edge d)) - p (slot d), sub_pos.2 hlt, ⟨rfl, 0, by simp⟩,
        fun θ hθ hcross => ?_⟩
      obtain ⟨l, hl⟩ := hmem _ hcross
      exact not_sameParam_of_between hp hw (Or.inl hj) (by linarith [hθ.1])
        (Or.inl ⟨by linarith [hθ.2], hj⟩) hl
    · have hlt := hw (slot d) (slot (P.edge d))
      refine ⟨p (slot (P.edge d)) + 2 * π - p (slot d), by linarith, ⟨rfl, -1, by
        push_cast
        ring⟩, fun θ hθ hcross => ?_⟩
      obtain ⟨l, hl⟩ := hmem _ hcross
      exact not_sameParam_of_between hp hw (Or.inr ⟨hi, hj⟩) (by linarith [hθ.1])
        (Or.inr ⟨by linarith [hθ.2], hj⟩) hl
  · show P.loops = Nat.card {i : Fin 1 // ∀ t, D i t ∉ D.crossings}
    rw [hloops, eq_comm, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨i, hi⟩ => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hi _ (D.mem_crossings (hpair ⟨0, hcr⟩).1 (hne ⟨0, hcr⟩))

/-- The velocity of a periodic curve at two parameters that differ by a multiple of the period is
the same. -/
theorem deriv_eq_of_sub_eq_int_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : Function.Periodic f T) {s t : ℝ} {k : ℤ} (h : s - t = k * T) :
    deriv f s = deriv f t := by
  have hs : s = t + k * T := by linarith
  have hfun : (fun u => f (u + k * T)) = f := funext fun u => hf.int_mul k u
  rw [hs, ← deriv_comp_add_const, hfun]

/-- **A raw code placed on the projection of a knot given by coordinates.**  Let `L` be a knot in `ℝ³`
with coordinate functions `x`, `y`, `z`, whose planar velocity `(dx, dy)` vanishes nowhere.  Let
`p : Fin m → ℝ` list parameters in increasing order within one period and let `τ` be an
involution of the indices such that two different points of the circle have the same vertical
projection exactly when they are the points of parameters `p i` and `p (τ i)` for some `i`.  Let
the table `ov` tell which of `p i`, `p (τ i)` is the higher point, and let the table `sgn` tell,
for the higher point `p i`, whether the planar velocities at `p i` and `p (τ i)` form a positive
pair, that is whether the crossing is positive.  Finally let `slot` send the darts of a raw code
`P` with orientation `o` to indices, compatibly with `τ`, `ov`, `sgn` and the cyclic order of the
indices as in `Diagram.RawPD.isMarking_of_slots`.  Then the vertical projection of `L` is a plane
diagram, and the darts of `P`, placed at the parameters of their indices, form a marking of `P` on
it. -/
theorem exists_isProjectionOf_isMarking_of_slots
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {x y z dx dy : ℝ → ℝ} (hL : ∀ t, L 0 t = !₂[x t, y t, z t])
    (hdx : ∀ t, HasDerivAt x (dx t) t) (hdy : ∀ t, HasDerivAt y (dy t) t)
    (himm : ∀ t, dx t ≠ 0 ∨ dy t ≠ 0)
    {p : Fin m → ℝ} (hp : StrictMono p) (hw : ∀ i j, p i - p j < 2 * π)
    {τ : Fin m → Fin m} (hτ : ∀ i, τ (τ i) = i)
    (hcl : ∀ s t, x s = x t → y s = y t → ¬ (sin s = sin t ∧ cos s = cos t) →
      ∃ i, (sin s = sin (p i) ∧ cos s = cos (p i)) ∧
        sin t = sin (p (τ i)) ∧ cos t = cos (p (τ i)))
    {ov sgn : Fin m → Bool} (hov' : ∀ i, ov (τ i) = !ov i) (hsgn' : ∀ i, sgn (τ i) = sgn i)
    (hxy : ∀ i, ov i = true → x (p i) = x (p (τ i)) ∧ y (p i) = y (p (τ i)))
    (hov : ∀ i, ov i = true → z (p (τ i)) < z (p i))
    (hsgn : ∀ i, ov i = true →
      (sgn i = true → 0 < dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i))) ∧
        (sgn i = false → dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i)) < 0))
    {P : RawPD} {o : P.Orientation} {slot : P.Dart → Fin m}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = τ (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = ov (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    ∃ D : PlaneDiagram 1, D.IsProjectionOf L ∧
      P.IsMarking o D (fun _ => 0) (fun d => p (slot d)) := by
  have hproj : ∀ t, vertProj (L 0 t) = Witness.planeCurve x y t := fun t => by
    rw [hL]
    rfl
  have hz : ∀ t, L 0 t 2 = z t := fun t => by
    rw [hL]
    rfl
  have hvel : ∀ t, deriv (fun s => vertProj (L 0 s)) t = !₂[dx t, dy t] := fun t => by
    rw [funext hproj]
    exact Witness.deriv_planeCurve (hdx t) (hdy t)
  have hderiv : ∀ t, vertProj (deriv (L 0) t) = !₂[dx t, dy t] := fun t => by
    rw [← deriv_vertProj_comp ((L.contDiff 0).differentiable (by simp) t)]
    exact hvel t
  have hτne : ∀ i, τ i ≠ i := fun i h => by
    have := hov' i
    rw [h] at this
    cases hi : ov i <;> simp [hi] at this
  have hlow : ∀ i, ov i = false → ov (τ i) = true := fun i hi => by rw [hov', hi]; rfl
  -- the two parameters of a double point have the same planar coordinates
  have hxy' : ∀ i, x (p i) = x (p (τ i)) ∧ y (p i) = y (p (τ i)) := fun i => by
    cases hi : ov i
    · have h1 := hxy (τ i) (hlow i hi)
      rw [hτ] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩
    · exact hxy i hi
  -- the sign of the determinant of the planar velocities at the two parameters of a double point
  have hdetpos : ∀ i, (ov i == sgn i) = true →
      0 < dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i)) := fun i hi => by
    cases hi' : ov i
    · have hs : sgn (τ i) = false := by
        rw [hsgn']
        simpa [hi'] using hi
      have h1 := (hsgn (τ i) (hlow i hi')).2 hs
      rw [hτ] at h1
      linarith
    · exact (hsgn i hi').1 (by simpa [hi'] using hi)
  have hdetneg : ∀ i, (ov i == sgn i) = false →
      dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i)) < 0 := fun i hi => by
    cases hi' : ov i
    · have hs : sgn (τ i) = true := by
        rw [hsgn']
        simpa [hi'] using hi
      have h1 := (hsgn (τ i) (hlow i hi')).1 hs
      rw [hτ] at h1
      linarith
    · exact (hsgn i hi').2 (by simpa [hi'] using hi)
  -- the double points of the projection
  have hcl' : ∀ s t, vertProj (L 0 s) = vertProj (L 0 t) → ¬ SameParam (0 : Fin 1) 0 s t →
      ∃ i, SameParam (0 : Fin 1) 0 s (p i) ∧ SameParam (0 : Fin 1) 0 t (p (τ i)) := by
    intro s t h hne
    rw [hproj, hproj, Witness.planeCurve_eq_iff] at h
    obtain ⟨i, hi, hi'⟩ := hcl s t h.1 h.2 fun hst =>
      hne (Witness.sameParam_iff_sin_cos.2 ⟨rfl, hst⟩)
    exact ⟨i, Witness.sameParam_iff_sin_cos.2 ⟨rfl, hi⟩,
      Witness.sameParam_iff_sin_cos.2 ⟨rfl, hi'⟩⟩
  have hsame : ∀ {s t}, SameParam (0 : Fin 1) 0 s t → deriv (L 0) s = deriv (L 0) t := by
    rintro s t ⟨-, k, hk⟩
    exact deriv_eq_of_sub_eq_int_mul (L.periodic 0) hk
  have himm' : ∀ i t, vertProj (deriv (L i) t) ≠ 0 := fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hderiv]
    exact Witness.mk_ne_zero (himm t)
  have htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] := by
    intro i j s t h hne
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨a, ha, hb⟩ := hcl' s t h hne
    rw [hsame ha, hsame hb, hderiv, hderiv]
    refine Witness.linearIndependent_of_planeDet_ne_zero ?_
    rw [Witness.planeDet_mk]
    cases ha' : ov a == sgn a
    · exact (hdetneg a ha').ne
    · exact (hdetpos a ha').ne'
  have htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
    intro i j k s t u h1 h2
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : k = 0 := Subsingleton.elim _ _
    by_cases hst : SameParam (0 : Fin 1) 0 s t
    · exact Or.inl hst
    by_cases htu : SameParam (0 : Fin 1) 0 t u
    · exact Or.inr (Or.inl htu)
    obtain ⟨a, ha, hb⟩ := hcl' s t h1 hst
    obtain ⟨b, hc, hd⟩ := hcl' t u h2 htu
    obtain rfl : τ a = b := slot_eq_of_sameParam hp hw (hb.symm.trans hc)
    rw [hτ] at hd
    exact Or.inr (Or.inr (ha.trans hd.symm))
  have hpair : ∀ c, vertProj (L 0 (p (slot (c, 0)))) = vertProj (L 0 (p (slot (c, 1)))) ∧
      slot (c, 0) ≠ slot (c, 1) := fun c => by
    rw [hproj, hproj, hpartner c, Witness.planeCurve_eq_iff]
    exact ⟨hxy' _, (hτne _).symm⟩
  refine ⟨PlaneDiagram.ofLink L himm' htrans htriple,
    PlaneDiagram.isProjectionOf_ofLink L himm' htrans htriple,
    isMarking_of_slots hp hw (fun s t h hne => (hcl' s t h hne).imp fun i hi => hi.1) hopp hpair
      (fun c => ?_) (fun c => ?_) hinj hsurj hedge hloops hcr⟩
  · have hne : ¬ SameParam (0 : Fin 1) 0 (p (slot (c, 1))) (p (slot (c, 0))) := fun h =>
      (hpair c).2 (slot_eq_of_sameParam hp hw h).symm
    rw [(PlaneDiagram.isProjectionOf_ofLink L himm' htrans htriple).2 0 0 _ _ (hpair c).1.symm hne,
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
  · show o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (fun s => vertProj (L 0 s)) (p (slot (c, 0))))
        (deriv (fun s => vertProj (L 0 s)) (p (slot (c, 1))))
    rw [hvel, hvel, Witness.planeDet_mk, hpartner c]
    have hs := hsign c
    constructor
    · intro h
      exact hdetpos _ (by rw [← hs, h]; simp)
    · intro h
      by_contra hc
      have hf : (ov (slot (c, 0)) == sgn (slot (c, 0))) = false := by
        rw [← hs]
        simpa using hc
      exact lt_asymm h (hdetneg _ hf)

/-- **A raw code with a table of the passages of a knot is planar**: under the hypotheses of
`Diagram.RawPD.exists_isProjectionOf_isMarking_of_slots` the raw code `P` is marked on the vertical
projection of the knot `L`, so it satisfies Euler's formula for the sphere. -/
theorem isPlanar_of_slots
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {x y z dx dy : ℝ → ℝ} (hL : ∀ t, L 0 t = !₂[x t, y t, z t])
    (hdx : ∀ t, HasDerivAt x (dx t) t) (hdy : ∀ t, HasDerivAt y (dy t) t)
    (himm : ∀ t, dx t ≠ 0 ∨ dy t ≠ 0)
    {p : Fin m → ℝ} (hp : StrictMono p) (hw : ∀ i j, p i - p j < 2 * π)
    {τ : Fin m → Fin m} (hτ : ∀ i, τ (τ i) = i)
    (hcl : ∀ s t, x s = x t → y s = y t → ¬ (sin s = sin t ∧ cos s = cos t) →
      ∃ i, (sin s = sin (p i) ∧ cos s = cos (p i)) ∧
        sin t = sin (p (τ i)) ∧ cos t = cos (p (τ i)))
    {ov sgn : Fin m → Bool} (hov' : ∀ i, ov (τ i) = !ov i) (hsgn' : ∀ i, sgn (τ i) = sgn i)
    (hxy : ∀ i, ov i = true → x (p i) = x (p (τ i)) ∧ y (p i) = y (p (τ i)))
    (hov : ∀ i, ov i = true → z (p (τ i)) < z (p i))
    (hsgn : ∀ i, ov i = true →
      (sgn i = true → 0 < dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i))) ∧
        (sgn i = false → dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i)) < 0))
    {P : RawPD} {o : P.Orientation} {slot : P.Dart → Fin m}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = τ (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = ov (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsPlanar := by
  obtain ⟨D, -, hP⟩ := exists_isProjectionOf_isMarking_of_slots L hL hdx hdy himm hp hw hτ hcl
    hov' hsgn' hxy hov hsgn hopp hpartner hover hsign hinj hsurj hedge hloops hcr
  exact hP.isPlanar

end RawPD

end Diagram
