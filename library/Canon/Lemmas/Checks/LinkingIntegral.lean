/-
The linking number of two components of a Morse link as an integral over the heights.
-/
import Canon.Lemmas.Kontsevich.LinkingCoefficient
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo

/-!
# The linking number as an integral over the heights

The horizontal planes cut two components of a Morse link into strands `(z(t), t)` and `(w(t), t)`.
The linking number, which is defined by the double integral of Gauss, is also the simple integral

`(2πi)⁻¹ ∫ ∑ (-1)^↓ d(z - w) / (z - w)`

over the heights `t`, with a summand for each strand of the one and each strand of the other
component that pass the height `t`, and with `↓` of the two strands running downwards
(Chmutov, Duzhin and Mostovoy, §8.1.2).  It is the coefficient of the chord between the two
components in the Kontsevich integral.

## Main results

* `Checks.LinkingIntegral.linkingNumber_eq_integral`: the formula for the linking number.
* `Checks.LinkingIntegral.coefficient_chord`: the linking number as a coefficient of the Kontsevich
  integral.
-/

open ChordDiagram Kontsevich MeasureTheory Jacobi
open scoped Manifold

noncomputable section

namespace Checks.LinkingIntegral

variable {n : ℕ} {a b : Fin n}

/-! ### Diagrams with one chord -/

/-- The diagram of one chord from the circle `a` to the circle `b`. -/
def chord (a b : Fin n) : OnCircles n :=
  ofEndpoints fun (_ : Fin 1) t => bif t then (b, (0 : ℝ)) else (a, 0)

/-- The diagram `chord a b` has one chord. -/
theorem order_chord (a b : Fin n) : (chord a b).order = 1 :=
  order_ofEndpoints _

/-- One chord gives the diagram `chord a b` if and only if it has the feet of this diagram. -/
theorem ofEndpoints_eq_chord_iff (e : Fin 1 → Bool → Fin n × ℝ) :
    ofEndpoints e = chord a b ↔ TangleSpace.chordFeet (e 0 false).1 (e 0 true).1 =
      TangleSpace.chordFeet a b := by
  constructor
  · intro h
    unfold chord ofEndpoints at h
    obtain ⟨r, f, -, hf⟩ := (OnCircles.mk_eq_mk_iff _ _).1 h
    funext c
    have hlen := congrArg List.length (hf c)
    rw [endpointWords_one, endpointWords_one, List.length_map, List.length_rotate,
      List.length_replicate, List.length_replicate] at hlen
    simpa [TangleSpace.chordFeet, eq_comm] using hlen
  · intro h
    have hw : endpointWords e = endpointWords fun (_ : Fin 1) t =>
        bif t then (b, (0 : ℝ)) else (a, 0) := by
      funext c
      have hc := congrFun h c
      rw [endpointWords_one, endpointWords_one]
      congr 1
      simpa [TangleSpace.chordFeet, eq_comm] using hc
    unfold chord ofEndpoints
    congr 1

/-- Each diagram with one chord is the diagram of a chord between two circles. -/
theorem exists_eq_chord {D : OnCircles n} (h : D.order = 1) : ∃ i j, D = chord i j := by
  obtain ⟨m, e, -, -, rfl⟩ := exists_ofEndpoints_eq D
  obtain rfl : m = 1 := (order_ofEndpoints e).symm.trans h
  exact ⟨_, _, (ofEndpoints_eq_chord_iff e).2 rfl⟩

/-- The feet of a chord are known from their numbers on the circles. -/
theorem chordFeet_eq_iff {i j : Fin n} : TangleSpace.chordFeet i j = TangleSpace.chordFeet a b ↔
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    by_cases hi : i = a
    · subst hi
      exact Or.inl ⟨rfl, by simpa [TangleSpace.chordFeet] using congrFun h j⟩
    · have h1 := congrFun h a
      obtain rfl : a = j := by
        by_contra hj
        simp [TangleSpace.chordFeet, Ne.symm hi, hj] at h1
        omega
      exact Or.inr ⟨by simpa [TangleSpace.chordFeet, hi] using congrFun h i, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact funext fun c => add_comm _ _

/-! ### The coefficients of degree one -/

/-- The functional that counts the chords from `a` to `b`, on the unframed diagrams. -/
def chordValue (a b : Fin n) : ReducedSpace ℂ n →ₗ[ℂ] ℂ :=
  (feetValue ℂ (Aarhus.crossValue a b)).comp (unframedSection ℂ n)

/-- The functional is `1` at the chord from `a` to `b` and `0` at the other chords. -/
theorem chordValue_of (hab : a ≠ b) {D : OnCircles n} (h : D.order = 1)
    [Decidable (D = chord a b)] : chordValue a b (ReducedSpace.of ℂ D) =
      if D = chord a b then 1 else 0 := by
  obtain ⟨i, j, rfl⟩ := exists_eq_chord h
  have h1 : chordValue a b (ReducedSpace.of ℂ (chord i j)) =
      feetValue ℂ (Aarhus.crossValue a b) (deframe ℂ n (Space.of ℂ (chord i j))) :=
    congrArg (feetValue ℂ (Aarhus.crossValue a b)) (unframedSection_toReduced ℂ (Space.of ℂ _))
  rw [h1, feetValue_deframe ℂ (Aarhus.crossValue_eq_zero_of_two_le hab)]
  have hw := isCode_endpointWords fun (_ : Fin 1) t => bif t then (j, (0 : ℝ)) else (i, 0)
  have h2 : Space.of ℂ (chord i j) = Space.ofWords ℂ _ := (Space.ofWords_of_isCode ℂ hw).symm
  rw [h2, feetValue_ofWords ℂ _ hw]
  refine if_congr (Iff.trans (Eq.congr_left ?_) (ofEndpoints_eq_chord_iff _).symm) rfl rfl
  funext c
  rw [endpointWords_one, List.length_replicate]
  simp [TangleSpace.chordFeet, eq_comm]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The term of degree one, as a finite sum. -/
theorem term_one : integral.term L 1 = ∑ D ∈ OnCircles.ofOrder n 1,
    integral.coefficient L 1 D • ReducedSpace.of ℂ D := by
  unfold integral.term
  rw [← finsum_mem_coe_finset]
  refine finsum_congr fun D => finsum_congr_Prop (propext ?_) fun _ => rfl
  exact OnCircles.mem_ofOrder.symm

/-- On a Morse link the corrections of the final Kontsevich integral begin in degree two. -/
theorem finalIntegral_apply_one (hL : L.IsMorse) :
    (finalIntegral L 1 : ReducedSpace ℂ n) = integral.term L 1 := by
  rw [finalIntegral_of_isMorse hL]
  unfold finalIntegral.ofMorse
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h0, -, -⟩ := Invariance.pow_apply_of_low
      (inverse_apply_of_low (integral_knot_apply_zero hump) (integral_knot_apply_one hump)).1
      inverse_integral_hump_apply_of_low (finalIntegral.numMaxima L i)
    have h1 : ∀ x : ReducedSpace.degree ℂ 1 1, (x : ReducedSpace ℂ 1) = 0 := fun x => by
      refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ x.2)
      rintro _ ⟨D, hD, rfl⟩
      exact ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (hasIsolatedChord_of_order_eq_one hD)
    rw [List.foldr_cons, Completed.connectedSum_apply, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0, h1, ReducedSpace.one_eq_of,
      ReducedSpace.connectedSum_of_empty, map_zero, LinearMap.zero_apply, add_zero]
    exact ih

/-- **The coefficient of a chord between two components is their linking number.** -/
theorem coefficient_chord (hL : L.IsMorse) (hab : a ≠ b) :
    integral.coefficient L 1 (chord a b) = L.linkingNumber a b := by
  classical
  have h := (Aarhus.feetValue_toFramed_finalIntegral_one ⟨L, 0⟩ hab).2
  have h2 : chordValue a b (finalIntegral L 1 : ReducedSpace ℂ n) = L.linkingNumber a b := h
  rw [finalIntegral_apply_one hL, term_one, map_sum] at h2
  rw [← h2, Finset.sum_eq_single (chord a b)]
  · rw [map_smul, chordValue_of hab (order_chord a b), if_pos rfl, smul_eq_mul, mul_one]
  · intro D hD hne
    rw [map_smul, chordValue_of hab (OnCircles.mem_ofOrder.1 hD), if_neg hne, smul_zero]
  · exact fun h => absurd (OnCircles.mem_ofOrder.2 (order_chord a b)) h

/-! ### The integral over the heights -/

variable (L) in
/-- The pairs of a point of the component `a` and a point of the component `b` at the height `t`,
given by their parameters. -/
def pairs (a b : Fin n) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.1 ∧ p.1 < 2 * Real.pi) ∧ (0 ≤ p.2 ∧ p.2 < 2 * Real.pi) ∧
    L.height a p.1 = t ∧ L.height b p.2 = t}

variable (L) in
/-- The coefficient of `dt` in `(-1)^↓ d(z - w) / (z - w)`, for the strand `(z(t), t)` of the
component `a` and the strand `(w(t), t)` of the component `b` through a pair of points. -/
def pairForm (a b : Fin n) (p : ℝ × ℝ) : ℂ :=
  integral.sign L (a, p.1) * integral.sign L (b, p.2) *
    ((integral.slope L (a, p.1) - integral.slope L (b, p.2)) /
      (integral.planar L a p.1 - integral.planar L b p.2))

/-- The sum over the pairs of strands does not depend on the order of the two components. -/
theorem sum_pairs_comm (a b : Fin n) (t : ℝ) :
    ∑ᶠ p ∈ pairs L a b t, pairForm L a b p = ∑ᶠ p ∈ pairs L b a t, pairForm L b a p := by
  refine finsum_mem_eq_of_bijOn Prod.swap ⟨fun p hp => ⟨hp.2.1, hp.1, hp.2.2.2, hp.2.2.1⟩,
    Prod.swap_injective.injOn, fun p hp => ⟨p.swap, ⟨hp.2.1, hp.1, hp.2.2.2, hp.2.2.1⟩, rfl⟩⟩
    fun p _ => ?_
  unfold pairForm
  rw [Prod.fst_swap, Prod.snd_swap, mul_comm (integral.sign L (a, p.1)),
    ← neg_sub (integral.slope L (b, p.2)), ← neg_sub (integral.planar L b p.2), neg_div_neg_eq]

/-- The horizontal chords between two components are the pairs of their points. -/
theorem sum_chords (hab : a ≠ b) (t : ℝ) :
    ∑ᶠ q ∈ {q : (Fin n × ℝ) × (Fin n × ℝ) | integral.IsChord L t q ∧
        TangleSpace.chordFeet q.1.1 q.2.1 = TangleSpace.chordFeet a b},
      integral.sign L q.1 * integral.sign L q.2 * integral.chordForm L q =
    ∑ᶠ p ∈ pairs L a b t, pairForm L a b p := by
  wlog h : a < b generalizing a b
  · have h2 : TangleSpace.chordFeet a b = TangleSpace.chordFeet b a :=
      funext fun c => add_comm _ _
    rw [h2, sum_pairs_comm]
    exact this hab.symm (hab.lt_or_gt.resolve_left h)
  symm
  refine finsum_mem_eq_of_bijOn (fun p => ((a, p.1), (b, p.2))) ⟨fun p hp => ?_, ?_, ?_⟩
    fun p _ => rfl
  · exact ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, Prod.Lex.toLex_lt_toLex.2 (Or.inl h)⟩, rfl⟩
  · intro p _ q _ hpq
    exact Prod.ext (congrArg (fun x => x.1.2) hpq) (congrArg (fun x => x.2.2) hpq)
  · rintro ⟨⟨i, s⟩, j, s'⟩ ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := chordFeet_eq_iff.1 h6
    · exact ⟨(s, s'), ⟨h1, h2, h3, h4⟩, rfl⟩
    · obtain h5 | h5 := Prod.Lex.toLex_lt_toLex.1 h5
      · exact absurd h5 h.asymm
      · exact absurd h5.1.symm hab

/-- Almost every height is regular or passes no point of the component `a`. -/
theorem ae_isRegularLevel (hL : L.IsMorse) (a : Fin n) :
    ∀ᵐ t : ℝ, ∀ s, L.height a s = t → integral.IsRegularLevel L t := by
  have hfin : (⋃ i, L.height i '' {s ∈ Set.Icc 0 (2 * Real.pi) |
      deriv (L.height i) s = 0}).Finite := Set.finite_iUnion fun i => (hL.finite_critical i).image _
  filter_upwards [compl_mem_ae_iff.2 (hfin.measure_zero volume)] with t ht s hs
  have h1 : ∀ i s, L.height i s = t → deriv (L.height i) s ≠ 0 := fun i s h h0 => by
    have hp : Function.Periodic (fun s => (L.height i s, deriv (L.height i) s)) (2 * Real.pi) :=
      fun s => Prod.ext (L.periodic_height i s) (integral.periodic_deriv_height L i s)
    obtain ⟨y, hy, hys⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos s
    obtain ⟨h2, h3⟩ := Prod.mk.inj hys
    exact ht (Set.mem_iUnion.2 ⟨i, y, ⟨⟨hy.1, hy.2.le⟩, h3.symm.trans h0⟩, h2.symm.trans h⟩)
  refine ⟨?_, h1⟩
  obtain ⟨x, hx⟩ : ∃ x, L.height a x < t := by
    by_contra! h
    exact h1 a s hs (IsLocalMin.deriv_eq_zero (.of_forall fun x => hs.trans_le (h x)))
  obtain ⟨y, hy⟩ : ∃ y, t < L.height a y := by
    by_contra! h
    exact h1 a s hs (IsLocalMax.deriv_eq_zero (.of_forall fun x => (h x).trans hs.ge))
  exact ⟨(a, x), (a, y), hx, hy⟩

/-- **The linking number of two components of a Morse link** is the integral over the heights of
`(-1)^↓ d(z - w) / (z - w)`, summed over the pairs of strands and divided by `2πi`. -/
theorem linkingNumber_eq_integral (hL : L.IsMorse) (hab : a ≠ b) : (L.linkingNumber a b : ℂ) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, ∑ᶠ p ∈ pairs L a b t, pairForm L a b p := by
  rw [← coefficient_chord hL hab]
  unfold integral.coefficient
  rw [pow_one]
  congr 1
  have key : ∀ τ : Fin 1 → ℝ,
      (∑ᶠ P ∈ {P : Fin 1 → (Fin n × ℝ) × (Fin n × ℝ) | (∀ j, integral.IsChord L (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = chord a b},
        ∏ j, (integral.sign L (P j).1 * integral.sign L (P j).2 * integral.chordForm L (P j))) =
      ∑ᶠ p ∈ pairs L a b (τ 0), pairForm L a b p := by
    intro τ
    have hset : {P : Fin 1 → (Fin n × ℝ) × (Fin n × ℝ) | (∀ j, integral.IsChord L (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = chord a b} =
        {P | P 0 ∈ {q : (Fin n × ℝ) × (Fin n × ℝ) | integral.IsChord L (τ 0) q ∧
          TangleSpace.chordFeet q.1.1 q.2.1 = TangleSpace.chordFeet a b}} := by
      ext P
      simp only [Set.mem_ofPred_eq, ofEndpoints_eq_chord_iff, Fin.forall_fin_one, cond_false,
        cond_true]
    rw [hset, ← sum_chords hab]
    exact finsum_mem_pairing_one _ fun q =>
      integral.sign L q.1 * integral.sign L q.2 * integral.chordForm L q
  simp only [key]
  have hdom : {τ : Fin 1 → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' {t | integral.IsRegularLevel L t} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_one]
    exact ⟨fun h => h.2, fun h => ⟨Subsingleton.strictAnti τ, h⟩⟩
  rw [hdom]
  refine ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun t => ∑ᶠ p ∈ pairs L a b t, pairForm L a b p)
    {t | integral.IsRegularLevel L t}).trans ?_
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [ae_isRegularLevel hL a] with t ht hn
  rw [show pairs L a b t = ∅ from Set.eq_empty_of_forall_notMem fun p hp => hn (ht p.1 hp.2.2.1),
    finsum_mem_empty]

end Checks.LinkingIntegral

end
