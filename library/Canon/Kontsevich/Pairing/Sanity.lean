/-
Tests for `Canon.Kontsevich.Pairing`: the pairings of a Morse knot on a component and the chord
diagram of a pairing, on the round unknot, on the hump and against the Kontsevich integral.
-/
import Canon.Kontsevich.Pairing
import Canon.Lemmas.Kontsevich.Pairing.Sum
import Canon.Lemmas.Kontsevich.Pairing.BasePoint
import Canon.Lemmas.Kontsevich.Pairing.Round
import Canon.Lemmas.Kontsevich.HumpCount
import Canon.Lemmas.Kontsevich.HumpCross
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.Knot.Morse

/-!
# Tests for the pairings of a Morse knot

* First properties: at each point of the component a pair consists of two distinct points of the
  knot at the height `t_j`; a Morse knot has exactly one pairing without pairs; the circle of
  the horizontal plane, which is not a Morse knot, has no pairing.
* The point that names the component is harmless: the pairings at two points of one component
  correspond, with the same pairs and the same class `D_P`.
* The link with the Kontsevich integral: the pairs of a pairing are horizontal chords of the
  knot, a pairing is determined by its chords at one point of the component, every choice of a
  chord at each level of a point comes from a pairing, there are finitely many pairings, as many
  as such choices, and the integrand of the Kontsevich integral at a point of the component is
  the sum over the pairings `P` on the component of the weight of `P` times `D_P`.
* The chord diagram: `D_P` is the class of the diagram of the chords of `P` at any point of the
  component, it has degree `m`, and it is the unit for the empty pairing.
* The round unknot `s ↦ (cos s, 0, sin s)`: at a decreasing sequence of `m` levels in `(-1, 1)`
  there is exactly one pairing, the one of the branches `± √(1 - t²)`; its `D_P` is zero for
  `m ≥ 1`; there is no pairing at increasing levels, at the critical value `1` or above it.
* The hump: on the component of two levels `t₂ < t₁` there are `36`, `6` or `1` pairings, for
  both levels above the local minimum `1/2`, only the upper one, or none; at one level `6` or
  `1`; of the `36` pairings, `16` have for `D_P` the class of two crossing chords, which is not
  zero, and the others have `D_P = 0`.
-/

namespace Kontsevich

namespace PairingSanity

open scoped Manifold

open ChordDiagram Invariance

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
  {τ : Fin m → ℝ}

/-! ### First properties -/

/-- At a point of the component, the pair number `j` of a pairing consists of two distinct
points of the knot at the height `t_j`. -/
theorem pair_spec (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ)
    (j : Fin m) :
    ¬ (P.pair σ j).IsDiag ∧
      ∀ z ∈ P.pair σ j, ∃ s : ℝ, K.height 0 s = σ.1 j ∧ integral.planar K 0 s = z := by
  refine ⟨P.not_isDiag j ⟨σ.1 j, σ.1, σ.2, rfl⟩, fun z hz => ?_⟩
  obtain ⟨f, hf, rfl⟩ := Sym2.mem_map.1 hz
  exact P.isPoint_of_mem j f hf ⟨σ.1 j, σ.1, σ.2, rfl⟩

/-- A Morse knot has exactly one pairing without pairs, the empty one: the case `m = 0`, which
gives the term of degree zero of the Kontsevich integral. -/
theorem card_pairing_zero (hK : K.IsMorse) (τ : Fin 0 → ℝ) : Nat.card (Pairing K τ) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun P Q => Pairing.ext (funext fun j => j.elim0)⟩, ⟨?_⟩⟩
  exact
    { isMorse := hK
      mem_levels := ⟨Subsingleton.strictAnti _, fun j => j.elim0⟩
      branches := fun j => j.elim0
      continuous_of_mem := fun j => j.elim0
      isPoint_of_mem := fun j => j.elim0
      not_isDiag := fun j => j.elim0 }

/-- The circle of the horizontal plane is not a Morse knot, every point of it being critical for
the height: it has no pairing, not even the empty one. -/
theorem isEmpty_pairing_unknot (τ : Fin 0 → ℝ) : IsEmpty (Pairing Knot.unknot τ) :=
  ⟨fun P => Knot.not_isMorse_unknot P.isMorse⟩

/-! ### The point that names the component -/

/-- The point that names the component is harmless: the pairings at two points `τ` and `σ` of
one component correspond, and corresponding pairings have the same class `D_P` and the same
pairs at every point of the component. -/
theorem exists_equiv_of_mem {σ : Fin m → ℝ}
    (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ) :
    ∃ e : Pairing K τ ≃ Pairing K σ, ∀ P : Pairing K τ, (e P).diagram = P.diagram ∧
      ∀ (ρ : Fin m → ℝ) (h : ρ ∈ connectedComponentIn (integral.levels K m) τ)
        (h' : ρ ∈ connectedComponentIn (integral.levels K m) σ) (j : Fin m),
        (e P).pair ⟨ρ, h'⟩ j = P.pair ⟨ρ, h⟩ j :=
  ⟨Pairing.equivOfMem hσ, fun P =>
    ⟨P.diagram_ofMem hσ, fun _ h h' j => P.pair_ofMem hσ h h' j⟩⟩

/-! ### The link with the Kontsevich integral -/

/-- The two points of a pair of a pairing, at a point of the component, are the feet of a
horizontal chord of the knot at the height `t_j`, in the sense of the Kontsevich integral. -/
theorem isChord_chord (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ)
    (j : Fin m) : integral.IsChord K (σ.1 j) (P.chord σ j) :=
  P.isChord_chord σ j

/-- The feet of the chord of a pair are the parameters of the two points of the pair: the
complex coordinates of the knot at the two feet of the chord make the pair. -/
theorem planar_chord (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ)
    (j : Fin m) :
    s(integral.planar K 0 (P.chord σ j).1.2, integral.planar K 0 (P.chord σ j).2.2) =
      P.pair σ j :=
  P.planar_chord σ j

/-- A pairing is determined by its chords at one point of the component: the branches are
continuous. -/
theorem eq_of_chord_eq (P Q : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ)
    (h : ∀ j, P.chord σ j = Q.chord σ j) : P = Q :=
  Pairing.chord_injective P Q σ h

/-- Every choice of a horizontal chord of a Morse knot at each level of a point of the component
of a decreasing sequence of regular levels comes from a pairing. -/
theorem exists_chord_eq (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ)
    {Q : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ)} (hQ : ∀ j, integral.IsChord K (σ.1 j) (Q j)) :
    ∃ P : Pairing K τ, ∀ j, P.chord σ j = Q j :=
  Pairing.exists_chord_eq hK hτ σ hQ

/-- A knot has finitely many pairings at a sequence of heights. -/
theorem finite_pairing (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1) {m : ℕ} (τ : Fin m → ℝ) : Finite (Pairing K τ) :=
  Pairing.finite K τ

/-- The number of pairings of a Morse knot on the component of a decreasing sequence of regular
levels is the number of choices of a horizontal chord at each level of a point of the component:
the integrand of the Kontsevich integral has one summand for each pairing. -/
theorem card_pairing (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ) :
    Nat.card (Pairing K τ) =
      {Q : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
        ∀ j, integral.IsChord K (σ.1 j) (Q j)}.ncard :=
  Pairing.card_eq hK hτ σ

/-- The integrand of the coefficient of a chord diagram `D` in the Kontsevich integral of a Morse
knot, at a point of a component, is the sum over the pairings on the component whose chords make
the diagram `D` of the weights `(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')` of their chords. -/
theorem integrand_eq_finsum (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ) (D : OnCircles 1) :
    integral.integrand K m D σ.1 =
      ∑ᶠ (P : Pairing K τ)
        (_ : ofEndpoints (fun j b => bif b then (P.chord σ j).2 else (P.chord σ j).1) = D),
        integral.weight K (P.chord σ) :=
  Pairing.integrand_eq_finsum hK hτ σ D

/-- The integrand of the Kontsevich integral of a Morse knot on a component: the sum over the
chord diagrams `D` of the integrand of the coefficient of `D` times the class of `D` is the sum
over the pairings `P` on the component of the weight of `P` times `D_P`. -/
theorem finsum_integrand_smul (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ) :
    ∑ᶠ D : OnCircles 1, integral.integrand K m D σ.1 • ReducedSpace.of ℂ D =
      ∑ᶠ P : Pairing K τ, integral.weight K (P.chord σ) • P.diagram :=
  Pairing.finsum_integrand_smul hK hτ σ

/-! ### The chord diagram of a pairing -/

/-- The class `D_P` is the class of the chord diagram of the chords of `P` at any point of the
component: the diagram stays the same as the heights move within the component. -/
theorem diagram_eq (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ) :
    P.diagram = ReducedSpace.of ℂ
      (ofEndpoints fun j b => bif b then (P.chord σ j).2 else (P.chord σ j).1) :=
  P.diagram_eq σ

/-- The class `D_P` of a pairing with `m` pairs has degree `m`. -/
theorem diagram_mem_degree (P : Pairing K τ) : P.diagram ∈ ReducedSpace.degree ℂ 1 m :=
  Submodule.subset_span ⟨_, order_ofEndpoints _, rfl⟩

/-- The class `D_P` of a pairing without pairs is the unit, the class of the diagram without
chords. -/
theorem diagram_of_isEmpty {τ : Fin 0 → ℝ} (P : Pairing K τ) : P.diagram = 1 := by
  rw [ReducedSpace.one_eq_of, Pairing.diagram, Pairing.diagramAt, ofEndpoints_zero]

/-- The class `D_P` of a pairing with two pairs is the class of the diagram of two crossing
chords or zero. -/
theorem diagram_eq_cross_or_zero {τ : Fin 2 → ℝ} (P : Pairing K τ) :
    P.diagram = ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∨ P.diagram = 0 := by
  have key : ∀ D ∈ OnCircles.ofOrder 1 2,
      D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∨ D.HasIsolatedChord := by decide
  rcases key _ (OnCircles.mem_ofOrder.2 (order_ofEndpoints fun j b =>
    bif b then (P.chord ⟨τ, mem_connectedComponentIn P.mem_levels⟩ j).2
      else (P.chord ⟨τ, mem_connectedComponentIn P.mem_levels⟩ j).1)) with h | h
  · exact Or.inl (congrArg (ReducedSpace.of ℂ) h)
  · exact Or.inr (ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ h)

/-! ### The round unknot -/

/-- The pairing of the round unknot at a decreasing sequence of `m` levels strictly between
`-1` and `1`: at each level the pair of the two branches `t ↦ √(1 - t²)` and `t ↦ -√(1 - t²)`
of the circle. -/
noncomputable def roundPairing (hτ : τ ∈ integral.levels roundUnknot m) :
    Pairing roundUnknot τ where
  isMorse := isMorse_roundUnknot
  mem_levels := hτ
  branches _ := s(fun t => ((halfChord t : ℝ) : ℂ), fun t => ((-halfChord t : ℝ) : ℂ))
  continuous_of_mem j z hz := by
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact Complex.continuous_ofReal.comp (continuous_halfChord.comp continuous_subtype_val)
    · exact Complex.continuous_ofReal.comp
        (continuous_halfChord.comp continuous_subtype_val).neg
  isPoint_of_mem j z hz t := by
    have ht := lt_of_mem_eval_image_roundUnknot t.2
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact exists_roundUnknot_halfChord ht.1 ht.2
    · exact exists_roundUnknot_neg_halfChord ht.1 ht.2
  not_isDiag j t := by
    have ht := lt_of_mem_eval_image_roundUnknot t.2
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
    intro h
    have h' : halfChord t.1 = -halfChord t.1 := Complex.ofReal_injective h
    linarith [halfChord_pos ht.1 ht.2]

/-- Every pairing of the round unknot chooses, at the height `t_j` of a point of the component,
the two points `√(1 - t_j²)` and `-√(1 - t_j²)` of the circle. -/
theorem pair_roundUnknot (P : Pairing roundUnknot τ)
    (σ : connectedComponentIn (integral.levels roundUnknot m) τ) (j : Fin m) :
    P.pair σ j = s(((halfChord (σ.1 j) : ℝ) : ℂ), ((-halfChord (σ.1 j) : ℝ) : ℂ)) := by
  obtain ⟨hd, hp⟩ := pair_spec P σ j
  obtain ⟨⟨z, z'⟩, hzz⟩ := Sym2.mk_surjective (P.pair σ j)
  have hzz' : P.pair σ j = s(z, z') := hzz.symm
  rw [hzz'] at hd hp ⊢
  rw [Sym2.mk_isDiag_iff] at hd
  rcases eq_halfChord_or_of_roundUnknot (hp z (Sym2.mem_mk_left z z')) with h1 | h1 <;>
    rcases eq_halfChord_or_of_roundUnknot (hp z' (Sym2.mem_mk_right z z')) with h2 | h2
  · exact absurd (h1.trans h2.symm) hd
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]
  · exact absurd (h1.trans h2.symm) hd

/-- The round unknot has at most one pairing at a sequence of heights: a switch of the two
branches at some height is not continuous. -/
theorem subsingleton_pairing_roundUnknot (τ : Fin m → ℝ) :
    Subsingleton (Pairing roundUnknot τ) := by
  refine ⟨fun P Q => ?_⟩
  have hτ : τ ∈ connectedComponentIn (integral.levels roundUnknot m) τ :=
    mem_connectedComponentIn P.mem_levels
  refine Pairing.chord_injective P Q ⟨τ, hτ⟩ fun j => ?_
  obtain ⟨h1, h2⟩ := (isRegularLevel_roundUnknot_iff _).1 (P.mem_levels.2 j)
  rw [eq_of_isChord_roundUnknot h1 h2 (P.isChord_chord ⟨τ, hτ⟩ j),
    eq_of_isChord_roundUnknot h1 h2 (Q.isChord_chord ⟨τ, hτ⟩ j)]

/-- The number of pairings of the round unknot at a decreasing sequence of `m` levels strictly
between `-1` and `1` is one. -/
theorem card_pairing_roundUnknot (hτ : τ ∈ integral.levels roundUnknot m) :
    Nat.card (Pairing roundUnknot τ) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨subsingleton_pairing_roundUnknot τ, ⟨roundPairing hτ⟩⟩

/-- The class `D_P` of a pairing of the round unknot with at least one pair is zero: the chords
of a circle in a vertical plane do not cross, so one of them is isolated. -/
theorem diagram_roundUnknot (hm : 0 < m) (P : Pairing roundUnknot τ) : P.diagram = 0 := by
  refine ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ ?_
  have hreg : ∀ j, -1 < τ j ∧ τ j < 1 := fun j =>
    (isRegularLevel_roundUnknot_iff _).1 (P.mem_levels.2 j)
  exact roundUnknot_pairing_hasIsolatedChord hm τ P.mem_levels.1 hreg
    (P.chord ⟨τ, mem_connectedComponentIn P.mem_levels⟩) fun j =>
      eq_of_isChord_roundUnknot (hreg j).1 (hreg j).2
        (P.isChord_chord ⟨τ, mem_connectedComponentIn P.mem_levels⟩ j)

/-- The round unknot has no pairing at the two heights `0 < 1/2` taken in increasing order: the
heights of a pairing decrease. -/
theorem isEmpty_pairing_roundUnknot_increasing :
    IsEmpty (Pairing roundUnknot ![(0 : ℝ), 1 / 2]) := by
  refine ⟨fun P => ?_⟩
  have h := P.mem_levels.1 (show (0 : Fin 2) < 1 by decide)
  norm_num at h

/-- The round unknot has no pairing at its greatest height `1`, a critical value, nor at the
height `2`, which lies above the knot. -/
theorem isEmpty_pairing_roundUnknot_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    IsEmpty (Pairing roundUnknot fun _ : Fin 1 => t) :=
  ⟨fun P => absurd ((isRegularLevel_roundUnknot_iff t).1 (P.mem_levels.2 0)).2 (not_lt.2 ht)⟩

/-! ### The hump -/

/-- A sequence of two regular levels of the hump. -/
theorem mem_levels_hump_two {t₁ t₂ : ℝ} (h1 : -3 / 2 < t₂) (h12 : t₂ < t₁) (h2 : t₁ < 3 / 4)
    (hne₁ : t₁ ≠ 1 / 2) (hne₂ : t₂ ≠ 1 / 2) : ![t₁, t₂] ∈ integral.levels hump 2 := by
  refine ⟨(strictAnti_fin_two_iff _).2 h12, fun j => ?_⟩
  fin_cases j
  · exact (humpHeight_regular_iff' t₁).2 ⟨h1.trans h12, h2, hne₁⟩
  · exact (humpHeight_regular_iff' t₂).2 ⟨h1, h12.trans h2, hne₂⟩

/-- The numbers of pairings of the hump on the component of two regular levels `t₂ < t₁`: `36`
when both lie above the local minimum `1/2`, where a level meets the hump in four points, `6`
when only the upper one does, and `1` when both lie below it. -/
theorem card_pairing_hump_two {t₁ t₂ : ℝ} (h1 : -3 / 2 < t₂) (h12 : t₂ < t₁) (h2 : t₁ < 3 / 4)
    (hne₁ : t₁ ≠ 1 / 2) (hne₂ : t₂ ≠ 1 / 2) :
    Nat.card (Pairing hump ![t₁, t₂]) =
      if 1 / 2 < t₂ then 36 else if 1 / 2 < t₁ then 6 else 1 := by
  have hτ := mem_levels_hump_two h1 h12 h2 hne₁ hne₂
  rw [Pairing.card_eq isMorse_hump hτ ⟨_, mem_connectedComponentIn hτ⟩]
  exact ncard_humpPairings_two h1 h12 h2 hne₁ hne₂

/-- The numbers of pairings of the hump on the component of one regular level: `6` above the
local minimum `1/2` and `1` below it. -/
theorem card_pairing_hump_one {t : ℝ} (h1 : -3 / 2 < t) (h2 : t < 3 / 4) (hne : t ≠ 1 / 2) :
    Nat.card (Pairing hump fun _ : Fin 1 => t) = if 1 / 2 < t then 6 else 1 := by
  have hτ : (fun _ : Fin 1 => t) ∈ integral.levels hump 1 :=
    ⟨Subsingleton.strictAnti _, fun _ => (humpHeight_regular_iff' t).2 ⟨h1, h2, hne⟩⟩
  rw [Pairing.card_eq isMorse_hump hτ ⟨_, mem_connectedComponentIn hτ⟩]
  have h := ncard_humpPairings (fun _ : Fin 1 => t) fun _ => ⟨h1, h2, hne⟩
  rw [Fin.prod_univ_one] at h
  exact h

/-- The hump has no pairing at its local minimum value `1/2`, a critical value of the height. -/
theorem isEmpty_pairing_hump_half : IsEmpty (Pairing hump fun _ : Fin 1 => (1 / 2 : ℝ)) :=
  ⟨fun P => ((humpHeight_regular_iff' (1 / 2)).1 (P.mem_levels.2 0)).2.2 rfl⟩

/-- Of the `36` pairings of the hump on the component of two levels `t₂ < t₁` above the local
minimum, exactly `16` have for `D_P` the class of the diagram of two crossing chords. -/
theorem card_diagram_eq_cross_hump {t₁ t₂ : ℝ} (h1 : 1 / 2 < t₂) (h12 : t₂ < t₁)
    (h2 : t₁ < 3 / 4) :
    Nat.card {P : Pairing hump ![t₁, t₂] //
      P.diagram = ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))} = 16 := by
  have hcode : IsCode (k := 1) ![[0, 1, 0, 1]] := by decide
  have hτ := mem_levels_hump_two (by linarith) h12 h2 (by linarith) (by linarith)
  set σ : connectedComponentIn (integral.levels hump 2) ![t₁, t₂] :=
    ⟨_, mem_connectedComponentIn hτ⟩ with hσdef
  have hiff : ∀ P : Pairing hump ![t₁, t₂],
      P.diagram = ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] hcode) ↔
        P.diagramAt σ = OnCircles.mk ![[0, 1, 0, 1]] hcode := by
    intro P
    have key : ∀ D ∈ OnCircles.ofOrder 1 2,
        D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∨ D.HasIsolatedChord := by decide
    constructor
    · intro h
      rcases key _ (OnCircles.mem_ofOrder.2 (order_ofEndpoints
        fun j b => bif b then (P.chord σ j).2 else (P.chord σ j).1)) with h' | h'
      · exact h'
      · rw [P.diagram_eq σ] at h
        have h0 : ReducedSpace.of ℂ (P.diagramAt σ) = 0 :=
          ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ h'
        exact absurd (h.symm.trans h0) (ReducedSpace.of_cross_ne_zero ℂ hcode)
    · intro h
      rw [P.diagram_eq σ, h]
  have himg : (fun P : Pairing hump ![t₁, t₂] => P.chord σ) ''
      {P | P.diagram = ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] hcode)} =
      humpPairing ![t₁, t₂] '' (humpCrossing : Set ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) := by
    rw [← humpPairings_eq (τ := ![t₁, t₂]) h1 h12 h2 hcode]
    ext Q
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.isChord_chord σ, (hiff P).1 hP⟩
    · rintro ⟨hQ, hD⟩
      obtain ⟨P, hP⟩ := Pairing.exists_chord_eq isMorse_hump hτ σ hQ
      refine ⟨P, (hiff P).2 ?_, funext hP⟩
      rw [← hD, Pairing.diagramAt]
      congr 1
      funext j b
      rw [hP j]
  have hinj : Function.Injective (fun P : Pairing hump ![t₁, t₂] => P.chord σ) :=
    fun P Q h => Pairing.chord_injective P Q σ fun j => congrFun h j
  have hcard : Nat.card {P : Pairing hump ![t₁, t₂] //
      P.diagram = ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] hcode)} =
      Set.ncard {P : Pairing hump ![t₁, t₂] |
        P.diagram = ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] hcode)} :=
    Nat.card_coe_set_eq _
  rw [hcard, ← Set.ncard_image_of_injective _ hinj, himg,
    Set.ncard_image_of_injective _ (humpPairing_injective (τ := ![t₁, t₂]) h1 h12 h2),
    Set.ncard_coe_finset]
  decide

/-- The class of the diagram of two crossing chords, which is `D_P` for `16` pairings of the
hump, is not zero, so that `D_P` tells these pairings from the other `20` on the component. -/
theorem of_cross_ne_zero :
    ReducedSpace.of ℂ (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)) ≠ 0 :=
  ReducedSpace.of_cross_ne_zero ℂ _

end PairingSanity

end Kontsevich
