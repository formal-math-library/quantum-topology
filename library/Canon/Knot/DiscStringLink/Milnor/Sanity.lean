/-
Tests for smooth string links and their non-repeating Milnor invariants.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.Knot.DiscStringLink.MilnorOrder
import Canon.Lemmas.Knot.DiscStringLink.MilnorValue
import Canon.Lemmas.Knot.DiscStringLink.MilnorWinding
import Canon.Lemmas.Knot.DiscStringLink.VerticalSlide
import Canon.Lemmas.FurtherProofs.StringLinkSeparation.CylinderInvariant

/-!
# Tests for Milnor's invariants of string links

Examples and non-examples of smooth string links, values of their complements, and values of
Milnor's invariants: the invariant of length two is the number of turns of one string around
the other, `0` for vertical strings and `1` for the twist, and the indices are read in their
order: a string that runs around the first and then around the second has `μ = 1` for the first
order and `0` for the other.  Longitude words of vertical strings and of the twist, uniqueness of
the invariants, and the invariants of a word modulo a higher term.  For string links that lie in
a box the invariants without repeated indices are those of `TangleB.IsStringLink.IsMilnorInvariant`
(`isMilnorInvariant_box_iff`).
-/

noncomputable section

namespace DiscStringLink.MilnorSanity

open Set unitInterval LinkHomotopy LinkHomotopy.Plane
open scoped ContDiff

/-- Example. The twist and all string links in vertical position are smooth string links. -/
theorem isSmoothStringLink_examples :
    IsSmoothStringLink (centres twistPts) twist.curve ∧
      ∀ {n : ℕ} {p : Fin n ↪ openDisc} (γ : DiscStringLink p),
        IsSmoothStringLink (centres p) γ.curve :=
  ⟨isSmoothStringLink_curve twist, fun γ => isSmoothStringLink_curve γ⟩

/-- Non-example. A smooth rising string that comes to rest half way up is no smooth string link,
as it is not immersed. -/
theorem not_isSmoothStringLink_stationary :
    ¬ IsSmoothStringLink (n := 1) (fun _ => 0)
      fun _ s => ((0 : ℂ), 4 * (s - 1 / 2) ^ 3 + 1 / 2) := by
  rintro ⟨-, h, -⟩
  refine h 0 (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  have h1 : HasDerivAt (fun s : ℝ => ((0 : ℂ), 4 * (s - 1 / 2) ^ 3 + 1 / 2))
      ((0 : ℂ), (0 : ℝ)) (1 / 2) :=
    (hasDerivAt_const _ _).prodMk
      ((((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3).const_mul 4).add_const
        (1 / 2)).congr_deriv (by simp))
  exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (by norm_num))

/-- Non-example. A string that meets itself is no smooth string link. -/
theorem not_isSmoothStringLink_selfCrossing :
    ¬ IsSmoothStringLink (n := 1) (fun _ => 0)
      fun _ s => (((s * (1 - s) : ℝ) : ℂ), s * (33 / 8 - 75 / 8 * s + 25 / 4 * s ^ 2)) := by
  rintro ⟨-, -, -, -, h⟩
  have := (h 0 0 (1 / 5) (by norm_num) (4 / 5) (by norm_num)
    (Prod.ext (by norm_num) (by norm_num))).2
  norm_num at this

/-- Non-example. Two strings that meet are no smooth string link. -/
theorem not_isSmoothStringLink_meeting :
    ¬ IsSmoothStringLink ![(0 : ℂ), 1 / 2]
      fun i s => (if i = 0 then 0 else 1 / 2 - 2 * (s : ℂ) * (1 - s), s) := by
  rintro ⟨-, -, -, -, h⟩
  have := (h 0 1 (1 / 2) (by norm_num) (1 / 2) (by norm_num)
    (Prod.ext (by norm_num) rfl)).1
  exact absurd this (by decide)

/-- Non-example. A string that leaves the cylinder is no smooth string link. -/
theorem not_isSmoothStringLink_outside :
    ¬ IsSmoothStringLink (n := 1) (fun _ => 0)
      fun _ s => (((8 * s * (1 - s) : ℝ) : ℂ), s) := by
  rintro ⟨-, -, -, h, -⟩
  have := (h 0 (1 / 2) ⟨by norm_num, by norm_num⟩).1
  norm_num at this

/-- Value. The complement of the twist has the wall and the bottom face away from the end
points, but no point of a string and no point outside the cylinder. -/
theorem complement_twist :
    ((1 : ℂ), (1 / 2 : ℝ)) ∈ complement twist.curve ∧
      (Complex.I, (0 : ℝ)) ∈ complement twist.curve ∧
      ((0 : ℂ), (1 / 2 : ℝ)) ∉ complement twist.curve ∧
      ((2 : ℂ), (1 / 2 : ℝ)) ∉ complement twist.curve ∧
      ((1 : ℂ), (2 : ℝ)) ∉ complement twist.curve := by
  have hwall : ∀ (z : ℂ) (t : ℝ), ‖z‖ = 1 → t ∈ Icc (0 : ℝ) 1 → (z, t) ∈ complement twist.curve :=
    fun z t hz ht => by
      refine ⟨⟨by simp [hz], ht⟩, fun h => ?_⟩
      obtain ⟨i, s, -, e⟩ := mem_iUnion.1 h
      have e1 : (twist.curve i s).1 = z := congrArg Prod.fst e
      rw [← e1] at hz
      fin_cases i
      · simp [curve_twist_zero] at hz
      · simp [curve_twist_one, norm_twistCurve] at hz
  refine ⟨hwall 1 _ (by simp) (by norm_num), hwall _ _ (by simp) (by norm_num), fun h => h.2 ?_,
    fun h => ?_, fun h => ?_⟩
  · exact mem_iUnion.2 ⟨0, 1 / 2, by norm_num, rfl⟩
  · have := h.1.1
    norm_num at this
  · have := h.1.2.2
    norm_num at this

/-- Non-example. The empty sequence has no invariant. -/
theorem not_isMilnorInvariant_nil {n : ℕ} (p : Fin n → ℂ) (b : puncturedDisc p)
    (a : Fin n → C(I, ℂ)) (L : Fin n → ℝ → ℂ × ℝ) (j : Fin n) (μ : ℤ) :
    ¬ IsMilnorInvariant p b a L [] j μ := fun h => h.1 rfl

/-- Property. The longitude has framing zero: the coefficient of its own meridian is `0`. -/
theorem eq_zero_of_isMilnorInvariant_self {n : ℕ} (p : Fin n → ℂ) (b : puncturedDisc p)
    (a : Fin n → C(I, ℂ)) (L : Fin n → ℝ → ℂ × ℝ) (j : Fin n) (μ : ℤ)
    (h : IsMilnorInvariant p b a L [j] j μ) : μ = 0 := by
  obtain ⟨-, w, ⟨-, -, -, e, ι, K, τ, l, -, -, -, -, -, -, -, hw, -⟩, hμ⟩ := h
  have h1 := (magnusSubwordCoeff_singleton j w).trans hw
  exact hμ.symm.trans (congrArg Multiplicative.toAdd h1)

/-- Value. For two vertical strings and the segments from the point `i` of the circle, the
invariant of the first string in the longitude of the second is `0`. -/
theorem isMilnorInvariant_trivial_iff {b : puncturedDisc (centres twistPts)}
    (hb : (b : ℂ) = Complex.I) (μ : ℤ) :
    IsMilnorInvariant (centres twistPts) b
      (fun j => straightArc Complex.I (centres twistPts j)) (trivial twistPts).curve [0] 1 μ ↔
      μ = 0 := by
  have key : ∀ {μ}, IsMilnorInvariant (centres twistPts) b
      (fun j => straightArc Complex.I (centres twistPts j)) (trivial twistPts).curve [0] 1 μ →
      μ = 0 := fun h =>
    eq_turns_of_isMilnorInvariant (fun _ => rfl) (θ := fun _ => 0) continuous_const rfl (k := 0)
      (by simp) (fun s _ => ⟨1 / 2, by norm_num, by
        simp [show (trivial twistPts).curve 1 s = ((twistPts 1 : ℂ), s) from rfl, twistPts_one]⟩)
      hb h
  refine ⟨key, ?_⟩
  rintro rfl
  have ha : IsArcSystem (centres twistPts) (b : ℂ)
      fun j => straightArc Complex.I (centres twistPts j) := by rw [hb]; exact isArcSystem_fromTop
  obtain ⟨μ, h⟩ := exists_isMilnorInvariant b (by rw [hb]; simp) ha (isSmoothStringLink_curve (trivial twistPts))
    (J := [0]) (by simp) 1
  exact key h ▸ h

/-- Value. For the twist, whose second string runs once, positively, around the first, the
invariant of the first string in the longitude of the second is `1`. -/
theorem isMilnorInvariant_twist_iff {b : puncturedDisc (centres twistPts)}
    (hb : (b : ℂ) = Complex.I) (μ : ℤ) :
    IsMilnorInvariant (centres twistPts) b
      (fun j => straightArc Complex.I (centres twistPts j)) twist.curve [0] 1 μ ↔ μ = 1 := by
  have key : ∀ {μ}, IsMilnorInvariant (centres twistPts) b
      (fun j => straightArc Complex.I (centres twistPts j)) twist.curve [0] 1 μ → μ = 1 := fun h =>
    eq_turns_of_isMilnorInvariant isStraight_twist_zero (θ := twistAngle)
      (continuous_const.mul TorusStrand.contDiff_ramp.continuous)
      (by simp [twistAngle, TorusStrand.ramp_of_le]) (k := 1)
      (by simp [twistAngle, TorusStrand.ramp_of_ge (t := 1) (by norm_num)])
      (fun s _ => ⟨1 / 2, by norm_num, by simp [curve_twist_one, twistCurve]⟩) hb h
  refine ⟨key, ?_⟩
  rintro rfl
  have ha : IsArcSystem (centres twistPts) (b : ℂ)
      fun j => straightArc Complex.I (centres twistPts j) := by rw [hb]; exact isArcSystem_fromTop
  obtain ⟨μ, h⟩ := exists_isMilnorInvariant b (by rw [hb]; simp) ha (isSmoothStringLink_curve twist)
    (J := [0]) (by simp) 1
  exact key h ▸ h

/-- Non-example. The invariant separates the twist from two vertical strings. -/
theorem not_isMilnorInvariant_twist_zero {b : puncturedDisc (centres twistPts)}
    (hb : (b : ℂ) = Complex.I) :
    ¬ IsMilnorInvariant (centres twistPts) b
      (fun j => straightArc Complex.I (centres twistPts j)) twist.curve [0] 1 0 := fun h =>
  zero_ne_one ((isMilnorInvariant_twist_iff hb 0).1 h)

/-- Property. Link-homotopic smooth string links have equal non-repeating invariants. -/
theorem eq_of_linkHomotopic {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p} (hb : ‖(b : ℂ)‖ = 1)
    {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a) {L L' : Fin n → ℝ → ℂ × ℝ}
    (hL : IsSmoothStringLink p L) (hL' : IsSmoothStringLink p L') (h : LinkHomotopic p L L')
    {J : List (Fin n)} {j : Fin n} (hJ : (J ++ [j]).Nodup) {μ μ' : ℤ}
    (hμ : IsMilnorInvariant p b a L J j μ) (hμ' : IsMilnorInvariant p b a L' J j μ') : μ = μ' :=
  isMilnorInvariant_eq_of_linkHomotopic hb ha hL hL' h hJ hμ hμ'

/-- Example. For vertical strings the empty word is a longitude of framing zero modulo every
term. -/
theorem isZeroFramedLongitudeWord_trivial {n : ℕ} (p : Fin n ↪ openDisc)
    {b : puncturedDisc (centres p)} (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)}
    (ha : IsArcSystem (centres p) b a) (k : ℕ) (j : Fin n) :
    IsZeroFramedLongitudeWord (centres p) b a (trivial p).curve k j 1 := by
  have hS : ∀ z ∈ puncturedDisc (centres p), ∀ s : I,
      (z, (s : ℝ)) ∈ complement (trivial p).curve := fun z hz s =>
    ⟨⟨hz.1, s.2⟩, fun e => by
      obtain ⟨i, r, -, e⟩ := mem_iUnion.1 e
      exact hz.2 ⟨i, congrArg Prod.fst e⟩⟩
  obtain ⟨e, he⟩ := exists_isMeridianHom ha
  let ι : C(puncturedDisc (centres p), complement (trivial p).curve) :=
    ⟨fun z => ⟨((z : ℂ), 0), hS z z.2 0⟩, by fun_prop⟩
  obtain ⟨K, l, hK, hu, hmem, hl1, hl⟩ := exists_verticalSlide (a j) (ι b)
    (by simp [ι, (ha.2.1 j).1]) fun v hv => hS _ (arc_mem_puncturedDisc ha j hv)
  have hl0 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) = 1 := by
    refine congrArg FundamentalGroup.fromPath (Quotient.sound ⟨
      { toFun := fun q => ⟨((b : ℂ), ((1 : ℝ) - q.1) * ((l q.2 : ℂ × ℝ)).2),
          hS _ b.2 ⟨_, mul_nonneg (sub_nonneg.2 q.1.2.2) (l q.2).2.1.2.1,
            mul_le_one₀ (by linarith [q.1.2.1]) (l q.2).2.1.2.1 (l q.2).2.1.2.2⟩⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun t => Subtype.ext (Prod.ext ?_ (by simp))
        map_one_left := fun t => Subtype.ext (by simp [ι])
        prop' := fun u t ht => ?_ }⟩)
    · exact ((hl1 t).trans (ha.2.1 j).1).symm
    · rcases ht with rfl | rfl <;> exact Subtype.ext (by simp [ι])
  exact ⟨hb, ha, isSmoothStringLink_curve _, e, ι, K, 0, l, he, fun _ => rfl, zero_ne_one,
    fun s => by rw [hK, (ha.2.1 j).2]; rfl, hu, hmem,
    fun t => by rw [hl, (ha.2.1 j).1],
    map_one _,
    by rw [show e 1 = 1 from map_one e, map_one, inv_one, one_mul, hl0, MulOpposite.op_one]
       exact one_mem _⟩

/-- Property. A word modulo a higher term is one modulo a lower term, so it gives the invariants of
every length up to its term: for distinct indices, a word modulo `F_n` gives them all. -/
theorem isMilnorInvariant_of_le {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p}
    {a : Fin n → C(I, ℂ)} {L : Fin n → ℝ → ℂ × ℝ} {k : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (hw : IsZeroFramedLongitudeWord p b a L k j w) {J : List (Fin n)} (hJ : J ≠ [])
    (hk : J.length ≤ k) :
    IsMilnorInvariant p b a L J j (FreeGroup.magnusSubwordCoeff J w) := by
  obtain ⟨hb, ha, hL, e, ι, K, τ, l, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hw
  exact ⟨hJ, w, ⟨hb, ha, hL, e, ι, K, τ, l, h1, h2, h3, h4, h5, h6, h7, h8,
    Subgroup.lowerCentralSeries_antitone _ hk h9⟩, rfl⟩

/-- Non-example. Modulo the second term the empty word is no longitude of the twist. -/
theorem not_isZeroFramedLongitudeWord_twist {b : puncturedDisc (centres twistPts)}
    (hb : (b : ℂ) = Complex.I) :
    ¬ IsZeroFramedLongitudeWord (centres twistPts) b
      (fun j => straightArc Complex.I (centres twistPts j)) twist.curve 1 1 1 := fun h =>
  not_isMilnorInvariant_twist_zero hb
    (by simpa [FreeGroup.magnusCoeff_one] using isMilnorInvariant_of_le h (J := [0]) (by simp) le_rfl)

/-- Non-example. Only string links have longitude words: a string that comes to rest has none,
even modulo the first term. -/
theorem not_isZeroFramedLongitudeWord_stationary {b : puncturedDisc fun _ : Fin 1 => (0 : ℂ)}
    (_ : (b : ℂ) = Complex.I) :
    ¬ IsZeroFramedLongitudeWord (fun _ : Fin 1 => (0 : ℂ)) b (fun _ => straightArc Complex.I 0)
      (fun _ s => ((0 : ℂ), 4 * (s - 1 / 2) ^ 3 + 1 / 2)) 0 0 1 := fun h =>
  not_isSmoothStringLink_stationary h.2.2.1

/-- Property. The word of a longitude has exponent sum zero in the meridian of its string. -/
theorem exponentSum_eq_zero {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p}
    {a : Fin n → C(I, ℂ)} {L : Fin n → ℝ → ℂ × ℝ} {k : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (hw : IsZeroFramedLongitudeWord p b a L k j w) :
    FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w = 1 := by
  obtain ⟨-, -, -, e, ι, K, τ, l, -, -, -, -, -, -, -, h, -⟩ := hw
  exact h

/-- Property. Every string link has exactly one invariant for each sequence of distinct indices. -/
theorem existsUnique_isMilnorInvariant {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p}
    (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {L : Fin n → ℝ → ℂ × ℝ} (hL : IsSmoothStringLink p L) {J : List (Fin n)} {j : Fin n}
    (hJ : J ≠ []) (hJj : (J ++ [j]).Nodup) :
    ∃! μ, IsMilnorInvariant p b a L J j μ := by
  obtain ⟨μ, hμ⟩ := exists_isMilnorInvariant b hb ha hL hJ j
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  exact ⟨μ, hμ, fun μ' hμ' => eq_of_linkHomotopic hb ha hL hL
    ((homotopic_ofSmooth_iff hL hL hp).1 (Config.Homotopic.refl _)) hJj hμ' hμ⟩

/-- Property. The longitude of framing zero is unique: two words for it, modulo the second term or a
higher one, contain every meridian equally often, also that of the string itself. -/
theorem exponentSum_eq {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p} {a : Fin n → C(I, ℂ)}
    {L : Fin n → ℝ → ℂ × ℝ} {k : ℕ} (hk : 1 ≤ k) {j : Fin n} {w w' : FreeGroup (Fin n)}
    (hw : IsZeroFramedLongitudeWord p b a L k j w)
    (hw' : IsZeroFramedLongitudeWord p b a L k j w') (i : Fin n) :
    FreeGroup.lift (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w =
      FreeGroup.lift (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w' := by
  by_cases h : i = j
  · subst h
    exact (exponentSum_eq_zero hw).trans (exponentSum_eq_zero hw').symm
  · rw [← magnusSubwordCoeff_singleton, ← magnusSubwordCoeff_singleton]
    exact congrArg _ ((existsUnique_isMilnorInvariant hw.1 hw.2.1 hw.2.2.1 (J := [i]) (by simp)
      (by simpa using h)).unique (isMilnorInvariant_of_le hw (by simp) (by simpa using hk))
      (isMilnorInvariant_of_le hw' (by simp) (by simpa using hk)))

/-- Value. All non-repeating invariants of vertical strings, of every length, are `0`. -/
theorem isMilnorInvariant_trivial_all_iff {n : ℕ} (p : Fin n ↪ openDisc)
    {b : puncturedDisc (centres p)} (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)}
    (ha : IsArcSystem (centres p) b a) {J : List (Fin n)} (hJ : J ≠ []) {j : Fin n}
    (hJj : (J ++ [j]).Nodup) (μ : ℤ) :
    IsMilnorInvariant (centres p) b a (trivial p).curve J j μ ↔ μ = 0 := by
  have key : IsMilnorInvariant (centres p) b a (trivial p).curve J j 0 :=
    ⟨hJ, 1, isZeroFramedLongitudeWord_trivial p hb ha _ j,
      show FreeGroup.magnusSubwordCoeff J 1 = 0 from FreeGroup.magnusCoeff_one hJ⟩
  refine ⟨fun h => eq_of_linkHomotopic hb ha (isSmoothStringLink_curve _)
    (isSmoothStringLink_curve _) (linkHomotopic_refl _) hJj h key, ?_⟩
  rintro rfl
  exact key

/-- Value. The indices are read in their order: with the first two of three strings vertical and
the last, closed along its arc, running as the product of the first meridian and the second, the
invariant of the first and the second is `1` and that of the second and the first is `0`. -/
theorem exists_order_of_indices {b : puncturedDisc (centres rowPts)} (hb : (b : ℂ) = Complex.I)
    {e : FreeGroup (Fin 3) →* (FundamentalGroup (puncturedDisc (centres rowPts)) b)ᵐᵒᵖ}
    (he : IsMeridianHom (fun j => straightArc Complex.I (centres rowPts j)) e) :
    ∃ (γ : DiscStringLink rowPts) (h : Path (rowPts 2 : ℂ) (rowPts 2)) (δ : Path (b : ℂ) b)
      (hδ : ∀ t, δ t ∈ puncturedDisc (centres rowPts)) (arc : Path (b : ℂ) (rowPts 2)),
      γ.IsStraight 0 ∧ γ.IsStraight 1 ∧ (∀ t : I, (γ.curve 2 t) = (h t, (t : ℝ))) ∧
      (∀ t, arc t = straightArc Complex.I (centres rowPts 2) t) ∧
      e (FreeGroup.of 0 * FreeGroup.of 1) = loopClass δ hδ ∧
      h.HomotopicIn (Metric.closedBall 0 1 \ (fun j => (rowPts j : ℂ)) '' {(2 : Fin 3)}ᶜ)
        (arc.symm.trans (δ.trans arc)) ∧
      IsMilnorInvariant (centres rowPts) b
        (fun j => straightArc Complex.I (centres rowPts j)) γ.curve [0, 1] 2 1 ∧
      ¬ IsMilnorInvariant (centres rowPts) b
        (fun j => straightArc Complex.I (centres rowPts j)) γ.curve [1, 0] 2 1 := by
  obtain ⟨γ, h, δ, hδ, arc, h0, h1, h2, h3, h4, h5, h6, h7⟩ := exists_lastString_milnor hb he
  exact ⟨γ, h, δ, hδ, arc, h0, h1, h2, h3, h4, h5, h6, fun hμ => one_ne_zero (h7 1 hμ)⟩

/-- Value. The Borromean rings as a string link: two straight strings and a third whose longitude
is the commutator `x₀ x₁ x₀⁻¹ x₁⁻¹` of their meridians.  Its invariant `μ(0 1, 2)` is `1`, and in
the opposite order of the first two indices the only value is `-1`. -/
theorem isMilnorInvariant_borromean {b : puncturedDisc (centres rowPts)} (hb : (b : ℂ) = Complex.I)
    {bq cq : puncturedDisc fun j : Fin 2 => (rowPts j.castSucc : ℂ)}
    (ha : IsArcSystem (centres rowPts) b fun j => straightArc Complex.I (centres rowPts j))
    (hq : (bq : ℂ) = b) (hc : (cq : ℂ) = rowPts (Fin.last 2))
    {e : FreeGroup (Fin 2) →*
      (FundamentalGroup (puncturedDisc fun j : Fin 2 => (rowPts j.castSucc : ℂ)) bq)ᵐᵒᵖ}
    (he : IsMeridianHom (fun j => straightArc Complex.I (centres rowPts j.castSucc)) e)
    {δ : Path bq bq}
    (hδ : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      e (ReducedFreeGroup.deleteWord (Fin.last 2) (FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)))
    {γ : DiscStringLink rowPts} (hγ : ∀ j : Fin 2, γ.IsStraight j.castSucc)
    (hlast : IsLastStringClass γ (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk
        (((lastArc ha hq hc).symm.trans δ).trans (lastArc ha hq hc)))))) :
    IsMilnorInvariant (centres rowPts) b (fun j => straightArc Complex.I (centres rowPts j))
        γ.curve [0, 1] 2 1 ∧
      ∀ μ, IsMilnorInvariant (centres rowPts) b (fun j => straightArc Complex.I (centres rowPts j))
        γ.curve [1, 0] 2 μ → μ = -1 := by
  have hb1 : ‖(b : ℂ)‖ = 1 := by rw [hb]; exact Complex.norm_I
  have hval : ∀ J ν, J.Nodup → Fin.last 2 ∉ J → J.length = 2 →
      IsMilnorInvariant (centres rowPts) b (fun j => straightArc Complex.I (centres rowPts j))
          γ.curve J 2 ν →
        ν = FreeGroup.magnusSubwordCoeff J (FreeGroup.of (0 : Fin 3) * FreeGroup.of 1 *
          (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) := by
    rintro J ν hnd hlst hlen ⟨-, w, ⟨-, -, -, e₁, ι, K, τ, l, h1, h2, -, h3, h4, h5, h6, -, h7⟩, rfl⟩
    rw [hlen] at h7
    exact magnusSubwordCoeff_eq_of_lastString hγ ha hq hc h1 he hδ.symm hlast ι h2 h3 h4 h5 h6
      h7 hnd hlst
  refine ⟨?_, fun μ hμ => (hval _ μ (by decide) (by decide) rfl hμ).trans ?_⟩
  · obtain ⟨ν, hν⟩ :=
      exists_isMilnorInvariant b hb1 ha (isSmoothStringLink_curve γ) (J := [0, 1]) (by simp) 2
    have h := hval _ ν (by decide) (by decide) rfl hν
    rw [show ν = 1 from h.trans (by simp [FreeGroup.magnusCoeff_mul, Finset.sum_range_succ,
      FreeGroup.magnusCoeff_of, FreeGroup.magnusCoeff_nil, FreeGroup.magnusSubwordCoeff_inv])] at hν
    exact hν
  · simp [FreeGroup.magnusCoeff_mul, Finset.sum_range_succ, FreeGroup.magnusCoeff_of,
      FreeGroup.magnusCoeff_nil, FreeGroup.magnusSubwordCoeff_inv]

/-- Example. The Borromean string link: over two vertical strings there is a third string that is
linked with neither of them, while `μ(0 1, 2) = 1` and `μ(1 0, 2) = -1`. -/
theorem exists_borromean {b : puncturedDisc (centres rowPts)} (hb : (b : ℂ) = Complex.I) :
    ∃ γ : DiscStringLink rowPts, γ.IsStraight 0 ∧ γ.IsStraight 1 ∧
      ∀ J μ, (J, μ) ∈ ([([0], 0), ([1], 0), ([0, 1], 1), ([1, 0], -1)] : List (List (Fin 3) × ℤ)) →
        IsMilnorInvariant (centres rowPts) b (fun j => straightArc Complex.I (centres rowPts j))
          γ.curve J 2 μ := by
  have ha : IsArcSystem (centres rowPts) b fun j => straightArc Complex.I (centres rowPts j) :=
    hb ▸ isArcSystem_row
  let bq : puncturedDisc fun j : Fin 2 => (rowPts j.castSucc : ℂ) :=
    ⟨b, b.2.1, fun ⟨j, hj⟩ => b.2.2 ⟨j.castSucc, hj⟩⟩
  let cq : puncturedDisc fun j : Fin 2 => (rowPts j.castSucc : ℂ) :=
    ⟨rowPts (Fin.last 2), Metric.ball_subset_closedBall (rowPts (Fin.last 2)).2, fun ⟨j, hj⟩ =>
      (Fin.castSucc_lt_last j).ne (rowPts.injective (Subtype.ext hj))⟩
  obtain ⟨e, he⟩ := exists_isMeridianHom (bs := bq)
    (isArcSystem_comp ha (Fin.castSucc_injective 2))
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath
    (MulOpposite.unop (e (ReducedFreeGroup.deleteWord (Fin.last 2) (FreeGroup.of 0 *
      FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)))))
  obtain ⟨γ, hγ, hlast⟩ := exists_isLastStringClass_eq (p := rowPts) (b := cq) rfl
    (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((lastArc ha (bq := bq) rfl rfl).symm.trans δ).trans (lastArc ha rfl rfl)))))
  obtain ⟨-, -, w, hw, -⟩ := exists_isMilnorInvariant b (by rw [hb]; exact Complex.norm_I) ha
    (isSmoothStringLink_curve γ) (J := [0, 1]) (by simp) 2
  refine ⟨γ, hγ 0, hγ 1, fun J μ hJ => ?_⟩
  have h : J ≠ [] ∧ J.length ≤ 2 ∧ J.Nodup ∧ Fin.last 2 ∉ J ∧ μ = FreeGroup.magnusSubwordCoeff J
      (FreeGroup.of (0 : Fin 3) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hJ
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, by decide, by decide, by decide, by
        simp [FreeGroup.magnusCoeff_mul, Finset.sum_range_succ, FreeGroup.magnusCoeff_of,
          FreeGroup.magnusCoeff_nil, FreeGroup.magnusSubwordCoeff_inv]⟩
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  have hw' := hw
  obtain ⟨-, -, -, e₁, ι, K, τ, l, g1, g2, -, g3, g4, g5, g6, -, g7⟩ := hw'
  rw [← magnusSubwordCoeff_eq_of_lastString hγ ha rfl rfl g1 he (congrArg MulOpposite.op hδ).symm
    hlast ι g2 g3 g4 g5 g6 g7 h3 h4]
  exact isMilnorInvariant_of_le hw h1 h2

/-- Property. A string link `T` of the box `[0, 1] × [-1, 1] × [0, 1]`, which runs downwards, is
turned upside down and carried to the cylinder.  Its invariants without repeated indices, for arcs
that come down from the point `i` of the circle, are those of `T` in the box. -/
theorem isMilnorInvariant_box_iff {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) (hh : T.height = 1) {q : Fin n → ℂ}
    (hq : ∀ i, q i = ((p i - 1 / 2) / 2 : ℝ)) {b : puncturedDisc q} (hb : (b : ℂ) = Complex.I)
    {a : Fin n → C(I, ℂ)}
    (ha : ∀ i t, a i t = ⟨t * (p i - 1 / 2) * (1 - (1 - t) ^ 2) / 2, 1 - t⟩)
    {J : List (Fin n)} {j : Fin n} (hJ : (J ++ [j]).Nodup) (μ : ℤ) :
    IsMilnorInvariant q b a
        (fun i s => (⟨((T.arc i s).1 - 1 / 2) / 2, -((T.arc i s).2.1 / 2)⟩, 1 - (T.arc i s).2.2))
        J j μ ↔
      hT.IsMilnorInvariant J j μ :=
  FurtherProofs.StringLinkSeparation.isMilnorInvariant_box_iff hT hh hq hb ha hJ μ

end DiscStringLink.MilnorSanity

end
