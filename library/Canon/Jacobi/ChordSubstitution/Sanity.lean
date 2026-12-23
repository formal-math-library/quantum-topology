/-
Tests for the substitution of two-legged series for chords.
-/
import Canon.Jacobi.ChordSubstitution
import Canon.Jacobi.CompletedWheeling.Sanity
import Canon.Jacobi.GluingPairing.Sanity
import Canon.Lemmas.Jacobi.ChordSubstitution.CrossedChords
import Canon.Lemmas.Jacobi.EdgeSubstitution.Lescop
import Canon.Lemmas.Jacobi.Wheeling.LegSpan

/-!
# Tests for the substitution of two-legged series for chords

* the strut is two-legged, its symmetrization is the circle with one chord, and its substitution
  is the identity;
* the Wheeling isomorphism carries the product with the strut to the product with the chord, and
  the multiples of the strut to the multiples of the chord;
* the substitution of `r s`, `s` the strut, multiplies the part of degree `N` by `r ^ N`;
* only the terms with two legs count;
* the circle with one chord goes to the symmetrization of the series;
* two crossing chords have the weight -24 for the cross product with a bubble at one of them, and
  24 with a bubble at both;
* every two-legged series has exactly one substitution, and it is Lescop's automorphism; for the
  strut and the bubble it is bijective and adds to a chord the chord with a bubble;
* neither the identity nor zero is the substitution of the strut and the bubble.
-/

noncomputable section

namespace Jacobi.ChordSubstitutionSanity

open TangleSpace TangleDiagram StatementNotions.StrutBubble

variable (k : Type*) [Field k] [CharZero k]

/-! ### One chord -/

variable {k} in
/-- **The circle with one chord goes to the symmetrization of the series.** -/
theorem map_oneChordSeries
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hβ : IsTwoLegged k β) {Φ} (h : IsPerChordSubstitution k β Φ) :
    Φ (oneChordSeries k) = completedSymmetrization k β := by
  refine GradedCompletion.ext fun N => ?_
  rw [h.2 1 (fun _ => 0) isCode_oneChord _ (GradedCompletion.component_ofHomogeneous_self _ _)
      (fun d hd => by rw [oneChordSeries, GradedCompletion.component_ofHomogeneous, if_neg hd]) N,
    substitutedChords_chord hβ, completedSymmetrization, GradedCompletion.component_mapL]

/-! ### The strut -/

/-- The strut is two-legged. -/
theorem isTwoLegged_openStrut : IsTwoLegged k (openStrut k) := fun d => by
  rw [component_openStrut]
  split_ifs with h
  · exact Submodule.subset_span ⟨SmallDiagram.strut, SmallDiagram.connected_strut, rfl, h.symm, rfl⟩
  · exact zero_mem _

/-- The symmetrization of the strut is the circle with one chord. -/
theorem completedSymmetrization_openStrut :
    completedSymmetrization k (openStrut k) = oneChordSeries k :=
  (map_oneChordSeries (isTwoLegged_openStrut k) (isPerChordSubstitution_id k)).symm

/-- The identity, and no other map, is the substitution of the strut. -/
theorem isPerChordSubstitution_openStrut_iff
    (Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))) :
    IsPerChordSubstitution k (openStrut k) Φ ↔ Φ = LinearMap.id :=
  ⟨fun h => h.eq_id, fun h => h ▸ isPerChordSubstitution_id k⟩

/-! ### The product with the strut -/

/-- The Wheeling map sends the strut to the circle with one chord. -/
theorem completedWheeling_openStrut : completedWheeling k (openStrut k) = oneChordSeries k := by
  rw [completedWheeling, LinearMap.comp_apply]
  refine Eq.trans (congrArg _ (GradedCompletion.ext fun d => ?_))
    (completedSymmetrization_openStrut k)
  rw [GradedCompletion.component_mapL, component_openStrut]
  split_ifs
  · exact wheelingMap_of_strut k
  · exact map_zero _

/-- **The strut acts as the chord**: the Wheeling isomorphism carries the product of open
diagrams with the strut to the product of diagrams on the circle with one chord. -/
theorem completedWheeling_openStrut_mul
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    completedWheeling k (openStrut k * x) = oneChordSeries k * completedWheeling k x := by
  rw [CompletedWheelingSanity.completedWheeling_mul, completedWheeling_openStrut]

/-- The Wheeling isomorphism carries the ideal of the strut onto the ideal of the chord, so the open
diagrams modulo the strut are the diagrams on the circle modulo one chord. -/
theorem openStrut_dvd_iff
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    openStrut k ∣ x ↔ oneChordSeries k ∣ completedWheeling k x := by
  obtain ⟨hi, hs⟩ := CompletedWheelingSanity.completedWheeling_bijective k
  refine ⟨fun ⟨y, hy⟩ => ⟨completedWheeling k y, hy ▸ completedWheeling_openStrut_mul k y⟩,
    fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := hs z
  exact ⟨y, hi (hz.trans (completedWheeling_openStrut_mul k y).symm)⟩

/-! ### A multiple of the series -/

/-- The map that multiplies the part of degree `N` by `r ^ N`. -/
def scale (r : k) : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) where
  toFun x := GradedCompletion.mk _ fun N =>
    r ^ N • ⟨GradedCompletion.component _ N x, GradedCompletion.component_mem N x⟩
  map_add' x y := GradedCompletion.ext fun N => by
    simp only [map_add, GradedCompletion.component_mk, Submodule.coe_smul, smul_add]
  map_smul' t x := GradedCompletion.ext fun N => by
    simp only [map_smul, GradedCompletion.component_mk, Submodule.coe_smul, RingHom.id_apply,
      smul_comm t]

theorem component_scale (r : k) (N : ℕ)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))) :
    GradedCompletion.component _ N (scale k r x) = r ^ N • GradedCompletion.component _ N x :=
  GradedCompletion.component_mk _ N

variable {k} in
/-- **The substitution of `r β`** is that of `β` after the multiplication of a diagram with `n`
chords by `r ^ n`. -/
theorem isPerChordSubstitution_smul
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} {Φ}
    (h : IsPerChordSubstitution k β Φ) (r : k) :
    IsPerChordSubstitution k (r • β) (Φ ∘ₗ scale k r) := by
  refine ⟨fun N x hx => h.1 N _ (GradedCompletion.mem_degreeGE.mpr fun d hd => by
    rw [component_scale, GradedCompletion.mem_degreeGE.mp hx d hd, smul_zero]),
    fun n c hc x hx hx0 N => ?_⟩
  have hs : scale k r x = r ^ n • x := GradedCompletion.ext fun d => by
    rw [component_scale, map_smul]
    by_cases hd : d = n
    · rw [hd]
    · rw [hx0 d hd, smul_zero, smul_zero]
  rw [LinearMap.comp_apply, hs, map_smul, map_smul, h.2 n c hc x hx hx0 N, substitutedChords,
    substitutedChords, smul_comm, ← map_smul, Finset.smul_sum]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun d _ => ?_))
  have hr := List.smul_prod (List.ofFn fun i : Fin n =>
    atChord k i (GradedCompletion.component _ (d i) β)) r
  rw [List.length_ofFn, List.map_ofFn] at hr
  rw [hr]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => by
    rw [map_smul, map_smul]; rfl))

/-- The substitution of `r s`, `s` the strut, multiplies the part of degree `N` by `r ^ N`. -/
theorem isPerChordSubstitution_smul_openStrut (r : k) :
    IsPerChordSubstitution k (r • openStrut k) (scale k r) :=
  isPerChordSubstitution_smul (isPerChordSubstitution_id k) r

/-! ### Other numbers of legs -/

section Legs

variable {k} {n : ℕ}

/-- The combinations of open diagrams of which none has two legs. -/
abbrev notTwoLegs : Submodule k (OpenSpace k) :=
  legSpan (fun _ : Unit => SiteKind.asterisk) fun m => m () ≠ 2

omit [CharZero k] in
/-- The diagrams span. -/
theorem mem_legSpan_true (x : OpenSpace k) :
    x ∈ legSpan (fun _ : Unit => SiteKind.asterisk) fun _ => True :=
  Submodule.span_mono (by rintro _ ⟨D, rfl⟩; exact ⟨D, trivial, rfl⟩)
    (span_range_of.ge (Submodule.mem_top (x := x)))

/-- A diagram put at a colour has its legs there. -/
theorem atChord_mem_legSpan (i : Colour n) {P : (Unit → ℕ) → Prop} {Q : (Colour n → ℕ) → Prop}
    (h : ∀ m, P (fun _ => m i) → (∀ y ≠ i, m y = 0) → Q m) {x : OpenSpace k}
    (hx : x ∈ legSpan (fun _ : Unit => SiteKind.asterisk) P) :
    atChord k i x ∈ legSpan (colourKinds n) Q :=
  map_mem_of_mem_legSpan (atChord k i) _ (fun D hD => by
    rw [atChord_of]
    refine of_mem_legSpan (D.colourLegs i) (h _ ?_ fun y hy => ?_)
    · change P fun _ => (if i = i then D.legs () else []).length
      rwa [if_pos rfl]
    · change (if y = i then D.legs () else []).length = 0
      rw [if_neg hy, List.length_nil]) hx

omit [CharZero k] in
/-- Products add the numbers of legs of each colour. -/
theorem mul_mem_legSpan {P Q R : (Colour n → ℕ) → Prop} {x y : TangleSpace k (colourKinds n)}
    (hx : x ∈ legSpan (colourKinds n) P) (hy : y ∈ legSpan (colourKinds n) Q)
    (h : ∀ m m', P m → Q m' → R (m + m')) : x * y ∈ legSpan (colourKinds n) R := by
  refine map_mem_of_mem_legSpan (LinearMap.mulRight k y) _ (fun D hD => ?_) hx
  refine map_mem_of_mem_legSpan (LinearMap.mulLeft k (of k (colourKinds n) D)) _ (fun E hE => ?_) hy
  rw [LinearMap.mulLeft_apply, colouredOpenAlgebra.of_mul_of]
  refine of_mem_legSpan (D.stack E) ?_
  have e : (fun c => (D.stack E).numLegs c) = (fun c => D.numLegs c) + fun c => E.numLegs c :=
    numLegs_stack_eq_add D E
  rw [e]
  exact h _ _ hD hE

/-- A product of one factor for each colour in `t` has no legs of the other colours. -/
theorem prod_mem_legSpan (x : Colour n → OpenSpace k) (t : List (Colour n)) :
    (t.map fun i => atChord k i (x i)).prod ∈
      legSpan (colourKinds n) fun m => ∀ y ∉ t, m y = 0 := by
  induction t with
  | nil => exact of_mem_legSpan (TangleDiagram.empty _) fun y _ => rfl
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_mem_legSpan (atChord_mem_legSpan i (fun _ _ h => h) (mem_legSpan_true _)) ih
      fun m m' h h' y hy => by
      rw [List.mem_cons, not_or] at hy
      rw [Pi.add_apply, h y hy.1, h' y hy.2]

/-- A summand with another number of legs than two in some factor. -/
theorem prod_add_sub_mem_legSpan {x g : Colour n → OpenSpace k} (hg : ∀ i, g i ∈ notTwoLegs)
    {t : List (Colour n)} (ht : t.Nodup) :
    (t.map fun i => atChord k i (x i + g i)).prod - (t.map fun i => atChord k i (x i)).prod ∈
      legSpan (colourKinds n) fun m => ∃ i ∈ t, m i ≠ 2 := by
  induction t with
  | nil => rw [List.map_nil, List.map_nil, sub_self]; exact zero_mem _
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp ht
    have e : ∀ a b p q : TangleSpace k (colourKinds n),
        (a + b) * p - a * q = (a + b) * (p - q) + b * q := fun a b p q => by noncomm_ring
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_add, e]
    refine add_mem ?_ ?_
    · rw [← map_add]
      refine mul_mem_legSpan (atChord_mem_legSpan i (fun _ _ h => h) (mem_legSpan_true _)) (ih ht)
        fun m m' h ⟨j, hj, h'⟩ => ⟨j, List.mem_cons_of_mem _ hj, ?_⟩
      rwa [Pi.add_apply, h j (ne_of_mem_of_not_mem hj hi), zero_add]
    · refine mul_mem_legSpan (atChord_mem_legSpan i (fun _ h _ => h) (hg i)) (prod_mem_legSpan x t)
        fun m m' h h' => ⟨i, List.mem_cons_self, ?_⟩
      rwa [Pi.add_apply, h' i hi, add_zero]

/-- Gluing into the frame of a chord diagram needs two legs of each colour. -/
theorem frameGluing_eq_zero {c : Fin (2 * n) → Fin n}
    (hc : ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ))
    {x : TangleSpace k (colourKinds n)} (hx : x ∈ legSpan (colourKinds n) fun m => ∃ i, m i ≠ 2) :
    frameGluing k c x = 0 := by
  refine (Submodule.mem_bot k).mp (map_mem_of_mem_legSpan (frameGluing k c) ⊥ (fun D hD => ?_) hx)
  obtain ⟨i, hi⟩ := hD
  have h2 : (chordFrame c).numLegs (Sum.inr i) = 2 := by
    refine Eq.trans ?_ (card_fiber_eq_two_of_isCode c hc i)
    change (((List.finRange (2 * n)).filter fun p => c p = i).map Sum.inr).length = _
    rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      Fintype.card_subtype]
    congr 1
    ext q
    simp
  rcases hi.lt_or_gt with h | h
  · exact GluingPairingSanity.gluingPairing_eq_zero_of_numLegs_gt k (frameKinds n)
      (frameKinds_inr n) (chordFrame c) D (h.trans_eq h2.symm)
  · exact GluingPairingSanity.gluingPairing_eq_zero_of_numLegs_lt k (frameKinds n)
      (frameKinds_inr n) (chordFrame c) D (h2.trans_lt h)

/-- **Only the terms with two legs count**: the substitution does not change when terms with
another number of legs are added to the series. -/
theorem isPerChordSubstitution_add_iff
    {β γ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hγ : ∀ d, GradedCompletion.component _ d γ ∈ notTwoLegs) {Φ} :
    IsPerChordSubstitution k (β + γ) Φ ↔ IsPerChordSubstitution k β Φ := by
  have key : ∀ {n : ℕ} (c : Fin (2 * n) → Fin n)
      (_ : ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)) (N : ℕ),
      substitutedChords k (β + γ) c N = substitutedChords k β c N := fun {n} c hc N => by
    rw [substitutedChords, substitutedChords, ← sub_eq_zero, ← smul_sub, ← map_sub,
      ← Finset.sum_sub_distrib, frameGluing_eq_zero hc, smul_zero]
    refine Submodule.sum_mem _ fun d _ => ?_
    have h := prod_add_sub_mem_legSpan (x := fun i => GradedCompletion.component _ (d i) β)
      (fun i => hγ (d i)) (List.nodup_finRange n)
    simp only [← map_add, ← List.ofFn_eq_map] at h
    exact legSpan_mono (fun _ ⟨i, _, hi⟩ => ⟨i, hi⟩) h
  exact and_congr_right fun _ => forall_congr' fun n => forall_congr' fun c =>
    forall_congr' fun hc => forall_congr' fun x => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun N => by rw [key c hc N]

/-- The identity is the substitution of the strut and the wheel with four legs. -/
theorem isPerChordSubstitution_openStrut_add_wheel :
    IsPerChordSubstitution k
      (openStrut k + GradedCompletion.ofHomogeneous _ 4 ⟨wheel k 4, wheel_mem_degreePart k 4⟩)
      LinearMap.id :=
  (isPerChordSubstitution_add_iff fun _ => by
    rw [GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact of_mem_legSpan (wheelDiagram 4) (by decide)
    · exact zero_mem _).mpr (isPerChordSubstitution_id k)

end Legs

/-! ### Two-legged series -/

/-- **Every two-legged series has exactly one substitution.** -/
theorem existsUnique_isPerChordSubstitution
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hβ : IsTwoLegged k β) : ∃! Φ, IsPerChordSubstitution k β Φ := by
  obtain ⟨Φ, h⟩ := exists_isPerChordSubstitution hβ
  exact ⟨Φ, h, fun Φ' h' => h.unique h'⟩

variable {k} in
/-- **The substitution is Lescop's automorphism**, which puts the series into the edges of open
diagrams. -/
theorem isPerChordSubstitution_iff_isLescopAutomorphism
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hβ : IsTwoLegged k β) {Φ} : IsPerChordSubstitution k β Φ ↔ IsLescopAutomorphism k β Φ :=
  (isLescopAutomorphism_iff hβ).symm

/-! ### The strut and the bubble -/

variable {k} in
/-- The substitution of the strut and the bubble is bijective. -/
theorem bijective_of_strutBubble {Φ} (h : IsPerChordSubstitution k (strutBubble k) Φ) :
    Function.Bijective Φ :=
  h.bijective (isTwoLegged_strutBubble k).component_zero (r := 1) (by
    rw [component_strutBubble, if_pos rfl, if_neg (by decide), add_zero, one_smul]) one_ne_zero

variable {k} in
/-- The substitution of the strut and the bubble gives the chord a bubble in degree two. -/
theorem component_two_map_oneChordSeries {Φ} (h : IsPerChordSubstitution k (strutBubble k) Φ) :
    GradedCompletion.component _ 2 (Φ (oneChordSeries k)) =
      of k (fun _ : Unit => SiteKind.circle) (wheelDiagram 2) := by
  have h1 := component_two_oneChord k (r := 1) ((one_smul k (strutBubble k)).symm ▸ h)
  rwa [one_smul] at h1

/-- **One chord**: the strut and the bubble have a substitution, and it gives the chord a bubble
in degree two. -/
theorem exists_component_two_oneChord :
    ∃ Φ, IsPerChordSubstitution k (strutBubble k) Φ ∧
      GradedCompletion.component _ 2 (Φ (oneChordSeries k)) =
        of k (fun _ : Unit => SiteKind.circle) (wheelDiagram 2) := by
  obtain ⟨Φ, h⟩ := exists_isPerChordSubstitution (isTwoLegged_strutBubble k)
  exact ⟨Φ, h, component_two_map_oneChordSeries h⟩

/-- The identity is not the substitution of the strut and the bubble. -/
theorem not_isPerChordSubstitution_id :
    ¬ IsPerChordSubstitution k (strutBubble k) LinearMap.id := fun h =>
  SmallDiagram.of_wheelDiagram_two_ne_zero k ((component_two_map_oneChordSeries h).symm.trans
    ((GradedCompletion.component_ofHomogeneous _ _ _).trans (if_neg (by decide))))

/-- Zero is not the substitution of the strut and the bubble. -/
theorem not_isPerChordSubstitution_zero : ¬ IsPerChordSubstitution k (strutBubble k) 0 := fun h =>
  SmallDiagram.of_wheelDiagram_two_ne_zero k
    ((component_two_map_oneChordSeries h).symm.trans (map_zero _))

/-! ### Two crossing chords -/

/-- The word of two crossing chords. -/
def crossedWord : Fin (2 * 2) → Fin 2 := ![0, 1, 0, 1]

/-- Two crossing chords, with the bubble in the place of both, have the weight 24. -/
theorem so3Closed_substitutedChords_crossedWord :
    so3Closed k (substitutedChords k (strutBubble k) crossedWord 4) = 24 := by
  have h := so3Closed_frameGluing_crossed k (D := wheelDiagram 2) (E := wheelDiagram 2)
    rfl rfl stateSum_epsilonInt_bubble stateSum_epsilonInt_bubble
  simp only [substitutedChords, crossedWord, Finset.Nat.antidiagonalTuple_two, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, component_strutBubble]
  norm_num [List.ofFn_succ, wheel, h]

/-- The word of two crossing chords is a code. -/
theorem isCode_crossedWord :
    ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (crossedWord p : ℕ) := by
  decide

/-- The series whose only term is the class of two crossing chords. -/
def crossedChords : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  GradedCompletion.ofHomogeneous _ 2
    ⟨ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ isCode_crossedWord)),
      ofChordSpace_mem_degreePart k 2 _ (by
        have hord : (ChordDiagram.OnCircles.mk _ isCode_crossedWord).order = 2 := by decide
        have hmem := ChordDiagram.Space.of_mem_degree k
          (ChordDiagram.OnCircles.mk _ isCode_crossedWord)
        rwa [hord] at hmem)⟩

/-- **Two crossing chords**: the substitution of the strut and the bubble gives them in degree
three the terms with a bubble at one of them, of weight -24, and in degree four the term with a
bubble at both, of weight 24. -/
theorem exists_so3Closed_crossedChords :
    ∃ Φ, IsPerChordSubstitution k (strutBubble k) Φ ∧
      so3Closed k (GradedCompletion.component _ 3 (Φ (crossedChords k))) = -24 ∧
      so3Closed k (GradedCompletion.component _ 4 (Φ (crossedChords k))) = 24 := by
  obtain ⟨Φ, h⟩ := exists_isPerChordSubstitution (isTwoLegged_strutBubble k)
  have hN := h.2 2 crossedWord isCode_crossedWord (crossedChords k)
    (GradedCompletion.component_ofHomogeneous_self _ _)
    fun _ hd => (GradedCompletion.component_ofHomogeneous _ _ _).trans (if_neg hd)
  exact ⟨Φ, h, (congrArg _ (hN 3)).trans (so3Closed_substitutedChords_crossed_three k),
    (congrArg _ (hN 4)).trans (so3Closed_substitutedChords_crossedWord k)⟩

end Jacobi.ChordSubstitutionSanity

end
