import Canon.Kontsevich.CheckedStringLink
import Canon.Lemmas.Aarhus.GaussianPerturbation
import Canon.Lemmas.Aarhus.UnknotDegreeOne
import Canon.Lemmas.Kontsevich.HumpPowerTwo
import Canon.Lemmas.Kontsevich.RemoveChordSeries
import Canon.Lemmas.Tangle.StrandExamples

/-!
# The formal Gaussian integrals of the unknots in degree one

For the straight strand with framing `w ≠ 0` the weight of the cross product of the degree one
of the Gaussian integral of the symmetrised normalised Kontsevich integral is `(w ^ 2 + 2) / (8 w)`,
so `3w/8` for `w = ±1`.

## Main results

* `Aarhus.UnknotSeries.component_one_straight`: the symmetrised series of the straight strand with
  framing `w` has the degree one `w/2` times the strut.
* `Aarhus.UnknotSeries.epsilonWeight_component_one_of_ne_zero`: the weight `(w ^ 2 + 2) / (8 w)`.
* `Aarhus.UnknotSeries.gaussianIntegral_straight_ne`: the integrals for `1` and `-1` differ.
* `Aarhus.UnknotSeries.gaussianIntegral_straight_ne_one`: neither is `1`.
-/

noncomputable section

namespace Aarhus

namespace UnknotSeries

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.colouredOpenAlgebra Kontsevich
  Kontsevich.stringLinkIntegral UnknotDegreeOne

variable (width height : ℝ) (hw : 0 < width) (hh : 0 < height) (p : Fin 1 → ℝ)
  (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) width)

/-- An interval is not a circled asterisk. -/
theorem intervals_ne : ∀ _ : Fin 1, SiteKind.interval ≠ SiteKind.circledAsterisk := fun _ h =>
  nomatch h

/-- The terms of the series of a string link. -/
theorem component_stringLinkIntegral {m : ℕ} (T : TangleB m 0) (w : Fin m → ℤ) (e : ℕ) :
    GradedCompletion.component _ e (stringLinkIntegral T w) = term T w e := by
  rw [GradedCompletion.component_apply]
  exact PowerSeries.coeff_mk _ _

/-- Joining a closed diagram to one strand and taking one parallel. -/
theorem parallelStrands_connSum (x : ClosedSpace ℂ) :
    parallelStrands ℂ 1 (connSum ℂ (fun _ : Unit => SiteKind.interval) () (Or.inl rfl) x
      (of ℂ _ (TangleDiagram.empty Unit))) =
      connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) x 1 := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [connSum_of_of]
    refine (lift_of _ _ _ _ _ _ _).trans ?_
    rw [Fintype.sum_subsingleton _ fun _ => 0]
    refine Eq.trans ?_ (connSum_of_of ℂ (fun _ : Fin 1 => SiteKind.interval) (0 : Fin 1)
      (Or.inl rfl) D (TangleDiagram.empty (Fin 1))).symm
    refine of_iso (Iso.of_same rfl (fun s => ?_) ..)
    rw [Subsingleton.elim s 0]
    simp only [unionAt, TangleDiagram.empty, List.map_nil, List.append_nil, if_true,
      decide_true, List.filter_true]
    exact (List.append_nil _).symm
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]

/-- Removing a chord kills the parallel of `ν`. -/
theorem removeChord_parallelNu (e : ℕ) :
    removeChord intervals_ne 0 0 (GradedCompletion.component _ e (parallelNu 1)) = 0 := by
  rw [parallelNu, GradedCompletion.component_mk]
  change removeChord intervals_ne 0 0 (parallelStrands ℂ 1 (checkedStringLinkIntegral.lineNu e)) = 0
  rw [checkedStringLinkIntegral.lineNu, parallelStrands_connSum,
    removeChord_connSum intervals_ne circle_ne_circledAsterisk (0 : Fin 1) (Or.inl rfl),
    removeChord_humpPower, show removeChord intervals_ne 0 0
      (1 : TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval)) = 0 from removeChord_of_empty _ _ _]
  simp

/-- Without framing the straight strand has no term of positive degree. -/
theorem unframedTerm_straight (d : ℕ) :
    unframedTerm (TangleB.verticalStrands width height hw hh p hp hpw) (d + 1) = 0 :=
  unframedTerm_eq_zero fun W => coefficient_eq_zero_of_chordForm
    (fun q => chordForm_verticalStrands width height hw hh p hp hpw q) d.succ_ne_zero W

/-- The integral of the straight strand is the framing factor. -/
theorem term_straight (w : ℤ) (d : ℕ) :
    term (TangleB.verticalStrands width height hw hh p hp hpw) (fun _ => w) d =
      connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) (framingFactor w d) 1 := by
  rw [stringLinkIntegral.term, framedTerm, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_nil, numMaxima_verticalStrands,
    stringLinkIntegral.normalize_zero, stringLinkIntegral.frame, Finset.sum_eq_single (d, 0)]
  · rw [unframedTerm_zero]
  · rintro ⟨a, b⟩ hab hne
    rcases b with _ | b
    · exact absurd (by simp_all) hne
    · rw [unframedTerm_straight, map_zero]
  · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)) h

/-- The removal of the chord acts on the terms of `Ž` by half the framing. -/
theorem removeChord_checked (w : ℤ) (d : ℕ) :
    removeChord intervals_ne 0 0 (GradedCompletion.component _ (d + 1)
      (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw) fun _ => w)) =
      ((w : ℂ) / 2) • GradedCompletion.component _ d
        (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw) fun _ => w) := by
  obtain ⟨T, hT⟩ : ∃ T, T = TangleB.verticalStrands width height hw hh p hp hpw := ⟨_, rfl⟩
  rw [← hT]
  have hZ : ∀ e, GradedCompletion.component _ e (stringLinkIntegral T fun _ => w) =
      term T (fun _ => w) e := fun e => component_stringLinkIntegral T _ e
  have hterm : removeChord intervals_ne 0 0 (term T (fun _ => w) 0) = 0 ∧
      ∀ e, removeChord intervals_ne 0 0 (term T (fun _ => w) (e + 1)) =
        ((w : ℂ) / 2) • term T (fun _ => w) e := by
    have h := removeChord_frame (hκ := intervals_ne) (y := unframedTerm T) (δ := 0) (0 : Fin 1) w
      (a := 0) (b := 0) (by rw [unframedTerm_zero]; exact removeChord_of_empty _ _ _)
      (fun e => by rw [hT, unframedTerm_straight, map_zero, zero_smul])
    rw [stringLinkIntegral.term, framedTerm, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_nil, hT,
      numMaxima_verticalStrands, stringLinkIntegral.normalize_zero, ← hT]
    refine ⟨h.1, fun e => (h.2 e).trans ?_⟩
    simp
  have hmul : ∀ x y : TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval),
      removeChord intervals_ne 0 0 (x * y) =
        removeChord intervals_ne 0 0 x * y + x * removeChord intervals_ne 0 0 y :=
    removeChord_stack (fun _ => Or.inl rfl) _ 0 0
  have hy : removeChord intervals_ne 0 0 (GradedCompletion.component _ 0
        (parallelNu 1 * stringLinkIntegral T fun _ => w)) = 0 ∧
      ∀ e, removeChord intervals_ne 0 0 (GradedCompletion.component _ (e + 1)
        (parallelNu 1 * stringLinkIntegral T fun _ => w)) =
        ((w : ℂ) / 2) • GradedCompletion.component _ e
          (parallelNu 1 * stringLinkIntegral T fun _ => w) := by
    refine ⟨?_, fun e => ?_⟩
    · rw [GradedCompletion.component_zero_mul, hmul, removeChord_parallelNu, hZ, hterm.1,
        zero_mul, mul_zero, add_zero]
    · simp only [GradedCompletion.component_mul]
      rw [← zero_add ((w : ℂ) / 2)]
      exact map_sum_antidiagonal_of_derivation
        (LinearMap.mul ℂ (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval)))
        (removeChord intervals_ne 0 0) _ _ hmul
        (x := fun e => GradedCompletion.component _ e (parallelNu 1))
        (y := fun e => GradedCompletion.component _ e (stringLinkIntegral T fun _ => w))
        (removeChord_parallelNu 0) (by rw [hZ]; exact hterm.1)
        (fun e => by rw [removeChord_parallelNu, zero_smul])
        (fun e => by rw [hZ, hZ]; exact hterm.2 e) e
  rw [checkedStringLinkIntegral, GradedCompletion.component_mk, GradedCompletion.component_mk]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil]
  exact (removeChord_normalize 0 1 hy.1 hy.2).2 d

/-- The closed weight of a closed diagram joined to the strand. -/
theorem closedWeight_connSum (x : ClosedSpace ℂ) :
    closedWeight (connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) x 1) =
      so3Closed ℂ x :=
  congrArg (so3Closed ℂ) (closeUp_connSum_empty ℂ _ (Or.inl rfl) x)

/-- Two chords, one after the other, on a circle. -/
theorem so3Closed_theta_mul_theta :
    so3Closed ℂ (of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut *
      of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut) = 12 := by
  rw [ClosedSpace.of_mul_of, so3Closed_of_intCast]
  have h : (SmallDiagram.strut.stack SmallDiagram.strut).so3Sum (fun _ => so3Loop ℤ) = 12 := by
    rw [so3Sum_eq_sum_comp _ _ SmallDiagram.stackChordEdge SmallDiagram.stackChordEdge_surjective
      SmallDiagram.stackChordEdge_eq_iff]
    decide +kernel
  exact congrArg (fun z : ℤ => (z : ℂ)) h

/-- In degree two the closed weight of `Ž` is `(3 w ^ 2 + 1) / 2`. -/
theorem closedWeight_checked_two (w : ℤ) :
    closedWeight (GradedCompletion.component _ 2
      (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw)
        fun _ => w)) = (3 * (w : ℂ) ^ 2 + 1) / 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = TangleB.verticalStrands width height hw hh p hp hpw := ⟨_, rfl⟩
  rw [← hT]
  have hν : ∀ e, GradedCompletion.component _ e (parallelNu 1) =
      connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) (humpPower 1 e) 1 := fun e => by
    rw [parallelNu, GradedCompletion.component_mk]
    exact parallelStrands_connSum _
  have hone : connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) (1 : ClosedSpace ℂ) 1 =
      1 := connSum_empty_left ℂ _ (0 : Fin 1) _ _
  have hZ : ∀ e, GradedCompletion.component _ e (stringLinkIntegral T fun _ => w) =
      connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) (framingFactor w e) 1 :=
    fun e => (component_stringLinkIntegral T _ e).trans
      (hT ▸ term_straight width height hw hh p hp hpw w e)
  have hθ : so3Closed ℂ (framingFactor w 2) = 3 * (w : ℂ) ^ 2 / 2 := by
    have h2 : framingFactor w 2 = (((w : ℂ) / 2) ^ 2 / ((2 : ℕ).factorial : ℂ)) •
        (of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut *
          of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut) := by
      rw [← ofChordSpace_of_theta, ← ofChordSpace_mul, ← map_smul, ← pow_two]
      rfl
    rw [h2, map_smul, so3Closed_theta_mul_theta, smul_eq_mul, Nat.factorial_two, Nat.cast_two]
    ring
  rw [checkedStringLinkIntegral, GradedCompletion.component_mk]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [normalize_apply_two, GradedCompletion.component_zero_mul, hν 0, hZ 0, humpPower_apply_zero,
    framingFactor_apply_zero, hone, one_mul, GradedCompletion.component_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [zero_add, show (1 : ℕ) + 1 = 2 from rfl]
  rw [hν 0, hν 1, hν 2, hZ 0, hZ 2, humpPower_apply_zero, humpPower_apply_one,
    framingFactor_apply_zero, map_zero, LinearMap.zero_apply, zero_mul, hone, one_mul, mul_one,
    map_add, map_add, map_add, map_zero, closedWeight_connSum, closedWeight_connSum, hθ,
    humpPower_apply_two, map_smul, map_sub, so3Closed_parallelChords, so3Closed_crossedChords,
    smul_eq_mul]
  ring

/-- The weight of the sum over the orders of the legs of two struts. -/
theorem closedWeight_pbw_strut_sq :
    closedWeight (pbw (colouredStrut ℂ (0 : Colour 1) 0 * colouredStrut ℂ 0 0)) = 10 := by
  rw [colouredStrut, colouredOpenAlgebra.of_mul_of, closedWeight_pbw]
  obtain ⟨G, hG⟩ : ∃ G : Diagram (Empty ⊕ Empty) (Fin 2 ⊕ Fin 2),
      G = SmallDiagram.chordGraph.sum SmallDiagram.chordGraph := ⟨_, rfl⟩
  have hkey : ∀ l : List (Fin 2 ⊕ Fin 2),
      ∑ c : Fin 2 ⊕ Fin 2 → Fin 3, G.stateSum (epsilon ℂ) c * so3Loop ℂ (l.map c) =
        ((∑ k : Fin 2 → Fin 3,
          so3Loop ℤ (l.map fun x => k (SmallDiagram.stackChordEdge (Sum.inr x))) : ℤ) : ℂ) := by
    intro l
    simp_rw [Diagram.stateSum_eq_sum_comp (epsilon ℂ) G _ SmallDiagram.stackChordEdge
      SmallDiagram.stackChordEdge_surjective (hG ▸ SmallDiagram.stackChordEdge_eq_iff),
      Finset.sum_mul]
    rw [Finset.sum_comm, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single fun x => k (SmallDiagram.stackChordEdge (Sum.inr x))]
    · rw [if_pos fun _ => rfl, ← so3Loop_intCast]
      simp [Diagram.vertexProd]
    · intro c _ hc
      rw [if_neg fun h => hc (funext fun x => (h x).symm), zero_mul]
    · simp
  subst hG
  refine (congrArg₂ (fun a b : ℂ => a * b) (congrArg (fun n : ℕ => (n.factorial : ℂ)⁻¹)
    (show ((SmallDiagram.strandChord (0 : Colour 1) 0).stack
      (SmallDiagram.strandChord (0 : Colour 1) 0)).numLegs 0 = 4 from rfl))
    (congrArg List.sum (List.map_congr_left fun l _ => hkey l))).trans ?_
  change _ * (List.map ((fun z : ℤ => (z : ℂ)) ∘ fun l => ∑ k : Fin 2 → Fin 3,
    so3Loop ℤ (l.map fun x => k (SmallDiagram.stackChordEdge (Sum.inr x))))
    ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] : List (Fin 2 ⊕ Fin 2)).permutations).sum = _
  rw [← List.map_map, ← Int.cast_list_sum,
    ((List.permutations_perm_permutations' _).map _).sum_eq,
    show ((([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] : List (Fin 2 ⊕ Fin 2)).permutations'.map
      fun l => ∑ k : Fin 2 → Fin 3,
        so3Loop ℤ (l.map fun x => k (SmallDiagram.stackChordEdge (Sum.inr x)))).sum) = 240
      from by decide +kernel]
  norm_num [Nat.factorial]

/-- The symmetrised series of the straight strand with framing `w` is Gaussian for the matrix
`(w)`. -/
theorem isGaussian_straight
    {G : GradedCompletion (degreePart ℂ (colourKinds 1))} (w : ℤ)
    (hG : ∀ d, pbw (GradedCompletion.component _ d G) = GradedCompletion.component _ d
      (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw)
        fun _ => w)) :
    IsGaussian (Matrix.of fun _ _ : Colour 1 => (w : ℂ)) G :=
  isGaussian_of_removeChord (Matrix.IsSymm.ext fun _ _ => rfl) fun a b d => by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    apply pbw.injective
    have hχ : ∀ x, pbw x = symmetrizationAlong ℂ (List.finRange 1) (colourKinds 1)
        (fun _ => SiteKind.interval) (List.nodup_finRange 1) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) x :=
      fun x => LinearMap.congr_fun (symmetrization_eq_symmetrizationAlong _ _ _) x
    rw [map_smul, hG, hχ, ← removeChord_symmetrizationAlong (hno' := intervals_ne), ← hχ, hG,
      removeChord_checked, strutScalar, if_pos rfl, Matrix.of_apply, div_eq_inv_mul]

/-- The symmetrised series of the straight strand begins with `1`. -/
theorem component_zero_straight
    {G : GradedCompletion (degreePart ℂ (colourKinds 1))} (w : ℤ)
    (hG : ∀ d, pbw (GradedCompletion.component _ d G) = GradedCompletion.component _ d
      (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw)
        fun _ => w)) :
    GradedCompletion.component _ 0 G = 1 := by
  apply pbw.injective
  rw [hG]
  have h1 : pbw (1 : TangleSpace ℂ (colourKinds 1)) = 1 := by
    change symmetrization ℂ (List.finRange 1) (colourKinds 1) (fun _ => SiteKind.interval)
      (List.nodup_finRange 1) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht)
      (of ℂ (colourKinds 1) (TangleDiagram.empty (Colour 1))) = _
    refine (lift_of _ _ _ _ _ _ _).trans ?_
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
      List.prod_cons, List.prod_nil, reorderings, List.foldr_cons, List.foldr_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    have hnil : ((TangleDiagram.empty (Colour 1)).legs 0).permutations = [[]] :=
      List.permutations_nil (α := Empty)
    rw [hnil]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Function.comp_apply, mul_one]
    have hn : (TangleDiagram.empty (Colour 1)).numLegs 0 = 0 := rfl
    rw [hn, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    exact congrArg _ (setLegs_self (TangleDiagram.empty (Colour 1)) 0)
  rw [h1, checkedStringLinkIntegral, GradedCompletion.component_mk]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons,
    List.foldr_nil]
  rw [normalize_apply_zero, GradedCompletion.component_zero_mul, parallelNu,
    GradedCompletion.component_mk]
  change parallelStrands ℂ 1 (checkedStringLinkIntegral.lineNu 0) *
    GradedCompletion.component _ 0 (stringLinkIntegral _ _) = 1
  rw [checkedStringLinkIntegral.lineNu, parallelStrands_connSum, humpPower_apply_zero,
    show GradedCompletion.component _ 0 (stringLinkIntegral
      (TangleB.verticalStrands width height hw hh p hp hpw) fun _ => w) = 1 from
      (component_stringLinkIntegral _ _ 0).trans (term_zero _ _), mul_one]
  exact connSum_empty_left ℂ _ (0 : Fin 1) _ _

/-- In degree one the symmetrised series of the straight strand with framing `w` is `w / 2` times
the strut. -/
theorem component_one_straight
    {G : GradedCompletion (degreePart ℂ (colourKinds 1))} (w : ℤ)
    (hG : ∀ d, pbw (GradedCompletion.component _ d G) = GradedCompletion.component _ d
      (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw)
        fun _ => w)) :
    GradedCompletion.component _ 1 G = ((w : ℂ) / 2) • colouredStrut ℂ (0 : Colour 1) 0 := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Matrix (Colour 1) (Colour 1) ℂ, Λ = Matrix.of fun _ _ => (w : ℂ) :=
    ⟨_, rfl⟩
  have hΛa : ∀ a b, Λ a b = (w : ℂ) := fun a b => by rw [hΛ]; rfl
  obtain ⟨s, hs⟩ : ∃ s, s = colouredStrut ℂ (0 : Colour 1) 0 := ⟨_, rfl⟩
  have hQ : ∀ e, GradedCompletion.component _ e (quadraticExp (-Λ)) =
      algebraMap ℚ ℂ ((e.factorial : ℚ)⁻¹) • ((-(w : ℂ) / 2) • s) ^ e := fun e => by
    have h0 : (2 : ℂ)⁻¹ • ∑ x, ∑ y, (-Λ) x y • colouredStrut ℂ x y = (-(w : ℂ) / 2) • s := by
      rw [hs]
      simp [hΛa, smul_smul, div_eq_inv_mul]
    rw [quadraticExp, GradedCompletion.component_exp_ofHomogeneous_one]
    exact congrArg (fun z => algebraMap ℚ ℂ ((e.factorial : ℚ)⁻¹) • z ^ e) h0
  have hG0 := component_zero_straight width height hw hh p hp hpw w hG
  obtain ⟨P, hP⟩ : ∃ P, P = gaussianPerturbation Λ G := ⟨_, rfl⟩
  have hfree : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart ℂ 1 :=
    hP ▸ hΛ ▸ (isGaussian_straight width height hw hh p hp hpw w hG).2
  rw [← hs]
  have h := eq_zero_of_mem_degree_one (GradedCompletion.component_mem 1 P) (hfree 1)
  rw [hP, gaussianPerturbation, GradedCompletion.component_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    hQ, hQ, hG0] at h
  simp [neg_div] at h
  rwa [add_neg_eq_zero] at h

/-- The weight of the cross product of the degree one of the integral of the straight strand
with framing `w ≠ 0` is `(w ^ 2 + 2) / (8 w)`. -/
theorem epsilonWeight_component_one_of_ne_zero
    {G : GradedCompletion (degreePart ℂ (colourKinds 1))} (w : ℤ) (hw0 : w ≠ 0)
    (hG : ∀ d, pbw (GradedCompletion.component _ d G) = GradedCompletion.component _ d
      (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw)
        fun _ => w)) :
    Space.epsilonWeight ℂ Empty.elim (GradedCompletion.component (Space.degreePart ℂ) 1
      (gaussianIntegral (Matrix.of fun _ _ => (w : ℂ)) G)) = ((w : ℂ) ^ 2 + 2) / (8 * w) := by
  have hwC : (w : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hw0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Matrix (Colour 1) (Colour 1) ℂ, Λ = Matrix.of fun _ _ => (w : ℂ) :=
    ⟨_, rfl⟩
  have hΛa : ∀ a b, Λ a b = (w : ℂ) := fun a b => by rw [hΛ]; rfl
  have hinv : Λ⁻¹ = Matrix.of fun _ _ => (w : ℂ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    rw [Matrix.mul_apply, Subsingleton.elim b a]
    simp [hΛa, hwC]
  have hgauss : IsGaussian Λ G := hΛ ▸ isGaussian_straight width height hw hh p hp hpw w hG
  obtain ⟨s, hs⟩ : ∃ s, s = colouredStrut ℂ (0 : Colour 1) 0 := ⟨_, rfl⟩
  have hQ : ∀ e, GradedCompletion.component _ e (quadraticExp (-Λ)) =
      algebraMap ℚ ℂ ((e.factorial : ℚ)⁻¹) • ((-(w : ℂ) / 2) • s) ^ e := fun e => by
    have h0 : (2 : ℂ)⁻¹ • ∑ x, ∑ y, (-Λ) x y • colouredStrut ℂ x y = (-(w : ℂ) / 2) • s := by
      rw [hs]
      simp [hΛa, smul_smul, div_eq_inv_mul]
    rw [quadraticExp, GradedCompletion.component_exp_ofHomogeneous_one]
    exact congrArg (fun z => algebraMap ℚ ℂ ((e.factorial : ℚ)⁻¹) • z ^ e) h0
  obtain ⟨P, hP⟩ : ∃ P, P = gaussianPerturbation Λ G := ⟨_, rfl⟩
  have hfree : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart ℂ 1 := hP ▸ hgauss.2
  have hG0 := component_zero_straight width height hw hh p hp hpw w hG
  have hG1 : GradedCompletion.component _ 1 G = ((w : ℂ) / 2) • s :=
    hs ▸ component_one_straight width height hw hh p hp hpw w hG
  have hP2 : GradedCompletion.component _ 2 P =
      GradedCompletion.component _ 2 G - ((w : ℂ) ^ 2 / 8) • (s * s) := by
    rw [hP, gaussianPerturbation, GradedCompletion.component_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [zero_add, show (1 : ℕ) + 1 = 2 from rfl]
    rw [hQ, hQ, hQ, hG0, hG1]
    simp [pow_two, smul_smul, sub_eq_add_neg]
    rw [← add_smul, ← neg_smul]
    congr 2
    ring
  rw [GradedCompletion.component_apply]
  unfold gaussianIntegral
  rw [PowerSeries.coeff_mk, ← hΛ, hinv, ← hP, map_sum, map_sum]
  change ∑ d ∈ Finset.range (4 * 1 + 1),
    pairingWeight (w : ℂ)⁻¹ (GradedCompletion.component _ d P) = _
  rw [Finset.sum_eq_single 2]
  · have h := pairingWeight_of_mem (w : ℂ)⁻¹ (GradedCompletion.component_mem 2 P) (hfree 2)
    rw [hP2, map_sub, map_sub, map_smul, map_smul, hG, closedWeight_checked_two, hs,
      closedWeight_pbw_strut_sq, smul_eq_mul, ← hs, ← hP2] at h
    rw [eq_div_iff (mul_ne_zero (by norm_num) hwC)]
    linear_combination (-4 * (w : ℂ)) * h + ((w : ℂ) ^ 2 + 2) * mul_inv_cancel₀ hwC
  · exact fun d _ hd =>
      pairingWeight_eq_zero_of_mem _ hd (GradedCompletion.component_mem d P) (hfree d)
  · simp

/-- The weight of the cross product of the degree one of the integral of the straight strand
with framing `w = ±1` is `3 w / 8`. -/
theorem epsilonWeight_component_one {G : GradedCompletion (degreePart ℂ (colourKinds 1))} (w : ℤ)
    (hw2 : (w : ℂ) * w = 1)
    (hG : ∀ d, pbw (GradedCompletion.component _ d G) = GradedCompletion.component _ d
      (checkedStringLinkIntegral (TangleB.verticalStrands width height hw hh p hp hpw)
        fun _ => w)) :
    Space.epsilonWeight ℂ Empty.elim (GradedCompletion.component (Space.degreePart ℂ) 1
      (gaussianIntegral (Matrix.of fun _ _ => (w : ℂ)) G)) = 3 * w / 8 := by
  have hwC : (w : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hw2
  rw [epsilonWeight_component_one_of_ne_zero width height hw hh p hp hpw w
    (Int.cast_ne_zero.mp hwC) hG, div_eq_div_iff (by simpa using hwC) (by norm_num)]
  linear_combination -16 * hw2

/-- **The two unknots have different integrals.** -/
theorem gaussianIntegral_straight_ne
    {G G' : GradedCompletion (degreePart ℂ (colourKinds 1))}
    (hG : ∀ d, pbw (GradedCompletion.component _ d G) =
      GradedCompletion.component _ d (checkedStringLinkIntegral
        (TangleB.verticalStrands width height hw hh p hp hpw) fun _ => 1))
    (hG' : ∀ d, pbw (GradedCompletion.component _ d G') =
      GradedCompletion.component _ d (checkedStringLinkIntegral
        (TangleB.verticalStrands width height hw hh p hp hpw) fun _ => -1)) :
    gaussianIntegral (Matrix.of fun _ _ => ((1 : ℤ) : ℂ)) G ≠
      gaussianIntegral (Matrix.of fun _ _ => ((-1 : ℤ) : ℂ)) G' := by
  intro h
  have h1 := epsilonWeight_component_one width height hw hh p hp hpw 1 (by simp) hG
  have h2 := epsilonWeight_component_one width height hw hh p hp hpw (-1) (by simp) hG'
  rw [h, h2] at h1
  norm_num at h1

/-- **The integral of an unknot with framing `±1` is not `1`.** -/
theorem gaussianIntegral_straight_ne_one (w : ℤ) (hw2 : (w : ℂ) * w = 1)
    {G : GradedCompletion (degreePart ℂ (colourKinds 1))}
    (hG : ∀ d, pbw (GradedCompletion.component _ d G) =
      GradedCompletion.component _ d (checkedStringLinkIntegral
        (TangleB.verticalStrands width height hw hh p hp hpw) fun _ => w)) :
    gaussianIntegral (Matrix.of fun _ _ => (w : ℂ)) G ≠ 1 := by
  intro h
  have h1 := epsilonWeight_component_one width height hw hh p hp hpw w hw2 hG
  rw [h, GradedCompletion.component_one, if_neg one_ne_zero, map_zero] at h1
  have hne : (w : ℂ) ≠ 0 := fun h0 => by simp [h0] at hw2
  exact hne (by linear_combination (-8 / 3 : ℂ) * h1)

end UnknotSeries

end Aarhus
