/-
Knight moves of all lengths in the Khovanov homology of a knot.
-/
import Canon.Lemmas.Checks.Khovanov.KnightMove
import Canon.Lemmas.FurtherTheory.LeeKnotLimit
import Canon.Lemmas.Khovanov.DeformedFirstPage

/-!
# Knight moves of all lengths

The Lee spectral sequence splits the rational Khovanov homology of a knot into a pawn move at
Rasmussen's invariant `s` and moves `ℚ{i, j} ⊕ ℚ{i + 1, j + 4l}` with `l ≥ 1` (Manolescu and
Marengon, Section 1.2).  The moves of length `l` are counted by the ranks of the differential `d_l`:
the Poincaré series is `q ^ s * (q + q⁻¹)` plus the sum over `l` of `f l * (1 + t * q ^ (4 * l))`,
where the coefficients of `f l` are these ranks.

* `Checks.KnightMove.nonempty_page_equiv`: the first page of a differential that keeps a degree,
  plus a map that raises it.
* `Checks.KnightMove.exists_forall_eq_sum_rank`: the decomposition.
-/

open AddMonoidAlgebra Diagram FilteredComplex KhovanovB LinearMap Module

namespace Checks.KnightMove

section Page

open DegreeTotal

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {h q : ι → ℤ}
  {A B : ℤ → Submodule R (ι → R)} {F : ℤ → ℤ → Submodule R (ι → R)}
  (hA : ∀ i f, f ∈ A i ↔ ∀ x, f x ≠ 0 → h x = i)
  (hB : ∀ j f, f ∈ B j ↔ ∀ x, f x ≠ 0 → q x = j)
  (hF : ∀ i p f, f ∈ F i p ↔ ∀ x, f x ≠ 0 → h x = i ∧ p ≤ q x)
  {d₀ d₁ : (ι → R) →ₗ[R] (ι → R)} {r : ℤ} (hr : 0 < r)
  (hA₀ : ∀ i, ∀ f ∈ A i, d₀ f ∈ A (i + 1)) (hB₀ : ∀ j, ∀ f ∈ B j, d₀ f ∈ B j)
  (hA₁ : ∀ i, ∀ f ∈ A i, d₁ f ∈ A (i + 1)) (hB₁ : ∀ j, ∀ f ∈ B j, d₁ f ∈ B (j + r))

include hA hB hF hr hA₀ hB₀ hA₁ hB₁ in
/-- Let `d₀` keep a degree and `d₁` raise it by `r`.  Then the page of index `r` of `d₀ + d₁` is the
homology of `d₀`, degree by degree. -/
theorem nonempty_page_equiv (i p : ℤ) :
    Nonempty (page (d₀ + d₁) (d₀ + d₁) (F (i - 1)) (F i) (F (i + 1)) r p ≃ₗ[R]
      (↥(ker d₀ ⊓ (A i ⊓ B p)) ⧸
        ((A (i - 1) ⊓ B p).map d₀).comap (ker d₀ ⊓ (A i ⊓ B p)).subtype)) := by
  have hAF : ∀ {i p j f}, f ∈ A i → f ∈ B j → p ≤ j → f ∈ F i p := fun ha hb hp =>
    (hF _ _ _).2 fun x hx => ⟨(hA _ _).1 ha x hx, hp.trans ((hB _ _).1 hb x hx).ge⟩
  have hFA : ∀ {i p f}, f ∈ F i p → f ∈ A i := fun hf =>
    (hA _ _).2 fun x hx => ((hF _ _ _).1 hf x hx).1
  have h0 : ∀ {i p j f}, f ∈ F i p → j < p → restr R q j f = 0 := fun hf hj => funext fun x => by
    rw [restr_apply]
    split_ifs with hx
    · by_contra hne
      exact absurd ((hF _ _ _).1 hf x hne).2 (by omega)
    · rfl
  have hsub : ∀ {i p f}, f ∈ F i p → restr R q p f - f ∈ F i (p + 1) := fun hf =>
    (hF _ _ _).2 fun x hx => by
      rw [Pi.sub_apply, restr_apply] at hx
      split_ifs at hx with hq
      · simp at hx
      · obtain ⟨h1, h2⟩ := (hF _ _ _).1 hf x (by simpa using hx)
        exact ⟨h1, by omega⟩
  have hc₀ : ∀ j f, restr R q j (d₀ f) = d₀ (restr R q j f) := restr_comm hB hB₀
  have hc₁ : ∀ j f, restr R q j (d₁ f) = d₁ (restr R q (j - r) f) := fun j f => by
    have := restr_map (e := Equiv.addRight r) hB hB₁ (j - r) f
    rwa [show Equiv.addRight r (j - r) = j from sub_add_cancel j r] at this
  let ψ : ↥(ker d₀ ⊓ (A i ⊓ B p)) →ₗ[R] ↥(cycles (d₀ + d₁) (F i) (F (i + 1)) r p) :=
    Submodule.inclusion fun z hz => mem_cycles.2 ⟨hAF hz.2.1 hz.2.2 le_rfl, by
      rw [LinearMap.add_apply, mem_ker.1 hz.1, zero_add]
      exact hAF (hA₁ _ _ hz.2.1) (hB₁ _ _ hz.2.2) le_rfl⟩
  refine ⟨(LinearEquiv.ofBijective (Submodule.mapQ _ _ ψ ?_) ⟨?_, ?_⟩).symm⟩
  · rintro z ⟨w, ⟨hwA, hwB⟩, hwz⟩
    change (z : ι → R) ∈ boundaries _ _ _ _ _ _ _
    have hA' := hA₁ _ _ hwA
    have hB' := hB₁ _ _ hwB
    have hA'' := hA₀ _ _ hwA
    rw [sub_add_cancel] at hA' hA''
    refine mem_boundaries.2 ⟨-d₁ w, w, neg_mem (hAF hA' hB' (by omega)), ?_,
      hAF hwA hwB (by omega), ?_, ?_⟩
    · rw [map_neg, LinearMap.add_apply]
      exact neg_mem (add_mem (hAF (hA₀ _ _ hA') (hB₀ _ _ hB') le_rfl)
        (hAF (hA₁ _ _ hA') (hB₁ _ _ hB') (by omega)))
    · exact add_mem (hAF hA'' (hB₀ _ _ hwB) le_rfl) (hAF hA' hB' (by omega))
    · rw [LinearMap.add_apply, hwz, Submodule.subtype_apply]
      abel
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hu
    obtain ⟨a, b, ha, -, hb, -, hz⟩ := mem_boundaries.1 (show (z : ι → R) ∈ _ from hu)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨restr R q p b, ⟨restr_mem_of_mem hA (hFA hb) p, restr_mem hB p b⟩, ?_⟩
    have := congrArg (restr R q p) hz
    rw [restr_of_mem hB z.2.2.2, map_add, LinearMap.add_apply, map_add, h0 ha (by omega), hc₀, hc₁,
      h0 hb (show p - r < p - r + 1 by omega), map_zero, add_zero, zero_add] at this
    exact this.symm
  · intro u
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨hz1, hz2⟩ := mem_cycles.1 hz
    have hk : d₀ (restr R q p z) = 0 := by
      have := h0 hz2 (show p < p + r by omega)
      rwa [LinearMap.add_apply, map_add, hc₀, hc₁, h0 hz1 (show p - r < p by omega),
        map_zero, add_zero] at this
    have hrA := restr_mem_of_mem (q := q) hA (hFA hz1) p
    refine ⟨Submodule.mkQ _ ⟨restr R q p z, hk, hrA, restr_mem hB p z⟩, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change restr R q p z - z ∈ boundaries _ _ _ _ _ _ _
    refine mem_boundaries.2 ⟨_, 0, hsub hz1, ?_, zero_mem _, by simp, by simp⟩
    rw [map_sub]
    refine sub_mem ?_ hz2
    rw [LinearMap.add_apply, hk, zero_add]
    exact hAF (hA₁ _ _ hrA) (hB₁ _ _ (restr_mem hB p z)) le_rfl

end Page

variable {D : PD}

/-- Where Lee's differential differs from Khovanov's, it raises the quantum degree by `4`. -/
theorem degree_of_leeIncidence_sub_ne_zero (o : D.Orientation) {x y : EnhancedState D}
    (h : leeIncidence D x y - incidence D x y ≠ 0) :
    y.homologicalDegree o = x.homologicalDegree o + 1 ∧
      y.quantumDegree o = x.quantumDegree o + 4 := by
  have e : leeIncidence D x y - incidence D x y = CubeCommutes.cubeIncidence D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      (fun a b c => leeMulCoeff a b c - mulCoeff a b c)
      (fun a b c => leeComulCoeff a b c - comulCoeff a b c)
      (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
    rw [leeIncidence, incidence, cubeIncidence_eq_of_isPlanar D.isPlanar,
      cubeIncidence_eq_of_isPlanar D.isPlanar]
    unfold CubeCommutes.cubeIncidence
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [e] at h
  obtain ⟨c, hc, hy, hcase⟩ := CubeDegree.labelSum_of_cubeIncidence_ne_zero D.circleOf _ _
    D.circleOf_surjective (mergeOrSplit_of_isPlanar D.isPlanar) _ _
    (fun b => if b then -1 else 1) h
  have hh := CubeDegree.height_of_update hc hy
  rw [homologicalDegree_eq_height, homologicalDegree_eq_height, quantumDegree_eq_qDegree,
    quantumDegree_eq_qDegree, hh]
  refine ⟨by ring, ?_⟩
  unfold CubeDegree.qDegree
  rcases hcase with ⟨hne, hsum⟩ | ⟨hne, hsum⟩
  · obtain ⟨h1, h2, h3⟩ := (by decide : ∀ u v w, leeMulCoeff u v w - mulCoeff u v w ≠ 0 →
      u = true ∧ v = true ∧ w = false) _ _ _ hne
    simp only [h1, h2, h3, if_true, Bool.false_eq_true, if_false] at hsum
    omega
  · obtain ⟨h1, h2, h3⟩ := (by decide : ∀ u v w, leeComulCoeff u v w - comulCoeff u v w ≠ 0 →
      u = true ∧ v = false ∧ w = false) _ _ _ hne
    simp only [h1, h2, h3, if_true, Bool.false_eq_true, if_false] at hsum
    omega

/-- The part of Lee's differential beside Khovanov's has the bidegree `(1, 4)`. -/
theorem leeDifferential_sub_mem (o : D.Orientation) :
    (∀ i, ∀ f ∈ homologicalGrading ℚ D o i,
        (leeDifferential D - differential ℚ D) f ∈ homologicalGrading ℚ D o (i + 1)) ∧
      ∀ j, ∀ f ∈ quantumGrading ℚ D o j,
        (leeDifferential D - differential ℚ D) f ∈ quantumGrading ℚ D o (j + 4) := by
  have key : ∀ f y, (leeDifferential D - differential ℚ D) f y ≠ 0 → ∃ x, f x ≠ 0 ∧
      y.homologicalDegree o = x.homologicalDegree o + 1 ∧
        y.quantumDegree o = x.quantumDegree o + 4 := fun f y hy => by
    rw [LinearMap.sub_apply, Pi.sub_apply, leeDifferential_apply, differential_apply,
      ← Finset.sum_sub_distrib] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [← mul_sub, ← Int.cast_sub] at hx
    exact ⟨x, left_ne_zero_of_mul hx,
      degree_of_leeIncidence_sub_ne_zero o (Int.cast_ne_zero.1 (right_ne_zero_of_mul hx))⟩
  constructor
  · refine fun i f hf => (mem_homologicalGrading_iff_forall o).2 fun y hy => ?_
    obtain ⟨x, hx, h, -⟩ := key f y hy
    rw [h, (mem_homologicalGrading_iff_forall o).1 hf x hx]
  · refine fun j f hf => (mem_quantumGrading_iff_forall o).2 fun y hy => ?_
    obtain ⟨x, hx, -, h⟩ := key f y hy
    rw [h, (mem_quantumGrading_iff_forall o).1 hf x hx]

/-- The steps of the filtration in terms of the two degrees of the generators. -/
theorem mem_qFiltrationDegree (o : D.Orientation) (i p : ℤ) (f : EnhancedState D → ℚ) :
    f ∈ qFiltrationDegree D o i p ↔
      ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ p ≤ x.quantumDegree o := by
  rw [mem_qFiltrationDegree_iff]
  refine forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => ?_
  rw [quantumDegree_eq_qDegree, ← qDegree_eq_cube]

/-- The first page has the dimensions of Khovanov homology. -/
theorem finrank_leePage_one (o : D.Orientation) (i j : ℤ) :
    finrank ℚ (leePage D o 1 i j) = finrank ℚ (homology ℚ D o i j) := by
  obtain ⟨e⟩ := nonempty_page_equiv (fun _ _ => mem_homologicalGrading_iff_forall o)
    (fun _ _ => mem_quantumGrading_iff_forall o) (mem_qFiltrationDegree o)
    (show (0 : ℤ) < 4 by decide)
    (differential_mem_gradings D.isPlanar o).1 (differential_mem_gradings D.isPlanar o).2
    (leeDifferential_sub_mem o).1 (leeDifferential_sub_mem o).2 i j
  obtain ⟨e'⟩ := nonempty_bidegree_equiv_homology (R := ℚ) o i j
  rw [add_sub_cancel] at e
  exact (e.trans e').finrank_eq

/-- The dimension that a page loses at a bidegree: the ranks of the two differentials there. -/
theorem finrank_leePage_eq_add_rank (o : D.Orientation) (k : ℕ) (i j : ℤ) :
    finrank ℚ (leePage D o k i j) = finrank ℚ (leePage D o (k + 1) i j) +
      (finrank ℚ (range (leePageDifferential D o k i j)) +
        finrank ℚ (range (leePageDifferential D o k (i - 1) (j - 4 * k)))) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 4 * (k : ℤ) := ⟨j - 4 * k, by ring⟩
  rw [add_sub_cancel_right, add_sub_cancel_right]
  have : FiniteDimensional ℚ (leePage D o k (i + 1) (j + 4 * k)) := Module.Finite.quotient ℚ _
  obtain ⟨e⟩ := nonempty_homology_leePageDifferential_equiv o k i j
  have hq := Submodule.finrank_quotient_add_finrank
    ((range (leePageDifferential D o k i j)).submoduleOf
      (ker (leePageDifferential D o k (i + 1) (j + 4 * k))))
  rw [(Submodule.submoduleOfEquivOfLe
    (range_le_ker_iff.2 (leePageDifferential_comp o k i j))).finrank_eq, e.finrank_eq] at hq
  have hk := finrank_range_add_finrank_ker (leePageDifferential D o k (i + 1) (j + 4 * k))
  omega

/-- **Knight moves of all lengths.**  The Poincaré series of the rational Khovanov homology of a
knot is `q ^ s * (q + q⁻¹)` plus the sum over the lengths `l ≥ 1` of `f l * (1 + t * q ^ (4 * l))`,
where `s` is Rasmussen's invariant and the coefficients of the Laurent polynomial `f l` are the
ranks of the differential `d_l` of the Lee spectral sequence.  The sum may be taken up to any large
length. -/
theorem exists_forall_eq_sum_rank (o : D.Orientation) (h : D.numComponentsB = 1) :
    ∃ (P : AddMonoidAlgebra ℕ (ℤ × ℤ)) (f : ℕ → AddMonoidAlgebra ℕ (ℤ × ℤ)) (N : ℕ),
      (∀ i j, P.coeff (i, j) = finrank ℚ (homology ℚ D o i j)) ∧
      (∀ l i j, (f l).coeff (i, j) = finrank ℚ (range (leePageDifferential D o l i j))) ∧
      ∀ n, N ≤ n → P = monomial 0 (rasmussenS D o) * (monomial 0 1 + monomial 0 (-1)) +
        ∑ l ∈ Finset.Icc 1 n, f l * (1 + monomial 1 (4 * l)) := by
  classical
  let S : Finset (ℤ × ℤ) :=
    Finset.univ.image fun x : EnhancedState D => (x.homologicalDegree o, x.quantumDegree o)
  have hS : ∀ k p, finrank ℚ (leePage D o k p.1 p.2) ≠ 0 → p ∈ S := fun k p hp => by
    by_contra hpS
    have : Subsingleton (leePage D o k p.1 p.2) := by
      refine subsingleton_page_of_eq_succ _ _ _ _ _ _ _ (le_antisymm (fun f hf => ?_)
        (qFiltrationDegree_antitone o _ (by omega)))
      rw [mem_qFiltrationDegree] at hf ⊢
      refine fun x hx => ⟨(hf x hx).1, lt_of_le_of_ne (hf x hx).2 fun hq => hpS ?_⟩
      exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, Prod.ext (hf x hx).1 hq.symm⟩
    exact hp finrank_zero_of_subsingleton
  have hS' : ∀ k p, finrank ℚ (range (leePageDifferential D o k p.1 p.2)) ≠ 0 → p ∈ S :=
    fun k p hp => hS k p fun h0 => hp (by
      have : FiniteDimensional ℚ (leePage D o k p.1 p.2) := Module.Finite.quotient ℚ _
      have := finrank_range_le (leePageDifferential D o k p.1 p.2)
      omega)
  let e : ℕ → AddMonoidAlgebra ℕ (ℤ × ℤ) := fun k =>
    ofCoeff (Finsupp.onFinset S (fun p => finrank ℚ (leePage D o k p.1 p.2)) (hS k))
  let f : ℕ → AddMonoidAlgebra ℕ (ℤ × ℤ) := fun k =>
    ofCoeff (Finsupp.onFinset S (fun p => finrank ℚ (range (leePageDifferential D o k p.1 p.2)))
      (hS' k))
  have hstep : ∀ k, e k = e (k + 1) + f k * (1 + monomial 1 (4 * k)) := fun k => by
    ext ⟨i, j⟩
    rw [mul_add, mul_one, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      coeff_mul_single_eq_coeff_mul (i - 1, j - 4 * k), mul_one]
    · exact finrank_leePage_eq_add_rank o k i j
    · exact fun p _ => eq_sub_iff_add_eq.symm
  have hsum : ∀ n, e 1 = e (n + 1) + ∑ l ∈ Finset.Icc 1 n, f l * (1 + monomial 1 (4 * l)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hstep (n + 1), Finset.sum_Icc_succ_top (by omega), add_assoc, add_comm (f _ * _)]
  obtain ⟨N, hN⟩ := FurtherTheory.exists_forall_leePage_of_numComponentsB_eq_one o h
  refine ⟨e 1, f, N, fun i j => finrank_leePage_one o i j, fun _ _ _ => rfl, fun n hn => ?_⟩
  rw [hsum n]
  congr 1
  ext ⟨i, j⟩
  obtain ⟨h1, h2⟩ := hN (n + 1) (by omega) i j
  change finrank ℚ (leePage D o (n + 1) i j) = _
  simp only [mul_add, single_mul_single, coeff_add, Finsupp.add_apply, coeff_single,
    Finsupp.single_apply, Prod.mk_add_mk, Prod.mk.injEq, add_zero, mul_one]
  by_cases hij : i = 0 ∧ (j = rasmussenS D o - 1 ∨ j = rasmussenS D o + 1)
  · rw [h1 hij]
    split_ifs <;> omega
  · have := h2 hij
    rw [finrank_zero_of_subsingleton]
    split_ifs <;> omega

end Checks.KnightMove
