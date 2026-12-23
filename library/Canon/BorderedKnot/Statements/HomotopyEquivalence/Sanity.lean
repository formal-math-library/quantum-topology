/-
Tests of homotopy equivalence of bigraded complexes.
-/
import Canon.BorderedKnot.Statements.HomotopyEquivalence
import Canon.BorderedKnot.VHomology.Sanity
import Canon.Models.FurtherNotions.BigradedChainComplex
import Canon.Models.FurtherNotions.FilteredHomotopyType
import Canon.Models.FurtherNotions.HatHomotopy

/-!
# Tests of homotopy equivalence of bigraded complexes

* An equivalence relation on complexes, which gives isomorphic bigraded homologies, also after `v`
  is set to zero.
* Generators of two bidegrees are not equivalent; a pair of generators joined by `v ^ k` is
  equivalent to nothing only for `k = 0`; a pair joined by a unit can be cancelled next to a third
  generator.
* Chain homotopic maps have equivalent mapping cones.
* Two diagrams of the unknot are equivalent, the trefoil is not equivalent to them.
* Setting `v` to one: the relation is filtered chain homotopy equivalence of the complexes over the
  field with two elements, filtered by the Alexander grading.
* The relation is Mathlib's homotopy equivalence of chain complexes of modules over `F[v]`, with
  maps that keep the Alexander grading; and the maps can be given by their matrices in the
  homogeneous bases.
-/

namespace FurtherNotions

namespace HomotopyEquivalenceSanity

open BorderedKnot BigradedVComplex Polynomial
open BigradedBaseChange (baseMap)
open BigradedChainComplex (chainComplex KeepsAlexander)
open FilteredHomotopyType (alexanderLevel atOne maslovPart)
open VHomologySanity (arrow point)

set_option maxSynthPendingDepth 3

/-! ### An equivalence relation -/

/-- A bigraded module with an endomorphism is equivalent to itself exactly when it is a complex. -/
theorem self_iff : ∀ {w : ℚ} (C : BigradedVComplex w),
    BigradedHomotopyEquivalent C C ↔ C.IsComplex :=
  fun C => ⟨fun h => h.1, fun h => bigradedHomotopyEquivalent_iff.2 ⟨h, h, .refl C⟩⟩

/-- The relation is symmetric. -/
theorem symmetric : ∀ {w : ℚ} {C C' : BigradedVComplex w},
    BigradedHomotopyEquivalent C C' → BigradedHomotopyEquivalent C' C := fun h => by
  obtain ⟨h1, h2, h3⟩ := bigradedHomotopyEquivalent_iff.1 h
  exact bigradedHomotopyEquivalent_iff.2 ⟨h2, h1, h3.symm⟩

/-- The relation is transitive. -/
theorem transitive : ∀ {w : ℚ} {C C' C'' : BigradedVComplex w}, BigradedHomotopyEquivalent C C' →
    BigradedHomotopyEquivalent C' C'' → BigradedHomotopyEquivalent C C'' := fun h h' => by
  obtain ⟨h1, h2, h3⟩ := bigradedHomotopyEquivalent_iff.1 h
  obtain ⟨-, h4, h5⟩ := bigradedHomotopyEquivalent_iff.1 h'
  exact bigradedHomotopyEquivalent_iff.2 ⟨h1, h4, h3.trans h5⟩

/-- **Homotopy equivalent complexes have isomorphic homologies** as bigraded modules. -/
theorem homology_iso : ∀ {w : ℚ} {C C' : BigradedVComplex w}, BigradedHomotopyEquivalent C C' →
    ∃ e : C.homology ≃ₗ[(ZMod 2)[X]] C'.homology, IsHomologyIso e := fun h =>
  (bigradedHomotopyEquivalent_iff.1 h).2.2.exists_isHomologyIso

/-- **The associated graded homology**: with `v` set to zero, homotopy equivalent complexes have
isomorphic homologies in every bidegree. -/
theorem hatHomology_iso : ∀ {C C' : BigradedVComplex 1}, BigradedHomotopyEquivalent C C' →
    ∀ d s, Nonempty (C.extendScalars.hatHomology d s ≃ₗ[ZMod 2] C'.extendScalars.hatHomology d s) :=
  HatHomotopy.nonempty_hatHomology_equiv

/-! ### Bidegrees -/

/-- A complex with one generator. -/
theorem isComplex_point (w : ℚ) (d : ℤ) (s : ℚ) : (point w d s).IsComplex :=
  ⟨fun _ _ => by simp, fun _ _ _ h => absurd (coeff_zero _) h⟩

/-- **The bidegrees are kept**: complexes with one generator are equivalent only if the generators
have the same bidegree. -/
theorem point_iff : ∀ (d d' : ℤ) (s s' : ℚ),
    BigradedHomotopyEquivalent (point 1 d s) (point 1 d' s') ↔ d = d' ∧ s = s' := by
  refine fun d d' s s' => ⟨fun h => (VHomologySanity.exists_isHomologyIso_point d d' s s').1
    (homology_iso h), ?_⟩
  rintro ⟨rfl, rfl⟩
  exact (self_iff _).2 (isComplex_point 1 d s)

/-! ### One arrow -/

/-- An arrow `x ↦ v ^ k y` is a complex. -/
theorem isComplex_arrow (w : ℚ) (k : ℕ) : (arrow w k).IsComplex := by
  refine ⟨fun g h => Finset.sum_eq_zero fun (j : Fin 2) _ => ?_, fun (g h : Fin 2) n hn => ?_⟩
  · by_cases hj : j = 1
    · subst hj
      simp
    · simp [hj]
  · by_cases hgh : g = 0 ∧ h = 1
    · obtain ⟨rfl, rfl⟩ := hgh
      have hk : n = k := by
        by_contra h0
        exact hn (by simp [coeff_X_pow, h0])
      subst hk
      simp
    · exact absurd (by simp [hgh]) hn

/-- **A cancelling pair**: two generators joined by an arrow with coefficient `v ^ k` are
equivalent to nothing exactly when `k = 0`. -/
theorem arrow_contractible_iff : ∀ (w : ℚ) (k : ℕ),
    BigradedHomotopyEquivalent (arrow w k) (BigradedVComplex.zero w) ↔ k = 0 := by
  classical
  intro w k
  constructor
  · intro h
    obtain ⟨e, -⟩ := homology_iso h
    obtain ⟨y, -, hy, -⟩ := VHomologySanity.arrow_homology w k
    have hsub : Subsingleton (BigradedVComplex.zero w).homology := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨z, rfl⟩ := VHomologySanity.classOf_surjective _ a
      obtain ⟨z', rfl⟩ := VHomologySanity.classOf_surjective _ b
      exact congrArg _ (Subtype.ext (Finsupp.ext fun g => g.elim))
    have h0 : y = 0 := e.injective (hsub.elim _ _)
    have h1 := (hy 1).1 (by rw [h0, smul_zero])
    exact Nat.eq_zero_of_not_pos fun hk => by
      have := (X_pow_dvd_iff.1 h1) 0 hk
      simp at this
  · rintro rfl
    refine bigradedHomotopyEquivalent_iff.2 ⟨isComplex_arrow w 0,
      ⟨fun g => g.elim, fun g => g.elim⟩, ?_⟩
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] :=
      Matrix.of fun g h => if g = 1 ∧ h = 0 then 1 else 0
    refine HomotopyEquivalent.of_matrices (C := arrow w 0) (C' := BigradedVComplex.zero w)
      (P := 0) (Q := 0) (A := A) (B := 0) (by simp) (by simp) ?_ (Matrix.ext fun g => g.elim)
      (isGradedMatrix_zero 0) (isGradedMatrix_zero 0) (fun (g h : Fin 2) n hn => ?_)
      (isGradedMatrix_zero 1)
    · refine Matrix.ext fun (g h : Fin 2) => ?_
      rw [Matrix.zero_mul, zero_add, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      change _ = (∑ j : Fin 2, _) + ∑ j : Fin 2, _
      fin_cases g <;> fin_cases h <;> simp [A, BigradedVComplex.matrix]
    · by_cases hgh : g = 1 ∧ h = 0
      · obtain ⟨rfl, rfl⟩ := hgh
        have hk : n = 0 := by
          by_contra h0
          exact hn (by simp [A, coeff_one, h0])
        subst hk
        simp
      · exact absurd (by simp [A, hgh]) hn

/-- Three generators `a`, `b` and `c` with `b ↦ c + v ^ k a`. -/
noncomputable abbrev zigzag (w : ℚ) (k : ℕ) : BigradedVComplex w where
  Gen := Fin 3
  fintype := inferInstance
  maslov g := if g = 1 then 1 else 0
  alexander g := if g = 0 then 0 else k * w
  coefficient g h := if g = 1 ∧ h = 2 then 1 else if g = 1 ∧ h = 0 then X ^ k else 0

/-- **Cancellation**: the pair joined by a unit can be left out, and the third generator keeps its
bidegree. -/
theorem zigzag_equivalent : ∀ (w : ℚ) (k : ℕ),
    BigradedHomotopyEquivalent (zigzag w k) (point w 0 0) := by
  classical
  intro w k
  have hdeg : ∀ (g h : Fin 3) n, ((zigzag w k).coefficient g h).coeff n ≠ 0 →
      (g = 1 ∧ h = 2 ∧ n = 0) ∨ (g = 1 ∧ h = 0 ∧ n = k) := by
    intro g h n hn
    by_cases h1 : g = 1 ∧ h = 2
    · refine .inl ⟨h1.1, h1.2, by_contra fun h0 => hn ?_⟩
      simp [h1, coeff_one, h0]
    · by_cases h2 : g = 1 ∧ h = 0
      · refine .inr ⟨h2.1, h2.2, by_contra fun h0 => hn ?_⟩
        simp [h2, coeff_X_pow, h0]
      · exact absurd (by simp [h1, h2]) hn
  refine bigradedHomotopyEquivalent_iff.2 ⟨⟨fun (g h : Fin 3) => ?_, fun (g h : Fin 3) n hn => ?_⟩,
    isComplex_point w 0 0, ?_⟩
  · refine Finset.sum_eq_zero fun (j : Fin 3) _ => ?_
    fin_cases j <;> simp
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hdeg g h n hn <;> simp
  · let P : Matrix (Fin 3) Unit (ZMod 2)[X] :=
      Matrix.of fun g _ => if g = 0 then 1 else if g = 2 then X ^ k else 0
    let Q : Matrix Unit (Fin 3) (ZMod 2)[X] := Matrix.of fun _ h => if h = 0 then 1 else 0
    let A : Matrix (Fin 3) (Fin 3) (ZMod 2)[X] :=
      Matrix.of fun g h => if g = 2 ∧ h = 1 then 1 else 0
    have hone : ∀ n : ℕ, (1 : (ZMod 2)[X]).coeff n ≠ 0 → n = 0 := fun n hn => by
      by_contra h0
      exact hn (by simp [coeff_one, h0])
    have two : ∀ p : (ZMod 2)[X], p + p = 0 := fun p => Polynomial.ext fun n => by
      rw [coeff_add]
      exact (show ∀ r : ZMod 2, r + r = 0 by decide) _
    refine HomotopyEquivalent.of_matrices (C := zigzag w k) (C' := point w 0 0) (P := P) (Q := Q)
      (A := A) (B := 0) ?_ ?_ ?_ ?_ (fun (g : Fin 3) _ n hn => ?_) (fun _ (h : Fin 3) n hn => ?_)
      (fun (g h : Fin 3) n hn => ?_) (isGradedMatrix_zero 1)
    · refine Matrix.ext fun (g : Fin 3) _ => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      change (∑ j : Fin 3, _) = ∑ j : Unit, _
      fin_cases g <;> simp [P, BigradedVComplex.matrix, Fin.sum_univ_three, two]
    · refine Matrix.ext fun _ (g : Fin 3) => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      change (∑ j : Unit, _) = ∑ j : Fin 3, _
      fin_cases g <;> simp [Q, BigradedVComplex.matrix]
    · refine Matrix.ext fun (g h : Fin 3) => ?_
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      change (∑ j : Unit, _) + _ = (∑ j : Fin 3, _) + ∑ j : Fin 3, _
      fin_cases g <;> fin_cases h <;> simp [P, Q, A, BigradedVComplex.matrix, two]
    · refine Matrix.ext fun _ _ => ?_
      rw [Matrix.add_apply, Matrix.mul_apply]
      change (∑ j : Fin 3, _) + _ = _
      simp [P, Q, Fin.sum_univ_three, two]
    · fin_cases g
      · simp [hone n (by simpa [P] using hn)]
      · simp [P] at hn
      · have : n = k := by
          by_contra h0
          exact hn (by simp [P, coeff_X_pow, h0])
        subst this
        simp
    · fin_cases h
      · simp [hone n (by simpa [Q] using hn)]
      · simp [Q] at hn
      · simp [Q] at hn
    · by_cases hgh : g = 2 ∧ h = 1
      · obtain ⟨rfl, rfl⟩ := hgh
        simp [hone n (by simpa [A] using hn)]
      · exact absurd (by simp [A, hgh]) hn

/-! ### Mapping cones -/

/-- The mapping cone of a map from `C` to `C'`: the generators of `C`, their Maslov gradings raised
by one, and those of `C'`, with the differential `(x, y) ↦ (∂ x, f x + ∂ y)`. -/
noncomputable abbrev cone {w : ℚ} {C C' : BigradedVComplex w}
    (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]) : BigradedVComplex w where
  Gen := C.Gen ⊕ C'.Gen
  fintype := inferInstance
  maslov := Sum.elim (C.maslov · + 1) C'.maslov
  alexander := Sum.elim C.alexander C'.alexander
  coefficient := Matrix.fromBlocks C.coefficient (fun g => f (Finsupp.single g 1)) 0 C'.coefficient

/-- The matrix of a mapping cone. -/
theorem matrix_cone {w : ℚ} {C C' : BigradedVComplex w} (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) :
    (cone (linearMap P)).matrix = Matrix.fromBlocks C.matrix P 0 C'.matrix :=
  congrArg (fun Q => Matrix.fromBlocks C.matrix Q 0 C'.matrix)
    (Matrix.ext fun g h => bigradedMap_single P g h)

/-- Matrices between mapping cones. -/
theorem isGradedMatrix_cone {w : ℚ} {C C' : BigradedVComplex w}
    {f f' : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]} {e : ℤ}
    {A : Matrix C.Gen C.Gen (ZMod 2)[X]} {B : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    {D : Matrix C'.Gen C'.Gen (ZMod 2)[X]} (hA : IsGradedMatrix C C e A)
    (hB : IsGradedMatrix C C' (e + 1) B) (hD : IsGradedMatrix C' C' e D) :
    IsGradedMatrix (cone f) (cone f') e (Matrix.fromBlocks A B 0 D) := by
  rintro (g | g) (h | h) n hn
  · obtain ⟨h1, h2⟩ := hA g h n hn
    exact ⟨by simp [h1, add_right_comm], h2⟩
  · obtain ⟨h1, h2⟩ := hB g h n hn
    exact ⟨h1.trans (by simp [add_assoc, add_comm]), h2⟩
  · exact absurd (coeff_zero n) hn
  · exact hD g h n hn

/-- The cone of a chain map is a complex. -/
theorem isComplex_cone : ∀ {w : ℚ} {C C' : BigradedVComplex w}
    (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]), C.IsComplex → C'.IsComplex →
    HasMaslovDegree C C' 0 f → C'.differential ∘ₗ f = f ∘ₗ C.differential → (cone f).IsComplex := by
  intro w C C' f hC hC' hf hf'
  obtain ⟨P, rfl⟩ := exists_bigradedMap_eq f
  have h1 : C.matrix * C.matrix = 0 := Matrix.ext fun g k => hC.1 g k
  have h2 : C'.matrix * C'.matrix = 0 := Matrix.ext fun g k => hC'.1 g k
  have h3 : (cone (linearMap P)).matrix * (cone (linearMap P)).matrix = 0 := by
    rw [matrix_cone, Matrix.fromBlocks_multiply, comm_bigradedMap_iff.1 hf', matrix_add_self]
    simp [h1, h2]
  have h4 : IsGradedMatrix (cone (linearMap P)) (cone (linearMap P)) (-1)
      (cone (linearMap P)).matrix := by
    rw [matrix_cone]
    exact isGradedMatrix_cone (fun g k n hn => hC.2 g k n hn)
      (hasMaslovDegree_matrix_iff.1 hf) fun g k n hn => hC'.2 g k n hn
  exact ⟨fun g k => congrFun (congrFun h3 g) k, fun g k n hn => h4 g k n hn⟩

/-- **Chain homotopic maps have homotopy equivalent mapping cones.** -/
theorem cone_equivalent : ∀ {w : ℚ} {C C' : BigradedVComplex w}
    (f f' h : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]),
    C.IsComplex → C'.IsComplex →
    HasMaslovDegree C C' 0 f ∧ C'.differential ∘ₗ f = f ∘ₗ C.differential →
    HasMaslovDegree C C' 0 f' ∧ C'.differential ∘ₗ f' = f' ∘ₗ C.differential →
    HasMaslovDegree C C' 1 h ∧ f - f' = C'.differential ∘ₗ h + h ∘ₗ C.differential →
    BigradedHomotopyEquivalent (cone f) (cone f') := by
  intro w C C' f f' h hC hC' hf hf' hh
  refine bigradedHomotopyEquivalent_iff.2 ⟨isComplex_cone f hC hC' hf.1 hf.2,
    isComplex_cone f' hC hC' hf'.1 hf'.2, ?_⟩
  obtain ⟨P, rfl⟩ := exists_bigradedMap_eq f
  obtain ⟨P', rfl⟩ := exists_bigradedMap_eq f'
  obtain ⟨A, rfl⟩ := exists_bigradedMap_eq h
  have hA : P + P' = C.matrix * A + A * C'.matrix := by
    refine bigradedMap_injective (LinearMap.ext fun v => ?_)
    have hneg : ∀ v : C'.Gen →₀ (ZMod 2)[X], -v = v := fun v =>
      Finsupp.ext fun a => Polynomial.ext fun n => (show ∀ r : ZMod 2, -r = r by decide) _
    have := LinearMap.congr_fun hh.2 v
    rw [LinearMap.sub_apply, sub_eq_add_neg, hneg] at this
    rw [linearMap_add, linearMap_add, linearMap_mul, linearMap_mul, this, add_comm]
    rfl
  classical
  have key : ∀ R R' : Matrix C.Gen C'.Gen (ZMod 2)[X],
      R + R' = C.matrix * A + A * C'.matrix →
      (cone (linearMap R)).matrix * Matrix.fromBlocks 1 A 0 1 =
        Matrix.fromBlocks 1 A 0 1 * (cone (linearMap R')).matrix := fun R R' hR => by
    have h0 : C.matrix * A + R = R' + A * C'.matrix := eq_of_add_eq_zero <| by
      rw [show C.matrix * A + R + (R' + A * C'.matrix) =
        R + R' + (C.matrix * A + A * C'.matrix) by abel, hR, matrix_add_self]
    rw [matrix_cone, matrix_cone, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [h0]
  have hsq : (Matrix.fromBlocks 1 A 0 1 : Matrix (C.Gen ⊕ C'.Gen) (C.Gen ⊕ C'.Gen) (ZMod 2)[X]) *
      Matrix.fromBlocks 1 A 0 1 + 1 = 0 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp [matrix_add_self]
  have hdeg := fun R R' : Matrix C.Gen C'.Gen (ZMod 2)[X] =>
    isGradedMatrix_cone (f := linearMap R) (f' := linearMap R') isGradedMatrix_one
      (hasMaslovDegree_matrix_iff.1 hh.1) isGradedMatrix_one
  refine HomotopyEquivalent.of_matrices (A := 0) (B := 0) (key P P' hA) (key P' P ?_) ?_ ?_
    (by convert hdeg P P') (by convert hdeg P' P) (isGradedMatrix_zero 1) (isGradedMatrix_zero 1)
  · rw [add_comm, hA]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    convert hsq
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    convert hsq

/-! ### Knots -/

/-- **Two diagrams of the unknot** have homotopy equivalent complexes over `F[v]`. -/
theorem circle_curl : BigradedHomotopyEquivalent KauffmanStateSanity.circle.vComplex
    ComplexSanity.curl.vComplex := by
  obtain ⟨⟨⟨g⟩, hs⟩, hg⟩ := ComplexSanity.circle_gen
  obtain ⟨⟨g'⟩, hs', hg'⟩ := ComplexSanity.curl_gen
  obtain ⟨-, h1, h2⟩ := ComplexSanity.complex_even KauffmanStateSanity.circle
  obtain ⟨h3, h4, h5⟩ := ComplexSanity.complex_even ComplexSanity.curl
  have h0 := ComplexSanity.circle_differential.2
  refine bigradedHomotopyEquivalent_iff.2 ⟨h1, h4, homotopyEquivalent_of_restrictToSquare h2 h5
    (homotopyEquivalent_of_equiv ⟨fun _ => g', fun _ => g, fun x => hs.elim g x,
      fun x => hs'.elim g' x⟩ (fun x => ?_) (fun x => ?_) fun x y => ?_)⟩
  · exact (hg' g').2.1.trans (hg x).1.symm
  · exact (hg' g').2.2.trans (hg x).2.1.symm
  · refine Eq.trans (Polynomial.ext fun n => by_contra fun hn => ?_) (h0 x y).symm
    have h1 : _ = ComplexSanity.curl.complex.maslov g' - 1 := (h3.2 _ _ n hn).1
    exact absurd h1 (ne_of_gt (sub_one_lt _))

/-- **The trefoil is told from the unknot**. -/
theorem circle_not_trefoil : ¬ BigradedHomotopyEquivalent KauffmanStateSanity.circle.complex
    PlatTrefoil.diagram.complex := fun h => by
  obtain ⟨e, -⟩ := homology_iso h
  exact VHomologySanity.circle_not_iso_trefoil.false e

/-! ### The filtered homotopy type -/

/-- **The filtered homotopy type**: complexes over `F[v]` with integral Alexander gradings are
homotopy equivalent exactly when the complexes over `F` at `v = 1` are so as filtered ones. -/
theorem filtered_iff : ∀ C C' : BigradedVComplex (1 / 2), C.IsComplex → C'.IsComplex →
    (∀ g, ∃ z : ℤ, C.alexander g = z) → (∀ g, ∃ z : ℤ, C'.alexander g = z) →
      (BigradedHomotopyEquivalent C C' ↔
        FloerAnalysis.FilteredHomotopyEquivalent (fun i : Fin 0 => i.elim0)
          (maslovPart C) (alexanderLevel C) (baseMap atOne C.matrix)
          (maslovPart C') (alexanderLevel C') (baseMap atOne C'.matrix)) := by
  intro C C' hC hC' hA hA'
  refine FilteredHomotopyType.homotopyEquivalent_iff (by norm_num) hC hC' (fun g => ?_) fun g => ?_
  · obtain ⟨z, hz⟩ := hA g
    exact ⟨2 * z, by rw [hz]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := hA' g
    exact ⟨2 * z, by rw [hz]; push_cast; ring⟩

/-! ### Chain complexes and matrices -/

/-- **Homotopy equivalence in Mathlib**: bigraded complexes are homotopy equivalent exactly when
there is a homotopy equivalence, in the sense of Mathlib, of their chain complexes of modules over
`F[v]` whose maps and homotopies keep the Alexander grading. -/
theorem homotopyEquiv_iff : ∀ {w : ℚ} (C C' : BigradedVComplex w) (h : C.IsComplex)
    (h' : C'.IsComplex), BigradedHomotopyEquivalent C C' ↔
      ∃ e : HomotopyEquiv (chainComplex C h) (chainComplex C' h'),
        ((∀ i, KeepsAlexander (e.hom.f i)) ∧ ∀ i, KeepsAlexander (e.inv.f i)) ∧
          (∀ i j, KeepsAlexander (e.homotopyHomInvId.hom i j)) ∧
            ∀ i j, KeepsAlexander (e.homotopyInvHomId.hom i j) :=
  fun _ _ => BigradedChainComplex.homotopyEquivalent_iff

/-- **The maps by their matrices** in the homogeneous bases: every entry is homogeneous, and the
laws of the maps are laws of the matrices. -/
theorem matrices_iff : ∀ {w : ℚ} (C C' : BigradedVComplex w), C.IsComplex → C'.IsComplex →
    (BigradedHomotopyEquivalent C C' ↔ HomotopyEquivalent C C') := fun _ _ h h' =>
  bigradedHomotopyEquivalent_iff.trans ⟨fun e => e.2.2, fun e => ⟨h, h', e⟩⟩

end HomotopyEquivalenceSanity

end FurtherNotions
