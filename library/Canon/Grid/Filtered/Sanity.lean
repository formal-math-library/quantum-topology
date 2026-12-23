/-
Tests for filtered complexes over a polynomial ring and for their quasi-isomorphisms.
The levels of a filtered complex are graded submodules, and a quasi-isomorphism preserves the
degree: a filtered complex is not quasi-isomorphic to its degree shift.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.Grid.FilteredQuasiIso
import Canon.Lemmas.Grid.FilteredGraded
import Canon.Lemmas.Grid.HomogeneousLevel
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.ComplexGauge
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

namespace Grid

namespace FilteredSanity

universe u v w w'

section Complex

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial σ k) M] {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ k) M} {d : M →ₗ[MvPolynomial σ k] M}

/-- The grid complex of every grid diagram over the field with two elements, with its Maslov
grading and its Alexander filtration, is a filtered complex; the variable of a column has as
degree the basis vector of the component of the `O` of that column. -/
theorem gridComplex_zmod_two {n : ℕ} (G : Diagram n) :
    IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
      (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup) (G.alexanderFiltration (ZMod 2))
      (G.gridDifferential (ZMod 2) fun _ => 1) := by
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact G.isFilteredComplex_of_comp_eq_zero _ _
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) fun _ => 1)

/-- The grid complex over the field with two elements is a filtered complex that is finitely
generated over the polynomial ring, as all complexes of the source are. -/
theorem gridComplex_zmod_two_finite {n : ℕ} (G : Diagram n) :
    IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
        (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup) (G.alexanderFiltration (ZMod 2))
        (G.gridDifferential (ZMod 2) fun _ => 1) ∧
      Module.Finite (MvPolynomial (Fin n) (ZMod 2))
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  ⟨gridComplex_zmod_two G, inferInstance⟩

/-- The grid complex over the integers, with the signs of a sign assignment, is a filtered
complex. -/
theorem gridComplex_int {n : ℕ} (G : Diagram n) (S : SignAssignment n) :
    IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
      (fun e => (G.maslovPiece ℤ e).toAddSubgroup) (G.alexanderFiltration ℤ)
      (G.gridDifferential ℤ S.sign) := by
  rw [G.gridDifferential_sign ℤ S]
  exact G.isFilteredComplex_of_comp_eq_zero _ _ (G.differential_comp_differential ℤ S)

/-- The grid complex over the integers is a filtered complex whose levels are homogeneous for the
Maslov grading: the level `s` of the Alexander filtration is the sum, over the degrees `d`, of its
intersections with the summands `C⁻_d(G)`; these intersections are the `F_s(C⁻_d)` of the
source. -/
theorem gridComplex_int_level_eq_iSup_inf_maslovPiece {n : ℕ} (G : Diagram n)
    (S : SignAssignment n) (s : G.Component → ℚ) :
    IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
        (fun e => (G.maslovPiece ℤ e).toAddSubgroup) (G.alexanderFiltration ℤ)
        (G.gridDifferential ℤ S.sign) ∧
      (G.alexanderFiltration ℤ s).restrictScalars ℤ =
        ⨆ d : ℤ, (G.alexanderFiltration ℤ s).restrictScalars ℤ ⊓ G.maslovPiece ℤ d := by
  classical
  refine ⟨gridComplex_int G S, le_antisymm (fun c hc => ?_) (iSup_le fun d => inf_le_left)⟩
  have hc' := (G.mem_alexanderFiltration_iff ℤ).1 ((Submodule.restrictScalars_mem ℤ _ c).1 hc)
  rw [← Finsupp.sum_single c]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← MvPolynomial.support_sum_monomial_coeff (c x), ← Finsupp.singleAddHom_apply, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have h1 : Finsupp.singleAddHom x (MvPolynomial.monomial m (MvPolynomial.coeff m (c x))) =
      (MvPolynomial.coeff m (c x)) • Finsupp.single x (MvPolynomial.monomial m (1 : ℤ)) := by
    rw [Finsupp.singleAddHom_apply, Finsupp.smul_single, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one]
  rw [h1]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (G.maslov x - 2 * ∑ i, (m i : ℤ))
    ⟨?_, Submodule.subset_span ⟨x, m, rfl, rfl⟩⟩)
  exact (Submodule.restrictScalars_mem ℤ _ _).2
    (Submodule.subset_span ⟨x, m, hc' x m hm, rfl⟩)

/-- The degrees of the variables being non-negative, the level into which a variable carries the
level `s` is contained in the level `s`. -/
theorem level_sub_weight_le (h : IsFilteredComplex g grade level d) (i : σ) (s : ι → ℚ) :
    level (s - g i) ≤ level s :=
  h.level_sub_le i s

/-- An element that is homogeneous of two different degrees is zero. -/
theorem grade_inf_grade_eq_bot (h : IsFilteredComplex g grade level d) {e e' : ℤ}
    (hee' : e ≠ e') : grade e ⊓ grade e' = ⊥ :=
  h.grade_inf_grade hee'

/-- The homogeneous elements generate the module. -/
theorem iSup_grade_eq_top (h : IsFilteredComplex g grade level d) : ⨆ e, grade e = ⊤ :=
  h.iSup_grade

/-- The levels of a filtered complex are homogeneous submodules in the sense of Mathlib: for a
decomposition of the module into its graded pieces, every homogeneous component of an element of
a level lies in that level. -/
theorem level_isHomogeneous [DirectSum.Decomposition grade]
    (h : IsFilteredComplex g grade level d) (s : ι → ℚ) : (level s).IsHomogeneous grade :=
  fun e _ hx =>
    (le_iSup_inf_grade_iff_isHomogeneous grade _).1 (h.level_le_iSup_inf_grade s) e hx

/-- In a filtered complex, if a finite sum of homogeneous elements of distinct degrees lies in a
level, then every summand lies in that level. -/
theorem mem_level_of_sum_mem_level (h : IsFilteredComplex g grade level d) (s : ι → ℚ)
    (c : ℤ →₀ M) (hc : ∀ e, c e ∈ grade e) (hs : (c.sum fun _ m => m) ∈ level s) (e : ℤ) :
    c e ∈ level s :=
  (le_iSup_inf_grade_iff h.grade_isInternal _).1 (h.level_le_iSup_inf_grade s) c hc hs e

/-- The differential lowers the degree by exactly one: if the boundary of a homogeneous element
of degree `e` is a non-zero homogeneous element of degree `e'`, then `e' = e - 1`. -/
theorem degree_boundary (h : IsFilteredComplex g grade level d) {e e' : ℤ} {m : M}
    (hm : m ∈ grade e) (hdm : d m ∈ grade e') (hne : d m ≠ 0) : e' = e - 1 := by
  by_contra hee'
  have hmem : d m ∈ grade e' ⊓ grade (e - 1) := ⟨hdm, h.d_mem_grade e m hm⟩
  rw [h.grade_inf_grade hee'] at hmem
  exact hne hmem

/-- A variable lowers the degree by exactly two: if the product of a variable with a homogeneous
element of degree `e` is a non-zero homogeneous element of degree `e'`, then `e' = e - 2`. -/
theorem degree_variable (h : IsFilteredComplex g grade level d) (i : σ) {e e' : ℤ} {m : M}
    (hm : m ∈ grade e) (hxm : (MvPolynomial.X i : MvPolynomial σ k) • m ∈ grade e')
    (hne : (MvPolynomial.X i : MvPolynomial σ k) • m ≠ 0) : e' = e - 2 := by
  by_contra hee'
  have hmem : (MvPolynomial.X i : MvPolynomial σ k) • m ∈ grade e' ⊓ grade (e - 2) :=
    ⟨hxm, h.X_smul_mem_grade i e m hm⟩
  rw [h.grade_inf_grade hee'] at hmem
  exact hne hmem

/-- The monomial `a U^m` carries the piece of degree `e` into the piece of degree
`e - 2 (m_1 + ⋯ + m_n)`: the constants have degree `0` and every variable has degree `-2`. -/
theorem monomial_smul_mem_grade (h : IsFilteredComplex g grade level d) (m : σ →₀ ℕ) (a : k)
    {e : ℤ} {x : M} (hx : x ∈ grade e) :
    (MvPolynomial.monomial m a : MvPolynomial σ k) • x ∈
      grade (e - 2 * m.sum fun _ j => (j : ℤ)) :=
  h.monomial_smul_mem_grade m a hx

/-- The monomial `a U^m` carries the level `s` into the level `s - (m_1 g(1) + ⋯ + m_n g(n))`. -/
theorem monomial_smul_mem_level (h : IsFilteredComplex g grade level d) (m : σ →₀ ℕ) (a : k)
    {s : ι → ℚ} {x : M} (hx : x ∈ level s) :
    (MvPolynomial.monomial m a : MvPolynomial σ k) • x ∈ level (s - m.sum fun i j => j • g i) :=
  h.monomial_smul_mem_level m a hx

/-- The boundary of an element of a level lies in every larger level. -/
theorem boundary_mem_level_of_le (h : IsFilteredComplex g grade level d) {s t : ι → ℚ}
    (hst : s ≤ t) {m : M} (hm : m ∈ level s) : d m ∈ level t :=
  h.level_mono s t hst (h.d_mem_level s m hm)

/-- Boundaries are cycles: the image of the differential lies in its kernel. -/
theorem range_le_ker (h : IsFilteredComplex g grade level d) :
    LinearMap.range d ≤ LinearMap.ker d := by
  rintro _ ⟨m, rfl⟩
  exact LinearMap.congr_fun h.d_comp_d m

/-- The shift `C[a, b]` of a filtered complex `C` is a filtered complex: its piece of degree `e`
is the piece of degree `e + a` of `C` and its level `s` is the level `s + b` of `C`. -/
theorem shift_isFilteredComplex (h : IsFilteredComplex g grade level d) (a : ℤ) (b : ι → ℚ) :
    IsFilteredComplex g (fun e => grade (e + a)) (fun s => level (s + b)) d :=
  h.shift a b

/-- On the sum of three shifted copies of a non-zero graded and filtered module, the map
`(a, b, c) ↦ (0, a, b)`, which lowers the degree by one and respects the levels, is not the
differential of a filtered complex: its square `(a, b, c) ↦ (0, 0, a)` is not zero. -/
theorem not_isFilteredComplex_of_sq_ne_zero [Nontrivial M] (g : σ → ι → ℚ)
    (grade : ℤ → AddSubgroup M) (level : (ι → ℚ) → Submodule (MvPolynomial σ k) M) :
    ¬ IsFilteredComplex g
      (fun e => (grade (e - 2)).prod ((grade (e - 1)).prod (grade e)))
      (fun s => (level s).prod ((level s).prod (level s)))
      ((0 : M × M × M →ₗ[MvPolynomial σ k] M).prod
        ((LinearMap.fst (MvPolynomial σ k) M (M × M)).prod
          (LinearMap.fst (MvPolynomial σ k) M M ∘ₗ
            LinearMap.snd (MvPolynomial σ k) M (M × M)))) := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (congrArg (fun p : M × M × M => p.2.2)
    (LinearMap.congr_fun h.d_comp_d (m, 0, 0)))

/-- The identity of a non-zero module is not the differential of a filtered complex: its square
is not zero. -/
theorem not_isFilteredComplex_id [Nontrivial M] (g : σ → ι → ℚ) (grade : ℤ → AddSubgroup M)
    (level : (ι → ℚ) → Submodule (MvPolynomial σ k) M) :
    ¬ IsFilteredComplex g grade level LinearMap.id := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (LinearMap.congr_fun h.d_comp_d m)

/-- The levels of a filtered complex on a non-zero module are not all zero: the filtration is
exhaustive. -/
theorem not_isFilteredComplex_bot [Nontrivial M] (g : σ → ι → ℚ) (grade : ℤ → AddSubgroup M)
    (d : M →ₗ[MvPolynomial σ k] M) : ¬ IsFilteredComplex g grade (fun _ => ⊥) d := by
  intro h
  obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
  exact bot_ne_top (hs₀ s₀ le_rfl)

/-- No filtered complex has a variable with a negative coordinate of its degree. -/
theorem not_isFilteredComplex_of_neg {i : σ} {j : ι} (hneg : g i j < 0) :
    ¬ IsFilteredComplex g grade level d :=
  fun h => absurd (h.weight_nonneg i j) (not_le.2 hneg)

end Complex

section Graded

/-- A filtered complex with two generators: over the polynomial ring in no variables, the module
with the basis `a0` of degree `m` and `a1` of degree `m + 1`, with `d a1 = a0` and `d a0 = 0`,
whose level `s` is spanned by `a0` for `s < 1` and is everything for `s ≥ 1`. -/
theorem two_term_isFilteredComplex {k : Type u} [CommRing k] (g : Empty → Unit → ℚ) (m : ℤ) :
    IsFilteredComplex (k := k) g
      (fun e : ℤ => (AddSubgroup.prod (if e = m then ⊤ else ⊥) (if e = m + 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
        (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
          (MvPolynomial Empty k))) :=
  isFilteredComplex_two_term g m

/-- The levels of a filtered complex are graded.  On the sum of the complex with two generators
of `two_term_isFilteredComplex` for `m = 0` and of its degree shift, the complex for `m = 1`, let
the level `s` be the line spanned by the sum of the two copies of `a0` for `s < 1` and everything
for `s ≥ 1`.  These data are not a filtered complex: the generator of the line is the sum of an
element of degree `0` and of an element of degree `1`, and neither of them lies on the line. -/
theorem not_isFilteredComplex_of_level_eq_span_add {k : Type u} [CommRing k] [Nontrivial k]
    (g : Empty → Unit → ℚ) :
    ¬ IsFilteredComplex (k := k) g
      (fun e : ℤ => (AddSubgroup.prod
        (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥))
        (AddSubgroup.prod (if e = 1 then ⊤ else ⊥) (if e = 2 then ⊤ else ⊥)) :
        AddSubgroup ((MvPolynomial Empty k × MvPolynomial Empty k) ×
          (MvPolynomial Empty k × MvPolynomial Empty k))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else
        Submodule.span (MvPolynomial Empty k) {((1, 0), (1, 0))})
      (((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
          (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
            (MvPolynomial Empty k))).prodMap
        ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
          (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
            (MvPolynomial Empty k)))) :=
  Grid.not_isFilteredComplex_of_level_eq_span_add g

end Graded

section QuasiIso

variable {R R' : Type u} [CommRing R] [CommRing R'] {ρ : R →+* R'} {ι : Type w'} {A B : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R' B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule R A} {dA : A →ₗ[R] A}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule R' B} {dB : B →ₗ[R'] B}

/-- The identity is a filtered quasi-isomorphism. -/
theorem identity_isFilteredQuasiIso (gradeA : ℤ → AddSubgroup A)
    (levelA : (ι → ℚ) → Submodule R A) (dA : A →ₗ[R] A) :
    IsFilteredQuasiIso gradeA levelA dA gradeA levelA dA LinearMap.id :=
  isFilteredQuasiIso_id gradeA levelA dA

/-- A grading-preserving filtered chain map is a filtered quasi-isomorphism exactly when the maps
that it induces from the homology of every level of the source to the homology of the level of
the target with the same index are bijective; the homology of a level is the quotient of its
cycles by the boundaries of its elements. -/
theorem isFilteredQuasiIso_iff_homology_bijective (φ : A →ₛₗ[ρ] B)
    (hg : ∀ (e : ℤ) (a : A), a ∈ gradeA e → φ a ∈ gradeB e)
    (hl : ∀ (s : ι → ℚ), ∀ a ∈ levelA s, φ a ∈ levelB s) (hc : ∀ a, φ (dA a) = dB (φ a)) :
    IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ ↔
      ∀ s, Function.Bijective (levelHomologyMap (dA := dA) (dB := dB) φ (hl s) hc) :=
  isFilteredQuasiIso_iff_bijective φ hg hl hc

/-- A filtered chain homotopy equivalence is a filtered quasi-isomorphism. -/
theorem homotopyEquiv_isFilteredQuasiIso {B : Type v} [AddCommGroup B] [Module R B]
    {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule R B} {dB : B →ₗ[R] B}
    (φ : A →ₗ[R] B) (ψ : B →ₗ[R] A) (H : A →ₗ[R] A) (K : B →ₗ[R] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e)
    (hφl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s) (hφd : ∀ a, φ (dA a) = dB (φ a))
    (hψl : ∀ s b, b ∈ levelB s → ψ b ∈ levelA s) (hψd : ∀ b, ψ (dB b) = dA (ψ b))
    (hHl : ∀ s a, a ∈ levelA s → H a ∈ levelA s) (hKl : ∀ s b, b ∈ levelB s → K b ∈ levelB s)
    (hH : ∀ a, dA (H a) + H (dA a) = ψ (φ a) - a) (hK : ∀ b, dB (K b) + K (dB b) = φ (ψ b) - b) :
    IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ :=
  isFilteredQuasiIso_of_homotopyEquiv φ ψ H K hφg hφl hφd hψl hψd hHl hKl hH hK

end QuasiIso

section Quasi

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ}
  {A B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- The relation in terms of homology: a third filtered complex over the same polynomial ring
maps to both complexes by linear maps that preserve the degree and the levels, commute with the
differentials and induce bijections on the homology of every level. -/
theorem filteredQuasiIsomorphic_iff_homology_bijective [Module (MvPolynomial σ k) A]
    [Module (MvPolynomial σ k) B] {gradeA : ℤ → AddSubgroup A}
    {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A} {dA : A →ₗ[MvPolynomial σ k] A}
    {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B}
    {dB : B →ₗ[MvPolynomial σ k] B} :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB ↔
      ∃ (C : Type v) (_ : AddCommGroup C) (_ : Module (MvPolynomial σ k) C)
        (gradeC : ℤ → AddSubgroup C) (levelC : (ι → ℚ) → Submodule (MvPolynomial σ k) C)
        (dC : C →ₗ[MvPolynomial σ k] C),
        IsFilteredComplex g gradeC levelC dC ∧
        (∃ (φ : C →ₗ[MvPolynomial σ k] A) (hl : ∀ (s : ι → ℚ), ∀ c ∈ levelC s, φ c ∈ levelA s)
          (hd : ∀ c, φ (dC c) = dA (φ c)),
          (∀ e c, c ∈ gradeC e → φ c ∈ gradeA e) ∧
            ∀ s, Function.Bijective (levelHomologyMap (dA := dC) (dB := dA) φ (hl s) hd)) ∧
        ∃ (ψ : C →ₗ[MvPolynomial σ k] B) (hl : ∀ (s : ι → ℚ), ∀ c ∈ levelC s, ψ c ∈ levelB s)
          (hd : ∀ c, ψ (dC c) = dB (ψ c)),
          (∀ e c, c ∈ gradeC e → ψ c ∈ gradeB e) ∧
            ∀ s, Function.Bijective (levelHomologyMap (dA := dC) (dB := dB) ψ (hl s) hd) := by
  constructor
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩
    exact ⟨C, i1, i2, gradeC, levelC, dC, hC,
      ⟨φ, hφ.2.1, hφ.2.2.1, hφ.1,
        (isFilteredQuasiIso_iff_bijective φ hφ.1 hφ.2.1 hφ.2.2.1).1 hφ⟩,
      ψ, hψ.2.1, hψ.2.2.1, hψ.1, (isFilteredQuasiIso_iff_bijective ψ hψ.1 hψ.2.1 hψ.2.2.1).1 hψ⟩
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hl, hd, hg, hb⟩, ψ, hl', hd', hg', hb'⟩
    exact ⟨C, i1, i2, gradeC, levelC, dC, hC,
      ⟨φ, (isFilteredQuasiIso_iff_bijective φ hg hl hd).2 hb⟩,
      ψ, (isFilteredQuasiIso_iff_bijective ψ hg' hl' hd').2 hb'⟩

/-- A filtered complex is quasi-isomorphic to itself. -/
theorem filteredQuasiIsomorphic_refl [Module (MvPolynomial σ k) A] {gradeA : ℤ → AddSubgroup A}
    {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A} {dA : A →ₗ[MvPolynomial σ k] A}
    (h : IsFilteredComplex g gradeA levelA dA) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeA levelA dA :=
  FilteredQuasiIsomorphic.refl h

/-- Quasi-isomorphism is symmetric. -/
theorem filteredQuasiIsomorphic_symm [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
    {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
    {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
    {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
    (h : FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB) :
    FilteredQuasiIsomorphic g gradeB levelB dB gradeA levelA dA :=
  h.symm

/-- Quasi-isomorphism is transitive; with reflexivity and symmetry, it is an equivalence
relation on filtered complexes. -/
theorem filteredQuasiIsomorphic_trans {D : Type v} [AddCommGroup D]
    [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B] [Module (MvPolynomial σ k) D]
    {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
    {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
    {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
    {gradeD : ℤ → AddSubgroup D} {levelD : (ι → ℚ) → Submodule (MvPolynomial σ k) D}
    {dD : D →ₗ[MvPolynomial σ k] D} (hB : IsFilteredComplex g gradeB levelB dB)
    (h₁ : FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB)
    (h₂ : FilteredQuasiIsomorphic g gradeB levelB dB gradeD levelD dD) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeD levelD dD :=
  FilteredQuasiIsomorphic.trans hB h₁ h₂

/-- The grid complexes over the integers of two sign assignments are quasi-isomorphic. -/
theorem gridComplex_filteredQuasiIsomorphic {n : ℕ} (G : Diagram n) (S₁ S₂ : SignAssignment n) :
    FilteredQuasiIsomorphic (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
      (fun e => (G.maslovPiece ℤ e).toAddSubgroup) (G.alexanderFiltration ℤ)
      (G.gridDifferential ℤ S₁.sign) (fun e => (G.maslovPiece ℤ e).toAddSubgroup)
      (G.alexanderFiltration ℤ) (G.gridDifferential ℤ S₂.sign) := by
  obtain ⟨e, hd, hg, hl⟩ := G.exists_linearEquiv_differential (k := ℤ) S₁ S₂
  have h₁ := gridComplex_int G S₁
  rw [G.gridDifferential_sign ℤ S₁] at h₁ ⊢
  rw [G.gridDifferential_sign ℤ S₂]
  exact filteredQuasiIsomorphic_of_linearEquiv h₁ e hd hg hl

/-- Quasi-isomorphic complexes have the same acyclic levels: every cycle of the level `s` of the
one bounds in that level exactly when every cycle of the level `s` of the other does. -/
theorem acyclic_level_iff [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
    {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
    {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
    {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
    (h : FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB) (s : ι → ℚ) :
    (∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
      ∀ b ∈ levelB s, dB b = 0 → ∃ b' ∈ levelB s, dB b' = b :=
  h.acyclic_iff s

/-- A non-zero module with the zero differential, all of whose levels are the whole module, is
not quasi-isomorphic to a complex on a zero module: its homology does not vanish. -/
theorem not_filteredQuasiIsomorphic_of_subsingleton [Module (MvPolynomial σ k) A]
    [Module (MvPolynomial σ k) B] [Nontrivial A] [Subsingleton B]
    (gradeA : ℤ → AddSubgroup A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B) (dB : B →ₗ[MvPolynomial σ k] B) :
    ¬ FilteredQuasiIsomorphic g gradeA (fun _ => ⊤) (0 : A →ₗ[MvPolynomial σ k] A)
      gradeB levelB dB := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hB : ∀ b ∈ levelB 0, dB b = 0 → ∃ b' ∈ levelB 0, dB b' = b :=
    fun b _ _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  obtain ⟨a', -, ha'⟩ := (h.acyclic_iff 0).2 hB a Submodule.mem_top rfl
  exact ha ha'.symm

/-- Quasi-isomorphisms preserve the degree: a non-zero module placed in degree `0`, with the zero
differential and all of whose levels are the whole module, is not quasi-isomorphic to a complex
with nothing in degree `0`, for instance to the same module placed in degree `1`. -/
theorem not_filteredQuasiIsomorphic_of_grade_zero_eq_bot [Module (MvPolynomial σ k) A]
    [Module (MvPolynomial σ k) B] [Nontrivial A]
    (gradeA : ℤ → AddSubgroup A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B) (dB : B →ₗ[MvPolynomial σ k] B)
    (hA : ∀ e, e ≠ 0 → gradeA e = ⊥) (hB : gradeB 0 = ⊥) :
    ¬ FilteredQuasiIsomorphic g gradeA (fun _ => ⊤) (0 : A →ₗ[MvPolynomial σ k] A)
      gradeB levelB dB := by
  rintro ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφg, -, hφd, hφh⟩, ⟨ψ, hψg, -, -, hψh⟩⟩
  classical
  let _ : DirectSum.Decomposition gradeC := hC.grade_isInternal.chooseDecomposition
  obtain ⟨s, hs⟩ := hC.exists_level_eq_top
  have htop : ∀ c : C, c ∈ levelC s := fun c => by rw [hs s le_rfl]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  -- a cycle of `C` whose image is `a`
  obtain ⟨c, -, hdc, b, -, hb⟩ := (hφh s).2 a Submodule.mem_top rfl
  have hφc : φ c = a := by
    rw [LinearMap.zero_apply] at hb
    exact (sub_eq_zero.mp hb.symm)
  -- its component of degree `0` has the same image
  have h1 : ∀ x : C, φ ((DirectSum.decompose gradeC x 0 : gradeC 0) : C) = φ x := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn gradeC with
    | zero => simp
    | @homogeneous i m =>
      by_cases hi : i = 0
      · subst hi
        rw [DirectSum.decompose_of_mem_same _ m.2]
      · rw [DirectSum.decompose_of_mem_ne _ m.2 hi, map_zero]
        have := hφg i m m.2
        rw [hA i hi, AddSubgroup.mem_bot] at this
        exact this.symm
    | add m m' hm hm' =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add, hm, hm',
        map_add]
  -- and is a cycle
  have h2 : ∀ x : C, dC ((DirectSum.decompose gradeC x 0 : gradeC 0) : C) =
      ((DirectSum.decompose gradeC (dC x) (-1) : gradeC (-1)) : C) := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn gradeC with
    | zero => simp
    | @homogeneous i m =>
      have hd : dC m ∈ gradeC (i - 1) := hC.d_mem_grade i m m.2
      by_cases hi : i = 0
      · subst hi
        rw [zero_sub] at hd
        rw [DirectSum.decompose_of_mem_same _ m.2, DirectSum.decompose_of_mem_same _ hd]
      · rw [DirectSum.decompose_of_mem_ne _ m.2 hi, map_zero,
          DirectSum.decompose_of_mem_ne _ hd (by omega)]
    | add m m' hm hm' =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add, hm, hm',
        map_add, DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add]
  set c₀ : C := ((DirectSum.decompose gradeC c 0 : gradeC 0) : C) with hc₀
  have hdc₀ : dC c₀ = 0 := by rw [hc₀, h2, hdc]; simp
  -- its image in `B` vanishes, so it bounds
  have hψ : ψ c₀ = 0 := by
    have := hψg 0 c₀ (SetLike.coe_mem _)
    rwa [hB, AddSubgroup.mem_bot] at this
  obtain ⟨c', -, hc'⟩ := (hψh s).1 c₀ (htop c₀) hdc₀ ⟨0, zero_mem _, by rw [map_zero, hψ]⟩
  apply ha
  rw [← hφc, ← h1 c, ← hc₀, ← hc', hφd, LinearMap.zero_apply]

/-- A non-zero module placed in degree `0` is not quasi-isomorphic to itself placed in degree
`1`, both with the zero differential and all levels the whole module. -/
theorem not_filteredQuasiIsomorphic_shift [Module (MvPolynomial σ k) A] [Nontrivial A]
    :
    ¬ FilteredQuasiIsomorphic g (fun e : ℤ => if e = 0 then (⊤ : AddSubgroup A) else ⊥)
      (fun _ => ⊤) (0 : A →ₗ[MvPolynomial σ k] A)
      (fun e : ℤ => if e = 1 then (⊤ : AddSubgroup A) else ⊥) (fun _ => ⊤)
      (0 : A →ₗ[MvPolynomial σ k] A) :=
  not_filteredQuasiIsomorphic_of_grade_zero_eq_bot _ _ _ _ (fun e he => if_neg he)
    (if_neg (by decide))

/-- The vanishing of the homology of a level in a given degree is invariant: for two
quasi-isomorphic filtered complexes, the cycles of degree `e` of the level `s` of the first all
bound in that level exactly when those of the second do.  This is the graded form of
`acyclic_level_iff`; it uses that the levels of a filtered complex are graded. -/
theorem acyclic_level_grade_iff
    [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
    {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
    {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
    {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
    (hA : IsFilteredComplex g gradeA levelA dA)
    (hB : IsFilteredComplex g gradeB levelB dB)
    (h : FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB) (s : ι → ℚ) (e : ℤ) :
    (∀ a ∈ levelA s, a ∈ gradeA e → dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
      ∀ b ∈ levelB s, b ∈ gradeB e → dB b = 0 → ∃ b' ∈ levelB s, dB b' = b :=
  (filteredQuasiIsomorphicAlong_id_iff.2 h).forall_exists_boundary_iff hA hB s e

end Quasi

section DegreeShift

/-- Quasi-isomorphic filtered complexes have the homology of their levels in the same degrees,
also when that homology dies in the top level.  The filtered complex with two generators of
`two_term_isFilteredComplex` for `m = 0`, in which the cycle `a0` of degree `0` is not a boundary
of the levels `s < 1`, is not quasi-isomorphic to its degree shift, the complex for `m = 1`, in
which nothing has degree `0`. -/
theorem not_filteredQuasiIsomorphic_degree_shift {k : Type u} [CommRing k] [Nontrivial k]
    (g : Empty → Unit → ℚ) :
    ¬ FilteredQuasiIsomorphic (k := k) g
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
        (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)))
      (fun e : ℤ => (AddSubgroup.prod (if e = 1 then ⊤ else ⊥) (if e = 2 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty k × MvPolynomial Empty k)))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty k) (MvPolynomial Empty k) (MvPolynomial Empty k)).comp
        (LinearMap.snd (MvPolynomial Empty k) (MvPolynomial Empty k)
          (MvPolynomial Empty k))) :=
  Grid.not_filteredQuasiIsomorphic_degree_shift g

end DegreeShift

section Cone

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ} {A B : Type v}
  [AddCommGroup A] [AddCommGroup B] [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}

/-- The mapping cone of a filtered chain map `φ : A → B` between filtered complexes is a filtered
complex: the module `A × B` with the differential `D (a, b) = (∂ a, φ a - ∂ b)`, its piece of
degree `e` being the product of the piece of degree `e - 1` of `A` and the piece of degree `e`
of `B`, and its level `s` the product of the levels `s`. -/
theorem cone_isFilteredComplex (hA : IsFilteredComplex g gradeA levelA dA)
    (hB : IsFilteredComplex g gradeB levelB dB) (φ : A →ₗ[MvPolynomial σ k] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e) (hφl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s)
    (hφd : ∀ a, φ (dA a) = dB (φ a)) :
    IsFilteredComplex g (fun e => (gradeA (e - 1)).prod (gradeB e))
        (fun s => (levelA s).prod (levelB s)) (coneDifferential dA dB φ) ∧
      ∀ (a : A) (b : B), coneDifferential dA dB φ (a, b) = (dA a, φ a - dB b) :=
  ⟨isFilteredComplex_cone hA hB φ hφg hφl hφd, fun _ _ => rfl⟩

/-- A grading-preserving filtered chain map is a filtered quasi-isomorphism exactly when every
level of its mapping cone is acyclic. -/
theorem isFilteredQuasiIso_iff_cone_level_acyclic (φ : A →ₗ[MvPolynomial σ k] B)
    (hg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e) (hl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s)
    (hc : ∀ a, φ (dA a) = dB (φ a)) :
    IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ ↔
      ∀ (s : ι → ℚ), ∀ m ∈ (levelA s).prod (levelB s), coneDifferential dA dB φ m = 0 →
        ∃ m' ∈ (levelA s).prod (levelB s), coneDifferential dA dB φ m' = m :=
  isFilteredQuasiIso_iff_cone_acyclic φ hg hl hc

/-- The mapping cones of chain homotopic maps are quasi-isomorphic: for a filtered chain map
`φ₁ : A → B` between filtered complexes, a map `φ₂ : A → B` and a filtered map `H : A → B`
raising the degree by one with `∂ H + H ∂ = φ₁ - φ₂`, the cones of `φ₁` and of `φ₂` are
quasi-isomorphic. -/
theorem cone_filteredQuasiIsomorphic_of_homotopy (hA : IsFilteredComplex g gradeA levelA dA)
    (hB : IsFilteredComplex g gradeB levelB dB) (φ₁ φ₂ H : A →ₗ[MvPolynomial σ k] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ₁ a ∈ gradeB e) (hφl : ∀ s a, a ∈ levelA s → φ₁ a ∈ levelB s)
    (hφd : ∀ a, φ₁ (dA a) = dB (φ₁ a)) (hHg : ∀ e a, a ∈ gradeA e → H a ∈ gradeB (e + 1))
    (hHl : ∀ s a, a ∈ levelA s → H a ∈ levelB s)
    (hH : ∀ a, dB (H a) + H (dA a) = φ₁ a - φ₂ a) :
    FilteredQuasiIsomorphic g (fun e => (gradeA (e - 1)).prod (gradeB e))
      (fun s => (levelA s).prod (levelB s)) (coneDifferential dA dB φ₁)
      (fun e => (gradeA (e - 1)).prod (gradeB e)) (fun s => (levelA s).prod (levelB s))
      (coneDifferential dA dB φ₂) :=
  filteredQuasiIsomorphic_cone_of_homotopy hA hB φ₁ φ₂ H hφg hφl hφd hHg hHl hH

/-- Filtered chain homotopy equivalent complexes are quasi-isomorphic: a filtered chain map `φ`
out of a filtered complex, with a filtered chain map `ψ` backwards and filtered maps `H`, `K`
with `∂H + H∂ = ψφ - 1` and `∂K + K∂ = φψ - 1`. -/
theorem homotopyEquiv_filteredQuasiIsomorphic (h : IsFilteredComplex g gradeA levelA dA)
    (φ : A →ₗ[MvPolynomial σ k] B) (ψ : B →ₗ[MvPolynomial σ k] A)
    (H : A →ₗ[MvPolynomial σ k] A) (K : B →ₗ[MvPolynomial σ k] B)
    (hφg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e)
    (hφl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s) (hφd : ∀ a, φ (dA a) = dB (φ a))
    (hψl : ∀ s b, b ∈ levelB s → ψ b ∈ levelA s) (hψd : ∀ b, ψ (dB b) = dA (ψ b))
    (hHl : ∀ s a, a ∈ levelA s → H a ∈ levelA s) (hKl : ∀ s b, b ∈ levelB s → K b ∈ levelB s)
    (hH : ∀ a, dA (H a) + H (dA a) = ψ (φ a) - a) (hK : ∀ b, dB (K b) + K (dB b) = φ (ψ b) - b) :
    FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB :=
  filteredQuasiIsomorphic_of_homotopyEquiv h φ ψ H K hφg hφl hφd hψl hψd hHl hKl hH hK

/-- A filtered complex is quasi-isomorphic to the zero complex exactly when all its levels are
acyclic: every cycle of a level is the boundary of an element of that level. -/
theorem filteredQuasiIsomorphic_zero_iff (h : IsFilteredComplex g gradeA levelA dA) :
    FilteredQuasiIsomorphic g gradeA levelA dA (fun _ => (⊥ : AddSubgroup PUnit.{v + 1}))
        (fun _ => ⊥) (0 : PUnit.{v + 1} →ₗ[MvPolynomial σ k] PUnit.{v + 1}) ↔
      ∀ s, ∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a :=
  filteredQuasiIsomorphic_punit_iff h

/-- Quasi-isomorphic complexes need not be isomorphic: the mapping cone of the identity of a
filtered complex is quasi-isomorphic to the zero complex. -/
theorem cone_id_filteredQuasiIsomorphic_zero (h : IsFilteredComplex g gradeA levelA dA) :
    FilteredQuasiIsomorphic g (fun e => (gradeA (e - 1)).prod (gradeA e))
      (fun s => (levelA s).prod (levelA s)) (coneDifferential dA dA LinearMap.id)
      (fun _ => (⊥ : AddSubgroup PUnit.{v + 1})) (fun _ => ⊥)
      (0 : PUnit.{v + 1} →ₗ[MvPolynomial σ k] PUnit.{v + 1}) :=
  filteredQuasiIsomorphic_cone_id_punit h

/-- For a filtered complex `C` on which the variable `U_i` acts injectively and strictly for the
filtration, the mapping cone of `U_i`, a map to `C` from `C` shifted by two in the grading and
by `g i` in the filtration, is quasi-isomorphic to the quotient of `C` by the image of `U_i`;
the quotient carries the images of the graded pieces and of the levels, and the opposite of the
induced differential. -/
theorem cone_variable_filteredQuasiIsomorphic_quotient (h : IsFilteredComplex g gradeA levelA dA)
    (i : σ) (hinj : ∀ m : A, (MvPolynomial.X i : MvPolynomial σ k) • m = 0 → m = 0)
    (hstrict : ∀ (s : ι → ℚ) (m : A),
      (MvPolynomial.X i : MvPolynomial σ k) • m ∈ levelA s → m ∈ levelA (s + g i)) :
    FilteredQuasiIsomorphic g (fun e => (gradeA (e + 1)).prod (gradeA e))
      (fun s => (levelA (s + g i)).prod (levelA s))
      (coneDifferential dA dA (LinearMap.lsmul (MvPolynomial σ k) A (MvPolynomial.X i)))
      (fun e => (gradeA e).map (Submodule.mkQ (LinearMap.range
        (LinearMap.lsmul (MvPolynomial σ k) A (MvPolynomial.X i)))).toAddMonoidHom)
      (fun s => (levelA s).map (Submodule.mkQ _)) (-variableQuotientMap dA i) :=
  filteredQuasiIsomorphic_cone_X_quotient h i hinj hstrict

/-- For the grid complex over the integers, the mapping cone of the variable of a column is
quasi-isomorphic to the quotient of the grid complex by that variable. -/
theorem gridComplex_cone_variable_filteredQuasiIsomorphic {n : ℕ} (G : Diagram n)
    (S : SignAssignment n) (i : Fin n) :
    FilteredQuasiIsomorphic (fun j : Fin n => Pi.single (G.comp j) (1 : ℚ))
      (fun e => ((G.maslovPiece ℤ (e + 1)).toAddSubgroup).prod (G.maslovPiece ℤ e).toAddSubgroup)
      (fun s => (G.alexanderFiltration ℤ (s + Pi.single (G.comp i) 1)).prod
        (G.alexanderFiltration ℤ s))
      (coneDifferential (G.gridDifferential ℤ S.sign) (G.gridDifferential ℤ S.sign)
        (LinearMap.lsmul (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i)))
      (fun e => ((G.maslovPiece ℤ e).toAddSubgroup).map (Submodule.mkQ (LinearMap.range
        (LinearMap.lsmul (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i)))).toAddMonoidHom)
      (fun s => (G.alexanderFiltration ℤ s).map (Submodule.mkQ _))
      (-variableQuotientMap (G.gridDifferential ℤ S.sign) i) :=
  filteredQuasiIsomorphic_cone_X_quotient (gridComplex_int G S) i
    (fun _ hm => Diagram.eq_zero_of_X_smul_eq_zero ℤ i hm)
    fun _ _ hm => G.mem_alexanderFiltration_of_X_smul_mem ℤ i hm

end Cone

end FilteredSanity

end Grid
