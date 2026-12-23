/-
Tests for filtered quasi-isomorphisms over a polynomial ring with coefficients in the field with
two elements.
-/
import Canon.Grid.FilteredQuasiIsoModTwo
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.FilteredFinite
import Canon.Lemmas.Grid.FilteredGraded
import Canon.Lemmas.Grid.FilteredQuasiIso

/-!
# Tests for `Grid.IsFilteredQuasiIsoModTwo` and `Grid.QuasiIsomorphicModTwo`

Links.  A map is a filtered quasi-isomorphism exactly when it is one in the sense of
`Grid.IsFilteredQuasiIso`, which spells out the bijections on homology on cycles and boundaries;
the relation `Grid.QuasiIsomorphicModTwo` is `Grid.FilteredQuasiIsomorphic` over the field with
two elements.

Examples.  The identity; filtered chain homotopy equivalences; for the grid complex of a grid
diagram over the field with two elements, the projection of the mapping cone of the variable of
a column onto the quotient of the complex by that variable, so that the cone and the quotient
are quasi-isomorphic; the mapping cone of the identity of a filtered complex is quasi-isomorphic
to the zero complex.

What fails.  The zero map from the zero module to a non-zero module with the zero differential,
and the zero map from such a module to the zero module; no map from a non-zero module placed in
degree `0` to the same module placed in degree `1`; a complex with two generators and its degree
shift are not quasi-isomorphic.

Properties.  A filtered quasi-isomorphism preserves and reflects the vanishing of the homology
of every level; filtered quasi-isomorphisms compose; the relation is reflexive on filtered
complexes, symmetric and transitive, and a filtered complex is quasi-isomorphic to the zero
complex exactly when all its levels are acyclic.
-/

namespace Grid

namespace FilteredQuasiIsoModTwoSanity

universe v w w'

/-! ### Links with the other forms of the notion -/

section Links

variable {σ : Type w} {ι : Type w'} {A B : Type v} [AddCommGroup A]
  [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
  {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B}
  {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B}

/-- The induced map on the homology of a level sends the class of a cycle to the class of its
image. -/
theorem map_mk {LA : Submodule (MvPolynomial σ (ZMod 2)) A}
    {LB : Submodule (MvPolynomial σ (ZMod 2)) B} (φ : A →ₗ[MvPolynomial σ (ZMod 2)] B)
    (hl : ∀ a ∈ LA, φ a ∈ LB) (hc : ∀ a, φ (dA a) = dB (φ a)) (a : A)
    (ha : a ∈ LinearMap.ker dA ⊓ LA) (ha' : φ a ∈ LinearMap.ker dB ⊓ LB) :
    LevelHomology.map φ hl hc (Submodule.Quotient.mk ⟨a, ha⟩) =
      Submodule.Quotient.mk ⟨φ a, ha'⟩ :=
  rfl

/-- A map is a filtered quasi-isomorphism exactly when it is one in the sense of
`Grid.IsFilteredQuasiIso`, along the identity of the polynomial ring: it preserves the degree,
is filtered, commutes with the differentials, a cycle of a level of `A` whose image bounds in
the level of `B` bounds in the level of `A`, and every cycle of a level of `B` differs from the
image of a cycle of the level of `A` by a boundary of the level of `B`. -/
theorem iff_isFilteredQuasiIso (φ : A →ₗ[MvPolynomial σ (ZMod 2)] B) :
    IsFilteredQuasiIsoModTwo gradeA levelA dA gradeB levelB dB φ ↔
      IsFilteredQuasiIso gradeA levelA dA gradeB levelB dB φ :=
  ⟨fun h => (isFilteredQuasiIso_iff_bijective φ h.map_grade h.map_level h.map_d).2 h.bijective,
    fun h => ⟨h.1, h.2.1, h.2.2.1,
      (isFilteredQuasiIso_iff_bijective φ h.1 h.2.1 h.2.2.1).1 h⟩⟩

/-- The relation is `Grid.FilteredQuasiIsomorphic` over the field with two elements. -/
theorem quasiIsomorphicModTwo_iff (g : σ → ι → ℚ) :
    QuasiIsomorphicModTwo g gradeA levelA dA gradeB levelB dB ↔
      FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB := by
  constructor
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩
    exact ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, (iff_isFilteredQuasiIso φ).1 hφ⟩, ψ,
      (iff_isFilteredQuasiIso ψ).1 hψ⟩
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩
    exact ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, (iff_isFilteredQuasiIso φ).2 hφ⟩, ψ,
      (iff_isFilteredQuasiIso ψ).2 hψ⟩

end Links

/-! ### Examples -/

section Examples

variable {σ : Type w} {ι : Type w'} {A B : Type v} [AddCommGroup A]
  [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
  {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B}
  {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B} {g : σ → ι → ℚ}

/-- The identity is a filtered quasi-isomorphism. -/
theorem id_isFilteredQuasiIsoModTwo (gradeA : ℤ → AddSubgroup A)
    (levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A)
    (dA : A →ₗ[MvPolynomial σ (ZMod 2)] A) :
    IsFilteredQuasiIsoModTwo gradeA levelA dA gradeA levelA dA LinearMap.id :=
  (iff_isFilteredQuasiIso _).2 (isFilteredQuasiIso_id gradeA levelA dA)

/-- A filtered chain homotopy equivalence is a filtered quasi-isomorphism: a grading-preserving
filtered chain map `φ` with a filtered chain map `ψ` backwards and filtered maps `H`, `K` with
`∂H + H∂ = ψφ - 1` and `∂K + K∂ = φψ - 1`. -/
theorem homotopyEquiv (φ : A →ₗ[MvPolynomial σ (ZMod 2)] B)
    (ψ : B →ₗ[MvPolynomial σ (ZMod 2)] A) (H : A →ₗ[MvPolynomial σ (ZMod 2)] A)
    (K : B →ₗ[MvPolynomial σ (ZMod 2)] B) (hφg : ∀ e a, a ∈ gradeA e → φ a ∈ gradeB e)
    (hφl : ∀ s a, a ∈ levelA s → φ a ∈ levelB s) (hφd : ∀ a, φ (dA a) = dB (φ a))
    (hψl : ∀ s b, b ∈ levelB s → ψ b ∈ levelA s) (hψd : ∀ b, ψ (dB b) = dA (ψ b))
    (hHl : ∀ s a, a ∈ levelA s → H a ∈ levelA s) (hKl : ∀ s b, b ∈ levelB s → K b ∈ levelB s)
    (hH : ∀ a, dA (H a) + H (dA a) = ψ (φ a) - a) (hK : ∀ b, dB (K b) + K (dB b) = φ (ψ b) - b) :
    IsFilteredQuasiIsoModTwo gradeA levelA dA gradeB levelB dB φ :=
  (iff_isFilteredQuasiIso φ).2
    (isFilteredQuasiIso_of_homotopyEquiv φ ψ H K hφg hφl hφd hψl hψd hHl hKl hH hK)

/-- The grid complex of a grid diagram over the field with two elements, with its Maslov
grading, its Alexander filtration and the count of empty rectangles, is a filtered chain
complex. -/
theorem gridComplex_isFilteredComplex {n : ℕ} (G : Diagram n) :
    IsFilteredComplex (fun j : Fin n => Pi.single (G.comp j) (1 : ℚ))
      (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup) (G.alexanderFiltration (ZMod 2))
      (G.gridDifferential (ZMod 2) fun _ => 1) := by
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact G.isFilteredComplex_of_comp_eq_zero _ _
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) fun _ => 1)

/-- For the grid complex `C` of a grid diagram over the field with two elements and the variable
`U_i` of a column, the projection `(a, b) ↦ [b]` of the mapping cone of `U_i` onto the quotient
`C / U_i` is a filtered quasi-isomorphism.  The cone is `C × C` with the differential
`(a, b) ↦ (∂ a, U_i a - ∂ b)`, its piece of degree `e` the product of the pieces of degrees
`e + 1` and `e`, and its level `s` the product of the level `s` raised by the degree of `U_i`
and of the level `s`; the quotient carries the images of the pieces and of the levels, and the
induced differential. -/
theorem gridComplex_cone_variable_mkQ {n : ℕ} (G : Diagram n) (i : Fin n) :
    IsFilteredQuasiIsoModTwo
      (fun e => ((G.maslovPiece (ZMod 2) (e + 1)).toAddSubgroup).prod
        (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) (s + Pi.single (G.comp i) 1)).prod
        (G.alexanderFiltration (ZMod 2) s))
      (coneDifferential (G.gridDifferential (ZMod 2) fun _ => 1)
        (G.gridDifferential (ZMod 2) fun _ => 1)
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2)) _ (MvPolynomial.X i)))
      (fun e => ((G.maslovPiece (ZMod 2) e).toAddSubgroup).map (Submodule.mkQ (LinearMap.range
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2)) _ (MvPolynomial.X i)))).toAddMonoidHom)
      (fun s => (G.alexanderFiltration (ZMod 2) s).map (Submodule.mkQ _))
      (-variableQuotientMap (G.gridDifferential (ZMod 2) fun _ => 1) i)
      (Submodule.mkQ _ ∘ₗ LinearMap.snd (MvPolynomial (Fin n) (ZMod 2)) _ _) :=
  (iff_isFilteredQuasiIso _).2
    (isFilteredQuasiIso_cone_X_mkQ (gridComplex_isFilteredComplex G) i
      (fun _ hm => Diagram.eq_zero_of_X_smul_eq_zero (ZMod 2) i hm)
      fun _ _ hm => G.mem_alexanderFiltration_of_X_smul_mem (ZMod 2) i hm)

/-- So, for the grid complex over the field with two elements, the mapping cone of the variable
of a column is quasi-isomorphic to the quotient of the grid complex by that variable. -/
theorem gridComplex_cone_variable {n : ℕ} (G : Diagram n) (i : Fin n) :
    QuasiIsomorphicModTwo (fun j : Fin n => Pi.single (G.comp j) (1 : ℚ))
      (fun e => ((G.maslovPiece (ZMod 2) (e + 1)).toAddSubgroup).prod
        (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) (s + Pi.single (G.comp i) 1)).prod
        (G.alexanderFiltration (ZMod 2) s))
      (coneDifferential (G.gridDifferential (ZMod 2) fun _ => 1)
        (G.gridDifferential (ZMod 2) fun _ => 1)
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2)) _ (MvPolynomial.X i)))
      (fun e => ((G.maslovPiece (ZMod 2) e).toAddSubgroup).map (Submodule.mkQ (LinearMap.range
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2)) _ (MvPolynomial.X i)))).toAddMonoidHom)
      (fun s => (G.alexanderFiltration (ZMod 2) s).map (Submodule.mkQ _))
      (-variableQuotientMap (G.gridDifferential (ZMod 2) fun _ => 1) i) :=
  ⟨_, inferInstance, inferInstance, _, _, _,
    isFilteredComplex_cone_X (gridComplex_isFilteredComplex G) i,
    ⟨LinearMap.id, id_isFilteredQuasiIsoModTwo _ _ _⟩, _, gridComplex_cone_variable_mkQ G i⟩

/-- A filtered quasi-isomorphism out of a filtered complex makes the two quasi-isomorphic: the
third complex is the source, with its identity. -/
theorem of_isFilteredQuasiIsoModTwo (hA : IsFilteredComplex g gradeA levelA dA)
    {φ : A →ₗ[MvPolynomial σ (ZMod 2)] B}
    (hφ : IsFilteredQuasiIsoModTwo gradeA levelA dA gradeB levelB dB φ) :
    QuasiIsomorphicModTwo g gradeA levelA dA gradeB levelB dB :=
  ⟨A, inferInstance, inferInstance, gradeA, levelA, dA, hA,
    ⟨LinearMap.id, id_isFilteredQuasiIsoModTwo gradeA levelA dA⟩, φ, hφ⟩

/-- A filtered complex is quasi-isomorphic to itself. -/
theorem refl (hA : IsFilteredComplex g gradeA levelA dA) :
    QuasiIsomorphicModTwo g gradeA levelA dA gradeA levelA dA :=
  of_isFilteredQuasiIsoModTwo hA (id_isFilteredQuasiIsoModTwo gradeA levelA dA)

/-- Quasi-isomorphic complexes need not be isomorphic: the mapping cone of the identity of a
filtered complex is quasi-isomorphic to the zero complex. -/
theorem cone_id_zero (hA : IsFilteredComplex g gradeA levelA dA) :
    QuasiIsomorphicModTwo g (fun e => (gradeA (e - 1)).prod (gradeA e))
      (fun s => (levelA s).prod (levelA s)) (coneDifferential dA dA LinearMap.id)
      (fun _ => (⊥ : AddSubgroup PUnit.{v + 1})) (fun _ => ⊥)
      (0 : PUnit.{v + 1} →ₗ[MvPolynomial σ (ZMod 2)] PUnit.{v + 1}) :=
  (quasiIsomorphicModTwo_iff g).2 (filteredQuasiIsomorphic_cone_id_punit hA)

end Examples

/-! ### What fails -/

section NonExamples

/-- Surjectivity on homology is required.  The zero map from the zero module to a non-zero module
with the zero differential, all of whose levels are the whole module, is not a filtered
quasi-isomorphism: the homology of the target does not vanish. -/
theorem not_zero_of_nontrivial :
    ∀ (σ ι B : Type) [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B] [Nontrivial B]
      (gradeB : ℤ → AddSubgroup B),
      ¬ IsFilteredQuasiIsoModTwo (fun _ => (⊥ : AddSubgroup PUnit.{1}))
        (fun _ : ι → ℚ => (⊥ : Submodule (MvPolynomial σ (ZMod 2)) PUnit.{1})) 0 gradeB
        (fun _ => ⊤) (0 : B →ₗ[MvPolynomial σ (ZMod 2)] B)
        (0 : PUnit.{1} →ₗ[MvPolynomial σ (ZMod 2)] B) := by
  intro σ ι B _ _ _ gradeB h
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  obtain ⟨a, -, -, b', -, hb'⟩ := ((iff_isFilteredQuasiIso _).1 h).2.2.2 (0 : ι → ℚ) |>.2 b
    Submodule.mem_top rfl
  rw [LinearMap.zero_apply, LinearMap.zero_apply, zero_sub] at hb'
  exact hb (neg_eq_zero.1 hb'.symm)

/-- Injectivity on homology is required.  The zero map from a non-zero module with the zero
differential, all of whose levels are the whole module, to the zero module is not a filtered
quasi-isomorphism. -/
theorem not_zero_to_punit :
    ∀ (σ ι A : Type) [AddCommGroup A] [Module (MvPolynomial σ (ZMod 2)) A] [Nontrivial A]
      (gradeA : ℤ → AddSubgroup A),
      ¬ IsFilteredQuasiIsoModTwo gradeA
        (fun _ : ι → ℚ => (⊤ : Submodule (MvPolynomial σ (ZMod 2)) A))
        (0 : A →ₗ[MvPolynomial σ (ZMod 2)] A) (fun _ => (⊤ : AddSubgroup PUnit.{1}))
        (fun _ => ⊤) 0 (0 : A →ₗ[MvPolynomial σ (ZMod 2)] PUnit.{1}) := by
  intro σ ι A _ _ _ gradeA h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨a', -, ha'⟩ := ((iff_isFilteredQuasiIso _).1 h).2.2.2 (0 : ι → ℚ) |>.1 a
    Submodule.mem_top rfl ⟨0, Submodule.mem_top, rfl⟩
  exact ha ha'.symm

/-- The degree is preserved.  No linear map from a non-zero module placed in degree `0` to the
same module placed in degree `1`, both with the zero differential and all levels the whole
module, is a filtered quasi-isomorphism; in particular the identity is not. -/
theorem not_shift :
    ∀ (σ ι A : Type) [AddCommGroup A] [Module (MvPolynomial σ (ZMod 2)) A] [Nontrivial A]
      (φ : A →ₗ[MvPolynomial σ (ZMod 2)] A),
      ¬ IsFilteredQuasiIsoModTwo (fun e : ℤ => if e = 0 then (⊤ : AddSubgroup A) else ⊥)
        (fun _ : ι → ℚ => (⊤ : Submodule (MvPolynomial σ (ZMod 2)) A))
        (0 : A →ₗ[MvPolynomial σ (ZMod 2)] A)
        (fun e : ℤ => if e = 1 then (⊤ : AddSubgroup A) else ⊥) (fun _ => ⊤)
        (0 : A →ₗ[MvPolynomial σ (ZMod 2)] A) φ := by
  intro σ ι A _ _ _ φ h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hφ : φ a = 0 := by
    have h1 := h.map_grade 0 a (by simp)
    simpa using h1
  obtain ⟨a', -, ha'⟩ := ((iff_isFilteredQuasiIso _).1 h).2.2.2 (0 : ι → ℚ) |>.1 a
    Submodule.mem_top rfl ⟨0, Submodule.mem_top, by rw [hφ, map_zero]⟩
  exact ha ha'.symm

variable {σ : Type w} {ι : Type w'} {A B : Type v} [AddCommGroup A]
  [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B]

/-- A non-zero module with the zero differential, all of whose levels are the whole module, is
not quasi-isomorphic to a complex on a zero module: its homology does not vanish. -/
theorem not_quasiIsomorphicModTwo_of_subsingleton [Nontrivial A] [Subsingleton B]
    (g : σ → ι → ℚ) (gradeA : ℤ → AddSubgroup A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B)
    (dB : B →ₗ[MvPolynomial σ (ZMod 2)] B) :
    ¬ QuasiIsomorphicModTwo g gradeA (fun _ => ⊤) (0 : A →ₗ[MvPolynomial σ (ZMod 2)] A)
      gradeB levelB dB := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hB : ∀ b ∈ levelB 0, dB b = 0 → ∃ b' ∈ levelB 0, dB b' = b :=
    fun b _ _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  obtain ⟨a', -, ha'⟩ :=
    (((quasiIsomorphicModTwo_iff g).1 h).acyclic_iff 0).2 hB a Submodule.mem_top rfl
  exact ha ha'.symm

/-- A filtered complex is not quasi-isomorphic to its degree shift.  Over the polynomial ring in
no variables, let `A` have the basis `a0` of degree `0` and `a1` of degree `1`, with
`d a1 = a0`, the level `s` being spanned by `a0` for `s < 1` and all of `A` for `s ≥ 1`.  Then
`A` is not quasi-isomorphic to the same complex with `a0` in degree `1` and `a1` in degree `2`,
although the homology of the top level vanishes for both. -/
theorem not_quasiIsomorphicModTwo_degree_shift (g : Empty → Unit → ℚ) :
    ¬ QuasiIsomorphicModTwo g
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))).comp
        (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))))
      (fun e : ℤ => (AddSubgroup.prod (if e = 1 then ⊤ else ⊥) (if e = 2 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))).comp
        (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2)))) :=
  fun h => Grid.not_filteredQuasiIsomorphic_degree_shift g ((quasiIsomorphicModTwo_iff g).1 h)

/-- The third object is a filtered chain complex, so its levels increase with the index.  The
polynomial ring in no variables with the zero differential, whose level `s` is the whole ring for
`s = 0` and zero for every other `s`, is not quasi-isomorphic to itself: a cycle of the level `0`
of a filtered complex lies in its level `1`, which a filtered map sends into the level `1` of the
ring, that is to zero, so the generator of the homology of the level `0` is not reached. -/
theorem not_quasiIsomorphicModTwo_self_of_level_not_mono :
    ∀ (g : Empty → Unit → ℚ) (gradeA : ℤ → AddSubgroup (MvPolynomial Empty (ZMod 2))),
      ¬ QuasiIsomorphicModTwo g gradeA
        (fun s : Unit → ℚ => if s () = 0 then
          (⊤ : Submodule (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))) else ⊥)
        (0 : MvPolynomial Empty (ZMod 2) →ₗ[MvPolynomial Empty (ZMod 2)]
          MvPolynomial Empty (ZMod 2))
        gradeA (fun s : Unit → ℚ => if s () = 0 then ⊤ else ⊥) 0 := by
  rintro g gradeA ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, -⟩
  obtain ⟨c, hc, -, b', -, hb'⟩ := ((iff_isFilteredQuasiIso _).1 hφ).2.2.2 (fun _ => 0) |>.2 1
    (by simp) rfl
  rw [LinearMap.zero_apply] at hb'
  have h1 : φ c = 0 := by
    have h := hφ.map_level (fun _ => 1) c
      (hC.level_mono (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one) hc)
    simpa using h
  rw [h1, zero_sub] at hb'
  exact one_ne_zero (neg_eq_zero.1 hb'.symm)

end NonExamples

/-! ### Properties -/

section Properties

/-- A filtered quasi-isomorphism preserves and reflects the vanishing of the homology of every
level: every cycle of the level `s` of the source bounds in that level exactly when every cycle
of the level `s` of the target does. -/
theorem acyclic_iff :
    ∀ (σ ι A B : Type) [AddCommGroup A] [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B]
      [Module (MvPolynomial σ (ZMod 2)) B] (gradeA : ℤ → AddSubgroup A)
      (levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A)
      (dA : A →ₗ[MvPolynomial σ (ZMod 2)] A) (gradeB : ℤ → AddSubgroup B)
      (levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B)
      (dB : B →ₗ[MvPolynomial σ (ZMod 2)] B) (φ : A →ₗ[MvPolynomial σ (ZMod 2)] B),
      IsFilteredQuasiIsoModTwo gradeA levelA dA gradeB levelB dB φ → ∀ s : ι → ℚ,
        ((∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
          ∀ b ∈ levelB s, dB b = 0 → ∃ b' ∈ levelB s, dB b' = b) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h s => ((iff_isFilteredQuasiIso _).1 h).acyclic_iff s

/-- Quasi-isomorphic complexes have the same acyclic levels: every cycle of the level `s` of the
one bounds in that level exactly when every cycle of the level `s` of the other does. -/
theorem quasiIsomorphicModTwo_acyclic_iff :
    ∀ (σ ι A B : Type) (g : σ → ι → ℚ) [AddCommGroup A] [Module (MvPolynomial σ (ZMod 2)) A]
      [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B] (gradeA : ℤ → AddSubgroup A)
      (levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A)
      (dA : A →ₗ[MvPolynomial σ (ZMod 2)] A) (gradeB : ℤ → AddSubgroup B)
      (levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B)
      (dB : B →ₗ[MvPolynomial σ (ZMod 2)] B),
      QuasiIsomorphicModTwo g gradeA levelA dA gradeB levelB dB → ∀ s : ι → ℚ,
        ((∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a) ↔
          ∀ b ∈ levelB s, dB b = 0 → ∃ b' ∈ levelB s, dB b' = b) :=
  fun _ _ _ _ g _ _ _ _ _ _ _ _ _ _ h s => ((quasiIsomorphicModTwo_iff g).1 h).acyclic_iff s

variable {σ : Type w} {ι : Type w'} {A B D : Type v} [AddCommGroup A]
  [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B]
  [AddCommGroup D] [Module (MvPolynomial σ (ZMod 2)) D]
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
  {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A} {gradeB : ℤ → AddSubgroup B}
  {levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B}
  {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B} {gradeD : ℤ → AddSubgroup D}
  {levelD : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) D}
  {dD : D →ₗ[MvPolynomial σ (ZMod 2)] D} {g : σ → ι → ℚ}

/-- The composite of two filtered quasi-isomorphisms is a filtered quasi-isomorphism. -/
theorem comp {f : A →ₗ[MvPolynomial σ (ZMod 2)] B} {φ : B →ₗ[MvPolynomial σ (ZMod 2)] D}
    (hf : IsFilteredQuasiIsoModTwo gradeA levelA dA gradeB levelB dB f)
    (hφ : IsFilteredQuasiIsoModTwo gradeB levelB dB gradeD levelD dD φ) :
    IsFilteredQuasiIsoModTwo gradeA levelA dA gradeD levelD dD (φ ∘ₗ f) :=
  (iff_isFilteredQuasiIso _).2
    (((iff_isFilteredQuasiIso f).1 hf).comp ((iff_isFilteredQuasiIso φ).1 hφ))

/-- The relation is symmetric. -/
theorem symm (h : QuasiIsomorphicModTwo g gradeA levelA dA gradeB levelB dB) :
    QuasiIsomorphicModTwo g gradeB levelB dB gradeA levelA dA := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, hφ, hψ⟩ := h
  exact ⟨C, i1, i2, gradeC, levelC, dC, hC, hψ, hφ⟩

/-- The relation is transitive through a filtered complex; with `refl` and `symm` it is an
equivalence relation on the filtered complexes over the polynomial ring. -/
theorem trans (hB : IsFilteredComplex g gradeB levelB dB)
    (h₁ : QuasiIsomorphicModTwo g gradeA levelA dA gradeB levelB dB)
    (h₂ : QuasiIsomorphicModTwo g gradeB levelB dB gradeD levelD dD) :
    QuasiIsomorphicModTwo g gradeA levelA dA gradeD levelD dD :=
  (quasiIsomorphicModTwo_iff g).2
    (FilteredQuasiIsomorphic.trans hB ((quasiIsomorphicModTwo_iff g).1 h₁)
      ((quasiIsomorphicModTwo_iff g).1 h₂))

/-- A filtered complex is quasi-isomorphic to the zero complex exactly when all its levels are
acyclic: every cycle of a level is the boundary of an element of that level. -/
theorem zero_iff (hA : IsFilteredComplex g gradeA levelA dA) :
    QuasiIsomorphicModTwo g gradeA levelA dA (fun _ => (⊥ : AddSubgroup PUnit.{v + 1}))
        (fun _ => ⊥) (0 : PUnit.{v + 1} →ₗ[MvPolynomial σ (ZMod 2)] PUnit.{v + 1}) ↔
      ∀ s, ∀ a ∈ levelA s, dA a = 0 → ∃ a' ∈ levelA s, dA a' = a :=
  (quasiIsomorphicModTwo_iff g).trans (filteredQuasiIsomorphic_punit_iff hA)

end Properties

end FilteredQuasiIsoModTwoSanity

end Grid
