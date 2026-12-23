import Canon.KhovanovRozansky.ExtCategory
import Canon.KhovanovRozansky.Complex
import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.MatrixFactorization.ExtClasses
import Canon.Lemmas.MatrixFactorization.ExtKoszul
import Canon.Lemmas.MatrixFactorization.Computations

/-!
# Tests for the category `H'_{I,s}`

The potential `w(I, s)` is the potential of the end points of a tangle diagram, and for two points
of opposite signs it is `x₀ⁿ⁺¹ - x₁ⁿ⁺¹`.  The objects of `H'_{I,s}` are the graded factorizations
of `w(I, s)` with finite-dimensional cohomology: the factorization of an arc is one, a
factorization of infinite rank with zero differential is not.  Every morphism is the class of a
cocycle; a cocycle and its negative give the same morphism, and two cocycles give the same
morphism exactly when their difference or their sum is homotopic to zero.  Homotopic homomorphisms
of graded factorizations, the morphisms of `hmf_w`, give the same morphism, and every object is
isomorphic to its two shifts.  For factorizations with zero differential the morphisms are the
linear maps up to sign; on the factorization of an arc the multiplications by the two variables
coincide, and the identity is not zero.  The sets of morphisms carry no addition.
-/

namespace KhovanovRozansky.ExtCategorySanity

open CategoryTheory MatrixFactorization GradedFactorization

attribute [local instance] extUpToSignCategory

/-- For two points with the signs `1` and `-1` the potential is `x₀ⁿ⁺¹ - x₁ⁿ⁺¹`, the potential of
an arc from the point `1` to the point `0`. -/
theorem signedPotential_pair (n : ℕ) :
    signedPotential n (![1, -1] : Fin 2 → ℤˣ)
      = (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1) := by
  simp [signedPotential, Fin.sum_univ_two]
  ring

/-- The potential of the end points of a tangle diagram is the potential `w(I, s)` for the sign
`-1` at the end points where a strand starts and `1` where a strand ends. -/
theorem boundaryPotential_eq_signedPotential {I : Type} [Fintype I] (n : ℕ) (ε : I → Bool) :
    boundaryPotential n ε = signedPotential n fun i => if ε i = true then -1 else 1 := by
  unfold boundaryPotential signedPotential
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : ε i <;> simp [h]

/-- On the empty set the potential is zero. -/
theorem signedPotential_empty (n : ℕ) (s : Fin 0 → ℤˣ) : signedPotential n s = 0 := by
  simp [signedPotential]

/-- A graded factorization of `w(I, s)` with finite-dimensional cohomology, as an object of
`H'_{I,s}`. -/
noncomputable def obj {I : Type} [Fintype I] {n : ℕ} {s : I → ℤˣ}
    (M : GradedFactorization I n (signedPotential n s))
    (h : FiniteDimensional ℚ (↥(LinearMap.ker M.dBar) ⧸
      (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar))) : ExtUpToSign n s :=
  (⟨⟨Weighted.of M⟩, h⟩ : hmf I n (signedPotential n s) fun _ => 2)

/-- The objects of `H'_{I,s}` are the graded factorizations of `w(I, s)` whose cohomology, that of
the reduction modulo the variables in all parities and degrees together, is
finite-dimensional. -/
theorem exists_fac_eq_iff {I : Type} [Fintype I] {n : ℕ} {s : I → ℤˣ}
    (M : GradedFactorization I n (signedPotential n s)) :
    (∃ X : ExtUpToSign n s, X.fac = M) ↔ FiniteDimensional ℚ (↥(LinearMap.ker M.dBar) ⧸
      (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar)) := by
  constructor
  · rintro ⟨X, rfl⟩
    exact X.property
  · exact fun h => ⟨obj M h, rfl⟩

/-- A free module of infinite rank with zero differential, with one basis element in every
degree `k ≥ 0`, is a factorization of the potential zero of the empty set whose cohomology is
finite-dimensional in every single degree but not altogether: it is not an object of
`H'_{I,s}`. -/
theorem fac_ne_zeroDifferential_nat (n : ℕ) (s : Fin 0 → ℤˣ) (X : ExtUpToSign n s) :
    X.fac ≠ (zeroDifferential (Fin 0) n ℕ (fun _ => 0) fun k => (k : ℤ)).ofEq
      (signedPotential_empty n s).symm := by
  intro h
  have hX := (exists_fac_eq_iff _).1 ⟨X, h⟩
  have : Infinite ((zeroDifferential (Fin 0) n ℕ (fun _ => 0) fun k => (k : ℤ)).ofEq
      (signedPotential_empty n s).symm).Gen := inferInstanceAs (Infinite ℕ)
  exact not_finiteDimensional_cohomology_of_infinite _ rfl hX

/-- The morphism of `H'_{I,s}` that is the class, up to sign, of a cocycle of the complex of
linear maps between two factorizations. -/
noncomputable def homMk {I : Type} [Fintype I] {n : ℕ} {s : I → ℤˣ}
    {M N : ExtUpToSign n s} (f : LinearMap.ker (homDifferential M.fac N.fac)) : M ⟶ N :=
  Quotient.mk (extSignSetoid M.fac N.fac) (Ext.mk f)

section

variable {I : Type} [Fintype I] {n : ℕ} {s : I → ℤˣ} {M N P : ExtUpToSign n s}

/-- Every morphism of `H'_{I,s}` is the class of a cocycle: of a map of the underlying
factorizations, of either parity, that commutes or anticommutes with the differentials. -/
theorem homMk_surjective : Function.Surjective (homMk : _ → (M ⟶ N)) := by
  intro x
  induction x using Quotient.inductionOn with | _ a => ?_
  obtain ⟨f, rfl⟩ := Ext.mk_surjective a
  exact ⟨f, rfl⟩

/-- A cocycle and its negative give the same morphism of `H'_{I,s}`. -/
theorem homMk_neg (f : LinearMap.ker (homDifferential M.fac N.fac)) : homMk (-f) = homMk f :=
  Quotient.sound (Or.inr (Ext.mk_neg f))

/-- Two cocycles give the same morphism of `H'_{I,s}` exactly when their difference or their sum
is a coboundary: when the one is homotopic to the other or to its negative. -/
theorem homMk_eq_iff (f g : LinearMap.ker (homDifferential M.fac N.fac)) :
    homMk f = homMk g ↔ f.1 - g.1 ∈ LinearMap.range (homDifferential M.fac N.fac)
      ∨ f.1 + g.1 ∈ LinearMap.range (homDifferential M.fac N.fac) := by
  have e : homMk f = homMk g ↔ (Ext.mk f = Ext.mk g ∨ Ext.mk f = -Ext.mk g) := Quotient.eq
  rw [e, Ext.mk_eq_mk_iff, ← Ext.mk_neg, Ext.mk_eq_mk_iff]
  simp

/-- The identity of an object of `H'_{I,s}` is the class of the identity map. -/
theorem id_eq_homMk (h : LinearMap.id ∈ LinearMap.ker (homDifferential M.fac M.fac)) :
    𝟙 M = homMk ⟨LinearMap.id, h⟩ :=
  rfl

/-- The composite of the classes of two cocycles is the class of the composite map. -/
theorem homMk_comp (f : LinearMap.ker (homDifferential M.fac N.fac))
    (g : LinearMap.ker (homDifferential N.fac P.fac))
    (h : g.1 ∘ₗ f.1 ∈ LinearMap.ker (homDifferential M.fac P.fac)) :
    homMk f ≫ homMk g = homMk ⟨g.1 ∘ₗ f.1, h⟩ :=
  rfl

/-- On a linear map that preserves parity the differential of the complex of linear maps, whose
cohomology is `Ext`, is the commutator with the differentials of the factorizations. -/
theorem homDifferential_of_isGradedMap_zero
    {f : M.fac.carrier →ₗ[MvPolynomial I ℚ] N.fac.carrier} {k : ℤ}
    (hf : IsGradedMap M.fac.basis M.fac.parity M.fac.deg N.fac.basis N.fac.parity N.fac.deg
      f 0 k) :
    homDifferential M.fac N.fac f = N.fac.d ∘ₗ f - f ∘ₗ M.fac.d := by
  show N.fac.d ∘ₗ f - (N.fac.paritySign ∘ₗ f ∘ₗ M.fac.paritySign) ∘ₗ M.fac.d = _
  rw [paritySign_comp_comp_of_isGradedMap_zero hf]

/-- On a linear map that reverses parity the differential of the complex of linear maps is the
anticommutator with the differentials of the factorizations. -/
theorem homDifferential_of_isGradedMap_one
    {f : M.fac.carrier →ₗ[MvPolynomial I ℚ] N.fac.carrier} {k : ℤ}
    (hf : IsGradedMap M.fac.basis M.fac.parity M.fac.deg N.fac.basis N.fac.parity N.fac.deg
      f 1 k) :
    homDifferential M.fac N.fac f = N.fac.d ∘ₗ f + f ∘ₗ M.fac.d := by
  show N.fac.d ∘ₗ f - (N.fac.paritySign ∘ₗ f ∘ₗ M.fac.paritySign) ∘ₗ M.fac.d = _
  rw [paritySign_comp_comp_of_isGradedMap_one hf, LinearMap.neg_comp, sub_neg_eq_add]

/-- Two homomorphisms of graded factorizations give the same morphism of `H'_{I,s}` exactly when
their difference or their sum is homotopic to zero as a map of the underlying factorizations: of
the form `h d + d h` for a linear map `h`, of any degree.  So the classes of the homomorphisms are
their classes in the homotopy category `HMF_w` of the underlying factorizations, up to sign. -/
theorem homMk_hom_eq_iff (φ ψ : Weighted.of M.fac ⟶ Weighted.of N.fac) :
    (homMk ⟨φ.1, LinearMap.mem_ker.2 (homDifferential_hom (M := M.fac) (N := N.fac) φ)⟩ : M ⟶ N)
        = homMk ⟨ψ.1, LinearMap.mem_ker.2 (homDifferential_hom (M := M.fac) (N := N.fac) ψ)⟩
      ↔ (∃ h : M.fac.carrier →ₗ[MvPolynomial I ℚ] N.fac.carrier,
          φ.1 - ψ.1 = h ∘ₗ M.fac.d + N.fac.d ∘ₗ h)
        ∨ ∃ h : M.fac.carrier →ₗ[MvPolynomial I ℚ] N.fac.carrier,
          φ.1 + ψ.1 = h ∘ₗ M.fac.d + N.fac.d ∘ₗ h := by
  have h₁ : IsGradedMap M.fac.basis M.fac.parity M.fac.deg N.fac.basis N.fac.parity N.fac.deg
      (φ.1 - ψ.1) 0 0 := by
    rw [sub_eq_add_neg]
    exact φ.2.1.add ψ.2.1.neg
  have h₂ : IsGradedMap M.fac.basis M.fac.parity M.fac.deg N.fac.basis N.fac.parity N.fac.deg
      (φ.1 + ψ.1) 0 0 := φ.2.1.add ψ.2.1
  rw [homMk_eq_iff]
  exact or_congr (mem_range_homDifferential_iff_of_isGradedMap_zero h₁)
    (mem_range_homDifferential_iff_of_isGradedMap_zero h₂)

/-- Homotopic homomorphisms of graded factorizations give the same morphism of `H'_{I,s}`: the
morphisms of `hmf_w`, the homomorphisms of degree `0` up to homotopy, map to those of
`H'_{I,s}`. -/
theorem homMk_eq_of_homotopic (φ ψ : Weighted.of M.fac ⟶ Weighted.of N.fac)
    (h : Weighted.Homotopic φ ψ) :
    (homMk ⟨φ.1, LinearMap.mem_ker.2 (homDifferential_hom (M := M.fac) (N := N.fac) φ)⟩ : M ⟶ N)
      = homMk ⟨ψ.1, LinearMap.mem_ker.2 (homDifferential_hom (M := M.fac) (N := N.fac) ψ)⟩ :=
  (homMk_eq_iff _ _).2 (Or.inl (sub_mem_range_homDifferential_of_homotopic
    (M := M.fac) (N := N.fac) h))

/-- In `H'_{I,s}` every object is isomorphic to its shift `M⟨1⟩`, by the class of the identity
map of the module, a map that reverses parity: the shift is built into the `Ext` groups, whereas
in `hmf_w` the factorizations `M` and `M⟨1⟩` are different objects. -/
theorem nonempty_iso_shift (h : FiniteDimensional ℚ (↥(LinearMap.ker M.fac.shift.dBar) ⧸
    (LinearMap.range M.fac.shift.dBar).submoduleOf (LinearMap.ker M.fac.shift.dBar))) :
    Nonempty (M ≅ obj M.fac.shift h) :=
  ⟨{  hom := homMk ⟨M.fac.toShift, LinearMap.mem_ker.2 (homDifferential_toShift M.fac)⟩
      inv := homMk ⟨M.fac.ofShift, LinearMap.mem_ker.2 (homDifferential_ofShift M.fac)⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩

/-- In `H'_{I,s}` every object is isomorphic to each of its grading shifts `M{k}`: the morphisms
are taken between the underlying factorizations, without the grading by degree. -/
theorem nonempty_iso_gradingShift (k : ℤ)
    (h : FiniteDimensional ℚ (↥(LinearMap.ker (M.fac.gradingShift k).dBar) ⧸
      (LinearMap.range (M.fac.gradingShift k).dBar).submoduleOf
        (LinearMap.ker (M.fac.gradingShift k).dBar))) :
    Nonempty (M ≅ obj (M.fac.gradingShift k) h) :=
  ⟨{  hom := homMk ⟨M.fac.toGradingShift k,
        LinearMap.mem_ker.2 (homDifferential_toGradingShift M.fac k)⟩
      inv := homMk ⟨M.fac.ofGradingShift k,
        LinearMap.mem_ker.2 (homDifferential_ofGradingShift M.fac k)⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩

/-- Between factorizations with zero differentials the morphisms of `H'_{I,s}` are the linear
maps up to sign: two maps give the same morphism exactly when they are equal or negatives of each
other. -/
theorem homMk_eq_iff_of_d_eq_zero (hM : M.fac.d = 0) (hN : N.fac.d = 0)
    (f g : LinearMap.ker (homDifferential M.fac N.fac)) :
    homMk f = homMk g ↔ f.1 = g.1 ∨ f.1 = -g.1 := by
  have hr : ∀ x, x ∈ LinearMap.range (homDifferential M.fac N.fac) ↔ x = 0 := by
    intro x
    rw [homDifferential_eq_zero_of_d_eq_zero hM hN, LinearMap.range_zero, Submodule.mem_bot]
  rw [homMk_eq_iff, hr, hr, sub_eq_zero, add_eq_zero_iff_eq_neg]

end

/-- The rational numbers in parity `0` and degree `0`, a factorization of the potential zero of
the empty set, as an object of `H'_{I,s}` for `I` empty. -/
noncomputable def unit (n : ℕ) (s : Fin 0 → ℤˣ) : ExtUpToSign n s :=
  obj (unitFactorization (Fin 0) n (signedPotential_empty n s).symm)
    (finiteDimensional_cohomology_of_finite _)

/-- For `I` empty the potential is zero and a factorization may have zero differential.  An
object of `H'_{I,s}` with zero differential has finite rank, its cohomology being
finite-dimensional: two of its endomorphisms are the same morphism as soon as they agree on
finitely many basis elements, chosen for the object.  The free module of infinite rank with zero
differential has no such finite set. -/
theorem exists_finset_homMk_eq (n : ℕ) (s : Fin 0 → ℤˣ) (X : ExtUpToSign n s)
    (hX : X.fac.d = 0) :
    ∃ t : Finset X.fac.Gen, ∀ f g : LinearMap.ker (homDifferential X.fac X.fac),
      (∀ i ∈ t, f.1 (X.fac.basis i) = g.1 (X.fac.basis i)) → homMk f = homMk g := by
  have hfin : Finite X.fac.Gen := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    exact not_finiteDimensional_cohomology_of_infinite X.fac hX ((exists_fac_eq_iff _).1 ⟨X, rfl⟩)
  have := Fintype.ofFinite X.fac.Gen
  refine ⟨Finset.univ, fun f g h => congrArg homMk (Subtype.ext ?_)⟩
  exact X.fac.basis.ext fun i => h i (Finset.mem_univ i)

/-- The endomorphisms of the rational numbers in `H'_{I,s}`, for `I` empty, are the rational
numbers up to sign: the multiplications by `a` and by `b` give the same morphism exactly when
`a = b` or `a = -b`. -/
theorem homMk_smulIdCocycle_unit_eq_iff (n : ℕ) (s : Fin 0 → ℤˣ) (a b : ℚ) :
    homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C a))
        = homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C b))
      ↔ a = b ∨ a = -b := by
  have e : homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C a))
        = homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C b))
      ↔ (Ext.mk (smulIdCocycle (unit n s).fac (MvPolynomial.C a))
          = Ext.mk (smulIdCocycle (unit n s).fac (MvPolynomial.C b))
        ∨ Ext.mk (smulIdCocycle (unit n s).fac (MvPolynomial.C a))
          = -Ext.mk (smulIdCocycle (unit n s).fac (MvPolynomial.C b))) := Quotient.eq
  have hd : (unit n s).fac.d = 0 := rfl
  have : Nonempty (unit n s).fac.Gen := inferInstanceAs (Nonempty Unit)
  rw [e, ← Ext.mk_neg, neg_smulIdCocycle, ← map_neg,
    Ext.mk_smulIdCocycle_eq_iff (unit n s).fac hd, Ext.mk_smulIdCocycle_eq_iff (unit n s).fac hd,
    MvPolynomial.C_inj, MvPolynomial.C_inj]

/-- In `H'_{I,s}` the composite of the multiplications by `a` and by `b` on the rational numbers
is the multiplication by `a b`. -/
theorem homMk_smulIdCocycle_unit_comp (n : ℕ) (s : Fin 0 → ℤˣ) (a b : ℚ) :
    homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C a))
        ≫ homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C b))
      = homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C (a * b))) := by
  refine congrArg homMk ?_
  rw [cocycleComp_smulIdCocycle, ← map_mul]

/-- The sets of morphisms of `H'_{I,s}` carry no addition induced by that of maps: the
multiplications by `1` and by `-1` on the rational numbers give the same morphism, but after
adding the identity to both they give different ones. -/
theorem homMk_add_not_well_defined (n : ℕ) (s : Fin 0 → ℤˣ) :
    homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C 1))
        = homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C (-1)))
      ∧ homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C 1)
          + smulIdCocycle (unit n s).fac (MvPolynomial.C 1))
        ≠ homMk (smulIdCocycle (unit n s).fac (MvPolynomial.C (-1))
          + smulIdCocycle (unit n s).fac (MvPolynomial.C 1)) := by
  refine ⟨(homMk_smulIdCocycle_unit_eq_iff n s 1 (-1)).2 (Or.inr (neg_neg 1).symm), ?_⟩
  rw [smulIdCocycle_add, smulIdCocycle_add, ← map_add, ← map_add, Ne,
    homMk_smulIdCocycle_unit_eq_iff]
  norm_num

/-- The factorization `L⁰₁` of an arc from the point `1` to the point `0`, as an object of
`H'_{I,s}` for the two points with the signs `1` and `-1`. -/
noncomputable def arc (n : ℕ) : ExtUpToSign n (![1, -1] : Fin 2 → ℤˣ) :=
  obj ((arcFactorizationB n (0 : Fin 2) 1).ofEq (signedPotential_pair n).symm) (by
    have : Finite ((arcFactorizationB n (0 : Fin 2) 1).ofEq (signedPotential_pair n).symm).Gen :=
      inferInstanceAs (Finite (Fin 2))
    exact finiteDimensional_cohomology_of_finite _)

/-- The differential of the factorization of the arc takes the even basis element to `π₀₁` times
the odd one. -/
theorem arc_d_zero (n : ℕ) :
    (arc n).fac.d ((arc n).fac.basis (0 : Fin 2))
      = arcPoly n (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1)
        • (arc n).fac.basis (1 : Fin 2) := by
  show Matrix.toLin' !![0, (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ);
      arcPoly n (MvPolynomial.X 0) (MvPolynomial.X 1), 0]
      (Pi.basisFun (MvPolynomial (Fin 2) ℚ) (Fin 2) 0)
    = arcPoly n (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1)
      • Pi.basisFun (MvPolynomial (Fin 2) ℚ) (Fin 2) 1
  funext i
  fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]

/-- The differential of the factorization of the arc takes the odd basis element to `x₀ - x₁`
times the even one. -/
theorem arc_d_one (n : ℕ) :
    (arc n).fac.d ((arc n).fac.basis (1 : Fin 2))
      = (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
        • (arc n).fac.basis (0 : Fin 2) := by
  show Matrix.toLin' !![0, (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ);
      arcPoly n (MvPolynomial.X 0) (MvPolynomial.X 1), 0]
      (Pi.basisFun (MvPolynomial (Fin 2) ℚ) (Fin 2) 1)
    = (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      • Pi.basisFun (MvPolynomial (Fin 2) ℚ) (Fin 2) 0
  funext i
  fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]

/-- On the factorization of an arc the multiplications by the variables of its two end points
give the same endomorphism in `H'_{I,s}`: their difference is homotopic to zero. -/
theorem homMk_smulIdCocycle_arc_X (n : ℕ) :
    homMk (smulIdCocycle (arc n).fac (MvPolynomial.X 0))
      = homMk (smulIdCocycle (arc n).fac (MvPolynomial.X 1)) := by
  refine (homMk_eq_iff _ _).2 (Or.inl ?_)
  have hg : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have key := smul_id_mem_range_homDifferential_of_two (M := (arc n).fac) (0 : Fin 2) (1 : Fin 2)
    hg h01 rfl rfl _ _ (arc_d_zero n) (arc_d_one n)
  rw [smulIdCocycle_val, smulIdCocycle_val, ← sub_smul]
  exact key

/-- For the two points with the signs `1` and `-1` the potential `w(I, s)` is `x₀ⁿ⁺¹ - x₁ⁿ⁺¹`:
the category `H'_{I,s}` has an object with a basis element on which the square of the
differential is the multiplication by `x₀ⁿ⁺¹ - x₁ⁿ⁺¹`, and on which the multiplications by `x₀`
and by `x₁` are the same endomorphism.  The factorization of an arc from the point `1` to the
point `0` is such an object. -/
theorem exists_d_d_basis_eq_and_homMk_X_eq (n : ℕ) :
    ∃ (X : ExtUpToSign n (![1, -1] : Fin 2 → ℤˣ)) (e : X.fac.Gen),
      X.fac.d (X.fac.d (X.fac.basis e))
          = (MvPolynomial.X 0 ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1) : MvPolynomial (Fin 2) ℚ)
            • X.fac.basis e
        ∧ homMk (smulIdCocycle X.fac (MvPolynomial.X 0))
          = homMk (smulIdCocycle X.fac (MvPolynomial.X 1)) :=
  ⟨arc n, (0 : Fin 2),
    ((arc n).fac.d_sq _).trans (congrArg (· • (arc n).fac.basis (0 : Fin 2))
      (signedPotential_pair n)),
    homMk_smulIdCocycle_arc_X n⟩

/-- For `n ≥ 1` the identity of the factorization of an arc is not the zero morphism of
`H'_{I,s}`: the factorization is not contractible. -/
theorem homMk_smulIdCocycle_arc_one_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    homMk (smulIdCocycle (arc n).fac 1) ≠ homMk (smulIdCocycle (arc n).fac 0) := by
  have hπ : MvPolynomial.constantCoeff
      (arcPoly n (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1)) = 0 :=
    constantCoeff_eq_zero_of_hasDegree (hasDegree_arcPoly n (HasDegree.X 0) (HasDegree.X 1))
      (by omega)
  have hd : (arc n).fac.dBar = 0 := by
    refine dBar_eq_zero _ fun g h => ?_
    have hg : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
    rcases hg g with rfl | rfl
    · rw [arc_d_zero, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hπ, zero_mul]
    · rw [arc_d_one, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_sub,
        MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X, sub_self, zero_mul]
  have : Nonempty (arc n).fac.Gen := inferInstanceAs (Nonempty (Fin 2))
  have hid := id_notMem_range_homDifferential hd
  rw [Ne, homMk_eq_iff, smulIdCocycle_val, smulIdCocycle_val, one_smul, zero_smul, sub_zero,
    add_zero, or_self]
  exact hid

/-- For `n = 0` the factorization of an arc is contractible: its identity is the zero morphism of
`H'_{I,s}`, since `π₀₁ = 1`. -/
theorem homMk_smulIdCocycle_arc_one_eq_zero :
    homMk (smulIdCocycle (arc 0).fac 1) = homMk (smulIdCocycle (arc 0).fac 0) := by
  refine (homMk_eq_iff _ _).2 (Or.inl ?_)
  have hg : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have key := smul_id_mem_range_homDifferential_of_two' (M := (arc 0).fac) (0 : Fin 2) (1 : Fin 2)
    hg h01 rfl rfl _ _ (arc_d_zero 0) (arc_d_one 0)
  have hπ : arcPoly 0 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1) = 1 := by
    simp [arcPoly]
  rw [hπ] at key
  rw [smulIdCocycle_val, smulIdCocycle_val, zero_smul, sub_zero]
  exact key

end KhovanovRozansky.ExtCategorySanity
