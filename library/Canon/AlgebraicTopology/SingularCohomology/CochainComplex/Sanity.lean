/-
Tests for the singular cochain complex.
-/
import Canon.AlgebraicTopology.SingularCohomology.CochainComplex
import Canon.Lemmas.SingularCohomology.HomExtend

/-!
# Tests for `AlgebraicTopology.singularCochainComplexB`

The term of degree `n ≥ 0` is `Hom_R (S_n(X; R), A)` (`singularCochainComplexB.toDual`), the
terms of negative degree are zero, and the coboundary is that of the Hom cochain complex,
`(δ φ) (c) = (-1) ^ n • φ (∂ c)` in degree `n`; on the chain of a singular simplex it is
`(-1) ^ n` times the alternating sum of the values on the chains of the faces, and on the
simplex of a path the value at the end minus the value at the start.  The cochains of degree
`n` are the functions on the singular `n`-simplices (`singularCochainComplexB.ofCochain`), which
`Canon.AlgebraicTopology.SingularCohomology` uses as cochains; the coboundaries agree up to the
sign `(-1) ^ n`, and the cohomology of the complex, the kernel of the coboundary modulo the
image of the previous one, is `AlgebraicTopology.singularCohomologyB`.
Examples: for a one-point space every term of non-negative degree is the coefficient module,
the coboundary vanishes out of the even degrees, and out of degree `1` it is not zero and
carries the sign `-1`; for the circle the first cohomology of the complex is the coefficient
module.
-/

namespace AlgebraicTopology

universe u

open CategoryTheory Simplicial Opposite

/-- A cochain of degree `n ≥ 0` as a linear map on the singular `n`-chains: the term of degree
`n` of the complex is `Hom_R (S_n(X; R), A)`, the term of degree `n` of the chain complex placed
in the integer grading being identified with `S_n(X; R)` by the isomorphism of the extension. -/
noncomputable def singularCochainComplexB.toDual (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (singularCochainComplexB R A X).X n ≃ₗ[R]
      ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of X)).X n →ₗ[R] A) :=
  ChainComplex.homCochainComplexExtendEquiv _ _ _ rfl

/-- The coboundary is the one of the Hom cochain complex: for a cochain `φ` of degree `n`,
`(δ φ) (c) = (-1) ^ n • φ (∂ c)`. -/
theorem singularCochainComplexB_toDual_d (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (φ : (singularCochainComplexB R A X).X n) :
    singularCochainComplexB.toDual R A X (n + 1)
        (((singularCochainComplexB R A X).d n (n + 1)).hom φ) =
      (-1 : ℤ) ^ n • (singularCochainComplexB.toDual R A X n φ) ∘ₗ
        ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (TopCat.of X)).d (n + 1) n).hom := by
  rw [← Int.coe_negOnePow_natCast]
  exact ChainComplex.homCochainComplexExtendEquiv_d _ _ _ rfl rfl φ

/-- The terms of negative degree are zero. -/
theorem singularCochainComplexB_isZero_X_of_neg (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (p : ℤ) (hp : p < 0) :
    Limits.IsZero ((singularCochainComplexB R A X).X p) :=
  ChainComplex.isZero_homCochainComplex_extend_X _ _ _ p fun n h => by
    have h' : (n : ℤ) = p := h
    omega

/-- The coboundary on the chain `1 · σ` of a singular simplex `σ`: for a cochain `φ` of degree
`n`, the value of `δ φ` there is `(-1) ^ n` times the alternating sum of the values of `φ` on
the chains of the faces of `σ`. -/
theorem singularCochainComplexB_toDual_d_singularChainOfSimplex (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (φ : (singularCochainComplexB R A X).X n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularCochainComplexB.toDual R A X (n + 1)
        (((singularCochainComplexB R A X).d n (n + 1)).hom φ) (singularChainOfSimplex R σ) =
      (-1 : ℤ) ^ n • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        singularCochainComplexB.toDual R A X n φ
          (singularChainOfSimplex R ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) := by
  rw [singularCochainComplexB_toDual_d, LinearMap.smul_apply, LinearMap.comp_apply,
    d_singularChainOfSimplex, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => map_zsmul _ _ _)

/-- The coboundary of a cochain of degree `0` on the simplex of a path from `x` to `y`: the
value at `y` minus the value at `x`. -/
theorem singularCochainComplexB_toDual_d_zero_ofPath (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X]
    (φ : (singularCochainComplexB R A X).X 0) {x y : X} (p : Path x y) :
    singularCochainComplexB.toDual R A X 1 (((singularCochainComplexB R A X).d 0 1).hom φ)
        (singularChainOfSimplex R (SingularSimplex.ofPath p)) =
      singularCochainComplexB.toDual R A X 0 φ
          (singularChainOfSimplex R (SingularSimplex.vertexAt y)) -
        singularCochainComplexB.toDual R A X 0 φ
          (singularChainOfSimplex R (SingularSimplex.vertexAt x)) := by
  refine (singularCochainComplexB_toDual_d_singularChainOfSimplex R A X 0 φ _).trans ?_
  rw [Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]
  simp [sub_eq_add_neg]

/-- The cochain of degree `n` that a function `ψ` on the singular `n`-simplices is: its linear
extension to chains. This identifies the cochains of
`Canon.AlgebraicTopology.SingularCohomology`, the functions on singular simplices, with the
terms of the complex. -/
noncomputable def singularCochainComplexB.ofCochain (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    singularCochain X A n ≃ₗ[R] (singularCochainComplexB R A X).X n :=
  (singularCochainEquivDual R X A n).trans (singularCochainComplexB.toDual R A X n).symm

/-- The cochain of a function `ψ` on simplices has the value `ψ σ` on the chain `1 · σ` of each
singular simplex `σ`. -/
theorem singularCochainComplexB_toDual_ofCochain_singularChainOfSimplex (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (ψ : singularCochain X A n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularCochainComplexB.toDual R A X n (singularCochainComplexB.ofCochain R A X n ψ)
      (singularChainOfSimplex R σ) = ψ σ := by
  rw [singularCochainComplexB.ofCochain, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact singularCochainEquivDual_apply_singularChainOfSimplex R ψ σ

/-- The cochains of degree `n` are the functions on the singular `n`-simplices: a cochain is
determined by its values on the chains of the simplices, and these values are arbitrary. -/
theorem singularCochainComplexB_toDual_singularChainOfSimplex_bijective (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Bijective (fun (φ : (singularCochainComplexB R A X).X n)
      (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) =>
        singularCochainComplexB.toDual R A X n φ (singularChainOfSimplex R σ)) := by
  have h : (fun (φ : (singularCochainComplexB R A X).X n)
      (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) =>
        singularCochainComplexB.toDual R A X n φ (singularChainOfSimplex R σ)) =
      (singularCochainComplexB.ofCochain R A X n).symm := by
    funext φ σ
    obtain ⟨ψ, rfl⟩ := (singularCochainComplexB.ofCochain R A X n).surjective φ
    rw [singularCochainComplexB_toDual_ofCochain_singularChainOfSimplex,
      LinearEquiv.symm_apply_apply]
  rw [h]
  exact (singularCochainComplexB.ofCochain R A X n).symm.bijective

/-- On the cochains of functions the coboundary of the complex is, up to the sign of the Hom
cochain complex, the coboundary `AlgebraicTopology.singularCoboundary` of functions on singular
simplices, the alternating sum over the faces. -/
theorem singularCochainComplexB_d_ofCochain (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (ψ : singularCochain X A n) :
    ((singularCochainComplexB R A X).d n (n + 1)).hom
        (singularCochainComplexB.ofCochain R A X n ψ) =
      (-1 : ℤ) ^ n • singularCochainComplexB.ofCochain R A X (n + 1)
        (singularCoboundary R X A n ψ) := by
  refine (singularCochainComplexB.toDual R A X (n + 1)).injective ?_
  rw [singularCochainComplexB_toDual_d, map_zsmul]
  simp only [singularCochainComplexB.ofCochain, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rw [singularCochainEquivDual_singularCoboundary]

/-- The complex is the complex of cochains of `Canon.AlgebraicTopology.SingularCohomology` up
to the signs of the Hom cochain complex: the functions on the singular `n`-simplices are
identified with the term of degree `n`, and the identifications carry the coboundary
`AlgebraicTopology.singularCoboundary` out of degree `n` to `(-1) ^ n` times the differential
of the complex. -/
theorem singularCochainComplexB_exists_linearEquiv_singularCochain (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] :
    ∃ E : ∀ n : ℕ, singularCochain X A n ≃ₗ[R] (singularCochainComplexB R A X).X n,
      ∀ (n : ℕ) (ψ : singularCochain X A n),
        ((singularCochainComplexB R A X).d n (n + 1)).hom (E n ψ) =
          (-1 : ℤ) ^ n • E (n + 1) (singularCoboundary R X A n ψ) :=
  ⟨singularCochainComplexB.ofCochain R A X, singularCochainComplexB_d_ofCochain R A X⟩

/-- The cochains of functions carry the cocycles of functions on singular simplices onto the
kernel of the coboundary of the complex. -/
theorem singularCochainComplexB_map_ofCochain_singularCocycles (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (singularCocyclesB R X A n).map (singularCochainComplexB.ofCochain R A X n).toLinearMap =
      LinearMap.ker ((singularCochainComplexB R A X).d n (n + 1)).hom := by
  ext φ
  obtain ⟨ψ, rfl⟩ := (singularCochainComplexB.ofCochain R A X n).surjective φ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    singularCochainComplexB_d_ofCochain, mem_singularCocycles_iff, ← Int.coe_negOnePow_natCast,
    Int.negOnePow_smul_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- The cochains of functions carry the coboundaries of functions on singular simplices onto
the image of the coboundary of the complex; in degree `0` both are zero. -/
theorem singularCochainComplexB_map_ofCochain_singularCoboundaries (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (singularCoboundariesB R X A n).map (singularCochainComplexB.ofCochain R A X n).toLinearMap =
      LinearMap.range ((singularCochainComplexB R A X).d ((n : ℤ) - 1) n).hom := by
  cases n with
  | zero =>
    have h0 : (singularCochainComplexB R A X).d (((0 : ℕ) : ℤ) - 1) (0 : ℕ) = 0 :=
      (singularCochainComplexB_isZero_X_of_neg R A X _ (by simp)).eq_of_src _ _
    rw [h0]
    simp [singularCoboundariesB]
  | succ m =>
    have hm : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
    rw [hm]
    ext φ
    constructor
    · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
      refine ⟨(-1 : ℤ) ^ m • singularCochainComplexB.ofCochain R A X m ψ, ?_⟩
      rw [map_zsmul]
      refine (congrArg _ (singularCochainComplexB_d_ofCochain R A X m ψ)).trans ?_
      rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_smul]
      rfl
    · rintro ⟨φ', rfl⟩
      obtain ⟨ψ, rfl⟩ := (singularCochainComplexB.ofCochain R A X m).surjective φ'
      refine ⟨singularCoboundary R X A m ((-1 : ℤ) ^ m • ψ), ⟨_, rfl⟩, ?_⟩
      rw [map_zsmul, LinearEquiv.coe_coe, map_zsmul]
      exact (singularCochainComplexB_d_ofCochain R A X m ψ).symm

/-- The cohomology of the complex is `AlgebraicTopology.singularCohomologyB`: the kernel of the
differential out of degree `n` modulo the image of the differential into degree `n` is
isomorphic to `H^n(X; A)`. -/
theorem singularCochainComplexB_ker_mod_range_equiv (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Nonempty (singularCohomologyB R X A n ≃ₗ[R]
      (LinearMap.ker ((singularCochainComplexB R A X).d n (n + 1)).hom ⧸
        (LinearMap.range ((singularCochainComplexB R A X).d ((n : ℤ) - 1) n).hom).submoduleOf
          (LinearMap.ker ((singularCochainComplexB R A X).d n (n + 1)).hom))) :=
  ⟨Submodule.quotientSubmoduleOfEquiv (singularCochainComplexB.ofCochain R A X n) _ _ _ _
    (singularCochainComplexB_map_ofCochain_singularCocycles R A X n)
    (singularCochainComplexB_map_ofCochain_singularCoboundaries R A X n)
    fun _ h => mem_singularCocycles_of_mem_singularCoboundaries R X A n h⟩

/-- Example: for a one-point space every term of non-negative degree is the coefficient
module. -/
theorem singularCochainComplexB_X_punit (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    [Module R A] (n : ℕ) :
    Nonempty ((singularCochainComplexB R A PUnit.{u + 1}).X n ≃ₗ[R] A) := by
  have := TopCat.subsingleton_toSSet_obj (X := PUnit.{u + 1}) (op ⦋n⦌)
  have : Inhabited ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋n⦌) :=
    ⟨(TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      (SingularSimplex.vertexAt PUnit.unit)⟩
  have : Unique ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋n⦌) := Unique.mk' _
  exact ⟨(singularCochainComplexB.ofCochain R A PUnit.{u + 1} n).symm.trans
    (LinearEquiv.funUnique _ R A)⟩

/-- Example: for a one-point space the coboundary out of every even degree vanishes, all faces
of a simplex being equal and their number even. -/
theorem singularCochainComplexB_d_punit_of_even (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (n : ℕ) (hn : Even n) :
    (singularCochainComplexB R A PUnit.{u + 1}).d n (n + 1) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
  obtain ⟨ψ, rfl⟩ := (singularCochainComplexB.ofCochain R A PUnit.{u + 1} n).surjective φ
  have h : singularCoboundary R PUnit.{u + 1} A n ψ = 0 := by
    funext σ
    rw [singularCoboundary_apply_of_subsingleton, if_pos hn]
    rfl
  rw [singularCochainComplexB_d_ofCochain, h, map_zero, smul_zero]
  rfl

/-- Example: for a one-point space the coboundary out of degree `1` is not zero: on a
`2`-simplex the three faces are equal and two of the three terms cancel. -/
theorem singularCochainComplexB_d_one_punit_ne_zero :
    (singularCochainComplexB ℤ ℤ PUnit).d 1 2 ≠ 0 := by
  intro h0
  have h := singularCochainComplexB_d_ofCochain ℤ ℤ PUnit 1
    (fun _ => 1 : singularCochain PUnit ℤ 1)
  have h1 : ((singularCochainComplexB ℤ ℤ PUnit).d (1 : ℕ) ((1 : ℕ) + 1)) = 0 := h0
  rw [h1] at h
  have h2 : singularCochainComplexB.ofCochain ℤ ℤ PUnit (1 + 1)
      (singularCoboundary ℤ PUnit ℤ 1 (fun _ => 1 : singularCochain PUnit ℤ 1)) = 0 := by
    have h3 := congrArg (fun x => (-1 : ℤ) ^ 1 • x) h
    simp only [smul_smul] at h3
    simpa using h3.symm
  rw [LinearEquiv.map_eq_zero_iff] at h2
  have h4 := congrFun h2 ((TopCat.toSSet.obj (TopCat.of PUnit)).σ 0
    ((TopCat.toSSet.obj (TopCat.of PUnit)).σ 0 (SingularSimplex.vertexAt PUnit.unit)))
  rw [singularCoboundary_apply_of_subsingleton] at h4
  simp at h4

/-- Example showing the sign: for a one-point space, the cochain of degree `1` with the value
`a` on every simplex has a coboundary with the value `-a` on every `2`-simplex: the alternating
sum over the three faces is `a`, and the sign of the Hom cochain complex in degree `1`
is `-1`. -/
theorem singularCochainComplexB_toDual_d_one_punit (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (a : A)
    (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋2⦌) :
    singularCochainComplexB.toDual R A PUnit.{u + 1} 2
        (((singularCochainComplexB R A PUnit.{u + 1}).d 1 2).hom
          (singularCochainComplexB.ofCochain R A PUnit.{u + 1} 1 fun _ => a))
        (singularChainOfSimplex R σ) = -a := by
  refine (singularCochainComplexB_toDual_d_singularChainOfSimplex R A PUnit.{u + 1} 1
    (singularCochainComplexB.ofCochain R A PUnit.{u + 1} 1 fun _ => a) σ).trans ?_
  simp only [singularCochainComplexB_toDual_ofCochain_singularChainOfSimplex]
  simp [Fin.sum_univ_succ]

/-- Example: for the circle, the cohomology of the complex in degree `1`, the kernel of the
coboundary modulo the image of the coboundary from degree `0`, is the coefficient module. -/
theorem singularCochainComplexB_ker_mod_range_circle (R : Type) [CommRing R] (A : Type)
    [AddCommGroup A] [Module R A] :
    Nonempty ((LinearMap.ker ((singularCochainComplexB R A Circle).d 1 2).hom ⧸
      (LinearMap.range ((singularCochainComplexB R A Circle).d 0 1).hom).submoduleOf
        (LinearMap.ker ((singularCochainComplexB R A Circle).d 1 2).hom)) ≃ₗ[R] A) := by
  obtain ⟨e⟩ := singularCochainComplexB_ker_mod_range_equiv R A Circle 1
  exact ⟨e.symm.trans (singularCohomologyOneCircle R A)⟩

end AlgebraicTopology
