import Canon.AlgebraicGeometry.WeilConjectures.Lefschetz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

universe u

open CategoryTheory Limits MvPolynomial LaurentPolynomial
open LinearMap (BilinForm)

noncomputable section

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `H₀` lies in the hyperplane at infinity `P₀^∞`.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem hypersurfaceAtInfinity_subset (k : Type*) [CommRing k] (n : ℕ)
    (Q : MvPolynomial (Fin n) k) : hypersurfaceAtInfinity k n Q ⊆ hyperplaneAtInfinity k n :=
  ProjectiveSpectrum.zeroLocus_anti_mono _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))

/-- The leading form of `Q = x₁² + x₁` (one variable, `d = 2`) is `T₁²`.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem leadingForm_X_sq_add_X :
    (X 0 ^ 2 + X 0 : MvPolynomial (Fin 1) ℚ).leadingForm = X 1 ^ 2 := by
  have hd : (X 0 ^ 2 + X 0 : MvPolynomial (Fin 1) ℚ).totalDegree = 2 := by
    rw [totalDegree_add_eq_left_of_totalDegree_lt] <;> simp [totalDegree_X_pow, totalDegree_X]
  simp only [leadingForm, hd, map_add,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X_pow (R := ℚ)
      (0 : Fin 1) 2)),
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X (R := ℚ)
      (0 : Fin 1)))]
  simp

/-- The chart `A₀ ↪ P₀` misses the hyperplane at infinity: it lands in `D₊(T₀)`.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem disjoint_range_projectiveCompletion (k : Type*) [CommRing k] (n : ℕ) :
    Disjoint (Set.range (projectiveCompletion k n)) (hyperplaneAtInfinity k n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hx
  have hx' : x ∈ projectiveCompletion k n ⁻¹ᵁ Proj.basicOpen _ (X 0) := by
    rw [projectiveCompletion, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X (R := k) (0 : Fin (n + 1))))]
    simp
  exact (Proj.mem_basicOpen _ _ _).1 hx'
    ((ProjectiveSpectrum.mem_zeroLocus _ _ _).1 hx (Set.mem_singleton _))

/-- The chart pulls `D₊(T_{i+1})` back to `D(xᵢ)`: it is `Tᵢ₊₁ ↦ xᵢ` (and not, say, `xᵢ + 1`).
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem projectiveCompletion_preimage_basicOpen_succ (k : Type*) [CommRing k] (n : ℕ)
    (i : Fin n) :
    projectiveCompletion k n ⁻¹ᵁ Proj.basicOpen _ (X i.succ) =
      (Spec (.of (MvPolynomial (Fin n) k))).basicOpen ((Scheme.ΓSpecIso _).inv.hom (X i)) := by
  rw [projectiveCompletion, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
    ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X (R := k) i.succ))]
  simp
  rfl

/-- A point of `P₀` lies at infinity iff `T₀` lies in its homogeneous prime.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem mem_hyperplaneAtInfinity_iff (k : Type*) [CommRing k] (n : ℕ)
    (x : Proj (homogeneousSubmodule (Fin (n + 1)) k)) :
    x ∈ hyperplaneAtInfinity k n ↔ (X 0 : MvPolynomial (Fin (n + 1)) k) ∈ x.asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus _ _ _).trans Set.singleton_subset_iff

/-- Over a nonzero ring (for instance a field) the hyperplane at infinity is not all of `P₀`.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem hyperplaneAtInfinity_ne_univ (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) :
    hyperplaneAtInfinity k n ≠ Set.univ := by
  intro h
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (MvPolynomial (Fin n) k)) := inferInstance
  exact Set.disjoint_left.1 (disjoint_range_projectiveCompletion k n) ⟨x, rfl⟩
    (h ▸ Set.mem_univ _)

/-- The leading form of `Q = 0` is `0`.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem leadingForm_zero (k : Type*) [CommRing k] (n : ℕ) :
    (0 : MvPolynomial (Fin n) k).leadingForm = 0 := by
  simp [leadingForm]

/-- `T₀` does not occur in the leading form.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem zero_notMem_vars_leadingForm (k : Type*) [CommRing k] {n : ℕ}
    (Q : MvPolynomial (Fin n) k) : (0 : Fin (n + 1)) ∉ Q.leadingForm.vars := by
  classical
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Fin.succ_ne_zero i hi

/-- For `Q = 0` the hypersurface at infinity is the whole hyperplane at infinity.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem hypersurfaceAtInfinity_zero (k : Type*) [CommRing k] (n : ℕ) :
    hypersurfaceAtInfinity k n 0 = hyperplaneAtInfinity k n := by
  rw [hypersurfaceAtInfinity, hyperplaneAtInfinity, leadingForm_zero, Set.insert_eq,
    ProjectiveSpectrum.zeroLocus_union, ProjectiveSpectrum.zeroLocus_singleton_zero,
    Set.inter_univ]

/-- For `Q = 1` (over a nonzero ring) the hypersurface at infinity is empty.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem hypersurfaceAtInfinity_one (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) :
    hypersurfaceAtInfinity k n 1 = ∅ := by
  have h1 : (1 : MvPolynomial (Fin n) k).leadingForm = 1 := by
    simp [leadingForm, homogeneousComponent_zero]
  ext x
  simp only [hypersurfaceAtInfinity, h1, Set.mem_empty_iff_false, iff_false]
  intro h
  exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    ((ProjectiveSpectrum.mem_zeroLocus _ _ _).1 h (Set.mem_insert_of_mem _ rfl)))

/-- For `X₀ = ∅` the normalisation `Y₀` is empty.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem isEmpty_normalizationInCompletion (k : Type u) [CommRing k] (n : ℕ) {X₀ : Scheme.{u}}
    [IsEmpty X₀] (π : X₀ ⟶ Spec (.of (MvPolynomial (Fin n) k)))
    [QuasiCompact (π ≫ projectiveCompletion k n)] [QuasiSeparated (π ≫ projectiveCompletion k n)] :
    IsEmpty (normalizationInCompletion k n π) := by
  rw [← not_nonempty_iff,
    ← (IsDominant.denseRange (f := (π ≫ projectiveCompletion k n).toNormalization)).nonempty_iff]
  exact not_nonempty_iff.2 ‹_›

/-- `X₀ → Y₀ → P₀` is `X₀ → A₀ ↪ P₀`: the diagram of (8.6) commutes.
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
theorem toNormalization_comp_fromNormalization_normalizationInCompletion (k : Type u) [CommRing k]
    (n : ℕ) {X₀ : Scheme.{u}} (π : X₀ ⟶ Spec (.of (MvPolynomial (Fin n) k)))
    [QuasiCompact (π ≫ projectiveCompletion k n)] [QuasiSeparated (π ≫ projectiveCompletion k n)] :
    ((π ≫ projectiveCompletion k n).toNormalization : X₀ ⟶ normalizationInCompletion k n π) ≫
      ((π ≫ projectiveCompletion k n).fromNormalization :
        normalizationInCompletion k n π ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) =
      π ≫ projectiveCompletion k n :=
  (π ≫ projectiveCompletion k n).toNormalization_fromNormalization

end AlgebraicGeometry

namespace Ideal

/-- For `Z = X` (`I = 0`) the deformation algebra is `R[t]`: it does not contain `t⁻¹`.
Catalogue: nt-con-deformation-to-the-normal-cone. -/
theorem T_neg_one_not_mem_deformationToNormalCone_bot :
    (T (-1) : ℤ[T;T⁻¹]) ∉ (⊥ : Ideal ℤ).deformationToNormalCone := by
  intro h
  have hle : (⊥ : Ideal ℤ).deformationToNormalCone ≤
      (Polynomial.toLaurentAlg : Polynomial ℤ →ₐ[ℤ] ℤ[T;T⁻¹]).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨Polynomial.X, by simp [Polynomial.toLaurent_X]⟩
    · show LaurentPolynomial.C a * T (-1) ∈ _
      rw [Ideal.mem_bot.1 ha, map_zero, zero_mul]
      exact Subalgebra.zero_mem _
  obtain ⟨q, hq⟩ := hle h
  have hq' : Polynomial.toLaurent q = T (-1) := hq
  have h1 : Polynomial.toLaurent (Polynomial.X * q) = Polynomial.toLaurent 1 := by
    rw [map_mul, hq', Polynomial.toLaurent_X, ← T_add, map_one]
    simp
  rw [Polynomial.toLaurent_inj] at h1
  exact Polynomial.not_isUnit_X ⟨⟨Polynomial.X, q, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

/-- For `Z = ∅` (`I = R`) the deformation algebra contains `t⁻¹` (it is `R[t, t⁻¹]`).
Catalogue: nt-con-deformation-to-the-normal-cone. -/
theorem T_neg_one_mem_deformationToNormalCone_top :
    (T (-1) : ℤ[T;T⁻¹]) ∈ (⊤ : Ideal ℤ).deformationToNormalCone :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨1, Submodule.mem_top, by simp⟩)

end Ideal

namespace LinearMap.BilinForm

/-- The standard symplectic form `ψ(x, y) = x₀y₁ - x₁y₀` on `ℚ²`. -/
private abbrev stdSymp : BilinForm ℚ (Fin 2 → ℚ) := Matrix.toBilin' !![0, 1; -1, 0]

/-- The standard symplectic form on `ℚ²` is reflexive (it is alternating). -/
private theorem stdSymp_isRefl : stdSymp.IsRefl := by
  intro x y h
  simp [Matrix.toBilin'_apply, Fin.sum_univ_two] at h ⊢
  linear_combination -h

/-- For the isotropic line `E = ⟨e₀⟩` of the symplectic plane, `E ∩ E^⊥ = E`.
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
theorem orthogonalInter_span_single :
    stdSymp.orthogonalInter (ℚ ∙ Pi.single 0 1) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  simp only [orthogonalInter, Submodule.mem_comap, Submodule.subtype_apply, mem_orthogonal_iff]
  intro m hm
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  simp [Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- For the (nondegenerate) symplectic plane itself, `V ∩ V^⊥ = 0`.
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
theorem orthogonalInter_top_stdSymp : stdSymp.orthogonalInter ⊤ = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, hx⟩ hmem
  simp only [orthogonalInter, Submodule.mem_comap, Submodule.subtype_apply,
    mem_orthogonal_iff] at hmem
  have h0 := hmem (Pi.single 0 1) Submodule.mem_top
  have h1 := hmem (Pi.single 1 1) Submodule.mem_top
  simp [Matrix.toBilin'_apply, Fin.sum_univ_two] at h0 h1
  rw [Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero]
  ext i
  fin_cases i <;> simp [h0, h1]

/-- On `V/(V ∩ V^⊥)` for the symplectic plane, the induced pairing has `ψ(ē₀, ē₁) = 1`
(not `-1`: the order of the arguments is kept).
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
theorem orthogonalInterQuotientForm_single :
    stdSymp.orthogonalInterQuotientForm stdSymp_isRefl ⊤
      (Submodule.Quotient.mk ⟨Pi.single 0 1, trivial⟩)
      (Submodule.Quotient.mk ⟨Pi.single 1 1, trivial⟩) = 1 := by
  simp [orthogonalInterQuotientForm, LinearMap.BilinForm.restrict,
    LinearMap.domRestrict₁₂_apply, stdSymp]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The induced pairing is `ψ` on representatives. -/
private theorem orthogonalInterQuotientForm_mk (ψ : BilinForm K V) (hψ : ψ.IsRefl)
    (E : Submodule K V) (x y : E) :
    ψ.orthogonalInterQuotientForm hψ E (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      ψ x y :=
  rfl

/-- The pairing induced on `E/(E ∩ E^⊥)` is nondegenerate (the perfect duality of (6.1) for `E`
finite-dimensional).
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
theorem orthogonalInterQuotientForm_nondegenerate (ψ : BilinForm K V) (hψ : ψ.IsRefl)
    (E : Submodule K V) : (ψ.orthogonalInterQuotientForm hψ E).Nondegenerate := by
  constructor
  · intro m hm
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [Submodule.Quotient.mk_eq_zero]
    intro y hy
    apply hψ
    simpa [orthogonalInterQuotientForm_mk] using hm (Submodule.Quotient.mk ⟨y, hy⟩)
  · intro m hm
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [Submodule.Quotient.mk_eq_zero]
    intro y hy
    simpa [orthogonalInterQuotientForm_mk] using hm (Submodule.Quotient.mk ⟨y, hy⟩)

/-- For `E = 0` the quotient `E/(E ∩ E^⊥)` is zero.
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
theorem subsingleton_quotient_orthogonalInter_bot (ψ : BilinForm K V) :
    Subsingleton ((⊥ : Submodule K V) ⧸ ψ.orthogonalInter ⊥) :=
  (Submodule.Quotient.mk_surjective _).subsingleton

end LinearMap.BilinForm

/-- `π₁(U₀, ū)` acts on `E/(E ∩ E^⊥)` through its action on representatives.
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
theorem Representation.vanishingQuotient_mk {K G V : Type*} [Field K] [Group G] [AddCommGroup V]
    [Module K V] {ρ : Representation K G V} (E : Subrepresentation ρ) (ψ : BilinForm K V)
    (χ : G →* Kˣ) (hψ : ∀ g x y, ψ (ρ g x) (ρ g y) = χ g * ψ x y) (g : G) (x : E.toSubmodule) :
    Representation.vanishingQuotient E ψ χ hψ g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ρ g x, E.apply_mem_toSubmodule g x.2⟩ :=
  rfl

/-- `π₁(U₀, ū)` acts on `E/(E ∩ E^⊥)` by similitudes of multiplier `χ` of the induced pairing.
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
theorem Representation.vanishingQuotient_similitude {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] {ρ : Representation K G V} (E : Subrepresentation ρ)
    (ψ : BilinForm K V) (hψ' : ψ.IsRefl) (χ : G →* Kˣ)
    (hψ : ∀ g x y, ψ (ρ g x) (ρ g y) = χ g * ψ x y) (g : G) (a b) :
    ψ.orthogonalInterQuotientForm hψ' E.toSubmodule
        (Representation.vanishingQuotient E ψ χ hψ g a)
        (Representation.vanishingQuotient E ψ χ hψ g b) =
      χ g * ψ.orthogonalInterQuotientForm hψ' E.toSubmodule a b := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact hψ g x y

namespace LinearMap.BilinForm

/-- The similitude `(1, ν)` of the zero form on `ℚ`. -/
private def zeroSim (ν : ℚˣ) : similitudeGroup (0 : BilinForm ℚ ℚ) :=
  ⟨(1, ν), fun u v => by simp⟩

/-- `2` as a unit of `ℚ`. -/
private abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- Over `Γ = ℤ` with `χ(n) = 2ⁿ`, `(1, g)` with `μ(g) = 2` lies in `H`.
Catalogue: nt-con-the-group-of-symplectic-similitudes-of-prescribed-multiplier. -/
theorem mem_prescribedMultiplierGroup_two :
    (Multiplicative.ofAdd (1 : ℤ), zeroSim two) ∈
      prescribedMultiplierGroup (0 : BilinForm ℚ ℚ) (zpowersHom ℚˣ two) := by
  show (zpowersHom ℚˣ two) (Multiplicative.ofAdd 1) = multiplier _ (zeroSim two)
  simp [multiplier, zeroSim]

/-- Over `Γ = ℤ` with `χ(n) = 2ⁿ`, `(1, g)` with `μ(g) = 1` is not in `H`.
Catalogue: nt-con-the-group-of-symplectic-similitudes-of-prescribed-multiplier. -/
theorem one_not_mem_prescribedMultiplierGroup_two :
    (Multiplicative.ofAdd (1 : ℤ), zeroSim 1) ∉
      prescribedMultiplierGroup (0 : BilinForm ℚ ℚ) (zpowersHom ℚˣ two) := by
  intro h
  have h' : (zpowersHom ℚˣ two) (Multiplicative.ofAdd 1) = multiplier _ (zeroSim 1) := h
  norm_num [multiplier, zeroSim, Units.ext_iff] at h'

/-- `diag(a, b) diag(c, d) = 1` on `ℚ²` when `ac = bd = 1`. -/
private theorem toLin'_diagonal_mul_eq_one {a b c d : ℚ} (h₁ : a * c = 1) (h₂ : b * d = 1) :
    Matrix.toLin' (Matrix.diagonal ![a, b]) * Matrix.toLin' (Matrix.diagonal ![c, d]) = 1 := by
  have h : (fun i => ![a, b] i * ![c, d] i) = 1 := by
    ext i
    fin_cases i <;> simp [h₁, h₂]
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.diagonal_mul_diagonal, h,
    Pi.one_def, Matrix.diagonal_one, Matrix.toLin'_one, Module.End.one_eq_id]

/-- `diag(1, 2)` on `ℚ²`, a similitude of multiplier `2` of the standard symplectic form. -/
private def diagSim : similitudeGroup stdSymp :=
  ⟨(⟨Matrix.toLin' (Matrix.diagonal ![1, 2]), Matrix.toLin' (Matrix.diagonal ![1, 1 / 2]),
      toLin'_diagonal_mul_eq_one (by norm_num) (by norm_num),
      toLin'_diagonal_mul_eq_one (by norm_num) (by norm_num)⟩, two),
    fun u v => by
      simp [Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal]
      ring⟩

/-- At the nondegenerate symplectic plane, with `χ(n) = 2ⁿ`, `(1, diag(1, 2)) ∈ H`
(`μ(diag(1, 2)) = 2`).
Catalogue: nt-con-the-group-of-symplectic-similitudes-of-prescribed-multiplier. -/
theorem mem_prescribedMultiplierGroup_diagSim :
    (Multiplicative.ofAdd (1 : ℤ), diagSim) ∈
      prescribedMultiplierGroup stdSymp (zpowersHom ℚˣ two) := by
  show (zpowersHom ℚˣ two) (Multiplicative.ofAdd 1) = multiplier _ diagSim
  simp [multiplier, diagSim]

/-- `ρ₁` followed by the inclusion `H ⊆ Γ × GSp(ψ)` is `(p, ρ)`.
Catalogue: nt-con-the-group-of-symplectic-similitudes-of-prescribed-multiplier. -/
theorem subtype_comp_prescribedMultiplierLift {R M Γ π : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Group Γ] [Group π] (ψ : BilinForm R M) (χ : Γ →* Rˣ) (p : π →* Γ)
    (ρ : π →* similitudeGroup ψ) (h : ∀ x, multiplier ψ (ρ x) = χ (p x)) :
    (prescribedMultiplierGroup ψ χ).subtype.comp (prescribedMultiplierLift ψ χ p ρ h) =
      p.prod ρ :=
  rfl

/-- For the symplectic plane, `χ(n) = 2ⁿ` and `ρ(n) = diag(1, 2)ⁿ` on `π = Γ = ℤ`, the lift exists
(`μ ∘ ρ = χ`) and sends the generator to `(1, diag(1, 2))`.
Catalogue: nt-con-the-group-of-symplectic-similitudes-of-prescribed-multiplier. -/
theorem prescribedMultiplierLift_diagSim :
    (prescribedMultiplierLift stdSymp (zpowersHom ℚˣ two) (MonoidHom.id _)
        (zpowersHom _ diagSim) (fun x => by
          rw [zpowersHom_apply, map_zpow, zpowersHom_apply]
          rfl)
        (Multiplicative.ofAdd 1) : Multiplicative ℤ × similitudeGroup stdSymp) =
      (Multiplicative.ofAdd 1, diagSim) :=
  Prod.ext rfl (zpow_one diagSim)

end LinearMap.BilinForm
