/-
Filtered equivalences of homology, and cancellation of matched generators for the filtration
by degree.
-/
import Canon.Lemmas.Filtration.Basic
import Canon.Lemmas.Homology.MatrixCancellation

/-!
# Filtered equivalences of homology

Two filtered differential modules `(M, d, F)` and `(M', d', F')` are related by
`FilteredComplex.FilteredEquiv` when there is a linear equivalence between their homologies
`ker d / im d` and `ker d' / im d'` which carries each term of the filtration induced by `F` onto
the corresponding term of the filtration induced by `F'`.  Such an equivalence preserves the
gradings of homology classes, hence the set of gradings of nonzero classes, its least and its
greatest element.

The relation is reflexive, symmetric and transitive, and it holds as soon as there are chain maps
in the two directions that respect the filtrations and are inverse to each other up to
boundaries.  The homotopies are not asked to respect the filtrations.

## Cancellation and the degree filtration

Let `A` be a square matrix with `A * A = 0` on a finite type `G` of generators, and let `q` be an
integer degree on `G` such that `A` does not lower degrees: the differential `x ↦ x ᵥ* A` then
respects the filtration of `G → R` by degree.  This file shows that the two standard ways of
simplifying such a differential keep the filtered homology, in the sense of
`FilteredComplex.FilteredEquiv`:

* `FilteredComplex.filteredEquiv_reindex`: renaming the generators and rescaling them by units;
* `FilteredComplex.filteredEquiv_redMatrix`, `FilteredComplex.filteredEquiv_matching`: cancelling
  a family `U` of generators against a family `V` along an invertible block of `A`, when the
  inverse block does not lower degrees either; in particular along a matching of generators of
  equal degrees.

Consequently the least and the greatest grading of a nonzero homology class are unchanged.
-/

namespace FilteredComplex

variable {R M M' M'' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The filtered differential modules `(M, d, F)` and `(M', d', F')` have the same filtered
homology: some linear equivalence from `ker d / im d` to `ker d' / im d'` carries the classes
with a representative in `F n` exactly onto the classes with a representative in `F' n`, for
every `n`. -/
def FilteredEquiv (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (d' : M' →ₗ[R] M')
    (F' : ℤ → Submodule R M') : Prop :=
  ∃ Φ : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')),
    ∀ n x, x ∈ inducedFiltration d F n ↔ Φ x ∈ inducedFiltration d' F' n

variable {d : M →ₗ[R] M} {F : ℤ → Submodule R M} {d' : M' →ₗ[R] M'} {F' : ℤ → Submodule R M'}
  {d'' : M'' →ₗ[R] M''} {F'' : ℤ → Submodule R M''}

/-- Every filtered differential module has the same filtered homology as itself. -/
theorem FilteredEquiv.refl (d : M →ₗ[R] M) (F : ℤ → Submodule R M) : FilteredEquiv d F d F :=
  ⟨LinearEquiv.refl R _, fun _ _ => Iff.rfl⟩

/-- Having the same filtered homology is a symmetric relation. -/
theorem FilteredEquiv.symm (h : FilteredEquiv d F d' F') : FilteredEquiv d' F' d F := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ.symm, fun n x => ?_⟩
  rw [hΦ n (Φ.symm x), LinearEquiv.apply_symm_apply]

/-- Having the same filtered homology is a transitive relation. -/
theorem FilteredEquiv.trans (h : FilteredEquiv d F d' F') (h' : FilteredEquiv d' F' d'' F'') :
    FilteredEquiv d F d'' F'' := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨Ψ, hΨ⟩ := h'
  exact ⟨Φ.trans Ψ, fun n x => (hΦ n x).trans (hΨ n (Φ x))⟩

/-- Filtered differential modules with the same filtered homology have the same gradings of
nonzero homology classes. -/
theorem FilteredEquiv.gradings_eq (h : FilteredEquiv d F d' F') :
    {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d F) x i} =
      {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d' F') x i} := by
  obtain ⟨Φ, hΦ⟩ := h
  ext i
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨Φ x, fun h0 => hx (Φ.map_eq_zero_iff.1 h0), (hΦ i x).1 h1,
      fun h3 => h2 ((hΦ (i + 1) x).2 h3)⟩
  · rintro ⟨y, hy, h1, h2⟩
    refine ⟨Φ.symm y, fun h0 => hy (Φ.symm.map_eq_zero_iff.1 h0), ?_, fun h3 => h2 ?_⟩
    · rw [hΦ i, LinearEquiv.apply_symm_apply]
      exact h1
    · rw [hΦ (i + 1), LinearEquiv.apply_symm_apply] at h3
      exact h3

/-- Filtered differential modules with the same filtered homology have the same least grading of
a nonzero homology class. -/
theorem FilteredEquiv.isLeast_iff (h : FilteredEquiv d F d' F') (m : ℤ) :
    IsLeast {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d F) x i} m ↔
      IsLeast {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d' F') x i} m := by
  rw [h.gradings_eq]

/-- Filtered differential modules with the same filtered homology have the same greatest grading
of a nonzero homology class. -/
theorem FilteredEquiv.isGreatest_iff (h : FilteredEquiv d F d' F') (m : ℤ) :
    IsGreatest {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d F) x i} m ↔
      IsGreatest {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d' F') x i} m := by
  rw [h.gradings_eq]

/-- Two chain maps `f` and `g` in opposite directions which respect the filtrations and are
inverse to each other up to boundaries on cycles give the two differential modules the same
filtered homology. -/
theorem filteredEquiv_of_chainMaps (f : M →ₗ[R] M') (g : M' →ₗ[R] M)
    (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d' = d ∘ₗ g)
    (hgf : ∀ z, d z = 0 → ∃ y, g (f z) - z = d y)
    (hfg : ∀ z, d' z = 0 → ∃ y, f (g z) - z = d' y)
    (hF : ∀ n, ∀ x ∈ F n, f x ∈ F' n) (hF' : ∀ n, ∀ x ∈ F' n, g x ∈ F n) :
    FilteredEquiv d F d' F' := by
  have h1 : homologyMap d' d g hg ∘ₗ homologyMap d d' f hf = LinearMap.id := by
    ext ⟨z, hz⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
    rw [homologyMap_mk, homologyMap_mk, Submodule.Quotient.eq]
    obtain ⟨y, hy⟩ := hgf z (LinearMap.mem_ker.1 hz)
    exact ⟨y, hy.symm⟩
  have h2 : homologyMap d d' f hf ∘ₗ homologyMap d' d g hg = LinearMap.id := by
    ext ⟨z, hz⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
    rw [homologyMap_mk, homologyMap_mk, Submodule.Quotient.eq]
    obtain ⟨y, hy⟩ := hfg z (LinearMap.mem_ker.1 hz)
    exact ⟨y, hy.symm⟩
  refine ⟨LinearEquiv.ofLinearMap (homologyMap d d' f hf) (homologyMap d' d g hg) h2 h1,
    fun n x => ⟨fun hx => homologyMap_mem_inducedFiltration hf (hF n) hx, fun hx => ?_⟩⟩
  have h3 := homologyMap_mem_inducedFiltration hg (hF' n) hx
  have h4 : homologyMap d' d g hg (homologyMap d d' f hf x) = x :=
    LinearMap.congr_fun h1 x
  simpa [h4] using h3

/-- Two chain maps `f` and `g` in opposite directions which respect the filtrations and whose
composites are homotopic to the identities give the two differential modules the same filtered
homology. -/
theorem filteredEquiv_of_homotopy (f : M →ₗ[R] M') (g : M' →ₗ[R] M)
    (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d' = d ∘ₗ g) (h : M →ₗ[R] M) (h' : M' →ₗ[R] M')
    (hgf : g ∘ₗ f = LinearMap.id - d ∘ₗ h - h ∘ₗ d)
    (hfg : f ∘ₗ g = LinearMap.id - d' ∘ₗ h' - h' ∘ₗ d')
    (hF : ∀ n, ∀ x ∈ F n, f x ∈ F' n) (hF' : ∀ n, ∀ x ∈ F' n, g x ∈ F n) :
    FilteredEquiv d F d' F' := by
  refine filteredEquiv_of_chainMaps f g hf hg (fun z hz => ⟨-h z, ?_⟩) (fun z hz => ⟨-h' z, ?_⟩)
    hF hF'
  · have h1 := LinearMap.congr_fun hgf z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hz, map_zero,
      sub_zero] at h1
    rw [h1, map_neg, sub_sub_cancel_left]
  · have h1 := LinearMap.congr_fun hfg z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hz, map_zero,
      sub_zero] at h1
    rw [h1, map_neg, sub_sub_cancel_left]

/-- A linear equivalence that commutes with the differentials and carries each term of one
filtration onto the corresponding term of the other gives the two differential modules the same
filtered homology. -/
theorem filteredEquiv_of_linearEquiv (e : M ≃ₗ[R] M') (he : ∀ x, e (d x) = d' (e x))
    (hF : ∀ n x, x ∈ F n ↔ e x ∈ F' n) : FilteredEquiv d F d' F' := by
  refine filteredEquiv_of_chainMaps e.toLinearMap e.symm.toLinearMap
    (LinearMap.ext fun x => he x) (LinearMap.ext fun x => ?_) (fun z _ => ⟨0, by simp⟩)
    (fun z _ => ⟨0, by simp⟩) (fun n x hx => (hF n x).1 hx) (fun n x hx => ?_)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · simp only [LinearEquiv.coe_coe]
    rw [hF n, LinearEquiv.apply_symm_apply]
    exact hx

end FilteredComplex

open Matrix

namespace FilteredComplex

variable {R : Type*} [Ring R]

section Shift

variable {M ι : Type*} [AddCommGroup M] [Module R M]

/-- Adding a constant to the degree of every basis vector shifts the index of the degree
filtration. -/
theorem degreeFiltration_add_const (b : Module.Basis ι R M) (q : ι → ℤ) (k n : ℤ) :
    degreeFiltration b (fun i => q i + k) n = degreeFiltration b q (n - k) := by
  ext x
  rw [mem_degreeFiltration_iff, mem_degreeFiltration_iff]
  refine forall₂_congr fun i _ => ?_
  constructor <;> intro h <;> omega

/-- Shifting the index of a filtration by `k` shifts the grading of every homology class by
`k`. -/
theorem hasGrading_inducedFiltration_shift (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (k : ℤ)
    (x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) (i : ℤ) :
    HasGrading (inducedFiltration d fun n => F (n - k)) x i ↔
      HasGrading (inducedFiltration d F) x (i - k) := by
  have h : i + 1 - k = i - k + 1 := add_sub_right_comm _ _ _
  simp only [HasGrading, inducedFiltration, h]

/-- Shifting the index of a filtration by `k` translates the set of gradings of nonzero homology
classes by `k`. -/
theorem gradings_shift (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (k : ℤ) :
    {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d fun n => F (n - k)) x i} =
      (fun i => i + k) '' {i | ∃ x, x ≠ 0 ∧ HasGrading (inducedFiltration d F) x i} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_image, hasGrading_inducedFiltration_shift]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨i - k, ⟨x, hx, h⟩, sub_add_cancel _ _⟩
  · rintro ⟨j, ⟨x, hx, h⟩, rfl⟩
    exact ⟨x, hx, by simpa using h⟩

end Shift

section Reindex

variable {G G' : Type*} [Fintype G] [Fintype G']

/-- Renaming the generators of a based differential module by a bijection `β` and rescaling
them by units `u` keeps the filtered homology: if `u x * A (β x) (β y) = B x y * u y` for all
generators `x`, `y`, then the differentials `x ↦ x ᵥ* A` and `x ↦ x ᵥ* B` have the same filtered
homology for the degree `q` and its pullback along `β`. -/
theorem filteredEquiv_reindex (A : Matrix G G R) (B : Matrix G' G' R) (β : G' ≃ G)
    (u : G' → Rˣ) (h : ∀ x y, (u x : R) * A (β x) (β y) = B x y * (u y : R)) (q : G → ℤ) :
    FilteredEquiv A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q) B.vecMulLinear
      (degreeFiltration (Pi.basisFun R G') fun x => q (β x)) := by
  have h' : ∀ x y, A (β x) (β y) * ((u y)⁻¹ : Rˣ) = ((u x)⁻¹ : Rˣ) * B x y := by
    intro x y
    have h1 := h x y
    calc A (β x) (β y) * ((u y)⁻¹ : Rˣ)
        = ((u x)⁻¹ : Rˣ) * ((u x : R) * A (β x) (β y)) * ((u y)⁻¹ : Rˣ) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u x)⁻¹ : Rˣ) * B x y := by
          rw [h1, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  let e : (G → R) ≃ₗ[R] (G' → R) :=
    { toFun := fun x y => x (β y) * ((u y)⁻¹ : Rˣ)
      invFun := fun z g => z (β.symm g) * (u (β.symm g) : R)
      map_add' := fun x y => by
        funext g
        simp [add_mul]
      map_smul' := fun r x => by
        funext g
        simp [mul_assoc]
      left_inv := fun x => by
        funext g
        simp [mul_assoc]
      right_inv := fun z => by
        funext g
        simp [mul_assoc] }
  have he : ∀ x y, e x y = x (β y) * ((u y)⁻¹ : Rˣ) := fun _ _ => rfl
  refine filteredEquiv_of_linearEquiv e (fun x => ?_) (fun n x => ?_)
  · funext y
    rw [he]
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    rw [Finset.sum_mul, ← Equiv.sum_comp β]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [he, mul_assoc, h', mul_assoc]
  · rw [mem_degreeFiltration_basisFun_iff, mem_degreeFiltration_basisFun_iff]
    constructor
    · intro hx y hy
      refine hx (β y) fun h0 => hy ?_
      rw [he, h0, zero_mul]
    · intro hx g hg
      have := hx (β.symm g) (by
        rw [he, Equiv.apply_symm_apply]
        intro h0
        apply hg
        have h1 := congrArg (fun t => t * (u (β.symm g) : R)) h0
        simpa [mul_assoc] using h1)
      simpa using this

end Reindex

section Cancel

variable {G ιU ιV ιW : Type*} [Fintype G] [Fintype ιU] [Fintype ιV] [Fintype ιW]
  [DecidableEq ιU] [DecidableEq ιV]

/-- **Cancellation respects the degree filtration.**  Let `A` be a square matrix with `A * A = 0`
on generators divided into three families `U`, `V`, `W`, such that the block of `A` from `U` to
`V` has an inverse `ψ`, and let `q` be a degree on the generators such that neither `A` nor `ψ`
lowers degrees.  Then the differential `x ↦ x ᵥ* A` and the reduced differential on `W` have the
same filtered homology for the degree filtrations. -/
theorem filteredEquiv_redMatrix (A : Matrix G G R) (hA : A * A = 0) (e : ιU ⊕ ιV ⊕ ιW ≃ G)
    (ψ : Matrix ιV ιU R)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1)
    (q : G → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hψ : ∀ v u, ψ v u ≠ 0 → q (e (Sum.inr (Sum.inl v))) ≤ q (e (Sum.inl u))) :
    FilteredEquiv A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q)
      (Cancellation.redMatrix A e ψ).vecMulLinear
      (degreeFiltration (Pi.basisFun R ιW) fun w => q (e (Sum.inr (Sum.inr w)))) := by
  classical
  set S := Cancellation.splitEquiv (R := R) e with hS
  set φ := Cancellation.vecMulEquiv (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl)) ψ h₁ h₂
    with hφ
  set k := (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear with hk
  set l := (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear with hl
  set Dblk : ((ιU → R) × (ιV → R) × (ιW → R)) →ₗ[R] ((ιU → R) × (ιV → R) × (ιW → R)) :=
    Cancellation.block
      (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).vecMulLinear
      (A.submatrix (e ∘ Sum.inr ∘ Sum.inl) (e ∘ Sum.inl)).vecMulLinear
      (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inl)).vecMulLinear
      φ.toLinearMap
      (A.submatrix (e ∘ Sum.inr ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear
      k l
      (A.submatrix (e ∘ Sum.inr ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear
      (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear with hDblk
  have hsplit : ∀ y, S (S.symm y ᵥ* A) = Dblk y := Cancellation.splitEquiv_vecMul e A
  have hD : Dblk ∘ₗ Dblk = 0 := Cancellation.block_vecMul_comp A hA e Dblk hsplit
  have hSd : ∀ x : G → R, S (x ᵥ* A) = Dblk (S x) := fun x => by
    have h := hsplit (S x)
    rwa [LinearEquiv.symm_apply_apply] at h
  have hSd' : ∀ y, S.symm (Dblk y) = S.symm y ᵥ* A := fun y => by
    rw [← hsplit y, LinearEquiv.symm_apply_apply]
  have hred : Cancellation.redDiff φ k l
      (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear =
      (Cancellation.redMatrix A e ψ).vecMulLinear := Cancellation.redDiff_vecMul A e ψ h₁ h₂
  rw [← hred]
  refine filteredEquiv_of_homotopy (Cancellation.proj φ l ∘ₗ S.toLinearMap)
    (S.symm.toLinearMap ∘ₗ Cancellation.incl φ k) ?_ ?_
    (S.symm.toLinearMap ∘ₗ Cancellation.htpy (W := ιW → R) φ ∘ₗ S.toLinearMap) 0 ?_ ?_ ?_ ?_
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (Cancellation.proj_comp_block hD) (S x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply] at h ⊢
    rw [hSd]
    exact h
  · refine LinearMap.ext fun y => ?_
    have h := LinearMap.congr_fun (Cancellation.block_comp_incl hD) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply] at h ⊢
    rw [← hSd', ← h]
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (Cancellation.incl_comp_proj hD) (S x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply,
      LinearMap.sub_apply, LinearMap.id_apply] at h ⊢
    rw [h, map_sub, map_sub, LinearEquiv.symm_apply_apply, hSd', hSd]
  · have h := Cancellation.proj_comp_incl φ k l
    refine LinearMap.ext fun y => ?_
    have h' := LinearMap.congr_fun h y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.id_apply, LinearMap.sub_apply, LinearMap.zero_apply, map_zero, sub_zero] at h' ⊢
    exact h'
  · intro n x hx
    rw [mem_degreeFiltration_basisFun_iff] at hx ⊢
    intro w hw
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Cancellation.proj_apply,
      hS, Cancellation.splitEquiv_apply, hφ, Cancellation.vecMulEquiv_symm_apply, hl,
      Matrix.vecMulLinear_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_add] at hw
    by_cases hxw : x (e (Sum.inr (Sum.inr w))) = 0
    · rw [hxw, add_zero, neg_ne_zero] at hw
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply] at hw
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have hu1 : (∑ v, x (e (Sum.inr (Sum.inl v))) * ψ v u) ≠ 0 := left_ne_zero_of_mul hu
      have hu2 : A (e (Sum.inl u)) (e (Sum.inr (Sum.inr w))) ≠ 0 := right_ne_zero_of_mul hu
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu1
      exact (hx _ (left_ne_zero_of_mul hv)).trans
        ((hψ v u (right_ne_zero_of_mul hv)).trans (hq _ _ hu2))
    · exact hx _ hxw
  · intro n y hy
    rw [mem_degreeFiltration_basisFun_iff] at hy ⊢
    intro g hg
    obtain ⟨t, rfl⟩ := e.surjective g
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Cancellation.incl_apply, hS,
      Cancellation.splitEquiv_symm_apply, Equiv.symm_apply_apply] at hg
    rcases t with u | v | w
    · simp only [Sum.elim_inl, Pi.neg_apply, neg_ne_zero, hφ,
        Cancellation.vecMulEquiv_symm_apply, hk, Matrix.vecMulLinear_apply] at hg
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply] at hg
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      have hv1 : (∑ w, y w * A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl v)))) ≠ 0 :=
        left_ne_zero_of_mul hv
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv1
      exact (hy w (left_ne_zero_of_mul hw)).trans
        ((hq _ _ (right_ne_zero_of_mul hw)).trans (hψ v u (right_ne_zero_of_mul hv)))
    · simp at hg
    · simp only [Sum.elim_inr] at hg
      exact hy w hg

/-- **Cancellation along a matching respects the degree filtration.**  In the situation of
`Cancellation.matchingPieceHomologyEquiv`, let `q` be a degree on the generators which `A` does not
lower and which takes the same value on the two generators of every matched pair.  Then the
differential `x ↦ x ᵥ* A` and the differential `x ↦ x ᵥ* B` of the matrix `B` left on the
unmatched generators have the same filtered homology for the degree filtrations. -/
theorem filteredEquiv_matching {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix G G R)
    (hA : A * A = 0) (e : K ⊕ K ⊕ ιW ≃ G) (ε : K → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then (ε k : R) else 0)
    (B : Matrix ιW ιW R)
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (q : G → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hK : ∀ k, q (e (Sum.inl k)) = q (e (Sum.inr (Sum.inl k)))) :
    FilteredEquiv A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q) B.vecMulLinear
      (degreeFiltration (Pi.basisFun R ιW) fun w => q (e (Sum.inr (Sum.inr w)))) := by
  have hB' : Cancellation.redMatrix A e (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) = B := by
    ext w w'
    rw [Cancellation.redMatrix_apply, hB]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Matrix.diagonal_apply_ne _ hb]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [← hB']
  refine filteredEquiv_redMatrix A hA e _ ?_ ?_ q hq ?_
  · ext k k'
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, hε, Matrix.one_apply]
    by_cases h : k = k'
    · subst h
      simp
    · simp [h]
  · ext k k'
    rw [Matrix.diagonal_mul, Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, hε, Matrix.one_apply]
    by_cases h : k = k'
    · subst h
      simp
    · simp [h]
  · intro v u hvu
    by_cases h : v = u
    · subst h
      exact (hK v).ge
    · exact absurd (Matrix.diagonal_apply_ne _ h) hvu

end Cancel

end FilteredComplex
