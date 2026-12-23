/-
Filtered equivalences of homology that commute with a family of operators, and cancellation of
matched generators in the presence of symmetries of the generators.
-/
import Canon.Lemmas.Filtration.Cancellation

/-!
# Equivariant filtered equivalences of homology

Let `(M, d, F)` and `(M', d', F')` be filtered differential modules, each with a family of
endomorphisms `T i`, `T' i` that commute with the differential, indexed by the same type.  They
are related by `FilteredComplex.FilteredEquivOver` when some linear equivalence of their
homologies carries the induced filtration of the one onto that of the other, as in
`FilteredComplex.FilteredEquiv`, and intertwines the endomorphisms induced by `T i` and `T' i`
on homology.  The operators are not asked to respect the filtrations.

The relation is reflexive, symmetric and transitive.  It holds as soon as there are chain maps
in the two directions which respect the filtrations, are inverse to each other up to boundaries,
and one of which intertwines the operators.

## Symmetries of the generators

For a differential `x ↦ x ᵥ* A` on `G → R`, a permutation `σ` of the generators with
`A (σ g) (σ g') = A g g'` gives the operator `x ↦ x ∘ σ`, which commutes with the differential
(`FilteredComplex.funLeft_comp_vecMulLinear`).  The results of
`Canon.Lemmas.Filtration.Cancellation` hold equivariantly for such operators:

* `FilteredComplex.filteredEquivOver_reindex`: renaming the generators by a bijection that
  intertwines the permutations and rescaling them by units that the permutations preserve;
* `FilteredComplex.filteredEquivOver_redMatrix`, `FilteredComplex.filteredEquivOver_matching`:
  cancelling a family of generators against another, when the permutations preserve the three
  families;
* `FilteredComplex.filteredEquivOver_of_two_matchings`: two cancellations and a signed renaming.
-/

namespace FilteredComplex

variable {R M M' M'' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] {ι : Type*}

/-- The filtered differential modules `(M, d, F)` and `(M', d', F')`, with families of operators
`T` and `T'` indexed by the same type, have the same filtered homology compatibly with the
operators: the operators commute with the differentials, and some linear equivalence from
`ker d / im d` to `ker d' / im d'` carries the classes with a representative in `F n` exactly
onto the classes with a representative in `F' n`, for every `n`, and carries the endomorphism
induced by `T i` to the one induced by `T' i`, for every `i`. -/
def FilteredEquivOver (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (T : ι → M →ₗ[R] M)
    (d' : M' →ₗ[R] M') (F' : ℤ → Submodule R M') (T' : ι → M' →ₗ[R] M') : Prop :=
  ∃ (hT : ∀ i, T i ∘ₗ d = d ∘ₗ T i) (hT' : ∀ i, T' i ∘ₗ d' = d' ∘ₗ T' i)
    (Φ : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d'))),
    (∀ n x, x ∈ inducedFiltration d F n ↔ Φ x ∈ inducedFiltration d' F' n) ∧
      ∀ i x, Φ (homologyMap d d (T i) (hT i) x) = homologyMap d' d' (T' i) (hT' i) (Φ x)

variable {d : M →ₗ[R] M} {F : ℤ → Submodule R M} {T : ι → M →ₗ[R] M} {d' : M' →ₗ[R] M'}
  {F' : ℤ → Submodule R M'} {T' : ι → M' →ₗ[R] M'} {d'' : M'' →ₗ[R] M''}
  {F'' : ℤ → Submodule R M''} {T'' : ι → M'' →ₗ[R] M''}

/-- The operators of an equivariant filtered equivalence commute with the second
differential. -/
theorem FilteredEquivOver.comm_right (h : FilteredEquivOver d F T d' F' T') (i : ι) :
    T' i ∘ₗ d' = d' ∘ₗ T' i := by
  obtain ⟨-, hT', -⟩ := h
  exact hT' i

/-- An equivariant filtered equivalence, unpacked: a linear equivalence of the homologies that
respects the induced filtrations and intertwines the operators, whatever proofs that the
operators are chain maps are used. -/
theorem FilteredEquivOver.exists_linearEquiv (h : FilteredEquivOver d F T d' F' T') :
    ∃ Φ : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')),
      (∀ n x, x ∈ inducedFiltration d F n ↔ Φ x ∈ inducedFiltration d' F' n) ∧
        ∀ i (hi : T i ∘ₗ d = d ∘ₗ T i) (hi' : T' i ∘ₗ d' = d' ∘ₗ T' i) x,
          Φ (homologyMap d d (T i) hi x) = homologyMap d' d' (T' i) hi' (Φ x) := by
  obtain ⟨hT, hT', Φ, hΦ, hΦT⟩ := h
  exact ⟨Φ, hΦ, fun i _ _ x => hΦT i x⟩

/-- Every filtered differential module with operators commuting with the differential has the
same filtered homology as itself, compatibly with the operators. -/
theorem FilteredEquivOver.refl (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (T : ι → M →ₗ[R] M)
    (hT : ∀ i, T i ∘ₗ d = d ∘ₗ T i) : FilteredEquivOver d F T d F T :=
  ⟨hT, hT, LinearEquiv.refl R _, fun _ _ => Iff.rfl, fun _ _ => rfl⟩

/-- Having the same filtered homology compatibly with operators is a symmetric relation. -/
theorem FilteredEquivOver.symm (h : FilteredEquivOver d F T d' F' T') :
    FilteredEquivOver d' F' T' d F T := by
  obtain ⟨hT, hT', Φ, hΦ, hΦT⟩ := h
  refine ⟨hT', hT, Φ.symm, fun n x => ?_, fun i x => ?_⟩
  · rw [hΦ n (Φ.symm x), LinearEquiv.apply_symm_apply]
  · apply Φ.injective
    rw [LinearEquiv.apply_symm_apply, hΦT, LinearEquiv.apply_symm_apply]

/-- Having the same filtered homology compatibly with operators is a transitive relation. -/
theorem FilteredEquivOver.trans (h : FilteredEquivOver d F T d' F' T')
    (h' : FilteredEquivOver d' F' T' d'' F'' T'') : FilteredEquivOver d F T d'' F'' T'' := by
  obtain ⟨hT, hT', Φ, hΦ, hΦT⟩ := h
  obtain ⟨hT'₂, hT'', Ψ, hΨ, hΨT⟩ := h'
  refine ⟨hT, hT'', Φ.trans Ψ, fun n x => (hΦ n x).trans (hΨ n (Φ x)), fun i x => ?_⟩
  rw [LinearEquiv.trans_apply, hΦT]
  exact hΨT i (Φ x)

/-- An equivariant filtered equivalence is equivariant for every family of operators taken from
the given one. -/
theorem FilteredEquivOver.comap {κ : Type*} (h : FilteredEquivOver d F T d' F' T') (f : κ → ι) :
    FilteredEquivOver d F (fun k => T (f k)) d' F' (fun k => T' (f k)) := by
  obtain ⟨hT, hT', Φ, hΦ, hΦT⟩ := h
  exact ⟨fun k => hT (f k), fun k => hT' (f k), Φ, hΦ, fun k x => hΦT (f k) x⟩

/-- The operators of an equivariant filtered equivalence may be replaced by equal ones. -/
theorem FilteredEquivOver.congr {S : ι → M →ₗ[R] M} {S' : ι → M' →ₗ[R] M'}
    (h : FilteredEquivOver d F T d' F' T') (hS : ∀ i, S i = T i) (hS' : ∀ i, S' i = T' i) :
    FilteredEquivOver d F S d' F' S' := by
  obtain rfl : S = T := funext hS
  obtain rfl : S' = T' := funext hS'
  exact h

/-- Two chain maps `f` and `g` in opposite directions which respect the filtrations and are
inverse to each other up to boundaries on cycles give the two differential modules the same
filtered homology, compatibly with operators that `f` intertwines. -/
theorem filteredEquivOver_of_chainMaps (f : M →ₗ[R] M') (g : M' →ₗ[R] M)
    (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d' = d ∘ₗ g)
    (hgf : ∀ z, d z = 0 → ∃ y, g (f z) - z = d y)
    (hfg : ∀ z, d' z = 0 → ∃ y, f (g z) - z = d' y)
    (hF : ∀ n, ∀ x ∈ F n, f x ∈ F' n) (hF' : ∀ n, ∀ x ∈ F' n, g x ∈ F n)
    (hT : ∀ i, T i ∘ₗ d = d ∘ₗ T i) (hT' : ∀ i, T' i ∘ₗ d' = d' ∘ₗ T' i)
    (hfT : ∀ i, f ∘ₗ T i = T' i ∘ₗ f) :
    FilteredEquivOver d F T d' F' T' := by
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
  refine ⟨hT, hT', LinearEquiv.ofLinearMap (homologyMap d d' f hf) (homologyMap d' d g hg) h2 h1,
    fun n x => ⟨fun hx => homologyMap_mem_inducedFiltration hf (hF n) hx, fun hx => ?_⟩,
    fun i x => ?_⟩
  · have h3 := homologyMap_mem_inducedFiltration hg (hF' n) hx
    have h4 : homologyMap d' d g hg (homologyMap d d' f hf x) = x :=
      LinearMap.congr_fun h1 x
    simpa [h4] using h3
  · have e1 : (f ∘ₗ T i) ∘ₗ d = d' ∘ₗ (f ∘ₗ T i) := by
      rw [LinearMap.comp_assoc, hT i, ← LinearMap.comp_assoc, hf, LinearMap.comp_assoc]
    have e2 : (T' i ∘ₗ f) ∘ₗ d = d' ∘ₗ (T' i ∘ₗ f) := by
      rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hT' i, LinearMap.comp_assoc]
    show homologyMap d d' f hf (homologyMap d d (T i) (hT i) x) =
      homologyMap d' d' (T' i) (hT' i) (homologyMap d d' f hf x)
    rw [← homologyMap_comp_apply (hT i) hf e1, ← homologyMap_comp_apply hf (hT' i) e2]
    exact LinearMap.congr_fun (homologyMap_congr e1 e2 (hfT i)) x

/-- Two chain maps `f` and `g` in opposite directions which respect the filtrations and whose
composites are homotopic to the identities give the two differential modules the same filtered
homology, compatibly with operators that `f` intertwines. -/
theorem filteredEquivOver_of_homotopy (f : M →ₗ[R] M') (g : M' →ₗ[R] M)
    (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d' = d ∘ₗ g) (h : M →ₗ[R] M) (h' : M' →ₗ[R] M')
    (hgf : g ∘ₗ f = LinearMap.id - d ∘ₗ h - h ∘ₗ d)
    (hfg : f ∘ₗ g = LinearMap.id - d' ∘ₗ h' - h' ∘ₗ d')
    (hF : ∀ n, ∀ x ∈ F n, f x ∈ F' n) (hF' : ∀ n, ∀ x ∈ F' n, g x ∈ F n)
    (hT : ∀ i, T i ∘ₗ d = d ∘ₗ T i) (hT' : ∀ i, T' i ∘ₗ d' = d' ∘ₗ T' i)
    (hfT : ∀ i, f ∘ₗ T i = T' i ∘ₗ f) :
    FilteredEquivOver d F T d' F' T' := by
  refine filteredEquivOver_of_chainMaps f g hf hg (fun z hz => ⟨-h z, ?_⟩)
    (fun z hz => ⟨-h' z, ?_⟩) hF hF' hT hT' hfT
  · have h1 := LinearMap.congr_fun hgf z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hz, map_zero,
      sub_zero] at h1
    rw [h1, map_neg, sub_sub_cancel_left]
  · have h1 := LinearMap.congr_fun hfg z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hz, map_zero,
      sub_zero] at h1
    rw [h1, map_neg, sub_sub_cancel_left]

/-- A linear equivalence that commutes with the differentials, carries each term of one
filtration onto the corresponding term of the other and intertwines the operators gives the two
differential modules the same filtered homology, compatibly with the operators. -/
theorem filteredEquivOver_of_linearEquiv (e : M ≃ₗ[R] M') (he : ∀ x, e (d x) = d' (e x))
    (hF : ∀ n x, x ∈ F n ↔ e x ∈ F' n) (hT : ∀ i, T i ∘ₗ d = d ∘ₗ T i)
    (hT' : ∀ i, T' i ∘ₗ d' = d' ∘ₗ T' i) (heT : ∀ i x, e (T i x) = T' i (e x)) :
    FilteredEquivOver d F T d' F' T' := by
  refine filteredEquivOver_of_chainMaps e.toLinearMap e.symm.toLinearMap
    (LinearMap.ext fun x => he x) (LinearMap.ext fun x => ?_) (fun z _ => ⟨0, by simp⟩)
    (fun z _ => ⟨0, by simp⟩) (fun n x hx => (hF n x).1 hx) (fun n x hx => ?_) hT hT'
    (fun i => LinearMap.ext fun x => heT i x)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · simp only [LinearEquiv.coe_coe]
    rw [hF n, LinearEquiv.apply_symm_apply]
    exact hx

/-- If a surjective chain map intertwines an operator that commutes with the differential of its
source with an operator on its target, the latter commutes with the differential of the
target. -/
theorem comm_of_surjective_of_intertwines {f : M →ₗ[R] M'} (hf : f ∘ₗ d = d' ∘ₗ f)
    (hsurj : Function.Surjective f) {S : M →ₗ[R] M} {S' : M' →ₗ[R] M'} (hS : S ∘ₗ d = d ∘ₗ S)
    (hfS : f ∘ₗ S = S' ∘ₗ f) : S' ∘ₗ d' = d' ∘ₗ S' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hsurj y
  have h1 : ∀ z, f (d z) = d' (f z) := fun z => LinearMap.congr_fun hf z
  have h2 : ∀ z, S (d z) = d (S z) := fun z => LinearMap.congr_fun hS z
  have h3 : ∀ z, f (S z) = S' (f z) := fun z => LinearMap.congr_fun hfS z
  simp only [LinearMap.comp_apply]
  rw [← h1, ← h3, h2, h1, h3]

end FilteredComplex

open Matrix

namespace FilteredComplex

variable {R : Type*} [Ring R] {ι : Type*}

section Perm

variable {m n : Type*} [Fintype m]

/-- Multiplying a row vector by a matrix commutes with renaming the entries, for a matrix that
is unchanged when its rows and its columns are renamed. -/
theorem vecMul_comp_perm (B : Matrix m n R) (σm : Equiv.Perm m) (σn : Equiv.Perm n)
    (hB : ∀ a b, B (σm a) (σn b) = B a b) (x : m → R) :
    (x ∘ σm) ᵥ* B = (x ᵥ* B) ∘ σn := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply]
  rw [← Equiv.sum_comp σm fun a => x a * B a (σn b)]
  exact Finset.sum_congr rfl fun a _ => by rw [hB]

/-- For a square matrix `A` that is unchanged by a permutation `σ` of its index type, the
operator `x ↦ x ∘ σ` commutes with the differential `x ↦ x ᵥ* A`. -/
theorem funLeft_comp_vecMulLinear (A : Matrix m m R) (σ : Equiv.Perm m)
    (hA : ∀ g g', A (σ g) (σ g') = A g g') :
    LinearMap.funLeft R R σ ∘ₗ A.vecMulLinear = A.vecMulLinear ∘ₗ LinearMap.funLeft R R σ := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply]
  exact (vecMul_comp_perm A σ σ hA x).symm

/-- A square matrix whose differential `x ↦ x ᵥ* A` commutes with the operator `x ↦ x ∘ σ` is
unchanged by the permutation `σ`. -/
theorem apply_perm_of_funLeft_comp_vecMulLinear (A : Matrix m m R) (σ : Equiv.Perm m)
    (h : LinearMap.funLeft R R σ ∘ₗ A.vecMulLinear = A.vecMulLinear ∘ₗ LinearMap.funLeft R R σ)
    (g g' : m) : A (σ g) (σ g') = A g g' := by
  classical
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single (σ g) 1)) g'
  simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, LinearMap.funLeft_apply] at h1
  have h2 : LinearMap.funLeft R R σ (Pi.single (σ g) (1 : R)) = Pi.single g 1 := by
    funext a
    simp only [LinearMap.funLeft_apply, Pi.single_apply, σ.injective.eq_iff]
  rw [h2, Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h1
  exact h1

end Perm

section Reindex

variable {G G' : Type*} [Fintype G] [Fintype G']

/-- **Renaming generators, equivariantly.**  In the situation of
`FilteredComplex.filteredEquiv_reindex`, let `σ i` be permutations of the generators of the
first matrix which leave it unchanged, and `σ' i` permutations of the generators of the second
which the renaming `β` carries to the `σ i` and which preserve the units `u`.  Then the two
differentials have the same filtered homology compatibly with the operators `x ↦ x ∘ σ i` and
`x ↦ x ∘ σ' i`. -/
theorem filteredEquivOver_reindex (A : Matrix G G R) (B : Matrix G' G' R) (β : G' ≃ G)
    (u : G' → Rˣ) (h : ∀ x y, (u x : R) * A (β x) (β y) = B x y * (u y : R)) (q : G → ℤ)
    (σ : ι → Equiv.Perm G) (σ' : ι → Equiv.Perm G')
    (hA : ∀ i g g', A (σ i g) (σ i g') = A g g') (hβ : ∀ i x, β (σ' i x) = σ i (β x))
    (hu : ∀ i x, u (σ' i x) = u x) :
    FilteredEquivOver A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q)
      (fun i => LinearMap.funLeft R R (σ i)) B.vecMulLinear
      (degreeFiltration (Pi.basisFun R G') fun x => q (β x))
      (fun i => LinearMap.funLeft R R (σ' i)) := by
  have h' : ∀ x y, A (β x) (β y) * ((u y)⁻¹ : Rˣ) = ((u x)⁻¹ : Rˣ) * B x y := by
    intro x y
    have h1 := h x y
    calc A (β x) (β y) * ((u y)⁻¹ : Rˣ)
        = ((u x)⁻¹ : Rˣ) * ((u x : R) * A (β x) (β y)) * ((u y)⁻¹ : Rˣ) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u x)⁻¹ : Rˣ) * B x y := by
          rw [h1, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have hB : ∀ i x y, B (σ' i x) (σ' i y) = B x y := by
    intro i x y
    have h1 := h (σ' i x) (σ' i y)
    rw [hβ, hβ, hA, hu, hu, h x y] at h1
    exact ((u y).mul_left_inj).1 h1.symm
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
  refine filteredEquivOver_of_linearEquiv e (fun x => ?_) (fun n x => ?_)
    (fun i => funLeft_comp_vecMulLinear A (σ i) (hA i))
    (fun i => funLeft_comp_vecMulLinear B (σ' i) (hB i)) (fun i x => ?_)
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
  · funext y
    simp only [LinearMap.funLeft_apply, he, hβ, hu]

end Reindex

section Cancel

variable {G ιU ιV ιW : Type*} [Fintype G] [Fintype ιU] [Fintype ιV] [Fintype ιW]
  [DecidableEq ιU] [DecidableEq ιV]

/-- A two-sided inverse of a matrix that is unchanged when its rows and columns are renamed by
permutations is unchanged by the same renaming. -/
theorem inverse_apply_perm (B : Matrix ιU ιV R) (ψ : Matrix ιV ιU R) (h₁ : B * ψ = 1)
    (h₂ : ψ * B = 1) (σU : Equiv.Perm ιU) (σV : Equiv.Perm ιV)
    (hB : ∀ u v, B (σU u) (σV v) = B u v) (v : ιV) (u : ιU) : ψ (σV v) (σU u) = ψ v u := by
  have hB' : B.submatrix σU σV = B := Matrix.ext fun u v => hB u v
  have h3 : B * ψ.submatrix σV σU = 1 := by
    have h4 : B.submatrix σU σV * ψ.submatrix σV σU = (B * ψ).submatrix σU σU :=
      Matrix.submatrix_mul_equiv B ψ σU σV σU
    rw [hB', h₁, Matrix.submatrix_one_equiv] at h4
    exact h4
  have h5 : ψ.submatrix σV σU = ψ := by
    calc ψ.submatrix σV σU = (ψ * B) * ψ.submatrix σV σU := by rw [h₂, Matrix.one_mul]
      _ = ψ := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]
  exact congrFun (congrFun h5 v) u

/-- **Cancellation, equivariantly.**  In the situation of
`FilteredComplex.filteredEquiv_redMatrix`, let `σ i` be permutations of the generators which
leave the matrix `A` unchanged and preserve each of the three families `U`, `V`, `W`, acting on
them by `σU i`, `σV i`, `σW i`.  Then the differential `x ↦ x ᵥ* A` and the reduced differential
on `W` have the same filtered homology compatibly with the operators `x ↦ x ∘ σ i` and
`x ↦ x ∘ σW i`. -/
theorem filteredEquivOver_redMatrix (A : Matrix G G R) (hA : A * A = 0) (e : ιU ⊕ ιV ⊕ ιW ≃ G)
    (ψ : Matrix ιV ιU R)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1)
    (q : G → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hψ : ∀ v u, ψ v u ≠ 0 → q (e (Sum.inr (Sum.inl v))) ≤ q (e (Sum.inl u)))
    (σ : ι → Equiv.Perm G) (σU : ι → Equiv.Perm ιU) (σV : ι → Equiv.Perm ιV)
    (σW : ι → Equiv.Perm ιW) (hσ : ∀ i g g', A (σ i g) (σ i g') = A g g')
    (hU : ∀ i u, σ i (e (Sum.inl u)) = e (Sum.inl (σU i u)))
    (hV : ∀ i v, σ i (e (Sum.inr (Sum.inl v))) = e (Sum.inr (Sum.inl (σV i v))))
    (hW : ∀ i w, σ i (e (Sum.inr (Sum.inr w))) = e (Sum.inr (Sum.inr (σW i w)))) :
    FilteredEquivOver A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q)
      (fun i => LinearMap.funLeft R R (σ i)) (Cancellation.redMatrix A e ψ).vecMulLinear
      (degreeFiltration (Pi.basisFun R ιW) fun w => q (e (Sum.inr (Sum.inr w))))
      (fun i => LinearMap.funLeft R R (σW i)) := by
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
  -- the projection is a chain map, is surjective and intertwines the operators
  have hfd : (Cancellation.proj φ l ∘ₗ S.toLinearMap) ∘ₗ A.vecMulLinear =
      Cancellation.redDiff φ k l
        (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear ∘ₗ
        (Cancellation.proj φ l ∘ₗ S.toLinearMap) := by
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (Cancellation.proj_comp_block hD) (S x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply] at h ⊢
    rw [hSd]
    exact h
  have hpi : (Cancellation.proj φ l ∘ₗ S.toLinearMap) ∘ₗ
      (S.symm.toLinearMap ∘ₗ Cancellation.incl φ k) = LinearMap.id := by
    have h := Cancellation.proj_comp_incl φ k l
    refine LinearMap.ext fun y => ?_
    have h' := LinearMap.congr_fun h y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.id_apply] at h' ⊢
    exact h'
  have hsurj : Function.Surjective (Cancellation.proj φ l ∘ₗ S.toLinearMap) := fun y =>
    ⟨(S.symm.toLinearMap ∘ₗ Cancellation.incl φ k) y, LinearMap.congr_fun hpi y⟩
  have hfT : ∀ i, (Cancellation.proj φ l ∘ₗ S.toLinearMap) ∘ₗ LinearMap.funLeft R R (σ i) =
      LinearMap.funLeft R R (σW i) ∘ₗ (Cancellation.proj φ l ∘ₗ S.toLinearMap) := by
    intro i
    have hψσ : ∀ v u, ψ (σV i v) (σU i u) = ψ v u :=
      inverse_apply_perm _ ψ h₁ h₂ (σU i) (σV i) fun u v => by
        simp only [Matrix.submatrix_apply, Function.comp_apply]
        rw [← hU, ← hV, hσ]
    have hlσ : ∀ u w, (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)) (σU i u) (σW i w) =
        (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)) u w := fun u w => by
      simp only [Matrix.submatrix_apply, Function.comp_apply]
      rw [← hU, ← hW, hσ]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Cancellation.proj_apply, hS,
      Cancellation.splitEquiv_apply, hφ, Cancellation.vecMulEquiv_symm_apply, hl,
      Matrix.vecMulLinear_apply, LinearMap.funLeft_apply, zero_add]
    have e1 : (fun v => x (σ i (e (Sum.inr (Sum.inl v))))) =
        (fun v => x (e (Sum.inr (Sum.inl v)))) ∘ σV i := by
      funext v
      simp only [Function.comp_apply, hV]
    have e2 : (fun w => x (σ i (e (Sum.inr (Sum.inr w))))) =
        (fun w => x (e (Sum.inr (Sum.inr w)))) ∘ σW i := by
      funext w
      simp only [Function.comp_apply, hW]
    rw [e1, e2, vecMul_comp_perm ψ (σV i) (σU i) hψσ, vecMul_comp_perm _ (σU i) (σW i) hlσ]
    funext w
    simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, LinearMap.funLeft_apply]
  refine filteredEquivOver_of_homotopy (Cancellation.proj φ l ∘ₗ S.toLinearMap)
    (S.symm.toLinearMap ∘ₗ Cancellation.incl φ k) hfd ?_
    (S.symm.toLinearMap ∘ₗ Cancellation.htpy (W := ιW → R) φ ∘ₗ S.toLinearMap) 0 ?_ ?_ ?_ ?_
    (fun i => funLeft_comp_vecMulLinear A (σ i) (hσ i))
    (fun i => comm_of_surjective_of_intertwines hfd hsurj
      (funLeft_comp_vecMulLinear A (σ i) (hσ i)) (hfT i)) hfT
  · refine LinearMap.ext fun y => ?_
    have h := LinearMap.congr_fun (Cancellation.block_comp_incl hD) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply] at h ⊢
    rw [← hSd', ← h]
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (Cancellation.incl_comp_proj hD) (S x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.vecMulLinear_apply,
      LinearMap.sub_apply, LinearMap.id_apply] at h ⊢
    rw [h, map_sub, map_sub, LinearEquiv.symm_apply_apply, hSd', hSd]
  · rw [hpi]
    simp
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

/-- **Cancellation along a matching, equivariantly.**  In the situation of
`FilteredComplex.filteredEquiv_matching`, let `σ i` be permutations of the generators which
leave the matrix `A` unchanged, preserve the family of unmatched generators, acting on it by
`σW i`, and carry matched pairs to matched pairs, acting on them by `σK i`.  Then the
differential `x ↦ x ᵥ* A` and the differential `x ↦ x ᵥ* B` left on the unmatched generators
have the same filtered homology compatibly with the operators `x ↦ x ∘ σ i` and
`x ↦ x ∘ σW i`. -/
theorem filteredEquivOver_matching {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix G G R)
    (hA : A * A = 0) (e : K ⊕ K ⊕ ιW ≃ G) (ε : K → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then (ε k : R) else 0)
    (B : Matrix ιW ιW R)
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (q : G → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hK : ∀ k, q (e (Sum.inl k)) = q (e (Sum.inr (Sum.inl k))))
    (σ : ι → Equiv.Perm G) (σK : ι → Equiv.Perm K) (σW : ι → Equiv.Perm ιW)
    (hσ : ∀ i g g', A (σ i g) (σ i g') = A g g')
    (hU : ∀ i k, σ i (e (Sum.inl k)) = e (Sum.inl (σK i k)))
    (hV : ∀ i k, σ i (e (Sum.inr (Sum.inl k))) = e (Sum.inr (Sum.inl (σK i k))))
    (hW : ∀ i w, σ i (e (Sum.inr (Sum.inr w))) = e (Sum.inr (Sum.inr (σW i w)))) :
    FilteredEquivOver A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q)
      (fun i => LinearMap.funLeft R R (σ i)) B.vecMulLinear
      (degreeFiltration (Pi.basisFun R ιW) fun w => q (e (Sum.inr (Sum.inr w))))
      (fun i => LinearMap.funLeft R R (σW i)) := by
  have hB' : Cancellation.redMatrix A e (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) = B :=
    Cancellation.redMatrix_diagonal A e ε B hB
  rw [← hB']
  refine filteredEquivOver_redMatrix A hA e _ (Cancellation.matching_mul_diagonal A e ε hε)
    (Cancellation.matching_diagonal_mul A e ε hε) q hq ?_ σ σK σK σW hσ hU hV hW
  intro v u hvu
  by_cases h : v = u
  · subst h
    exact (hK v).ge
  · exact absurd (Matrix.diagonal_apply_ne _ h) hvu

/-- **Two cancellations and a signed renaming, equivariantly.**  In the situation of
`FilteredComplex.filteredEquiv_of_two_matchings`, let `σ i` and `σ' i` be permutations of the
generators of the two matrices which leave them unchanged, carry matched pairs to matched pairs
and act on the unmatched generators, indexed by `W` for both matrices, by the same permutation
`σW i` of `W`, which preserves the units `u`.  Then `x ↦ x ᵥ* A` and `x ↦ x ᵥ* A'` have the same
filtered homology compatibly with the operators `x ↦ x ∘ σ i` and `x ↦ x ∘ σ' i`. -/
theorem filteredEquivOver_of_two_matchings {G' K K' W : Type*} [Fintype G'] [Fintype K]
    [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype W]
    (A : Matrix G G R) (hA : A * A = 0) (A' : Matrix G' G' R) (hA' : A' * A' = 0)
    (e : K ⊕ K ⊕ W ≃ G) (e' : K' ⊕ K' ⊕ W ≃ G') (ε : K → Rˣ) (ε' : K' → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then (ε k : R) else 0)
    (hε' : ∀ k k', A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε' k : R) else 0)
    (u : W → Rˣ)
    (hB : ∀ w w', (u w : R) * (A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
        ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
          A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) =
      (A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
        ∑ k, A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * ((ε' k)⁻¹ : Rˣ) *
          A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))) * (u w' : R))
    (q : G → ℤ) (q' : G' → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hq' : ∀ g g', A' g g' ≠ 0 → q' g ≤ q' g')
    (hK : ∀ k, q (e (Sum.inl k)) = q (e (Sum.inr (Sum.inl k))))
    (hK' : ∀ k, q' (e' (Sum.inl k)) = q' (e' (Sum.inr (Sum.inl k))))
    (hW : ∀ w, q' (e' (Sum.inr (Sum.inr w))) = q (e (Sum.inr (Sum.inr w))))
    (σ : ι → Equiv.Perm G) (σ' : ι → Equiv.Perm G') (σK : ι → Equiv.Perm K)
    (σK' : ι → Equiv.Perm K') (σW : ι → Equiv.Perm W)
    (hσ : ∀ i g g', A (σ i g) (σ i g') = A g g')
    (hσ' : ∀ i g g', A' (σ' i g) (σ' i g') = A' g g')
    (hσU : ∀ i k, σ i (e (Sum.inl k)) = e (Sum.inl (σK i k)))
    (hσV : ∀ i k, σ i (e (Sum.inr (Sum.inl k))) = e (Sum.inr (Sum.inl (σK i k))))
    (hσW : ∀ i w, σ i (e (Sum.inr (Sum.inr w))) = e (Sum.inr (Sum.inr (σW i w))))
    (hσU' : ∀ i k, σ' i (e' (Sum.inl k)) = e' (Sum.inl (σK' i k)))
    (hσV' : ∀ i k, σ' i (e' (Sum.inr (Sum.inl k))) = e' (Sum.inr (Sum.inl (σK' i k))))
    (hσW' : ∀ i w, σ' i (e' (Sum.inr (Sum.inr w))) = e' (Sum.inr (Sum.inr (σW i w))))
    (hu : ∀ i w, u (σW i w) = u w) :
    FilteredEquivOver A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q)
      (fun i => LinearMap.funLeft R R (σ i)) A'.vecMulLinear
      (degreeFiltration (Pi.basisFun R G') q') (fun i => LinearMap.funLeft R R (σ' i)) := by
  have h1 := filteredEquivOver_matching A hA e ε hε
    (Matrix.of fun w w' => A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) (fun _ _ => rfl) q hq hK σ σK σW hσ hσU hσV
    hσW
  have h2 := filteredEquivOver_matching A' hA' e' ε' hε'
    (Matrix.of fun w w' => A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
      ∑ k, A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * ((ε' k)⁻¹ : Rˣ) *
        A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))) (fun _ _ => rfl) q' hq' hK' σ' σK' σW
    hσ' hσU' hσV' hσW'
  have h3 := filteredEquivOver_reindex
    (Matrix.of fun w w' => A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (Matrix.of fun w w' => A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
      ∑ k, A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * ((ε' k)⁻¹ : Rˣ) *
        A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w'))))
    (Equiv.refl W) u (fun w w' => hB w w') (fun w => q (e (Sum.inr (Sum.inr w)))) σW σW
    (fun i => apply_perm_of_funLeft_comp_vecMulLinear _ (σW i) (h1.comm_right i))
    (fun _ _ => rfl) hu
  have hqW : (fun w => q' (e' (Sum.inr (Sum.inr w)))) =
      fun w => q (e (Sum.inr (Sum.inr ((Equiv.refl W) w)))) := funext hW
  rw [hqW] at h2
  exact (h1.trans h3).trans h2.symm

end Cancel

end FilteredComplex
