import Canon.AlgebraicTopology.HQFT.CrossedAlgebra.Hermitian
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Trace

open CategoryTheory CrossedGroupAlgebra

noncomputable section

namespace HermitianCrossedGroupAlgebraSanity

/-- Complex conjugation as an antilinear map. -/
def conjₗ : ℂ →ₗ⋆[ℂ] ℂ where
  toFun := star
  map_add' := star_add
  map_smul' k a := by rw [starRingEnd_apply]; exact star_smul k a

/-- Componentwise conjugation of `ℂ × ℂ`. -/
def conj₂ : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ where
  toFun x := (star x.1, star x.2)
  map_add' x y := Prod.ext (star_add x.1 y.1) (star_add x.2 y.2)
  map_smul' k x := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, starRingEnd_apply, star_mul']

/-- Conjugation followed by the swap, `(a, b) ↦ (b̄, ā)`. -/
def swapConj : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ where
  toFun x := (star x.2, star x.1)
  map_add' x y := Prod.ext (star_add x.2 y.2) (star_add x.1 y.1)
  map_smul' k x := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, starRingEnd_apply, star_mul']

/-- The inner product `a₁ b₁ + a₂ b₂` on `ℂ × ℂ`. -/
def sumForm : LinearMap.BilinForm ℂ (ℂ × ℂ) :=
  (LinearMap.mul ℂ (ℂ × ℂ)).compr₂ (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)

/-- Unfolding of `sumForm`. -/
theorem sumForm_apply (x y : ℂ × ℂ) : sumForm x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- Unfolding of `c • LinearMap.mul ℂ ℂ`. -/
theorem smul_mul_apply (c a b : ℂ) : (c • LinearMap.mul ℂ ℂ) a b = c * (a * b) := rfl

/-- `ℂ` with `η(a, b) = c a b`, `c ≠ 0`, is a crossed `1`-algebra. -/
theorem isCrossed_smul_mul {c : ℂ} (hc : c ≠ 0) :
    IsCrossedGroupAlgebra (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (c • LinearMap.mul ℂ ℂ) 1 where
  independent := iSupIndep_subsingleton _
  iSup_eq_top := iSup_const
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
  projective := fun _ => inferInstance
  finite := fun _ => inferInstance
  isSymm := ⟨fun x y => by simp only [smul_mul_apply, mul_comm x y]⟩
  orthogonal := fun _ _ h => absurd (Subsingleton.elim _ _) h
  isPerfPair := fun _ => LinearMap.IsPerfPair.of_injective
    (fun x y hxy => Subtype.ext (by
      simpa [smul_mul_apply, hc] using LinearMap.congr_fun hxy ⟨1, Submodule.mem_top⟩))
    (fun x y hxy => Subtype.ext (by
      simpa [smul_mul_apply, hc] using LinearMap.congr_fun hxy ⟨1, Submodule.mem_top⟩))
  assoc := fun a b d => by simp only [smul_mul_apply, mul_assoc]
  map_mem := fun _ _ _ _ => Submodule.mem_top
  form_map := fun _ _ _ => rfl
  map_eq_self := fun _ _ _ => rfl
  map_mul_eq := fun _ _ a b _ _ => by simp [mul_comm]
  trace_eq := by
    intro α β c _ _ _ _ _ h₁ h₂
    cases α; cases β
    congr 1

/-- `ℂ × ℂ` with `sumForm` is a crossed `1`-algebra. -/
theorem isCrossed_sumForm :
    IsCrossedGroupAlgebra (fun _ : Unit => (⊤ : Submodule ℂ (ℂ × ℂ))) sumForm 1 where
  independent := iSupIndep_subsingleton _
  iSup_eq_top := iSup_const
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
  projective := fun _ => inferInstance
  finite := fun _ => inferInstance
  isSymm := ⟨fun x y => by simp only [sumForm_apply, mul_comm x.1, mul_comm x.2]⟩
  orthogonal := fun _ _ h => absurd (Subsingleton.elim _ _) h
  isPerfPair := fun _ => LinearMap.IsPerfPair.of_injective
    (fun x y hxy => by
      have h₁ := LinearMap.congr_fun hxy ⟨(1, 0), Submodule.mem_top⟩
      have h₂ := LinearMap.congr_fun hxy ⟨(0, 1), Submodule.mem_top⟩
      simp only [LinearMap.compl₁₂_apply, Submodule.coe_subtype, sumForm_apply] at h₁ h₂
      exact Subtype.ext (Prod.ext (by simpa using h₁) (by simpa using h₂)))
    (fun x y hxy => by
      have h₁ := LinearMap.congr_fun hxy ⟨(1, 0), Submodule.mem_top⟩
      have h₂ := LinearMap.congr_fun hxy ⟨(0, 1), Submodule.mem_top⟩
      simp only [LinearMap.flip_apply, LinearMap.compl₁₂_apply, Submodule.coe_subtype,
        sumForm_apply] at h₁ h₂
      exact Subtype.ext (Prod.ext (by simpa using h₁) (by simpa using h₂)))
  assoc := fun a b d => by
    simp only [sumForm_apply, Prod.fst_mul, Prod.snd_mul, mul_assoc]
  map_mem := fun _ _ _ _ => Submodule.mem_top
  form_map := fun _ _ _ => rfl
  map_eq_self := fun _ _ _ => rfl
  map_mul_eq := fun _ _ a b _ _ => by simp [mul_comm]
  trace_eq := by
    intro α β c _ _ _ _ _ h₁ h₂
    cases α; cases β
    congr 1

/-- Conjugation is a Hermitian structure on `ℂ` with `η(a, b) = c a b`, `c` real. -/
theorem isHermitianStructure_conj {c : ℂ} (hc : star c = c) :
    IsHermitianStructure (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (c • LinearMap.mul ℂ ℂ) 1
      conjₗ where
  bar_bar := star_star
  bar_mul := star_mul
  bar_action _ _ := rfl
  form_bar a b := by
    change c * (star a * star b) = star (c * (a * b))
    rw [star_mul', star_mul', hc]
  bar_mem _ _ _ := Submodule.mem_top

/-- Componentwise conjugation is a Hermitian structure on `ℂ × ℂ`. -/
theorem isHermitianStructure_conj₂ :
    IsHermitianStructure (fun _ : Unit => (⊤ : Submodule ℂ (ℂ × ℂ))) sumForm 1 conj₂ where
  bar_bar x := Prod.ext (star_star x.1) (star_star x.2)
  bar_mul x y := Prod.ext (star_mul x.1 y.1) (star_mul x.2 y.2)
  bar_action _ _ := rfl
  form_bar x y := by
    change star x.1 * star y.1 + star x.2 * star y.2 = star (x.1 * y.1 + x.2 * y.2)
    rw [star_add, star_mul', star_mul']
  bar_mem _ _ _ := Submodule.mem_top

/-- `(a, b) ↦ (b̄, ā)` is a Hermitian structure on `ℂ × ℂ`. -/
theorem isHermitianStructure_swapConj :
    IsHermitianStructure (fun _ : Unit => (⊤ : Submodule ℂ (ℂ × ℂ))) sumForm 1 swapConj where
  bar_bar x := Prod.ext (star_star x.1) (star_star x.2)
  bar_mul x y := Prod.ext (star_mul x.2 y.2) (star_mul x.1 y.1)
  bar_action _ _ := rfl
  form_bar x y := by
    change star x.2 * star y.2 + star x.1 * star y.1 = star (x.1 * y.1 + x.2 * y.2)
    rw [star_add, star_mul', star_mul', add_comm]
  bar_mem _ _ _ := Submodule.mem_top

/-- The object `ℂ` of `HQ2(1)` with `η(a, b) = c a b`, `c` real and non-zero. -/
def complexObj (c : ℝ) (hc : c ≠ 0) : HermitianCrossedGroupAlgebraCat.{0} Unit ℂ where
  carrier := ℂ
  grading _ := ⊤
  form := (c : ℂ) • LinearMap.mul ℂ ℂ
  action := 1
  isCrossed := isCrossed_smul_mul (Complex.ofReal_ne_zero.2 hc)
  bar := conjₗ
  isHermitian := isHermitianStructure_conj (Complex.conj_ofReal c)

/-- The object `ℂ × ℂ` of `HQ2(1)` with involution `bar`. -/
def prodObj (bar : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ)
    (h : IsHermitianStructure (fun _ : Unit => (⊤ : Submodule ℂ (ℂ × ℂ))) sumForm 1 bar) :
    HermitianCrossedGroupAlgebraCat.{0} Unit ℂ where
  carrier := ℂ × ℂ
  grading _ := ⊤
  form := sumForm
  action := 1
  isCrossed := isCrossed_sumForm
  bar := bar
  isHermitian := h

/-- The swap of `ℂ × ℂ` as an algebra homomorphism. -/
def swapAlgHom : ℂ × ℂ →ₐ[ℂ] ℂ × ℂ := (AlgHom.snd ℂ ℂ ℂ).prod (AlgHom.fst ℂ ℂ ℂ)

section General

variable {π K L : Type*} [Group π] [CommRing K] [StarRing K] [Ring L] [Algebra K L]
  {𝒜 : π → Submodule K L} {η : LinearMap.BilinForm K L} {φ : π →* L ≃ₐ[K] L} {bar : L →ₗ⋆[K] L}

/-- Characterisation (source, §6.1): the involution fixes the unit, `1̄ = 1`.
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
theorem bar_one (h : IsHermitianStructure 𝒜 η φ bar) : bar 1 = 1 := by
  have e := h.bar_mul (bar 1) 1
  rw [mul_one, h.bar_bar, mul_one] at e
  exact e.symm

/-- Characterisation: for `a ∈ Lα`, `a ā ∈ L₁` (the involution reverses the degree).
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
theorem mul_bar_mem_one (h : IsHermitianCrossedGroupAlgebra 𝒜 η φ bar) {α : π} {a : L}
    (ha : a ∈ 𝒜 α) : a * bar a ∈ 𝒜 1 := by
  simpa using h.mul_mem ha (h.bar_mem ha)

end General

/-- Characterisation (source, §6.1): over `ℂ`, `η(a, ā)` is real.
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
theorem im_form_bar_self {π L : Type*} [Group π] [Ring L] [Algebra ℂ L] {𝒜 : π → Submodule ℂ L}
    {η : LinearMap.BilinForm ℂ L} {φ : π →* L ≃ₐ[ℂ] L} {bar : L →ₗ⋆[ℂ] L}
    (h : IsHermitianCrossedGroupAlgebra 𝒜 η φ bar) (a : L) : (η a (bar a)).im = 0 := by
  have e := h.form_bar a (bar a)
  rw [h.bar_bar, h.isSymm.eq] at e
  exact Complex.conj_eq_iff_im.1 e.symm

/-- `ℂ` over the trivial group with `η(a, b) = a b` and complex conjugation is a
Hermitian crossed algebra.
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
theorem isHermitian_complex :
    IsHermitianCrossedGroupAlgebra (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (LinearMap.mul ℂ ℂ) 1
      conjₗ where
  toIsCrossedGroupAlgebra := by
    have h₁ := isCrossed_smul_mul (c := 1) one_ne_zero
    rw [one_smul] at h₁
    exact h₁
  bar_bar := star_star
  bar_mul := star_mul
  bar_action _ _ := rfl
  form_bar a b := by
    change star a * star b = star (a * b)
    rw [star_mul']
  bar_mem _ _ _ := Submodule.mem_top

/-- Non-instance: the antilinear map `a ↦ 2 ā` of `ℂ` is not a
Hermitian structure for `η(a, b) = a b`, since it is not involutive (`1 ↦ 2 ↦ 4`).
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
theorem not_isHermitianStructure_two_smul_conj :
    ¬ IsHermitianStructure (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (LinearMap.mul ℂ ℂ) 1
      (2 • conjₗ) := by
  intro h
  have e := h.bar_bar 1
  change (2 : ℕ) • star ((2 : ℕ) • star (1 : ℂ)) = 1 at e
  norm_num at e

/-- Non-instance: the antilinear map `a ↦ -ā` of `ℂ` is involutive, commutes with the action,
reverses degrees and transforms `η(a, b) = a b` into its conjugate, but is not an
antiautomorphism (`1 · 1 ↦ -1 ≠ (-1)(-1)`).
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
theorem not_isHermitianStructure_neg_conj :
    ¬ IsHermitianStructure (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (LinearMap.mul ℂ ℂ) 1
      (-conjₗ) := by
  intro h
  have e := h.bar_mul 1 1
  change -star ((1 : ℂ) * 1) = -star (1 : ℂ) * -star (1 : ℂ) at e
  norm_num at e

/-- `η_c(a, ā) = c |a|²`. -/
theorem smul_mul_conj (c : ℝ) (a : ℂ) :
    ((c : ℂ) • LinearMap.mul ℂ ℂ) a (conjₗ a) = ((c * Complex.normSq a : ℝ) : ℂ) := by
  change (c : ℂ) * (a * (starRingEnd ℂ) a) = _
  rw [Complex.mul_conj, Complex.ofReal_mul]

/-- `ℂ` with `η(a, b) = a b` and conjugation is unitary, `η(a, ā) = |a|²`.
Catalogue: qt-def-unitary-crossed-pi-algebra. -/
theorem isUnitary_complex :
    IsUnitaryCrossedGroupAlgebra (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (LinearMap.mul ℂ ℂ) 1
      conjₗ where
  toIsHermitianCrossedGroupAlgebra := isHermitian_complex
  form_bar_pos a ha := by
    change 0 < (a * (starRingEnd ℂ) a).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 ha

/-- Non-instance: for real `c ≠ 0`, `ℂ` with `η(a, b) = c a b` is unitary iff `c > 0`;
in particular `-η` is Hermitian but not unitary.
Catalogue: qt-def-unitary-crossed-pi-algebra. -/
theorem isUnitary_smul_mul_iff {c : ℝ} (hc : c ≠ 0) :
    IsUnitaryCrossedGroupAlgebra (fun _ : Unit => (⊤ : Submodule ℂ ℂ))
      ((c : ℂ) • LinearMap.mul ℂ ℂ) 1 conjₗ ↔ 0 < c := by
  constructor
  · intro h
    have := h.form_bar_pos 1 one_ne_zero
    rwa [smul_mul_conj, Complex.ofReal_re, Complex.normSq_one, mul_one] at this
  · intro hpos
    exact
      { toIsCrossedGroupAlgebra := isCrossed_smul_mul (Complex.ofReal_ne_zero.2 hc)
        toIsHermitianStructure := isHermitianStructure_conj (Complex.conj_ofReal c)
        form_bar_pos := fun a ha => by
          rw [smul_mul_conj, Complex.ofReal_re]
          exact mul_pos hpos (Complex.normSq_pos.2 ha) }

/-- Non-instance: the identity of `ℂ × ℂ` is a morphism of the underlying crossed algebras from
(componentwise conjugation) to (conjugation then swap), but no morphism of `HQ2(1)` lies over it.
Catalogue: qt-def-category-of-hermitian-crossed-pi-algebras-hq2-pi. -/
theorem hom_ne_id :
    (∃ _ : (prodObj conj₂ isHermitianStructure_conj₂).toCrossedGroupAlgebraCat ⟶
      (prodObj swapConj isHermitianStructure_swapConj).toCrossedGroupAlgebraCat, True) ∧
    ∀ f : prodObj conj₂ isHermitianStructure_conj₂ ⟶ prodObj swapConj isHermitianStructure_swapConj,
      f.toHom.hom ≠ AlgHom.id ℂ (ℂ × ℂ) := by
  refine ⟨⟨⟨AlgHom.id ℂ (ℂ × ℂ), fun _ _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩,
    fun f hf => ?_⟩
  have e := HermitianCrossedGroupAlgebraCat.Hom.map_bar f ((1 : ℂ), (0 : ℂ))
  rw [hf] at e
  have e₁ := congrArg Prod.fst e
  change star (1 : ℂ) = star (0 : ℂ) at e₁
  simp at e₁

/-- Instance: the swap of `ℂ × ℂ` commutes with `(a, b) ↦ (b̄, ā)` and is a non-identity
endomorphism in `HQ2(1)`.
Catalogue: qt-def-category-of-hermitian-crossed-pi-algebras-hq2-pi. -/
theorem exists_hom_ne_id :
    ∃ f : prodObj swapConj isHermitianStructure_swapConj ⟶
      prodObj swapConj isHermitianStructure_swapConj, f.toHom.hom ≠ AlgHom.id ℂ (ℂ × ℂ) := by
  refine ⟨⟨⟨swapAlgHom, fun _ _ _ => trivial, fun x y => ?_, fun _ _ => rfl⟩,
    fun _ => rfl⟩, fun h => ?_⟩
  · change x.2 * y.2 + x.1 * y.1 = x.1 * y.1 + x.2 * y.2
    exact add_comm _ _
  · have e := congrArg (fun g : ℂ × ℂ →ₐ[ℂ] ℂ × ℂ => g ((1 : ℂ), (0 : ℂ))) h
    change ((0 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) at e
    simp at e

/-- `ℂ` with `η(a, b) = a b` and conjugation is an object of `UQ2(1)`.
Catalogue: qt-def-category-of-unitary-crossed-pi-algebras-uq2-pi. -/
theorem complexObj_one_isUnitary : (complexObj 1 one_ne_zero).IsUnitary :=
  (isUnitary_smul_mul_iff one_ne_zero).2 one_pos

/-- Non-instance: `ℂ` with `η(a, b) = -a b` and conjugation is an object of `HQ2(1)` that is not
(the image of) an object of `UQ2(1)`.
Catalogue: qt-def-category-of-unitary-crossed-pi-algebras-uq2-pi. -/
theorem not_exists_unitary_neg :
    ¬ ∃ X : UnitaryCrossedGroupAlgebraCat.{0} Unit, X.obj = complexObj (-1) (by norm_num) := by
  rintro ⟨X, hX⟩
  have h := X.property
  rw [hX] at h
  have := (isUnitary_smul_mul_iff (c := -1) (by norm_num)).1 h
  norm_num at this

section Deformed

variable {π π' K : Type*} [Group π] [Group π'] [CommRing K]

/-- Coefficients of the restriction to `ker q`. -/
theorem kernelRestrict_coeff (q : π' →* π) (x : MonoidAlgebra K π') (h : q.ker) :
    (kernelRestrict K q x).coeff h = x.coeff h := rfl

/-- Restriction of a group element of `ker q`. -/
theorem kernelRestrict_single_of_mem (q : π' →* π) {w : π'} (h : w ∈ q.ker) (c : K) :
    kernelRestrict K q (MonoidAlgebra.single w c) = MonoidAlgebra.single ⟨w, h⟩ c := by
  classical
  ext x
  rw [kernelRestrict_coeff]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, Subtype.ext_iff]

/-- Restriction of a group element outside `ker q`. -/
theorem kernelRestrict_single_of_not_mem (q : π' →* π) {w : π'} (h : w ∉ q.ker) (c : K) :
    kernelRestrict K q (MonoidAlgebra.single w c) = 0 := by
  ext x
  rw [kernelRestrict_coeff]
  have hx : w ≠ x.1 := fun e => h (e ▸ x.2)
  simp [MonoidAlgebra.coeff_single, hx]

/-- Characterisation (the source's first clause): `η_μ(Lα, Lβ) = 0` if `αβ ≠ 1`, on group
elements `u ∈ q⁻¹(α)`, `v ∈ q⁻¹(β)`.
Catalogue: qt-con-deformed-inner-product-on-the-crossed-group-algebra-k. -/
theorem deformedForm_single_of_mul_ne_one (q : π' →* π)
    (μ : LinearMap.BilinForm K (MonoidAlgebra K q.ker)) {u v : π'} (h : q u * q v ≠ 1)
    (a b : K) :
    deformedForm q μ (MonoidAlgebra.single u a) (MonoidAlgebra.single v b) = 0 := by
  change μ (kernelRestrict K q (MonoidAlgebra.single u a * MonoidAlgebra.single v b)) 1 = 0
  rw [MonoidAlgebra.single_mul_single,
    kernelRestrict_single_of_not_mem q (by rwa [MonoidHom.mem_ker, map_mul]), map_zero,
    LinearMap.zero_apply]

/-- Characterisation (the source's second clause): for `u v ∈ H`, `η_μ(a u, b v) = μ(a b u v, 1)`.
Catalogue: qt-con-deformed-inner-product-on-the-crossed-group-algebra-k. -/
theorem deformedForm_single_of_mem (q : π' →* π)
    (μ : LinearMap.BilinForm K (MonoidAlgebra K q.ker)) {u v : π'} (h : u * v ∈ q.ker)
    (a b : K) :
    deformedForm q μ (MonoidAlgebra.single u a) (MonoidAlgebra.single v b) =
      a * b * μ (MonoidAlgebra.single ⟨u * v, h⟩ 1) 1 := by
  have e : MonoidAlgebra.single (⟨u * v, h⟩ : q.ker) (a * b) =
      (a * b) • MonoidAlgebra.single (⟨u * v, h⟩ : q.ker) (1 : K) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change μ (kernelRestrict K q (MonoidAlgebra.single u a * MonoidAlgebra.single v b)) 1 = _
  rw [MonoidAlgebra.single_mul_single, kernelRestrict_single_of_mem q h, e,
    map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Agreement: the deformation by the standard form `μ(u, v) = δ_{v, u⁻¹}` of `K[H]` is the
undeformed inner product `(u, v) ↦ δ_{v, u⁻¹}` of `K[π']`.
Catalogue: qt-con-deformed-inner-product-on-the-crossed-group-algebra-k. -/
theorem deformedForm_inducedForm_single [DecidableEq π'] (q : π' →* π) (u v : π') (a b : K) :
    deformedForm q (inducedForm (LinearMap.mul K K) q.ker) (MonoidAlgebra.single u a)
      (MonoidAlgebra.single v b) = if u * v = 1 then a * b else 0 := by
  by_cases e : u * v = 1
  · have h : u * v ∈ q.ker := by rw [e]; exact q.ker.one_mem
    have h₁ : (⟨u * v, h⟩ : q.ker) = 1 := Subtype.ext e
    rw [if_pos e, deformedForm_single_of_mem q _ h, h₁]
    simp [inducedForm, MonoidAlgebra.one_def]
  · rw [if_neg e]
    by_cases h : u * v ∈ q.ker
    · have h₂ : (⟨u * v, h⟩ : q.ker)⁻¹ ≠ 1 := fun h' =>
        e (congrArg Subtype.val (inv_eq_one.1 h'))
      rw [deformedForm_single_of_mem q _ h]
      simp [inducedForm, MonoidAlgebra.one_def, Finsupp.single_eq_of_ne h₂]
    · exact deformedForm_single_of_mul_ne_one q _
        (fun e' => h (by rwa [MonoidHom.mem_ker, map_mul])) a b

end Deformed

section Star

variable {K π' : Type*} [CommRing K] [StarRing K] [Group π']

/-- Test (source, §10.3): the involution sends `k u` to `k̄ u⁻¹`.
Catalogue: qt-con-hermitian-structure-on-the-deformed-crossed-group-algebra. -/
theorem groupRingStar_single (u : π') (k : K) :
    groupRingStar K π' (MonoidAlgebra.single u k) = MonoidAlgebra.single u⁻¹ (star k) := by
  ext w
  change star ((MonoidAlgebra.single u k).coeff w⁻¹) = _
  by_cases h : u⁻¹ = w
  · subst h
    simp [MonoidAlgebra.coeff_single]
  · have h' : u ≠ w⁻¹ := fun e => h (by rw [e, inv_inv])
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (fun e => h' e.symm), Finsupp.single_eq_of_ne (fun e => h e.symm),
      star_zero]

/-- Characterisation: the involution is an antiautomorphism on group elements,
`(a u · b v)̄ = (b v)̄ (a u)̄`.
Catalogue: qt-con-hermitian-structure-on-the-deformed-crossed-group-algebra. -/
theorem groupRingStar_single_mul_single (u v : π') (a b : K) :
    groupRingStar K π' (MonoidAlgebra.single u a * MonoidAlgebra.single v b) =
      groupRingStar K π' (MonoidAlgebra.single v b) *
        groupRingStar K π' (MonoidAlgebra.single u a) := by
  have hs : ∀ (u : π') (k : K),
      groupRingStar K π' (MonoidAlgebra.single u k) = MonoidAlgebra.single u⁻¹ (star k) := by
    intro u k
    ext w
    change star ((MonoidAlgebra.single u k).coeff w⁻¹) = _
    by_cases h : u⁻¹ = w
    · subst h
      simp [MonoidAlgebra.coeff_single]
    · have h' : u ≠ w⁻¹ := fun e => h (by rw [e, inv_inv])
      rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (fun e => h' e.symm), Finsupp.single_eq_of_ne (fun e => h e.symm),
        star_zero]
  rw [MonoidAlgebra.single_mul_single, hs, hs, hs, MonoidAlgebra.single_mul_single, mul_inv_rev,
    star_mul', mul_comm (star a)]

/-- Characterisation: the involution is involutive.
Catalogue: qt-con-hermitian-structure-on-the-deformed-crossed-group-algebra. -/
theorem groupRingStar_groupRingStar (a : MonoidAlgebra K π') :
    groupRingStar K π' (groupRingStar K π' a) = a := by
  ext u
  change star (star (a.coeff u⁻¹⁻¹)) = a.coeff u
  rw [inv_inv, star_star]

end Star

end HermitianCrossedGroupAlgebraSanity

namespace HermitianCrossedGroupAlgebraSanity.GroupRingModel

variable {π : Type*} [Group π]

variable (π) in
/-- The canonical form of `ℂ[π]`: `η(x, y)` is the coefficient of `1` in `x y`. -/
def groupRingForm : LinearMap.BilinForm ℂ (MonoidAlgebra ℂ π) :=
  (LinearMap.mul ℂ (MonoidAlgebra ℂ π)).compr₂
    ((Finsupp.lapply 1).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap)

/-- The sign character of `D₃`: `+1` on rotations, `-1` on reflections. -/
def dihedral3Sign : DihedralGroup 3 →* ℤˣ where
  toFun
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> rfl

/-- `u ↦ χ(u) u` as a monoid map `π → ℂ[π]`, for a sign character `χ : π →* ℤˣ`. -/
def twistMonoidHom (χ : π →* ℤˣ) : π →* MonoidAlgebra ℂ π where
  toFun u := MonoidAlgebra.single u ((χ u : ℤ) : ℂ)
  map_one' := by rw [map_one, Units.val_one, Int.cast_one, MonoidAlgebra.one_def]
  map_mul' u v := by
    rw [MonoidAlgebra.single_mul_single, map_mul, Units.val_mul, Int.cast_mul]

/-- The algebra endomorphism `Σ k_u u ↦ Σ χ(u) k_u u` of `ℂ[π]`. -/
def twist (χ : π →* ℤˣ) : MonoidAlgebra ℂ π →ₐ[ℂ] MonoidAlgebra ℂ π :=
  MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ π) π (twistMonoidHom χ)

/-- Unfolding of `groupRingForm`. -/
theorem groupRingForm_apply (x y : MonoidAlgebra ℂ π) :
    groupRingForm π x y = (x * y).coeff 1 :=
  rfl

/-- `η(c α, d β) = c d` if `α β = 1`, else `0`. -/
theorem groupRingForm_single [DecidableEq π] (α β : π) (c d : ℂ) :
    groupRingForm π (MonoidAlgebra.single α c) (MonoidAlgebra.single β d) =
      if α * β = 1 then c * d else 0 := by
  rw [groupRingForm_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- An element of `Lα` is a multiple of `α`. -/
theorem exists_eq_single {α : π} {x : MonoidAlgebra ℂ π}
    (hx : x ∈ MonoidAlgebra.grade ℂ (A := ℂ) π α) : ∃ c : ℂ, x = MonoidAlgebra.single α c := by
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hx
  exact ⟨c, rfl⟩

/-- `Lα ≅ ℂ`. -/
def gradeEquiv (α : π) : ℂ ≃ₗ[ℂ] MonoidAlgebra.grade ℂ (A := ℂ) π α :=
  LinearEquiv.ofInjective _
    (show Function.Injective (MonoidAlgebra.lsingle (R := ℂ) (S := ℂ) α) from
      (MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := π)).symm.injective.comp
        (Finsupp.single_injective α))

/-- Each piece `Lα` is a line. -/
theorem finrank_grade (α : π) : Module.finrank ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α) = 1 := by
  rw [← (gradeEquiv α).finrank_eq, Module.finrank_self]

/-- A sign character is invariant under inversion. -/
theorem sign_inv (χ : π →* ℤˣ) (u : π) : χ u⁻¹ = χ u := by
  rw [map_inv, Int.units_inv_eq_self]

/-- `twist χ (c u) = c χ(u) u`. -/
theorem twist_single (χ : π →* ℤˣ) (u : π) (c : ℂ) :
    twist χ (MonoidAlgebra.single u c) = MonoidAlgebra.single u (c * ((χ u : ℤ) : ℂ)) := by
  rw [twist, MonoidAlgebra.lift_single]
  change c • MonoidAlgebra.single u ((χ u : ℤ) : ℂ) = _
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

/-- Twisting by a sign character preserves `η`. -/
theorem twist_map_form (χ : π →* ℤˣ) (x y : MonoidAlgebra ℂ π) :
    groupRingForm π (twist χ x) (twist χ y) = groupRingForm π x y := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single u c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single v d =>
      rw [twist_single, twist_single, groupRingForm_single, groupRingForm_single]
      split_ifs with h
      · have e : v = u⁻¹ := eq_inv_of_mul_eq_one_right h
        subst e
        rw [sign_inv, mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, Int.cast_one, mul_one]
      · rfl

/-- `ℂ[π]`, graded by `ℂ · α`, is a π-algebra. -/
theorem isGroupGradedAlgebra : IsGroupGradedAlgebra (MonoidAlgebra.grade ℂ (A := ℂ) π) := by
  let f : (π →₀ ℂ) →ₗ[ℂ] MonoidAlgebra ℂ π :=
    (MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := π)).symm.toLinearMap
  have hrange : ∀ α : π, MonoidAlgebra.grade ℂ (A := ℂ) π α =
      (LinearMap.range (Finsupp.lsingle (R := ℂ) (M := ℂ) α)).map f :=
    fun α => LinearMap.range_comp _ _
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := LinearMap.mem_range.2 ⟨1, rfl⟩
      mul_mem := fun α β x y hx hy => ?_
      projective := fun α => Module.Projective.of_equiv (gradeEquiv α)
      finite := fun α => Module.Finite.equiv (gradeEquiv α) }
  · rw [show MonoidAlgebra.grade ℂ (A := ℂ) π = _ from funext hrange]
    exact f.iSupIndep_map (MonoidAlgebra.coeffLinearEquiv ℂ).symm.injective
      (iSupIndep_range_lsingle π ℂ ℂ)
  · rw [iSup_congr hrange, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := π)).symm.surjective
  · obtain ⟨a, rfl⟩ := exists_eq_single hx
    obtain ⟨b, rfl⟩ := exists_eq_single hy
    exact LinearMap.mem_range.2 ⟨a * b, by simp⟩

/-- `ℂ[π]` with `η(α, β) = δ_{αβ, 1}` is a Frobenius π-algebra. -/
theorem isGroupGradedFrobenius :
    IsGroupGradedFrobenius (MonoidAlgebra.grade ℂ (A := ℂ) π) (groupRingForm π) := by
  classical
  refine
    { toIsGroupGradedAlgebra := isGroupGradedAlgebra
      isSymm := ⟨fun x y => ?_⟩
      orthogonal := fun α β hαβ a ha b hb => ?_
      isPerfPair := fun α => ?_
      assoc := fun a b c => by rw [groupRingForm_apply, groupRingForm_apply, mul_assoc] }
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp [hx, hx']
    | single α c =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp [hy, hy']
      | single β d =>
        rw [groupRingForm_single, groupRingForm_single, mul_comm d c]
        exact if_congr mul_eq_one_comm rfl rfl
  · obtain ⟨c, rfl⟩ := exists_eq_single ha
    obtain ⟨d, rfl⟩ := exists_eq_single hb
    rw [groupRingForm_single, if_neg hαβ]
  · have hmul : Function.Bijective (LinearMap.mul ℂ ℂ) := by
      refine ⟨fun a b hab => ?_, fun g => ⟨g 1, LinearMap.ext_ring (by simp)⟩⟩
      simpa using LinearMap.congr_fun hab 1
    have := LinearMap.IsPerfPair.of_bijective _ hmul
    refine LinearMap.IsPerfPair.congr (LinearMap.mul ℂ ℂ) (gradeEquiv α).symm
      (gradeEquiv α⁻¹).symm _ ?_
    ext
    change groupRingForm π (MonoidAlgebra.single α 1) (MonoidAlgebra.single α⁻¹ 1) = 1 * 1
    rw [groupRingForm_single, if_pos (mul_inv_cancel α)]

/-- The conjugation action on a basis multiple: `φ_β(c α) = c β α β⁻¹`. -/
theorem action_single (β α : π) (c : ℂ) :
    groupAlgebraAction ℂ ℂ π β (MonoidAlgebra.single α c) =
      MonoidAlgebra.single (β * α * β⁻¹) c := by
  simp [groupAlgebraAction, MulAut.conj_apply]

/-- Coefficients of `φ_β(x)`. -/
theorem action_coeff (β : π) (x : MonoidAlgebra ℂ π) (u : π) :
    (groupAlgebraAction ℂ ℂ π β x).coeff u = x.coeff (β⁻¹ * u * β) := by
  simp [groupAlgebraAction, MulAut.conj_symm_apply]

/-- The trace of an endomorphism of the line `Lα` acting as the scalar `k` is `k`. -/
theorem projectiveTrace_grade (α : π) (k : ℂ)
    [Module.Finite ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α)]
    [Module.Projective ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α)]
    (f : MonoidAlgebra.grade ℂ (A := ℂ) π α →ₗ[ℂ] MonoidAlgebra.grade ℂ (A := ℂ) π α)
    (hf : f = k • LinearMap.id) :
    LinearMap.projectiveTrace ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α) f = k := by
  rw [LinearMap.projectiveTrace, ← LinearMap.trace_eq_contract', hf, map_smul,
    LinearMap.trace_id, finrank_grade, Nat.cast_one, smul_eq_mul, mul_one]

/-- `ℂ[π]` with the conjugation action is a crossed π-algebra (Turaev, §3.2). -/
theorem isCrossedGroupAlgebra :
    IsCrossedGroupAlgebra (MonoidAlgebra.grade ℂ (A := ℂ) π) (groupRingForm π)
      (groupAlgebraAction ℂ ℂ π) where
  toIsGroupGradedFrobenius := isGroupGradedFrobenius
  map_mem β α x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [action_single]
    exact LinearMap.mem_range.2 ⟨c, rfl⟩
  form_map β a b := by
    rw [groupRingForm_apply, groupRingForm_apply, ← map_mul, action_coeff]
    simp
  map_eq_self β x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [action_single, mul_inv_cancel_right]
  map_mul_eq α β x y hx hy := by
    obtain ⟨a, rfl⟩ := exists_eq_single hx
    obtain ⟨b, rfl⟩ := exists_eq_single hy
    rw [action_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      inv_mul_cancel_right, mul_comm a b]
  trace_eq α β c hc _ _ _ _ h₁ h₂ := by
    obtain ⟨k, rfl⟩ := exists_eq_single hc
    rw [projectiveTrace_grade α k _ ?_, projectiveTrace_grade β k _ ?_]
    · ext ⟨x, hx⟩ : 1
      obtain ⟨d, rfl⟩ := exists_eq_single hx
      apply Subtype.ext
      change groupAlgebraAction ℂ ℂ π α⁻¹
          (MonoidAlgebra.single (α * β * α⁻¹ * β⁻¹) k * MonoidAlgebra.single β d) =
        k • MonoidAlgebra.single β d
      rw [MonoidAlgebra.single_mul_single, action_single, MonoidAlgebra.smul_single,
        smul_eq_mul]
      congr 1
      group
    · ext ⟨x, hx⟩ : 1
      obtain ⟨d, rfl⟩ := exists_eq_single hx
      apply Subtype.ext
      change MonoidAlgebra.single (α * β * α⁻¹ * β⁻¹) k *
          groupAlgebraAction ℂ ℂ π β (MonoidAlgebra.single α d) =
        k • MonoidAlgebra.single α d
      rw [action_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single,
        smul_eq_mul]
      congr 1
      group

/-- Coefficients of `ā`: `ā_u = conj a_{u⁻¹}`. -/
theorem groupRingStar_coeff (a : MonoidAlgebra ℂ π) (u : π) :
    (groupRingStar ℂ π a).coeff u = star (a.coeff u⁻¹) :=
  rfl

/-- `(ab)̄ = b̄ ā` for the involution `Σ k_u u ↦ Σ k̄_u u⁻¹` of `ℂ[π]`. -/
theorem groupRingStar_mul (x y : MonoidAlgebra ℂ π) :
    groupRingStar ℂ π (x * y) = groupRingStar ℂ π y * groupRingStar ℂ π x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, mul_add, hx, hx']
  | single u c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [add_mul, mul_add, hy, hy']
    | single v d =>
      rw [MonoidAlgebra.single_mul_single, groupRingStar_single, groupRingStar_single,
        groupRingStar_single, MonoidAlgebra.single_mul_single, mul_inv_rev, star_mul]

/-- The involution `Σ k_u u ↦ Σ k̄_u u⁻¹` is a Hermitian structure on `ℂ[π]` (Turaev, §6.2). -/
theorem isHermitianStructure :
    IsHermitianStructure (MonoidAlgebra.grade ℂ (A := ℂ) π) (groupRingForm π)
      (groupAlgebraAction ℂ ℂ π) (groupRingStar ℂ π) where
  bar_bar a := by
    ext u
    rw [groupRingStar_coeff, groupRingStar_coeff, inv_inv, star_star]
  bar_mul := groupRingStar_mul
  bar_action β a := by
    ext u
    rw [groupRingStar_coeff, action_coeff, action_coeff, groupRingStar_coeff]
    congr 2
    group
  form_bar a b := by
    rw [groupRingForm_apply, ← groupRingStar_mul, groupRingStar_coeff, inv_one,
      ← groupRingForm_apply, isGroupGradedFrobenius.isSymm.eq]
  bar_mem α x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [groupRingStar_single]
    exact LinearMap.mem_range.2 ⟨star c, rfl⟩

/-- `ℂ[D₃]` as an object of `HQ2(D₃)`. -/
def dihedral3Obj : HermitianCrossedGroupAlgebraCat.{0} (DihedralGroup 3) ℂ where
  carrier := MonoidAlgebra ℂ (DihedralGroup 3)
  grading := MonoidAlgebra.grade ℂ (A := ℂ) (DihedralGroup 3)
  form := groupRingForm (DihedralGroup 3)
  action := groupAlgebraAction ℂ ℂ (DihedralGroup 3)
  isCrossed := isCrossedGroupAlgebra
  bar := groupRingStar ℂ (DihedralGroup 3)
  isHermitian := isHermitianStructure

/-- The sign-character twist of `ℂ[π]` as a morphism of crossed π-algebras. -/
def twistCrossedHom (χ : π →* ℤˣ) :
    CrossedGroupAlgebraCat.Hom
      (⟨MonoidAlgebra ℂ π, MonoidAlgebra.grade ℂ (A := ℂ) π, groupRingForm π,
        groupAlgebraAction ℂ ℂ π, isCrossedGroupAlgebra⟩ : CrossedGroupAlgebraCat π ℂ)
      ⟨MonoidAlgebra ℂ π, MonoidAlgebra.grade ℂ (A := ℂ) π, groupRingForm π,
        groupAlgebraAction ℂ ℂ π, isCrossedGroupAlgebra⟩ where
  hom := twist χ
  map_mem α x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [twist_single]
    exact LinearMap.mem_range.2 ⟨_, rfl⟩
  map_form x y := twist_map_form χ x y
  map_action β x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | single u c =>
      rw [action_single, twist_single, twist_single, action_single, map_mul, map_mul,
        sign_inv, mul_comm (χ β), mul_assoc (χ u), Int.units_mul_self, mul_one]

/-- Twisting by a sign character commutes with `Σ k_u u ↦ Σ k̄_u u⁻¹`. -/
theorem twist_bar (χ : π →* ℤˣ) (x : MonoidAlgebra ℂ π) :
    twist χ (groupRingStar ℂ π x) = groupRingStar ℂ π (twist χ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | single u c =>
    rw [groupRingStar_single, twist_single, twist_single, groupRingStar_single, sign_inv,
      star_mul', star_intCast]

end HermitianCrossedGroupAlgebraSanity.GroupRingModel

namespace HermitianCrossedGroupAlgebraSanity

/-- Inhabitant: the complex group ring `ℂ[D₃]` of the (non-abelian) dihedral group of order 6,
graded by `ℂ · α`, with `η(α, β) = δ_{αβ, 1}`, the conjugation action and the involution
`Σ k_u u ↦ Σ k̄_u u⁻¹`, carries a Hermitian structure (Turaev, HQFTs in dimension 2, §6.2).
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
theorem dihedral3_hermitianStructure_prepWitness :
    IsHermitianStructure (MonoidAlgebra.grade ℂ (A := ℂ) (DihedralGroup 3))
      (GroupRingModel.groupRingForm (DihedralGroup 3))
      (groupAlgebraAction ℂ ℂ (DihedralGroup 3)) (groupRingStar ℂ (DihedralGroup 3)) :=
  GroupRingModel.isHermitianStructure

/-- Inhabitant: twisting `ℂ[D₃]` by the sign character, `Σ k_u u ↦ Σ sgn(u) k_u u`, is an
endomorphism of `ℂ[D₃]` in `HQ2(D₃)` (Turaev, HQFTs in dimension 2, §6.1–6.2); it is not the
identity (`dihedral3Hom_prepWitness_ne_id`).
Catalogue: qt-def-category-of-hermitian-crossed-pi-algebras-hq2-pi. -/
def dihedral3Hom_prepWitness :
    HermitianCrossedGroupAlgebraCat.Hom GroupRingModel.dihedral3Obj
      GroupRingModel.dihedral3Obj where
  toHom := GroupRingModel.twistCrossedHom GroupRingModel.dihedral3Sign
  map_bar x := GroupRingModel.twist_bar GroupRingModel.dihedral3Sign x

/-- The sign twist of `ℂ[D₃]` is not the identity: it sends the reflection `s` to `-s`.
Catalogue: qt-def-category-of-hermitian-crossed-pi-algebras-hq2-pi. -/
theorem dihedral3Hom_prepWitness_ne_id : dihedral3Hom_prepWitness.toHom.hom ≠ AlgHom.id ℂ _ := by
  intro h
  have e := congrArg (fun f : MonoidAlgebra ℂ (DihedralGroup 3) →ₐ[ℂ] _ =>
    (f (MonoidAlgebra.single (DihedralGroup.sr 0) 1)).coeff (DihedralGroup.sr 0)) h
  change (GroupRingModel.twist GroupRingModel.dihedral3Sign
    (MonoidAlgebra.single (DihedralGroup.sr 0) 1)).coeff _ = _ at e
  rw [GroupRingModel.twist_single] at e
  change (MonoidAlgebra.single (DihedralGroup.sr 0) ((1 : ℂ) * (((-1 : ℤˣ) : ℤ) : ℂ))).coeff
      (DihedralGroup.sr (0 : ZMod 3)) =
    (MonoidAlgebra.single (DihedralGroup.sr 0) (1 : ℂ)).coeff (DihedralGroup.sr 0) at e
  norm_num [MonoidAlgebra.coeff_single] at e

end HermitianCrossedGroupAlgebraSanity

