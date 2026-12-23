import Canon.CategoryTheory.Abelian.Decomposition
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

universe v u

namespace CategoryTheory

open Limits ZeroObject

/-- `ℚ` is not a zero object of `ModuleCat ℚ`. (Helper.) -/
lemma not_isZero_moduleCat_rat : ¬ IsZero (ModuleCat.of ℚ ℚ) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact not_subsingleton ℚ

/-- The constant family `ℚ` indexed by `ℕ` is not finitely supported, so is not an object of the
direct sum `⊕_{n ∈ ℕ} Vec_ℚ`. Catalogue: qt-con-direct-sum-of-categories. -/
theorem not_finiteSupport_const_rat :
    ¬ Pi.finiteSupport (fun _ : ℕ => ModuleCat.{0} ℚ) (fun _ => ModuleCat.of ℚ ℚ) := by
  intro h
  have h' : ({n : ℕ | ¬ IsZero (ModuleCat.of ℚ ℚ)}).Finite := h
  rw [Set.eq_univ_of_forall (fun _ => not_isZero_moduleCat_rat)] at h'
  exact Set.infinite_univ h'

/-- The family `ℚ` in degree `0` and `0` elsewhere is finitely supported, so is an object of
`⊕_{n ∈ ℕ} Vec_ℚ`. Catalogue: qt-con-direct-sum-of-categories. -/
theorem finiteSupport_single_rat :
    Pi.finiteSupport (fun _ : ℕ => ModuleCat.{0} ℚ)
      (fun n => if n = 0 then ModuleCat.of ℚ ℚ else 0) := by
  refine (Set.finite_singleton 0).subset fun n hn => ?_
  have hn' : ¬ IsZero (if n = 0 then ModuleCat.of ℚ ℚ else (0 : ModuleCat.{0} ℚ)) := hn
  by_contra h
  rw [Set.mem_singleton_iff] at h
  rw [if_neg h] at hn'
  exact hn' (isZero_zero _)

/-- Over a finite index set every family is finitely supported: the direct sum is the whole
product category. Catalogue: qt-con-direct-sum-of-categories. -/
theorem finiteSupport_of_finite {I : Type} [Finite I] (C : I → Type u) [∀ i, Category.{v} (C i)]
    (X : ∀ i, C i) : Pi.finiteSupport C X :=
  Set.toFinite _

/-- In `⊕_{n ∈ ℕ} Vec_ℚ` (preadditive through `Preadditive.pi`) morphisms add componentwise:
`(f + g)_n = f_n + g_n`. Catalogue: qt-con-direct-sum-of-categories. -/
theorem directSumCategory_add_hom_apply {X Y : DirectSumCategory (fun _ : ℕ => ModuleCat.{0} ℚ)}
    (f g : X ⟶ Y) (n : ℕ) : (f + g).hom n = f.hom n + g.hom n :=
  rfl

/-- In `⊕_{n ∈ ℕ} Vec_ℚ` the zero morphism is zero in every component.
Catalogue: qt-con-direct-sum-of-categories. -/
theorem directSumCategory_zero_hom_apply (X Y : DirectSumCategory (fun _ : ℕ => ModuleCat.{0} ℚ))
    (n : ℕ) : (0 : X ⟶ Y).hom n = 0 :=
  rfl

/-- A component of a zero object of `C₁ × C₂` is a zero object. (Helper.) -/
lemma isZero_fst_of_isZero {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    {P : C₁ × C₂} (h : IsZero P) : IsZero P.1 where
  unique_to c := ⟨⟨⟨(h.to_ (c, P.2)).1⟩, fun f =>
    congrArg (fun g : P ⟶ (c, P.2) => g.1)
      (h.eq_of_src (X := P) (Y := (c, P.2)) (f, 𝟙 P.2) (h.to_ (c, P.2)))⟩⟩
  unique_from c := ⟨⟨⟨(h.from_ (c, P.2)).1⟩, fun f =>
    congrArg (fun g : (c, P.2) ⟶ P => g.1)
      (h.eq_of_tgt (X := P) (Y := (c, P.2)) (f, 𝟙 P.2) (h.from_ (c, P.2)))⟩⟩

/-- A component of a zero object of `C₁ × C₂` is a zero object. (Helper.) -/
lemma isZero_snd_of_isZero {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    {P : C₁ × C₂} (h : IsZero P) : IsZero P.2 where
  unique_to c := ⟨⟨⟨(h.to_ (P.1, c)).2⟩, fun f =>
    congrArg (fun g : P ⟶ (P.1, c) => g.2)
      (h.eq_of_src (X := P) (Y := (P.1, c)) (𝟙 P.1, f) (h.to_ (P.1, c)))⟩⟩
  unique_from c := ⟨⟨⟨(h.from_ (P.1, c)).2⟩, fun f =>
    congrArg (fun g : (P.1, c) ⟶ P => g.2)
      (h.eq_of_tgt (X := P) (Y := (P.1, c)) (𝟙 P.1, f) (h.from_ (P.1, c)))⟩⟩

/-- A nonzero category with a zero object in which any two nonzero objects have at least two
morphisms between them is indecomposable. Catalogue: qt-def-indecomposable-abelian-category. -/
theorem isIndecomposableCategory_of_not_subsingleton {C : Type u} [Category.{v} C] (Z : C)
    (hZ : IsZero Z) (h₀ : ¬ ∀ X : C, IsZero X)
    (h : ∀ X Y : C, ¬ IsZero X → ¬ IsZero Y → ¬ Subsingleton (X ⟶ Y)) :
    IsIndecomposableCategory C := by
  refine ⟨h₀, fun C₁ C₂ _ _ F _ => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := hc
  have hFZ : IsZero (F.obj Z) :=
    IsZero.of_full_of_faithful_of_isZero F.inv _ (hZ.of_iso (F.asEquivalence.unitIso.app Z).symm)
  have hz₁ := isZero_fst_of_isZero hFZ
  have hz₂ := isZero_snd_of_isZero hFZ
  refine h (F.inv.obj (a₁, (F.obj Z).2)) (F.inv.obj ((F.obj Z).1, a₂))
    (fun hP => ha₁ (isZero_fst_of_isZero (IsZero.of_full_of_faithful_of_isZero F.inv _ hP)))
    (fun hQ => ha₂ (isZero_snd_of_isZero (IsZero.of_full_of_faithful_of_isZero F.inv _ hQ))) ?_
  have : Subsingleton ((a₁, (F.obj Z).2) ⟶ ((F.obj Z).1, a₂)) :=
    ⟨fun f g => Prod.hom_ext (hz₁.eq_of_tgt _ _) (hz₂.eq_of_src _ _)⟩
  exact (Functor.FullyFaithful.ofFullyFaithful F.inv).homEquiv.symm.subsingleton

/-- `Vec_ℚ` is indecomposable. Catalogue: qt-def-indecomposable-abelian-category. -/
theorem isIndecomposableCategory_moduleCat_rat :
    IsIndecomposableCategory (ModuleCat.{0} ℚ) := by
  refine isIndecomposableCategory_of_not_subsingleton 0 (isZero_zero _)
    (fun h => not_isZero_moduleCat_rat (h _)) fun X Y hX hY hs => ?_
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hX hY
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hx
  have := congrArg (fun g : X ⟶ Y => g.hom x)
    (@Subsingleton.elim _ hs (ModuleCat.ofHom (f.smulRight y)) 0)
  simp only [ModuleCat.hom_ofHom, LinearMap.smulRight_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply, smul_eq_zero] at this
  exact this.elim hf hy

/-- The zero category (the zero objects of `Vec_ℚ`) is not indecomposable.
Catalogue: qt-def-indecomposable-abelian-category. -/
theorem not_isIndecomposableCategory_isZero :
    ¬ IsIndecomposableCategory
      (ObjectProperty.FullSubcategory fun X : ModuleCat.{0} ℚ => IsZero X) :=
  fun h => h.1 fun X => IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X X.property

/-- `Vec_ℚ × Vec_ℚ` is not indecomposable. Catalogue: qt-def-indecomposable-abelian-category. -/
theorem not_isIndecomposableCategory_prod :
    ¬ IsIndecomposableCategory (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) := fun h =>
  (h.2 _ _ (𝟭 _)).elim (fun h₁ => not_isZero_moduleCat_rat (h₁ _))
    (fun h₂ => not_isZero_moduleCat_rat (h₂ _))

/-- For the subcategory of zero objects of `Vec_ℚ`, `χ(0) = 1`.
Catalogue: qt-not-characteristic-function-k-of-a-subcategory. -/
theorem charFun_isZero_zero :
    ObjectProperty.charFun (fun X : ModuleCat.{0} ℚ => IsZero X) ℤ 0 = 1 :=
  Set.indicator_of_mem (isZero_zero (ModuleCat.{0} ℚ)) 1

/-- For the subcategory of zero objects of `Vec_ℚ`, `χ(ℚ) = 0`.
Catalogue: qt-not-characteristic-function-k-of-a-subcategory. -/
theorem charFun_isZero_rat :
    ObjectProperty.charFun (fun X : ModuleCat.{0} ℚ => IsZero X) ℤ (ModuleCat.of ℚ ℚ) = 0 :=
  Set.indicator_of_notMem not_isZero_moduleCat_rat 1

section KernelCokernelFactorisation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every morphism of an abelian category has a canonical decomposition (kernel, coimage = image,
cokernel). Catalogue: qt-def-canonical-decomposition. -/
theorem nonempty_kernelCokernelFactorisation {X Y : C} (φ : X ⟶ Y) :
    Nonempty (KernelCokernelFactorisation φ) := by
  have k_comp_i : kernel.ι φ ≫ Abelian.factorThruImage φ = 0 := by
    rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp]
  have hs : IsLimit (KernelFork.ofι (kernel.ι φ) k_comp_i) :=
    KernelFork.isLimitOfIsLimitOfIff' (kernelIsKernel φ) (Abelian.factorThruImage φ)
      fun W ψ => by
        conv_lhs => rw [← Abelian.image.fac φ, ← Category.assoc]
        exact ⟨fun h => by rwa [← cancel_mono (Abelian.image.ι φ), zero_comp],
          fun h => by rw [h, zero_comp]⟩
  exact ⟨⟨kernel φ, kernel.ι φ, Abelian.image φ, Abelian.factorThruImage φ, Abelian.image.ι φ,
    cokernel φ, cokernel.π φ, Abelian.image.fac φ, kernel.condition φ, cokernel.condition φ,
    k_comp_i, kernel.condition _, kernelIsKernel φ, cokernelIsCokernel φ,
    Abelian.epiIsCokernelOfKernel _ hs, kernelIsKernel _⟩⟩

/-- In a canonical decomposition of the zero morphism, `k` and `c` are isomorphisms and the image
`I` is a zero object. Catalogue: qt-def-canonical-decomposition. -/
theorem KernelCokernelFactorisation.zero {X Y : C}
    (d : KernelCokernelFactorisation (0 : X ⟶ Y)) :
    IsIso d.k ∧ IsIso d.c ∧ IsZero d.I := by
  have : IsIso d.k := KernelFork.IsLimit.isIso_ι _ d.isLimitK rfl
  have : IsIso d.c := CokernelCofork.IsColimit.isIso_π _ d.isColimitQ rfl
  exact ⟨inferInstance, inferInstance, KernelFork.IsLimit.isZero_of_mono d.isLimitI⟩

/-- A canonical decomposition determines its morphism: if the `(I, i, j)` parts of canonical
decompositions of `φ` and `ψ` agree up to an isomorphism, then `φ = ψ`.
Catalogue: qt-def-canonical-decomposition. -/
theorem KernelCokernelFactorisation.eq_of_iso {X Y : C} {φ ψ : X ⟶ Y}
    (d : KernelCokernelFactorisation φ) (d' : KernelCokernelFactorisation ψ) (e : d.I ≅ d'.I)
    (hi : d.i ≫ e.hom = d'.i) (hj : e.hom ≫ d'.j = d.j) : φ = ψ := by
  rw [← d.fac, ← d'.fac, ← hi, ← hj, Category.assoc]

end KernelCokernelFactorisation

/-- The projection `ℚ² ⟶ ℚ²`, `(a, b) ↦ (a, 0)`, in `Vec_ℚ`: a morphism with nonzero kernel,
image and cokernel. (Helper.) -/
noncomputable abbrev fstRat : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  ModuleCat.ofHom ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))

/-- The projection `fstRat` is neither zero, nor injective, nor surjective: its image, kernel and
cokernel are all nonzero. (Helper.) -/
theorem fstRat_nondegenerate :
    fstRat ≠ 0 ∧ ¬ Function.Injective fstRat.hom ∧ ¬ Function.Surjective fstRat.hom := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun g : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) =>
      ((g.hom (1, 0) : ℚ × ℚ)).1) h
    simp at this
  · have := @h (0, 1) (0, 0) (by simp)
    simp at this
  · obtain ⟨x, hx⟩ := h (0, 1)
    have := congrArg (fun p : ℚ × ℚ => p.2) hx
    simp at this

/-- A canonical decomposition `K → ℚ² → I → ℚ² → Q` of the projection `(a, b) ↦ (a, 0)` of
`Vec_ℚ` (kernel, image and cokernel all `ℚ`, up to isomorphism): EGNO's Definition 1.3.1 on a
concrete morphism of the abelian category of `ℚ`-vector spaces.
Catalogue: qt-def-canonical-decomposition. -/
noncomputable def kcFactorisationFstRat : KernelCokernelFactorisation fstRat :=
  (nonempty_kernelCokernelFactorisation fstRat).some

end CategoryTheory
