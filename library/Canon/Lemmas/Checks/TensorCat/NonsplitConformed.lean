/-
Real representations of a cyclic group: a pre-modular category with a simple object whose
endomorphisms are not scalars.
-/
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Pre-modular categories over the real numbers

Crane, Kauffman and Yetter call an object simple when its endomorphisms form a line, and a category
semisimple when its objects are sums of such objects. A pre-modular category in the sense of the
library has this property over an algebraically closed field. Over the real numbers it may fail, and
the values `a₊`, `a₋`, `b` and `N` of the three authors do not show it.

* `premodularDim_refl_pos`, `gaussSum_refl`, `finsum_sMatrix_refl`: for a symmetric fusion category
  over `ℝ` with the trivial twist, `a₊ = a₋ = N > 0` and `b = N²`.
* `rootPlane`: the plane on which the fourth roots of unity act by multiplication, a simple real
  representation with multiplication by `I` as an endomorphism.
* `not_isSimpleObject_rootPlane`: its endomorphisms are not the scalars.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace Checks.NonsplitConformed

section Symmetric

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C] [MonoidalCategory C]
  [SymmetricCategory C] [RightRigidCategory C]

/-- The sum `N` of the squares of the dimensions of a symmetric fusion category over the real
numbers is positive, for the trivial twist. -/
theorem premodularDim_refl_pos (hF : IsFusion ℝ C) : 0 < premodularDim ℝ (Iso.refl (𝟭 C)) := by
  have hP := isPremodular_refl_of_symmetric ℝ hF
  have := SimpleClass.finite_of_isFiniteAbelian ℝ C
  have := Fintype.ofFinite (SimpleClass C)
  have hs1 := IsFusion.simple_unit ℝ C
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℝ (C := C)
  rw [hP.premodularDim_eq_sum ℝ]
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨SimpleClass.unit ℝ C, Finset.mem_univ _, ?_⟩
  rw [ribbonScalarDim_eq_of_iso ℝ _ e, hP.2.1.ribbonScalarDim_unit ℝ (id_nonzero (𝟙_ C))]
  norm_num

/-- The Gauss sums of a symmetric fusion category over the real numbers with the trivial twist are
`N`. -/
theorem gaussSum_refl (hF : IsFusion ℝ C) (ε : ℤˣ) :
    gaussSum ℝ (Iso.refl (𝟭 C)) ε = premodularDim ℝ (Iso.refl (𝟭 C)) := by
  have hP := isPremodular_refl_of_symmetric ℝ hF
  have := SimpleClass.finite_of_isFiniteAbelian ℝ C
  have := Fintype.ofFinite (SimpleClass C)
  have h1 : ∀ a : SimpleClass C, twistScalar ℝ (Iso.refl (𝟭 C)) a.out = 1 := fun a =>
    endScalar_id ℝ (id_nonzero a.out)
  rw [hP.gaussSum_eq_sum ℝ, hP.premodularDim_eq_sum ℝ]
  simp only [h1, one_zpow, one_mul]

/-- The sum `∑ dim(s) dim(t) S_{s,t}` of a symmetric fusion category over the real numbers with the
trivial twist is `N²`. -/
theorem finsum_sMatrix_refl (hF : IsFusion ℝ C) :
    ∑ᶠ p : SimpleClass C × SimpleClass C, ribbonScalarDim ℝ (Iso.refl (𝟭 C)) p.1.out *
      ribbonScalarDim ℝ (Iso.refl (𝟭 C)) p.2.out * sMatrix ℝ (Iso.refl (𝟭 C)) p.1 p.2 =
        premodularDim ℝ (Iso.refl (𝟭 C)) ^ 2 := by
  have hP := isPremodular_refl_of_symmetric ℝ hF
  have := SimpleClass.finite_of_isFiniteAbelian ℝ C
  have := Fintype.ofFinite (SimpleClass C)
  have hS : ∀ a b : SimpleClass C, sMatrix ℝ (Iso.refl (𝟭 C)) a b =
      ribbonScalarDim ℝ (Iso.refl (𝟭 C)) a.out * ribbonScalarDim ℝ (Iso.refl (𝟭 C)) b.out :=
    fun a b => endScalar_sPairing_refl_of_symmetric ℝ (IsTensor.unit_end (k := ℝ) (C := C)) _ _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, hP.premodularDim_eq_sum ℝ, sq,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hS]
  ring

end Symmetric

/-- The plane `ℂ`, as a real representation of the group of fourth roots of unity, which acts by
multiplication. -/
def rootPlane : FDRep ℝ (rootsOfUnity 4 ℂ) :=
  FDRep.of (V := ℂ) (((Algebra.lmul ℝ ℂ : ℂ →ₐ[ℝ] Module.End ℝ ℂ) : ℂ →* Module.End ℝ ℂ).comp
    ((Units.coeHom ℂ).comp (rootsOfUnity 4 ℂ).subtype))

/-- The real plane on which the fourth roots of unity act by multiplication is simple: a subspace
that is closed under multiplication by `I` and not zero is everything. -/
theorem simple_rootPlane : Simple rootPlane where
  mono_isIso_iff_nonzero {Y} f hf := by
    refine ⟨fun h h0 => ?_, fun h0 => fdRep_isIso_of_bijective f
      ⟨fdRep_injective_of_mono f, fun w => ?_⟩⟩
    · have h1 : 𝟙 rootPlane = 0 := (IsIso.inv_hom_id f).symm.trans
        ((congrArg (inv f ≫ ·) h0).trans Limits.comp_zero)
      exact one_ne_zero (α := ℂ) (congrArg (fun g => fdRepLin g (1 : ℂ)) h1)
    · let l : Y →ₗ[ℝ] ℂ := fdRepLin f
      let ζ : rootsOfUnity 4 ℂ := Complex.isPrimitiveRoot_I.toRootsOfUnity
      obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h0 (fdRepLin_injective (LinearMap.ext hcon))
      have hc : l (Y.ρ ζ y) = Complex.I * l y := congrArg (fun g => g.hom.hom y) (f.comm ζ)
      let w' : ℂ := w
      let z : ℂ := w' / l y
      refine ⟨z.re • y + z.im • Y.ρ ζ y, ?_⟩
      change l _ = w'
      rw [map_add, map_smul, map_smul, hc, Complex.real_smul, Complex.real_smul, ← mul_assoc,
        ← add_mul, Complex.re_add_im]
      exact div_mul_cancel₀ _ hy

/-- Multiplication by `I`, as an endomorphism of the plane. -/
def turn : rootPlane ⟶ rootPlane where
  hom := fgModuleCatHomOfLinearMap (V := rootPlane.V) (W := rootPlane.V)
    (rootPlane.ρ Complex.isPrimitiveRoot_I.toRootsOfUnity)
  comm g := by
    ext z
    exact mul_left_comm (Complex.I : ℂ) ((g : ℂˣ) : ℂ) z

/-- The endomorphisms of the plane are not the real scalars: multiplication by `I` is not a real
multiple of the identity. -/
theorem not_isSimpleObject_rootPlane : ¬ IsSimpleObject ℝ rootPlane := by
  intro h
  obtain ⟨a, ha⟩ := h.2 turn
  have h1 : (a : ℂ) * 1 = Complex.I * 1 := congrArg (fun g => fdRepLin g (1 : ℂ)) ha
  have h2 := congrArg Complex.im h1
  simp at h2

/-- The real representations of the group of fourth roots of unity are a fusion category. -/
theorem isFusion_fdRep : IsFusion ℝ (FDRep ℝ (rootsOfUnity 4 ℂ)) := by
  have : NeZero (Nat.card (rootsOfUnity 4 ℂ) : ℝ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  exact fdRep_isFusion ℝ (rootsOfUnity 4 ℂ)

end Checks.NonsplitConformed
