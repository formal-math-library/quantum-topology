/-
Complete flatness implies flatness modulo the ideal.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RingHom.Flat

/-!
# Complete flatness and flatness modulo the ideal

Let `J` be an ideal of `A` and `M` an `A`-module.  If `Tor₁(M, N) = 0` for every module `N` that
`J` kills, then tensoring with `M` keeps injective maps between such modules injective.  For a ring
map `f : A → B` with this property, `A / J → B / J B` is therefore flat.
-/

open CategoryTheory Limits MonoidalCategory TensorProduct

universe u

namespace ComplementaryLemmas

private theorem lTensor_rTensor_apply {A X Y Z W : Type*} [CommRing A]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W] [Module A X] [Module A Y]
    [Module A Z] [Module A W] (a : X →ₗ[A] Y) (b : Z →ₗ[A] W) (x : X ⊗[A] Z) :
    b.lTensor Y (a.rTensor Z x) = a.rTensor W (b.lTensor X x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- Let `P₂ → P₁ → P₀ → M → 0` be a complex of modules, exact at `P₀` and at `M`, with `P₀` flat,
and `N' → N → N'' → 0` exact with `N' → N` injective.  If the complex tensored with `N''` is exact
at `P₁`, then `M ⊗ N' → M ⊗ N` is injective. -/
theorem lTensor_injective_of_exact {A P₂ P₁ P₀ M N' N N'' : Type*} [CommRing A]
    [AddCommGroup P₂] [AddCommGroup P₁] [AddCommGroup P₀] [AddCommGroup M] [AddCommGroup N']
    [AddCommGroup N] [AddCommGroup N''] [Module A P₂] [Module A P₁] [Module A P₀] [Module A M]
    [Module A N'] [Module A N] [Module A N''] [Module.Flat A P₀]
    {d₂ : P₂ →ₗ[A] P₁} {d₁ : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] M} (hd : d₁ ∘ₗ d₂ = 0)
    (hex : Function.Exact d₁ π) (hπ : Function.Surjective π)
    {g : N' →ₗ[A] N} {q : N →ₗ[A] N''} (hg : Function.Injective g) (hgq : Function.Exact g q)
    (hq : Function.Surjective q)
    (h : Function.Exact (d₂.rTensor N'') (d₁.rTensor N'')) :
    Function.Injective (g.lTensor M) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N' hπ x
  rw [lTensor_rTensor_apply] at hx
  obtain ⟨z, hz⟩ := (rTensor_exact N hex hπ _).1 hx
  have hqz : d₁.rTensor N'' (q.lTensor P₁ z) = 0 := by
    rw [← lTensor_rTensor_apply, hz, (lTensor_exact P₀ hgq hq).apply_apply_eq_zero]
  obtain ⟨w'', hw''⟩ := (h _).1 hqz
  obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective P₂ hq w''
  rw [← lTensor_rTensor_apply, ← sub_eq_zero, ← map_sub] at hw''
  obtain ⟨v, hv⟩ := (lTensor_exact P₁ hgq hq _).1 hw''
  have hv' : g.lTensor P₀ (d₁.rTensor N' v) = - g.lTensor P₀ y := by
    rw [lTensor_rTensor_apply, hv, map_sub, hz, ← LinearMap.comp_apply (d₁.rTensor N),
      ← LinearMap.rTensor_comp, hd, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_sub]
  rw [← map_neg] at hv'
  have hy := Module.Flat.lTensor_preserves_injective_linearMap (M := P₀) g hg hv'
  rw [← neg_neg y, ← hy, map_neg, (rTensor_exact N' hex hπ).apply_apply_eq_zero, neg_zero]

/-- If `Tor₁(M, N / N') = 0`, then `M ⊗ N' → M ⊗ N` is injective, for an injective map `N' → N`. -/
theorem lTensor_injective_of_isZero_tor {A : Type u} [CommRing A] (M : ModuleCat.{u} A)
    {N' N : Type u} [AddCommGroup N'] [AddCommGroup N] [Module A N'] [Module A N]
    (g : N' →ₗ[A] N) (hg : Function.Injective g)
    (h : IsZero (((Tor' (ModuleCat.{u} A) 1).obj M).obj
      (ModuleCat.of A (N ⧸ LinearMap.range g)))) :
    Function.Injective (g.lTensor M) := by
  let P := projectiveResolution M
  let N'' := ModuleCat.of A (N ⧸ LinearMap.range g)
  have : Module.Flat A (P.complex.X 0) :=
    have := (IsProjective.iff_projective (R := A) (P.complex.X 0)).2 (P.projective 0)
    inferInstance
  have hex : Function.Exact (P.complex.d 1 0).hom (P.π.f 0).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 P.exact₀
  have hπ : Function.Surjective (P.π.f 0).hom := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hd : (P.complex.d 1 0).hom ∘ₗ (P.complex.d 2 1).hom = 0 := by
    rw [← ModuleCat.hom_comp, P.complex.d_comp_d, ModuleCat.hom_zero]
  have hT : (((tensoringRight (ModuleCat.{u} A)).obj N'').mapHomologicalComplex _ |>.obj
      P.complex).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact h.of_iso (P.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} A)).obj N'') 1).symm
  have hT' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)).1 hT)
  exact lTensor_injective_of_exact hd hex hπ hg (LinearMap.exact_map_mkQ_range g)
    (Submodule.mkQ_surjective _) hT'

/-- For an `A`-algebra `B` and a module `N` that `J` kills, `B ⊗ N → (B / J B) ⊗ N` is injective. -/
private theorem rTensor_mkQ_injective {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (J : Ideal A) (hN : ∀ a ∈ J, ∀ x : N, a • x = 0) :
    Function.Injective
      ((Ideal.Quotient.mkₐ A (J.map (algebraMap A B))).toLinearMap.rTensor N) := by
  have hJ (t : B) (ht : t ∈ J.map (algebraMap A B)) (n : N) : t ⊗ₜ[A] n = 0 := by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, ha, rfl⟩ := ht
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul, hN a ha, tmul_zero]
    | zero => exact zero_tmul _ _
    | add s t _ _ hs ht => rw [add_tmul, hs, ht, add_zero]
    | smul b t _ ht =>
      rw [smul_eq_mul, ← LinearMap.mulLeft_apply (R := A), ← LinearMap.rTensor_tmul, ht, map_zero]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := (rTensor_exact N (f := ((J.map (algebraMap A B)).restrictScalars A).subtype)
    (fun b => by simp [Ideal.Quotient.eq_zero_iff_mem]) Ideal.Quotient.mk_surjective x).1 hx
  clear hx
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul t n => exact hJ t t.2 n
  | add y z hy hz => rw [map_add, hy, hz, add_zero]

/-- If `B` is an `A`-algebra with `Tor₁(B, N) = 0` for every `A`-module `N` that the ideal `J`
kills, then `A / J → B / J B` is flat. -/
theorem quotientMap_flat_of_isZero_tor {A B : Type u} [CommRing A] [CommRing B] (J : Ideal A)
    (f : A →+* B)
    (h : letI : Algebra A B := f.toAlgebra
      ∀ N : ModuleCat.{u} A, (∀ a ∈ J, ∀ x : N, a • x = 0) →
        IsZero (((Tor' (ModuleCat.{u} A) 1).obj (ModuleCat.of A B)).obj N)) :
    (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).Flat := by
  let : Algebra A B := f.toAlgebra
  let : Algebra (A ⧸ J) (B ⧸ J.map f) :=
    (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).toAlgebra
  have : IsScalarTower A (A ⧸ J) (B ⧸ J.map f) := .of_algebraMap_eq fun _ => rfl
  refine Module.Flat.iff_lTensor_preserves_injective_linearMap.2 fun N' N _ _ _ _ g hg => ?_
  let : Module A N' := Module.compHom N' (Ideal.Quotient.mk J)
  let : Module A N := Module.compHom N (Ideal.Quotient.mk J)
  have : IsScalarTower A (A ⧸ J) N' := ⟨fun a b x => mul_smul (Ideal.Quotient.mk J a) b x⟩
  have : IsScalarTower A (A ⧸ J) N := ⟨fun a b x => mul_smul (Ideal.Quotient.mk J a) b x⟩
  have hN (a : A) (ha : a ∈ J) (x : N) : a • x = 0 := by
    change Ideal.Quotient.mk J a • x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul]
  have hinj := lTensor_injective_of_isZero_tor (ModuleCat.of A B) (g.restrictScalars A) hg (h _
    fun a ha x => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, hN a ha, map_zero])
  have hcomp (X : Type u) [AddCommGroup X] [Module A X] [Module (A ⧸ J) X]
      [IsScalarTower A (A ⧸ J) X] : TensorProduct.CompatibleSMul A (A ⧸ J) (B ⧸ J.map f) X :=
    .of_algebraMap_surjective _ _ Ideal.Quotient.mk_surjective
  let e (X : Type u) [AddCommGroup X] [Module A X] [Module (A ⧸ J) X] [IsScalarTower A (A ⧸ J) X] :=
    equivOfCompatibleSMul A (A ⧸ J) A (B ⧸ J.map f) X
  let q := (Ideal.Quotient.mkₐ A (J.map f)).toLinearMap
  have he (y : B ⊗[A] N') : e N (g.lTensor (B ⧸ J.map f) ((e N').symm (q.rTensor N' y))) =
      q.rTensor N ((g.restrictScalars A).lTensor B y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective N' (g := q) Ideal.Quotient.mk_surjective (e N' x)
  rw [← (e N').symm_apply_apply x, ← hy] at hx ⊢
  have := he y
  rw [hx, map_zero] at this
  rw [hinj ((rTensor_mkQ_injective J hN this.symm).trans (map_zero _).symm), map_zero, map_zero]

end ComplementaryLemmas
