import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Subschemes of an affine space of infinite dimension

A subscheme of an affine space of infinite dimension that is locally of finite type over the base
field is not dense.

## Main results

* `MvPolynomial.not_finiteType_away`: no localization of a polynomial ring in infinitely many
  variables at a nonzero polynomial is of finite type over the field of coefficients.
* `ComplementaryLemmas.not_dense_range_of_locallyOfFiniteType`: subschemes locally of finite type.
-/

universe u

open AlgebraicGeometry CategoryTheory

/-- No localization of a polynomial ring in infinitely many variables at a nonzero polynomial is of
finite type over the field of coefficients. -/
theorem MvPolynomial.not_finiteType_away {k σ B : Type*} [Field k] [Infinite σ] [CommRing B]
    [Algebra k B] [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
    {f : MvPolynomial σ k} (hf : f ≠ 0) [IsLocalization.Away f B] : ¬ Algebra.FiniteType k B := by
  classical
  rintro ⟨s, hs⟩
  choose n a ha using IsLocalization.Away.surj (S := B) f
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (f.vars ∪ s.biUnion fun b => (a b).vars)
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hm
  let τ : MvPolynomial σ k →ₐ[k] B :=
    aeval fun i => algebraMap (MvPolynomial σ k) B (X i) + if i = m then 1 else 0
  have hτ (p : MvPolynomial σ k) (hp : m ∉ p.vars) : τ p = algebraMap _ B p :=
    hom_congr_vars (f₁ := τ.toRingHom) (f₂ := algebraMap _ B)
      (RingHom.ext fun c => (τ.commutes c).trans (IsScalarTower.algebraMap_apply ..))
      (fun i hi _ => by simp [τ, ne_of_mem_of_not_mem hi hp]) rfl
  have hu := IsLocalization.Away.algebraMap_isUnit (S := B) f
  let T : B →ₐ[k] B := IsLocalization.liftAlgHom (M := .powers f) (f := τ) fun y => by
    obtain ⟨_, j, rfl⟩ := y
    rw [map_pow, hτ f hm.1]
    exact hu.pow j
  have hT (p : MvPolynomial σ k) : T (algebraMap _ B p) = τ p := by simp [T]
  have hT' : T = AlgHom.id k B := AlgHom.ext_of_adjoin_eq_top hs fun b hb => by
    refine (hu.pow (n b)).mul_right_cancel ?_
    have := congrArg T (ha b)
    rw [map_mul, map_pow, hT, hT, hτ f hm.1, hτ _ (hm.2 b hb), ← ha b] at this
    exact this
  have h1 := hT (X m)
  simp only [hT', AlgHom.coe_id, id_eq, aeval_X, if_true, left_eq_add, τ] at h1
  have := (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hf)).nontrivial
  exact one_ne_zero h1

namespace ComplementaryLemmas

/-- A dense subscheme that is locally of finite type is open. -/
theorem locallyOfFiniteType_coborderRange {X Z S : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    [IsReduced X] (g : X ⟶ S) [LocallyOfFiniteType (i ≫ g)] (h : Dense (Set.range i)) :
    LocallyOfFiniteType (i.coborderRange.ι ≫ g) := by
  have : Surjective i.liftCoborder := ⟨fun x => by
    have hx : x.1 ∈ Set.range i ∪ (closure (Set.range i))ᶜ :=
      coborder_eq_union_closure_compl.subset x.2
    obtain ⟨z, hz⟩ := hx.resolve_right fun hx => hx (h x.1)
    exact ⟨z, Subtype.ext ((congrArg (fun f : Z ⟶ X => f z) i.liftCoborder_ι).trans hz)⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective i.liftCoborder
  have hg : i.coborderRange.ι ≫ g = inv i.liftCoborder ≫ i ≫ g := by
    rw [IsIso.eq_inv_comp, i.liftCoborder_ι_assoc]
  rw [hg]
  infer_instance

/-- A subscheme of an affine space of infinite dimension that is locally of finite type over the
base field is not dense. -/
theorem not_dense_range_of_locallyOfFiniteType {k σ : Type u} [Field k] [Infinite σ]
    {Z : Scheme.{u}} (i : Z ⟶ Spec (.of (MvPolynomial σ k))) [IsImmersion i]
    [LocallyOfFiniteType (i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k))))] :
    ¬ Dense (Set.range i) := by
  intro h
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k)))
  have hU : LocallyOfFiniteType (i.coborderRange.ι ≫ g) := locallyOfFiniteType_coborderRange i g h
  obtain ⟨x, hx⟩ : (i.coborderRange : Set (Spec (.of (MvPolynomial σ k)))).Nonempty :=
    dense_coborder.nonempty
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx i.coborderRange.2
  let j : Spec (.of (Localization.Away f)) ⟶ Spec (.of (MvPolynomial σ k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial σ k) (Localization.Away f)))
  have hj : IsOpenImmersion j := inferInstance
  let j' : Spec (.of (Localization.Away f)) ⟶ i.coborderRange :=
    IsOpenImmersion.lift i.coborderRange.ι j (by
      rw [Scheme.Opens.range_ι]
      exact (PrimeSpectrum.localization_away_comap_range _ f).subset.trans hf)
  have hj' : j' ≫ i.coborderRange.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (j' ≫ i.coborderRange.ι) := hj' ▸ hj
  have : IsOpenImmersion j' := .of_comp j' i.coborderRange.ι
  have h1 : LocallyOfFiniteType (j ≫ g) := by
    rw [← hj', Category.assoc]
    infer_instance
  refine MvPolynomial.not_finiteType_away (k := k) (B := Localization.Away f) (f := f) ?_ ?_
  · rintro rfl
    exact hxf (Submodule.zero_mem _)
  · rw [← RingHom.finiteType_algebraMap,
      IsScalarTower.algebraMap_eq k (MvPolynomial σ k) (Localization.Away f)]
    rw [← Spec.map_comp] at h1
    exact HasRingHomProperty.Spec_iff.1 h1

end ComplementaryLemmas
