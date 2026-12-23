import Canon.Lemmas.ClassicalLanglands.Picard.Descent.UniqueExtension
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Properties

/-!
# Functions constant on the general fibres of a proper map to a normal affine variety

For `π : Z ⟶ Spec R` proper and dominant, `Z` integral and `R` integrally closed of finite type
over an algebraically closed field of characteristic zero, a global function on `Z` taking one
value on the closed points of each fibre over a non-empty open set comes from `R`. In particular
the functions on `X^g` invariant under permutations are those of `Pic^g`.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]

omit [IsAlgClosed k] in
/-- The value of a global function at a point with values in `k`. -/
noncomputable def evalPoint {Z : Scheme.{u}} (z : Spec (.of k) ⟶ Z) : Γ(Z, ⊤) →+* k :=
  (z.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

omit [IsAlgClosed k] in
/-- The value at a point of a pulled back function. -/
theorem evalPoint_appTop {Z Y : Scheme.{u}} (z : Spec (.of k) ⟶ Z) (π : Z ⟶ Y) (b : Γ(Y, ⊤)) :
    evalPoint z (π.appTop b) = evalPoint (z ≫ π) b := by
  simp only [evalPoint, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

omit [IsAlgClosed k] [Algebra k R] in
/-- The value of a function at a point of an affine scheme. -/
theorem evalPoint_SpecMap (φ : R →+* k) (r : R) :
    evalPoint (Spec.map (CommRingCat.ofHom φ)) ((Scheme.ΓSpecIso (.of R)).inv r) = φ r := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  simp only [evalPoint, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, h, CommRingCat.comp_apply]
  simp

/-- A dominant map onto an affine scheme with quasi-compact source and reduced target injects the
functions of the target. -/
theorem appTop_injective_of_isDominant {Z : Scheme.{u}} [IsDomain R] (π : Z ⟶ Spec (.of R))
    [IsDominant π] : Function.Injective ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hne
  have hemp : π ⁻¹ᵁ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) = ⊥ := by
    rw [Scheme.preimage_basicOpen_top, show π.appTop ((Scheme.ΓSpecIso (.of R)).inv r) = 0 from hr,
      Scheme.basicOpen_zero]
  rw [basicOpen_eq_of_affine] at hemp
  obtain ⟨x, hx⟩ := π.denseRange.exists_mem_open (PrimeSpectrum.basicOpen r).isOpen
    ⟨⟨⊥, Ideal.isPrime_bot⟩, (PrimeSpectrum.mem_basicOpen r _).2 (by simpa using hne)⟩
  exact (TopologicalSpace.Opens.mem_bot.1 (hemp ▸ hx : x ∈ (⊥ : Z.Opens))).elim

variable [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [Algebra.FiniteType k R]

/-- A function with one value on the closed points of each fibre over a non-empty open set comes
from the base. -/
theorem exists_appTop_eq_of_const_on_fibres {Z : Scheme.{u}} [IsIntegral Z] (π : Z ⟶ Spec (.of R))
    [IsProper π] [IsDominant π] (a : Γ(Z, ⊤)) {h : R} (hh : h ≠ 0)
    (hconst : ∀ φ : R →ₐ[k] k, φ h ≠ 0 → ∀ z₁ z₂ : Spec (.of k) ⟶ Z,
      z₁ ≫ π = Spec.map (CommRingCat.ofHom φ.toRingHom) →
      z₂ ≫ π = Spec.map (CommRingCat.ofHom φ.toRingHom) → evalPoint z₁ a = evalPoint z₂ a) :
    ∃ r : R, π.appTop ((Scheme.ΓSpecIso (.of R)).inv r) = a := by
  let f : CommRingCat.of R ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop
  have hinj : Function.Injective f := appTop_injective_of_isDominant π
  let _ : Algebra R Γ(Z, ⊤) := f.hom.toAlgebra
  let _ : Algebra k Γ(Z, ⊤) := (f.hom.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R Γ(Z, ⊤) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.IsTorsionFree R Γ(Z, ⊤) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Algebra.IsIntegral R Γ(Z, ⊤) := ⟨by
    have hf : f.hom.IsIntegral :=
      (RingHom.isIntegral_respectsIso).2 _ (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
        (isIntegral_appTop_of_universallyClosed π)
    exact hf⟩
  have hπ : π = Z.toSpecΓ ≫ Spec.map f := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  refine mem_range_of_unique_extension (k := k) (Algebra.IsIntegral.isIntegral a) hh ?_
  intro φ hφ
  let B : Subalgebra R Γ(Z, ⊤) := Algebra.adjoin R {a}
  let g : Z ⟶ Spec (.of B) := Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom B.val.toRingHom)
  let p : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hg : g ≫ p = π := by
    rw [hπ, Category.assoc, ← Spec.map_comp]
    rfl
  have : IsProper g := by
    have : IsProper (g ≫ p) := by rw [hg]; infer_instance
    exact IsProper.of_comp g p
  have hgB : ∀ x : B, g.appTop ((Scheme.ΓSpecIso (.of B)).inv x) = (x : Γ(Z, ⊤)) := fun x ↦ by
    change ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop) x = _
    simp only [g, Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc,
      Scheme.toSpecΓ_appTop]
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl
  have : CompactSpace Z := (quasiCompact_iff_compactSpace π).mp inferInstance
  have : IsDominant g := isDominant_of_of_appTop_injective <| by
    intro x y hxy
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv).2 x
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv).2 y
    rw [hgB, hgB] at hxy
    rw [Subtype.ext hxy]
  let s : Spec (.of R) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : LocallyOfFiniteType s :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 ‹_›)
  have : LocallyOfFiniteType (π ≫ s) := inferInstance
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (π ≫ s)
  have key : ∀ ψ : B →ₐ[k] k, (∀ r, ψ (algebraMap R B r) = φ r) →
      ∃ z : Spec (.of k) ⟶ Z, z ≫ π = Spec.map (CommRingCat.ofHom φ.toRingHom) ∧
        ∀ x : B, evalPoint z (x : Γ(Z, ⊤)) = ψ x := by
    intro ψ hψ
    let q : Spec (.of k) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
    have hsurj : Function.Surjective g := fun y ↦ by
      have hr : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
      have : y ∈ Set.range g := by rw [hr.closure_eq.symm.trans g.denseRange.closure_range]; trivial
      exact this
    have hqs : q ≫ p ≫ s = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext c
      exact ψ.commutes c
    have hpt : IsClosed ({q (IsLocalRing.closedPoint k)} : Set (Spec (.of B))) := by
      have : IsClosedImmersion q := isClosedImmersion_of_comp_eq_id (p ≫ s) q hqs
      have hr := q.isClosedEmbedding.isClosed_range
      rwa [Set.range_eq_singleton] at hr
      exact fun x ↦ congr(q $(Subsingleton.elim _ _))
    obtain ⟨z₀, hz₀, hz₀c⟩ := nonempty_inter_closedPoints (Z := g ⁻¹' {q (IsLocalRing.closedPoint k)})
      ((Set.singleton_nonempty _).preimage hsurj) (hpt.preimage g.continuous).isLocallyClosed
    let z := pointOfClosedPoint (π ≫ s) z₀ hz₀c
    have hz : z ≫ π ≫ s = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    have : LocallyOfFiniteType (p ≫ s) := by
      have : LocallyOfFiniteType p := by
        exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
          (RingHom.finiteType_algebraMap.2
            ((Subalgebra.fg_iff_finiteType B).1
              ⟨{a}, by rw [Finset.coe_singleton]⟩))
      infer_instance
    have hzq : z ≫ g = q := by
      refine ext_of_apply_closedPoint_eq (p ≫ s) ?_ hqs ?_
      · rw [Category.assoc, ← Category.assoc g, hg]
        exact hz
      · exact (congrArg g (pointOfClosedPoint_apply (π ≫ s) z₀ hz₀c _)).trans hz₀
    refine ⟨z, ?_, fun x ↦ ?_⟩
    · rw [← hg, ← Category.assoc, hzq, ← Spec.map_comp]
      congr 1
      ext r
      exact hψ r
    · rw [← hgB, evalPoint_appTop, hzq]
      exact evalPoint_SpecMap ψ.toRingHom x
  intro ψ₁ ψ₂ h₁ h₂
  obtain ⟨z₁, hz₁, e₁⟩ := key ψ₁ h₁
  obtain ⟨z₂, hz₂, e₂⟩ := key ψ₂ h₂
  rw [← e₁, ← e₂]
  exact hconst φ hφ z₁ z₂ hz₁ hz₂

end ClassicalLanglands.Picard
