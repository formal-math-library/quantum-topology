/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# The fpqc topology on affine schemes over a base ring

The fpqc topology on the opposite of the category of commutative `k`-algebras.  Every covering of
an affine scheme contains a finite jointly surjective family of flat maps.

## Main definitions

* `AlgebraicGeometry.affineFpqcTopology k`: the fpqc topology on `(CommAlgCat k)ᵒᵖ`.

## Main results

* `AlgebraicGeometry.exists_finite_flat_family_of_mem_affineFpqcTopology`
* `AlgebraicGeometry.affineFppfTopology_le_affineFpqcTopology`
-/

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct

namespace AlgebraicGeometry

/-- The **fpqc topology on affine schemes over `k`**: the topology on `(CommAlgCat k)ᵒᵖ` generated
by the quasi-compact jointly surjective families of flat maps. -/
def affineFpqcTopology (k : CommRingCat.{u}) : GrothendieckTopology (CommAlgCat.{u} k)ᵒᵖ :=
  (Scheme.fpqcPrecoverage.comap (algSpec k ⋙ Over.forget (Spec k))).toGrothendieck

variable {k : CommRingCat.{u}}

theorem affineFppfTopology_le_affineFpqcTopology :
    affineFppfTopology k ≤ affineFpqcTopology k :=
  Precoverage.toGrothendieck_mono fun _ _ h => Scheme.fppfPrecoverage_le_fpqcPrecoverage _ h

/-- A flat map of algebras pulls back along any map of algebras, with the points over it. -/
theorem exists_flat_baseChange {X T Y : CommAlgCat.{u} k} (φ : X ⟶ Y)
    (ψ : X ⟶ T) (hφ : φ.hom.toRingHom.Flat) :
    ∃ (Z : CommAlgCat.{u} k) (χ : T ⟶ Z) (χ' : Y ⟶ Z), ψ ≫ χ = φ ≫ χ' ∧
      χ.hom.toRingHom.Flat ∧ ∀ (p : PrimeSpectrum T) (q : PrimeSpectrum Y),
        PrimeSpectrum.comap ψ.hom.toRingHom p = PrimeSpectrum.comap φ.hom.toRingHom q →
          ∃ z, PrimeSpectrum.comap χ.hom.toRingHom z = p := by
  let : Algebra X T := ψ.hom.toRingHom.toAlgebra
  let : Algebra X Y := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k X T := IsScalarTower.of_algebraMap_eq fun c => (ψ.hom.commutes c).symm
  have : IsScalarTower k X Y := IsScalarTower.of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  have : Module.Flat X Y := RingHom.flat_algebraMap_iff.1 hφ
  refine ⟨CommAlgCat.of k ((T : Type u) ⊗[X] (Y : Type u)),
    CommAlgCat.ofHom
      ((IsScalarTower.toAlgHom T T ((T : Type u) ⊗[X] (Y : Type u))).restrictScalars k),
    CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
      (Y : Type u) →ₐ[X] (T : Type u) ⊗[X] (Y : Type u)).restrictScalars k), ?_, ?_,
    fun p q h => ?_⟩
  · ext x
    exact ((Algebra.TensorProduct.includeLeft :
        (T : Type u) →ₐ[X] (T : Type u) ⊗[X] (Y : Type u)).commutes x).trans
      ((Algebra.TensorProduct.includeRight :
        (Y : Type u) →ₐ[X] (T : Type u) ⊗[X] (Y : Type u)).commutes x).symm
  · exact RingHom.flat_algebraMap_iff.2
      (inferInstanceAs (Module.Flat T ((T : Type u) ⊗[X] (Y : Type u))))
  · obtain ⟨z, hz, -⟩ := exists_prime_tensorProduct p q h
    exact ⟨z, hz⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- An fpqc covering by affine schemes contains a finite jointly surjective family of flat maps. -/
private theorem exists_finite_flat_family_of_mem_precoverage {X : (CommAlgCat.{u} k)ᵒᵖ}
    {R : Presieve X} (hR : R ∈ Scheme.fpqcPrecoverage.comap (algSpec k ⋙ Over.forget (Spec k)) X) :
    ∃ (ι : Type u) (_ : Finite ι) (Y : ι → CommAlgCat.{u} k) (φ : ∀ i, X.unop ⟶ Y i),
      (∀ i, Sieve.generate R (φ i).op) ∧ (∀ i, (φ i).hom.toRingHom.Flat) ∧
      ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p := by
  let F := algSpec k ⋙ Over.forget (Spec k)
  have : CompactSpace (F.obj X) := inferInstanceAs (CompactSpace (Spec (.of X.unop)))
  obtain ⟨𝒰, hU⟩ := Precoverage.mem_iff_exists_zeroHypercover.1
    (show R.map F ∈ Scheme.propQCPrecoverage @Flat (F.obj X) from hR)
  let 𝒰' : Scheme.Cover.{u} (Scheme.propQCPrecoverage @Flat) (F.obj X) :=
    Precoverage.ZeroHypercover.restrictIndexOfSmall.{u} 𝒰
  obtain ⟨𝒱, g, hfin, -⟩ := QuasiCompactCover.exists_hom (P := @Flat) 𝒰'.forgetQc
  have key : ∀ {Z : Scheme.{u}} (m : Z ⟶ F.obj X), R.map F m → ∀ {B : CommRingCat.{u}}
      (h : Spec B ⟶ Z) (v : Spec B ⟶ F.obj X), h ≫ m = v → Flat v →
      ∃ (Y : CommAlgCat.{u} k) (φ : X.unop ⟶ Y), Sieve.generate R φ.op ∧
        φ.hom.toRingHom.Flat ∧ Set.range v ⊆
          Set.range (PrimeSpectrum.comap φ.hom.toRingHom) := by
    rintro _ _ @⟨Y, e, he⟩ B h v hv hflat
    let p : (CommRingCat.of Y.unop) ⟶ B := Spec.preimage h
    let : Algebra k B := (p.hom.comp (algebraMap k Y.unop)).toAlgebra
    let χ : Y.unop ⟶ CommAlgCat.of k B :=
      CommAlgCat.ofHom { (p.hom : _ →+* _) with commutes' := fun _ => rfl }
    have hχ : Spec.map (CommRingCat.ofHom (e.unop ≫ χ).hom.toRingHom) = v := by
      refine Eq.trans ?_ hv
      refine (Spec.map_comp (CommRingCat.ofHom e.unop.hom.toRingHom) p).trans ?_
      exact congrArg (· ≫ Spec.map (CommRingCat.ofHom e.unop.hom.toRingHom)) (Spec.map_preimage h)
    have hf : Flat (Spec.map (CommRingCat.ofHom (e.unop ≫ χ).hom.toRingHom)) := by
      rw [hχ]
      exact hflat
    refine ⟨CommAlgCat.of k B, e.unop ≫ χ, ⟨_, χ.op, e, he, rfl⟩,
      (HasRingHomProperty.Spec_iff (P := @Flat)).1 hf, ?_⟩
    rw [← hχ]
    exact subset_rfl
  have hkey := fun j => key (𝒰'.f (g.s₀ j)) (by rw [hU]; exact ⟨_⟩) (g.h₀ j) (𝒱.f j) (g.w₀ j)
    (𝒱.map_prop j)
  choose Y φ h₁ h₂ h₃ using hkey
  refine ⟨𝒱.I₀, hfin, Y, φ, h₁, h₂, fun p => ⟨𝒱.idx p, h₃ _ (𝒱.covers p)⟩⟩

/-- An fpqc covering sieve contains a finite jointly surjective family of flat maps. -/
theorem exists_finite_flat_family_of_mem_affineFpqcTopology {X : (CommAlgCat.{u} k)ᵒᵖ}
    {S : Sieve X} (hS : S ∈ affineFpqcTopology k X) :
    ∃ (ι : Type u) (_ : Finite ι) (Y : ι → CommAlgCat.{u} k) (φ : ∀ i, X.unop ⟶ Y i),
      (∀ i, S (φ i).op) ∧ (∀ i, (φ i).hom.toRingHom.Flat) ∧
      ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p := by
  suffices H : ∀ (T : (CommAlgCat.{u} k)ᵒᵖ) (f : T ⟶ X),
      ∃ (ι : Type u) (_ : Finite ι) (Y : ι → CommAlgCat.{u} k) (φ : ∀ i, T.unop ⟶ Y i),
        (∀ i, S ((φ i).op ≫ f)) ∧ (∀ i, (φ i).hom.toRingHom.Flat) ∧
        ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p by
    simpa using H X (𝟙 X)
  induction hS with
  | of X R hR =>
    intro T f
    obtain ⟨ι, hι, Y, φ, h₁, h₂, h₃⟩ := exists_finite_flat_family_of_mem_precoverage hR
    choose Z χ χ' hcomm g₁ g₂ using fun i => exists_flat_baseChange (φ i) f.unop (h₂ i)
    refine ⟨ι, hι, Z, χ, fun i => ?_, g₁, fun p => ?_⟩
    · have : (χ i).op ≫ f = (χ' i).op ≫ (φ i).op := Quiver.Hom.unop_inj (hcomm i)
      rw [this]
      exact (Sieve.generate R).downward_closed (h₁ i) _
    · obtain ⟨i, q, hq⟩ := h₃ (PrimeSpectrum.comap f.unop.hom.toRingHom p)
      exact ⟨i, g₂ i p q hq.symm⟩
  | top X =>
    intro T f
    exact ⟨PUnit, inferInstance, fun _ => T.unop, fun _ => 𝟙 _, fun _ => trivial,
      fun _ => RingHom.Flat.id _, fun p => ⟨⟨⟩, p, rfl⟩⟩
  | pullback X S _ Y g ih =>
    intro T f
    obtain ⟨ι, hι, Z, φ, h₁, h₂, h₃⟩ := ih T (f ≫ g)
    exact ⟨ι, hι, Z, φ, fun i => by simpa using h₁ i, h₂, h₃⟩
  | transitive X S R _ _ ih₁ ih₂ =>
    intro T f
    obtain ⟨ι, hι, Z, φ, h₁, h₂, h₃⟩ := ih₁ T f
    choose κ hκ W ψ g₁ g₂ g₃ using fun i => ih₂ (h₁ i) _ (𝟙 _)
    refine ⟨Σ i, κ i, inferInstance, fun x => W x.1 x.2, fun x => φ x.1 ≫ ψ x.1 x.2,
      fun x => by simpa using g₁ x.1 x.2, fun x => RingHom.Flat.comp (h₂ x.1) (g₂ x.1 x.2),
      fun p => ?_⟩
    obtain ⟨i, q, rfl⟩ := h₃ p
    obtain ⟨j, r, rfl⟩ := g₃ i q
    exact ⟨⟨i, j⟩, r, rfl⟩

end AlgebraicGeometry

end
