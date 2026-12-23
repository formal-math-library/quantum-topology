/-
The homology of derived tensor products over dg categories joined by a functor.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.DerivedExtension.HSplitPairing

/-!
# The homology of derived tensor products

The derived tensor product of a contravariant dg functor `X` with a left module `Φ` is the tensor
product with a flat resolution of `Φ`.  Its homology does not change when `X` and `Φ` are replaced
by quasi-isomorphic ones, over the same category or over one that a quasi-isomorphism joins to it.
The values of derived push-forwards are derived tensor products.

## Main definitions

* `ChainFactorization.DerivedExtension.HasTor`: the derived tensor product has a given homology.

## Main results

* `ChainFactorization.DerivedExtension.hasTor_iff_of_hom`,
  `ChainFactorization.DerivedExtension.hasTor_iff_of_functor`.
* `ChainFactorization.DerivedExtension.hasHomology_iff_hasTor`.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ClosedSector
open StatementNotions.OpenModuli (IsQuasiFullyFaithful)

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {X Z : ContravariantFunctor.{u, u, u, u} R A}
  {Y : ContravariantFunctor.{u, u, u, u} R B} {Φ Φ' P P' : LeftModule.{u, u, u, u} R A}
  {Ψ : LeftModule.{u, u, u, u} R B} {H : ℤ → ModuleCat.{u} R}

/-- Quasi-isomorphisms of tensor products that keep degrees respect the homology. -/
theorem hasHomology_coendTensor_congr {N : LeftModule.{u, u, u, u} R B}
    {g : coendModule X P →ₗ[R] coendModule Y N}
    (hg : ∀ {n : ℤ} {z : coendModule X P}, z ∈ coendDeg X P n → g z ∈ coendDeg Y N n)
    (hq : IsHomologyIso (coendD X P) (coendD Y N) g) :
    HasHomology (coendTensor X P) PUnit.unit H ↔ HasHomology (coendTensor Y N) PUnit.unit H :=
  ⟨fun h => HasHomology.map (N := coendTensor Y N) (b := PUnit.unit) h (g := g) hg hq,
    fun h => HasHomology.comap (M := coendTensor X P) (a := PUnit.unit) h (g := g) hg hq⟩

/-- The map of tensor products given by a morphism of modules keeps degrees. -/
theorem coendMapRight_mem (φ : P ⟶ P') {n : ℤ} {z : coendModule X P} (hz : z ∈ coendDeg X P n) :
    coendMapRight X φ z ∈ coendDeg X P' n := by
  refine (Submodule.span_le.2 ?_ : coendDeg X P n ≤ (coendDeg X P' n).comap (coendMapRight X φ)) hz
  rintro _ ⟨a, p, q, x, y, hx, hy, hn, rfl⟩
  exact Submodule.subset_span
    ⟨a, p, q, _, _, hx, φ.app_mem hy, hn, coendMapRight_coendClass φ a x y⟩

variable (X) in
/-- Tensor products with quasi-isomorphic flat modules have the same homology. -/
theorem hasHomology_coendTensor_iff (hP : IsFlat P) (hP' : IsFlat P') {φ : P ⟶ P'}
    (hφ : quasiIso φ) : HasHomology (coendTensor X P) PUnit.unit H ↔
      HasHomology (coendTensor X P') PUnit.unit H :=
  hasHomology_coendTensor_congr (coendMapRight_mem φ) (isHomologyIso_coendMapRight φ hP hP' hφ X)

variable (X Φ H) in
/-- The derived tensor product of `X` and `Φ` has the homology `H`. -/
def HasTor : Prop :=
  ∀ (P : LeftModule.{u, u, u, u} R A) (p : P ⟶ Φ), IsFlat P → quasiIso p →
    HasHomology (coendTensor X P) PUnit.unit H

/-- Any flat resolution computes the derived tensor product. -/
theorem hasTor_iff (Q : FlatResolution R A) (hP : IsFlat P) {p : P ⟶ Φ} (hp : quasiIso p) :
    HasTor X Φ H ↔ HasHomology (coendTensor X P) PUnit.unit H := by
  have key : ∀ (P : LeftModule.{u, u, u, u} R A) (p : P ⟶ Φ), IsFlat P → quasiIso p →
      (HasHomology (coendTensor X P) PUnit.unit H ↔
        HasHomology (coendTensor X (Q.functor.obj Φ)) PUnit.unit H) := fun P p hP hp =>
    (hasHomology_coendTensor_iff X (Q.isFlat P) hP (Q.quasiIso_ε P)).symm.trans
      (hasHomology_coendTensor_iff X (Q.isFlat P) (Q.isFlat Φ) (Q.quasiIso_map hp))
  exact ⟨fun h => h P p hP hp, fun h P' p' hP' hp' => (key P' p' hP' hp').2 ((key P p hP hp).1 h)⟩

/-- Derived tensor products with quasi-isomorphic modules have the same homology. -/
theorem hasTor_congr (Q : FlatResolution R A) {φ : Φ ⟶ Φ'} (hφ : quasiIso φ) :
    HasTor X Φ H ↔ HasTor X Φ' H :=
  (hasTor_iff Q (Q.isFlat Φ) (Q.quasiIso_ε Φ)).trans
    (hasTor_iff Q (Q.isFlat Φ) (quasiIso_comp (Q.quasiIso_ε Φ) hφ)).symm

/-- Derived tensor products with quasi-isomorphic functors have the same homology. -/
theorem hasTor_iff_of_hom {r : ContravariantFunctor.Hom X Z}
    (hr : ∀ a, IsHomologyIso (X.d a) (Z.d a) (r.app a)) : HasTor X Φ H ↔ HasTor Z Φ H :=
  forall₄_congr fun P _ hP _ => hasHomology_coendTensor_congr (coendMap_mem P r) (hP _ _ r hr)

/-- **Derived tensor products over quasi-isomorphic categories** have the same homology. -/
theorem hasTor_iff_of_functor (s : Splitting f) (Q : FlatResolution R A) (Q' : FlatResolution R B)
    (hobj : Function.Surjective f.obj) (hf : IsQuasiFullyFaithful f)
    {r : ContravariantFunctor.Hom X (precomp f Y)}
    (hr : ∀ a, IsHomologyIso (X.d a) (Y.d (f.obj a)) (r.app a)) {φ : Φ ⟶ (restrict f).obj Ψ}
    (hφ : quasiIso φ) : HasTor X Φ H ↔ HasTor Y Ψ H := by
  have hη := StatementNotions.OpenModuli.quasiIso_inducedEta s hf (Q.isFlat ((restrict f).obj Ψ))
  have hq := isHomologyIso_coendChange s hobj hf (Q.isFlat ((restrict f).obj Ψ))
    (isFlat_inducedModule s (Q.isFlat _)) hr hη
  exact (hasTor_congr Q hφ).trans ((hasTor_iff Q (Q.isFlat _) (Q.quasiIso_ε _)).trans
    ((hasHomology_coendTensor_congr (coendChange_mem r _) hq).trans
      (hasTor_iff Q' (isFlat_inducedModule s (Q.isFlat _))
        (StatementNotions.OpenModuli.quasiIso_counit s Q hobj hf Ψ)).symm))

/-- The values of push-forwards are tensor products. -/
theorem hasHomology_inducedModule_iff (s : Splitting f) (P : LeftModule.{u, u, u, u} R A) (b : B) :
    HasHomology (inducedModule s (RelMorphisms.top R A) P).toComplexFamily b H ↔
      HasHomology (coendTensor (homFunctor.{u} f b) P) PUnit.unit H := by
  have hT : IsHomologyIso ((coendTensor (homFunctor f b) P).d PUnit.unit)
      ((inducedModule s (RelMorphisms.top R A) P).d b) (coendToInduced f P b) :=
    IsHomologyIso.of_bijective (LinearMap.ext (coendToInduced_coendD P b))
      (bijective_coendToInduced P b)
  exact ⟨fun h => h.comap coendToInduced_mem hT, fun h => h.map coendToInduced_mem hT⟩

/-- **The values of derived push-forwards are derived tensor products.** -/
theorem hasHomology_iff_hasTor (s : Splitting f) (Q : FlatResolution R A) {p : P ⟶ Φ}
    {E : LeftModule.{u, u, u, u} R B} {η : P ⟶ (restrict f).obj E}
    (h : IsDerivedPushforward f p E η) (b : B) :
    HasHomology E.toComplexFamily b H ↔ HasTor (homFunctor f b) Φ H := by
  obtain ⟨hP, hp, hE⟩ := h
  refine Iff.trans ?_ ((hasHomology_inducedModule_iff s P b).trans (hasTor_iff Q hP hp).symm)
  have hi := quasiIso_of_isIso (pushforwardIso s hE).hom b
  exact ⟨fun h => h.comap (fun hx => (pushforwardIso s hE).hom.app_mem hx) hi,
    fun h => h.map (fun hx => (pushforwardIso s hE).hom.app_mem hx) hi⟩

end ChainFactorization.DerivedExtension
