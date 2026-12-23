import Canon.AlgebraicGeometry.Perverse.LocalConstant
import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Mathlib.RepresentationTheory.Tannaka

universe w v u u'
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
noncomputable section

namespace AlgebraicGeometry.Scheme.PullPushFormalism

variable (F : PullPushFormalism.{w, v, u}) {D A S : Scheme.{u}} (d : D ⟶ S) (a : A ⟶ S)
  [∀ X, Preadditive (F.D X)] [∀ X, HasZeroObject (F.D X)] [∀ X, HasShift (F.D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (F.D X) n).Additive] [∀ X, Pretriangulated (F.D X)]

/-- Laumon's `RΦ₁` on the chart `pr₁ = pullback.fst d a : D₁(h) ×_k A₂ ⟶ D₁(h)` along `sp`
(`∞₁`, `η₁`), with its triangle over `RΨ₁ = F.nearbyCycles (pullback.fst d a) sp`, on `∞₁ ×_k A₂`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (1.3.1.3).
Catalogue: rt-not-nearby-cycles-vanishing-cycles-functors. -/
abbrev ChartVanishingCycles (sp : StrictSpecialization.{u} D) :=
  F.VanishingCycles (pullback.fst d a) sp
end AlgebraicGeometry.Scheme.PullPushFormalism

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) (A : C) [AddMonObj A] [MonObj A] (E : Type u') [Field E]
  [TopologicalSpace E]

/-- A henselian trait `T` over `k` with closed point `t`, `j : η ⟶ T`, a uniformiser `π : T ⟶ 𝔸¹`
with `π(t) = 0` and `π · π⁻¹ = 1` on `η`, the Galois group `G` of `η`, and continuous `G`-modules
as sheaves on `η` through a fully faithful functor (Laumon identifies a continuous `G`-module with
a `ℚ_ℓ`-sheaf on `η`); a pair is two of these. The spaces `T`, `η`, `𝔸¹` are objects of any
category `C` with a formalism `F` of sheaves: nothing else says that `T` is a henselian trait or
that `G` is its Galois group. The coefficients `E` are any field with a topology, in the source
`ℚ_ℓ` or `ℚ̄_ℓ`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (2.4.1).
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
structure UniformizedTrait where
  /-- The trait `T`. -/ T : C
  /-- The generic point `η`. -/ η : C
  /-- `j : η ⟶ T`. -/ j : η ⟶ T
  /-- The uniformiser `π`. -/ π : T ⟶ A
  /-- The closed point `t` of `T`, a global point at which `π` vanishes. -/ t : 𝟙_ C ⟶ T
  t_π : t ≫ π = AddMonObj.zero (X := A)
  /-- `π⁻¹`, defined on `η`. -/ πInv : η ⟶ A
  mul_inv : lift (j ≫ π) πInv ≫ MonObj.mul (X := A) = toUnit η ≫ MonObj.one (X := A)
  /-- The Galois group `G` of `η`. -/ 𝒢 : LocalGaloisGroup.{u'}
  /-- A continuous `G`-module `V` as a `ℚ_ℓ`-sheaf on `η`. -/
  sheaf : ObjectProperty.FullSubcategory
    (fun V : FDRep E 𝒢.G => Representation.IsContinuousLinear V.ρ) ⥤ F.D η
  /-- `V ↦ V` as a sheaf on `η` is fully faithful. -/ fullyFaithful : sheaf.FullyFaithful

namespace UniformizedTrait

variable {F A E} (P P' : UniformizedTrait F A E) (L : F.NontrivialCharacterSheaf A)

/-- `V ↦ V_!`, the extension by zero of a continuous `G`-module `V` from `η` to `T`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (2.4.1).
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
def extendByZero : ObjectProperty.FullSubcategory
    (fun V : FDRep E P.𝒢.G => Representation.IsContinuousLinear V.ρ) ⥤ F.D P.T :=
  P.sheaf ⋙ F.pushShriek P.j

/-- `ℒ(π/π')`: `L_ψ` pulled back along `π · π'⁻¹` on `T ×_k η'`, extended by zero to `T ×_k T'`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (2.4.1).
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
def kernelZeroInfty : F.D (P.T ⊗ P'.T) := (F.pushShriek (P.T ◁ P'.j)).obj
  ((F.pull (lift (fst _ _ ≫ P.π) (snd _ _ ≫ P'.πInv) ≫ MonObj.mul (X := A))).obj L.obj)

/-- `ℒ(π'/π)`: `L_ψ` pulled back along `π' · π⁻¹` on `η ×_k T'`, extended by zero to `T ×_k T'`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (2.4.1).
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
def kernelInftyZero : F.D (P.T ⊗ P'.T) := (F.pushShriek (P.j ▷ P'.T)).obj
  ((F.pull (lift (snd _ _ ≫ P'.π) (fst _ _ ≫ P.πInv) ≫ MonObj.mul (X := A))).obj L.obj)

/-- `ℒ(1/ππ')`: `L_ψ` pulled back along `π⁻¹ · π'⁻¹` on `η ×_k η'`, extended by zero.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (2.4.1).
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
def kernelInftyInfty : F.D (P.T ⊗ P'.T) := (F.pushShriek (P.j ⊗ₘ P'.j)).obj
  ((F.pull (lift (fst _ _ ≫ P.πInv) (snd _ _ ≫ P'.πInv) ≫ MonObj.mul (X := A))).obj L.obj)

/-- `a : T ⟶ T` is the automorphism `π ↦ −π`: `a` is invertible and `π ∘ a + π = 0` on `T`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Définition (2.4.2.3).
Catalogue: rt-def-laumon-s-local-fourier-transform. -/
def IsNegation (a : P.T ⟶ P.T) : Prop :=
  IsIso a ∧
    lift (a ≫ P.π) P.π ≫ AddMonObj.add (X := A) = toUnit P.T ≫ AddMonObj.zero (X := A)

end UniformizedTrait

end CategoryTheory.ShriekSheafFormalism

namespace Representation

/-- `Ker ε_H ⊆ E[H] = E^H`: the functions `f : H → E` with `∑ f = 0`. Its image under
`E^H ≃ E[H]` is Mathlib's `Representation.Coinvariants.ker (Representation.leftRegular E H)`
(`Representation.FiniteCyclicGroup.coinvariantsKer_leftRegular_eq_ker`).
See more: 2.6.1.
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
def augmentationSubmodule (H E : Type u') [Fintype H] [Field E] : Submodule E (H → E) :=
  LinearMap.ker (⟨⟨fun f => ∑ x, f x, fun _ _ => Finset.sum_add_distrib⟩,
    fun c f => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]⟩ :
      (H → E) →ₗ[E] E)

end Representation

namespace FDRep

variable {E : Type u'} [Field E] {G H : Type u'} [Group G] [Group H] [Fintype H]

open Representation

/-- `Ker ε_H` as a `G`-module through `q : G → H`, `G` acting by left translation
(Mathlib's `leftRegular` of `H` restricted along `q`: `(g f)(x) = f(q(g)⁻¹ x)`).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (2.6.1).
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
def augmentationKernel (q : G →* H) : FDRep E G :=
  FDRep.of (Subrepresentation.toRepresentation (ρ :=
    (TannakaDuality.FiniteGroup.leftRegular (k := E) (G := H)).comp q)
    ⟨augmentationSubmodule H E, fun g f hf =>
      (Fintype.sum_equiv (Equiv.mulLeft (q g)⁻¹) _ f fun _ => rfl).trans (LinearMap.mem_ker.1 hf)⟩)

/-- The right translation `f ↦ f(· h⁻¹)` of `Ker ε_H`, a `G`-map.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (2.6.1).
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
def rightTranslation (q : G →* H) (h : H) :
    augmentationKernel (E := E) q ⟶ augmentationKernel q :=
  ⟨InducedCategory.homMk (ModuleCat.ofHom ((LinearMap.funLeft E E (· * h⁻¹)).restrict
    (p := augmentationSubmodule H E) (q := augmentationSubmodule H E)
    fun f hf => (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ f fun _ => rfl).trans
      (LinearMap.mem_ker.1 hf))), fun g => by
      apply InducedCategory.hom_ext; apply ModuleCat.hom_ext
      refine LinearMap.ext fun (f : augmentationSubmodule H E) => Subtype.ext (funext fun x => ?_)
      exact congrArg f.1 (mul_assoc _ _ _).symm⟩

end FDRep
