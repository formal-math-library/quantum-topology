import Canon.AlgebraicGeometry.Morphisms.Etale
import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Ramification


universe u

open CategoryTheory Limits IsLocalRing

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable def initialForm (f : MvPolynomial σ R) : MvPolynomial σ R :=
  homogeneousComponent (sInf {n | homogeneousComponent n f ≠ 0}) f

noncomputable def tangentConeIdeal (I : Ideal (MvPolynomial σ R)) (x : σ → R) :
    Ideal (MvPolynomial σ R) :=
  Ideal.span (initialForm '' ((aeval fun i => X i + C (x i)) '' (I : Set (MvPolynomial σ R))))

abbrev TangentCone (I : Ideal (MvPolynomial σ R)) (x : σ → R) : Type _ :=
  MvPolynomial σ R ⧸ tangentConeIdeal I x

end MvPolynomial

namespace IsLocalRing

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

abbrev MaximalIdealPowQuot [IsLocalRing S] (n : ℕ) : Type _ :=
  ↥((maximalIdeal S ^ n).restrictScalars R) ⧸ ((maximalIdeal S ^ (n + 1)).restrictScalars R).comap
    ((maximalIdeal S ^ n).restrictScalars R).subtype

noncomputable def gradedPieceMap [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    (n : ℕ) : MaximalIdealPowQuot R R n →ₗ[R] MaximalIdealPowQuot R S n :=
  have key (m : ℕ) (a : R) (ha : a ∈ maximalIdeal R ^ m) : algebraMap R S a ∈ maximalIdeal S ^ m :=
    Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap R S)) m
      (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha)
  Submodule.mapQ _ _ ((Algebra.linearMap R S).restrict (key n)) fun a ha => key (n + 1) a ha

end IsLocalRing

namespace Ideal

variable {S : Type*} [CommRing S] (q : Ideal S) [q.IsPrime] (R : Type*) [CommRing R] [Algebra R S]

structure IsUnramifiedOver : Prop where
  ramificationIdx_eq_one : q.ramificationIdx R = 1
  isSeparable : letI := Localization.AtPrime.algebraOfLiesOver (q.under R) q
    Algebra.IsSeparable (q.under R).ResidueField q.ResidueField

end Ideal

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

def Scheme.Hom.TangentEtaleAt [IsAlgClosed k] (φ : X ⟶ Y) {f : X ⟶ Spec (.of k)}
    {g : Y ⟶ Spec (.of k)} [IsNonsingularVariety f] [IsNonsingularVariety g] (_hφ : φ ≫ g = f)
    (x : X) (_hx : IsClosed ({x} : Set X)) : Prop :=
  letI := (φ.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x).hom)
  Function.Bijective (gradedPieceMap (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x) 1)

class TangentEtale [IsAlgClosed k] (φ : X ⟶ Y) {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
    [IsNonsingularVariety f] [IsNonsingularVariety g] (hφ : φ ≫ g = f) : Prop where
  tangentEtaleAt : ∀ (x : X) (hx : IsClosed ({x} : Set X)), Scheme.Hom.TangentEtaleAt φ hφ x hx

def Scheme.Hom.TangentConeEtaleAt [IsAlgClosed k] (φ : X ⟶ Y) {f : X ⟶ Spec (.of k)}
    {g : Y ⟶ Spec (.of k)} [IsPrevariety f] [IsSeparated f] [IsPrevariety g] [IsSeparated g]
    (_hφ : φ ≫ g = f) (x : X) (_hx : IsClosed ({x} : Set X)) : Prop :=
  letI := (φ.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x).hom)
  ∀ n, Function.Bijective (gradedPieceMap (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x) n)

variable {K : Type u} [Field K]

noncomputable def Scheme.conjugate (f : X ⟶ Spec (.of k)) (σ : k →+* K) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom σ))

noncomputable def Scheme.conjugateHom (f : X ⟶ Spec (.of k)) (σ : k →+* K) :
    Scheme.conjugate f σ ⟶ Spec (.of K) :=
  pullback.snd f (Spec.map (CommRingCat.ofHom σ))

noncomputable def Scheme.conjugateFst (f : X ⟶ Spec (.of k)) (σ : k →+* K) :
    Scheme.conjugate f σ ⟶ X :=
  pullback.fst f (Spec.map (CommRingCat.ofHom σ))

noncomputable def Scheme.conjugateMap {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} (φ : X ⟶ Y)
    (hφ : φ ≫ g = f) (σ : k →+* K) : Scheme.conjugate f σ ⟶ Scheme.conjugate g σ :=
  pullback.map f _ g _ φ (𝟙 _) (𝟙 _) (by simp only [Category.comp_id, hφ])
    (by simp only [Category.comp_id, Category.id_comp])

theorem Scheme.conjugateMap_comp_conjugateHom {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
    (φ : X ⟶ Y) (hφ : φ ≫ g = f) (σ : k →+* K) :
    Scheme.conjugateMap φ hφ σ ≫ Scheme.conjugateHom g σ = Scheme.conjugateHom f σ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

instance Scheme.isPrevariety_conjugateHom (f : X ⟶ Spec (.of k)) (σ : k →+* K)
    [IsPrevariety f] : IsPrevariety (Scheme.conjugateHom f σ) :=
  haveI : LocallyOfFiniteType (Scheme.conjugateHom f σ) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (Spec.map (CommRingCat.ofHom σ))))
  haveI : QuasiCompact (Scheme.conjugateHom f σ) :=
    inferInstanceAs (QuasiCompact (pullback.snd f (Spec.map (CommRingCat.ofHom σ))))
  haveI : GeometricallyReduced (Scheme.conjugateHom f σ) :=
    inferInstanceAs (GeometricallyReduced (pullback.snd f (Spec.map (CommRingCat.ofHom σ))))
  by constructor

instance Scheme.isSeparated_conjugateHom (f : X ⟶ Spec (.of k)) (σ : k →+* K)
    [IsSeparated f] : IsSeparated (Scheme.conjugateHom f σ) :=
  inferInstanceAs (IsSeparated (pullback.snd f (Spec.map (CommRingCat.ofHom σ))))

def Scheme.Hom.VarietyEtaleAt (φ : X ⟶ Y) {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
    [IsPrevariety f] [IsSeparated f] [IsPrevariety g] [IsSeparated g] (hφ : φ ≫ g = f) (x : X)
    (_hx : IsClosed ({x} : Set X)) : Prop :=
  ∀ (x' : Scheme.conjugate f (algebraMap k (AlgebraicClosure k)))
    (hx' : IsClosed ({x'} : Set (Scheme.conjugate f (algebraMap k (AlgebraicClosure k))))),
    Scheme.conjugateFst f (algebraMap k (AlgebraicClosure k)) x' = x →
      Scheme.Hom.TangentConeEtaleAt (Scheme.conjugateMap φ hφ (algebraMap k (AlgebraicClosure k)))
        (Scheme.conjugateMap_comp_conjugateHom φ hφ _) x' hx'

class IsNormal (X : Scheme.{u}) : Prop where
  isDomain_stalk : ∀ x : X, IsDomain (X.presheaf.stalk x)
  isIntegrallyClosed_stalk : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

class IsCompleteVariety (f : X ⟶ Spec (.of k)) : Prop extends IsPrevariety f, IsSeparated f where
  isClosedMap_snd : ∀ {T : Scheme.{u}} (g : T ⟶ Spec (.of k)), IsPrevariety g → IsSeparated g →
    IsClosedMap (pullback.snd f g)

class IsCompletion {U : Scheme.{u}} (j : U ⟶ X) (g : X ⟶ Spec (.of k)) : Prop where
  isOpenImmersion : IsOpenImmersion j
  isCompleteVariety : IsCompleteVariety g
  denseRange : DenseRange j

end AlgebraicGeometry
