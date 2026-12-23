import Canon.Lemmas.CategoryTheory.NoetherianJointly
import Canon.Lemmas.EtaleDuality.Constructible
import Canon.Lemmas.EtaleDuality.Stalk
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Étale complexes and jointly surjective morphisms

Let `f i : Y i ⟶ X` be jointly surjective morphisms of schemes, for example an étale cover, or a
closed subscheme and its open complement. A complex of étale sheaves on `X` is zero if its inverse
images are. If there are finitely many morphisms, then a complex on `X` is constructible if its
inverse images are.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated
open ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X : Scheme.{u}} {I : Type*} {Y : I → Scheme.{u}}
  (f : ∀ i, Y i ⟶ X) (hf : ∀ x, ∃ i, x ∈ Set.range (f i))

include hf

/-- A sheaf is noetherian if its inverse images along finitely many jointly surjective morphisms
are. -/
theorem EtaleSheaf.isNoetherianObject_of_pull [Finite I] (F : EtaleSheaf κ X)
    [∀ i, IsNoetherianObject ((pull κ (f i)).obj F)] : IsNoetherianObject F :=
  (jointlyReflectIsomorphisms_pull κ f hf).isNoetherianObject F

namespace EtaleComplex

/-- The cohomology of a complex vanishes in the degrees in which the cohomology of its inverse
images along jointly surjective morphisms does. -/
theorem isZero_homology_iff_pull {K : EtaleComplex κ X} {n : ℤ} :
    IsZero ((Plus.homologyFunctor _ n).obj K) ↔
      ∀ i, IsZero ((Plus.homologyFunctor _ n).obj ((pull κ (f i)).obj K)) :=
  (EtaleSheaf.jointlyReflectIsomorphisms_pull κ f hf).isZero_iff.trans <| forall_congr' fun i ↦
    ((pullHomologyIso κ (f i) n).app K).isZero_iff.symm

/-- A complex is zero if its inverse images along jointly surjective morphisms are. -/
theorem isZero_iff_pull {K : EtaleComplex κ X} : IsZero K ↔ ∀ i, IsZero ((pull κ (f i)).obj K) := by
  simp_rw [plus_isZero_iff, isZero_homology_iff_pull f hf]
  exact forall_comm

variable (κ) in
/-- Inverse images along jointly surjective morphisms detect isomorphisms of complexes. -/
theorem jointlyReflectIsomorphisms_pull : JointlyReflectIsomorphisms fun i ↦ pull κ (f i) where
  isIso {K L} φ hφ := by
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle φ
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((isZero_iff_pull f hf).2 fun i ↦ ?_)
    exact (Triangle.isZero₃_iff_isIso₁ _ ((pull κ (f i)).map_distinguished _ hT)).2 (hφ i)

/-- A complex is constructible if its inverse images along finitely many jointly surjective
morphisms are. -/
theorem isConstructible_of_pull [Finite I] {K : EtaleComplex κ X}
    (h : ∀ i, IsConstructible ((pull κ (f i)).obj K)) : IsConstructible K := by
  choose n hn using fun i ↦ (h i).1
  obtain ⟨N, hN⟩ := Finite.exists_le n
  refine ⟨⟨N, (plus_isLE_iff _ _).2 fun m hm ↦ (isZero_homology_iff_pull f hf).2 fun i ↦
    (plus_isLE_iff _ _).1 (hn i) m ((hN i).trans_lt hm)⟩, fun m ↦ ?_⟩
  have (i : I) : IsNoetherianObject
      ((EtaleSheaf.pull κ (f i)).obj ((Plus.homologyFunctor _ m).obj K)) :=
    ⟨isNoetherianObject.prop_of_iso ((pullHomologyIso κ (f i) m).app K) ((h i).2 m)⟩
  exact (EtaleSheaf.isNoetherianObject_of_pull f hf _).prop

end EtaleComplex

end EtaleDuality
