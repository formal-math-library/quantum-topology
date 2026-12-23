import Canon.AlgebraicGeometry.SheafTheory.NaiveKoszulDuality
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Adjunction
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Periodic
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Values
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tests for naive Koszul duality

The functor that takes power series in `x` is a right adjoint of the tensor product with `k`. The
two functors exchange `k` with `Λ[-1]` and `S^♮` with `k`. They are not inverse equivalences: the
tensor product takes the periodic module `k[x, x⁻¹]` to zero.
-/

namespace ComplementaryLemmas.NaiveKoszulDuality

universe u

open CategoryTheory DerivedGeometry Limits KoszulLine

variable {k : Type u} [Field k]

variable (k) in
/-- The right adjoint that takes power series in `x`. -/
noncomputable def powerSeries : NaiveKoszulDuality k where
  homAug := homAug k
  adj := tensorAugAdjunction k

/-- Any two choices of the functor `Hom_Λ(k, -)` are isomorphic. -/
theorem nonempty_iso (D D' : NaiveKoszulDuality k) : Nonempty (D.homAug ≅ D'.homAug) :=
  ⟨D.adj.rightAdjointUniq D'.adj⟩

/-- `S^♮ ⊗_{S^♮} k` is `k`. -/
theorem nonempty_tensorAug_self : Nonempty ((tensorAug k).obj
    ((DGModule.quasiIsomorphisms _).Q.obj (DGModule.self (polynomialAlgebra k))) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (augΛ k)) :=
  ⟨tensorAugSelfIso k⟩

/-- `k ⊗_{S^♮} k` is `Λ[-1]`. -/
theorem nonempty_tensorAug_aug : Nonempty ((tensorAug k).obj
    ((DGModule.quasiIsomorphisms _).Q.obj (augS k)) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (shiftedExterior k)) :=
  ⟨tensorAugAugIso k⟩

/-- `Hom_Λ(k, k)` is `S^♮`. -/
theorem nonempty_homAug_aug (D : NaiveKoszulDuality k) : Nonempty (D.homAug.obj
    ((DGModule.quasiIsomorphisms _).Q.obj (augΛ k)) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (DGModule.self (polynomialAlgebra k))) :=
  ⟨(D.adj.rightAdjointUniq (tensorAugAdjunction k)).app _ ≪≫ homAugAugIso k⟩

/-- `Hom_Λ(k, Λ[-1])` is `k`. -/
theorem nonempty_homAug_exterior (D : NaiveKoszulDuality k) : Nonempty (D.homAug.obj
    ((DGModule.quasiIsomorphisms _).Q.obj (shiftedExterior k)) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (augS k)) :=
  ⟨(D.adj.rightAdjointUniq (tensorAugAdjunction k)).app _ ≪≫ homAugExteriorIso k⟩

/-- The maps from `S^♮` to `Hom_Λ(k, N)` are the maps from `k` to `N`. -/
theorem _root_.CategoryTheory.NaiveKoszulDuality.homEquiv_regS (D : NaiveKoszulDuality k)
    (N : Derived (exteriorAlgebra k)) : Nonempty (((DGModule.quasiIsomorphisms _).Q.obj
      (DGModule.self (polynomialAlgebra k)) ⟶ D.homAug.obj N) ≃
        ((DGModule.quasiIsomorphisms _).Q.obj (augΛ k) ⟶ N)) :=
  ⟨(D.adj.homEquiv _ _).symm.trans ((tensorAugSelfIso k).homCongr (Iso.refl N))⟩

/-- The maps from `k` to `Hom_Λ(k, N)` are the maps from `Λ[-1]` to `N`. -/
theorem _root_.CategoryTheory.NaiveKoszulDuality.homEquiv_augS (D : NaiveKoszulDuality k)
    (N : Derived (exteriorAlgebra k)) : Nonempty (((DGModule.quasiIsomorphisms _).Q.obj (augS k) ⟶
      D.homAug.obj N) ≃ ((DGModule.quasiIsomorphisms _).Q.obj (shiftedExterior k) ⟶ N)) :=
  ⟨(D.adj.homEquiv _ _).symm.trans ((tensorAugAugIso k).homCongr (Iso.refl N))⟩

/-- The tensor product with `k` takes the periodic module to zero. -/
theorem isZero_tensorAug_periodic :
    IsZero ((tensorAug k).obj ((DGModule.quasiIsomorphisms _).Q.obj (periodic k))) :=
  isZero_Q_iff.2 homologyVanishes_tensorObj_periodic

/-- The two functors are not inverse equivalences. -/
theorem not_isEquivalence (D : NaiveKoszulDuality k) : ¬ D.homAug.IsEquivalence := fun _ => by
  have := D.adj.isEquivalence_left_of_isEquivalence_right
  let e := Functor.FullyFaithful.ofFullyFaithful (tensorAug k)
  have h : IsZero ((DGModule.quasiIsomorphisms _).Q.obj (periodic k)) :=
    { unique_to Y :=
        let ⟨_⟩ := isZero_tensorAug_periodic.unique_to ((tensorAug k).obj Y)
        ⟨e.homEquiv.unique⟩
      unique_from Y :=
        let ⟨_⟩ := isZero_tensorAug_periodic.unique_from ((tensorAug k).obj Y)
        ⟨e.homEquiv.unique⟩ }
  exact not_homologyVanishes_periodic (isZero_Q_iff.1 h 0)

end ComplementaryLemmas.NaiveKoszulDuality
