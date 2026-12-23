/-
An affine scheme as the limit of the spectra of its finitely generated subrings.
-/
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic

/-!
# `Spec A` as the limit of `Spec` of the finitely generated subrings of `A`

The finitely generated `ℤ`-subalgebras of a commutative ring form a directed system with union
the ring; each is Noetherian. The spectra form a cofiltered diagram of affine schemes with limit
`Spec A`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace GLCoherent

variable (A : CommRingCat.{u})

/-- The finitely generated `ℤ`-subalgebras of `A`, ordered by inclusion. -/
abbrev FGSubalgebra : Type u := {S : Subalgebra ℤ A // S.FG}

instance : Nonempty (FGSubalgebra A) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

instance : IsDirectedOrder (FGSubalgebra A) :=
  ⟨fun S T => ⟨⟨S.1 ⊔ T.1, S.2.sup T.2⟩, (le_sup_left : S.1 ≤ S.1 ⊔ T.1),
    (le_sup_right : T.1 ≤ S.1 ⊔ T.1)⟩⟩

instance (S : FGSubalgebra A) : IsNoetherianRing S.1 :=
  have : Algebra.FiniteType ℤ S.1 := Subalgebra.fg_iff_finiteType S.1 |>.mp S.2
  Algebra.FiniteType.isNoetherianRing ℤ S.1

/-- The directed system of finitely generated subrings. -/
def subringFunctor : FGSubalgebra A ⥤ CommRingCat.{u} where
  obj S := CommRingCat.of S.1
  map h := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom h)).toRingHom

/-- The inclusions of the finitely generated subrings, as a cocone. -/
def subringCocone : Cocone (subringFunctor A) where
  pt := A
  ι := { app := fun S => CommRingCat.ofHom S.1.val.toRingHom }

/-- A ring is the colimit of its finitely generated subrings. -/
noncomputable def isColimitSubringCocone : IsColimit (subringCocone A) := by
  have := reflectsColimit_of_reflectsIsomorphisms (subringFunctor A) (forget CommRingCat.{u})
  refine isColimitOfReflects (forget CommRingCat.{u}) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · exact fun (x : A) => ⟨⟨Algebra.adjoin ℤ {x}, Subalgebra.fg_def.mpr ⟨{x}, Set.finite_singleton x, rfl⟩⟩,
      ⟨x, Algebra.self_mem_adjoin_singleton ℤ x⟩, rfl⟩
  · exact fun i x y h => ⟨i, 𝟙 i, congr((subringFunctor A).map (𝟙 i) $(Subtype.ext h))⟩

/-- The spectra of the finitely generated subrings of `A`. -/
noncomputable def subringDiagram : (FGSubalgebra A)ᵒᵖ ⥤ Scheme.{u} :=
  (subringFunctor A).op ⋙ Scheme.Spec

/-- `Spec A` over the spectra of its finitely generated subrings. -/
noncomputable def subringCone : Cone (subringDiagram A) :=
  Scheme.Spec.mapCone (subringCocone A).op

/-- `Spec A` is the limit of the spectra of its finitely generated subrings. -/
noncomputable def isLimitSubringCone : IsLimit (subringCone A) :=
  isLimitOfPreserves Scheme.Spec (isColimitSubringCocone A).op

instance (S : (FGSubalgebra A)ᵒᵖ) : IsAffine ((subringDiagram A).obj S) := by
  dsimp [subringDiagram]
  infer_instance

instance {S T : (FGSubalgebra A)ᵒᵖ} (h : S ⟶ T) : IsAffineHom ((subringDiagram A).map h) :=
  isAffineHom_of_isAffine _

end GLCoherent
