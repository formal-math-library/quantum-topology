import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Basic
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Flat

/-!
# The spectrum of a ring spectrum

The derived scheme `Spec A` of a commutative ring spectrum `A`, given on the single open set that is
needed. Its underlying scheme is `Spec π₀A`.
-/

open CategoryTheory Opposite TopologicalSpace FurtherNotions AlgebraicGeometry
  AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

variable (A : CommutativeRingSpectrum)

/-- The point with the constant presheaf `A`. -/
abbrev pointSpace : PresheafedSpace.{_, _, 0} CommutativeRingSpectrum where
  carrier := .of PUnit
  presheaf := (Functor.const _).obj A

/-- The map from `Spec π₀A` to the point with the ring `π₀A`. -/
def toPointSpace : ringedSpace.obj (Spec (homotopyRing.obj A)) ⟶
    homotopyRing.mapPresheaf.obj (pointSpace A) where
  base := TopCat.ofHom (.const _ PUnit.unit)
  c :=
    { app W := (Scheme.ΓSpecIso _).inv ≫
        (Spec (homotopyRing.obj A)).presheaf.map (homOfLE le_top).op
      naturality V W f := by
        refine ((congrArg (· ≫ _) (homotopyRing.map_id A)).trans (Category.id_comp _)).trans ?_
        refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
        exact (Spec (homotopyRing.obj A)).presheaf.map_comp (homOfLE le_top).op _ }

/-- The derived scheme `Spec A`. -/
def spec : SpectralScheme where
  space := pointSpace A
  shadow :=
    { scheme := Spec (homotopyRing.obj A)
      comparison := toPointSpace A
      isBasis := Opens.isBasis_iff_nbhd.2 fun {V t} ht => ⟨V, ⟨⟨t, ht⟩, by
        obtain rfl : V = ⊤ := top_le_iff.1 fun _ _ => ht
        exact isAffineOpen_top _⟩, ht, le_rfl⟩
      isIso_app W hW := by
        obtain ⟨t, ht⟩ := hW.1
        obtain rfl : W = ⊤ := top_le_iff.1 fun _ _ => ht
        exact inferInstanceAs (IsIso ((Scheme.ΓSpecIso _).inv ≫
          (Spec (homotopyRing.obj A)).presheaf.map (𝟙 (op ⊤))))
      isFlatMap_map _ _ _ := isFlatMap_id }

end ComplementaryLemmas.SpectralScheme
