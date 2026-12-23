import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.QuasiAffine

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

def Scheme.Hom.LocallyOfFinitePresentationAt (f : X ⟶ Y) (x : X) : Prop :=
  ∃ (V : Y.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1) (e : U.1 ≤ f ⁻¹ᵁ V.1),
    (f.appLE V U e).hom.FinitePresentation

class OfFinitePresentation (f : X ⟶ Y) : Prop extends
    LocallyOfFinitePresentation f, QuasiCompact f, QuasiSeparated f

class Fppf (f : X ⟶ Y) : Prop extends Flat f, Surjective f, LocallyOfFinitePresentation f

class Fpqc (f : X ⟶ Y) : Prop extends Flat f, Surjective f where
  exists_isCompact_image_eq (f) : ∀ U : Y.Opens, IsCompact (U : Set Y) →
    ∃ V : X.Opens, IsCompact (V : Set X) ∧ f '' (V : Set X) = U

class IsQuasiAffineHom (f : X ⟶ Y) : Prop where
  isQuasiAffine_preimage (f) : ∀ U : Y.Opens, IsAffineOpen U → (f ⁻¹ᵁ U).toScheme.IsQuasiAffine

end AlgebraicGeometry
