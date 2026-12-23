import Canon.AlgebraicTopology.TQFT.Invertible.HermitianLine
import Mathlib.Analysis.InnerProductSpace.PiL2

universe u

namespace HermitianSpace

open CategoryTheory

/-- Two objects of `fVect_ℂ^pos` are isomorphic if and only if they have the same dimension
over `ℂ`.
Catalogue: qt-def-category-of-finite-dimensional-hilbert-spaces-hermitian-inne. -/
theorem nonempty_iso_iff_finrank_eq (X Y : HermitianSpace.{u}) :
    Nonempty (X ≅ Y) ↔ Module.finrank ℂ X = Module.finrank ℂ Y := by
  constructor
  · rintro ⟨i⟩
    exact i.hom.unitary.toLinearEquiv.finrank_eq
  · intro h
    exact ⟨(Groupoid.isoEquivHom X Y).symm
      ⟨((stdOrthonormalBasis ℂ X).reindex (finCongr h)).repr.trans
        (stdOrthonormalBasis ℂ Y).repr.symm⟩⟩

end HermitianSpace
