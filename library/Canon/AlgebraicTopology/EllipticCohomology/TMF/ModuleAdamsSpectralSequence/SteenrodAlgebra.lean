import Mathlib.CategoryTheory.Shift.ShiftedHom
import Canon.AlgebraicTopology.EllipticCohomology.TMF.ModuleAdamsSpectralSequence

universe u v

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace CategoryTheory.Pretriangulated

variable {p : ℕ} {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]

namespace EilenbergMacLaneAlgebra

/-- The tmf-module mod `p` cohomology `H^n_tmf(X) = [X, Σⁿ H]_tmf = [X, H⟦n⟧]` of a
tmf-module `X`, in every degree `n : ℤ`, an abelian group since `C` is preadditive.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4-5, displayed formula.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
def moduleCohomology (H : EilenbergMacLaneAlgebra p C) (X : C) (n : ℤ) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (ShiftedHom X H.obj n)

/-- The tmf-module Steenrod algebra in degree `n`: `A^n = H^n_tmf(H) = [H, Σⁿ H]_tmf`, the
degree-`n` self-maps of `H = H𝔽_p` in the homotopy category of tmf-modules, which is
`π_{-n} F_tmf(H, H)`. It plays for the Baker–Lazarev tmf-module Adams spectral sequence the role
the Steenrod algebra `A = H^*(H)` plays for the classical one.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4-5, displayed formula.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
def steenrod (H : EilenbergMacLaneAlgebra p C) (n : ℤ) : AddCommGrpCat.{v} :=
  H.moduleCohomology H.obj n

/-- The unit `1 = id_H ∈ A^0` of the tmf-module Steenrod algebra.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4-5, displayed formula.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
def steenrodOne (H : EilenbergMacLaneAlgebra p C) : H.steenrod 0 :=
  ShiftedHom.mk₀ _ (by simp) (𝟙 H.obj)

/-- The left action `A^m ⊗ H^a_tmf(X) → H^b_tmf(X)` (`m + a = b`) of the tmf-module Steenrod
algebra on tmf-module cohomology by composition: `θ · x = Σᵃθ ∘ x : X → Σᵃ H → Σ^{m+a} H`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4-5, displayed formula.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
def steenrodAct (H : EilenbergMacLaneAlgebra p C) {X : C} {m a b : ℤ} (θ : H.steenrod m)
    (x : H.moduleCohomology X a) (h : m + a = b) : H.moduleCohomology X b :=
  ShiftedHom.comp x θ (by omega)

/-- The product `A^m ⊗ A^n → A^k` (`m + n = k`) of the tmf-module Steenrod algebra, composition
`θ · φ = Σⁿθ ∘ φ : H → Σⁿ H → Σ^{m+n} H`, i.e. the action of `A^tmf` on `H^*_tmf(H) = A^tmf`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4-5, displayed formula.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
def steenrodMul (H : EilenbergMacLaneAlgebra p C) {m n k : ℤ} (θ : H.steenrod m)
    (φ : H.steenrod n) (h : m + n = k) : H.steenrod k :=
  H.steenrodAct θ φ h

end EilenbergMacLaneAlgebra

end CategoryTheory.Pretriangulated

namespace SteenrodAlgebra

/-- The shorthand `A^tmf[H]` for the graded tmf-module Steenrod algebra `n ↦ A^n = H^n_tmf(H)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4-5, displayed formula.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
scoped notation "A^tmf[" H "]" =>
  CategoryTheory.Pretriangulated.EilenbergMacLaneAlgebra.steenrod H

end SteenrodAlgebra

end
