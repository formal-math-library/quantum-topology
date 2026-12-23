import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Homological functors on truncations

A homological functor that vanishes on the objects in degrees at least `n` has the same value at an
object and at its truncation below `n`, and likewise for the other truncation.

## Main results

* `CategoryTheory.Triangulated.TStructure.isIso_map_truncLTι`
* `CategoryTheory.Triangulated.TStructure.isIso_map_truncGEπ`
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]
  (t : TStructure C) (H : C ⥤ A) [H.IsHomological] {n : ℤ} (M : C)

/-- A homological functor that vanishes in degrees at least `n` on the truncation below `n`. -/
theorem isIso_map_truncLTι (h : ∀ N, t.IsGE N n → IsZero (H.obj N)) :
    IsIso (H.map ((t.truncLTι n).app M)) := by
  have hT := t.triangleLTGE_distinguished n M
  have h₀ := t.isGE_truncGE_obj M n n
  have := t.isGE_shift ((t.truncGE n).obj M) n (-1) (n + 1)
  have h₁ : t.IsGE (((t.truncGE n).obj M)⟦(-1 : ℤ)⟧) n := t.isGE_of_ge _ n (n + 1)
  have : Mono (H.map ((t.truncLTι n).app M)) :=
    (H.map_distinguished_exact _ (inv_rot_of_distTriang _ hT)).mono_g ((h _ h₁).eq_of_src _ _)
  have : Epi (H.map ((t.truncLTι n).app M)) :=
    (H.map_distinguished_exact _ hT).epi_f ((h _ h₀).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- A homological functor that vanishes in degrees below `n` on the truncation from `n` on. -/
theorem isIso_map_truncGEπ (h : ∀ N, t.IsLE N (n - 1) → IsZero (H.obj N)) :
    IsIso (H.map ((t.truncGEπ n).app M)) := by
  have hT := t.triangleLTGE_distinguished n M
  have h₀ := t.isLE_truncLT_obj M n (n - 1)
  have := t.isLE_shift ((t.truncLT n).obj M) (n - 1) 1 (n - 2)
  have h₁ : t.IsLE (((t.truncLT n).obj M)⟦(1 : ℤ)⟧) (n - 1) := t.isLE_of_le _ (n - 2) (n - 1)
  have : Mono (H.map ((t.truncGEπ n).app M)) :=
    (H.map_distinguished_exact _ hT).mono_g ((h _ h₀).eq_of_src _ _)
  have : Epi (H.map ((t.truncGEπ n).app M)) :=
    (H.map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f ((h _ h₁).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end CategoryTheory.Triangulated.TStructure
