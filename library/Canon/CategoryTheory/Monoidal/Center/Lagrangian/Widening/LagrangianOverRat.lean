import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Linarith

namespace LagrangianWidening.LagrangianOverRat

open CategoryTheory MonoidalCategory

/-- The whole category `⊤` is a monoidal subcategory: it holds `𝟙` and is closed under `⊗`. -/
instance isMonoidal_top {C : Type*} [Category C] [MonoidalCategory C] :
    (⊤ : ObjectProperty C).IsMonoidal where
  prop_unit := trivial
  prop_tensor _ _ _ _ := trivial

/-- In `Rep_ℚ(ℤ/2)` the whole category is a Lagrangian subcategory over `ℚ`: Tannakian through
the identity at `G = ℤ/2`, and its own centralizer since the braiding is symmetric. -/
theorem isLagrangian_top_repZModTwo :
    (⊤ : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2)))).IsLagrangian ℚ where
  isMonoidal := inferInstance
  isTannakian := ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
    ObjectProperty.topEquivalence _,
    inferInstanceAs ((⊤ : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2)))).ι.Braided),
    inferInstanceAs ((⊤ : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2)))).ι.Linear ℚ)⟩
  centralizer_eq := by
    funext X
    exact propext ⟨fun _ => trivial, fun _ Y _ => SymmetricCategory.symmetry Y X⟩

/-- The source's standing assumption fails at this instance: the field `ℚ` is not algebraically
closed, since `z ^ 2 = -1` has no rational solution. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun _ => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) (n := 2) two_pos
  nlinarith [sq_nonneg z]

end LagrangianWidening.LagrangianOverRat
