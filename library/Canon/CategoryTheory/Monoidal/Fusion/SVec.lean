import Canon.Models.PointedFusion
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.CategoryTheory.Monoidal.Braided.Reverse


noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

namespace PointedFusion

def superSign : SignForm (ZMod 2) where
  b x y := if x = 1 ∧ y = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

def trivialSign : SignForm (ZMod 2) where
  b _ _ := 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

abbrev SVecFD : Type 1 := GMat superSign

abbrev RepZ2FD : Type 1 := GMat trivialSign

open scoped PointedFusion.HMat PointedFusion.GMat

namespace SVecFD

abbrev odd : SVecFD := GMat.simpleObj superSign 1

def oddSq : odd ⊗ odd ≅ 𝟙_ SVecFD := GMat.simpleObjSq _

theorem transparent (X : SVecFD) : IsTransparent X := fun Y =>
  Subtype.ext (by
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    have h : ∀ x y : ZMod 2, superSign.b x y * superSign.b y x = 1 := by decide
    simp only [GMat.bc]; exact_mod_cast h _ _)

instance : SymmetricCategory SVecFD where
  symmetry X Y := transparent X Y

instance : Simple odd := GMat.simple_simpleObj (σ := superSign) _

end SVecFD

namespace RepZ2FD

abbrev odd : RepZ2FD := GMat.simpleObj trivialSign 1

end RepZ2FD

end PointedFusion
