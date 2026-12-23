import Canon.AlgebraicTopology.Spectrum.SModule.SAlg
import Canon.Lemmas.FoundationalLemmas.SAlgebra.UnitFamily
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Unique
import Canon.Lemmas.FoundationalLemmas.SAlgebra.ZeroSpace
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeMonoidNotUnital
import Canon.Lemmas.FoundationalLemmas.SAlgebra.Opposite
import Canon.Lemmas.FoundationalLemmas.SAlgebra.Match
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SpherePoints
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereSAlgebra
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum
import Canon.Lemmas.StableHomotopy.BasedSetMagma
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.GroupTheory.Perm.Fin

/-!
# Equality of levels
-/

noncomputable section

namespace CoordinateFree.SAlgSanity

open CategoryTheory FoundationalLemmas FoundationalLemmas.ZeroSpace

/-- Any two subspaces of `ℝ⁰` are equal. -/
theorem level_eq {V W : Submodule ℝ R0} : V = W :=
  (Submodule.eq_bot_of_subsingleton (p := V)).trans (Submodule.eq_bot_of_subsingleton (p := W)).symm

open BasedSetModel (car pt mulPt onePt mulPt_pt_left mulPt_pt_right mulPt_assoc_iff
  onePt_mulPt_iff mulPt_onePt_iff mkAlg opMul opUnit mulPt_opMul onePt_opUnit)

universe u

end CoordinateFree.SAlgSanity

end
