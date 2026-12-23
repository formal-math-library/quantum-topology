import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Lemmas.FactorizationHomology.SingleCubes
import Canon.Lemmas.FurtherTheory.DefectTriples.IntervalValues

/-!
# Little intervals as words of colours

## Main result

* `ChainFactorization.isWord_intervalModules`: a family of single intervals is sent to a word of
  colours, one for each interval.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat FactorizationHomology

namespace ChainFactorization

/-- The colours of a family of single intervals form a word. -/
theorem isWord_intervalModules (x : (singleCubes.{u} 1 : SSet.{u}) _⦋0⦌) :
    ModuleFamily.IsWord
      (nerveEquiv (((singleCubes 1).ι ≫ FurtherTheory.intervalModules).app _ x)) := by
  obtain ⟨v, hv⟩ := x
  obtain ⟨m, c, rfl⟩ := exists_eq_cubesVertex v
  obtain rfl : c = fun _ => 1 :=
    funext fun i => Sum.inl.inj ((vertex_mem_fullSubcomplex_iff _).1 hv i)
  change ModuleFamily.IsWord
    (nerveEquiv (FurtherTheory.intervalModules.app _ (cubesVertex (d := 1) _)))
  rw [FurtherTheory.intervalModules_app_cubesVertex]
  exact ⟨fun a b h => finSigmaFinEquiv.symm.injective
      (Sigma.ext h (Subsingleton.elim (α := Fin 1) _ _).heq),
    fun i => ⟨finSigmaFinEquiv ⟨i, (0 : Fin 1)⟩, congrArg Sigma.fst (Equiv.symm_apply_apply _ _)⟩⟩

end ChainFactorization
