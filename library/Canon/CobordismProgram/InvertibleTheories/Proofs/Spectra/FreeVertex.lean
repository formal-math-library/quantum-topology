import Canon.Lemmas.CobordismProgram.SpectrumMaps.Strictification

/-!
# The map out of a free spectrum given by a vertex

A vertex of the level `n` of a spectrum gives a map out of the free spectrum at the level `n`,
by its iterated suspensions.

## Main definitions

* `CobordismProgram.FreeSpectrum.vertexMap x`: the map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CobordismProgram.FreeSpectrum

open CoherentSpectrumMap

variable {X : SSet.Spectrum.{u}} {n : ℕ}

/-- **The map out of the free spectrum of a vertex.** -/
def vertexMap (x : (X.X n).obj (op ⦋0⦌)) : obj n ⟶ X :=
  SSet.Spectrum.Hom.mk
    (fun q => lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      iterateMap q (SSet.yonedaEquiv.symm x))
    (fun _ => rfl)
    (fun q => by
      ext k ⟨z, e⟩
      obtain ⟨_ | w⟩ := z
      · exact (σ_base_apply X q k e).symm
      · exact iterate_snoc X _ w.2 w.1 e)

/-- The cell without coordinates goes to the vertex. -/
theorem vertexMap_topCell (x : (X.X n).obj (op ⦋0⦌)) :
    ((vertexMap x).app n).app (op ⦋0⦌) (topCell n (op ⦋0⦌)).1 = x := by
  refine (iterate_self X _ _ _).trans ?_
  rw [SSet.yonedaEquiv_symm_app]
  exact (congrArg (fun θ => (X.X n).map θ x)
    (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))).trans (ConcreteCategory.congr_hom ((X.X n).map_id _) x)

end CobordismProgram.FreeSpectrum
