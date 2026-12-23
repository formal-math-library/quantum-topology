/-
Values at cyclic words in the push-forward at one circle.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleUnits
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward

/-!
# The push-forward at one circle

The push-forward of a module over the category of open surfaces has, at one circle, the cyclic bar
complex of the values: a value of degree `q` at a word with `n` letters gets the degree `q + n - 1`
of the generator with that value.

* `ChainFactorization.ClosedSector.exists_isHomologyIso_inducedModule`: the quasi-isomorphism.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory CellList ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
  TheoryCalabiYau

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
  {M : LeftModule.{u, u, u, u} K (Open K d L)} {Φ : UnitalExtendedCalabiYau.{u, u, u} K L d}

/-- **The push-forward at one circle** has the cyclic bar complex of the values. -/
theorem exists_isHomologyIso_inducedModule (R : Realisation Φ M)
    (hR : ∀ α {q : ℤ} {x : Φ.obj α}, x ∈ Φ.deg α q → R.value α x ∈ M.deg (openObject α) q)
    (s : Splitting (openInclusion K d L)) :
    ∃ g : Φ.WordValues →ₗ[K]
        (inducedModule s (RelMorphisms.top K (Open K d L)) M).obj (oneCircle K d L),
      (∀ (W : ClosedWord L) {q : ℤ} {x : Φ.obj (arcs W.1)}, x ∈ Φ.deg (arcs W.1) q →
        g (Φ.wordIncl W x) ∈ (inducedModule s (RelMorphisms.top K (Open K d L)) M).deg
          (oneCircle K d L) (q + W.size - 1)) ∧
      IsHomologyIso Φ.wordCyclicBar.boundary
        ((inducedModule s (RelMorphisms.top K (Open K d L)) M).d (oneCircle K d L)) g := by
  refine ⟨coendToInduced (openInclusion K d L) M (oneCircle K d L) ∘ₗ circleMap R,
    fun W q x hx => ?_, (isHomologyIso_circleMap R).comp (IsHomologyIso.of_bijective
      (LinearMap.ext (coendToInduced_coendD M (oneCircle K d L)))
      (bijective_coendToInduced M (oneCircle K d L)))⟩
  have hm := M.act_mem (closedDegZero_wordHom W).1 (hR _ hx)
  rw [add_zero] at hm
  refine Eq.subst (motive := fun z => z ∈ (inducedModule s (RelMorphisms.top K (Open K d L)) M).deg
    (oneCircle K d L) (q + W.size - 1)) ((congrArg (coendToInduced (openInclusion K d L) M _)
      (circleMap_incl R W x)).trans (coendToInduced_class M _ _ _ _)).symm ?_
  exact inducedClass_mem _ _ M _ (chainClass_genCell_mem W) hm (by ring)

end ChainFactorization.ClosedSector
