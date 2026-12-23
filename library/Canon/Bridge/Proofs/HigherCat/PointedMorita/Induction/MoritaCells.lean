import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.BoundaryCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterValue

/-!
# Adjoints for the higher cells of composite algebras in a symmetric monoidal quasicategory

For a symmetric monoidal quasicategory with good relative tensor products the value at `⟨1⟩` of
its `Γ`-diagram of composite algebras is the uple space of levels of its underlying diagram.  So
its cells of the degrees below `n` have adjoints once those of degree one have in the homotopy
fibres of the restrictions to boundaries.

## Main results

* `HigherCat.Bridge.nonempty_moritaGamma_iso_levelsSpace`
* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_moritaGamma`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The space of composite algebras of a diagram is its uple space of levels. -/
noncomputable def moritaUpleLevelsIso (C : Canon.EnMonoidalQuasicategory.{u} n) :
    (C.moritaUple : NUpleSimplicialSpace.{u} (n + 1)) ≅ levelsSpace C.diagram :=
  NatIso.ofComponents (fun v => Canon.moritaLevelIso C v.unop)
    fun g => Canon.moritaUple_map_moritaLevelIso C g.unop

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))

include hn hgood

/-- The composite algebras at `⟨1⟩` are the levels of the underlying diagram. -/
theorem nonempty_moritaGamma_iso_levelsSpace :
    Nonempty ((ofGammaSpace (S.moritaGamma n)).obj (1 : ℕ) ≅
      levelsSpace (S.underlyingEn n).diagram) := by
  obtain ⟨e⟩ := Canon.nonempty_moritaSpace_iso_moritaUple (F := S.gridDiagram n)
    (j := Canon.SegalGamma.mk 1) (S.underlyingEn n) rfl
    fun s hs => S.hasStableFamilies_gridDiagram_of_good hn hgood _ s hs
  exact ⟨e ≪≫ moritaUpleLevelsIso _⟩

/-- Adjoints for the cells of degree one in the homotopy fibres of the restrictions to boundaries
give adjoints for the cells of the degrees below `n` of the composite algebras. -/
theorem admitsAdjointCells_underlyingSegal_moritaGamma
    (base : ∀ {m : ℕ} (σ : BoundaryStage n m), σ.IsReached → 2 ≤ m → ∀ p,
      AdmitsAdjointCells (((underlyingSegal (m + 1)).obj
        (fibre (σ.restriction (S.underlyingEn n).diagram) p)).cells 1))
    {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    AdmitsAdjointCells (((underlyingSegal (n + 1)).obj
      ((ofGammaSpace (S.moritaGamma n)).obj (1 : ℕ))).cells j) := by
  obtain ⟨e⟩ := nonempty_moritaGamma_iso_levelsSpace S hn hgood
  have kY : ∀ K, SSet.KanComplex (((ofGammaSpace (S.moritaGamma n)).obj (1 : ℕ)).obj K) :=
    fun K => (isNUpleSegal_moritaGamma S hn hgood (1 : ℕ)).kanComplex_obj 0 K.unop
  exact (admitsAdjointCells_underlyingSegal_iff_of_eqvGen j
    (.rel _ _ (levelwiseLink_of_iso kY e))).2
      (admitsAdjointCells_underlyingSegal_levelsSpace (S.underlyingEn n).isQuasicategory base hj hjn)

end HigherCat.Bridge
