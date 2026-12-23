import Canon.Lemmas.EtaleDuality.BaseChange
import Canon.Lemmas.EtaleDuality.Noetherian.LocallyConstant

/-!
# Inverse images of constant étale sheaves

## Main definitions

* `EtaleDuality.EtaleSheaf.pullConstantIso`: the inverse image of a constant sheaf is the constant
  sheaf.

## Main results

* `EtaleDuality.EtaleComplex.exists_pull_single_iso_constantSheaf`: a noetherian sheaf on an
  irreducible scheme is constant on a nonempty affine étale scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry Scheme Limits DerivedCategory ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}}

/-- The inverse image of a constant sheaf is the constant sheaf. -/
def EtaleSheaf.pullConstantIso (f : Y ⟶ X) :
    constantSheaf X.smallEtaleTopology (ModuleCat.{u} κ) ⋙ pull κ f ≅
      constantSheaf Y.smallEtaleTopology (ModuleCat.{u} κ) :=
  have : PreservesFiniteLimits f.etaleBaseChange :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ f))
  ((constantSheafAdj _ _ terminalIsTerminal).comp (pullPushAdj κ f)).leftAdjointUniq
    (constantSheafAdj _ _ (terminalIsTerminal.isTerminalObj f.etaleBaseChange _))

variable {κ}

/-- A noetherian sheaf on an irreducible scheme is constant on a nonempty affine étale scheme. -/
theorem EtaleComplex.exists_pull_single_iso_constantSheaf [Finite κ] [IsLocallyNoetherian X]
    [IrreducibleSpace X] (F : EtaleSheaf κ X) [IsNoetherianObject F] :
    ∃ (U : Scheme.{u}) (u : U ⟶ X) (_ : Etale u) (_ : IsAffine U) (_ : Nonempty U)
      (M : ModuleCat.{u} κ) (_ : Finite M),
      Nonempty ((pull κ u).obj ((Plus.singleFunctor _ 0).obj F) ≅
        (Plus.singleFunctor _ 0).obj ((constantSheaf U.smallEtaleTopology _).obj M)) := by
  obtain ⟨W, ⟨x⟩, M, hM, ⟨e⟩⟩ := exists_iso_constantSheaf F
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : Etale (X := W.left) (Y := X) W.hom := inferInstance
  exact ⟨U, U.ι ≫ W.hom, inferInstanceAs (Etale (U.ι ≫ W.hom)), hU, ⟨x, hx⟩, M, hM,
    ⟨(pullComp rfl).app _ ≪≫ (pull κ U.ι).mapIso ((pullSingleIso κ W.hom 0).app F) ≪≫
      (pullSingleIso κ U.ι 0).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso
        ((EtaleSheaf.pull κ U.ι).mapIso e ≪≫ (EtaleSheaf.pullConstantIso κ U.ι).app M)⟩⟩

end EtaleDuality
