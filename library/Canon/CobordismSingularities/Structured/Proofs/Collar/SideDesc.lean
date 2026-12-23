import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseSides

/-!
# Maps out of orbits given on the two sides of the base

The orbits of pairs with simplices over a clopen part of the base and over its complement make up
all orbits, so maps out of the two are one map out of all of them.

## Main definitions

* `CobordismSingularities.Collar.sideDesc f`: the map given on the sides by `f`.

## Main results

* `CobordismSingularities.Collar.sideIncl_sideDesc`: it restricts to them.
* `CobordismSingularities.Collar.side_hom_ext`: maps are determined on the sides.
* `CobordismSingularities.Collar.isEquivFor_sigmaDesc_sideIncl`: the sides are a disjoint union.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open CobordismLow
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

variable {n d : ℕ} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P] (π : C(P, B))
  {S : SSet.{0}} [ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) S]
  (v : S ⟶ extComplex P) [IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) v]
  {B₁ : Set B} (hB : IsClopen B₁)
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) u, π (g • u) = π u)
  {F : Local.Diagram n} [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index n) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]

/-- The orbits over the two sides are all orbits. -/
theorem isIso_sigmaDesc_sideIncl : IsIso (Local.sigmaDesc (sideIncl π v hB hπ (F := F))) := by
  let _ := sideModObj π v hB hπ
  have := sideIsModHom π v hB hπ
  exact isIso_orbitSigma_basePart (v ≫ extSing.map π) (sideIndex B₁ hB) F
    (sideProjection_smul π v hπ)

/-- **A map given on the sides.** -/
def sideDesc {V : Local.Diagram n} (f : ∀ b, sideOrbits π v hB hπ F b ⟶ V) :
    PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) F S ⟶ V :=
  haveI := isIso_sigmaDesc_sideIncl π v hB hπ (F := F)
  inv (Local.sigmaDesc (sideIncl π v hB hπ (F := F))) ≫ Local.sigmaDesc f

/-- It restricts to the sides. -/
theorem sideIncl_sideDesc {V : Local.Diagram n} (f : ∀ b, sideOrbits π v hB hπ F b ⟶ V)
    (b : Bool) : sideIncl π v hB hπ b ≫ sideDesc π v hB hπ f = f b := by
  have := isIso_sigmaDesc_sideIncl π v hB hπ (F := F)
  have e : sideIncl π v hB hπ b =
      Local.sigmaι b ≫ Local.sigmaDesc (sideIncl π v hB hπ (F := F)) := rfl
  rw [sideDesc, e, Category.assoc, IsIso.hom_inv_id_assoc]
  rfl

/-- Maps out of orbits are determined on the sides. -/
theorem side_hom_ext {V : Local.Diagram n}
    {f g : PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) F S ⟶ V}
    (h : ∀ b, sideIncl π v hB hπ b ≫ f = sideIncl π v hB hπ b ≫ g) : f = g := by
  have := isIso_sigmaDesc_sideIncl π v hB hπ (F := F)
  exact (cancel_epi (Local.sigmaDesc (sideIncl π v hB hπ (F := F)))).1
    (Local.sigma_hom_ext h)

/-- The orbits are the disjoint union of those over the sides for every target. -/
theorem isEquivFor_sigmaDesc_sideIncl {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) :
    IsEquivFor C (Local.sigmaDesc (sideIncl π v hB hπ (F := F))) :=
  have := isIso_sigmaDesc_sideIncl π v hB hπ (F := F)
  .of_isLocal (Local.isLocal_of_isIso _) hC

end CobordismSingularities.Collar

end
