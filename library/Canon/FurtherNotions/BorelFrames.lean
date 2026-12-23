/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.EquivariantCohomology.Transgression
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.FurtherNotions.StrongUnitary

/-!
# The frames of a twisting over the Borel construction

The frames of an equivariant bundle of algebras of compact operators over a `G`-space `X` form a
`G`-space `P` over `X`, and `EG ×_G P` is a bundle over `EG ×_G X`.

## Main definitions

* `Supplements.borelProjection`: the projection of this bundle.
* `Supplements.borelAct`: the action of the unitary operators on it.
-/

noncomputable section

open CategoryTheory KTheory TopGSpace

namespace Supplements

/-- A space with a continuous action of `G`, as an object of the category of `G`-spaces. -/
def gSpace (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
    (h : Continuous fun p : G × X => p.1 • p.2) : TopGSpace G :=
  ⟨{  V := TopCat.of X
      ρ :=
        { toFun g := TopCat.ofHom ⟨fun x => g • x, h.comp (continuous_const.prodMk continuous_id)⟩
          map_one' := TopCat.ext fun x : X => one_smul G x
          map_mul' g h := TopCat.ext fun x : X => mul_smul g h x } }, h⟩

variable {G X H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (EG : TopGSpace G)

/-- The projection `EG ×_G P → EG ×_G X` of the frames of a twisting. -/
def borelProjection : C((borelConstruction EG).obj (gSpace G P τ.continuous_smul),
    (borelConstruction EG).obj (gSpace G X continuous_smul)) :=
  ((borelConstruction EG).map (X := gSpace G P τ.continuous_smul)
    (Y := gSpace G X continuous_smul) (ObjectProperty.homMk
      ⟨TopCat.ofHom ⟨τ.proj, τ.continuous_proj⟩, fun g => TopCat.ext fun p => τ.proj_smul g p⟩)).hom

/-- The unitary operators move the frames: `[e, p] u = [e, p u]` on `EG ×_G P`. -/
def borelAct [IsTopologicalGroup G] :
    C((borelConstruction EG).obj (gSpace G P τ.continuous_smul) × StrongUnitary H,
      (borelConstruction EG).obj (gSpace G P τ.continuous_smul)) where
  toFun z := Quot.map (fun p : EG.obj.V × P => (p.1, τ.act p.2 z.2.out))
    (fun p q ⟨g, hg⟩ => ⟨g, by
      subst hg
      exact Prod.ext rfl (τ.smul_act g p.2 z.2.out)⟩) z.1
  continuous_toFun := by
    refine ((isOpenQuotientMap_diagonalOrbit EG (gSpace G P τ.continuous_smul)).prodMap
      IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
    refine continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
    exact continuousOn_univ.1 (τ.continuousOn_act_of_strong
      (Y := (EG.obj.V × P) × StrongUnitary H) (f := fun z => z.1.2) (u := fun z => z.2.out)
      (fun x => (StrongUnitary.continuous_iff.1 continuous_snd x).continuousOn)
      (continuous_snd.comp continuous_fst).continuousOn)

end Supplements
