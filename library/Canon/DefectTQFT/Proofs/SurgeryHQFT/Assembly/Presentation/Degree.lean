/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Degree
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# The degrees of paths under a map to a pointed space

A choice of paths from the base point to all points of a space turns a path into a loop, so a map
to the space gives degrees of paths.

## Main definitions

* `DefectTQFT.SurgeryHQFT.mapDegree φ γ f`: the degrees.

## Main results

* `DefectTQFT.SurgeryHQFT.mapDegree_of_loop`: a loop at the base point has the degree of its
  class.
-/

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) (γ : ∀ z, Path x z)

/-- The loop of a path: out along the chosen path, along it, and back. -/
def closeUp {a b : X} (p : Path a b) : Path x x :=
  (γ a).trans (p.trans (γ b).symm)

theorem closeUp_trans {a b c : X} (p : Path a b) (q : Path b c) :
    ((closeUp γ p).trans (closeUp γ q)).Homotopic (closeUp γ (p.trans q)) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [closeUp, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _) _ _,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The degree of a path of a space with a map to `X`: the class of the loop of its image. -/
def mapDegree {W : Type} [TopologicalSpace W] (f : C(W, X)) : PathDegree W G where
  deg p := φ (FundamentalGroup.Concat.mk (closeUp γ (p.map f.continuous)))
  deg_congr h := congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e))
    (Quotient.sound ((Path.Homotopic.refl _).hcomp ((h.map f).hcomp (Path.Homotopic.refl _)))))
  deg_trans p q := by
    rw [← map_mul, FundamentalGroup.Concat.mk_mul_mk, Path.map_trans]
    exact congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e))
      (Quotient.sound (closeUp_trans γ _ _).symm))

/-- A loop at the base point has the degree of its class. -/
theorem mapDegree_of_loop (hγ : γ x = Path.refl x) {W : Type} [TopologicalSpace W] (f : C(W, X))
    {a : W} (h : f a = x) (p : Path a a) :
    φ (FundamentalGroup.Concat.mk ((p.map f.continuous).cast h.symm h.symm)) =
      (mapDegree φ γ f).deg p := by
  suffices key : ∀ (u : X) (q : Path u u) (hu : u = x),
      φ (FundamentalGroup.Concat.mk (q.cast hu.symm hu.symm)) =
        φ (FundamentalGroup.Concat.mk (closeUp γ q)) from key _ _ h
  rintro u q rfl
  refine congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e)) ?_)
  rw [closeUp, hγ]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl]

end DefectTQFT.SurgeryHQFT

end
