/-
The weight of the gluing of the first zigzag of a bent cylinder.
-/
import Canon.Bordism.ThreeDimExtendedTQFT
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# The weight of the zigzag

In the gluing of the two bent pieces of a zigzag along `S ⊔ (S̄ ⊔ S)` the three Lagrangians make
a triple of index zero: on the first piece the classes of the first two parts agree and the third
lies in the subspace of `S`, on the second piece the first lies there and the last two agree.

## Main results

* `BordismB.maslovIndexB_zigzag`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set Function

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- Restrictions along two maps of a cylinder over its two ends agree on first classes. -/
theorem map_inEnd_eq_map_outEnd_apply (M : ClosedOrientedManifold 2) {Y : Type}
    [TopologicalSpace Y] (f : C((cylinder M).carrier, Y)) (c : singularCohomologyB ℝ Y ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (f.comp (cylinder M).inEnd) c =
      singularCohomologyB.map ℝ ℝ 1 (f.comp (cylinder M).outEnd) c := by
  rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp,
    map_inEnd_cylinder_eq_map_outEnd]

/-- **The index of the zigzag is zero.** -/
theorem maslovIndexB_zigzag (S : ExtendedSurface)
    (β : LinearMap.BilinForm ℝ
      (singularCohomologyB ℝ (S.sum (S.reverse.sum S)).surface.carrier ℝ 1))
    (hβ : ∀ a ∈ (S.sum (S.reverse.sum S)).lagrangian,
      ∀ b ∈ (S.sum (S.reverse.sum S)).lagrangian, β a b = 0) :
    β.maslovIndexB
      (BordismB.pushLagrangian (((cylinder S.surface).bendIn.sum (cylinder S.surface)).relabelOut
          (sumAssoc S.surface S.surface.reverse S.surface)
          (preserves_sumAssoc S.surface S.surface.reverse S.surface))
        (ExtendedSurface.empty.sum S).lagrangian)
      (S.sum (S.reverse.sum S)).lagrangian
      (BordismB.pullLagrangian ((cylinder S.surface).sum (cylinder S.surface).bendOut)
        (S.sum ExtendedSurface.empty).lagrangian) = 0 := by
  let M := S.surface
  let C := cylinder M
  let il : C(C.carrier, C.carrier ⊕ C.carrier) := ⟨Sum.inl, continuous_inl⟩
  let ir : C(C.carrier, C.carrier ⊕ C.carrier) := ⟨Sum.inr, continuous_inr⟩
  let e₁ : C(M.carrier, M.carrier ⊕ (M.carrier ⊕ M.carrier)) := ⟨Sum.inl, continuous_inl⟩
  let e₂ : C(M.carrier, M.carrier ⊕ (M.carrier ⊕ M.carrier)) :=
    ⟨Sum.inr ∘ Sum.inl, continuous_inr.comp continuous_inl⟩
  let e₃ : C(M.carrier, M.carrier ⊕ (M.carrier ⊕ M.carrier)) :=
    ⟨Sum.inr ∘ Sum.inr, continuous_inr.comp continuous_inr⟩
  let r := fun (e : C(M.carrier, M.carrier ⊕ (M.carrier ⊕ M.carrier))) =>
    singularCohomologyB.map ℝ ℝ 1 e
  have hcomp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(X, Y)) (g : C(Y, Z)) (v : singularCohomologyB ℝ Z ℝ 1),
      singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1 g v) =
        singularCohomologyB.map ℝ ℝ 1 (g.comp f) v := fun f g v =>
    (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 g f) v).symm
  have mem : ∀ v, v ∈ (S.sum (S.reverse.sum S)).lagrangian ↔
      r e₁ v ∈ S.lagrangian ∧ r e₂ v ∈ S.lagrangian ∧ r e₃ v ∈ S.lagrangian := fun v => by
    exact and_congr Iff.rfl (and_congr
      (iff_of_eq (congrArg (· ∈ S.lagrangian) (hcomp _ _ v)))
      (iff_of_eq (congrArg (· ∈ S.lagrangian) (hcomp _ _ v))))
  refine β.maslovIndexB_eq_zero_of_forall_mem hβ fun x hx y hy hxy => ?_
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨d, hd, hdy⟩ := Submodule.mem_map.1 hxy
  have hy' := (mem y).1 hy
  -- the classes of the first piece
  have h₁₂ : r e₁ (singularCohomologyB.map ℝ ℝ 1 (((C.bendIn.sum C).relabelOut
        (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)).outEnd) c) =
      r e₂ (singularCohomologyB.map ℝ ℝ 1 (((C.bendIn.sum C).relabelOut
        (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)).outEnd) c) := by
    refine ((hcomp _ _ c).trans ?_).trans (hcomp _ _ c).symm
    exact (map_inEnd_eq_map_outEnd_apply M il c).symm
  have h₃ : r e₃ (singularCohomologyB.map ℝ ℝ 1 (((C.bendIn.sum C).relabelOut
        (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)).outEnd) c) ∈
      S.lagrangian := by
    refine (congrArg (· ∈ S.lagrangian) ?_).mpr hc.2
    refine ((hcomp _ _ c).trans ?_).trans (hcomp _ _ c).symm
    exact (map_inEnd_eq_map_outEnd_apply M ir c).symm
  -- the classes of the second piece
  have k₁ : r e₁ (singularCohomologyB.map ℝ ℝ 1 (C.sum C.bendOut).inEnd d) ∈ S.lagrangian := by
    refine (congrArg (· ∈ S.lagrangian) ?_).mpr hd.1
    refine ((hcomp _ _ d).trans ?_).trans (hcomp _ _ d).symm
    exact map_inEnd_eq_map_outEnd_apply M il d
  replace k₁ := (congrArg (· ∈ S.lagrangian)
    ((congrArg (r e₁) hdy).trans (map_add (r e₁) _ y))).mp k₁
  have hx₁ := (S.lagrangian.add_mem_iff_left hy'.1).1 k₁
  exact (mem _).2 ⟨hx₁, h₁₂ ▸ hx₁, h₃⟩

end BordismB

end
