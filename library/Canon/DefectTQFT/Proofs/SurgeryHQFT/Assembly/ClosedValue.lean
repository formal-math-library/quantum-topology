/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Relabel
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.UnionLaws
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant

/-!
# The number of a closed cobordism with empty marked bases

Read through the units of its empty bases, the map of a graph in a connected cobordism with empty
bases is the anomaly factor of the weight times the invariant of the graph.

## Main results

* `DefectTQFT.SurgeryHQFT.markUnit_map_of_isGraphInvariant`: the number.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) {k : Type v} [Field k] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [Linear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RightRigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory)
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {D₀ : k}

/-- **The number of a graph in a connected cobordism with empty bases** is the anomaly factor of
the weight times its invariant at weight `0`. -/
theorem markUnit_map_of_isGraphInvariant (Z : RTTheory k θ D₀) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    [hconn : ConnectedSpace W.toXCobordism.W] (a : Mark x W.base₀.toXManifold)
    (b : Mark x W.base₁.toXManifold)
    (Γ : CobordismGraph (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b)
      (cobordismBordism W.toXCobordism))
    (n : ℤ) (T : RibbonGraphB.InManifold (γ.component 1).FullSubcategory
      W.toXCobordism.orientation.toOrientation)
    (hT : T.figure = Γ.figure) {z : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D₀ T 0 z) :
    markUnit φ c Z.isGraphTQFT.1 (M := W.base₁) h₁ b
        ((Z.map ⟨cobordismBordism W.toXCobordism, Γ, n⟩).hom
          ((markUnit φ c Z.isGraphTQFT.1 (M := W.base₀) h₀ a).symm 1)) =
      ReshetikhinTuraev.anomalyFactor k θ D₀ n * z := by
  have hZ := Z.isGraphTQFT.1
  let ea := emptyMarkIso φ c (M := W.base₀) h₀ a
  let eb := emptyMarkIso φ c (M := W.base₁) h₁ b
  obtain ⟨Γ₁, hf₁, -, hm₁⟩ := exists_relabelIn hZ ea.toDiffeomorph ea.preserves ea.image_marks
    (Or.inr ea.comap_lagrangian) Γ
  obtain ⟨Γ₂, hf₂, -, hm₂⟩ := exists_relabelOut hZ eb.symm.toDiffeomorph eb.symm.preserves
    eb.symm.image_marks (Or.inr eb.symm.comap_lagrangian) Γ₁
  let Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface
      (γ.component 1).FullSubcategory) DecoratedSurface.empty := ⟨_, Γ₂, n⟩
  obtain ⟨T', hT', -, hval⟩ :=
    SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT Y hconn
  have hfig : T'.figure = T.figure := hT'.trans ((hf₂.trans hf₁).trans hT.symm)
  have h := hval z (SkeinStructure.IsGraphInvariant.congr_figure hz hfig)
  rw [show Z.map Y = _ from hm₂ n, hm₁ n] at h
  have hinv : (diffeoTransport hZ eb.symm.toDiffeomorph eb.symm.preserves eb.symm.image_marks
      (Or.inr eb.symm.comap_lagrangian)).hom =
      (diffeoTransport hZ eb.toDiffeomorph eb.preserves eb.image_marks
        (Or.inr eb.comap_lagrangian)).inv := by
    rw [← cancel_epi (diffeoTransport hZ eb.toDiffeomorph eb.preserves eb.image_marks
      (Or.inr eb.comap_lagrangian)).hom, Iso.hom_inv_id, diffeoTransport_comp hZ,
      diffeoTransport_refl hZ fun p => eb.toDiffeomorph.symm_apply_apply p, Iso.refl_hom]
  rw [hinv] at h
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h
  simp only [Category.assoc, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul, mul_one] at h1
  exact h1

end DefectTQFT.SurgeryHQFT

end
