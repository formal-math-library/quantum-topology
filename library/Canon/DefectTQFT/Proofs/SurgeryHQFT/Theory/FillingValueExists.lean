/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndTracks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingValue

/-!
# Every filling has a linear map

The system of a filling is oriented, its free faces are once differentiable and end at the marked
points, so smoothing tracks and regularisation give its dual graph a linear map.

## Main results

* `DefectTQFT.SurgeryHQFT.isValueData_filling`: the system of a filling has the data of a value.
* `DefectTQFT.SurgeryHQFT.exists_isFillingValue`: every filling has a linear map.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open scoped Manifold

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) {k : Type w} [Field k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] {γ : Grading G A}
  [RightRigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory)
  (N : NeutralBraiding A) (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T))
  {W : WeightedXCobordism X x} {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}

omit [Linear k A] [RightRigidCategory (γ.component 1).FullSubcategory] in
/-- The system of a filling has the data of a value. -/
theorem isValueData_filling (F : Filling W.toXCobordism a b) :
    IsValueData (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b)
      (cobordismBordism W.toXCobordism) ((fillingLabelling φ F).data c N hN) :=
  ⟨fun _ he => exists_germ_filling F he, marksMatch_fillingData φ c N hN W F⟩

/-- **Every filling has a linear map.** -/
theorem exists_isFillingValue (F : Filling W.toXCobordism a b) :
    ∃ f, IsFillingValue φ c N hN map F f := by
  have hm := marksMatch_fillingData φ c N hN W F
  have hv := isValueData_filling φ c N hN (W := W) F
  obtain ⟨e, hB, q, q', hq, hq', hin, hout, hor, hleg, hsm⟩ :=
    TetraSystem.exists_smoothing_tracks (S := markSurface φ c W.base₀ a)
      (S' := markSurface φ c W.base₁ b) (V := cobordismBordism W.toXCobordism)
      (isOriented_filling F) hv.free_smooth hm.bottom hm.top
  obtain ⟨g, hg⟩ := TetraSystem.DualData.exists_isGraphMap
    (d := (fillingLabelling φ F).data c N hN) (map := map) (n := W.weight) hq hq' hin hout
    (hor _ (isOriented_filling F)) hsm
    (hm.map_of_legFrame_eq e hB hleg)
  exact ⟨_, g, hg, rfl⟩

end DefectTQFT.SurgeryHQFT

end
