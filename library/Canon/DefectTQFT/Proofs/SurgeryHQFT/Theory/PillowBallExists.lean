/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowModel
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowSlices
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.StarValue
import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralBraiding
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The balls of pillows in the neutral theory

The two systems of the pillow, labelled by degrees on five places, make a ball of a pillow in the
neutral component of a `G`-modular category.  The drawing of the tetrahedron is one straight
ribbon, that of the pillow is two coupons with the ribbon of the face `034` closed up, whose value
is the product of the three dimensions by the pillow identity of neutral objects.

## Main definitions

* `DefectTQFT.SurgeryHQFT.plainLabelling`, `DefectTQFT.SurgeryHQFT.splitLabelling`: the labels.

## Main results

* `DefectTQFT.SurgeryHQFT.hasPillowBall`: every pillow has its ball.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality leftDualPairing)
open DefectTQFT.Pillow
open DefectTQFT.ModelBall (pillowMissing pillowPlaces)

universe w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) (σ : Bool)

/-- Glued faces of the second system have the same three places. -/
theorem places_mate : ∀ a b, splitMate a = some b → ∀ i : Fin 3,
    (pillowMissing a.1).succAbove (a.2.succAbove i) =
      (pillowMissing b.1).succAbove (b.2.succAbove i) := by
  decide

/-- Corresponding free faces of the two systems have the same three places. -/
theorem places_freeFace : ∀ (j : Fin 4) (i : Fin 3),
    (4 : Fin 5).succAbove (j.succAbove i) =
      (pillowMissing (freeFace j).1).succAbove ((freeFace j).2.succAbove i) := by
  decide

/-- The labels of the tetrahedron. -/
def plainLabelling : Labelling G (onBall σ plain) where
  deg _ a b := g ((4 : Fin 5).succAbove a) ((4 : Fin 5).succAbove b)
  trans _ _ _ _ hab hbd :=
    hg _ _ _ (Fin.strictMono_succAbove _ hab) (Fin.strictMono_succAbove _ hbd)
  agree _ _ h := nomatch h

/-- The labels of the three tetrahedra. -/
def splitLabelling : Labelling G (onBall σ split) where
  deg t a b := g ((pillowMissing t).succAbove a) ((pillowMissing t).succAbove b)
  trans _ _ _ _ hab hbd :=
    hg _ _ _ (Fin.strictMono_succAbove _ hab) (Fin.strictMono_succAbove _ hbd)
  agree a b h i l _ := by
    show g ((pillowMissing a.1).succAbove (a.2.succAbove i))
        ((pillowMissing a.1).succAbove (a.2.succAbove l)) = g _ _
    rw [places_mate a b h i, places_mate a b h l]

section Colour

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory)

/-- Faces with the same three places have the same colour. -/
theorem faceColour_places {m m' : Fin 5} {j j' : Fin 4}
    (h : ∀ i, m.succAbove (j.succAbove i) = m'.succAbove (j'.succAbove i)) :
    faceColour c (fun a b => g (m.succAbove a) (m.succAbove b))
        (fun _ _ _ hab hbd =>
          hg _ _ _ (Fin.strictMono_succAbove _ hab) (Fin.strictMono_succAbove _ hbd)) j =
      faceColour c (fun a b => g (m'.succAbove a) (m'.succAbove b))
        (fun _ _ _ hab hbd =>
          hg _ _ _ (Fin.strictMono_succAbove _ hab) (Fin.strictMono_succAbove _ hbd)) j' :=
  triangleColour_congr c (congrArg₂ g (h _) (h _)) (congrArg₂ g (h _) (h _))
    (congrArg₂ g (h _) (h _)) _ _

end Colour

/-- A diagram with the figure of the straight ribbon and no coupons. -/
theorem exists_straight_diagram {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) :
    ∃ D : Diagram (axisBoundary X) (axisBoundary X),
      D.figure = (straight X).figure ∧ IsEmpty (Fin D.graph.coupons) := by
  have key : ∀ A B : Boundary C, A = (straight X).boundary 0 → B = (straight X).boundary 1 →
      ∃ D : Diagram A B, D.figure = (straight X).figure ∧ IsEmpty (Fin D.graph.coupons) := by
    rintro _ _ rfl rfl
    exact ⟨(straight X).diagram, (straight X).figure_diagram, ⟨fun c => c.elim0⟩⟩
  exact key _ _ (Boundary.eq_of_pts_eq (pts_axisBoundary X 0 (Or.inl rfl)))
    (Boundary.eq_of_pts_eq (pts_axisBoundary X 1 (Or.inr rfl)))

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- The dimensions of a colour, of its dual and from the right are one scalar. -/
theorem colourDim_scalars (hS : S.IsGModular) (c : ∀ g, (S.grading.component g).FullSubcategory)
    (a : G) :
    PivotalCategoryB.dim (c a).obj = colourDim (k := k) c a • 𝟙 (𝟙_ C) ∧
      PivotalCategoryB.dim ((c a).objᘁ : C) = colourDim (k := k) c a • 𝟙 (𝟙_ C) ∧
      PivotalCategoryB.rightTrace (𝟙 (c a).obj) = colourDim (k := k) c a • 𝟙 (𝟙_ C) := by
  have : IsSpherical C := hS.2.1
  have hunit := Grading.IsGFusion.unit_end k hS.1
  have h : ∀ X : C, PivotalCategoryB.dim X = PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C) := fun X =>
    (endScalar_smul_id_eq hunit (PivotalCategoryB.dim X)).symm
  refine ⟨h _, (h _).trans ?_, (IsSpherical.leftTrace_eq_rightTrace _).symm.trans (h _)⟩
  rw [PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]
  rfl

/-- **Every pillow has its ball** in the neutral component of a `G`-modular category. -/
theorem hasPillowBall (hS : S.IsGModular) (c : ∀ g, (S.grading.component g).FullSubcategory) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    HasPillowBall k c (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS) σ g hg := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let N := NeutralBraiding.ofCrossed S
  let hN : ∀ {Y : C}, S.grading.component 1 Y → N.mem Y := fun h => h
  let d₀ := (plainLabelling g hg (!σ)).data c N hN
  let d₁ := (splitLabelling g hg (!σ)).data c N hN
  let X : (S.grading.component 1).FullSubcategory := d₀.obj ((0 : Fin 1), 1)
  have h₀ : arcColour (!σ) d₁ 0 = X := by
    cases σ <;> exact faceColour_places g hg c (by decide)
  have h₄ : arcColour (!σ) d₁ 4 = X := by
    cases σ <;> exact faceColour_places g hg c (by decide)
  have hfree : ∀ j, d₀.obj ((0 : Fin 1), j) = d₁.obj (freeFace j) := fun j =>
    faceColour_places g hg c (places_freeFace j)
  have hbase : ∀ j, d₀.obj ((0 : Fin 1), j) = d₁.obj ((0 : Fin 3), j) := fun _ => rfl
  have hcoupon : Arrow.mk (d₀.coupon (0 : Fin 1)) = Arrow.mk (d₁.coupon (0 : Fin 3)) := rfl
  obtain ⟨D₀, hD₀, hD₀'⟩ := exists_straight_diagram X
  obtain ⟨D₁, hD₁⟩ := Pillow.exists_diagram (col := pillowColouring (!σ) d₁) h₀ h₄
  refine ⟨4, model (!σ) d₀ d₁ X rfl h₀ h₄ hfree hbase hcoupon D₀ D₁ hD₀ hD₀' hD₁, (0 : Fin 1),
    Equiv.refl (Fin 3), pillowCoordinates_model (!σ) d₀ d₁ X rfl h₀ h₄ hfree hbase hcoupon D₀ D₁
      hD₀ hD₀' hD₁, ?_, ?_, ?_, ?_, ?_⟩
  · show xor (!σ) true = σ
    cases σ <;> rfl
  · intro t
    show xor (!σ) (decide (t ≠ 1)) = xor σ (decide (t = 1))
    cases σ <;> simp
  · intro i
    cases i <;> exact fun _ _ => rfl
  · intro i
    cases i <;> exact fun _ => rfl
  have hθ := (isModular_neutral hS).1.2
  show D₁.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary X) =
    _ • D₀.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary X)
  rw [presentedVal_straight hθ X D₀ hD₀, presentedVal_pillow hθ h₀ h₄ hD₁]
  have key : ∀ {E A B : (S.grading.component 1).FullSubcategory} (p : E = A) (q : B = E)
      (T : A ⟶ B) (a : k), T = a • eqToHom (p.symm.trans q.symm) →
      eqToHom p ≫ T ≫ eqToHom q = a • 𝟙 E := by
    rintro E A B rfl rfl T a rfl
    simp
  refine key _ _ _ _ ?_
  dsimp only [Pivotal.leftPartialTrace]
  rw [← leftDualPairing_coevaluation_eq_twistedPairing]
  have dims := colourDim_scalars hS c
  cases σ
  all_goals
    rw [show lowerMap (pillowColouring _ d₁) = N.tetraNegHom hN _ _ _ _ _ _ from
        (Category.id_comp _).trans (Category.comp_id _),
      show upperMap (pillowColouring _ d₁) = N.tetraHom hN _ _ _ _ _ _ from
        (Category.id_comp _).trans (Category.comp_id _)]
    exact N.pillowHom_eq_smul_id hN (fun _ h => S.grading.rightDual_mem h) _ _ _ _
      (dims (g 0 4)).2.1 (dims (g 2 4)).2.2 (dims (g 3 4)).1

end DefectTQFT.SurgeryHQFT

end
