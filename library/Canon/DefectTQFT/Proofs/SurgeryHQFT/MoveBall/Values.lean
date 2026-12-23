/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Coupons
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.FiveFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Relation

/-!
# The ball of a pattern of two places from the values of its drawings

In the neutral component of a `G`-modular category the colours and coupons of the five cells are
those of the ten triangles and the five tetrahedra of the places.  Five cells with one column make
the ball of a pattern with two places as soon as the slab values of the three-cell drawing and of
the two-cell drawing differ by the dimension of the colour of the edge of the pattern.

## Main results

* `DefectTQFT.MoveBall.cellColour_eq_placeColour`: the colour of a face.
* `DefectTQFT.MoveBall.cellCoupon_true`, `DefectTQFT.MoveBall.cellCoupon_false`: the coupons.
* `DefectTQFT.MoveBall.FiveCells.hasMoveBall_pair`: the ball.
-/

open CategoryTheory MonoidalCategory TensorCat Set Autonomous RibbonGraphB
open DGGPR.Spanning (column columnSlab)
open LatticeConjectures.Skein (IsSpaceChart)
open TangleB.RibbonCat (signedObj)
open scoped Manifold Topology

universe w' v

noncomputable section

namespace DefectTQFT.MoveBall

open SurgeryHQFT (placeColour posCoupon negCoupon colourDim HasMoveBall edgesOn)

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

omit [MonoidalLinear k C] [PivotalCategoryB C] in
/-- A face has the colour of its three places. -/
theorem cellColour_eq_placeColour (l : Fin 5) (j : Fin 4) {a b d : Fin 5} (hab : a < b)
    (hbd : b < d) (h₀ : l.succAbove (j.succAbove 0) = a) (h₁ : l.succAbove (j.succAbove 1) = b)
    (h₂ : l.succAbove (j.succAbove 2) = d) :
    cellColour g hg c l j = placeColour S c g hg a b d hab hbd := by
  subst h₀ h₁ h₂
  rfl

omit [MonoidalLinear k C] in
/-- A positive cell has the positive coupon of its four places. -/
theorem cellCoupon_true (l : Fin 5) :
    cellCoupon g hg c (NeutralBraiding.ofCrossed S) (fun h => h) l true =
      Arrow.mk (posCoupon S c g hg (l.succAbove 0) (l.succAbove 1) (l.succAbove 2) (l.succAbove 3)
        (Fin.strictMono_succAbove l (by decide)) (Fin.strictMono_succAbove l (by decide))
        (Fin.strictMono_succAbove l (by decide))) :=
  rfl

omit [MonoidalLinear k C] in
/-- A negative cell has the negative coupon of its four places. -/
theorem cellCoupon_false (l : Fin 5) :
    cellCoupon g hg c (NeutralBraiding.ofCrossed S) (fun h => h) l false =
      Arrow.mk (negCoupon S c g hg (l.succAbove 0) (l.succAbove 1) (l.succAbove 2) (l.succAbove 3)
        (Fin.strictMono_succAbove l (by decide)) (Fin.strictMono_succAbove l (by decide))
        (Fin.strictMono_succAbove l (by decide))) :=
  rfl

namespace FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} (σ : Bool) (hS : S.IsGModular)

/-- **The ball of a pattern of two places**: five cells with one column and two front pictures,
whose slab values from the bottom to the top differ by the dimension of the colour of the edge of
the pattern. -/
theorem hasMoveBall_pair {a b : Fin 5} (hab : a < b) (F : FiveCells K {a, b}) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (_ : IsCompact K) (_ : ∀ i, (F.system σ i).IsInnerRegular)
      (_ : ∀ p ∈ ({a, b} : Finset (Fin 5)), ∀ q ∉ ({a, b} : Finset (Fin 5)),
        ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
          cellChart (F.cell p) (TetraSystem.inward (TetraSystem.place p q) w.1 w.2.1 w.2.2) =
            cellChart (F.cell q) (TetraSystem.inward (TetraSystem.place q p) w.1 w.2.1 w.2.2))
      (bottom top : Boundary (S.grading.component 1).FullSubcategory)
      (_ : bottom.IsCentred) (_ : top.IsCentred)
      (drawing : Bool → Diagram bottom top)
      (_ : ∀ i x, ∀ q ∈ unitSquare, ((drawing i).plaque x q).1 = 1 / 2 ∧
        ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((drawing i).plaque x) q (0, 1) = (0, 0, s))
      (chart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (domain : Set (ℝ × ℝ × ℝ))
      (_ : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) chart
        domain)
      (_ : column ⊆ domain) (_ : MapsTo chart domain (interior K))
      (rest : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
          TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × (S.grading.component 1).FullSubcategory) ×
        Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (S.grading.component 1).FullSubcategory))
      (_ : ∀ z ∈ rest.1, z.1 ∉ chart '' columnSlab)
      (_ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ chart '' column)
      (_ : ∀ i, Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
          ((F.labelling σ g hg i).data c (NeutralBraiding.ofCrossed S) (fun h => h)).spaceFigure =
        rest ⊔ Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) chart
          (RT.drawingColumn bottom top (drawing i).figure))
      (W : Bool → Finset (ℝ × ℝ)) (L : Bool → Set ℝ)
      (_ : ∀ i, (drawing i).IsLevelled (W i) (L i)) (P Q : ∀ i, (drawing i).Row)
      (_ : ∀ i, (P i).height = 0) (_ : ∀ i, (Q i).height = 1)
      (u w : List ((S.grading.component 1).FullSubcategory × Bool))
      (eu : ∀ i, (P i).word = u) (ew : ∀ i, (Q i).word = w)
      (f : Bool → (listObj signedObj u ⟶ listObj signedObj w))
      (_ : ∀ i, Diagram.HasSlabValue (GModular.isModular_neutral hS).1.2 (drawing i) (W i) (L i)
        (P i) (Q i) ((castIso signedObj (eu i)).hom ≫ f i ≫ (castIso signedObj (ew i)).inv))
      (_ : f true = colourDim (k := k) c (g a b) • f false),
      HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
        (GModular.isModular_neutral hS) σ {a, b} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro hK hreg hgerm bottom top hbottom htop drawing hup chart domain hchart hcolumn
    hinterior rest hstrands hcoupons hfigure W L hlev P Q hP hQ u w eu ew f hf hrel
  refine F.hasMoveBall σ hK hreg hgerm bottom top hbottom htop drawing hup chart domain hchart
    hcolumn hinterior rest hstrands hcoupons hfigure ?_
  rw [SurgeryHQFT.prod_edgesOn_pair _ hab, SurgeryHQFT.prod_edgesOn_compl_pair _ hab, one_smul]
  exact Diagram.presentedVal_smul_of_slabValues _ hbottom htop (hlev false) (hlev true) (hP false)
    (hQ false) (hP true) (hQ true) (eu false) (ew false) (eu true) (ew true) (hf false) (hf true)
    hrel

end FiveCells

end DefectTQFT.MoveBall

end
