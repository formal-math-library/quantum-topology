/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Points
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Weight
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation

/-!
# The rim of a graph

The triangles on the two sheets of every coupon, with the paths at their corners and the weight of
the splittings of the colours, are a rim of the graph of a filling.  A map of fillings that carries
graphs into graphs carries triangles and paths along.

## Main definitions

* `FurtherProofs.HQFTComparison.graphRim`: the rim.

## Main results

* `FieldTheoryResults.CutExterior.rimPoint_image`: the sheets follow images of graphs.
* `FurtherProofs.HQFTComparison.rimImage_graphRim`: triangles and paths follow them.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- A triangle of a coupon: the slot, the copy and the place at the slit. -/
abbrev RimIndex {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : Type :=
  (c : Fin Γ.coupons) × Bool × Fin (Γ.size c) × Fin 4

/-- The triangle on the thickened graph. -/
def rimFace {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (i : RimIndex Γ) :
    C(stdSimplex ℝ (Fin 3), W.W) :=
  (rimSheet Γ i.1 i.2.1).comp (stdFace (Γ.size_pos i.1) (cellTriangle i.2.2.1 i.2.2.2))

theorem rimFace_mem_frontier {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (i : RimIndex Γ)
    (q : stdSimplex ℝ (Fin 3)) : rimFace Γ i q ∈ frontier (HQFTExterior.graphBody Γ) :=
  rimSheet_mem_frontier Γ i.1 i.2.1 _

theorem rimFace_vertex {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (i : RimIndex Γ) (l : Fin 3) :
    rimFace Γ i (stdSimplex.vertex l) =
      rimVertex Γ (cellVertex Γ i.1 i.2.1 i.2.2.1 i.2.2.2 l) :=
  rimSheet_stdFace_vertex Γ i.1 i.2.1 i.2.2.1 i.2.2.2 l

theorem stdFace_cast {r r' : ℕ} (e : r = r') (hr : 0 < r) (hr' : 0 < r') (j : Fin r) (m : Fin 4)
    (q : stdSimplex ℝ (Fin 3)) :
    (stdFace hr' (cellTriangle (Fin.cast e j) m) q : ℂ) = stdFace hr (cellTriangle j m) q := by
  subst e
  rfl

section Image

open FurtherProofs.HQFTComparison (arcImage)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P Q : Filling S φ} {i : P.bare.W → Q.bare.W}

/-- The arcs at the slots of a copy follow the image. -/
theorem sideArc_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) (b : Bool)
    (j : Fin (P.graph.size c)) :
    sideArc Q.graph (F.index c) b (Fin.cast (F.size_eq c) j) =
      arcImage F (sideArc P.graph c b j) := by
  cases b
  · rfl
  refine Q.graph.perm.symm_apply_eq.2 ?_
  have hp := F.perm_eq (P.graph.perm.symm ⟨c, j⟩)
  rw [Equiv.apply_symm_apply] at hp
  exact hp.symm

/-- **The sheets of a coupon follow images of graphs.** -/
theorem rimPoint_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) (b : Bool) {z : ℂ}
    (hz : z ∈ couponPage (P.graph.size c)) :
    rimPoint Q.graph (F.index c) b z = i (rimPoint P.graph c b z) := by
  have hs := F.size_eq c
  by_cases hn : ∃ j : Fin (P.graph.size c), ‖z - (j : ℕ)‖ ≤ 1 / 16
  · obtain ⟨j, hj⟩ := hn
    rcases le_or_gt ‖z - (j : ℕ)‖ (1 / 20 + stripWidth / 2) with h | h
    · rw [rimPoint_of_tube P.graph c b h,
        rimPoint_of_tube Q.graph (F.index c) b (j := Fin.cast hs j) h, sideArc_image]
      exact F.arc_eq _ _ (tubeBox_mem b (hz.2.2 j) h)
    · rw [rimPoint_of_port P.graph c b hj h,
        rimPoint_of_port Q.graph (F.index c) b (j := Fin.cast hs j) hj h]
      simp only [Fin.val_cast, ← hs]
      exact F.coupon_eq c _ (couponBox_portPush_mem (P.graph.size_pos c) b j h.le hj)
  · push Not at hn
    have hn' : ∀ j : Fin (Q.graph.size (F.index c)), 1 / 16 < ‖z - (j : ℕ)‖ := fun j =>
      hn (Fin.cast hs.symm j)
    rw [rimPoint_of_far P.graph c b hn, rimPoint_of_far Q.graph (F.index c) b hn', ← hs]
    exact F.coupon_eq c _ (couponBox_farPush_mem (P.graph.size_pos c) b hz)

/-- The index of the image of a triangle. -/
def imageIndex (F : P.GraphImage Q i) (t : RimIndex P.graph) : RimIndex Q.graph :=
  ⟨F.index t.1, t.2.1, Fin.cast (F.size_eq t.1) t.2.2.1, t.2.2.2⟩

theorem rimFace_image (F : P.GraphImage Q i) (t : RimIndex P.graph) (q : stdSimplex ℝ (Fin 3)) :
    rimFace Q.graph (imageIndex F t) q = i (rimFace P.graph t q) := by
  exact (congrArg (rimPoint Q.graph (F.index t.1) t.2.1)
    (stdFace_cast (F.size_eq t.1) (P.graph.size_pos t.1) (Q.graph.size_pos _) t.2.2.1 t.2.2.2 q)
    ).trans (rimPoint_image F t.1 t.2.1
      (stdFace (P.graph.size_pos t.1) (cellTriangle t.2.2.1 t.2.2.2) q).2)

/-- Triangles at the images of coupons are images of triangles. -/
theorem exists_imageIndex_eq (F : P.GraphImage Q i) (t : RimIndex Q.graph)
    (ht : t.1 ∈ range F.index) : ∃ t', imageIndex F t' = t := by
  obtain ⟨c, b, j, m⟩ := t
  obtain ⟨c₀, rfl⟩ : c ∈ range F.index := ht
  exact ⟨⟨c₀, b, Fin.cast (F.size_eq c₀).symm j, m⟩, rfl⟩

theorem cellSide_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) (b : Bool)
    (j : Fin (P.graph.size c)) (m : Fin 4) (l l' : Fin 3) :
    cellSide Q.graph (F.index c) b (Fin.cast (F.size_eq c) j) m l l' =
      i (cellSide P.graph c b j m l l') :=
  rimFace_image F ⟨c, b, j, m⟩ _

theorem cellMiddle_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) (b : Bool)
    (j : Fin (P.graph.size c)) (m : Fin 4) :
    cellMiddle Q.graph (F.index c) b (Fin.cast (F.size_eq c) j) m =
      i (cellMiddle P.graph c b j m) :=
  rimFace_image F ⟨c, b, j, m⟩ _

theorem slitSide_image (F : P.GraphImage Q i) (a : P.graph.Arc) (d : Bool) :
    slitSide Q.graph (arcImage F a) d = i (slitSide P.graph a d) := by
  cases d <;> exact cellSide_image F a.1 false a.2 _ _ _

theorem firstSide_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) (b : Bool) :
    firstSide Q.graph (F.index c) b = i (firstSide P.graph c b) :=
  cellSide_image F c b ⟨0, P.graph.size_pos c⟩ _ _ _

theorem lastSide_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) (b : Bool) :
    lastSide Q.graph (F.index c) b = i (lastSide P.graph c b) := by
  rw [lastSide, lastSide, ← cellSide_image F]
  exact congrArg (cellSide Q.graph (F.index c) b · 3 0 2)
    (Fin.ext (congrArg (· - 1) (F.size_eq c).symm))

theorem sheetCells_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) (b : Bool)
    {J I₀ : Type*} (χ : Q.bare.W → J) (s : Q.bare.W → I₀) :
    sheetCells Q.graph (F.index c) b χ s = sheetCells P.graph c b (χ ∘ i) (s ∘ i) := by
  rw [sheetCells, sheetCells, List.ofFn_congr (F.size_eq c).symm]
  simp only [comp_apply, cellSide_image F, cellMiddle_image F]

end Image

end FieldTheoryResults.CutExterior

namespace FurtherProofs.HQFTComparison

open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C}
  (hγ : γ.IsGFusion k) (R : Reps k γ)
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)

/-- **The rim of the graph of a filling.** -/
def graphRim (P : Filling (Crossing.structure' hγ.anchor cr) φ) : GraphRim P R where
  card := Fintype.card (RimIndex P.graph)
  face t := rimFace P.graph ((Fintype.equivFin (RimIndex P.graph)).symm t)
  face_mem t q := rimFace_mem_frontier P.graph _ q
  vertex_mem t l := by rw [rimFace_vertex]; exact rimVertex_mem P.graph _
  path := rimPath P
  weight := rimWeight hγ R dec P
  isRimFunctional_weight := isRimFunctional_rimWeight hγ R dec P

theorem exists_graphRim_face_eq (P : Filling (Crossing.structure' hγ.anchor cr) φ)
    (t : RimIndex P.graph) : ∃ t', (graphRim hγ R dec P).face t' = rimFace P.graph t :=
  ⟨Fintype.equivFin (RimIndex P.graph) t, congrArg (rimFace P.graph) (Equiv.symm_apply_apply _ t)⟩

/-- **Triangles and paths of the rim follow images of graphs.** -/
theorem rimImage_graphRim {P Q : Filling (Crossing.structure' hγ.anchor cr) φ}
    {i : P.bare.W → Q.bare.W} (F : P.GraphImage Q i) :
    RimImage (graphRim hγ R dec P) (graphRim hγ R dec Q) i where
  face_eq t := by
    obtain ⟨t', ht'⟩ := exists_graphRim_face_eq hγ R dec Q
      (imageIndex F ((Fintype.equivFin (RimIndex P.graph)).symm t))
    exact ⟨t', fun q => by rw [ht', rimFace_image]; rfl⟩
  path_eq t l h := by
    have key : ∀ (p : ↥P.graph.supportᶜ) (v : RimVertex P.graph),
        (p : P.bare.W) = rimVertex P.graph v → ∀ h : i (p : P.bare.W) ∈ Q.graph.supportᶜ,
        ∃ e : P.map p = Q.map ⟨i p, h⟩,
          ((rimPath Q ⟨i p, h⟩).cast e rfl).Homotopic (rimPath P p) := by
      rintro ⟨_, hp⟩ v rfl h
      exact rimPath_image F v h
    exact key ⟨_, (graphRim hγ R dec P).vertex_mem t l⟩ _ (rimFace_vertex P.graph _ l) h

/-- Every triangle at the image of a coupon is the image of one. -/
theorem exists_face_eq_image {P Q : Filling (Crossing.structure' hγ.anchor cr) φ}
    {i : P.bare.W → Q.bare.W} (F : P.GraphImage Q i) (t : Fin (graphRim hγ R dec Q).card)
    (ht : ((Fintype.equivFin (RimIndex Q.graph)).symm t).1 ∈ range F.index) :
    ∃ t', ∀ q, (graphRim hγ R dec Q).face t q = i ((graphRim hγ R dec P).face t' q) := by
  obtain ⟨u, hu⟩ := exists_imageIndex_eq F _ ht
  obtain ⟨t', ht'⟩ := exists_graphRim_face_eq hγ R dec P u
  exact ⟨t', fun q => by rw [ht', ← rimFace_image F u q, hu]; rfl⟩

end FurtherProofs.HQFTComparison

end
