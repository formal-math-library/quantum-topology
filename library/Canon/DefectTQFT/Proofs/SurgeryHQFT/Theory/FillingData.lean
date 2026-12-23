/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Combinatorics
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Colours
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralOneFour
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralPentagon
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.BoundaryTriples
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Labelling

/-!
# The dual data of labelled systems and of fillings

Degrees at the edges of the tetrahedra that multiply along every triangle and agree on glued
faces colour the dual graph of a system: a face gets the colour of its triangle, a tetrahedron the
coupon of its orientation.  For the system of a filling the marked points of the ends are the
ends of the dual graph at the free faces.

## Main definitions

* `DefectTQFT.SurgeryHQFT.Labelling.data`: the dual data of a labelled system.
* `DefectTQFT.SurgeryHQFT.fillingLabelling`: the labels of the system of a filling.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open CategoryTheory.PivotalCategoryB (leftDualPairing)
open AbstractSimplicialComplex
open scoped Manifold

universe w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory)

/-- The colour of the face opposite to the vertex `j` of a tetrahedron with labelled edges. -/
def faceColour (g : Fin 4 → Fin 4 → G) (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
    (j : Fin 4) : (γ.component 1).FullSubcategory :=
  triangleColour c (g (j.succAbove 0) (j.succAbove 1)) (g (j.succAbove 1) (j.succAbove 2))
    (g (j.succAbove 0) (j.succAbove 2))
    (hg _ _ _ (Fin.strictMono_succAbove j (by decide)) (Fin.strictMono_succAbove j (by decide)))

variable [PivotalCategoryB C] (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y)

/-- The coupon of a tetrahedron with labelled edges, in the orientation `p`. -/
def tetraCoupon (g : Fin 4 → Fin 4 → G) (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) :
    ∀ p : Bool,
      faceColour c g hg (if p == false then ![1, 3] 0 else ![2, 0] 0) ⊗
          faceColour c g hg (if p == false then ![1, 3] 1 else ![2, 0] 1) ⟶
        faceColour c g hg (if p == true then ![1, 3] 0 else ![2, 0] 0) ⊗
          faceColour c g hg (if p == true then ![1, 3] 1 else ![2, 0] 1)
  | true => N.tetraHom hN
      (@ExactPairing.evaluation C _ _ ((c (g 1 3)).objᘁ : C) (c (g 1 3)).obj
        (leftDualPairing (c (g 1 3)).obj))
      (η_ (c (g 0 2)).obj ((c (g 0 2)).objᘁ : C))
      (faceColour c g hg 2).property (faceColour c g hg 0).property
      (faceColour c g hg 1).property (faceColour c g hg 3).property
  | false => N.tetraNegHom hN
      (@ExactPairing.evaluation C _ _ ((c (g 0 2)).objᘁ : C) (c (g 0 2)).obj
        (leftDualPairing (c (g 0 2)).obj))
      (η_ (c (g 1 3)).obj ((c (g 1 3)).objᘁ : C))
      (faceColour c g hg 1).property (faceColour c g hg 3).property
      (faceColour c g hg 2).property (faceColour c g hg 0).property

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}

/-- **The dual data of a labelled system.** -/
def Labelling.data (L : Labelling G T) : T.DualData (γ.component 1).FullSubcategory where
  obj a := faceColour c (L.deg a.1) (L.trans a.1) a.2
  obj_mate a b h :=
    triangleColour_congr c (L.agree a b h 0 1 (by decide)) (L.agree a b h 1 2 (by decide))
      (L.agree a b h 0 2 (by decide)) _ _
  coupon t := tetraCoupon c N hN (L.deg t) (L.trans t) (T.positive t)

section Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  {W : XCobordism.{0} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

theorem fillingSystem_cell (t : Fin (fillingSystem F).card) :
    (fillingSystem F).cell t = (fillingTet F t).toSingular :=
  rfl

theorem fillingSystem_positive (t : Fin (fillingSystem F).card) :
    (fillingSystem F).positive t = (F.sign (fillingTet F t) == -1) :=
  rfl

/-- Two vertices of a simplex make an edge. -/
theorem pair_vertex_mem_faces {d : ℕ} (s : F.T.Simplex d) (a b : Fin (d + 1)) :
    ({s.vertex a, s.vertex b} : Finset (Fin F.T.numVertices)) ∈ F.T.faces :=
  (F.T.complex.isRelLowerSet_faces s.2.1).2
    (by simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
    (Finset.insert_nonempty _ _)

/-- The degrees of the edges of a filling. -/
def fillingLabelling : Labelling G (fillingSystem F) where
  deg t a b := F.deg φ ((fillingTet F t).vertex b) ((fillingTet F t).vertex a)
  trans t a b d _ _ := by
    refine edgeDegree_trans φ F.T W.charMap F.path ?_
    refine (F.T.complex.isRelLowerSet_faces (fillingTet F t).2.1).2 ?_ (Finset.insert_nonempty _ _)
    simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem]
  agree a b h i l _ := by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    have hf := ((TetraSystem.partner_eq_some_iff F.T _ _).1 hd).2
    have key : ∀ i, (fillingTet F a.1).vertex (a.2.succAbove i) =
        d.1.vertex (d.2.succAbove i) := fun i => by
      rw [← d.1.vertex_face d.2 i, hf]
      exact ((fillingTet F a.1).vertex_face a.2 i).symm
    simp only [fillingTet, Equiv.symm_apply_apply] at key ⊢
    rw [key, key]

end Filling

end DefectTQFT.SurgeryHQFT

end
