/-
The vertices of each tetrahedron of the straight collar system are distinct.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagTriangulation.Numbering
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.PatternFlags
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Straight

/-!
# Distinct vertices

In a piece of the prism the vertices above are corners of one triangle and those below centres of
different dimensions.  A layer adds tetrahedra with one vertex half way up.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.injective_vertex_straightCollar`: the vertices are distinct.
-/

open Set Function DefectTQFT
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)

/-- Height and place of a label in the prism over a triangle. -/
theorem cylinderDiffeomorph_prismPoint_vertex (i : Fin P.card) (l : Fin 10) :
    ((BordismB.cylinderDiffeomorph S (P.prismPoint i (stdSimplex.vertex l))).1 : ℝ) =
        (if (l : ℕ) < 3 then 1 else 0) ∧
      (BordismB.cylinderDiffeomorph S (P.prismPoint i (stdSimplex.vertex l))).2 =
        P.tri i (labelPoint l) := by
  simp only [prismPoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk, cylinderDiffeomorph_level]
  refine ⟨?_, congrArg (P.tri i) (Subtype.ext (funext fun r => ?_))⟩
  · rw [prismHeight_eq_sum, Finset.sum_eq_single l
      (fun b _ hb => by simp [stdSimplex.vertex_coe, hb]) fun h => absurd (Finset.mem_univ l) h]
    simp [stdSimplex.vertex_coe]
  · show spanMap labelPoint _ r = labelPoint l r
    rw [spanMap_apply, Finset.sum_eq_single l
      (fun b _ hb => by simp [stdSimplex.vertex_coe, hb]) fun h => absurd (Finset.mem_univ l) h]
    simp [stdSimplex.vertex_coe]

/-- The vertices of a piece are distinct. -/
theorem injective_vertex_flagCylinder (t : Fin P.flagCylinder.card) :
    Injective fun a => P.flagCylinder.cell t (stdSimplex.vertex a) := by
  show Injective fun a => P.flagCell t (stdSimplex.vertex a)
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  intro a b h
  simp only [flagCell, ContinuousMap.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk,
    stdSimplex.map_vertex] at h
  refine pieceLabel_injective j ?_
  obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_prismPoint_vertex i (pieceLabel j a)
  obtain ⟨h₁', h₂'⟩ := P.cylinderDiffeomorph_prismPoint_vertex i (pieceLabel j b)
  rw [h] at h₁ h₂
  have hh := h₁.symm.trans h₁'
  have hp := h₂.symm.trans h₂'
  by_cases ha : (pieceLabel j a : ℕ) < 3
  · rw [if_pos ha] at hh
    have hb : (pieceLabel j b : ℕ) < 3 := by
      by_contra hb
      rw [if_neg hb] at hh
      exact one_ne_zero hh
    have top : ∀ (l : Fin 10) (hl : (l : ℕ) < 3), labelPoint l = stdSimplex.vertex ⟨l, hl⟩ := by
      intro l hl
      refine Subtype.ext (funext fun r => ?_)
      fin_cases l <;> simp at hl <;> fin_cases r <;> simp [labelPoint, labelCoord]
    rw [top _ ha, top _ hb] at hp
    exact Fin.ext (congrArg Fin.val (P.vertex_injective i hp) :)
  · rw [if_neg ha] at hh
    have hb : ¬(pieceLabel j b : ℕ) < 3 := fun hb => by
      rw [if_pos hb] at hh
      exact zero_ne_one hh
    obtain ⟨j', hj'⟩ := exists_flag_of_piece j
    obtain ⟨c, hc⟩ := (hj' a).resolve_left ha
    obtain ⟨c', hc'⟩ := (hj' b).resolve_left hb
    have key : ∀ c, P.flagComplex.tri (i, j') (stdSimplex.vertex c) =
        P.tri i (labelPoint (flagLabel j' c)) := fun c => by
      rw [P.flagComplex_tri, stdSimplex.map_vertex]
      refine congrArg (P.tri i) (Subtype.ext (funext fun r => ?_))
      show spanMap labelPoint _ r = labelPoint _ r
      rw [spanMap_apply, Finset.sum_eq_single (flagLabel j' c)
        (fun b _ hb => by simp [stdSimplex.vertex_coe, hb]) fun h => absurd (Finset.mem_univ _) h]
      simp [stdSimplex.vertex_coe]
    rw [← hc, ← hc'] at hp ⊢
    rw [FlagComplex.colour_eq_of_tri_vertex_eq (K := P.flagComplex)
      ((key c).trans (hp.trans (key c').symm))]

variable {x : S.carrier} {after : Bool}
  {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
  {face : Fin P.card → Fin T.card × Fin 4} (hT : P.IsTop T face)

/-- A layer keeps the vertices of each tetrahedron distinct. -/
theorem injective_vertex_vertexLayer
    (hinj : ∀ t, Injective fun a => T.cell t (stdSimplex.vertex a))
    (t : Fin (P.vertexLayer x after hT).card) :
    Injective fun a => (P.vertexLayer x after hT).cell t (stdSimplex.vertex a) := by
  show Injective fun a => P.layerCell x after t (stdSimplex.vertex a)
  obtain ⟨u, rfl⟩ := (P.layerIndex x).surjective t
  intro a b h
  rcases u with u | c <;>
    simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      ContinuousMap.comp_apply] at h
  · exact hinj u (P.shrink_injective x h)
  obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_layerPoint after c.1 (stdSimplex.vertex a)
  obtain ⟨h₁', h₂'⟩ := P.cylinderDiffeomorph_layerPoint after c.1 (stdSimplex.vertex b)
  rw [h] at h₁ h₂
  have hh := h₁.symm.trans h₁'
  have hp := h₂.symm.trans h₂'
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at hp
  have hk : c.1.2.predAbove a = c.1.2.predAbove b := P.vertex_injective c.1.1 hp
  have key : ∀ (k : Fin 3) (after : Bool) (a b : Fin 4), k.predAbove a = k.predAbove b →
      (a = freshPosition after k ↔ b = freshPosition after k) → a = b := by
    decide
  refine key c.1.2 after a b hk ?_
  by_cases ha : a = freshPosition after c.1.2 <;> by_cases hb : b = freshPosition after c.1.2 <;>
    simp [stdSimplex.vertex_coe, ha, hb, eq_comm] at hh ⊢ <;> norm_num at hh

/-- **The vertices of each tetrahedron of the straight collar system are distinct.** -/
theorem injective_vertex_straightCollar (above below : S.carrier)
    (t : Fin (P.straightCollar above below).card) :
    Injective fun a => (P.straightCollar above below).cell t (stdSimplex.vertex a) :=
  P.injective_vertex_vertexLayer (P.isTop_innerLayer below)
    (fun t' => P.injective_vertex_vertexLayer P.isTop_flagCylinder
      P.injective_vertex_flagCylinder t') t

end SurfacePattern

end FieldTheoryResults.Orbifold
