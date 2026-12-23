/-
The pairs of faces at the strips of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeLabels
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.PairCount
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.StripEnds

/-!
# The pairs of faces at the strips

The long sides of the strip at a crossing are in the faces of the edges of sides `true` at its two
near corners.  Those are the slots of the two collars of the crossing, one across the other, so
the pairs of faces at the strips are the pairs at the slots, as many as the edges of the reduced
state graph.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.range_pair_strips`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.ncard_range_pair_strips`
-/

open Set Metric Filter Topology Manifold3
open scoped Real unitInterval Manifold

noncomputable section

namespace SkeinStructure.Guts

/-- The classes of two permutations are their pieces. -/
theorem sameBlock_iff_pieces {S : Type*} (f g : Equiv.Perm S) (a b : S) :
    DiscSystem.SameBlock f g a b ↔ pieces f g a b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact pieces_apply f g u
      · exact (le_sup_right : _ ≤ pieces f g)
          (Equiv.Perm.sameCycle_apply_right.2 Equiv.Perm.SameCycle.rfl)
    | refl u => exact Setoid.refl' _ u
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ i₁ i₂ => exact Setoid.trans' _ i₁ i₂
  · refine (sup_le (c := Relation.EqvGen.setoid fun u v => v = f u ∨ v = g u) ?_ ?_ :
      pieces f g ≤ _) h
    · exact fun u v huv => DiscSystem.IsLabelled.sameBlock_of_sameCycle huv
    · exact fun u v huv => Relation.EqvGen.mono (fun _ _ => Or.symm) u v
        (DiscSystem.IsLabelled.sameBlock_of_sameCycle (next := g) (across := f) huv)

end SkeinStructure.Guts

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {r R : ℝ} {S : X.StateDiscs}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π' : Y → E}
  {m : ℕ}
  {Ds : SkeinStructure.Guts.DiscSystem
    (π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π' v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π')
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
  {k : ℕ} {x : Fin k ≃ D.crossings} {strip : Fin k → C(I × I, Y)} {l l' : Fin k → Fin m}
  (hf : ∀ e p, (π' (strip e p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
    (X.tubePoint r (x e) (2 * π * p.2) (3 / 2 * (2 * (p.1 : ℝ) - 1))))
  (hlr : ∀ e, X.stripPlane (x e) (0, -1 * 2) ∈ face (l e) ∧
    X.stripPlane (x e) (0, 1 * 2) ∈ face (l' e))
  (hsub : ∀ e, range (strip e) ⊆ Ds.cut ∩ TopManifold.boundary 3 Y)
  (hsP : ∀ e p, strip e p ∈
    π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ↔ p.2 = 0 ∨ p.2 = 1)
  (hend : ∀ e v, (∃ z, strip e (0, v) = Ds.side (l e) true z) ∧
    ∃ z, strip e (1, v) = Ds.side (l' e) true z)
  {S' : Type*} (d : S' ≃ D.crossings × Bool) (slot : (Σ i, Fin (Ds.sides i)) ≃ S')
  (hslot : ∀ q, d (slot q) ∈ X.sideSet (face q.1))
  (hcorner : ∀ q t, ∃ z ∈ Ds.edgeArc q.1 q.2,
    (π' (Ds.slab q.1 (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
      (X.levelMap (face q.1) r (slabLevel t) (X.nearCorner (d (slot q)))))

include hPS hπ hr hR hf hlr hsub hsP hend hslot hcorner in
/-- The two long sides of a strip are in the faces of the edges of its two slots. -/
theorem IsPlaneSystem.face_strip_eq_edgeFace (e : Fin k) :
    Ds.face (strip e (0, 0)) = Ds.edgeFace (slot.symm (d.symm (x e, false))).1 true
      (slot.symm (d.symm (x e, false))).2 ∧
    Ds.face (strip e (0, 1)) = Ds.edgeFace (slot.symm (d.symm (x e, true))).1 true
      (slot.symm (d.symm (x e, true))).2 := by
  have key : ∀ (b : Bool) (v : I) (i : Fin m) (u : I),
      X.stripPlane (x e) (0, StripFigure.sign b * 2) ∈ face i → (v : ℝ) = (if b then 1 else 0) →
      (u : ℝ) = (if b then 1 else 0) → (∃ z, strip e (u, v) = Ds.side i true z) →
      Ds.face (strip e (u, v)) = Ds.edgeFace (slot.symm (d.symm (x e, b))).1 true
        (slot.symm (d.symm (x e, b))).2 := by
    intro b v i u hi hv hu ⟨z₀, hz₀⟩
    set q := slot.symm (d.symm (x e, b))
    have hq : d (slot q) = (x e, b) := by simp [q]
    have hk : (x e, b) ∈ X.sideSet (face q.1) := hq ▸ hslot q
    obtain rfl : q.1 = i := hPS.injective ((hPS.isFace q.1).eq_of_mem (hPS.isFace i)
      (hk (mem_image_of_mem _ (by cases b <;> norm_num [StripFigure.region, StripFigure.window,
        StripFigure.sign]))) hi)
    obtain ⟨z₁, hz₁, hz₁'⟩ := hcorner q 1
    rw [hq] at hz₁'
    rw [hz₀]
    refine hPS.face_eq_edgeFace_of_seam hπ hr hR hk (p := StripFigure.sign b)
      (by cases b <;> simp [StripFigure.sign]) hz₁ ?_ hz₁'
    rw [← hz₀, hf e (u, v), hu, hv]
    cases b <;> simp only [StripFigure.sign, if_true, Bool.false_eq_true, if_false] <;>
      congr 2 <;> ring
  refine ⟨key false 0 (l e) 0 (by simpa [StripFigure.sign] using (hlr e).1) (by simp) (by simp)
    (hend e 0).1, ?_⟩
  rw [← key true 1 (l' e) 1 (by simpa [StripFigure.sign] using (hlr e).2) (by simp) (by simp)
    (hend e 1).2]
  have hmem : ∀ u : I, strip e (u, 1) ∈
      π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ∩ Ds.cut :=
    fun u => ⟨(hsP e _).2 (Or.inr rfl), (hsub e (mem_range_self _)).1⟩
  exact connectedComponentIn_eq ((isPreconnected_range (f := fun u : I => strip e (u, 1))
    (by fun_prop)).subset_connectedComponentIn (mem_range_self 0) (range_subset_iff.2 hmem)
    (mem_range_self 1))

variable (across : S' → S') (hd : ∀ y, d (across y) = ((d y).1, !(d y).2))

include hPS hπ hr hR hf hlr hsub hsP hend hslot hcorner hd in
/-- **The pairs of faces at the strips are the pairs at the slots.** -/
theorem IsPlaneSystem.range_pair_strips :
    (range fun e => s(Ds.face (strip e (0, 0)), Ds.face (strip e (0, 1)))) =
      range fun y => s(Ds.edgeFace (slot.symm y).1 true (slot.symm y).2,
        Ds.edgeFace (slot.symm (across y)).1 true (slot.symm (across y)).2) := by
  have hac : ∀ c b, across (d.symm (c, b)) = d.symm (c, !b) := fun c b =>
    d.injective (by rw [hd, d.apply_symm_apply, d.apply_symm_apply])
  have h := hPS.face_strip_eq_edgeFace hπ hr hR hf hlr hsub hsP hend d slot hslot hcorner
  refine subset_antisymm (range_subset_iff.2 fun e => ⟨d.symm (x e, false), ?_⟩)
    (range_subset_iff.2 fun y => ⟨x.symm (d y).1, ?_⟩)
  · beta_reduce
    rw [hac, (h e).1, (h e).2]
    rfl
  · beta_reduce
    obtain ⟨⟨c, b⟩, rfl⟩ : ∃ q, d.symm q = y := ⟨d y, d.symm_apply_apply y⟩
    simp only [Equiv.apply_symm_apply]
    rw [hac, (h _).1, (h _).2, x.apply_symm_apply]
    cases b
    exacts [rfl, Sym2.eq_swap]

include hPS hπ hr hR hf hlr hsub hsP hend hslot hcorner hd in
/-- **The pairs of faces at the strips are as many as the edges of the reduced state graph**, when
the slots are those of an adequate code and label the faces. -/
theorem IsPlaneSystem.ncard_range_pair_strips (P : Diagram.PD) (o : P.Orientation)
    (hA : P.IsAAdequate) (c : Fin P.numCrossings ≃ D.crossings)
    (e₀ : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram ≃ S')
    (he₀ : ∀ y, e₀ (StateMap.across _ y) = across (e₀ y))
    (hU : (P.toLinkDiagram o).toUnorientedDiagram.IsPlanar)
    (hface : ∀ a b, Ds.edgeFace (slot.symm (e₀ a)).1 true (slot.symm (e₀ a)).2 =
        Ds.edgeFace (slot.symm (e₀ b)).1 true (slot.symm (e₀ b)).2 ↔
      StateMap.lo _ a = StateMap.lo _ b ∧
        DiscSystem.SameBlock (StateMap.faceWalk _) (StateMap.across _) a b) :
    (k : ℤ) - (range fun e => s(Ds.face (strip e (0, 0)), Ds.face (strip e (0, 1)))).ncard =
      (P.numCrossings : ℤ) -
        (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard := by
  have hk : k = P.numCrossings := by simpa using Fintype.card_congr (x.trans c.symm)
  rw [hPS.range_pair_strips hπ hr hR hf hlr hsub hsP hend d slot hslot hcorner across hd,
    ← StateMap.ncard_range_pair_eq_edgeSet P o hA (StateMap.isPrimed hU)
      (fun a => Ds.edgeFace (slot.symm (e₀ a)).1 true (slot.symm (e₀ a)).2)
      (fun a b => (hface a b).trans (and_congr_right' (sameBlock_iff_pieces _ _ a b))), hk]
  congr 3
  rw [← e₀.surjective.range_comp]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [← he₀ a]

end SkeinStructure.StateSurface.BoxSystem

end
