/-
The operations of different pictures on embedded cobordisms.
-/
import Canon.BarNatan.PlanarAlgebra.EmbeddedOperation
import Canon.Lemmas.BarNatan.ArcDrawing.Composite
import Canon.Lemmas.BarNatan.ArcDrawing.Unique
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.EmbeddedLocal.IsotopicFunctors

/-!
# The operations of different pictures

The pictures of planar arc diagrams act on the categories of embedded cobordisms modulo the local
relations.  Two pictures of one diagram have the same operation up to planar isotopy, and the
operation of a picture with pictures in its holes is the composite of the operations.

## Main results

* `RefinedNotions.ArcPicture.exists_natIso_op`: two pictures of one diagram.
* `RefinedNotions.ArcPicture.exists_natIso_comp`: pictures in the holes of a picture.
-/

open CategoryTheory Set Metric BarNatan BarNatan.EmbeddedCob3 CylinderCobordism

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P P' : ArcPicture ks p}

section Unique

variable {e : ℂ ≃ₜ ℂ} (he : ∀ i w, ‖w‖ ≤ 2 → e (P.hole i w) = P'.hole i w)
  (hs : e '' P.strands = P'.strands)
include he hs

/-- A homeomorphism of two pictures carries placed curves to placed curves. -/
theorem image_curve (T : Fin d → Set ℂ) : e '' P.curve T = P'.curve T := by
  rw [curve, curve, image_union, hs, image_iUnion]
  refine congrArg _ (iUnion_congr fun i => ?_)
  rw [← image_comp]
  exact image_congr fun w hw => he i w (mem_closedBall_zero_iff.1 hw.1)

/-- A homeomorphism of two pictures carries placed surfaces to placed surfaces. -/
theorem image_surface (C : Fin d → Set (ℂ × ℝ)) :
    Prod.map e id '' P.surface C = P'.surface C := by
  rw [surface, surface, image_union, image_iUnion, prodMap_image_prod, hs, image_id]
  refine congrArg _ (iUnion_congr fun i => ?_)
  rw [← image_comp]
  exact image_congr fun q hq => Prod.ext (he i q.1 (mem_closedBall_zero_iff.1 hq.1.1)) rfl

end Unique

/-- **The pictures of a planar arc diagram** have the same operation up to planar isotopy. -/
theorem exists_natIso_op [(EmbeddedCob3l.forget P.strictMono_arg rfl).Faithful]
    {D : PlanarArcCode (Fin d) ks k} (hP : P.Shows D) (hP' : P'.Shows D) :
    ∃ α : P.op ≅ P'.op, ∀ X, planarIsotopies (range p) (α.hom.app X) := by
  obtain ⟨e, he1, he, hs⟩ := hP.exists_homeomorph hP'
  refine exists_natIso_planarIsotopies P.strictMono_arg rfl P.isSlotAdditive_op
    P'.isSlotAdditive_op he1 (fun X => image_curve he hs _) fun {X Y} f => ?_
  obtain ⟨C, hC, hv, rfl⟩ := exists_eq_homMk f
  have h := image_surface he hs C
  have hC' := P'.isCobordism_surface hC
  have hv' := P'.isVertical_surface (fun i => (hC i).2.2.2.1) hv
  exact ⟨P.surface C, P.isCobordism_surface hC, P.isVertical_surface (fun i => (hC i).2.2.2.1) hv,
    h ▸ hC', h ▸ hv', (P.op_map_homMk _).trans (congrArg _ (P.placeMap_homMk hC hv)),
    (P'.op_map_homMk _).trans (congrArg _ ((P'.placeMap_homMk hC hv).trans
      (congrArg (Quotient.mk _) (Subtype.ext h.symm))))⟩

variable (P) in
/-- **The operation of a picture with pictures in its holes** is the composite of the operations, up
to planar isotopy. -/
theorem exists_natIso_comp [(EmbeddedCob3l.forget P.strictMono_arg rfl).Faithful] {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (Q : ∀ i, ArcPicture (ls i) (markedPoint (ks i)))
    (hQ : ∀ i, (Q i).IsSmall) :
    let A := fun x : Σ i, Fin (n i) => EmbeddedCob3l (range (markedPoint (ls x.1 x.2)))
    ∃ α : sigmaComp (C := A) (Equiv.refl _) (fun i => (Q i).op) P.op ≅
        slotComp (C := A) finSigmaFinEquiv.symm (P.comp Q hQ).op,
      ∀ X, planarIsotopies (range p) (α.hom.app X) := by
  let lo : LinearOrder (Σ i, Fin (n i)) := sigmaLexOrder fun i => inferInstance
  refine exists_natIso_planarIsotopies P.strictMono_arg rfl
    (isSlotAdditive_sigmaComp (Equiv.refl _) (fun i => (Q i).isSlotAdditive_op) P.isSlotAdditive_op)
    (isSlotAdditive_slotComp finSigmaFinEquiv.symm (P.comp Q hQ).isSlotAdditive_op)
    (e := .refl ℂ) (fun _ _ => rfl) (fun X => ?_) fun {X Y} f => ?_
  · exact (image_id _).trans
      (P.curve_comp Q hQ fun i j => BarNatan.EmbeddedCob3.curve (X ⟨i, j⟩).as).symm
  · choose C hC using fun x => Quotient.exists_rep (f x)
    obtain rfl : (fun x => BarNatan.EmbeddedCob3.homMk (C x).1 (C x).2.1 (C x).2.2) = f :=
      funext hC
    have hQC := fun i => (Q i).isCobordism_surface fun j => (C ⟨i, j⟩).2.1
    have hQv := fun i => (Q i).isVertical_surface (fun j => (C ⟨i, j⟩).2.1.2.2.2.1)
      fun j => (C ⟨i, j⟩).2.2
    have h1 := P.isCobordism_surface hQC
    have h2 := P.isVertical_surface (fun i => (hQC i).2.2.2.1) hQv
    have h := (image_id _).trans (P.surface_comp Q hQ fun i j => (C ⟨i, j⟩).2.1.2.2.2.1).symm
    have hC' := fun c => (C (finSigmaFinEquiv.symm c)).2.1
    have h1' := (P.comp Q hQ).isCobordism_surface hC'
    have h2' := (P.comp Q hQ).isVertical_surface (fun c => (hC' c).2.2.2.1)
      fun c => (C (finSigmaFinEquiv.symm c)).2.2
    refine ⟨_, h1, h2, h ▸ h1', h ▸ h2', ?_, ?_⟩
    · exact (congrArg P.op.map (funext fun i => ((Q i).op_map_homMk _).trans
        (congrArg _ ((Q i).placeMap_homMk _ _)))).trans
          ((P.op_map_homMk _).trans (congrArg _ (P.placeMap_homMk
            (S := fun i => (Q i).placeObj fun j => X ⟨i, j⟩)
            (S' := fun i => (Q i).placeObj fun j => Y ⟨i, j⟩) hQC hQv)))
    · exact ((P.comp Q hQ).op_map_homMk _).trans (congrArg _
        (((P.comp Q hQ).placeMap_homMk _ _).trans (congrArg (Quotient.mk _) (Subtype.ext h.symm))))

end RefinedNotions.ArcPicture
