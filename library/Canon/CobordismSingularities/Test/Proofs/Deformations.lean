import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismSingularities.Test.Proofs.Equivalences
import Canon.CobordismSingularities.Test.Proofs.Flatten
import Canon.CobordismSingularities.Test.Proofs.LinearMove

/-!
# Deforming bordisms with free boundary to exact collars and supported boundaries

Flattening along the first coordinate deforms the bordisms with free boundary into those with an
exact collar, and spreading deforms these further into those whose boundary is moreover supported
on the even positions.  Both motions keep both conditions, so the inclusion is a weak
equivalence at every index.

## Main results

* `CobordismSingularities.Test.isWeakEquivalence_collaredSupported_ι`: an exact collar and a
  boundary supported on the even positions cost nothing.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- Flattening keeps a boundary supported on the even positions there. -/
theorem IsWallSupported.flattenGraph (p : StableFrBdryTuple n d m k l) (β : Fin m)
    (h : IsWallSupported (p.1.1.2 β)) (w : Fin (l + 1) → ℝ) :
    IsWallSupported (Test.flattenGraph w (p.1.1.2 β)) := by
  rintro z ⟨⟨e, he, hz⟩, -⟩ h0 i hi
  obtain ⟨h01, h11⟩ := Retract.weightTime_mem_Icc w z.1.1.2.2.1
  have hφ : flatFold (Retract.weightTime w) z.1.1.2.2 (z.1.1.1 0) = 0 := by
    rw [flatFold_of_abs_le _ _ (by rw [h0, abs_zero]; norm_num), h0, mul_zero]
  have hpush : pushPt (flatFold (Retract.weightTime w)) z.1.1 = z.1.1 := by
    rw [pushPt, hφ, ← h0, Function.update_eq_self]
  have he' : ∀ j, frameTriple z.1.1 (e j) j ∈ p.1.1.2 β := fun j => by
    have := he j
    rwa [hpush] at this
  obtain ⟨hj, hl⟩ := coordInf_frames_of_wall p β h0 he'
  have hc : flatRate (Retract.weightTime w) z.1.1.2.2 (z.1.1.1 0) =
      1 - Retract.weightTime w z.1.1.2.2.1 :=
    flatRate_of_abs_lt _ _ (by rw [h0, abs_zero]; norm_num)
  have hpoint : (frameTriple z.1.1 (e 0) 0).1.1.1 i = 0 := (h _ (he' 0) h0 i hi).1
  refine ⟨hpoint, fun hv => ?_⟩
  rw [hc, hφ] at hz
  have hlast := apply_flatVec_last_pos (coordInf_unitInf d) (c := 1 - Retract.weightTime w
    z.1.1.2.2.1) (y := 0) (e := e) ⟨sub_nonneg.2 h11, fun _ => hl, fun _ => ⟨rfl, hj⟩⟩ hl
  have hcast : ∀ j : Fin n, flatVec (coordInf d) (unitInf d)
      (1 - Retract.weightTime w z.1.1.2.2.1) 0 e j.castSucc = e j.castSucc := fun j =>
    flatVec_of_apply_eq_zero (hj _ (Fin.castSucc_lt_last j).ne)
  have ha : frameCoord z (Fin.last n) = 0 := by
    have := congrArg (coordInf d) hz
    rw [show coordInf d z.1.2 = z.1.2.1 0 from rfl, hv, map_sum, Fin.sum_univ_castSucc] at this
    simpa [hcast, hj _ (Fin.castSucc_lt_last _).ne, hlast.ne'] using this
  refine (h z ((mem_iff_of_frames p β he').2 (hz.trans ?_)) h0 i hi).2 hv
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ha]
  simp [hcast]

/-- The end of the flattening has exact collars. -/
theorem flattenMap_mem_collaredSub {a : Index d} {L : SimplexCategoryᵒᵖ}
    (x : ((bdryDiagram n d).obj a).obj L) :
    (collaredSub n d).Mem ((((flattenMap n d).app a.1).app a.2).app L x) :=
  fun β => isCollared_flattenGraph_one x β

variable (n d)

/-- **An exact collar and a boundary supported on the even positions cost nothing.** -/
theorem isWeakEquivalence_collaredSupported_ι (a : Index d) :
    IsWeakEquivalence ((Local.Sub.inter (collaredSub n d) (supportedSub n d)).ι.app a) :=
  ((IsSubHomotopicId.of_pairing_end
      (S := (Local.Sub.inter (collaredSub n d) (supportedSub n d)).set a)
      (flattenPairing n d a.1 a.2)
      (fun _ x _ h => ⟨fun β => (h.1 β).flattenGraph x β _, fun β => (h.2 β).flattenGraph x β _⟩)
      (flattenPairing_zero a.1 a.2) (flattenPairing_one a.1 a.2) (IsSubHomotopicId.id _)).comp
    (IsSubHomotopicId.of_pairing_end (spreadPairing n d a.1 a.2)
      (fun _ x s h => ⟨spreadPairing_mem_collaredSub x h.1 s,
        spreadPairing_mem_supportedSub x h.2 s⟩)
      (spreadPairing_zero a.1 a.2) rfl (IsSubHomotopicId.id _))).isWeakEquivalence_ι
    fun _ x => ⟨spreadPairing_mem_collaredSub _ (flattenMap_mem_collaredSub x) _,
      spreadPairing_one_mem_supportedSub _⟩

end CobordismSingularities.Test
