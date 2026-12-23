import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum

/-!
# A fibre read through a frame as a bordism

A fibre of a singularity datum read through a frame is a bordism with singularities of the shorter
datum, and the representatives over the points of the links of the frame are the representatives
of this bordism at the time of the slice.

## Main definitions

* `CobordismSingularities.Collar.linkFibreTuple h`: the fibre read through a frame.

## Main results

* `CobordismSingularities.Collar.mem_fibreLink_iff_isRepAt`: the representatives of a link.
-/

open Bundle Set HigherBord HigherCat Canon.Bordism
open CobordismSingularities.Structured.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : StructuredShape n k} {I : Fin k}
  {f : OrthonormalFrameB (n - (I.succ : ℕ)) (X.bundle I.succ).Fiber}

/-- A fibre read through a frame, as a bordism of the shorter shape. -/
def linkFibreTuple (hX : X.IsDatumShape) (h : X.IsLinkFibre I f) :
    (X.truncate I I.isLt.le).Tuple 1 (fun d ↦ (morphismIndex n I d).len) 0 :=
  ⟨(linkIntervals n I, fun j _ ↦ X.frameCylinder I f j, fun i j _ ↦ X.frameWalls I f i j),
      h.isTuple (hX.truncate _)⟩

/-- At the time of the slice the walls of the fibre read through preimages of a frame are the
walls inside the link. -/
theorem tupleWalls_frameWalls {j : Fin ((I : ℕ) + 1)} {e : ℕ → ℝ}
    {r : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ I.isLt.le))}
    (hv : IsVecAt (X.frameCylinder I f j) (e, (sliceTime n I, ExtSimplex.vertex 0)) r.frame r.vec) :
    tupleWalls (fun i jj ↦ X.frameWalls I f i jj) j
        (e, (sliceTime n I, ExtSimplex.vertex 0)) r.vec =
      fibreWalls X I f.proj e j r.vec := by
  have hlow : ∀ a : Fin n → ℝ, ∀ d : Fin n, (d : ℕ) < I → (boxComb (j : ℕ) r.vec a).2 d = 0 := by
    intro a d hd
    have hd' : ∀ q, (r.vec q).2 d = 0 := fun q ↦ by
      by_cases hq : (q : ℕ) < n - (j : ℕ)
      · obtain ⟨-, -, b, u, hu, -⟩ := hv.apply_mem ⟨q, hq⟩
        show (r.vec q).2 d = 0
        rw [show (r.vec q).2 = _ from hu, linkDirection_of_lt _ _ _ hd]
      · have h := hv.2 q
        rw [dif_neg hq] at h
        rw [h]
        rfl
    simp only [boxComb, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    unfold boxFrame
    split_ifs <;> simp [hd']
  funext j'
  ext w
  constructor
  · rintro ⟨i, jj, hi, hjj, hw, hwall⟩
    exact ⟨hw, i, jj, congrArg Fin.val hi, hjj, hwall.2.2⟩
  · rintro ⟨hw, i, jj, hi, hjj, hent⟩
    exact ⟨i, jj, Fin.ext hi, hjj, hw, Collar.sliceTime_mem_box I _,
      fun d hd ↦ ⟨if_neg hd.ne, hlow _ d hd⟩, hent⟩

/-- **The representatives over the points of a link** are those of the fibre at the time of the
slice. -/
theorem mem_fibreLink_iff_isRepAt (hD : X.IsDatumShape) (h : X.IsLinkFibre I f)
    {j : Fin ((I : ℕ) + 1)} {e : ℕ → ℝ}
    {r : StratumRep (ofShape (X.truncate I I.isLt.le)) j} :
    (e, r) ∈ fibreLink X I f j ↔
      IsRepAt (linkFibreTuple hD h) 0 j (e, (sliceTime n I, ExtSimplex.vertex 0)) r := by
  constructor
  · intro hr
    have hv := isVecAt_of_mem_fibreLink hr
    exact ⟨hv, hr.2.1.trans (tupleWalls_frameWalls hv).symm⟩
  · intro hr
    exact (mem_fibreLink_iff h).2 ⟨⟨_, rfl, hr.1⟩, hr.2.trans (tupleWalls_frameWalls hr.1)⟩

end CobordismSingularities.Collar
