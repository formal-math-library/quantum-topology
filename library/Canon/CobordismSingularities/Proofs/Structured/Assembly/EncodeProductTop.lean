import Canon.CobordismSingularities.Collar.Proofs.Front
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ProductFrames
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep
import Canon.Lemmas.CobordismSingularities.Test.Unlabel
import Canon.Lemmas.CobordismSingularities.Structured.ProductOperations

/-!
# The deepest stratum of an encoded product

The deepest stratum of a product with moved fibres is the boundary of the point bordism with its
frame coordinates read in the frames.  So a frame at a point of this boundary gives the
representative of the product there: the frame of the bundle, the moved vectors and the walls of
the smoothing.

## Main results

* `CobordismSingularities.Structured.mem_productTop_iff`: the stratum.
* `CobordismSingularities.Structured.isRepAt_top`: its representatives.
-/

open Bundle Set HigherBord Canon Canon.Bordism
open CobordismProgram.Fold (FrGraph)
open CobordismSingularities.Collar (frontGraph frontTimes wallPart bulkCoord collarMove moveFrame
  smoothWalls pointLabel push push_wallCoord collarMove_push)
open CobordismSingularities.Excision (IsFrameAt)
open CobordismSingularities.Structured.Excision (IsRepAt IsVecAt StratumRep ofShape boxComb highPart
  boxComb_eq_frameComb)
open CobordismSingularities.Test (unlabel labelledWallGraph padValue)

noncomputable section

namespace CobordismSingularities.Structured

variable {n k l m : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {α : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l} {L L₁ : Type}
  {G : Fin m → Set (StratumGraph (n - (k + 1) + 1) 0 L l)}
  {H : Fin m → Set (StratumGraph (n - (k + 1) + 1) 1 L₁ l)}
  {GW : Fin m → Set (FrGraph (n - (k + 1)) n l)} {β : Fin m}

section Graph

variable (hGW : GW β = frontGraph X.length_eq '' (unlabel '' G β))
  (hH : H β = labelledWallGraph (WithDiscreteTopology L₁) (unlabel '' G β))
  (hcol : ∀ zN ∈ G β, zN.1.1.1 0 = 0 → zN.1.2.1 0 = zN.2.snd (Fin.last _))
  (x₁ : WithDiscreteTopology L₁)

include hGW hH hcol x₁

/-- **The deepest stratum of a product**: the boundary of the point bordism, moved, with its
coordinates read in the frames. -/
theorem mem_productTop_iff (a₀ : WithDiscreteTopology (PLift (k ≤ k + 1)))
    (z : X.toStructuredShape.Graph (Fin.last (k + 1)) l) :
    z ∈ X.productTop α (H β) ↔ ∃ z₀ ∈ wallPart (bulkCoord k) a₀ (GW β),
      z.1 = ((collarMove k z₀.1.1.1, z₀.1.1.2), (collarMove k z₀.1.2.1, z₀.1.2.2)) ∧
      z.2 = (⟨(α z₀.1.1.2.2).proj, (α z₀.1.1.2.2).basis.repr.symm z₀.2.snd⟩ :
        X.topBundle.Total) := by
  constructor
  · rintro ⟨zS, hS, h₁, h₂⟩
    rw [hH] at hS
    obtain ⟨h0, zN, hN, hzN⟩ := hS
    have e₁ : zN.1 = zS.1 := congrArg Prod.fst hzN
    have e₂ : zN.2.snd = padValue zS.2.snd :=
      congrArg (fun y : FrGraph _ _ l => y.2.snd) hzN
    refine ⟨(((push (bulkCoord k) zS.1.1.1, (frontTimes X.length_eq (1 / 2) zS.1.1.2.1,
          zS.1.1.2.2)), (push (bulkCoord k) zS.1.2.1, frontTimes X.length_eq 0 zS.1.2.2)),
        ⟨a₀, zS.2.snd⟩), ⟨frontGraph X.length_eq (unlabel zN),
          hGW ▸ mem_image_of_mem _ (mem_image_of_mem _ hN), ?_, ?_, ?_, ?_, rfl, fun q => ?_⟩,
      ?_, h₂⟩
    · show zN.1.1.1 0 = 0
      rw [e₁]
      exact h0
    · show zN.1.2.1 0 = 0
      rw [hcol zN hN (by rw [e₁]; exact h0), e₂]
      exact Fin.snoc_last (α := fun _ => ℝ) 0 zS.2.snd.ofLp
    · simp only [frontGraph, unlabel, e₁]
    · simp only [frontGraph, unlabel, e₁]
    · show zS.2.snd q = zN.2.snd q.castSucc
      rw [e₂]
      exact (Fin.snoc_castSucc (α := fun _ => ℝ) 0 zS.2.snd.ofLp q).symm
    · rw [h₁, collarMove_push, collarMove_push, push_wallCoord, push_wallCoord]
      refine Prod.ext (Prod.ext (add_zero _) rfl) (Prod.ext (add_zero _) rfl)
  · rintro ⟨z₀, ⟨zW, hW, h0, hv, h₁, h₂, -, h₃⟩, he, hval⟩
    rw [hGW] at hW
    obtain ⟨_, ⟨zN, hN, rfl⟩, rfl⟩ := hW
    have hlast : zN.2.snd (Fin.last _) = 0 := (hcol zN hN h0).symm.trans hv
    refine ⟨(zN.1, TotalSpace.mk' _ x₁ z₀.2.snd), ?_, ?_, ?_⟩
    · rw [hH]
      refine ⟨h0, zN, hN, Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))⟩
      refine PiLp.ext fun q => ?_
      show zN.2.snd q = Fin.snoc (α := fun _ => ℝ) z₀.2.snd.ofLp 0 q
      induction q using Fin.lastCases with
      | last => rw [Fin.snoc_last, hlast]
      | cast q =>
        rw [Fin.snoc_castSucc]
        exact (h₃ q).symm
    · rw [he, h₁, h₂, collarMove_push, collarMove_push, push_wallCoord, push_wallCoord]
      exact Prod.ext (Prod.ext (add_zero _).symm rfl) (Prod.ext (add_zero _).symm rfl)
    · have hs : z₀.1.1.2.2 = zN.1.1.2.2 := congrArg (fun y : TotalInf n l => y.2.2) h₁
      rw [hval, hs]

end Graph

section Rep

variable {K : Fin n → ℕ} (Q : X.toStructuredShape.Tuple m K l)
  (hQ : Q.strata = X.productBdryStrata α S G H) (hQw : Q.walls = X.productBdryWalls α S G H)
  (hGW : GW β = frontGraph X.length_eq '' (unlabel '' G β))
  (hH : H β = labelledWallGraph (WithDiscreteTopology L₁) (unlabel '' G β))
  (hcol : ∀ zN ∈ G β, zN.1.1.1 0 = 0 → zN.1.2.1 0 = zN.2.snd (Fin.last _))
  (x₁ : WithDiscreteTopology L₁)

include hQ hQw hGW hH hcol x₁

/-- **A frame at a point of the boundary gives the representative of the product.** -/
theorem isRepAt_top {q₀ : TotalInf n l}
    {v : WithDiscreteTopology (PLift (k ≤ k + 1)) × (Fin n → Canon.Bordism.Ambient n)}
    (hv : IsFrameAt (wallPart (bulkCoord k) (pointLabel k (k + 1) k.le_succ) (GW β)) q₀ v) :
    IsRepAt Q β (Fin.last (k + 1)) (collarMove k q₀.1, q₀.2)
      (⟨α q₀.2.2, moveFrame k v.2, smoothWalls S q₀.2.2⟩ :
        StratumRep (ofShape X.toStructuredShape) (Fin.last (k + 1))) := by
  obtain ⟨hpt, hd⟩ := hv
  have hlab : v.1 = pointLabel k (k + 1) k.le_succ := Collar.eq_pointLabel k.le_succ _
  have htop : Q.strata (Fin.last (k + 1)) β = X.productTop α (H β) :=
    hQ ▸ X.productBdryStrata_last _ _ _ _ β
  have hvec : IsVecAt (Q.strata (Fin.last (k + 1)) β) (collarMove k q₀.1, q₀.2) (α q₀.2.2)
      (moveFrame k v.2) := by
    obtain ⟨z₀, hz₀, hzq, -⟩ := hpt
    rw [htop]
    refine ⟨⟨(((collarMove k q₀.1, q₀.2), (collarMove k z₀.1.2.1, z₀.1.2.2)),
        ⟨(α q₀.2.2).proj, (α q₀.2.2).basis.repr.symm z₀.2.snd⟩),
      (mem_productTop_iff hGW hH hcol x₁ _ _).2 ⟨z₀, hz₀, by rw [hzq], by rw [hzq]⟩, rfl, rfl⟩,
      fun d => ?_⟩
    have h := hd d
    split_ifs with hdn
    · rw [dif_pos (show (d : ℕ) < n - (k + 1) from hdn)] at h
      refine (mem_productTop_iff hGW hH hcol x₁ _ _).2 ⟨_, hlab ▸ h, rfl, ?_⟩
      exact congrArg (TotalSpace.mk _) (OrthonormalBasis.repr_symm_single _ _).symm
    · rw [dif_neg (show ¬(d : ℕ) < n - (k + 1) from hdn)] at h
      show ((collarMove k (v.2 d).1, (v.2 d).2) : Canon.Bordism.Ambient n) = 0
      exact (congrArg (Collar.moveVector n k) h).trans (map_zero _)
  have hzero : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → moveFrame k v.2 d = 0 := fun d hd' => by
    have h := hvec.2 d
    rwa [dif_neg (show ¬(d : ℕ) < n - ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) from not_lt.2 hd')]
      at h
  obtain ⟨R, σ, -, hσ⟩ := Q.2.1 (Fin.last (k + 1))
  refine ⟨hvec, funext fun j' => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hj, hlow, p, hp, ho⟩
    let U : Canon.Bordism.Ambient n := x.1.2
    obtain ⟨zS, hzS, hz, -⟩ : (((collarMove k q₀.1, q₀.2), boxComb (k + 1) (moveFrame k v.2) U.2),
        (⟨(α q₀.2.2).proj, ∑ d, highPart (k + 1) U.2 d • (α q₀.2.2).basis d⟩ :
          X.topBundle.Total)) ∈ X.productTop α (H β) := by
      rw [← htop]
      refine (hvec.mem_iff (hσ β).2.2 _ _).2 ⟨_, rfl, ?_⟩
      rw [boxComb_eq_frameComb hzero]
      show ∑ i, highPart (k + 1) U.2 i • moveFrame k v.2 _ = _
      refine Finset.sum_congr rfl fun i _ => congrArg (· • moveFrame k v.2 _) ?_
      exact (congrFun (eq_of_sum_smul_eq (α q₀.2.2).basis
        ((α q₀.2.2).basis.sum_repr _)) i).symm
    simp only [Prod.ext_iff, productVector,
      Prod.fst_zero, Prod.snd_zero, add_zero] at hz
    obtain ⟨⟨hq, ht, hs⟩, hc⟩ := hz
    refine ⟨Fin.last k, ⟨j', by simpa using hj⟩, rfl, rfl,
      fun d hd' => hlow d (Nat.lt_of_succ_lt_succ hd'), ?_⟩
    show (((((collarMove k q₀.1, q₀.2), boxComb (k + 1) (moveFrame k v.2) U.2), (x.1.1, U.1))),
      _) ∈ Q.walls (Fin.last k) _ β
    rw [hQw, StructuredSingularityDatum.productBdryWalls, Fin.lastCases_last]
    refine ⟨zS.1, mem_image_of_mem _ hzS, p, ?_, ?_, ?_⟩
    · rwa [← hs]
    · simp only [productVector, Prod.fst_zero, Prod.snd_zero, add_zero]
      exact Prod.ext (Prod.ext hq (Prod.ext ht hs)) (Prod.ext hc.1 hc.2)
    · exact Prod.ext (congrArg₂ (· + ·) hq (congrArg Prod.fst ho))
        (congrArg₂ (· + ·) hc.1 (congrArg Prod.snd ho))
  · rintro ⟨i, jj, hi, rfl, hlow, hw⟩
    obtain rfl : i = Fin.last k := Fin.succ_injective _ hi
    change ((_, _), _) ∈ Q.walls (Fin.last k) jj β at hw
    rw [hQw, StructuredSingularityDatum.productBdryWalls, Fin.lastCases_last] at hw
    obtain ⟨qH, -, p, hp, he, ho⟩ := hw
    simp only [Prod.ext_iff, productVector, Prod.fst_zero, Prod.snd_zero, add_zero] at he
    obtain ⟨⟨hq, -, hs⟩, hc, -⟩ := he
    refine ⟨jj.isLt, fun d hd' => hlow d (Nat.succ_lt_succ hd'), p, ?_, ?_⟩
    · show ((q₀.2.2, (x.1.1, x.1.2.1)), p) ∈ _
      rw [hs]
      exact hp
    · obtain ⟨o₁, o₂⟩ := Prod.ext_iff.1 ho
      refine Prod.ext (add_left_cancel (o₁.trans ?_)) (add_left_cancel (o₂.trans ?_))
      · rw [hq]
      · rw [hc]

end Rep

end CobordismSingularities.Structured
