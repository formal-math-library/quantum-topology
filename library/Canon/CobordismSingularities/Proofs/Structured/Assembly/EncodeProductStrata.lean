import Canon.CobordismSingularities.Proofs.Structured.Assembly.EncodeProductBulk
import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameIdentification
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedStrata
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeConfig

/-!
# The strata of an encoded product with moved fibres

A bordism with free boundary gives one of the point datum and, with frames and a smoothing, the
product with the moved fibres.  The strata of the encoded product are those that the encoded
bordism of the point datum, paired with the frames, gives with the identification of the walls of
the smoothing.

## Main results

* `CobordismSingularities.Structured.strata_encode_productBdry`: the strata.
-/

open Bundle Set HigherBord Canon Canon.Bordism
open CobordismLow
open CobordismProgram.Fold (FrGraph)
open CobordismSingularities.Collar (frontGraph bulkTriple bulkCoord wallPart pointShape pointGraphs
  pointLabel collarMove moveFrame_pointRotate push push_wallCoord smoothWalls pointGraphs_last
  pointGraphs_bulk_eq collarMove_push identifiedStrata identifiedReps pairField classPairMap
  isAdmissible_classPairMap frameIdentification mem_liftStrata_pairField_iff)
open CobordismSingularities.Structured.Excision (StratumRep ofShape mkValue mkValue_eq_iff IsRepAt
  productSet_subset isLinkData_ofShape isRepAt_iff_exists_smul encodeFields)
open CobordismSingularities.Test (unlabel labelledWallGraph)

noncomputable section

namespace CobordismSingularities.Structured

variable {n k m : ℕ} {a : SimplexCategory} {K : Fin n → ℕ}
  {X : StructuredSingularityDatum n (k + 1)}
  {α : C(ExtSimplex a.len, X.TopFrame)} {S : SmoothingGraph k a.len} {L L₁ : Type}
  {G : Fin m → Set (StratumGraph (n - (k + 1) + 1) 0 L a.len)}
  {H : Fin m → Set (StratumGraph (n - (k + 1) + 1) 1 L₁ a.len)}
  {GW : Fin m → Set (FrGraph (n - (k + 1)) n a.len)} {β : Fin m}
  {u : C(Canon.TopologicalSimplex a.len,
    (ofShape X.toStructuredShape).Frame (Fin.last k).succ)}
  {w : Canon.TopologicalSimplex a.len → Excision.Walls n}
  (hu : ∀ t, u t = α (stdToExt t)) (hw : ∀ t, w t = smoothWalls S (stdToExt t))

section Reps

variable {σ₀ : StructuredFamily
    (fieldStructure (CobordismSingularities.Excision.configType (pointShape n k))) m K a}

include hu hw

/-- A representative of the pair is a rotated one over a point of the bordism of the point
datum. -/
theorem exists_strata_of_mem_identifiedReps {c : ℕ}
    {y : Point n a.len × StratumRep (ofShape X.toStructuredShape) (Fin.last k).succ}
    (hy : y ∈ identifiedReps (pairField (classPairMap (pointShape n k)
      ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) isAdmissible_classPairMap u σ₀)
        (frameIdentification u w) β c) :
    ∃ zS ∈ CobordismSingularities.Excision.strata σ₀ β,
      CobordismSingularities.Excision.codim zS.2 = c ∧
      y.1 = ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) ∧
      ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
        y.2 = g • frameRep α S zS.2.2 (stdToExt zS.1.2) := by
  obtain ⟨zS, hS, hc, h₁, h₂⟩ := Collar.exists_lift_of_mem_identifiedReps hy
  obtain ⟨v, hv, he⟩ := (mem_liftStrata_pairField_iff u σ₀ β zS).1 hS
  obtain ⟨g, hg, hgu⟩ := Collar.classMk_eq_classMk_iff.1 he
  refine ⟨(zS.1, v), hv, (Collar.codim_eq_of_classMk_eq he).trans hc, h₁, g, ?_⟩
  rw [h₂, ← hgu, ← hg, moveFrame_pointRotate]
  refine Excision.Rep.ext ?_ rfl ?_
  · exact congrArg (g • ·) (hu zS.1.2)
  · show Collar.orbitWalls u w zS.1.2 (g • u zS.1.2) =
      Excision.rotWalls g (smoothWalls S (stdToExt zS.1.2))
    rw [Collar.orbitWalls_eq
      (fun g f hg => (isLinkData_ofShape X).eq_one_of_smul_eq _ g f hg) rfl, hw]

/-- A point of the bordism of the point datum gives a representative of the pair. -/
theorem frameRep_mem_identifiedReps {c : ℕ}
    {zS : Point n a.len × CobordismSingularities.Excision.ConfigValue (pointShape n k)}
    (hS : zS ∈ CobordismSingularities.Excision.strata σ₀ β)
    (hc : CobordismSingularities.Excision.codim zS.2 = c) :
    (((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2), frameRep α S zS.2.2 (stdToExt zS.1.2)) ∈
      identifiedReps (pairField (classPairMap (pointShape n k)
        ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) isAdmissible_classPairMap u σ₀)
          (frameIdentification u w) β c := by
  have h := Collar.mem_identifiedReps_of_mem_liftStrata (ω := frameIdentification u w)
    ((mem_liftStrata_pairField_iff u σ₀ β (zS.1, (zS.2, u zS.1.2))).2 ⟨zS.2, hS, rfl⟩) hc
  convert h using 2
  refine Excision.Rep.ext (hu _).symm rfl ?_
  show smoothWalls S (stdToExt zS.1.2) = Collar.orbitWalls u w zS.1.2 (u zS.1.2)
  rw [Collar.orbitWalls_self (fun g f hg => (isLinkData_ofShape X).eq_one_of_smul_eq _ g f hg), hw]

end Reps

variable (hS : X.IsSmoothing α S) (P : (pointShape n k).Tuple m K a.len)
  (hP : ∀ j β, P.1.2 j β = pointGraphs n k (GW β) j)
  (Q : X.toStructuredShape.Tuple m K a.len)
  (hQ : Q.strata = X.productBdryStrata α S G H) (hQw : Q.walls = X.productBdryWalls α S G H)
  (hGW : ∀ β, GW β = frontGraph X.length_eq '' (unlabel '' G β))
  (hH : ∀ β, H β = labelledWallGraph (WithDiscreteTopology L₁) (unlabel '' G β))
  (hcol : ∀ β, ∀ zN ∈ G β, zN.1.1.1 0 = 0 → zN.1.2.1 0 = zN.2.snd (Fin.last _))
  (x₁ : WithDiscreteTopology L₁)

include hu hw hS hP hQ hQw hGW hH hcol x₁

/-- **The strata of an encoded product with moved fibres** are those given by the pair of the
encoded bordism of the point datum and the frames. -/
theorem strata_encode_productBdry (hk : k + 1 ≤ n) (β : Fin m) :
    Excision.strata (encodeFields (a := a) hk Q) β =
      identifiedStrata (pairField (classPairMap (pointShape n k)
        ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) isAdmissible_classPairMap u
          (CobordismSingularities.Excision.encodeFields hk P))
        (frameIdentification u w) β := by
  have hPt : P.1.2 (Fin.last (k + 1)) β =
      wallPart (bulkCoord k) (pointLabel k (k + 1) k.le_succ) (GW β) :=
    (hP _ β).trans (pointGraphs_last _)
  have hPb : P.1.2 (Fin.last k).castSucc β = bulkTriple '' GW β :=
    (hP _ β).trans (pointGraphs_bulk_eq hk _)
  obtain ⟨r, σ, -, hσ⟩ := P.2.1 (Fin.last k).castSucc
  have hsym := (hσ β).2.1
  have hG := (hσ β).2.2
  rw [hPb] at hG
  obtain ⟨rt, σt, -, hσt⟩ := P.2.1 (Fin.last (k + 1))
  have hsymt := (hσt β).2.1
  have hGt := (hσt β).2.2
  rw [hPt] at hGt
  have hsound : ∀ z ∈ identifiedStrata (pairField (classPairMap (pointShape n k)
      ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) isAdmissible_classPairMap u
        (CobordismSingularities.Excision.encodeFields hk P))
      (frameIdentification u w) β,
      ∃ (j : Fin (k + 2)) (r : StratumRep (ofShape X.toStructuredShape) j),
        z.2 = mkValue j r ∧ IsRepAt Q β j (z.1.1.1, z.1.1.2, stdToExt z.1.2) r := by
    rintro z (⟨y, hy, h₁, h₂⟩ | hz)
    · obtain ⟨zS, hzS, hc, hy₁, g, hy₂⟩ := exists_strata_of_mem_identifiedReps hu hw hy
      obtain ⟨j, x, hv, hfr⟩ :=
        (CobordismSingularities.Excision.mem_strata_encodeFields hk P β zS).1 hzS
      obtain rfl : j = Fin.last (k + 1) :=
        Fin.ext ((CobordismSingularities.Excision.codim_eq hv).symm.trans hc)
      rw [hPt] at hfr
      refine ⟨Fin.last (k + 1), frameRep α S zS.2.2 (stdToExt zS.1.2),
        h₂.trans (mkValue_eq_iff.2 ⟨g, hy₂.symm⟩), ?_⟩
      rw [h₁, hy₁]
      exact isRepAt_top Q hQ hQw (hGW β) (hH β) (hcol β) x₁ hfr
    · obtain ⟨y, hy, j, e, r₁, hr₁, pt, r', hover, h₁, h₂⟩ := productSet_subset
        (W' := {y' | ∃ zS ∈ CobordismSingularities.Excision.strata
            (CobordismSingularities.Excision.encodeFields hk P) β,
          CobordismSingularities.Excision.codim zS.2 = k ∧
            y' = (((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2),
              frameRep α S zS.2.2 (stdToExt zS.1.2))}) (fun y hy => by
          obtain ⟨zS, hzS, hc, hy₁, g, hy₂⟩ := exists_strata_of_mem_identifiedReps hu hw hy
          exact ⟨_, ⟨zS, hzS, hc, rfl⟩, hy₁.symm, g⁻¹, by rw [hy₂, inv_smul_smul]⟩) hz
      obtain ⟨zS, hzS, hc, rfl⟩ := hy
      obtain ⟨jS, x, hv, hfr⟩ :=
        (CobordismSingularities.Excision.mem_strata_encodeFields hk P β zS).1 hzS
      obtain rfl : jS = (Fin.last k).castSucc :=
        Fin.ext ((CobordismSingularities.Excision.codim_eq hv).symm.trans hc)
      rw [hPb] at hfr
      obtain ⟨pos, hpos⟩ : ∃ pos, zS.1.1.1 = push (bulkCoord k) pos := by
        obtain ⟨_, ⟨zW, -, rfl⟩, hzq, -⟩ := hfr.1
        exact ⟨zW.1.1.1, (congrArg Prod.fst hzq :).symm⟩
      rw [hpos] at hfr
      refine ⟨j.castLE (Nat.le_succ _), r', h₂, ?_⟩
      have h := isRepAt_product (p := (pos, zS.1.1.2, stdToExt zS.1.2)) hS Q hQ hQw (hGW β) hG
        hfr hr₁ hover
      rw [h₁]
      show IsRepAt Q β _ (pt + collarMove k zS.1.1.1, _) r'
      rw [hpos, collarMove_push, push_wallCoord]
      exact h
  ext z
  rw [Excision.mem_strata_encodeFields]
  refine ⟨?_, hsound z⟩
  rintro ⟨j, r, hv, hr⟩
  obtain ⟨z', hz', hz₁⟩ : ∃ z' ∈ identifiedStrata (pairField (classPairMap (pointShape n k)
      ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) isAdmissible_classPairMap u
        (CobordismSingularities.Excision.encodeFields hk P))
      (frameIdentification u w) β, z'.1 = z.1 ∧ Excision.codim z'.2 = j := by
    obtain ⟨zq, hzq, hq, -⟩ := hr.exists_mem
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · rw [hQ, StructuredSingularityDatum.productBdryStrata_castSucc] at hzq
      obtain ⟨p, v, hfr, e, r₁, hr₁, pt, r', hover, hpt⟩ :=
        exists_bulkFrame hsym hG (hGW β) hS hzq
      have hpz := hq.symm.trans hpt
      obtain ⟨hy, ht⟩ := Prod.ext_iff.1 hpz
      change z.1.1.1 = pt + wallSlotEmb k p.1 at hy
      change (z.1.1.2, stdToExt z.1.2) = p.2 at ht
      obtain ⟨pos, times, t⟩ := p
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      let zS : Point n a.len × CobordismSingularities.Excision.ConfigValue (pointShape n k) :=
        (((push (bulkCoord k) pos, z.1.1.2), z.1.2),
          (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, v.1.ofTopology⟩, v.2))
      have hzS : zS ∈ CobordismSingularities.Excision.strata
          (CobordismSingularities.Excision.encodeFields hk P) β :=
        (CobordismSingularities.Excision.mem_strata_encodeFields hk P β zS).2
          ⟨(Fin.last k).castSucc, v.1.ofTopology, rfl, by rw [hPb]; exact hfr⟩
      refine ⟨(z.1, mkValue (j.castLE (Nat.le_succ _)) r'), Or.inr ?_, rfl, rfl⟩
      refine ⟨_, frameRep_mem_identifiedReps hu hw hzS (c := k) rfl, j, e, r₁, hr₁, pt, r', hover,
        ?_, rfl⟩
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      show z.1.1.1 = pt + collarMove k (push (bulkCoord k) pos)
      rw [collarMove_push, push_wallCoord]
      exact hy
    · rw [hQ, StructuredSingularityDatum.productBdryStrata_last] at hzq
      obtain ⟨z₀, hz₀, he, -⟩ := (mem_productTop_iff (hGW β) (hH β) (hcol β) x₁
        (pointLabel k (k + 1) k.le_succ) zq).1 hzq
      obtain ⟨v, hfr⟩ := CobordismSingularities.Excision.exists_isFrameAt hsymt hGt hz₀
      have hpz := hq.symm.trans (congrArg Prod.fst he)
      obtain ⟨hy, ht⟩ := Prod.ext_iff.1 hpz
      change z.1.1.1 = collarMove k z₀.1.1.1 at hy
      change (z.1.1.2, stdToExt z.1.2) = z₀.1.1.2 at ht
      let zS : Point n a.len × CobordismSingularities.Excision.ConfigValue (pointShape n k) :=
        (((z₀.1.1.1, z.1.1.2), z.1.2),
          (WithTopology.toTopology ⊥ ⟨Fin.last (k + 1), v.1.ofTopology⟩, v.2))
      have hzS : zS ∈ CobordismSingularities.Excision.strata
          (CobordismSingularities.Excision.encodeFields hk P) β := by
        refine (CobordismSingularities.Excision.mem_strata_encodeFields hk P β zS).2
          ⟨Fin.last (k + 1), v.1.ofTopology, rfl, ?_⟩
        rw [hPt]
        exact (show (z₀.1.1.1, z.1.1.2, stdToExt z.1.2) = z₀.1.1 from Prod.ext rfl ht) ▸ hfr
      exact ⟨(z.1, mkValue (Fin.last k).succ (frameRep α S v.2 (stdToExt z.1.2))),
        Or.inl ⟨_, frameRep_mem_identifiedReps hu hw hzS (c := k + 1) rfl,
        Prod.ext (Prod.ext hy rfl) rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨hz₁, hcod⟩ := hz₁
  obtain ⟨j', r', hv', hr'⟩ := hsound z' hz'
  obtain rfl : j' = j := Fin.ext (by rw [hv'] at hcod; exact hcod)
  rw [hz₁] at hr'
  obtain ⟨g, hg⟩ := (isRepAt_iff_exists_smul hr').1 hr
  have he : z' = z := Prod.ext hz₁ (hv'.trans ((mkValue_eq_iff.2 ⟨g, hg⟩).symm.trans hv.symm))
  exact he ▸ hz'

end CobordismSingularities.Structured
