import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum

/-!
# The wall points of the links of a datum

A wall inside a fibre of a singularity datum, read from the walls of a representative at a point
of a link, lies on the shallower stratum of the fibre: its point carries a representative whose
vectors span the vector of the wall, and it differs from the point of the deeper stratum outside
the coordinates of that stratum and its radial coordinate alone.

## Main results

* `CobordismSingularities.Collar.exists_link_of_mem_walls`: the wall points of the links of the
  deepest codimension of a datum.
-/

open Bundle Set HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ}

variable (X : StructuredSingularityDatum n (k + 1))

/-- **A wall point of a link of a datum**, put over its point, is a point of the shallower
stratum with the vector of the wall, and the offset and the vector vanish in the coordinates of
the stratum and on its radial coordinate. -/
theorem exists_link_of_mem_walls {f : (ofShape X.toStructuredShape).Frame (Fin.last k).succ}
    {j : Fin (k + 1)} {e : ℕ → ℝ}
    {r : StratumRep (ofShape X.toStructuredShape)
      (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))}
    (her : (e, r) ∈ (ofShape X.toStructuredShape).link (Fin.last k) f j) {j' : ℕ}
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ r.walls j') :
    (∃ (h : j' < (j : ℕ)) (r' : _),
        (e + w.2.1, r') ∈ (ofShape X.toStructuredShape).link (Fin.last k) f ⟨j', h.trans j.isLt⟩ ∧
        (w.2.2, 0) + boxComb (j : ℕ) r.vec w.1.2.2 ∈ Submodule.span ℝ (range r'.vec)) ∧
      ∀ q, q ∈ stratumCoords k (j : ℕ) ∨ q + (j : ℕ) = k → w.2.1 q = 0 ∧ w.2.2 q = 0 := by
  obtain ⟨h0, hwalls, hr⟩ := her
  rw [hwalls] at hw
  obtain ⟨-, i', j'', hi', rfl, hent⟩ := hw
  have hi'k : (i' : ℕ) < k := i'.isLt
  have hkn : k < n := X.length_le
  have hX := X.isLink (Fin.last k) f
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  let B : Ambient n := boxComb (j : ℕ) r.vec w.1.2.2
  obtain ⟨b, v, hdir, -⟩ := hr fun q ↦ w.1.2.2 ⟨q + (j : ℕ), by omega⟩
  replace hdir : B.2 = _ := (congrArg Prod.snd (boxComb_eq_frameComb h0 _)).trans hdir
  let src : FamilyVector n 0 × PointVector :=
    (((e, (sliceTime n k, s)), B), (w.1.1, w.1.2.1))
  have hW : (src, (e + w.2.1, B.1 + w.2.2)) ∈
      X.toStructuredShape.frameWalls (Fin.last k) f i' j'' := by
    refine ⟨Collar.sliceTime_mem_box k s, fun d hd ↦ ⟨if_neg hd.ne, ?_⟩, hent⟩
    show B.2 d = 0
    rw [show B.2 = _ from hdir]
    exact linkDirection_of_lt _ _ _ hd
  obtain ⟨ι, hι, -, -, hproj, -⟩ := hX.2.2.1 i' j'' (0 : Fin 1)
  change X.toStructuredShape.frameWalls (Fin.last k) f i' j'' = _ at hι
  rw [hι] at hW
  obtain ⟨p, hp, hpe⟩ := hW
  obtain ⟨rfl, hval⟩ := Prod.mk.inj hpe
  obtain ⟨hpt, hvec, hpt0, hvec0⟩ := hproj src hp
  rw [hval] at hpt hvec hpt0 hvec0
  have hnot : radialCoord k (i' : ℕ) ∉ stratumCoords k ((i' : ℕ) + 1) := by
    simp only [radialCoord, stratumCoords, mem_ofPred_eq]
    omega
  refine ⟨⟨show (j'' : ℕ) < (j : ℕ) by omega, ?_⟩, fun q hq ↦ ?_⟩
  · obtain ⟨zS, hzS, zE, hzE, hlab, hsrc⟩ := hp
    obtain ⟨hsrc1, hsrc2⟩ := Prod.mk.inj hsrc
    obtain ⟨v', hv'⟩ := (Extend.isRegularLink_of_isLinkFibre
      (X := X.toStructuredShape) (i := i'.castLE (Fin.last k).isLt.le)
      (show (i' : ℕ) < n by omega) (X.isLink _) j'').full zE hzE 0 zS.2 hlab.symm
    obtain ⟨ε, -, hpos, hcol⟩ := hX.2.2.2.1 i' j'' (0 : Fin 1)
    let z : (X.toStructuredShape.truncate (Fin.last k) (Fin.last k).isLt.le).Graph
        (j''.castLE (Nat.succ_le_succ i'.isLt.le)) 0 :=
      (((e + w.2.1, (sliceTime n k, s)), (B.1 + w.2.2, B.2)), v')
    have hz : z ∈ X.toStructuredShape.frameCylinder (Fin.last k) f
        (j''.castLE (Nat.succ_le_succ i'.isLt.le)) := by
      refine (hcol z ?_).2 ⟨zS, hzS, ((zE.1.1, (0, zS.2)), v'), hv', (e + w.2.1, B.1 + w.2.2),
        ?_, 0, 0, le_rfl, rfl, ?_, ?_, rfl⟩
      · exact hpt0.trans_lt (hpos _ (Collar.sliceTime_mem_box k s))
      · show ((zS.1, zE.1.1), _) ∈ X.toStructuredShape.frameWalls (Fin.last k) f i' j''
        rw [hι, ← hsrc1, ← hsrc2]
        exact ⟨src, ⟨zS, hzS, zE, hzE, hlab, hsrc⟩, Prod.ext rfl hval⟩
      · rw [← hsrc1]
        simp [z]
      · rw [← hsrc1]
        simp [z]
    obtain ⟨r', hr'⟩ := Structured.Excision.exists_mem_fibreLink hX hz
    refine ⟨r', hr', ?_⟩
    obtain ⟨N, σ, -, hσ⟩ := hX.1 (j''.castLE (Nat.succ_le_succ i'.isLt.le))
    obtain ⟨w', -, hsum⟩ := ((isVecAt_of_mem_fibreLink hr').mem_iff (hσ 0).2.2
      (B.1 + w.2.2, B.2) v').1 hz
    rw [show (w.2.2, (0 : Fin n → ℝ)) + boxComb (j : ℕ) r.vec w.1.2.2 = (B.1 + w.2.2, B.2) from
      Prod.ext (add_comm _ _) (zero_add _), hsum]
    exact Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  · have hq' : q ∈ stratumCoords k ((i' : ℕ) + 1) ∨ q = radialCoord k (i' : ℕ) := by
      rcases hq with hq | hq
      · exact .inl (hi' ▸ hq)
      · exact .inr (by simp only [radialCoord]; omega)
    have he : ∀ q, (stratumCoords k ((i' : ℕ) + 1)).indicator (e + w.2.1) q = e q :=
      congrFun hpt
    have hB : ∀ q, (stratumCoords k ((i' : ℕ) + 1)).indicator (B.1 + w.2.2) q = B.1 q :=
      congrFun hvec
    rcases hq' with hq | rfl
    · have h1 := he q
      have h2 := hB q
      rw [indicator_of_mem hq, Pi.add_apply] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · have h1 := he (radialCoord k (i' : ℕ))
      have h2 := hB (radialCoord k (i' : ℕ))
      rw [indicator_of_notMem hnot] at h1 h2
      have h3 : e (radialCoord k (i' : ℕ)) + w.2.1 (radialCoord k (i' : ℕ)) = 0 := hpt0
      have h4 : B.1 (radialCoord k (i' : ℕ)) + w.2.2 (radialCoord k (i' : ℕ)) = 0 := hvec0
      exact ⟨by linarith, by linarith⟩

end CobordismSingularities.Collar
