import Canon.CobordismSingularities.Structured.Proofs.Extend.Flat
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Defs
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls

/-!
# The maps that move the strata, on vectors

Maps that may move the strata in the band of a wall are given on the doubles by positions and
their derivative, so they are continuous and injective on the vectors of a stratum, linear at
every point, and keep the coordinates of the deeper strata.

## Main results

* `CobordismSingularities.Extend.IsTransport.isBundleStratum_transportStrata`: the moved strata.
* `CobordismSingularities.Extend.IsTransport.exists_formula`: the formula on the vectors.
-/

open Bundle HigherBord Set Function
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {i : Fin k} {w w₀ : ℝ}
  {p : X.toStructured.Tuple m K l}
  {f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l}

/-- A stratum of codimension at most `i` is moved. -/
theorem transportStrata_of_le {j : Fin (k + 1)} (hj : (j : ℕ) ≤ i) (β : Fin m) :
    transportStrata X i p f j β =
      (fun z => (f ⟨j, Nat.lt_succ_of_le hj⟩ β z.1, z.2)) '' p.strata j β :=
  dif_pos hj

/-- A deeper stratum is unchanged. -/
theorem transportStrata_of_lt {j : Fin (k + 1)} (hj : (i : ℕ) < j) (β : Fin m) :
    transportStrata X i p f j β = p.strata j β :=
  dif_neg (not_le.2 hj)

namespace IsTransport

variable (h : IsTransport X i w w₀ p f)

include h in
/-- The bands of constant width have positive width. -/
theorem pos_width : 0 < w :=
  h.pos.trans h.lt

include h in
/-- **The moved strata are strata.** -/
theorem isBundleStratum_transportStrata (j : Fin (k + 1)) :
    IsBundleStratum (k - (j : ℕ)) p.intervals (transportStrata X i p f j) := by
  by_cases hj : (j : ℕ) ≤ i
  · obtain ⟨r, R, σ, O, F, hdisj, hσ, hO, hMO, hF, hinj, hd, hbdd, hsym, hpos, hf⟩ :=
      h.move ⟨j, Nat.lt_succ_of_le hj⟩
    have heq : transportStrata X i p f j = fun β => moveGraph F '' p.strata j β := by
      funext β
      rw [transportStrata_of_le hj]
      exact image_congr fun z hz => Prod.ext (hf β z hz) rfl
    rw [heq]
    exact isBundleStratum_move σ hdisj hσ hO hMO hF hinj hd hbdd hsym hpos
  · rw [show transportStrata X i p f j = p.strata j from
      funext fun β => transportStrata_of_lt (not_le.1 hj) β]
    exact p.2.1 j

include h in
/-- The moved strata keep the coordinates of the strata. -/
theorem eq_zero_of_mem_transportStrata {j : Fin (k + 1)} {β : Fin m}
    {z : X.toStructured.Graph j l} (hz : z ∈ transportStrata X i p f j β) {c : ℕ}
    (hc : c ∉ stratumCoords k (j : ℕ)) : z.1.1.1 c = 0 ∧ z.1.2.1 c = 0 := by
  by_cases hj : (j : ℕ) ≤ i
  · rw [transportStrata_of_le hj] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    exact (h.keep ⟨j, Nat.lt_succ_of_le hj⟩ β z hz).2.2 c hc
  · rw [transportStrata_of_lt (not_le.1 hj)] at hz
    exact p.2.2.1 j β z hz c hc

variable {j : Fin ((i : ℕ) + 1)} {β : Fin m}

include h in
/-- The times stay. -/
theorem apply_times {y : FamilyVector n l} (hy : y ∈
    (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)) :
    (f j β y).1.2 = y.1.2 ∧ (f j β y).2.2 = y.2.2 := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact (h.keep j β z hz).1

include h in
/-- The coordinates off those of the link of codimension `i + 1` stay. -/
theorem apply_coord {y : FamilyVector n l} (hy : y ∈
    (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)) {c : ℕ}
    (hc : c ∉ range (linkCoord k i)) :
    (f j β y).1.1 c = y.1.1 c ∧ (f j β y).2.1 c = y.2.1 c := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact (h.keep j β z hz).2.1 c hc

include h in
/-- The radial coordinates from that of codimension `i + 1` on stay. -/
theorem apply_radial {y : FamilyVector n l} (hy : y ∈
    (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)) {i' : Fin k} (hi : i ≤ i') :
    (f j β y).1.1 (radialCoord k i') = y.1.1 (radialCoord k i') ∧
      (f j β y).2.1 (radialCoord k i') = y.2.1 (radialCoord k i') :=
  h.apply_coord hy fun ⟨q, hq⟩ => linkCoord_ne_radialCoord_of_le hi i'.isLt q hq

include h in
/-- The parts in the coordinates of the deeper strata stay. -/
theorem indicator_apply {y : FamilyVector n l} (hy : y ∈
    (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)) {a : ℕ} (ha : (i : ℕ) < a) :
    (stratumCoords k a).indicator (f j β y).1.1 = (stratumCoords k a).indicator y.1.1 ∧
      (stratumCoords k a).indicator (f j β y).2.1 = (stratumCoords k a).indicator y.2.1 := by
  have key : ∀ c ∈ stratumCoords k a,
      (f j β y).1.1 c = y.1.1 c ∧ (f j β y).2.1 c = y.2.1 c := fun c hc =>
    h.apply_coord hy fun ⟨q, hq⟩ => linkCoord_notMem_stratumCoords i.isLt ha q (hq ▸ hc)
  exact ⟨indicator_congr fun c hc => (key c hc).1, indicator_congr fun c hc => (key c hc).2⟩

include h in
/-- **The formula.** On the vectors of a stratum the map reads finitely many coordinates and
moves them by a map of positions smooth near the points and by its derivative. -/
theorem exists_formula :
    ∃ (r R : ℕ) (O : Set (Ambient r n l)) (F : Ambient r n l → Fin R → ℝ),
      IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧
        ∀ y ∈ (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β),
            (vecRestrict r y).1.toAmbient ∈ O ∧ vecToInf r (vecRestrict r y) = y ∧
          f j β y = ((movePoint F (vecRestrict r y).1).toInf,
            (extendZero R (moveVec F (vecRestrict r y).1 (vecRestrict r y).2).1, y.2.2)) := by
  obtain ⟨r, R, σ, O, F, -, hσ, hO, hMO, hF, -, -, -, -, -, hf⟩ := h.move j
  refine ⟨r, R, O, F, hO, hF, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hf' := hf β z hz
  obtain ⟨-, G, -, -, hG⟩ := hσ β
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  change (vecRestrict r (vecToInf r q.1)).1.toAmbient ∈ O ∧
    vecToInf r (vecRestrict r (vecToInf r q.1)) = vecToInf r q.1 ∧ _
  refine ⟨?_, congrArg (vecToInf r) (vecRestrict_vecToInf q.1), hf'⟩
  rw [vecRestrict_vecToInf]
  exact hMO β _ q.2.1.1

include h in
/-- The map is continuous on the vectors of a stratum. -/
theorem continuousOn_apply : ContinuousOn (f j β)
    (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) := by
  obtain ⟨r, R, O, F, hO, hF, hf⟩ := h.exists_formula (j := j) (β := β)
  have hres : Continuous (vecRestrict (n := n) (l := l) r) := continuous_vecRestrict
  have hA : Continuous fun y : FamilyVector n l => (vecRestrict r y).1.toAmbient :=
    Total.continuous_toAmbient.comp hres.fst
  have hext : Continuous (extendZero R) := continuous_pi fun q => by
    unfold extendZero
    split
    · exact continuous_apply _
    · exact continuous_const
  refine ContinuousOn.congr ?_ fun y hy => (hf y hy).2.2
  refine ((hext.comp_continuousOn (hF.continuousOn.comp hA.continuousOn fun y hy => (hf y hy).1)
    ).prodMk hres.fst.snd.continuousOn).prodMk
      ((hext.comp_continuousOn ?_).prodMk continuous_snd.snd.continuousOn)
  exact ((hF.continuousOn_fderiv_of_isOpen hO (by simp)).comp hA.continuousOn
    fun y hy => (hf y hy).1).clm_apply
    (hres.snd.fst.prodMk (hres.snd.snd.prodMk continuous_const)).continuousOn

include h in
/-- The map is injective on the vectors of a stratum. -/
theorem injOn_apply :
    InjOn (f j β) (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) := by
  obtain ⟨r, R, σ, O, F, -, hσ, -, -, -, hinj, hd, -, -, -, hf⟩ := h.move j
  obtain ⟨-, G, -, -, hG⟩ := hσ β
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
  rw [hf β z hz, hf β z' hz'] at he
  rw [hG] at hz hz'
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hz'
  rw [moveGraph_apply, moveGraph_apply] at he
  have hx : q.1.1 = q'.1.1 :=
    hinj (mem_iUnion_of_mem β q.2.1.1) (mem_iUnion_of_mem β q'.2.1.1)
      (Total.toInf_injective (congrArg Prod.fst he :))
  have hu : q.1.2 = q'.1.2 := by
    refine hd β q.1.1 q.2.1.1 q.2.1.2 (hx ▸ q'.2.1.2) (Prod.ext ?_ ?_)
    · rw [hx] at he ⊢
      exact extendZero_injective R (congrArg (fun y => y.2.1) he :)
    · exact (congrArg (fun y => y.2.2) he :)
  exact congrArg (vecToInf r) (Prod.ext hx hu)

include h in
/-- The moved point depends on the point alone. -/
theorem apply_fst_eq {y y' : FamilyVector n l} (hy : y ∈
    (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β))
    (hy' : y' ∈ (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β))
    (he : y.1 = y'.1) :
    (f j β y).1 = (f j β y').1 := by
  obtain ⟨r, R, O, F, -, -, hf⟩ := h.exists_formula (j := j) (β := β)
  rw [(hf y hy).2.2, (hf y' hy').2.2]
  show (movePoint F (vecRestrict r y).1).toInf = (movePoint F (vecRestrict r y').1).toInf
  simp only [vecRestrict, he]

include h in
/-- At one point the moved vector is a linear function of the vector. -/
theorem exists_linear (s : TotalInf n l) :
    ∃ L : (ℕ → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (ℕ → ℝ),
      ∀ y ∈ (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β),
          y.1 = s → (f j β y).2.1 = L y.2 := by
  obtain ⟨r, R, O, F, -, -, hf⟩ := h.exists_formula (j := j) (β := β)
  let D : Ambient r n l →L[ℝ] Fin R → ℝ :=
    fderiv ℝ F (Total.toAmbient ((fun q : Fin r => s.1 q), s.2))
  refine ⟨{ toFun := fun v => extendZero R (D ((fun q : Fin r => v.1 q), v.2, 0))
            map_add' := fun v v' => ?_
            map_smul' := fun t v => ?_ }, fun y hy he => ?_⟩
  · have e : (((fun q : Fin r => (v + v').1 q), (v + v').2, 0) : Ambient r n l) =
        ((fun q : Fin r => v.1 q), v.2, 0) + ((fun q : Fin r => v'.1 q), v'.2, 0) :=
      Prod.ext rfl (Prod.ext rfl (add_zero _).symm)
    rw [e, map_add]
    funext c
    by_cases hc : c < R <;> simp [extendZero, hc]
  · have e : (((fun q : Fin r => (t • v).1 q), (t • v).2, 0) : Ambient r n l) =
        t • ((fun q : Fin r => v.1 q), v.2, 0) :=
      Prod.ext rfl (Prod.ext rfl (smul_zero t).symm)
    rw [e, map_smul]
    funext c
    by_cases hc : c < R <;> simp [extendZero, hc]
  · subst he
    rw [(hf y hy).2.2]
    rfl

end IsTransport

end CobordismSingularities.Extend
