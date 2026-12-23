import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Automorphism
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Defs

/-!
# The automorphisms of a reidentification

A function of the vectors in the band of a wall with values in the vectors of the link moves every
vector of the band to the one over the new vector of the link, at the same radial coordinate.
This is an automorphism of the vectors of every stratum and keeps the labels.

## Main definitions

* `CobordismSingularities.Extend.reVector i W p κ j β`: the automorphism.

## Main results

* `CobordismSingularities.Extend.reVector_bandVector`: its values in the band.
* `CobordismSingularities.Extend.IsReidentification.isFibreAut`: it is an automorphism.
* `CobordismSingularities.Extend.IsReidentification.proj_eq`: it keeps the labels.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ}

open scoped Classical in
/-- The vectors in the band moved to those over the new vectors of the link. -/
def reVector {X : StructuredShape n k} (i : Fin k) (W : ℝ) (p : X.Tuple m K l)
    (κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector) (j : Fin (k + 1)) (β : Fin m)
    (y : FamilyVector n l) : FamilyVector n l :=
  if h : (j : ℕ) ≤ i then
    if y.1.1 (radialCoord k i) < W then
      bandVector p i ⟨j, Nat.lt_succ_of_le h⟩ β (stratumPart k i y, κ ⟨j, Nat.lt_succ_of_le h⟩ β y)
        (y.1.1 (radialCoord k i)) (y.2.1 (radialCoord k i))
    else y
  else y

section General

variable {X : StructuredShape n k} {i : Fin k} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {p : X.Tuple m K l} {q q' : FamilyVector n l × PointVector} {W : ℝ}
  {κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector}

/-- The automorphism in the band. -/
theorem reVector_bandVector (hq : q ∈ wallSource p i j β) {a : ℝ} (haW : a < W) (b : ℝ) :
    reVector i W p κ (j.castLE (Nat.succ_le_succ i.isLt.le)) β (bandVector p i j β q a b) =
      bandVector p i j β (q.1, κ j β (bandVector p i j β q a b)) a b := by
  obtain ⟨h1, h2⟩ := bandVector_radial (p := p) (β := β) (i := i) (j := j) q a b
  rw [reVector, dif_pos (Nat.le_of_lt_succ j.isLt : ((j.castLE _ : Fin (k + 1)) : ℕ) ≤ i),
    if_pos (h1.trans_lt haW)]
  simp only [Fin.val_castLE, Fin.eta, stratumPart_bandVector hq, h1, h2]

/-- Outside the band nothing moves. -/
theorem reVector_of_le {j : Fin (k + 1)} {y : FamilyVector n l}
    (h : W ≤ y.1.1 (radialCoord k i)) : reVector i W p κ j β y = y := by
  unfold reVector
  split_ifs with h1 h2
  · exact absurd h2 h.not_gt
  all_goals rfl

/-- The deeper strata do not move. -/
theorem reVector_of_lt {j : Fin (k + 1)} (h : (i : ℕ) < j) (y : FamilyVector n l) :
    reVector i W p κ j β y = y :=
  dif_neg h.not_ge

end General

variable {X : SingularityShape n k} {i : Fin k} {W w : ℝ} {p : X.toStructured.Tuple m K l}
  {κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector}
  {j : Fin ((i : ℕ) + 1)} {β : Fin m}

namespace IsReidentification

/-- Near the edge of the band nothing moves. -/
theorem reVector_eq_self (h : IsReidentification X i W w p κ) (hflat : IsFlat W p) :
    ∃ W₁ < W, ∀ (j : Fin (k + 1)) (β : Fin m), ∀ y ∈ Prod.fst '' p.strata j β,
      W₁ ≤ y.1.1 (radialCoord k i) → reVector i W p κ j β y = y := by
  obtain ⟨W₁, hW₁, he⟩ := h.eq_old
  refine ⟨W₁, hW₁, fun j β y hy hle => ?_⟩
  rcases lt_or_ge (i : ℕ) j with hj | hj
  · exact reVector_of_lt hj y
  rcases le_or_gt W (y.1.1 (radialCoord k i)) with hW | hW
  · exact reVector_of_le hW
  obtain ⟨q, hq, -, hy'⟩ :=
    exists_eq_bandVector (j := ⟨j, Nat.lt_succ_of_le hj⟩) hflat hy hW
  rw [hy']
  refine (reVector_bandVector (j := ⟨j, Nat.lt_succ_of_le hj⟩) hq hW _).trans ?_
  rw [he _ β q hq _ _ hle hW]

/-- **The moved vectors form an automorphism of the vectors of every stratum.** -/
theorem isFibreAut (h : IsReidentification X i W w p κ) (hflat : IsFlat W p)
    (hreg : IsRegularLink X.toStructured i j) :
    IsFibreAut (Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
      (reVector i W p κ (j.castLE (Nat.succ_le_succ i.isLt.le)) β) := by
  set jk := j.castLE (Nat.succ_le_succ i.isLt.le)
  set V := Prod.fst '' p.strata jk β
  set r := radialCoord k (i : ℕ)
  have hband : ∀ y ∈ V, y.1.1 r < W → ∃ q ∈ wallSource p i j β, 0 ≤ y.1.1 r ∧
      y = bandVector p i j β q (y.1.1 r) (y.2.1 r) ∧
      (q.1, κ j β y) ∈ wallSource p i j β ∧
      reVector i W p κ jk β y =
        bandVector p i j β (q.1, κ j β y) (y.1.1 r) (y.2.1 r) := fun y hy hlt => by
    obtain ⟨q, hq, ha, hy'⟩ := exists_eq_bandVector hflat hy hlt
    have hm := h.mem j β q hq _ (y.2.1 r) ha hlt
    have hmv := reVector_bandVector (κ := κ) hq hlt (y.2.1 r)
    rw [← hy'] at hm hmv
    exact ⟨q, hq, ha, hy', hm, hmv⟩
  have hrad : ∀ y ∈ V, (reVector i W p κ jk β y).1.1 r = y.1.1 r ∧
      (reVector i W p κ jk β y).2.1 r = y.2.1 r := fun y hy => by
    rcases le_or_gt W (y.1.1 r) with hW | hW
    · rw [reVector_of_le hW]
      exact ⟨rfl, rfl⟩
    · obtain ⟨q, -, -, -, -, hM⟩ := hband y hy hW
      rw [hM]
      exact bandVector_radial _ _ _
  refine ⟨⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun y hy => ?_⟩, fun y hy => ?_,
    fun y hy y' hy' he => ?_, fun y hy y' hy' he c c' => ?_, ?_⟩
  · rcases le_or_gt W (y.1.1 r) with hW | hW
    · rw [reVector_of_le hW]
      exact hy
    · obtain ⟨q, -, ha, -, hm, hM⟩ := hband y hy hW
      rw [hM]
      exact bandVector_mem hflat hreg hm ha hW _
  · obtain ⟨h1, h2⟩ := hrad y hy
    rw [he, (hrad y' hy').1] at h1
    rw [he, (hrad y' hy').2] at h2
    rcases le_or_gt W (y.1.1 r) with hW | hW
    · rwa [reVector_of_le hW, reVector_of_le (h1 ▸ hW)] at he
    · obtain ⟨q, hq, ha, hy1, hm, hM⟩ := hband y hy hW
      obtain ⟨q', hq', -, hy1', hm', hM'⟩ := hband y' hy' (h1 ▸ hW)
      rw [hM, hM', h1, h2] at he
      obtain ⟨e, -, -⟩ := bandVector_injective hm hm' he
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only at e1 e2
      have hq₁ : ((q.1, q'.2) : FamilyVector n l × PointVector) ∈ wallSource p i j β := by
        rw [e1]
        exact hq'
      have e3 : q.2 = q'.2 := (h.bijOn j β q.1 (y.1.1 r) (y.2.1 r) ha hW).injOn
        (show (q.1, q.2) ∈ wallSource p i j β from hq) hq₁ (by
          show κ j β _ = κ j β _
          rw [show (q.1, q'.2) = q' from Prod.ext e1 rfl, ← hy1, e2]
          conv_lhs => rw [hy1']
          rw [h1, h2])
      rw [hy1, hy1', h1, h2, Prod.ext e1 e3]
  · rcases le_or_gt W (y.1.1 r) with hW | hW
    · exact ⟨y, hy, reVector_of_le hW⟩
    · obtain ⟨q, hq, ha, hy'⟩ := exists_eq_bandVector hflat hy hW
      obtain ⟨e, he, hκ⟩ :=
        (h.bijOn j β q.1 _ (y.2.1 r) ha hW).surjOn (show (q.1, q.2) ∈ wallSource p i j β from hq)
      refine ⟨_, bandVector_mem hflat hreg he ha hW (y.2.1 r),
        (reVector_bandVector he hW _).trans ?_⟩
      show bandVector p i j β (q.1, κ j β _) _ _ = y
      rw [show κ j β (bandVector p i j β (q.1, e) (y.1.1 r) (y.2.1 r)) = q.2 from hκ]
      exact hy'.symm
  · rcases le_or_gt W (y.1.1 r) with hW | hW
    · rw [reVector_of_le hW]
      exact ⟨rfl, rfl⟩
    · obtain ⟨q, -, -, hy', -, hM⟩ := hband y hy hW
      rw [hM]
      constructor
      · show q.1.1.2 = y.1.2
        exact (congrArg (fun z : FamilyVector n l => z.1.2) hy').symm
      · show q.1.2.2 = y.2.2
        exact (congrArg (fun z : FamilyVector n l => z.2.2) hy').symm
  · have hr : y.1.1 r = y'.1.1 r := by rw [he]
    rcases le_or_gt W (y.1.1 r) with hW | hW
    · rw [reVector_of_le hW, reVector_of_le (hr ▸ hW), he]
    · obtain ⟨q, hq, ha, hy1, hm, hM⟩ := hband y hy hW
      obtain ⟨q', hq', -, hy1', hm', hM'⟩ := hband y' hy' (hr ▸ hW)
      obtain ⟨e1, e2⟩ := eq_of_bandVector_fst_eq (a := y.1.1 r) (b := y.2.1 r) (a' := y'.1.1 r)
        (b' := y'.2.1 r) hreg hq hq' (by rw [← hy1, ← hy1']; exact he)
      have hκ := h.fst_eq j β q hq q' hq' e1 e2 _ (y.2.1 r) (y'.2.1 r) ha hW
      rw [← hy1, hr, ← hy1'] at hκ
      rw [hM, hM', bandVector_eq hm, bandVector_eq hm', hr]
      exact Prod.ext (congrArg (_ + ·) (wallFun_fst_eq hm hm' e1 hκ))
        (congrArg Prod.snd (show q.1.1 = q'.1.1 from e1) :)
  · have hr : y.1.1 r = y'.1.1 r := by rw [he]
    rcases le_or_gt W (y.1.1 r) with hW | hW
    · rw [reVector_of_le (y := (y.1, c • y.2 + c' • y'.2)) hW, reVector_of_le hW,
        reVector_of_le (hr ▸ hW)]
    · obtain ⟨q, hq, ha, hy1, hm, hM⟩ := hband y hy hW
      obtain ⟨q', hq', -, hy1', hm', hM'⟩ := hband y' hy' (hr ▸ hW)
      obtain ⟨e1, e2⟩ := eq_of_bandVector_fst_eq (a := y.1.1 r) (b := y.2.1 r) (a' := y'.1.1 r)
        (b' := y'.2.1 r) hreg hq hq' (by rw [← hy1, ← hy1']; exact he)
      obtain ⟨hq'', -⟩ := wallFun_smul_add hreg hq hq' e1 e2 c c'
      have hbb := (bandVector_smul_add (a := y.1.1 r) (b := y.2.1 r) (b' := y'.2.1 r) hreg hq hq' e1
        e2 c c').2
      rw [← hy1, hr, ← hy1'] at hbb
      rw [← hbb]
      refine (congrArg Prod.snd (reVector_bandVector hq'' (hr ▸ hW) _)).trans ?_
      have hκ1 := h.fst_eq j β q hq _ hq'' rfl rfl _ (y.2.1 r) (c * y.2.1 r + c' * y'.2.1 r) ha hW
      have hκ2 := h.linear j β q hq q' hq' e1 e2 _ (y.2.1 r) (y'.2.1 r) c c' ha hW
      have hκ3 := h.fst_eq j β q hq q' hq' e1 e2 _ (y.2.1 r) (y'.2.1 r) ha hW
      rw [← hy1, hr, ← hy1'] at hκ2 hκ3
      rw [← hy1, hr] at hκ1
      rw [hM, hM', hr, show κ j β (bandVector p i j β ((q.1.1, c • q.1.2 + c' • q'.1.2),
          (q.2.1, c • q.2.2 + c' • q'.2.2)) (y'.1.1 r) (c * y.2.1 r + c' * y'.2.1 r)) =
        ((κ j β y).1, c • (κ j β y).2 + c' • (κ j β y').2) from Prod.ext hκ1.symm hκ2,
        (bandVector_smul_add (a := y'.1.1 r) (b := y.2.1 r) (b' := y'.2.1 r) hreg hm hm' e1 hκ3 c
          c').2]
  · obtain ⟨W₁, hW₁, hedge⟩ := h.reVector_eq_self hflat
    have hrc : Continuous fun y : FamilyVector n l => y.1.1 r :=
      (continuous_apply r).comp (continuous_fst.comp continuous_fst)
    intro y₀ hy₀
    rcases lt_or_ge (y₀.1.1 r) W with hW | hW
    · refine (continuousWithinAt_inter ((isOpen_lt hrc continuous_const).mem_nhds hW)).1 ?_
      refine ContinuousOn.continuousWithinAt ?_ ⟨hy₀, hW⟩
      let f : FamilyVector n l → FamilyVector n l × PointVector :=
        fun y => (stratumPart k i y, κ j β y)
      have hind : Continuous ((stratumCoords k ((i : ℕ) + 1)).indicator :
          (ℕ → ℝ) → ℕ → ℝ) := continuous_pi fun c => by
        by_cases hc : c ∈ stratumCoords k ((i : ℕ) + 1)
        · simpa [indicator, hc] using continuous_apply c
        · simpa [indicator, hc] using continuous_const
      have hbb : Continuous (stratumPart (n := n) (l := l) k i) :=
        ((hind.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk
        ((hind.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
      have hκc : ContinuousOn (κ j β) (V ∩ {y | y.1.1 r < W}) :=
        (h.continuousOn j β).mono fun y hy => by
          obtain ⟨q, hq, ha, hy', -⟩ := hband y hy.1 hy.2
          exact ⟨(q, _, _), ⟨hq, ⟨ha, hy.2⟩, mem_univ _⟩, hy'.symm⟩
      have hf : ∀ y ∈ V ∩ {y | y.1.1 r < W}, f y ∈ wallSource p i j β ∧
          reVector i W p κ jk β y =
            setCoord r (y.1.1 r) (y.2.1 r) (wallImage p i j β (f y)) := fun y hy => by
        obtain ⟨q, hq, -, hy', hm, hM⟩ := hband y hy.1 hy.2
        have e : stratumPart k i y = q.1 := by rw [hy', stratumPart_bandVector hq]
        simp only [f, e]
        exact ⟨hm, hM⟩
      have hwi : ContinuousOn (wallImage p i j β) (wallSource p i j β) :=
        ((continuous_fst.comp_continuousOn continuousOn_wallFun).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_fst)).continuousOn).prodMk
          ((continuous_snd.comp_continuousOn continuousOn_wallFun).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn)
      have hset : Continuous fun z : (ℝ × ℝ) × FamilyVector n l => setCoord r z.1.1 z.1.2 z.2 := by
        unfold setCoord
        fun_prop
      exact (hset.comp_continuousOn ((hrc.continuousOn.prodMk
        ((continuous_apply r).comp (continuous_fst.comp continuous_snd)).continuousOn).prodMk
        (hwi.comp (hbb.continuousOn.prodMk hκc) fun y hy => (hf y hy).1))).congr
        fun y hy => (hf y hy).2
    · refine (continuousWithinAt_inter
        ((isOpen_lt continuous_const hrc).mem_nhds (hW₁.trans_le hW))).1 ?_
      exact ContinuousOn.continuousWithinAt
        (continuousOn_id.congr fun y hy => hedge jk β y hy.1 (le_of_lt hy.2))
        ⟨hy₀, hW₁.trans_le hW⟩

/-- **The moved vectors keep the labels.** -/
theorem proj_eq (h : IsReidentification X i W w p κ) (hflat : IsFlat W p) {j : Fin (k + 1)}
    {β : Fin m} {z z' : X.toStructured.Graph j l} (hz : z ∈ p.strata j β)
    (hz' : z' ∈ p.strata j β) (he : z'.1 = reVector i W p κ j β z.1) :
    z'.2.proj = z.2.proj := by
  rcases lt_or_ge (i : ℕ) j with hj | hj
  · rw [reVector_of_lt hj] at he
    exact Extend.proj_eq (p.2.1 j) β hz' hz (congrArg Prod.fst he)
  rcases le_or_gt W (z.1.1.1 (radialCoord k i)) with hW | hW
  · rw [reVector_of_le hW] at he
    exact Extend.proj_eq (p.2.1 j) β hz' hz (congrArg Prod.fst he)
  set j' : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  set a := z.1.1.1 (radialCoord k i)
  set b := z.1.2.1 (radialCoord k i)
  obtain ⟨q, hq, ha, hy'⟩ := exists_eq_bandVector (j := j') hflat ⟨z, hz, rfl⟩ hW
  change z.1 = bandVector p i j' β q a b at hy'
  have hm := h.mem j' β q hq a b ha hW
  have e : z'.1 = bandVector p i j' β (q.1, κ j' β (bandVector p i j' β q a b)) a b := by
    rw [he, hy']
    exact reVector_bandVector (j := j') hq hW b
  obtain ⟨zS', hS', hS1', hl'⟩ :=
    (mem_strata_bandVector_iff (v := z'.2) hflat hm ha hW).1 (by rw [← e]; exact hz')
  obtain ⟨zS, hS, hS1, hl⟩ :=
    (mem_strata_bandVector_iff (v := z.2) hflat hq ha hW).1 (by rw [← hy']; exact hz)
  obtain rfl : zS' = zS := eq_of_fst_eq (p.2.1 i.succ) β hS' hS (hS1'.trans hS1.symm)
  exact h.label j' β q hq a b ha hW _ hl' _ hl rfl rfl rfl ⟨zS', hS', hS1', rfl⟩

end IsReidentification

end CobordismSingularities.Extend
