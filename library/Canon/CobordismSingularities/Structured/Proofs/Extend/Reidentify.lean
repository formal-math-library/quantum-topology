import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Smooth
import Canon.CobordismSingularities.Structured.Proofs.Extend.Straight

/-!
# Bordisms with new identifications in the band of a wall

New vectors of the link in the band of a wall give new values to the strata there and new
identifications to this wall and to the deeper ones; no point moves.  This is again a flat bordism,
with straight walls below: it is the old one pulled back along the automorphisms of the vectors
that send the new vectors to the old.

## Main results

* `CobordismSingularities.Extend.exists_reidentify`: the new bordism.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {W w : ℝ} {β : Fin m} {i : Fin k}
  {κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector}

namespace IsReidentification

/-- The new strata are the old ones read after the automorphisms. -/
theorem mem_reStrata_iff (h : IsReidentification X i W w p κ) (hkn : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p) (j : Fin (k + 1))
    (z : X.toStructured.Graph j l) :
    z ∈ reStrata X i W p κ j β ↔
      z.1 ∈ Prod.fst '' p.strata j β ∧ (reVector i W p κ j β z.1, z.2) ∈ p.strata j β := by
  rcases lt_or_ge (i : ℕ) j with hj | hj
  · rw [reStrata, dif_neg hj.not_ge, reVector_of_lt hj]
    exact ⟨fun hz => ⟨⟨z, hz, rfl⟩, hz⟩, fun hz => hz.2⟩
  rw [reStrata, dif_pos hj, mem_ofPred_eq]
  rcases le_or_gt W (z.1.1.1 (radialCoord k i)) with hW | hW
  · rw [reVector_of_le hW]
    exact ⟨fun hz => ⟨⟨z, hz.1 hW, rfl⟩, hz.1 hW⟩,
      fun hz => ⟨fun _ => hz.2, fun hlt => absurd hlt hW.not_gt⟩⟩
  set J : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  set r := radialCoord k (i : ℕ)
  constructor
  · intro hz
    obtain ⟨ha, zS, hS, t1, t2, ⟨e, he⟩, hlink⟩ := hz.2 hW
    obtain ⟨hq, hfun⟩ : (zS.1, e) ∈ wallSource p i J β ∧
        wallFun p i J β (zS.1, e) = (update z.1.1.1 r 0, update z.1.2.1 r 0) :=
      mem_walls_iff.1 he
    have hze : z.1 = bandVector p i J β (zS.1, e) (z.1.1.1 r) (z.1.2.1 r) := by
      simp only [bandVector, setCoord, wallImage, hfun, t1, t2]
      simp [r]
    have hm := h.mem J β _ hq _ (z.1.2.1 r) ha hW
    have hM := reVector_bandVector (κ := κ) (j := J) hq hW (z.1.2.1 r)
    rw [← hze] at hm hM
    refine ⟨hze ▸ bandVector_mem hflat (isRegularLink_toStructured hkn hX i J) hq ha hW _, ?_⟩
    refine (congrArg (fun y => (y, z.2) ∈ p.strata j β) hM).mpr ?_
    exact (mem_strata_bandVector_iff (j := J) hflat hm ha hW).2 ⟨zS, hS, rfl, hlink⟩
  · rintro ⟨hzV, hzM⟩
    refine ⟨fun hle => absurd hW hle.not_gt, fun _ => ?_⟩
    obtain ⟨q, hq, ha, hze⟩ := exists_eq_bandVector (i := i) (j := J) hflat hzV hW
    have hm := h.mem J β q hq _ (z.1.2.1 r) ha hW
    have hM := reVector_bandVector (κ := κ) (j := J) hq hW (z.1.2.1 r)
    rw [← hze] at hm hM
    obtain ⟨zS, hS, hS1, hlink⟩ := (mem_strata_bandVector_iff (j := J) hflat hm ha hW).1
      ((congrArg (fun y => (y, z.2) ∈ p.strata j β) hM).mp hzM)
    obtain ⟨-, -, h3, h4⟩ := wallFun_proj hq
    refine ⟨ha, zS, hS, ?_, ?_, ⟨q.2, ?_⟩, hlink⟩
    · rw [hS1]
      exact (congrArg (fun y : FamilyVector n l => y.1.2) hze).symm
    · rw [hS1]
      exact (congrArg (fun y : FamilyVector n l => y.2.2) hze).symm
    · rw [hS1]
      refine mem_walls_iff.2 ⟨hq, Prod.ext ?_ ?_⟩
      · rw [congrArg (fun y : FamilyVector n l => y.1.1) hze]
        show _ = update (update (wallFun p i J β q).1 r _) r (0 : ℝ)
        rw [update_idem, ← h3, update_eq_self]
      · rw [congrArg (fun y : FamilyVector n l => y.2.1) hze]
        show _ = update (update (wallFun p i J β q).2 r _) r (0 : ℝ)
        rw [update_idem, ← h4, update_eq_self]

/-- The new identifications give the old points over the new vectors. -/
theorem mem_reWalls_iff (h : IsReidentification X i W w p κ) (hkn : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p) (hs : IsStraightBelow X i p) (I : Fin k)
    (J : Fin ((I : ℕ) + 1)) (u : WallGraph n l) :
    u ∈ reWalls X i W p κ I J β ↔
      ∃ q ∈ wallSource p I J β, ∃ q' ∈ wallSource p I J β,
        reVector i W p κ (J.castLE (Nat.succ_le_succ I.isLt.le)) β (wallImage p I J β q) =
            wallImage p I J β q' ∧
          u = ((q.1, q'.2), wallFun p I J β q) := by
  have hB := h.isBandAut hkn hX hflat
  rcases lt_or_ge I i with hI | hI
  · rw [reWalls, if_pos hI]
    have hdom : X.toStructured.wallDomain I J (reStrata X i W p κ I.succ β) =
        wallSource p I J β := by
      ext v
      constructor
      · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
        obtain ⟨h1, h2⟩ := (h.mem_reStrata_iff hkn hX hflat _ zS).1 hS
        exact (h.reVector_mem_wallSource_iff hflat hB.aut h1).1 ⟨_, h2, zE, hE, hx, rfl⟩
      · intro hv
        obtain ⟨zS, hS, e1, -⟩ := mem_wallSource_iff.1 hv
        obtain ⟨zS', hS', zE, hE, hx, he⟩ :=
          (h.reVector_mem_wallSource_iff hflat hB.aut ⟨zS, hS, e1⟩).2 hv
        obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
        refine ⟨(v.1, zS'.2), (h.mem_reStrata_iff hkn hX hflat _ _).2 ⟨⟨zS, hS, e1⟩, ?_⟩, zE, hE,
          hx, Prod.ext rfl he2⟩
        rw [show reVector i W p κ I.succ β v.1 = zS'.1 from he1]
        exact hS'
    have hwalls : X.productWalls (reStrata X i W p κ) I J β = p.walls I J β := by
      rw [hs I J β hI]
      unfold SingularityShape.productWalls
      rw [hdom]
    have hkeep : ∀ {q}, q ∈ wallSource p I J β → ∃ q' ∈ wallSource p I J β,
        reVector i W p κ (J.castLE (Nat.succ_le_succ I.isLt.le)) β (wallImage p I J β q) =
          wallImage p I J β q' ∧ q'.2 = q.2 := fun {q} hq => by
      obtain ⟨h1, h2⟩ := h.reVector_bandVector_of_lt hkn hX hflat hB.aut hI J hq le_rfl h.pos 0
      rw [bandVector_zero hq, bandVector_zero h1] at h2
      exact ⟨_, h1, h2, rfl⟩
    rw [hwalls]
    constructor
    · intro hu
      obtain ⟨hq, hfun⟩ := mem_walls_iff.1 hu
      obtain ⟨q', hq', him, he⟩ := hkeep hq
      exact ⟨u.1, hq, q', hq', him, by rw [he, hfun]⟩
    · rintro ⟨q, hq, q', hq', him, rfl⟩
      obtain ⟨q'', hq'', him', he⟩ := hkeep hq
      rw [injOn_wallImage hq' hq'' (him.symm.trans him'), he]
      exact mem_walls_iff.2 ⟨hq, rfl⟩
  rw [reWalls, if_neg hI.not_gt]
  by_cases hJ : (J : ℕ) ≤ i
  swap
  · rw [dif_neg hJ]
    have hid : ∀ y, reVector i W p κ (J.castLE (Nat.succ_le_succ I.isLt.le)) β y = y :=
      fun y => reVector_of_lt (lt_of_not_ge hJ) y
    constructor
    · intro hu
      obtain ⟨hq, hfun⟩ := mem_walls_iff.1 hu
      exact ⟨u.1, hq, u.1, hq, hid _, by rw [hfun]⟩
    · rintro ⟨q, hq, q', hq', him, rfl⟩
      rw [← injOn_wallImage hq hq' ((hid _).symm.trans him)]
      exact mem_walls_iff.2 ⟨hq, rfl⟩
  rw [dif_pos hJ, mem_ofPred_eq]
  obtain ⟨j, rfl⟩ : ∃ j : Fin ((i : ℕ) + 1), J = j.castLE (Nat.succ_le_succ hI) :=
    ⟨⟨J, Nat.lt_succ_of_le hJ⟩, rfl⟩
  constructor
  · rintro ⟨e, he, hnew⟩
    obtain ⟨hq, hfun⟩ := mem_walls_iff.1 he
    obtain ⟨q', hq', -, hq2, hband⟩ := h.exists_reVector_bandVector hkn hX hflat hI j hq
    have him := hband 0 0 le_rfl h.pos
    rw [bandVector_zero hq, bandVector_zero hq'] at him
    refine ⟨_, hq, q', hq', him, Prod.ext (Prod.ext rfl ?_) hfun.symm⟩
    rw [hnew, hq2]
    simp only [wallImage, hfun]
    rfl
  · rintro ⟨q, hq, q', hq', him, rfl⟩
    obtain ⟨q'', hq'', -, hq2, hband⟩ := h.exists_reVector_bandVector hkn hX hflat hI j hq
    have him' := hband 0 0 le_rfl h.pos
    rw [bandVector_zero hq, bandVector_zero hq''] at him'
    obtain rfl : q' = q'' := injOn_wallImage hq' hq'' (him.symm.trans him')
    exact ⟨q.2, mem_walls_iff.2 ⟨hq, rfl⟩, hq2⟩

/-- The new values and identifications are the old ones pulled back. -/
theorem isPulledBack (h : IsReidentification X i W w p κ) (hkn : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p) (hs : IsStraightBelow X i p) :
    IsPulledBack p (reVector i W p κ) (reStrata X i W p κ) (reWalls X i W p κ) := by
  have hB := h.isBandAut hkn hX hflat
  refine ⟨fun j β z => h.mem_reStrata_iff hkn hX hflat j z, fun I J β u => ?_⟩
  have hP : IsPulledBack p (reVector i W p κ)
      (fun j β => {z | z.1 ∈ Prod.fst '' p.strata j β ∧
        (reVector i W p κ j β z.1, z.2) ∈ p.strata j β})
      (fun I J β => {u | u.1.1 ∈ Prod.fst '' p.strata I.succ β ∧
        wallEntryVector u ∈ wallVectors p I J β ∧
        ((reVector i W p κ I.succ β u.1.1, u.1.2),
          ((reVector i W p κ (J.castLE (Nat.succ_le_succ I.isLt.le)) β (wallEntryVector u)).1.1,
            (reVector i W p κ (J.castLE (Nat.succ_le_succ I.isLt.le)) β
              (wallEntryVector u)).2.1)) ∈ p.walls I J β}) :=
    ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  have hreg := isRegularLink_toStructured hkn hX I J
  rw [h.mem_reWalls_iff hkn hX hflat hs I J u]
  constructor
  · rintro ⟨q, hq, q', hq', him, rfl⟩
    exact (mem_pullWall hB h.pos hreg hP hq hq' him).2
  · intro hu
    obtain ⟨q, hq, h1, h2, -, hsrc, hband⟩ := exists_of_mem_pullWall hB h.pos hreg hP hu
    have him := hband 0 0 le_rfl h.pos
    rw [bandVector_zero hq, bandVector_zero hsrc] at him
    exact ⟨q, hq, _, hsrc, him, by rw [h1, ← h2]⟩

end IsReidentification

/-- **New identifications in the band of a wall.** The new values and identifications form a flat
bordism with straight walls below, with the intervals and the points of the old one. -/
theorem exists_reidentify (hkn : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p)
    (hs : IsStraightBelow X i p) (h : IsReidentification X i W w p κ) :
    ∃ q : X.toStructured.Tuple m K l,
      q.1 = (p.intervals, reStrata X i W p κ, reWalls X i W p κ) ∧ IsFlat w q ∧
        IsStraightBelow X i q := by
  have hP := h.isPulledBack hkn hX hflat hs
  obtain ⟨q, hq, hqflat⟩ := exists_pullTuple hflat (h.isBandAut hkn hX hflat) h.pos h.le
    (fun I J => isRegularLink_toStructured hkn hX I J) hP fun I J β q₁ hq₁ =>
      h.exists_smooth_pullback hkn hX hflat I J β ((mem_wallDomain_pullback_iff hP).1 hq₁).1
        ((mem_wallDomain_pullback_iff hP).1 hq₁).2
  refine ⟨q, hq, hqflat, fun I J β hI => ?_⟩
  obtain ⟨⟨iv, G, Wl⟩, hT⟩ := q
  obtain ⟨-, rfl, rfl⟩ : iv = p.intervals ∧ G = reStrata X i W p κ ∧ Wl = reWalls X i W p κ := by
    simpa using hq
  exact if_pos hI

end CobordismSingularities.Extend
