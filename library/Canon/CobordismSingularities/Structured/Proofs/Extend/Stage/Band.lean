import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Band
import Canon.CobordismSingularities.Structured.OfFramedShape

/-!
# The walls deeper than a band

In a flat bordism over discrete labels a point of a deeper wall with small radial coordinate of
codimension `i + 1` lies in the band of that wall, and its link vector there is the part at that
link of the deeper one, since the walls inside the links are products.

## Main results

* `CobordismSingularities.Extend.exists_band_of_wall`: the deeper walls in a band.
-/

open Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {i i' : Fin k} {β : Fin m} {W : ℝ}

/-- A point of a link with a vector, moved among the coordinates of a deeper stratum, is read back
at its coordinates. -/
theorem linkProj_cornerPoint {i i' : ℕ} (hi : i < i') (a b : ℝ) {eS e : PointVector}
    (hS : ∀ r ∉ stratumCoords i' (i + 1), eS.1 r = 0 ∧ eS.2 r = 0) :
    linkProj i' i (cornerPoint i' i a b eS e).1 = e.1 ∧
      linkProj i' i (cornerPoint i' i a b eS e).2 = e.2 := by
  constructor <;>
  · funext c
    obtain ⟨h1, h2⟩ := (mem_range_linkCoord hi).1 ⟨c, rfl⟩
    show Pi.single (M := fun _ => ℝ) (radialCoord i' i) _ (linkCoord i' i c) +
      (linkEmb i' i _ (linkCoord i' i c) + _) = _
    rw [Pi.single_eq_of_ne h2, linkEmb_apply_linkCoord hi.le]
    simp [(hS _ h1).1, (hS _ h1).2]

/-- **The deeper walls in a band.** -/
theorem exists_band_of_wall (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p)
    (hW : 0 < W) (hi : i < i') {j : Fin ((i : ℕ) + 1)} {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i' (j.castLE (Nat.succ_le_succ hi.le)) β)
    (hlt : (wallFun p i' (j.castLE (Nat.succ_le_succ hi.le)) β q).1 (radialCoord k i) < W) :
    ∃ qi ∈ wallSource p i j β, ∃ a b : ℝ, 0 ≤ a ∧ a < W ∧
      wallImage p i' (j.castLE (Nat.succ_le_succ hi.le)) β q = bandVector p i j β qi a b ∧
      linkProj i' i q.2.1 = qi.2.1 ∧ linkProj i' i q.2.2 = qi.2.2 := by
  have hi' : (i : ℕ) < i' := hi
  have hreg := fun i j => isRegularLink_toStructured hk hX i j
  obtain ⟨z, hz, hz1⟩ : wallImage p i' (j.castLE (Nat.succ_le_succ hi.le)) β q ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    rw [← bandVector_zero hq]
    exact bandVector_mem hflat (hreg _ _) hq le_rfl hW 0
  obtain ⟨qi, hqi, ha, hband⟩ := exists_eq_bandVector hflat ⟨z, hz, hz1⟩ hlt
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hqi
  have hr : qi.1.1.1 (radialCoord k i') = 0 ∧ qi.1.2.1 (radialCoord k i') = 0 := by
    have hne : radialCoord k i' ≠ radialCoord k i := by
      have := i'.isLt
      unfold radialCoord
      omega
    have h := bandVector_apply_of_mem hqi
      ((wallImage p i' (j.castLE (Nat.succ_le_succ hi.le)) β q).1.1 (radialCoord k i))
      ((wallImage p i' (j.castLE (Nat.succ_le_succ hi.le)) β q).2.1 (radialCoord k i))
      (radialCoord_mem_stratumCoords hi' i'.isLt) hne
    rw [← hband] at h
    obtain ⟨-, -, h3, h4⟩ := wallFun_proj hq
    exact ⟨h.1.symm.trans h3, h.2.symm.trans h4⟩
  let i₀ : Fin (i' : ℕ) := ⟨i, hi'⟩
  obtain ⟨zS', hS', eS, hlink, hsrc, himg⟩ :=
    exists_mem_link_of_mem_strata (i := i') (j := i₀.succ) (z := zS) hS
      (hzS ▸ hr.1) (hzS ▸ hr.2)
  have hb0 : bandVector p i' i₀.succ β (zS'.1, eS) 0 0 = qi.1 := by
    rw [bandVector_zero hsrc, himg, hzS]
  have he : (bandVector p i' i₀.succ β (zS'.1, eS) 0 0, qi.2) ∈ wallSource p i j β :=
    hb0.symm ▸ hqi
  obtain ⟨p', ⟨zS'', hS'', hz'', hw⟩, hcorner⟩ :=
    exists_bandVector_corner (i := i') (i' := i₀) (j' := j) hflat hsrc le_rfl hW he
      (exists_linkWall_of_isLinkFibre (i' := i₀) (j := j)
        fun α => X.isLinkFibre_toStructured hX i' α)
  obtain ⟨-, -, -, -, -, -, hp'⟩ := hw
  set a := (wallImage p i' (j.castLE (Nat.succ_le_succ hi.le)) β q).1.1 (radialCoord k i)
  set b := (wallImage p i' (j.castLE (Nat.succ_le_succ hi.le)) β q).2.1 (radialCoord k i)
  obtain ⟨hmem, hvec⟩ := hcorner a b ha hlt
  have hq2 : q.2 = cornerPoint i' i a b eS qi.2 := by
    have h := injOn_wallImage hmem hq ?_
    · rw [← h, show p' = productPoint (i' : ℕ) i eS qi.2 from hp']
      rfl
    rw [← bandVector_zero hmem, ← hvec, show
      (bandVector p i' i₀.succ β (zS'.1, eS) 0 0, qi.2) = qi from Prod.ext hb0 rfl]
    exact hband.symm
  refine ⟨qi, hqi, a, b, ha, hlt, hband, ?_⟩
  rw [hq2]
  exact linkProj_cornerPoint hi' a b fun r hr => eq_zero_of_mem_link hX hlink hr

end CobordismSingularities.Extend
