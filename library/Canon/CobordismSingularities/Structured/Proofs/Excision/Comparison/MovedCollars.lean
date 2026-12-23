import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedWallPoints
import Canon.CobordismSingularities.Structured.Proofs.Excision.ProductValues

/-!
# Moved members have exact collars

Within a width of the bands the moves are products with the radial line over the moved point of
the deeper stratum.  So they carry the product of a point with the cone on its link to the
product of the moved point, with the walls composed with the moves, and conversely.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigMove.hasCollars`: moved members have
  collars.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart timeBox)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K} {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}
  {q : Q} {β : Fin m}

namespace IsConfigMove

variable (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h hv

omit h in
/-- The radial coordinate of the point over the offset of a wall is `0`. -/
theorem offset_radial (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {j : ℕ} {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ r.walls j) : (pt + x.1) (radialCoord k i) = 0 := by
  have hpt : pt (radialCoord k i) = 0 :=
    ((hv.walls_memberStrata hk hz).1.support j _ hw _
      fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp).1
  rw [Pi.add_apply, hpt, zero_add,
    hv.memberStrata_support hz (CobordismSingularities.Excision.radialCoord_notMem i)]

/-- **Moved points of cones.** Within the width of the bands the point of the cone at height `a`
moves to the one at the same height over the moved point. -/
theorem move_conePoint (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {ε : ℝ}
    (hε : HasMoveWidth v ψ D q x.2 ε) {j : Fin ((i : ℕ) + 1)} {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ r.walls j) {a : ℝ} (ha : 0 ≤ a) (haε : a < ε) :
    ψ q j (pt + (Pi.single (radialCoord k i) a + x.1), x.2) =
      ((ψ q j (pt + x.1, x.2)).1 - (ψ q ((i : ℕ) + 1) x).1 +
          (Pi.single (radialCoord k i) a + (ψ q ((i : ℕ) + 1) x).1),
        (ψ q ((i : ℕ) + 1) x).2) := by
  obtain ⟨rL, r', -, -, -, hy⟩ := hv.exists_wallPoint hk hz hw
  have hp := (hε.band β i _ hy rfl (show (j : ℕ) ≤ i from Nat.lt_succ_iff.1 j.isLt)).2
    (offset_radial hv hk hz hw)
  change IsProductMove i (ψ q) (D q) ε j (pt + x.1, x.2) at hp
  have hadd := hp.move_add a ha haε
  change ψ q j (Pi.single (radialCoord k i) a + (pt + x.1), x.2) = _ at hadd
  rw [add_left_comm, hadd]
  exact Prod.ext (by abel_nf) (h.move_wallPoint hv hk hz hw).2.1

/-- The strata of a moved member are in the orthant of the radial coordinate of a wall. -/
theorem move_radial_wallPoint (hk : k ≤ n) {i : Fin k} {x : Ambient n}
    {r : StratumRep X i.succ} (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β)
    {j : Fin ((i : ℕ) + 1)} {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ r.walls j) (a : ℝ) :
    ((ψ q j (pt + x.1, x.2)).1 - (ψ q ((i : ℕ) + 1) x).1 +
      (Pi.single (radialCoord k i) a + (ψ q ((i : ℕ) + 1) x).1) : ℕ → ℝ) (radialCoord k i) =
        a := by
  have hr : (ψ q ((i : ℕ) + 1) x).1 (radialCoord k i) = 0 :=
    (h.support β q _ hz _ (CobordismSingularities.Excision.radialCoord_notMem i)).1
  obtain ⟨⟨ε, -, hp⟩, -, -⟩ := h.move_wallPoint hv hk hz hw
  simp [hp.radial, hr]

/-- **Moved members have exact collars.** -/
theorem hasCollars (hX : IsLinkData X) (hk : k ≤ n) : HasCollars (movedMember v b foot ψ D) := by
  intro β i q₀ hq₀
  obtain ⟨O, T, hO, hqO, hT, hTbox, htime⟩ := h.time q₀ hq₀
  obtain ⟨ε, hε, hwidth⟩ := h.exists_moveWidth_of_isCompact hv hT hTbox
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hO.mem_nhds hqO] with q' hq' z ht hi hlt
  constructor
  · intro hz
    obtain ⟨⟨x, u⟩, hx, rfl⟩ := (h.mem_memberStrata_iff hv hk).1 hz
    dsimp only at ht hlt
    change codim u ≤ i at hi
    have hW : HasMoveWidth v ψ D q'.2 x.2 ε :=
      hwidth (x.2, q'.2) (htime β q'.2 _ hx (by rw [ht]; exact hq'))
    have hxlt : x.1 (radialCoord k i) < ε := not_le.1 fun hle ↦
      absurd ((hW.band β i _ hx rfl hi).1 ε le_rfl hle) (not_le.2 hlt)
    obtain ⟨⟨xS, uS⟩, hS, r, hr, a, ha, j, e, rL, hrL, pt, r', hover, h₁, h₂⟩ :=
      (hW.collar β i (x, u) rfl hi hxlt).1 hx
    obtain rfl : uS = mkValue i.succ r := hr
    obtain rfl : u = mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r' := h₂
    obtain rfl : x = (pt + (Pi.single (radialCoord k i) a + xS.1), xS.2) := h₁
    have haε : a < ε := by
      have h0 := offset_radial hv hk hS hover.offset
      rw [Pi.add_apply] at h0
      simp only [Pi.add_apply, Pi.single_eq_same] at hxlt
      linarith
    refine ⟨_, (h.mem_memberStrata_iff hv hk).2 ⟨_, hS, rfl⟩, moveRep k (ψ q'.2) (D q'.2) xS r,
      rfl, a, ha, j, e, rL, hrL, _, _, h.isOver_moveRep hv hX hk hS hW hover hrL ha haε, ?_, rfl⟩
    exact h.move_conePoint hv hk hS hW hover.offset ha haε
  · rintro ⟨zS, hS, r₁, hr₁, a, ha, j, e', rL, hrL, pt₁, r', hover₁, h₁, h₂⟩
    obtain ⟨⟨xS, uS⟩, hS₀, rfl⟩ := (h.mem_memberStrata_iff hv hk).1 hS
    obtain ⟨r, rfl, rfl⟩ := exists_moveValue_eq hr₁
    obtain ⟨⟨⟨e, U⟩, ⟨pt, V⟩⟩, hw, he⟩ := hover₁.offset
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, -⟩, rfl, -⟩ := he
    change z.1 = ((ψ q'.2 j (pt + xS.1, xS.2)).1 - (ψ q'.2 ((i : ℕ) + 1) xS).1 +
      (Pi.single (radialCoord k i) a + (ψ q'.2 ((i : ℕ) + 1) xS).1),
      (ψ q'.2 ((i : ℕ) + 1) xS).2) at h₁
    have hW : HasMoveWidth v ψ D q'.2 xS.2 ε := by
      refine hwidth (xS.2, q'.2) (htime β q'.2 _ hS₀ ?_)
      show ((ψ q'.2 ((i : ℕ) + 1) xS).2, q'.2) ∈ O
      rwa [show (ψ q'.2 ((i : ℕ) + 1) xS).2 = q'.1 from (congrArg Prod.snd h₁).symm.trans ht]
    have haε : a < ε := by
      rw [h₁] at hlt
      exact (h.move_radial_wallPoint hv hk hS₀ hw a).symm.trans_lt hlt
    obtain ⟨hwalls, -⟩ := hv.walls_memberStrata hk hS₀
    have hoff : ((e, 0), (pt, 0)) ∈ r.walls j := by
      simpa using hwalls.smul_mem j e U pt V 0 hw
    obtain ⟨r₀, hover⟩ := hwalls.exists_isOver hrL hoff
    have hW₁ : IsWalls i ((moveRep k (ψ q'.2) (D q'.2) xS r).addRadial k) :=
      (h.isWalls_moveRep hv hX hk hS₀).congr rfl rfl
    obtain rfl := hW₁.isOver_unique hover₁ (h.isOver_moveRep hv hX hk hS₀ hW hover hrL ha haε)
    have hx : ((pt + (Pi.single (radialCoord k i) a + xS.1), xS.2),
        mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r₀) ∈ memberStrata (v q'.2) β := by
      refine (hW.collar β i ((pt + (Pi.single (radialCoord k i) a + xS.1), xS.2),
        mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r₀) rfl
        (show (j : ℕ) ≤ i from Nat.lt_succ_iff.1 j.isLt) ?_).2
        ⟨_, hS₀, r, rfl, a, ha, j, e, rL, hrL, pt, r₀, hover, rfl, rfl⟩
      have h0 := offset_radial hv hk hS₀ hw
      rw [Pi.add_apply] at h0
      show pt (radialCoord k i) +
        ((Pi.single (radialCoord k i) a + xS.1 : ℕ → ℝ)) (radialCoord k i) < ε
      rw [Pi.add_apply, Pi.single_eq_same]
      linarith
    refine (h.mem_memberStrata_iff hv hk).2 ⟨_, hx, Prod.ext ?_ h₂⟩
    exact h₁.trans (h.move_conePoint hv hk hS₀ hW hw ha haε).symm

end IsConfigMove

end CobordismSingularities.Structured.Excision
