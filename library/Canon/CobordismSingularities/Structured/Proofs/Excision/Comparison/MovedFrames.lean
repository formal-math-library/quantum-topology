import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedPoints

/-!
# The points and frames of moved structured configurations

At a point of a moved member the value is that of the foot, moved at the folded foot, and the
folded point is the moved folded foot.  Hence the point has the stand-in of its codimension, uses
only the coordinates of its stratum, keeps its value when the stand-in and the signs change, and
in the orthant the moved vectors of a representative are an independent family of tangent
vectors.

## Main results

* `IsConfigMove.standIn_movedMember`, `IsConfigMove.invariant_movedMember`,
  `IsConfigMove.support_movedMember`, `IsConfigMove.frame_movedMember`: the clauses of
  configurations on points and frames.
-/

open Set Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart liftVector IsStandIn fold)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

variable {Q : Type} [TopologicalSpace Q] {v : Q → ConfigMember X m K}
  {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}
  {q : Q} {β : Fin m} {e : Ambient n}

namespace IsConfigMove

variable (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h

/-- The folded foot of a point is a folded point of the member. -/
theorem foot_mem_memberStrata (he : e ∈ (b q).part β) {u : ConfigValue X}
    (hu : (v q).value (foot e q) = some u) :
    ((foldedCoord (foot e q).1 u, (foot e q).2), u) ∈ memberStrata (v q) β :=
  ⟨_, h.foot_mem β q e he, u, hu, rfl⟩

include hv

/-- A representative of the value at a point is a moved representative of that at the foot. -/
theorem exists_moveRep (he : e ∈ (b q).part β) {j : Fin (k + 1)} {r' : StratumRep X j}
    (hu' : (movedMember v b foot ψ D q).value e = some (mkValue j r')) :
    ∃ r, (v q).value (foot e q) = some (mkValue j r) ∧ moveRep k (ψ q) (D q)
      (foldedCoord (foot e q).1 (mkValue j r), (foot e q).2) r = r' := by
  obtain ⟨u, hu, -, hu''⟩ := h.eq_moveValue hv he hu'
  obtain ⟨r, rfl, hr⟩ := exists_moveValue_eq hu''.symm
  exact ⟨r, hu, hr⟩

/-- A point has the stand-in of its codimension. -/
theorem standIn_movedMember (he : e ∈ (b q).part β) {u' : ConfigValue X}
    (hu' : (movedMember v b foot ψ D q).value e = some u') : IsStandIn n (codim u') e.1 := by
  obtain ⟨u, hu, -, rfl⟩ := h.eq_moveValue hv he hu'
  exact (h.foot_spec β q e he u hu).1

/-- A stratum uses only its coordinates. -/
theorem support_movedMember (he : e ∈ (b q).part β) {u' : ConfigValue X}
    (hu' : (movedMember v b foot ψ D q).value e = some u') {p : ℕ}
    (hp : p ∉ stratumCoords k (codim u')) : coordPart n e.1 p = 0 := by
  obtain ⟨u, hu, -, rfl⟩ := h.eq_moveValue hv he hu'
  change p ∉ stratumCoords k (codim u) at hp
  have h0 := (h.support β q _ (h.foot_mem_memberStrata he hu) p hp).1
  rw [← (h.foot_spec β q e he u hu).2] at h0
  simp only [foldedCoord, fold] at h0
  split at h0
  exacts [abs_eq_zero.1 h0, h0]

/-- Points with one folded point and stand-ins of one codimension have feet with one folded point
and one value. -/
theorem foot_eq {e' : Ambient n} (he : e ∈ (b q).part β) (he' : e' ∈ (b q).part β)
    {u u' : ConfigValue X} (hu : (v q).value (foot e q) = some u)
    (hu' : (v q).value (foot e' q) = some u') (ht : e'.1 0 = e.1 0)
    (hcoord : foldedCoord e'.1 u = foldedCoord e.1 u) (htime : e'.2 = e.2) :
    u' = u ∧ (foldedCoord (foot e' q).1 u', (foot e' q).2) =
      (foldedCoord (foot e q).1 u, (foot e q).2) := by
  obtain ⟨hs, heq⟩ := h.foot_spec β q e he u hu
  obtain ⟨hs', heq'⟩ := h.foot_spec β q e' he' u' hu'
  have hc : codim u' = codim u := by exact_mod_cast hs'.tag.symm.trans (ht.trans hs.tag)
  have hfold : ∀ y, foldedCoord y u' = foldedCoord y u := fun y ↦ by simp only [foldedCoord, hc]
  have hψ : ψ q (codim u') (foldedCoord (foot e' q).1 u', (foot e' q).2) =
      ψ q (codim u) (foldedCoord (foot e q).1 u, (foot e q).2) := by
    rw [← heq, ← heq', hfold, hcoord, htime]
  have hx := h.inj β q _ (h.foot_mem_memberStrata he' hu') _ (h.foot_mem_memberStrata he hu) hc hψ
  refine ⟨?_, hx⟩
  have hs₁ := (hv.member q).standIn β _ (h.foot_mem β q e' he') u' hu'
  rw [hc] at hs₁
  have hx₁ : foldedCoord (foot e' q).1 u = foldedCoord (foot e q).1 u := by
    rw [← hfold]
    exact congrArg Prod.fst hx
  obtain ⟨-, hval⟩ := (hv.member q).invariant β _ (h.foot_mem β q e he) u hu _ hs₁ hx₁
  rw [show (foot e q).2 = (foot e' q).2 from (congrArg Prod.snd hx).symm, Prod.mk.eta, hu'] at hval
  exact Option.some_injective _ hval

/-- The stand-in and the signs of the radial coordinates change nothing. -/
theorem invariant_movedMember (he : e ∈ (b q).part β) {u' : ConfigValue X}
    (hu' : (movedMember v b foot ψ D q).value e = some u') {y : ℕ → ℝ}
    (hy : IsStandIn n (codim u') y) (hfold : foldedCoord y u' = foldedCoord e.1 u') :
    (y, e.2) ∈ (b q).part β ∧ (movedMember v b foot ψ D q).value (y, e.2) = some u' := by
  obtain ⟨u, hu, -, rfl⟩ := h.eq_moveValue hv he hu'
  obtain ⟨hs, heq⟩ := h.foot_spec β q e he u hu
  change IsStandIn n (codim u) y at hy
  change foldedCoord y u = foldedCoord e.1 u at hfold
  have hmem : (y, e.2) ∈ (b q).part β := by
    have hm := h.mem_part β q _ (h.foot_mem_memberStrata he hu) y hy (by
      rw [← heq]
      exact hfold)
    rwa [← heq] at hm
  obtain ⟨u₁, hu₁, -, hval⟩ := h.exists_value hv hmem
  obtain ⟨rfl, hx⟩ := h.foot_eq hv he hmem hu hu₁ (hy.tag.trans hs.tag.symm) hfold rfl
  exact ⟨hmem, by rw [hval, hx]⟩

/-- In the orthant the moved vectors of a representative are independent and tangent, vanish
from the dimension of the stratum on, and the stratum `0` has no walls. -/
theorem frame_movedMember (hk : k ≤ n) (he : e ∈ (b q).part β) {j : Fin (k + 1)}
    {r' : StratumRep X j} (hu' : (movedMember v b foot ψ D q).value e = some (mkValue j r'))
    (hpos : ∀ p < k - (j : ℕ), 0 ≤ coordPart n e.1 p) :
    LinearIndependent ℝ (fun d : Fin (n - j) ↦ r'.vec (d.castLE (Nat.sub_le _ _))) ∧
      (∀ d : Fin n, liftVector (r'.vec d) ∈ Submodule.span ℝ (tangentConeAt ℝ (b q).union e) ∧
        (n - (j : ℕ) ≤ d → r'.vec d = 0)) ∧
      ((j : ℕ) = 0 → r'.walls = fun _ ↦ ∅) := by
  obtain ⟨r, hu, rfl⟩ := h.exists_moveRep hv he hu'
  obtain ⟨-, hvec, hwalls⟩ := hv.frame_memberStrata hk (h.foot_mem_memberStrata he hu)
  refine ⟨h.linearIndependent β q _ (h.foot_mem_memberStrata he hu) j r rfl,
    fun d ↦ ⟨h.tangent β q e he j r hu hpos d, fun hd ↦ ?_⟩, fun hj ↦ ?_⟩
  · show D q j _ (r.vec d) = 0
    rw [(hvec d).2 hd, map_zero]
  · funext i
    simp [moveRep, moveWalls, hwalls hj]

end IsConfigMove

end CobordismSingularities.Structured.Excision
