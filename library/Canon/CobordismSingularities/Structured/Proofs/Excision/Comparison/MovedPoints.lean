import Canon.CobordismSingularities.Proofs.Excision.CollarBelow
import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedMembers
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMoved
import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeCollar
import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords

/-!
# The points of moves of strata

The folded points of a family of configurations lie over the box and each has one value, whose
vectors use the coordinates of its stratum.  A point of a link with its offset is a point of a
shallower stratum over the same time.  The collars and the bands of moves of the strata have one
width near each time and parameter, so over each compact set of the box; over the offset of a
wall a moved point lies over the moved point of the wall.

## Main definitions

* `CobordismSingularities.Structured.Excision.HasMoveWidth`: a width of collars and bands.

## Main results

* `IsConfigFamily.eq_of_mem_memberStrata`, `IsConfigFamily.vec_eq_zero`,
  `IsConfigFamily.exists_wallPoint`.
* `IsConfigMove.exists_moveWidth`, `IsConfigMove.exists_moveWidth_of_isCompact`.
* `IsConfigMove.move_wallPoint`: moved points of walls.
* `IsConfigMove.mem_memberStrata_iff`: the moved strata are the images of the strata.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart fold placeCoord liftVector IsStandIn timeBox
  coordPart_placeCoord isStandIn_placeCoord)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K} {q : Q} {β : Fin m} {z : Ambient n × ConfigValue X}

/-- Folded points are in the orthant. -/
theorem memberStrata_nonneg {μ : ConfigMember X m K} (hz : z ∈ memberStrata μ β) :
    ∀ p < k - codim z.2, 0 ≤ z.1.1 p := by
  obtain ⟨e, -, u, -, rfl⟩ := hz
  intro p hp
  show 0 ≤ fold (k - codim u) (coordPart n e.1) p
  rw [fold, if_pos hp]
  exact abs_nonneg _

namespace IsConfigFamily

variable (hv : IsConfigFamily v)
include hv

/-- Folded points use only the coordinates of their stratum. -/
theorem memberStrata_support (hz : z ∈ memberStrata (v q) β) {p : ℕ}
    (hp : p ∉ stratumCoords k (codim z.2)) : z.1.1 p = 0 := by
  obtain ⟨e, he, u, hu, rfl⟩ := hz
  have h := (hv.member q).support β e he u hu p hp
  show fold (k - codim u) (coordPart n e.1) p = 0
  simp [fold, h]

/-- Folded points are over the box. -/
theorem mem_timeBox_of_mem_memberStrata (hz : z ∈ memberStrata (v q) β) :
    z.1.2 ∈ timeBox (v q).base := by
  obtain ⟨e, he, u, -, rfl⟩ := hz
  obtain ⟨F, hF⟩ := hv.fieldFamily.isMemberFamily
  rw [← show F.member q = (v q).base from congrFun hF q] at he ⊢
  obtain ⟨N, hN⟩ := F.isFamily β
  exact hN.mem_box (e, q) he

/-- A folded point has one value in each codimension. -/
theorem eq_of_mem_memberStrata {z' : Ambient n × ConfigValue X} (hz : z ∈ memberStrata (v q) β)
    (hz' : z' ∈ memberStrata (v q) β) (h₁ : z.1 = z'.1) (hc : codim z.2 = codim z'.2) :
    z = z' := by
  obtain ⟨e, he, u, hu, rfl⟩ := hz
  obtain ⟨e', he', u', hu', rfl⟩ := hz'
  simp only [Prod.ext_iff] at h₁
  change codim u = codim u' at hc
  obtain ⟨-, hval⟩ := (hv.member q).invariant β e he u hu e'.1
    (hc ▸ (hv.member q).standIn β e' he' u' hu') (by
      show fold (k - codim u) _ = _
      rw [hc]
      exact h₁.1.symm)
  rw [show ((e'.1, e.2) : Ambient n) = e' from Prod.ext rfl h₁.2] at hval
  obtain rfl : u = u' := Option.some_injective _ (hval.symm.trans hu')
  exact Prod.ext (Prod.ext h₁.1 h₁.2) rfl

/-- A folded point placed over the standard point of the sphere is a point of the part with the
same value. -/
theorem placeCoord_mem (hk : k ≤ n) (hz : z ∈ memberStrata (v q) β) :
    (placeCoord n (codim z.2) z.1.1, z.1.2) ∈ (v q).base.part β ∧
      (v q).value (placeCoord n (codim z.2) z.1.1, z.1.2) = some z.2 := by
  have hnn := memberStrata_nonneg hz
  obtain ⟨e, he, u, hu, rfl⟩ := hz
  refine (hv.member q).invariant β e he u hu _
    (isStandIn_placeCoord ((Fin.is_le _).trans hk) _) ?_
  show fold (k - codim u) (coordPart n (placeCoord n (codim u) (foldedCoord e.1 u))) = _
  rw [coordPart_placeCoord]
  exact CobordismSingularities.Excision.fold_fold le_rfl _

/-- The frame at a folded point: independent, tangent over the standard point of the sphere, with
the last vectors zero. -/
theorem frame_memberStrata (hk : k ≤ n) {j : Fin (k + 1)} {x : Ambient n} {r : StratumRep X j}
    (hz : (x, mkValue j r) ∈ memberStrata (v q) β) :
    LinearIndependent ℝ (fun d : Fin (n - j) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
      (∀ d : Fin n, liftVector (r.vec d) ∈ Submodule.span ℝ
          (tangentConeAt ℝ (v q).base.union (placeCoord n j x.1, x.2)) ∧
        (n - (j : ℕ) ≤ d → r.vec d = 0)) ∧
      ((j : ℕ) = 0 → r.walls = fun _ ↦ ∅) := by
  obtain ⟨he, hu⟩ := hv.placeCoord_mem hk hz
  refine (hv.member q).frame β _ he _ hu (fun p hp ↦ ?_) j r rfl
  rw [coordPart_placeCoord]
  exact memberStrata_nonneg hz p hp

/-- The vectors at a folded point use only the coordinates of its stratum. -/
theorem vec_eq_zero (hk : k ≤ n) {j : Fin (k + 1)} {x : Ambient n} {r : StratumRep X j}
    (hz : (x, mkValue j r) ∈ memberStrata (v q) β) (d : Fin n) {p : ℕ}
    (hp : p ∉ stratumCoords k j) : (r.vec d).1 p = 0 := by
  obtain ⟨he, hu⟩ := hv.placeCoord_mem hk hz
  let e₀ : Ambient n := (placeCoord n j x.1, x.2)
  let s₀ : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  have htag : e₀.1 0 = (j : ℕ) := ((hv.member q).standIn β _ he _ hu).tag
  have hev : ∀ᶠ e in 𝓝 ((e₀, s₀) : Point n 0),
      e ∈ {p : Point n 0 | p.1 ∈ (v q).base.union} → e.1.1 (n + 2 + p) = 0 := by
    have hc : Continuous fun e : Point n 0 ↦ e.1.1 0 :=
      (continuous_apply 0).comp (continuous_fst.comp continuous_fst)
    have hball := (hc.continuousAt (x := ((e₀, s₀) : Point n 0))).eventually_mem
      (Ioo_mem_nhds (show (j : ℝ) - 1 < e₀.1 0 by rw [htag]; linarith)
        (show e₀.1 0 < (j : ℝ) + 1 by rw [htag]; linarith))
    filter_upwards [hball] with e he' hmem
    obtain ⟨β', hβ'⟩ := mem_iUnion.1 hmem
    obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
    have hval := (hw ⟨(e.1, q), hmem⟩).1
    have ht := ((hv.member q).standIn β' _ hβ' _ hval).tag
    rw [ht] at he'
    have hj : codim (w ⟨(e.1, q), hmem⟩) = j := by
      have h₁ : (j : ℕ) < codim (w ⟨(e.1, q), hmem⟩) + 1 := by
        exact_mod_cast (show (j : ℝ) < codim (w ⟨(e.1, q), hmem⟩) + 1 by linarith [he'.1])
      have h₂ : codim (w ⟨(e.1, q), hmem⟩) < (j : ℕ) + 1 := by exact_mod_cast he'.2
      omega
    exact (hv.member q).support β' _ hβ' _ hval p (hj.symm ▸ hp)
  have h := CobordismSingularities.Excision.coord_eq_zero_of_mem_verticalTangent hev
    ((hv.member q).support β _ he _ hu p hp)
    (((hv.frame_memberStrata hk hz).2.1 d).1 : _)
  simpa [liftVector, show ¬ n + 2 + p < n + 2 by omega] using h

/-- The walls at a folded point. -/
theorem walls_memberStrata (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) : IsWalls i r ∧
      ∀ j e' pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
        ((e', (0, a)), (pt, V)) ∈ r.walls j → V = 0 :=
  (hv.member q).walls β _ (hv.placeCoord_mem hk hz).1 _ (hv.placeCoord_mem hk hz).2 i r rfl

/-- **Points of walls.** An offset at a folded point gives a folded point of the shallower
stratum over the same time, with the value of the point of the link. -/
theorem exists_wallPoint (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {j : Fin ((i : ℕ) + 1)}
    {e pt V : ℕ → ℝ} {U : Ambient n} (hw : ((e, U), (pt, V)) ∈ r.walls j) :
    ∃ rL r', (e, rL) ∈ X.link i r.frame j ∧ U ∈ Submodule.span ℝ (range rL.vec) ∧
      IsOver (r.addRadial k) e rL pt r' ∧
      ((pt + x.1, x.2), mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r') ∈
        memberStrata (v q) β := by
  obtain ⟨hwalls, -⟩ := hv.walls_memberStrata hk hz
  obtain ⟨rL, hrL, hU⟩ := (hwalls.domain j e U).1 ⟨_, hw⟩
  have hoff : ((e, 0), (pt, 0)) ∈ r.walls j := by
    simpa using hwalls.smul_mem j e U pt V 0 hw
  obtain ⟨r', hover⟩ := hwalls.exists_isOver hrL hoff
  refine ⟨rL, r', hrL, hU, hover, ?_⟩
  obtain ⟨c, hc, hev⟩ := hv.collar β i (x.2, q) (hv.mem_timeBox_of_mem_memberStrata hz)
  have hpt : pt (radialCoord k i) = 0 :=
    (hwalls.support j _ hw _ fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp).1
  have hx : x.1 (radialCoord k i) = 0 :=
    hv.memberStrata_support hz (CobordismSingularities.Excision.radialCoord_notMem i)
  refine (hev.self_of_nhds ((pt + x.1, x.2),
    mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r') rfl
    (show (j : ℕ) ≤ i from Nat.lt_succ_iff.1 j.isLt) ?_).2
    ⟨_, hz, r, rfl, 0, le_rfl, j, e, rL, hrL, pt, r', hover, ?_, rfl⟩
  · show pt (radialCoord k i) + x.1 (radialCoord k i) < c
    rwa [hpt, hx, add_zero]
  · simp

/-- The offset of a point of a link vanishes in the coordinates of the stratum: the point of the
wall lies over the point of the stratum. -/
theorem belowPoint_wallPoint (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {j : ℕ} {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ r.walls j) :
    belowPoint n k ((i : ℕ) + 1) (pt + x.1, x.2) = x := by
  classical
  refine Prod.ext (funext fun p ↦ ?_) rfl
  simp only [belowPoint_apply, Set.indicator_apply]
  split_ifs with hp
  · have h0 : pt p = 0 :=
      ((hv.walls_memberStrata hk hz).1.support j _ hw _ (notMem_range_linkCoord i hp)).1
    rw [Pi.add_apply, h0, zero_add]
  · exact (hv.memberStrata_support hz hp).symm

end IsConfigFamily

/-- At the time and parameter the collars and the bands of the moves have the width `ε`. -/
structure HasMoveWidth (v : Q → ConfigMember X m K) (ψ : Q → ℕ → Ambient n → Ambient n)
    (D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (q : Q) (t : Fin n → ℝ) (ε : ℝ) :
    Prop where
  collar : ∀ β i, IsCollarAt (v q) β i t ε
  band : ∀ β (i : Fin k), ∀ z ∈ memberStrata (v q) β, z.1.2 = t → codim z.2 ≤ i →
    (∀ a ≤ ε, a ≤ z.1.1 (radialCoord k i) → a ≤ (ψ q (codim z.2) z.1).1 (radialCoord k i)) ∧
    (z.1.1 (radialCoord k i) = 0 → IsProductMove i (ψ q) (D q) ε (codim z.2) z.1)

/-- Products of smaller widths. -/
theorem IsProductMove.mono {i : Fin k} {ψ : ℕ → Ambient n → Ambient n}
    {D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n} {ε ε' : ℝ} {j : ℕ} {x : Ambient n}
    (h : IsProductMove i ψ D ε j x) (hε : ε' ≤ ε) : IsProductMove i ψ D ε' j x :=
  { h with
    move_add := fun a ha hlt ↦ h.move_add a ha (hlt.trans_le hε)
    map_add := fun a ha hlt ↦ h.map_add a ha (hlt.trans_le hε) }

omit [TopologicalSpace Q] in
/-- Smaller widths. -/
theorem HasMoveWidth.mono {ψ : Q → ℕ → Ambient n → Ambient n}
    {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n} {t : Fin n → ℝ} {ε ε' : ℝ}
    (h : HasMoveWidth v ψ D q t ε) (hε : ε' ≤ ε) : HasMoveWidth v ψ D q t ε' where
  collar β i := (h.collar β i).mono hε
  band β i z hz ht hi :=
    ⟨fun a ha ↦ (h.band β i z hz ht hi).1 a (ha.trans hε),
      fun h0 ↦ ((h.band β i z hz ht hi).2 h0).mono hε⟩

namespace IsConfigMove

variable {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}
  (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h hv

/-- Near each time and parameter of the box the collars and bands have one width. -/
theorem exists_moveWidth {q₀ : (Fin n → ℝ) × Q} (hq₀ : q₀.1 ∈ timeBox (v q₀.2).base) :
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q₀, HasMoveWidth v ψ D q'.2 q'.1 ε := by
  have hex : ∀ o : Fin m × Fin k, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q' in 𝓝 q₀,
      IsCollarAt (v q'.2) o.1 o.2 q'.1 ε ∧
      ∀ z ∈ memberStrata (v q'.2) o.1, z.1.2 = q'.1 → codim z.2 ≤ o.2 →
        (∀ a ≤ ε, a ≤ z.1.1 (radialCoord k o.2) →
          a ≤ (ψ q'.2 (codim z.2) z.1).1 (radialCoord k o.2)) ∧
        (z.1.1 (radialCoord k o.2) = 0 →
          IsProductMove o.2 (ψ q'.2) (D q'.2) ε (codim z.2) z.1) := by
    rintro ⟨β, i⟩
    obtain ⟨c, hc, hcol⟩ := hv.collar β i q₀ hq₀
    obtain ⟨e, he, hband⟩ := h.band β i q₀ hq₀
    refine ⟨min c e, lt_min hc he, ?_⟩
    filter_upwards [hcol, hband] with q' h₁ h₂
    exact ⟨h₁.mono (min_le_left _ _), fun z hz ht hi ↦
      ⟨fun a ha ↦ (h₂ z hz ht hi).1 a (ha.trans (min_le_right _ _)),
        fun h0 ↦ ((h₂ z hz ht hi).2 h0).mono (min_le_right _ _)⟩⟩
  choose ε hε hev using hex
  refine ⟨Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin m × Fin k) ↦ o.elim 1 ε,
    (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, ?_⟩
  · cases o with
    | none => exact one_pos
    | some o => exact hε o
  · have hle : ∀ o, Finset.univ.inf' Finset.univ_nonempty
        (fun o : Option (Fin m × Fin k) ↦ o.elim 1 ε) ≤ ε o := fun o ↦
      Finset.inf'_le _ (Finset.mem_univ (some o))
    filter_upwards [eventually_all.2 hev] with q' hq'
    exact ⟨fun β i ↦ (hq' (β, i)).1.mono (hle (β, i)), fun β i z hz ht hi ↦
      ⟨fun a ha ↦ ((hq' (β, i)).2 z hz ht hi).1 a (ha.trans (hle (β, i))),
        fun h0 ↦ (((hq' (β, i)).2 z hz ht hi).2 h0).mono (hle (β, i))⟩⟩

/-- Over a compact set of the box the collars and bands have one width. -/
theorem exists_moveWidth_of_isCompact {T : Set ((Fin n → ℝ) × Q)} (hT : IsCompact T)
    (hbox : ∀ q' ∈ T, q'.1 ∈ timeBox (v q'.2).base) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' ∈ T, HasMoveWidth v ψ D q'.2 q'.1 ε :=
  exists_width_of_isCompact hT (P := fun q' ε ↦ HasMoveWidth v ψ D q'.2 q'.1 ε)
    (fun _ _ _ hle h ↦ h.mono hle) fun q' hq' ↦ by
      obtain ⟨ε, hε, hev⟩ := h.exists_moveWidth hv (hbox q' hq')
      obtain ⟨O, hsub, hO, hqO⟩ := mem_nhds_iff.1 hev
      exact ⟨O, hO, hqO, ε, hε, hsub⟩

/-- On the hyperplane of a radial coordinate moves are products. -/
theorem exists_isProductMove (hz : z ∈ memberStrata (v q) β) {i : Fin k} (hi : codim z.2 ≤ i)
    (h0 : z.1.1 (radialCoord k i) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ IsProductMove i (ψ q) (D q) ε (codim z.2) z.1 := by
  obtain ⟨ε, hε, hev⟩ := h.exists_moveWidth hv (q₀ := (z.1.2, q))
    (hv.mem_timeBox_of_mem_memberStrata hz)
  exact ⟨ε, hε, ((hev.self_of_nhds).band β i z hz rfl hi).2 h0⟩

/-- **Moved points of walls.** The moved point over the offset of a wall is over the moved point of
the stratum, and differs from it only in the coordinates of the link. -/
theorem move_wallPoint (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {j : Fin ((i : ℕ) + 1)}
    {e pt V : ℕ → ℝ} {U : Ambient n} (hw : ((e, U), (pt, V)) ∈ r.walls j) :
    (∃ ε : ℝ, 0 < ε ∧ IsProductMove i (ψ q) (D q) ε j (pt + x.1, x.2)) ∧
      (ψ q j (pt + x.1, x.2)).2 = (ψ q ((i : ℕ) + 1) x).2 ∧
      ∀ p ∉ range (linkCoord k i),
        (ψ q j (pt + x.1, x.2)).1 p = (ψ q ((i : ℕ) + 1) x).1 p := by
  classical
  obtain ⟨rL, r', -, -, -, hy⟩ := hv.exists_wallPoint hk hz hw
  have hwalls := (hv.walls_memberStrata hk hz).1
  have hpt : pt (radialCoord k i) = 0 :=
    (hwalls.support j _ hw _ fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp).1
  have h0 : pt (radialCoord k i) + x.1 (radialCoord k i) = 0 := by
    rw [hpt, hv.memberStrata_support hz (CobordismSingularities.Excision.radialCoord_notMem i),
      add_zero]
  obtain ⟨ε, hε, hp⟩ := h.exists_isProductMove hv hy (i := i) (Nat.lt_succ_iff.1 j.isLt) h0
  change IsProductMove i (ψ q) (D q) ε j (pt + x.1, x.2) at hp
  have hb := hp.below
  rw [hv.belowPoint_wallPoint hk hz hw] at hb
  refine ⟨⟨ε, hε, hp⟩, (congrArg Prod.snd hb :), fun p hp' ↦ ?_⟩
  rw [Extend.mem_range_linkCoord i.isLt, not_and_or, not_not, not_not] at hp'
  have hsupp : radialCoord k i ∉ stratumCoords k ((i : ℕ) + 1) :=
    CobordismSingularities.Excision.radialCoord_notMem i
  rcases hp' with hp' | rfl
  · have := congrArg (fun w : Ambient n ↦ w.1 p) hb
    simpa [belowPoint_apply, Set.indicator_apply, hp'] using this
  · rw [hp.radial]
    exact ((h.support β q _ hz _ hsupp).1).symm

/-- At a point of a moved member there is the moved value of its foot. -/
theorem exists_value {e : Ambient n} (he : e ∈ (b q).part β) :
    ∃ u : ConfigValue X, (v q).value (foot e q) = some u ∧
      ((foldedCoord (foot e q).1 u, (foot e q).2), u) ∈ memberStrata (v q) β ∧
      (movedMember v b foot ψ D q).value e =
        some (moveValue (ψ q) (D q) (foldedCoord (foot e q).1 u, (foot e q).2) u) := by
  obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
  have hf := h.foot_mem β q e he
  have hu : foot e q ∈ (v q).base.union := mem_iUnion.2 ⟨β, hf⟩
  obtain ⟨hval, -⟩ := hw ⟨(foot e q, q), hu⟩
  refine ⟨_, hval, ⟨_, hf, _, hval, rfl⟩, ?_⟩
  simp only [movedMember]
  rw [if_pos (show e ∈ (b q).union from mem_iUnion.2 ⟨β, he⟩), hval]
  rfl

/-- A value of a moved member is the moved value of that of the foot. -/
theorem eq_moveValue {e : Ambient n} (he : e ∈ (b q).part β) {u' : ConfigValue X}
    (hu' : (movedMember v b foot ψ D q).value e = some u') :
    ∃ u : ConfigValue X, (v q).value (foot e q) = some u ∧
      ((foldedCoord (foot e q).1 u, (foot e q).2), u) ∈ memberStrata (v q) β ∧
      u' = moveValue (ψ q) (D q) (foldedCoord (foot e q).1 u, (foot e q).2) u := by
  obtain ⟨u, hu, hs, hm⟩ := h.exists_value hv he
  exact ⟨u, hu, hs, Option.some_injective _ (hu'.symm.trans hm)⟩

/-- **Moved strata.** The strata of a moved member are the moved strata. -/
theorem mem_memberStrata_iff (hk : k ≤ n) {z : Ambient n × ConfigValue X} :
    z ∈ memberStrata (movedMember v b foot ψ D q) β ↔ ∃ z₀ ∈ memberStrata (v q) β,
      z = (ψ q (codim z₀.2) z₀.1, moveValue (ψ q) (D q) z₀.1 z₀.2) := by
  constructor
  · rintro ⟨e, he, u', hu', rfl⟩
    obtain ⟨u, hu, hs, rfl⟩ := h.eq_moveValue hv he hu'
    exact ⟨_, hs, Prod.ext (h.foot_spec β q e he u hu).2 rfl⟩
  · rintro ⟨⟨x, u⟩, hz, rfl⟩
    let y : ℕ → ℝ := placeCoord n (codim u) (ψ q (codim u) x).1
    have hy : IsStandIn n (codim u) y := isStandIn_placeCoord ((Fin.is_le _).trans hk) _
    have hfold : foldedCoord y u = (ψ q (codim u) x).1 := by
      show fold (k - codim u) (coordPart n y) = _
      rw [coordPart_placeCoord]
      exact CobordismSingularities.Excision.fold_eq_self (h.nonneg β q _ hz)
    have he := h.mem_part β q _ hz y hy hfold
    obtain ⟨u', hu', hs, hm⟩ := h.exists_value hv he
    obtain ⟨hst, hψ⟩ := h.foot_spec β q _ he u' hu'
    have hc : codim u' = codim u :=
      Nat.cast_injective (R := ℝ) (hst.tag.symm.trans hy.tag)
    have hfold' : foldedCoord y u' = (ψ q (codim u) x).1 := by
      rw [← hfold]
      show fold (k - codim u') _ = _
      rw [hc]
      rfl
    rw [hfold'] at hψ
    have hpt := h.inj β q _ hs _ hz hc (hψ.symm.trans (by rfl))
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hv.eq_of_mem_memberStrata hs hz hpt hc)
    dsimp only at hpt
    refine ⟨_, he, _, hm, ?_⟩
    rw [hpt]
    exact Prod.ext (Prod.ext hfold.symm rfl) rfl

end IsConfigMove

end CobordismSingularities.Structured.Excision
