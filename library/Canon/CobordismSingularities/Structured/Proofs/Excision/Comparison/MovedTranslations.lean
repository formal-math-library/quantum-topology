import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedFrames
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedWallPoints
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily

/-!
# Walls of moved members

The values of moved members have wall maps which are zero on the radial vector.  A point of a link
with a corner coordinate zero is a point of the product with the corner, so its offset has that
coordinate zero; hence the moved walls are translated with one width near each time and parameter.

## Main results

* `IsConfigMove.walls_movedMember`: the walls of moved members.
* `IsConfigFamily.corner_wallPoint`: offsets at corners.
* `IsConfigMove.hasTranslations_movedMember`: moved walls are translated.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (timeBox)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K} {q : Q} {β : Fin m}

/-- **Offsets at corners.** Over a folded point the offset of a point of a link with a corner
coordinate zero, of a stratum no deeper than the corner, has that coordinate zero. -/
theorem IsConfigFamily.corner_wallPoint (hv : IsConfigFamily v) (hX : IsLinkData X)
    (hL : IsLinkFamily X) (hk : k ≤ n) {i : Fin k} {x : Ambient n} {r : StratumRep X i.succ}
    (hz : (x, mkValue i.succ r) ∈ memberStrata (v q) β) {i' : Fin (i : ℕ)} {j : ℕ}
    (hj : j ≤ (i' : ℕ)) {e pt W : ℕ → ℝ} {U : Ambient n} (hw : ((e, U), (pt, W)) ∈ r.walls j)
    (he : e (radialCoord i i') = 0) :
    pt (radialCoord k i') + x.1 (radialCoord k i') = 0 := by
  obtain ⟨hwalls, -⟩ := hv.walls_memberStrata hk hz
  let j₁ : Fin ((i' : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  obtain ⟨rL, hrL, -⟩ :=
    (hwalls.domain (j₁.castLE (Nat.succ_le_succ i'.isLt.le)) e U).1 ⟨_, hw⟩
  obtain ⟨O, -, hfO, c, hc, hcol⟩ := hL.collar i r.frame
  obtain ⟨e₀, r₀, h₀, e', r', hr', a, p, -, hover, heq⟩ :=
    (hcol _ hfO i' j₁ e rL (by rw [he]; exact hc)).1 hrL
  have hw₀ := hL.walls i r.frame i' e₀ r₀ h₀
  -- the height above the corner is zero
  obtain rfl : a = 0 := by
    have h₁ := congrFun heq (radialCoord i i')
    have hp : p (radialCoord i i') = 0 :=
      (hw₀.support j _ hover.offset _
        fun ⟨s, hs⟩ ↦ linkCoord_ne_radialCoord i'.isLt s hs).1
    simp [he, hp, hL.wall_zero i r.frame i' e₀ r₀ h₀] at h₁
    exact h₁.symm
  simp only [Pi.single_zero, add_zero] at heq
  -- the point of the wall at the corner
  obtain ⟨⟨pt₀, V₀⟩, ho⟩ :=
    (hwalls.domain i'.succ e₀ 0).2 ⟨r₀, h₀, Submodule.zero_mem _⟩
  obtain ⟨rL₀, r₀', hrL₀, -, hov₀, hy₀⟩ := hv.exists_wallPoint hk hz (j := i'.succ) ho
  obtain ⟨g, rfl⟩ := hX.exists_smul i r.frame i'.succ e₀ rL₀ r₀ hrL₀ h₀
  let : MulAction (Matrix.orthogonalGroup (Fin (n - (i'.succ : ℕ))) ℝ)
      (X.Frame (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))) :=
    X.action (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))
  let g' : Matrix.orthogonalGroup (Fin (n - (i'.succ : ℕ))) ℝ := g
  let r₁ := g' • r₀'
  have hov := hov₀.smul (hwalls.addRadial k) g'
  have hy : ((pt₀ + x.1, x.2), mkValue (i'.castLE i.isLt.le).succ r₁) ∈
      memberStrata (v q) β := by
    rw [show mkValue (X := X) (i'.castLE i.isLt.le).succ r₁ =
      mkValue (i'.castLE i.isLt.le).succ r₀' from mkValue_eq_iff.2 ⟨g', rfl⟩]
    exact hy₀
  have hrad : radialCoord k i' ∉ stratumCoords k ((i' : ℕ) + 1) :=
    CobordismSingularities.Excision.radialCoord_notMem (i'.castLE i.isLt.le)
  have hpt₀ : pt₀ (radialCoord k i') + x.1 (radialCoord k i') = 0 :=
    hv.memberStrata_support hy hrad
  obtain ⟨hwy, -⟩ := hv.walls_memberStrata hk hy
  obtain ⟨o, ho'⟩ := (hwy.domain j₁ e' 0).2 ⟨r', by
    rw [show r₁.frame = (g' • rL₀).frame from hov.frame]
    exact hr', Submodule.zero_mem _⟩
  have hsupp := (hwy.support j _ ho' (radialCoord k i')
    fun ⟨s, hs⟩ ↦ linkCoord_ne_radialCoord (i'.castLE i.isLt.le).isLt s hs).1
  rw [hov.walls] at ho'
  obtain ⟨p', u, pt₀', V₀', pt₁, V₁, hr₁, h₀', h₁', rfl⟩ := ho'
  obtain rfl : p' = p := congrArg Prod.fst (hw₀.unique j _ hr₁ _ hover.offset rfl)
  obtain rfl : pt₀' = pt₀ := hwalls.point_eq _ e₀ _ _ pt₀' pt₀ _ _ h₀' ho
  rw [show e₀ + p' = e by rw [heq, add_comm]] at h₁'
  obtain rfl : pt₁ = pt := hwalls.point_eq j e _ _ pt₁ pt _ _ h₁' hw
  simp only [Pi.sub_apply] at hsupp
  linarith

namespace IsConfigMove

variable {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}
  (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h hv

/-- **The walls of moved members** are wall maps, zero on the radial vector. -/
theorem walls_movedMember (hX : IsLinkData X) (hk : k ≤ n) {e : Ambient n}
    (he : e ∈ (b q).part β) {u' : ConfigValue X}
    (hu' : (movedMember v b foot ψ D q).value e = some u') (i : Fin k) {r' : StratumRep X i.succ}
    (hr' : u' = mkValue i.succ r') : IsWalls i r' ∧
      ∀ j e' pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
        ((e', (0, a)), (pt, V)) ∈ r'.walls j → V = 0 := by
  subst hr'
  obtain ⟨r, hr, rfl⟩ := h.exists_moveRep hv he hu'
  have hz := h.foot_mem_memberStrata he hr
  refine ⟨h.isWalls_moveRep hv hX hk hz, fun j e' pt V a ha hw ↦ ?_⟩
  obtain ⟨ε, -, hev⟩ := h.exists_moveWidth hv (q₀ := (_, q))
    (hv.mem_timeBox_of_mem_memberStrata hz)
  exact eq_zero_of_radial_moveRep (h.isMovedAt hv hk hz hev.self_of_nhds)
    (hv.walls_memberStrata hk hz).2 ha hw

/-- **Moved walls are translated** near corners, with one width near each time and parameter. -/
theorem hasTranslations_movedMember (hX : IsLinkData X) (hL : IsLinkFamily X) (hk : k ≤ n) :
    HasTranslations (movedMember v b foot ψ D) := by
  intro β i i' q₀ hq₀
  obtain ⟨O, T, hO, hq₀O, hT, hTbox, hmem⟩ := h.time q₀ hq₀
  obtain ⟨c, hc, hct⟩ := exists_width_of_isCompact hT
    (P := fun q' c ↦ IsTranslatedAt (v q'.2) β i i' q'.1 c) (fun _ _ _ hle h ↦ h.mono hle)
    fun q' hq' ↦ by
      obtain ⟨c, hc, hev⟩ := hv.translated β i i' q' (hTbox q' hq')
      obtain ⟨U, hsub, hU, hqU⟩ := mem_nhds_iff.1 hev
      exact ⟨U, hU, hqU, c, hc, hsub⟩
  obtain ⟨ε, hε, hmw⟩ := h.exists_moveWidth_of_isCompact hv hT hTbox
  refine ⟨min c ε, lt_min hc hε, ?_⟩
  filter_upwards [hO.mem_nhds hq₀O] with q' hq' e he ht r' hr'
  obtain ⟨r, hr, rfl⟩ := h.exists_moveRep hv he hr'
  have hz := h.foot_mem_memberStrata he hr
  have htime : ((foot e q'.2).2, q'.2) ∈ T := hmem β q'.2 _ hz (by
    rw [← (h.foot_spec β q'.2 e he _ hr).2]
    show (e.2, q'.2) ∈ O
    rwa [ht])
  refine isTranslated_moveRep (hct _ htime _ (h.foot_mem β q'.2 e he) rfl r hr) ?_
  rintro j hj ⟨⟨e', U⟩, pt, W⟩ hw he'
  have h0 := hv.corner_wallPoint hX hL hk hz hj hw he'
  obtain ⟨rL, r'', -, -, -, hy⟩ := hv.exists_wallPoint hk hz
    (j := ⟨j, Nat.lt_succ_of_le (hj.trans i'.isLt.le)⟩) hw
  exact ((hmw _ htime).band β (i'.castLE i.isLt.le) _ hy rfl hj).2 h0

end IsConfigMove

end CobordismSingularities.Structured.Excision
