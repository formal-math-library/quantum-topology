import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarSegment
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMove
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigPush

/-!
# Moves by features keep structured configurations

Over the collar of a stratum a move by a feature has one derivative, that at the point of the
stratum below, which fixes the offsets of the walls and the radial vector.  So it carries a product
with links to the product of the moved representative, and the walls are kept over moved points.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfig.moveConfig`: moved configurations are
  configurations.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Generic (Move)
open CobordismSingularities.Generic (IsFeatureMove)
open CobordismSingularities.Excision (coordPart fold foldConfig movedMap movedVector liftVector
  restrictCoords timeChange IsConfigFeature IsStandIn apply_eq exists_bound radialCoord_notMem
  change_eq_and_fibreDeriv_eq coordPart_foldConfig fold_fold foldConfig_foldConfig
  foldConfig_eq_self isStandIn_foldConfig)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k l m N c : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n k}

/-- A condition on widths which holds at small widths near each point of a compact set holds at
one width on the set. -/
theorem exists_width_of_isCompact {A : Type*} [TopologicalSpace A] {T : Set A} (hT : IsCompact T)
    {P : A → ℝ → Prop} (mono : ∀ q c c', c' ≤ c → P q c → P q c')
    (hloc : ∀ q ∈ T, ∃ O, IsOpen O ∧ q ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ q' ∈ O, P q' c) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ T, P q c := by
  refine hT.induction_on (p := fun s ↦ ∃ c : ℝ, 0 < c ∧ ∀ q ∈ s, P q c)
    ⟨1, one_pos, fun _ h ↦ absurd h (notMem_empty _)⟩
    (fun s t hst ⟨c, hc, h⟩ ↦ ⟨c, hc, fun q hq ↦ h q (hst hq)⟩)
    (fun s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩ ↦ ⟨min c c', lt_min hc hc', fun q hq ↦ hq.elim
      (fun hq ↦ mono q c _ (min_le_left _ _) (h q hq))
      fun hq ↦ mono q c' _ (min_le_right _ _) (h' q hq)⟩)
    fun q hq ↦ ?_
  obtain ⟨O, hO, hqO, c, hc, h⟩ := hloc q hq
  exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hqO), c, hc, h⟩

/-- A coordinate of a stratum is none of the coordinates of the links over it. -/
theorem notMem_range_linkCoord (i : Fin k) {q : ℕ} (hq : q ∈ stratumCoords k ((i : ℕ) + 1)) :
    q ∉ range (linkCoord k i) := by
  rintro ⟨p, rfl⟩
  exact linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) p hq

/-- A moved value has the moved representatives. -/
theorem exists_mapValueVec_eq {T : Ambient n →ₗ[ℝ] Ambient n} {v : ConfigValue X}
    {j : Fin (k + 1)} {r' : StratumRep X j} (h : mapValueVec T v = mkValue j r') :
    ∃ r, v = mkValue j r ∧ r.mapVec T = r' := by
  obtain ⟨j₀, r₀, rfl⟩ := exists_mkValue v
  rw [mapValueVec_mkValue] at h
  obtain rfl : j₀ = j := congrArg Sigma.fst h
  obtain ⟨g, hg⟩ := mkValue_eq_iff.1 h.symm
  exact ⟨g • r₀, (mkValue_eq_iff.2 ⟨g, rfl⟩).symm, (Rep.smul_mapVec g T r₀).symm.trans hg⟩

/-- A linear map which fixes the radial vector commutes with putting it in. -/
theorem addRadial_mapVec {P : Type} (T : Ambient n →ₗ[ℝ] Ambient n) (r : Rep P n c)
    (hT : T (Pi.single (radialCoord k (c - 1)) 1, 0) = (Pi.single (radialCoord k (c - 1)) 1, 0)) :
    (r.mapVec T).addRadial k = (r.addRadial k).mapVec T := by
  refine Rep.ext rfl (funext fun d ↦ ?_) rfl
  show withRadial k c (fun d ↦ T (r.vec d)) d = T (withRadial k c r.vec d)
  unfold withRadial
  split_ifs
  · exact hT.symm
  · rfl

/-- A move by a feature moves vectors injectively. -/
theorem movedMap_injective {E : Type} {Φ : (Fin N → ℝ) → E} {θ : BordismFamily n m K a.len}
    {F : Move n N (TopologicalSimplex a.len)} (hF : IsFeatureMove Φ θ F) (p : Point n a.len) :
    Function.Injective (movedMap F p) := fun e e' he ↦ by
  have h₁ := congrArg liftVector he
  change liftVector (movedVector F p e) = liftVector (movedVector F p e') at h₁
  rw [CobordismSingularities.Excision.liftVector_movedVector hF,
    CobordismSingularities.Excision.liftVector_movedVector hF] at h₁
  have h₂ := F.tangentMap_injective p h₁
  refine Prod.ext (funext fun r ↦ ?_) (congrArg Prod.snd h₂ :)
  simpa [liftVector] using congrFun (congrArg Prod.fst h₂) (n + 2 + r)

section Over

variable {P Q : Type} {j : ℕ} {β : Rep P n c} {e pt : ℕ → ℝ} {r r' : Rep Q n j}
  {T : Ambient n →ₗ[ℝ] Ambient n}

/-- A linear map which fixes the offsets carries a value over a representative to the value over
the moved representative. -/
theorem IsOver.mapVec (h : IsOver β e r pt r')
    (hT : ∀ w ∈ β.walls j, T (w.2.2, 0) = (w.2.2, 0)) :
    IsOver (β.mapVec T) e r pt (r'.mapVec T) where
  offset := h.offset
  frame := h.frame
  vec d := by
    obtain ⟨V, hV, he⟩ := h.vec d
    refine ⟨V, hV, ?_⟩
    show T (r'.vec d) = (V, 0) + boxComb c (fun q ↦ T (β.vec q)) (r.vec d).2
    rw [map_boxComb, he, map_add, hT _ hV]
  walls := h.walls

/-- A value over a moved representative comes from one over the representative. -/
theorem IsOver.exists_of_mapVec (h : IsOver (β.mapVec T) e r pt r')
    (hT : ∀ w ∈ β.walls j, T (w.2.2, 0) = (w.2.2, 0)) :
    ∃ r₀, IsOver β e r pt r₀ ∧ r₀.mapVec T = r' := by
  choose V hV he using h.vec
  refine ⟨⟨r'.frame, fun d ↦ (V d, 0) + boxComb c β.vec (r.vec d).2, r'.walls⟩,
    ⟨h.offset, h.frame, fun d ↦ ⟨V d, hV d, rfl⟩, h.walls⟩,
    Rep.ext rfl (funext fun d ↦ ?_) rfl⟩
  show T ((V d, 0) + boxComb c β.vec (r.vec d).2) = r'.vec d
  rw [he d, map_add, hT _ (hV d), ← map_boxComb]
  rfl

end Over

variable {E : Type} {Φ : (Fin N → ℝ) → E} {F : Move n N (TopologicalSimplex a.len)} {R : ℝ}

/-- Points of a collar over one point of the stratum have one derivative of the move. -/
theorem movedMap_eq_of_collar (i : Fin k) {c : ℝ}
    (hR : ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
      F.change ((x, t), s) = F.change ((x', t), s))
    (hc : ∀ y y' : ℕ → ℝ,
      (∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n y p = coordPart n y' p) →
        |coordPart n y (radialCoord k i)| < c → |coordPart n y' (radialCoord k i)| < c →
          Φ (fun q ↦ y q) = Φ (fun q ↦ y' q))
    {p q : Point n a.len} (ht : q.1.2 = p.1.2) (hs : q.2 = p.2)
    (hp : ‖restrictCoords N p.1.1‖ < R) (hq : ‖restrictCoords N q.1.1‖ < R)
    (h : ∀ r ∈ stratumCoords k ((i : ℕ) + 1), coordPart n p.1.1 r = coordPart n q.1.1 r)
    (hr : |coordPart n p.1.1 (radialCoord k i)| < c)
    (hr' : |coordPart n q.1.1 (radialCoord k i)| < c) :
    timeChange F p = timeChange F q ∧ movedMap F p = movedMap F q := by
  obtain ⟨⟨y, t⟩, s⟩ := p
  obtain ⟨⟨y', t'⟩, s'⟩ := q
  obtain rfl : t' = t := ht
  obtain rfl : s' = s := hs
  obtain ⟨hch, hD⟩ := change_eq_and_fibreDeriv_eq hR hp hq
    (IsConfigFeature.eventually_eq_of_collar i hc h hr hr') t' s'
  refine ⟨congrArg Prod.snd hch, LinearMap.ext fun e ↦ Prod.ext rfl ?_⟩
  exact congrArg (fun T : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) ↦
    e.2 + (T (projLinear n N (liftVector e))).2) hD

/-- In a collar the derivative of the move fixes the vectors which vanish at the coordinates of
the stratum. -/
theorem movedMap_eq_self_of_collar (i : Fin k) {c : ℝ}
    (hR : ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
      F.change ((x, t), s) = F.change ((x', t), s))
    (hc : ∀ y y' : ℕ → ℝ,
      (∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n y p = coordPart n y' p) →
        |coordPart n y (radialCoord k i)| < c → |coordPart n y' (radialCoord k i)| < c →
          Φ (fun q ↦ y q) = Φ (fun q ↦ y' q))
    {p : Point n a.len} (hp : ‖restrictCoords N p.1.1‖ < R)
    (hr : |coordPart n p.1.1 (radialCoord k i)| < c) {u : ℕ → ℝ}
    (hu : ∀ r ∈ stratumCoords k ((i : ℕ) + 1), u r = 0) :
    movedMap F p (u, 0) = (u, 0) := by
  refine Prod.ext rfl ?_
  have hy : ∀ r ∈ stratumCoords k ((i : ℕ) + 1),
      coordPart n (liftVector ((u, 0) : Ambient n)).1 r = 0 :=
    fun r hr ↦ by simp [liftVector, coordPart, hu r hr]
  show (0 : Fin n → ℝ) + (fibreDeriv F.change (projLinear n N p.1, p.2)
    (projLinear n N (liftVector ((u, 0) : Ambient n)))).2 = 0
  rw [zero_add]
  exact congrArg Prod.snd (CobordismSingularities.Excision.fibreDeriv_eq_zero hR hp
    (IsConfigFeature.eventually_eq_of_direction i hc hy hr) p.1.2 p.2 :)

variable {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}

/-- The value at a moved point. -/
theorem value_moveConfig_apply (h : F.Fits σ.1) (p : Point n a.len) (hpσ : p ∈ σ.family.total)
    (hp : F.apply p ∈ (moveConfig σ h).family.total) :
    value (moveConfig σ h) ⟨F.apply p, hp⟩ = movedValue F p (value σ ⟨p, hpσ⟩) := by
  have hold : h.oldPoint ⟨F.apply p, hp⟩ = ⟨p, hpσ⟩ :=
    Subtype.ext (F.homeo.symm_apply_apply p)
  exact (value_moveConfig σ h ⟨F.apply p, hp⟩).trans
    (congrArg (fun q : σ.family.total ↦ movedValue F q.1 (value σ q)) hold)

/-- Every point of a part has its folded point, with the same value. -/
theorem IsConfigPart.exists_foldConfig (hkn : k ≤ n) (hσ : IsConfigPart σ β) {p : Point n a.len}
    (hp : p ∈ σ.family.part β) :
    let c := k - codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
    ∃ hq : ((foldConfig n c p.1.1, p.1.2), p.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part hq⟩ =
        value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ := by
  intro c
  refine hσ.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp _
    (isStandIn_foldConfig ((Fin.is_le _).trans hkn) c (hσ.standIn ⟨p, _⟩ hp)) ?_
  show fold c (coordPart n (foldConfig n c p.1.1)) = fold c (coordPart n p.1.1)
  rw [coordPart_foldConfig, fold_fold le_rfl]

/-- **The folded points.** The strata of a part are the coordinates of its folded points, with
their values. -/
theorem IsConfigPart.mem_strata_iff_folded (hkn : k ≤ n) (hσ : IsConfigPart σ β)
    (z : Point n a.len × ConfigValue X) :
    z ∈ strata σ β ↔ ∃ (p : Point n a.len) (hp : p ∈ σ.family.part β),
      foldConfig n (k - codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) p.1.1 = p.1.1 ∧
        z = (((coordPart n p.1.1, p.1.2), p.2),
          value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hq, hqv⟩ := hσ.exists_foldConfig hkn hp
    refine ⟨_, hq, ?_, ?_⟩
    · rw [hqv]
      exact foldConfig_foldConfig _ _
    · rw [hqv]
      exact Prod.ext (Prod.ext (Prod.ext (coordPart_foldConfig _ _).symm rfl) rfl) rfl
  · rintro ⟨p, hp, hfix, rfl⟩
    refine ⟨p, hp, Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl⟩
    exact (congrArg (coordPart n) hfix).symm.trans (coordPart_foldConfig _ _)

/-- The strata of a moved part are the folded points moved. -/
theorem mem_strata_moveConfig_iff (hkn : k ≤ n) (hσ : IsConfigPart σ β)
    (hΦ : IsConfigFeature n k Φ) (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1)
    (z : Point n a.len × ConfigValue X) :
    z ∈ strata (moveConfig σ h) β ↔ ∃ (p : Point n a.len) (hp : p ∈ σ.family.part β),
      foldConfig n (k - codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) p.1.1 = p.1.1 ∧
        z = (((coordPart n p.1.1, p.1.2 + timeChange F p), p.2),
          movedValue F p (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) := by
  obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hq, hqv⟩ := hσ.exists_foldConfig hkn hp
    refine ⟨_, hq, ?_, ?_⟩
    · rw [hqv]
      exact foldConfig_foldConfig _ _
    rw [hqv, value_moveConfig_apply h p (σ.family.mem_total_of_mem_part hp)]
    generalize hv : value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = v at hq ⊢
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) ?_
    · show fold (k - codim v) (coordPart n (F.apply p).1.1) = _
      rw [apply_eq hF]
      exact (coordPart_foldConfig _ _).symm
    · show (F.apply p).1.2 = p.1.2 + _
      rw [apply_eq hF]
      refine congrArg (p.1.2 + ·) ?_
      exact CobordismSingularities.Excision.timeChange_eq_of_fold hR hΦ
        (hbound _ _ _ (σ.family.mem_total_of_mem_part hp))
        (hbound _ _ _ (σ.family.mem_total_of_mem_part hq)) (Nat.sub_le k (codim v))
        (by rw [coordPart_foldConfig, fold_fold le_rfl])
    · exact congrArg (fun y ↦ mapValueVec (movedMap F ((y, p.1.2), p.2)) v)
        (foldConfig_foldConfig _ _).symm
  · rintro ⟨p, hp, hfold, rfl⟩
    refine ⟨F.apply p, mem_image_of_mem _ hp, ?_⟩
    rw [value_moveConfig_apply h p (σ.family.mem_total_of_mem_part hp)]
    generalize hv : value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = v at hfold ⊢
    rw [apply_eq hF]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    exact (congrArg (coordPart n) hfold).symm.trans (coordPart_foldConfig _ _)

/-- Representatives of moved values at points in the orthant are moved by the derivative there. -/
theorem exists_of_movedValue_eq {l : ℕ} {F : Move n N (TopologicalSimplex l)} {p : Point n l}
    {v : ConfigValue X} (hpos : ∀ q < k - codim v, 0 ≤ coordPart n p.1.1 q) {j : Fin (k + 1)}
    {r' : StratumRep X j} (h : movedValue F p v = mkValue j r') :
    ∃ r, v = mkValue j r ∧ r.mapVec (movedMap F p) = r' := by
  rw [movedValue, foldConfig_eq_self hpos] at h
  exact exists_mapValueVec_eq h

/-- Moved frames in the orthant are independent and tangent. -/
theorem IsConfigPart.frame_moveConfig (hσ : IsConfigPart σ β) (hF : IsFeatureMove Φ σ.1 F)
    (h : F.Fits σ.1) (p : σ.family.total) (hp : p.1 ∈ σ.family.part β)
    (hpos : ∀ q < k - codim (value σ p), 0 ≤ coordPart n p.1.1.1 q) {j : Fin (k + 1)}
    {r' : StratumRep X j} (hr : movedValue F p.1 (value σ p) = mkValue j r') :
    LinearIndependent ℝ (fun d : Fin (n - j) ↦ r'.vec (d.castLE (Nat.sub_le _ _))) ∧
      (∀ d : Fin n, liftVector (r'.vec d) ∈
          verticalTangent h.moveFamily.total (F.apply p.1) ∧
        (n - (j : ℕ) ≤ d → r'.vec d = 0)) ∧
      ((j : ℕ) = 0 → r'.walls = fun _ ↦ ∅) := by
  obtain ⟨r, hr₀, rfl⟩ := exists_of_movedValue_eq hpos hr
  obtain ⟨hli, hd, hw⟩ := hσ.frame p hp hpos j r hr₀
  have hinj := LinearMap.ker_eq_bot.2 (movedMap_injective hF p.1)
  refine ⟨hli.map' _ hinj, fun d ↦ ⟨?_, fun hd' ↦ ?_⟩, hw⟩
  · show liftVector (movedVector F p.1 (r.vec d)) ∈ _
    rw [CobordismSingularities.Excision.liftVector_movedVector hF, h.total_moveFamily,
      ← F.map_verticalTangent h.chart.zero h.chart.total p.2]
    exact Submodule.mem_map_of_mem (hd d).1
  · show movedMap F p.1 (r.vec d) = 0
    rw [(hd d).2 hd', map_zero]

/-- Moved parts are invariant under stand-ins and mirrors. -/
theorem IsConfigPart.invariant_moveConfig (hkn : k ≤ n) (hσ : IsConfigPart σ β)
    (hΦ : IsConfigFeature n k Φ) (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1)
    (p : σ.family.total) (hp : p.1 ∈ σ.family.part β) (y : ℕ → ℝ)
    (hy : IsStandIn n (codim (value σ p)) y)
    (hfold : foldedCoord y (value σ p) = foldedCoord p.1.1.1 (value σ p)) :
    ∃ hq : ((y, p.1.1.2), p.1.2) ∈ σ.family.part β,
      F.apply ((y, p.1.1.2), p.1.2) = ((y, (F.apply p.1).1.2), (F.apply p.1).2) ∧
      movedValue F ((y, p.1.1.2), p.1.2)
          (value σ ⟨_, σ.family.mem_total_of_mem_part hq⟩) = movedValue F p.1 (value σ p) := by
  obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
  obtain ⟨hq, hqv⟩ := hσ.invariant p hp y hy hfold
  have ht : timeChange F ((y, p.1.1.2), p.1.2) = timeChange F p.1 :=
    CobordismSingularities.Excision.timeChange_eq_of_fold (y' := p.1.1.1) hR hΦ
      (hbound _ _ _ (σ.family.mem_total_of_mem_part hq))
      (hbound p.1.1.1 p.1.1.2 p.1.2 p.2) (Nat.sub_le k (codim (value σ p))) hfold
  refine ⟨hq, ?_, ?_⟩
  · rw [apply_eq hF, apply_eq hF p.1]
    exact congrArg (fun w ↦ (((y, p.1.1.2 + w), p.1.2) : Point n a.len)) ht
  rw [hqv]
  obtain ⟨hq₁, -⟩ := hσ.exists_foldConfig hkn hq
  obtain ⟨hp₁, -⟩ := hσ.exists_foldConfig hkn hp
  rw [hqv] at hq₁
  have hD := (change_eq_and_fibreDeriv_eq hR (hbound _ _ _ (σ.family.mem_total_of_mem_part hq₁))
    (hbound _ _ _ (σ.family.mem_total_of_mem_part hp₁))
    (hΦ.eventually_eq_of_coordPart (y := foldConfig n (k - codim (value σ p)) y)
      (y' := foldConfig n (k - codim (value σ p)) p.1.1.1)
      (by rw [coordPart_foldConfig, coordPart_foldConfig]; exact hfold)) p.1.1.2 p.1.2).2
  exact congrArg (mapValueVec · (value σ p)) (LinearMap.ext fun e ↦ Prod.ext rfl (congrArg
    (fun T : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) ↦
      e.2 + (T (projLinear n N (liftVector e))).2) hD))

/-- Over a compact set of times and parameters in the box the walls move near the corners of the
links with one width. -/
theorem IsConfigPart.exists_translatedWidth (hσ : IsConfigPart σ β) (i : Fin k) (i' : Fin (i : ℕ))
    {T : Set ((Fin n → ℝ) × TopologicalSimplex a.len)} (hT : IsCompact T)
    (hbox : T ⊆ σ.family.intervals.box) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : σ.family.total, p.1 ∈ σ.family.part β → timeParam p.1 ∈ T →
      ∀ r, value σ p = mkValue i.succ r → IsTranslated i i' c r := by
  obtain ⟨c, hc, h⟩ := exists_width_of_isCompact hT (P := fun q c ↦ ∀ p : σ.family.total,
      p.1 ∈ σ.family.part β → timeParam p.1 = q → ∀ r, value σ p = mkValue i.succ r →
        IsTranslated i i' c r)
    (fun q c c' hcc h p hp hpq r hr j hj e U pt V hw he b d hb hbc ↦
      h p hp hpq r hr j hj e U pt V hw he b d hb (hbc.trans_le hcc))
    fun q hq ↦ by
      obtain ⟨O, hO, hqO, c, hc, h⟩ := hσ.translated i i' q (hbox hq)
      exact ⟨O, hO, hqO, c, hc, fun q' hq' p hp hpq ↦ h p hp (hpq ▸ hq')⟩
  exact ⟨c, hc, fun p hp hpT ↦ h _ hpT p hp rfl⟩

/-- Near a time and parameter of the box moved points come from one compact set in the box. -/
theorem exists_timeWindow (hF : IsFeatureMove Φ σ.1 F) {q₀ : (Fin n → ℝ) ×
    TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O T, IsOpen O ∧ q₀ ∈ O ∧ IsCompact T ∧ T ⊆ σ.family.intervals.box ∧
      ∀ p : Point n a.len, (p.1.2 + timeChange F p, p.2) ∈ O → timeParam p ∈ T := by
  obtain ⟨Kt, hKt, hKbox, hsupp⟩ := hF.support
  obtain ⟨T, hT, hqT, hTbox⟩ := exists_compact_subset σ.family.intervals.isOpen_box hq₀
  refine ⟨interior T, T ∪ Kt, isOpen_interior, hqT, hT.union hKt, union_subset hTbox hKbox,
    fun p hp ↦ ?_⟩
  by_cases hK : (p.1.2, p.2) ∈ Kt
  · exact Or.inr hK
  · refine Or.inl (interior_subset ?_)
    have h0 : timeChange F p = 0 :=
      congrArg Prod.snd (hsupp ((restrictCoords N p.1.1, p.1.2), p.2) hK)
    rw [h0, add_zero] at hp
    exact hp

/-- Moved parts have exact collars. -/
theorem IsConfigPart.collar_moveConfig (hkn : k ≤ n) (hσ : IsConfigPart σ β)
    (hΦ : IsConfigFeature n k Φ) (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) (i : Fin k)
    {q₀ : (Fin n → ℝ) × TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
      timeParam z.1 ∈ O → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata (moveConfig σ h) β ↔ z ∈ coneSet i (strata (moveConfig σ h) β)) := by
  obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
  obtain ⟨O, T, hO, hqO, hT, hTbox, htime⟩ := exists_timeWindow hF hq₀
  obtain ⟨c₁, hc₁, hwidth⟩ := hσ.exists_collarWidth hT hTbox
  obtain ⟨c₂, hc₂, hcol⟩ := hΦ.eq_of_collar i
  -- over a point of the stratum: one change of time, one derivative, which fixes offsets
  have hover : ∀ {p q : Point n a.len}, p ∈ σ.family.part β → ∀ (hq : q ∈ σ.family.part β)
      {β₀ : StratumRep X i.succ},
      value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩ = mkValue i.succ β₀ →
      q.1.2 = p.1.2 → q.2 = p.2 → ∀ {j : ℕ} {e pt : ℕ → ℝ}, ((e, 0), (pt, 0)) ∈ β₀.walls j →
      ∀ {r : ℝ}, 0 ≤ r → coordPart n p.1.1 = pt + (Pi.single (radialCoord k i) r +
        coordPart n q.1.1) → coordPart n p.1.1 (radialCoord k i) < c₂ →
      timeChange F p = timeChange F q ∧ movedMap F p = movedMap F q ∧
        (∀ w ∈ β₀.walls j, movedMap F q (w.2.2, 0) = (w.2.2, 0)) ∧
        (β₀.mapVec (movedMap F q)).addRadial k =
          (β₀.addRadial k).mapVec (movedMap F q) := by
    intro p q hp hq β₀ hv ht hs j e pt hoff r hr hx hlt
    obtain ⟨hw, -⟩ := hσ.walls ⟨q, σ.family.mem_total_of_mem_part hq⟩ hq i β₀ hv
    have hbot : coordPart n q.1.1 (radialCoord k i) = 0 :=
      hσ.support ⟨q, σ.family.mem_total_of_mem_part hq⟩ hq _
        (by rw [hv]; exact radialCoord_notMem i)
    have hpt : pt (radialCoord k i) = 0 := (hw.support j _ hoff _ (by
      rintro ⟨t, ht⟩
      exact linkCoord_ne_radialCoord i.isLt t ht)).1
    have hrel : ∀ s ∈ stratumCoords k ((i : ℕ) + 1),
        coordPart n p.1.1 s = coordPart n q.1.1 s := fun s hs ↦ by
      have hne : s ≠ radialCoord k i := fun e ↦ radialCoord_notMem i (e ▸ hs)
      have hpt : pt s = 0 := (hw.support j _ hoff _ (notMem_range_linkCoord i hs)).1
      rw [hx]
      simp [Pi.single_eq_of_ne hne, hpt]
    have hp₂ : |coordPart n p.1.1 (radialCoord k i)| < c₂ := by
      rwa [abs_of_nonneg]
      rw [hx]
      simp [hbot, hpt, hr]
    have hq₂ : |coordPart n q.1.1 (radialCoord k i)| < c₂ := by rwa [hbot, abs_zero]
    have hqR := hbound q.1.1 q.1.2 q.2 (σ.family.mem_total_of_mem_part hq)
    obtain ⟨hchange, hmap⟩ := movedMap_eq_of_collar i hR hcol ht hs
      (hbound p.1.1 p.1.2 p.2 (σ.family.mem_total_of_mem_part hp)) hqR hrel hp₂ hq₂
    refine ⟨hchange, hmap, fun w hw' ↦ movedMap_eq_self_of_collar i hR hcol hqR hq₂
      fun s hs ↦ (hw.support j w hw' _ (notMem_range_linkCoord i hs)).2,
      addRadial_mapVec _ β₀ ?_⟩
    exact movedMap_eq_self_of_collar i hR hcol hqR hq₂ fun s hs ↦
      Pi.single_eq_of_ne (by rintro rfl; exact radialCoord_notMem i hs) _
  refine ⟨O, hO, hqO, min c₁ c₂, lt_min hc₁ hc₂, fun z hzO hzi hzr ↦ ?_⟩
  have hmove := mem_strata_moveConfig_iff hkn hσ hΦ hF h
  have hfolded := hσ.mem_strata_iff_folded hkn
  constructor
  · intro hz
    obtain ⟨p, hp, hfix, rfl⟩ := (hmove z).1 hz
    generalize hv : value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = v at hfix hzi hz ⊢
    have hold : ((((coordPart n p.1.1, p.1.2), p.2) : Point n a.len), v) ∈ strata σ β :=
      (hfolded _).2 ⟨p, hp, by rw [hv]; exact hfix, by rw [hv]⟩
    obtain ⟨_, ⟨zS, hS, β₀, hβ₀, r, hr, rfl⟩, j, e, rE, hE, pt, r', hrep, h₁, h₂⟩ :=
      (hwidth i (((coordPart n p.1.1, p.1.2), p.2), v) (htime p hzO) hzi
        (hzr.trans_le (min_le_left _ _))).1 hold
    obtain ⟨q, hq, hfixq, rfl⟩ := (hfolded zS).1 hS
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨hx, ht⟩, hs⟩ := h₁
    obtain ⟨hchange, hmap, hoff, hadd⟩ := hover hp hq hβ₀ ht.symm hs.symm hrep.offset hr hx
      (hzr.trans_le (min_le_right _ _))
    refine ⟨_, ⟨_, (hmove _).2 ⟨q, hq, hfixq, rfl⟩, β₀.mapVec (movedMap F q), ?_, r, hr, rfl⟩,
      j, e, rE, hE, pt, r'.mapVec (movedMap F q), ?_, Prod.ext (Prod.ext hx ?_) hs, ?_⟩
    · show movedValue F q (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) = _
      unfold movedValue
      rw [hfixq, show value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩ = _ from hβ₀]
      rfl
    · show IsOver ((β₀.mapVec _).addRadial k) e rE pt _
      rw [hadd]
      exact hrep.mapVec hoff
    · show p.1.2 + timeChange F p = q.1.2 + timeChange F q
      rw [hchange]
      exact congrArg (· + _) ht
    · show movedValue F p v = _
      unfold movedValue
      rw [hfix, hmap, show v = _ from h₂]
      rfl
  · rintro ⟨_, ⟨zS, hS, β', hβ', r, hr, rfl⟩, j, e, rE, hE, pt, r', hrep, h₁, h₂⟩
    obtain ⟨q, hq, hfixq, rfl⟩ := (hmove zS).1 hS
    generalize hvS : value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩ = vS at hfixq hβ' hS
    have hvS' : mapValueVec (movedMap F q) vS = mkValue i.succ β' := by
      rw [← hβ']
      show _ = movedValue F q vS
      unfold movedValue
      rw [hfixq]
    obtain ⟨β₀, rfl, rfl⟩ := exists_mapValueVec_eq hvS'
    obtain ⟨hw, -⟩ := hσ.walls ⟨q, σ.family.mem_total_of_mem_part hq⟩ hq i β₀ hvS
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨hx, ht⟩, hs⟩ := h₁
    have hqT : timeParam q ∈ T := htime q (by
      rw [← ht, ← hs]
      exact hzO)
    have hbot : coordPart n q.1.1 (radialCoord k i) = 0 :=
      hσ.support ⟨q, σ.family.mem_total_of_mem_part hq⟩ hq _
        (by rw [hvS]; exact radialCoord_notMem i)
    have hqR := hbound q.1.1 q.1.2 q.2 (σ.family.mem_total_of_mem_part hq)
    have hq₂ : |coordPart n q.1.1 (radialCoord k i)| < c₂ := by rwa [hbot, abs_zero]
    have hoff : ∀ w ∈ β₀.walls j, movedMap F q (w.2.2, 0) = (w.2.2, 0) := fun w hw' ↦
      movedMap_eq_self_of_collar i hR hcol hqR hq₂
        fun s hs ↦ (hw.support j w hw' _ (notMem_range_linkCoord i hs)).2
    have hadd : (β₀.mapVec (movedMap F q)).addRadial k =
        (β₀.addRadial k).mapVec (movedMap F q) :=
      addRadial_mapVec _ β₀ (movedMap_eq_self_of_collar i hR hcol hqR hq₂ fun s hs ↦
        Pi.single_eq_of_ne (by rintro rfl; exact radialCoord_notMem i hs) _)
    rw [hadd] at hrep
    obtain ⟨r₀, hrep₀, rfl⟩ := hrep.exists_of_mapVec hoff
    let v₀ : ConfigValue X := mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r₀
    have hold : ((((z.1.1.1, q.1.2), q.2) : Point n a.len), v₀) ∈ coneSet i (strata σ β) :=
      ⟨_, ⟨(((coordPart n q.1.1, q.1.2), q.2), mkValue i.succ β₀),
        (hfolded _).2 ⟨q, hq, by rw [hvS]; exact hfixq, Prod.ext rfl hvS.symm⟩, β₀, rfl,
        r, hr, rfl⟩, j, e, rE, hE, pt, r₀, hrep₀, Prod.ext (Prod.ext hx rfl) rfl, rfl⟩
    have hzi' : codim v₀ ≤ i := (congrArg codim h₂).symm.trans_le hzi
    obtain ⟨p, hp, hfixp, hpz⟩ := (hfolded _).1
      ((hwidth i (((z.1.1.1, q.1.2), q.2), v₀) hqT hzi'
        (hzr.trans_le (min_le_left _ _))).2 hold)
    have hpx := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hpz
    have hpt := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hpz
    have hps := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hpz
    have hpv := congrArg Prod.snd hpz
    dsimp only at hpx hpt hps hpv
    obtain ⟨hchange, hmap, -, -⟩ := hover hp hq hvS hpt hps hrep.offset hr
      (hpx.symm.trans hx) (by rw [← hpx]; exact hzr.trans_le (min_le_right _ _))
    refine (hmove z).2 ⟨p, hp, hfixp, Prod.ext (Prod.ext (Prod.ext hpx ?_) (hs.trans hps)) ?_⟩
    · show z.1.1.2 = p.1.2 + timeChange F p
      rw [ht, hchange]
      exact congrArg (· + _) hpt
    · rw [h₂]
      unfold movedValue
      rw [hfixp, hmap, ← hpv]
      rfl

/-- **Moves by features keep configurations.** -/
theorem IsConfigPart.moveConfig (hkn : k ≤ n) (hσ : IsConfigPart σ β) (hΦ : IsConfigFeature n k Φ)
    (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) :
    IsConfigPart (Excision.moveConfig σ h) β := by
  have happ : ∀ p : Point n a.len, (F.apply p).1.1 = p.1.1 := fun p ↦ by rw [apply_eq hF]
  have hwalls : ∀ {p : Point n a.len} (hp : p ∈ σ.family.part β)
      (hmem : F.apply p ∈ (Excision.moveConfig σ h).family.total) (i : Fin k)
      (r : StratumRep X i.succ),
      value (Excision.moveConfig σ h) ⟨F.apply p, hmem⟩ = mkValue i.succ r →
        ∃ r₀, value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = mkValue i.succ r₀ ∧
          r.frame = r₀.frame ∧ r.walls = r₀.walls := fun {p} hp hmem i r hr ↦ by
    rw [value_moveConfig_apply h p (σ.family.mem_total_of_mem_part hp)] at hr
    unfold movedValue at hr
    obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq hr
    exact ⟨r₀, hr₀, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i j ↦ ?_, fun i i' q₀ hq₀ ↦ ?_,
    fun i q₀ hq₀ ↦ hσ.collar_moveConfig hkn hΦ hF h i hq₀⟩
  rotate_left 5
  · refine (hσ.regular_walls i j).comap F.homeo.symm.continuous ?_
    rintro ⟨⟨⟨q, f⟩, x⟩, o⟩ ⟨hq, r, hr, hf, hw⟩
    dsimp only at hq hr hf hw ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨r₀, hr₀, hf₀, hw₀⟩ := hwalls hp _ i r hr
    rw [show F.homeo.symm (F.apply p) = p from F.homeo.symm_apply_apply p]
    exact ⟨hp, r₀, hr₀, hf₀.symm.trans hf, hw₀ ▸ hw⟩
  · obtain ⟨O, T, hO, hqO, hT, hTbox, htime⟩ := exists_timeWindow hF hq₀
    obtain ⟨c, hc, htr⟩ := hσ.exists_translatedWidth i i' hT hTbox
    refine ⟨O, hO, hqO, c, hc, fun ⟨_, hmem⟩ ⟨p, hp, hpp⟩ hpO r hr ↦ ?_⟩
    subst hpp
    obtain ⟨r₀, hr₀, -, hw₀⟩ := hwalls hp hmem i r hr
    change timeParam (F.apply p) ∈ O at hpO
    rw [apply_eq hF] at hpO
    unfold IsTranslated
    rw [hw₀]
    exact htr ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp (htime p hpO) r₀ hr₀
  all_goals rintro ⟨_, hmem⟩ ⟨p, hp, rfl⟩
  all_goals
    have hv := value_moveConfig_apply h p (σ.family.mem_total_of_mem_part hp) hmem
  · rw [hv]
    show IsStandIn n _ (F.apply p).1.1
    rw [happ]
    exact hσ.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
  · intro y hy hfold
    rw [hv] at hy hfold
    have hfold' : foldedCoord y (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) =
        foldedCoord p.1.1 (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) :=
      hfold.trans (congrArg (fun w ↦ foldedCoord w _) (happ p))
    obtain ⟨hq, happly, hval⟩ := hσ.invariant_moveConfig hkn hΦ hF h
      ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp y hy hfold'
    have hq' : ((y, (F.apply p).1.2), (F.apply p).2) ∈ h.moveFamily.part β :=
      happly ▸ mem_image_of_mem _ hq
    refine ⟨hq', ?_⟩
    rw [hv, ← hval, ← value_moveConfig_apply h _ (σ.family.mem_total_of_mem_part hq)
      ((Excision.moveConfig σ h).family.mem_total_of_mem_part (mem_image_of_mem _ hq))]
    exact congrArg (value (Excision.moveConfig σ h)) (Subtype.ext happly.symm)
  · rw [hv]
    intro q hq
    show coordPart n (F.apply p).1.1 q = 0
    rw [happ]
    exact hσ.support ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp q hq
  · intro hpos j r hr
    rw [hv] at hpos hr
    exact hσ.frame_moveConfig hF h ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
      (fun q hq ↦ (hpos q hq).trans_eq (congrArg (fun w ↦ coordPart n w q) (happ p))) hr
  · intro i r hr
    obtain ⟨r₀, hr₀, hf₀, hw₀⟩ := hwalls hp hmem i r hr
    obtain ⟨hw, hrad⟩ := hσ.walls ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp i r₀ hr₀
    refine ⟨hw.congr hf₀ hw₀, ?_⟩
    rw [hw₀]
    exact hrad

/-- A configuration moved by a feature move is a configuration. -/
theorem IsConfig.moveConfig (hkn : k ≤ n) (hσ : IsConfig σ) (hΦ : IsConfigFeature n k Φ)
    (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) :
    IsConfig (Excision.moveConfig σ h) := fun β ↦ (hσ β).moveConfig hkn hΦ hF h

end CobordismSingularities.Structured.Excision
