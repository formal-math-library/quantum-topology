import Canon.CobordismSingularities.Proofs.Excision.CollarSegment
import Canon.CobordismSingularities.Proofs.Excision.ConfigMove
import Canon.CobordismSingularities.Proofs.Excision.ConfigSplit
import Canon.CobordismSingularities.Proofs.Excision.Slices

/-!
# Moves by features keep configurations

Near the heights of a configuration a move by a feature changes the time of a point by a function
of the time, the parameter and the feature, so it treats mirror copies alike and is constant over
the collar of each stratum: there the change and its derivative are those at the point of the
stratum below, and vanish on the directions of the link and the radial.  So the moved strata have
the moved collars, with uniform widths over compact times since the move has compact support.

## Main results

* `CobordismSingularities.Excision.IsConfig.moveConfig`: moved configurations are configurations.
* `CobordismSingularities.Excision.mem_moved_iff_mem_coneSet`: exact collars of moved points.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Generic (Move)
open CobordismSingularities.Generic (IsFeatureMove)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l m N : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : SingularityShape n k}

/-- The first `N` of a sequence. -/
def restrictCoords (N : ℕ) (y : ℕ → ℝ) : Fin N → ℝ := fun q ↦ y q

/-- Moving vectors by the derivative is linear. -/
def movedMap (F : Move n N (TopologicalSimplex l)) (q : Point n l) :
    Ambient n →ₗ[ℝ] Ambient n where
  toFun := movedVector F q
  map_add' e e' := by
    refine Prod.ext rfl ?_
    simp only [movedVector, show liftVector (e + e') = liftVector e + liftVector e' from
      (liftLinear n).map_add e e', map_add, Prod.snd_add]
    abel
  map_smul' c e := by
    refine Prod.ext rfl ?_
    simp only [movedVector, show liftVector (c • e) = c • liftVector e from
      (liftLinear n).map_smul c e, map_smul, Prod.smul_snd, smul_add, RingHom.id_apply]

/-- Two folds of a sequence, at fewer and at more radials, make one. -/
theorem fold_fold {c c' : ℕ} (hc : c ≤ c') (x : ℕ → ℝ) : fold c' (fold c x) = fold c' x := by
  funext p
  unfold fold
  split_ifs <;> first | rfl | exact abs_abs _ | omega

/-- The coordinates of a folded point are folded. -/
theorem coordPart_foldConfig (c : ℕ) (y : ℕ → ℝ) :
    coordPart n (foldConfig n c y) = fold c (coordPart n y) := by
  funext p
  simp [coordPart, foldConfig]

/-- A folded point has the stand-in of the point. -/
theorem isStandIn_foldConfig {j : ℕ} (hj : j ≤ n) (c : ℕ) {y : ℕ → ℝ} (h : IsStandIn n j y) :
    IsStandIn n j (foldConfig n c y) where
  tag := by simpa [foldConfig] using h.tag
  sphere := by
    refine Eq.trans (Finset.sum_congr rfl fun q hq ↦ ?_) h.sphere
    rw [foldConfig, if_pos (by have := Finset.mem_range.1 hq; omega)]
  rest q h₁ h₂ := by
    rw [foldConfig, if_pos h₂]
    exact h.rest q h₁ h₂

/-- The change of the time of a point by a move. -/
def timeChange (F : Move n N (TopologicalSimplex l)) (p : Point n l) : Fin n → ℝ :=
  (F.change ((restrictCoords N p.1.1, p.1.2), p.2)).2

/-- The first coordinates and the time of a point. -/
theorem projLinear_point (p : Point n l) :
    ((projLinear n N p.1, p.2) : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) =
      ((restrictCoords N p.1.1, p.1.2), p.2) :=
  rfl

section Change

variable {E : Type} {Φ : (Fin N → ℝ) → E} {σ : BordismFamily n m K a.len}
  {F : Move n N (TopologicalSimplex a.len)}

/-- A move by a feature moves a point by the change of its time alone. -/
theorem apply_eq (hF : IsFeatureMove Φ σ F) (p : Point n a.len) :
    F.apply p = ((p.1.1, p.1.2 + timeChange F p), p.2) := by
  rw [timeChange, ← projLinear_point]
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  by_cases hq : q < N <;> simp [Move.apply, inclLinear, hq, hF.change_fst]

/-- The derivative of a move by a feature changes times alone. -/
theorem fibreDeriv_fst (hF : IsFeatureMove Φ σ F)
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len)
    (u : (Fin N → ℝ) × (Fin n → ℝ)) : (fibreDeriv F.change q u).1 = 0 := by
  have hd : DifferentiableAt ℝ (fun e ↦ F.change (e, q.2)) q.1 :=
    (F.isSmoothAlongFibres.1 q trivial).differentiableAt (by simp)
  have h₁ := hd.hasFDerivAt.fst
  rw [show (fun e ↦ (F.change (e, q.2)).1) = fun _ ↦ 0 from funext fun e ↦ hF.change_fst _] at h₁
  exact congrArg (fun T ↦ T u) (h₁.unique (hasFDerivAt_const 0 q.1))

/-- The lift of a moved vector is the lift moved by the derivative of the move. -/
theorem liftVector_movedVector (hF : IsFeatureMove Φ σ F) (q : Point n a.len) (e : Ambient n) :
    liftVector (movedVector F q e) = F.tangentMap q (liftVector e) := by
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · by_cases hp : p < N <;>
      simp [movedVector, Move.tangentMap, liftVector, inclLinear, hp, fibreDeriv_fst hF]
  · simp [movedVector, Move.tangentMap, liftVector, inclLinear]

/-- A bound of the heights of the family, with room. -/
theorem exists_bound (hF : IsFeatureMove Φ σ F)
    (hN : CobordismLow.Generic.IsChartBound σ N) :
    ∃ R, (∀ y t s, (((y, t), s) : Point n a.len) ∈ σ.total → ‖restrictCoords N y‖ < R) ∧
      ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
        F.change ((x, t), s) = F.change ((x', t), s) := by
  obtain ⟨R, G, hR, hG⟩ := hF.factor
  refine ⟨R + 1, fun y t s hp ↦ (hR (restrictCoords N y, t) s ?_).trans_lt (lt_add_one R),
    fun x x' t s hx hx' h ↦ by rw [hG (x, t) s hx.le, hG (x', t) s hx'.le, h]⟩
  have he := inclPoint_projLinear (N := N) (p := (((y, t), s) : Point n a.len)) (hN.zero _ hp)
  rw [projLinear_point] at he
  exact he.symm ▸ hp

/-- Where nearby the features of two points agree, the move changes their times alike and has the
same derivative. -/
theorem change_eq_and_fibreDeriv_eq {R : ℝ}
    (hR : ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
      F.change ((x, t), s) = F.change ((x', t), s))
    {x x' : Fin N → ℝ} (hx : ‖x‖ < R) (hx' : ‖x'‖ < R)
    (hev : ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), Φ (x + u) = Φ (x' + u)) (t : Fin n → ℝ)
    (s : TopologicalSimplex a.len) :
    F.change ((x, t), s) = F.change ((x', t), s) ∧
      fibreDeriv F.change ((x, t), s) = fibreDeriv F.change ((x', t), s) := by
  refine ⟨hR x x' t s hx hx' (by simpa using hev.self_of_nhds), ?_⟩
  let δ : (Fin N → ℝ) × (Fin n → ℝ) := (x' - x, 0)
  have hto : Tendsto (fun e : (Fin N → ℝ) × (Fin n → ℝ) ↦ e.1 - x) (𝓝 (x, t)) (𝓝 0) := by
    have h := (continuous_fst.sub continuous_const).tendsto' (x, t) (0 : Fin N → ℝ) (sub_self x)
    exact h
  have hev' : (fun e ↦ F.change (e, s)) =ᶠ[𝓝 (x, t)] fun e ↦ F.change (e + δ, s) := by
    have hnear : ∀ᶠ e in 𝓝 (x, t), ‖e.1‖ < R ∧ ‖e.1 + (x' - x)‖ < R :=
      (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hx).and
        ((continuous_fst.add continuous_const).norm.continuousAt.eventually_lt continuousAt_const
          (by simpa using hx'))
    filter_upwards [hto.eventually hev, hnear] with e he ⟨h₁, h₂⟩
    rw [show e + δ = (e.1 + (x' - x), e.2) from Prod.ext rfl (add_zero _)]
    refine hR e.1 (e.1 + (x' - x)) e.2 s h₁ h₂ ?_
    rwa [add_sub_cancel, show x' + (e.1 - x) = e.1 + (x' - x) by abel] at he
  show fderiv ℝ (fun e ↦ F.change (e, s)) (x, t) = fderiv ℝ (fun e ↦ F.change (e, s)) (x', t)
  rw [hev'.fderiv_eq, fderiv_comp_add_right (f := fun e ↦ F.change (e, s)) δ,
    show (x, t) + δ = (x', t) from Prod.ext (add_sub_cancel _ _) (add_zero _)]

/-- Where nearby the feature does not change in a direction, the derivative of the move vanishes
on it. -/
theorem fibreDeriv_eq_zero {R : ℝ}
    (hR : ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
      F.change ((x, t), s) = F.change ((x', t), s))
    {x v : Fin N → ℝ} (hx : ‖x‖ < R) (hev : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (x + r • v) = Φ x)
    (t : Fin n → ℝ) (s : TopologicalSimplex a.len) :
    fibreDeriv F.change ((x, t), s) (v, 0) = 0 := by
  have hd : DifferentiableAt ℝ (fun e ↦ F.change (e, s)) (x, t) :=
    (F.isSmoothAlongFibres.1 ((x, t), s) trivial).differentiableAt (by simp)
  have hline : HasDerivAt (fun r : ℝ ↦ (x, t) + r • (v, (0 : Fin n → ℝ))) (v, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v, (0 : Fin n → ℝ))).const_add (x, t)
  have h₁ : HasDerivAt (fun r : ℝ ↦ F.change ((x, t) + r • (v, 0), s))
      (fderiv ℝ (fun e ↦ F.change (e, s)) (x, t) (v, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := fun e ↦ F.change (e, s)) 0 hd.hasFDerivAt hline
      (by simp)
  have h₂ : (fun r : ℝ ↦ F.change ((x, t) + r • (v, 0), s)) =ᶠ[𝓝 0]
      fun _ ↦ F.change ((x, t), s) := by
    have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ‖x + r • v‖ < R :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt.eventually_lt
        continuousAt_const (by simpa using hx)
    filter_upwards [hev, hnear] with r hr hn
    rw [show (x, t) + r • (v, (0 : Fin n → ℝ)) = (x + r • v, t) from
      Prod.ext rfl (by simp)]
    exact hR _ _ t s hn hx hr
  exact h₁.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h₂)

end Change

section Feature

variable {E : Type} {Φ : (Fin N → ℝ) → E}

/-- Two points with the same coordinates have features which agree nearby. -/
theorem IsConfigFeature.eventually_eq_of_coordPart (hΦ : IsConfigFeature n k Φ) {y y' : ℕ → ℝ}
    (h : coordPart n y = coordPart n y') :
    ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), Φ (restrictCoords N y + u) = Φ (restrictCoords N y' + u) := by
  refine Eventually.of_forall fun u ↦ ?_
  have key := hΦ.eq_of_fold (fun q ↦ y q + if hq : q < N then u ⟨q, hq⟩ else 0)
    (fun q ↦ y' q + if hq : q < N then u ⟨q, hq⟩ else 0) (congrArg _ (funext fun p ↦ by
      simp only [coordPart]
      exact congrArg (· + _) (congrFun h p :)))
  convert key using 2 <;> (funext q; simp [restrictCoords])

/-- Two points of a collar over one point of the stratum have features which agree nearby. -/
theorem IsConfigFeature.eventually_eq_of_collar (i : Fin k) {c : ℝ}
    (hc : ∀ y y' : ℕ → ℝ,
      (∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n y p = coordPart n y' p) →
        |coordPart n y (radialCoord k i)| < c → |coordPart n y' (radialCoord k i)| < c →
          Φ (fun q ↦ y q) = Φ (fun q ↦ y' q))
    {y y' : ℕ → ℝ}
    (h : ∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n y p = coordPart n y' p)
    (hr : |coordPart n y (radialCoord k i)| < c) (hr' : |coordPart n y' (radialCoord k i)| < c) :
    ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), Φ (restrictCoords N y + u) = Φ (restrictCoords N y' + u) := by
  let g : (Fin N → ℝ) → ℕ → ℝ := fun u q ↦ if hq : q < N then u ⟨q, hq⟩ else 0
  have hg : Continuous g := continuous_pi fun q ↦ by
    by_cases hq : q < N
    · simp only [g, dif_pos hq]; fun_prop
    · simp only [g, dif_neg hq]; fun_prop
  have hnear : ∀ z : ℕ → ℝ, |coordPart n z (radialCoord k i)| < c →
      ∀ᶠ u in 𝓝 (0 : Fin N → ℝ), |coordPart n (z + g u) (radialCoord k i)| < c := fun z hz ↦ by
    refine ((continuous_abs.comp ((continuous_apply (n + 2 + radialCoord k i)).comp
      (continuous_const.add hg))).continuousAt.eventually_lt continuousAt_const ?_)
    simpa [g, coordPart] using hz
  filter_upwards [hnear y hr, hnear y' hr'] with u h₁ h₂
  convert hc (y + g u) (y' + g u) (fun p hp ↦ ?_) h₁ h₂ using 2
  iterate 2 (funext q; simp [restrictCoords, g])
  exact congrArg (· + _) (h p hp)

/-- A feature does not change along a direction which vanishes at the coordinates of the stratum
of a collar. -/
theorem IsConfigFeature.eventually_eq_of_direction (i : Fin k) {c : ℝ}
    (hc : ∀ y y' : ℕ → ℝ,
      (∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n y p = coordPart n y' p) →
        |coordPart n y (radialCoord k i)| < c → |coordPart n y' (radialCoord k i)| < c →
          Φ (fun q ↦ y q) = Φ (fun q ↦ y' q))
    {y v : ℕ → ℝ} (h : ∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n v p = 0)
    (hr : |coordPart n y (radialCoord k i)| < c) :
    ∀ᶠ r in 𝓝 (0 : ℝ),
      Φ (restrictCoords N y + r • restrictCoords N v) = Φ (restrictCoords N y) := by
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), |coordPart n (y + r • v) (radialCoord k i)| < c := by
    have hcont : Continuous fun r : ℝ ↦ |coordPart n (y + r • v) (radialCoord k i)| := by
      simp only [coordPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    simpa [coordPart] using hr
  filter_upwards [hnear] with r h₁
  refine (hc (y + r • v) y (fun p hp ↦ ?_) h₁ hr :)
  have := h p hp
  simp only [coordPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this, mul_zero, add_zero]

end Feature

/-- Folding twice is folding once. -/
theorem foldConfig_foldConfig (c : ℕ) (y : ℕ → ℝ) :
    foldConfig n c (foldConfig n c y) = foldConfig n c y := by
  funext q
  by_cases hq : q < n + 2
  · simp [foldConfig, hq]
  · rw [foldConfig, if_neg hq, coordPart_foldConfig, fold_fold le_rfl, foldConfig, if_neg hq]

/-- A point in the orthant is folded. -/
theorem foldConfig_eq_self {c : ℕ} {y : ℕ → ℝ} (h : ∀ q < c, 0 ≤ coordPart n y q) :
    foldConfig n c y = y := by
  funext q
  by_cases hq : q < n + 2
  · simp [foldConfig, hq]
  · simp only [foldConfig, fold, if_neg hq]
    split_ifs with hc
    · rw [abs_of_nonneg (h _ hc), coordPart, Nat.add_sub_cancel' (not_lt.1 hq)]
    · rw [coordPart, Nat.add_sub_cancel' (not_lt.1 hq)]

/-- A linear map which fixes one vector carries its sum with a combination to its sum with the
combination of the images. -/
theorem map_fixed_add_sum {ι : Type} [Fintype ι] (T T' : Ambient n →ₗ[ℝ] Ambient n) (u : ℕ → ℝ)
    (h₀ : T (u, 0) = (u, 0)) (f : ι → Ambient n) (h₁ : ∀ r, T (f r) = T' (f r)) (w : ι → ℝ) :
    T (u + ∑ r, w r • (f r).1, ∑ r, w r • (f r).2) =
      (u + ∑ r, w r • (T' (f r)).1, ∑ r, w r • (T' (f r)).2) := by
  have hsum : ∀ g : ι → Ambient n, ((u + ∑ r, w r • (g r).1, ∑ r, w r • (g r).2) : Ambient n) =
      (u, 0) + ∑ r, w r • g r := fun g ↦
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hsum, hsum, map_add, map_sum, h₀]
  simp only [map_smul, h₁]

variable {σ : StructuredFamily (fieldStructure (configType X)) m K a}
  {F : Move n N (TopologicalSimplex a.len)} {β : Fin m} {E : Type} {Φ : (Fin N → ℝ) → E}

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

/-- Points with one fold have one change of times. -/
theorem timeChange_eq_of_fold {R : ℝ}
    (hR : ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
      F.change ((x, t), s) = F.change ((x', t), s))
    (hΦ : IsConfigFeature n k Φ) {y y' : ℕ → ℝ} {t : Fin n → ℝ} {s : TopologicalSimplex a.len}
    (hy : ‖restrictCoords N y‖ < R) (hy' : ‖restrictCoords N y'‖ < R) {c : ℕ} (hc : c ≤ k)
    (hfold : fold c (coordPart n y) = fold c (coordPart n y')) :
    timeChange F ((y, t), s) = timeChange F ((y', t), s) :=
  congrArg Prod.snd (hR _ _ t s hy hy' (hΦ.eq_of_fold y y' (by
    rw [← fold_fold hc (coordPart n y), ← fold_fold hc (coordPart n y'), hfold])))

/-- The strata of a moved part are the folded points moved. -/
theorem mem_strata_moveConfig_iff (hkn : k ≤ n) (hσ : IsConfigPart σ β)
    (hΦ : IsConfigFeature n k Φ) (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1)
    (z : Point n a.len × ConfigValue X) :
    z ∈ strata (moveConfig σ h) β ↔ ∃ (p : Point n a.len) (hp : p ∈ σ.family.part β),
      foldConfig n (k - codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) p.1.1 = p.1.1 ∧
        z = (((coordPart n p.1.1, p.1.2 + timeChange F p), p.2),
          movedValue F p (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) := by
  obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
  have hmem : ∀ p hp, (((foldedCoord (F.apply p).1.1
      (value σ ⟨p, σ.family.mem_total_of_mem_part (β := β) hp⟩), (F.apply p).1.2), (F.apply p).2),
        movedValue F p (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) ∈
      strata (moveConfig σ h) β := fun p hp ↦ by
    refine ⟨F.apply p, mem_image_of_mem _ hp, ?_⟩
    rw [value_moveConfig_apply h p (σ.family.mem_total_of_mem_part hp)]
    rfl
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
      exact timeChange_eq_of_fold hR hΦ (hbound _ _ _ (σ.family.mem_total_of_mem_part hp))
        (hbound _ _ _ (σ.family.mem_total_of_mem_part hq)) (Nat.sub_le k (codim v))
        (by rw [coordPart_foldConfig, fold_fold le_rfl])
    · exact Prod.ext rfl (funext fun d ↦ congrArg
        (fun y ↦ movedVector F ((y, p.1.2), p.2) (v.2 d)) (foldConfig_foldConfig _ _).symm)
  · rintro ⟨p, hp, hfold, rfl⟩
    have key := hmem p hp
    generalize hv : value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = v at hfold key ⊢
    rw [apply_eq hF] at key
    rw [show coordPart n p.1.1 = foldedCoord p.1.1 v from
      (congrArg (coordPart n) hfold).symm.trans (coordPart_foldConfig _ _)]
    exact key

/-- **Moved vectors over a collar.** Over a point of the stratum a move carries a vector of the
cone to the same combination of the moved frame. -/
theorem movedVector_cone (i : Fin k) {c R : ℝ}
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
    (hr' : |coordPart n q.1.1 (radialCoord k i)| < c) {ι : Type} [Fintype ι] (b : ℝ)
    (v : ℕ → ℝ) (w : ι → ℝ) (f : ι → Ambient n) :
    movedVector F p (Pi.single (radialCoord k i) b + linkEmb k i v + ∑ r, w r • (f r).1,
        ∑ r, w r • (f r).2) =
      (Pi.single (radialCoord k i) b + linkEmb k i v + ∑ r, w r • (movedVector F q (f r)).1,
        ∑ r, w r • (movedVector F q (f r)).2) := by
  have hD : fibreDeriv F.change (projLinear n N p.1, p.2) =
      fibreDeriv F.change (projLinear n N q.1, q.2) := by
    rw [projLinear_point, projLinear_point, ht, hs]
    exact (change_eq_and_fibreDeriv_eq hR hp hq
      (IsConfigFeature.eventually_eq_of_collar i hc h hr hr') p.1.2 p.2).2
  have h₀ : movedMap F p (Pi.single (radialCoord k i) b + linkEmb k i v, 0) =
      (Pi.single (radialCoord k i) b + linkEmb k i v, 0) := by
    refine Prod.ext rfl ?_
    let e : Ambient n := (Pi.single (radialCoord k i) b + linkEmb k i v, 0)
    have hy : ∀ r ∈ stratumCoords k ((i : ℕ) + 1), coordPart n (liftVector e).1 r = 0 :=
      fun r hr ↦ by
        have hne : r ≠ radialCoord k i := fun e ↦ radialCoord_notMem i (e ▸ hr)
        simp [e, liftVector, coordPart, Pi.single_eq_of_ne hne, linkEmb_eq_zero i v hr]
    have h0 := fibreDeriv_eq_zero hR hp
      (IsConfigFeature.eventually_eq_of_direction i hc hy hr) p.1.2 p.2
    show (0 : Fin n → ℝ) + (fibreDeriv F.change (projLinear n N p.1, p.2)
      (projLinear n N (liftVector e))).2 = 0
    rw [zero_add, projLinear_point]
    exact congrArg Prod.snd h0
  refine map_fixed_add_sum (movedMap F p) (movedMap F q) _ h₀ f (fun r ↦ ?_) w
  exact Prod.ext rfl (congrArg
    (fun T : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) ↦
      (f r).2 + (T (projLinear n N (liftVector (f r)))).2) hD)

/-- A move carries independent tangent vectors at a point in the orthant, as a value, to such
vectors at the moved point. -/
theorem frame_movedValue {θ : BordismFamily n m K a.len} (hF : IsFeatureMove Φ θ F)
    (h : F.Fits θ) {p : Point n a.len} (hp : p ∈ θ.total) (v : ConfigValue X)
    (hpos : ∀ q < k - codim v, 0 ≤ coordPart n p.1.1 q)
    (hli : LinearIndependent ℝ (fun d : Fin (n - codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _))))
    (hd : ∀ d : Fin n, liftVector (v.2 d) ∈ verticalTangent θ.total p ∧
      (n - codim v ≤ d → v.2 d = 0)) :
    LinearIndependent ℝ (fun d : Fin (n - codim v) ↦
        (movedValue F p v).2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, liftVector ((movedValue F p v).2 d) ∈
          verticalTangent h.moveFamily.total (F.apply p) ∧
        (n - codim v ≤ d → (movedValue F p v).2 d = 0) := by
  have hval : ∀ d, (movedValue F p v).2 d = movedMap F p (v.2 d) :=
    fun d ↦ congrArg (fun y ↦ movedVector F ((y, p.1.2), p.2) (v.2 d)) (foldConfig_eq_self hpos)
  have hinj : LinearMap.ker (movedMap F p) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun e e' he ↦ ?_
    have h₁ := congrArg liftVector he
    change liftVector (movedVector F p e) = liftVector (movedVector F p e') at h₁
    rw [liftVector_movedVector hF, liftVector_movedVector hF] at h₁
    have h₂ := F.tangentMap_injective p h₁
    refine Prod.ext (funext fun r ↦ ?_) (congrArg Prod.snd h₂ :)
    simpa [liftVector] using congrFun (congrArg Prod.fst h₂) (n + 2 + r)
  refine ⟨?_, fun d ↦ ⟨?_, fun hd' ↦ ?_⟩⟩
  · simp only [hval]
    exact hli.map' _ hinj
  · rw [hval]
    show liftVector (movedVector F p (v.2 d)) ∈ _
    rw [liftVector_movedVector hF, h.total_moveFamily,
      ← F.map_verticalTangent h.chart.zero h.chart.total hp]
    exact Submodule.mem_map_of_mem (hd d).1
  · rw [hval, (hd d).2 hd', map_zero]

/-- Points with one fold have one moved value. -/
theorem movedValue_eq_of_fold {R : ℝ}
    (hR : ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
      F.change ((x, t), s) = F.change ((x', t), s))
    (hΦ : IsConfigFeature n k Φ) {y y' : ℕ → ℝ} {t : Fin n → ℝ} {s : TopologicalSimplex a.len}
    (v : ConfigValue X)
    (hy : ‖restrictCoords N (foldConfig n (k - codim v) y)‖ < R)
    (hy' : ‖restrictCoords N (foldConfig n (k - codim v) y')‖ < R)
    (hfold : fold (k - codim v) (coordPart n y) = fold (k - codim v) (coordPart n y')) :
    movedValue F ((y, t), s) v = movedValue F ((y', t), s) v := by
  have hD := (change_eq_and_fibreDeriv_eq hR hy hy'
    (hΦ.eventually_eq_of_coordPart (y := foldConfig n (k - codim v) y)
      (y' := foldConfig n (k - codim v) y')
      (by rw [coordPart_foldConfig, coordPart_foldConfig, hfold])) t s).2
  exact Prod.ext rfl (funext fun d ↦ Prod.ext rfl (congrArg
    (fun T : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) ↦
      (v.2 d).2 + (T (projLinear n N (liftVector (v.2 d)))).2) hD))

/-- Points of a family with one fold move alike and have one moved value. -/
theorem apply_and_movedValue_eq_of_fold {θ : BordismFamily n m K a.len}
    (hΦ : IsConfigFeature n k Φ) (hF : IsFeatureMove Φ θ F) (h : F.Fits θ) (v : ConfigValue X)
    {y y' : ℕ → ℝ} {t : Fin n → ℝ} {s : TopologicalSimplex a.len}
    (hy : ((y, t), s) ∈ θ.total) (hy' : ((y', t), s) ∈ θ.total)
    (hy₁ : ((foldConfig n (k - codim v) y, t), s) ∈ θ.total)
    (hy₁' : ((foldConfig n (k - codim v) y', t), s) ∈ θ.total)
    (hfold : fold (k - codim v) (coordPart n y) = fold (k - codim v) (coordPart n y')) :
    F.apply ((y, t), s) = ((y, (F.apply ((y', t), s)).1.2), (F.apply ((y', t), s)).2) ∧
      movedValue F ((y, t), s) v = movedValue F ((y', t), s) v := by
  obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
  refine ⟨?_, movedValue_eq_of_fold hR hΦ v (hbound _ _ _ hy₁) (hbound _ _ _ hy₁') hfold⟩
  rw [apply_eq hF, apply_eq hF ((y', t), s)]
  exact congrArg (fun w ↦ (((y, t + w), s) : Point n a.len))
    (timeChange_eq_of_fold hR hΦ (hbound _ _ _ hy) (hbound _ _ _ hy') (Nat.sub_le k (codim v))
      hfold)

/-- **Moved collars.** Let `S` be folded points with values, given by a relation, and exact
collars of a width over the support of a move by a feature and over `T`.  The moved points with
moved values have exact collars over the interior of `T` within this width and the feature's. -/
theorem mem_moved_iff_mem_coneSet (i : Fin k) {R c₁ c₂ : ℝ}
    (hR : ∀ (x x' : Fin N → ℝ) t s, ‖x‖ < R → ‖x'‖ < R → Φ x = Φ x' →
      F.change ((x, t), s) = F.change ((x', t), s))
    (hcol : ∀ y y' : ℕ → ℝ,
      (∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n y p = coordPart n y' p) →
        |coordPart n y (radialCoord k i)| < c₂ → |coordPart n y' (radialCoord k i)| < c₂ →
          Φ (fun q ↦ y q) = Φ (fun q ↦ y' q))
    {Kt T : Set ((Fin n → ℝ) × TopologicalSimplex a.len)}
    (hsupp : ∀ q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len,
      (q.1.2, q.2) ∉ Kt → F.change q = 0)
    {Old : Point n a.len → ConfigValue X → Prop}
    (hbound : ∀ p v, Old p v → ‖restrictCoords N p.1.1‖ < R)
    (hbot : ∀ p v, Old p v → codim v = (i : ℕ) + 1 → coordPart n p.1.1 (radialCoord k i) = 0)
    {S S' : Set (Point n a.len × ConfigValue X)}
    (hS : ∀ z, z ∈ S ↔ ∃ p v, Old p v ∧ foldConfig n (k - codim v) p.1.1 = p.1.1 ∧
      z = (((coordPart n p.1.1, p.1.2), p.2), v))
    (hS' : ∀ z, z ∈ S' ↔ ∃ p v, Old p v ∧ foldConfig n (k - codim v) p.1.1 = p.1.1 ∧
      z = (((coordPart n p.1.1, p.1.2 + timeChange F p), p.2), movedValue F p v))
    (hwidth : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 ∈ T ∪ Kt → codim z.2 ≤ i →
      z.1.1.1 (radialCoord k i) < c₁ → (z ∈ S ↔ z ∈ coneSet i S))
    {z : Point n a.len × ConfigValue X} (hzO : timeParam z.1 ∈ interior T) (hzi : codim z.2 ≤ i)
    (hz₁ : z.1.1.1 (radialCoord k i) < c₁) (hz₂ : z.1.1.1 (radialCoord k i) < c₂) :
    z ∈ S' ↔ z ∈ coneSet i S' := by
  have htime : ∀ p : Point n a.len,
      (p.1.2 + timeChange F p, p.2) ∈ interior T → timeParam p ∈ T ∪ Kt := fun p hp ↦ by
    by_cases hK : (p.1.2, p.2) ∈ Kt
    · exact Or.inr hK
    · refine Or.inl (interior_subset ?_)
      have h0 : timeChange F p = 0 :=
        congrArg Prod.snd (hsupp ((restrictCoords N p.1.1, p.1.2), p.2) hK)
      rw [h0, add_zero] at hp
      exact hp
  -- over a point of the stratum: same stratum coordinates, small radials, same change of time
  have hover : ∀ {p q : Point n a.len} {v vS : ConfigValue X}, Old p v → Old q vS →
      codim vS = (i : ℕ) + 1 →
      q.1.2 = p.1.2 → q.2 = p.2 → ∀ (xE : ℕ → ℝ) (r : ℝ), 0 ≤ r →
      coordPart n p.1.1 = Pi.single (radialCoord k i) r + linkEmb k i xE + coordPart n q.1.1 →
      coordPart n p.1.1 (radialCoord k i) < c₂ →
      timeChange F p = timeChange F q ∧ ∀ {ι : Type} [Fintype ι] (b : ℝ) (v : ℕ → ℝ) (w : ι → ℝ)
        (f : ι → Ambient n),
        movedVector F p (Pi.single (radialCoord k i) b + linkEmb k i v + ∑ r, w r • (f r).1,
          ∑ r, w r • (f r).2) =
        (Pi.single (radialCoord k i) b + linkEmb k i v + ∑ r, w r • (movedVector F q (f r)).1,
          ∑ r, w r • (movedVector F q (f r)).2) := by
    intro p q v vS hp hq hj ht hs xE r hr hx hlt
    have hbot' := hbot q vS hq hj
    have hrel : ∀ s ∈ stratumCoords k ((i : ℕ) + 1),
        coordPart n p.1.1 s = coordPart n q.1.1 s := fun s hs ↦ by
      have hne : s ≠ radialCoord k i := fun e ↦ radialCoord_notMem i (e ▸ hs)
      rw [hx]
      simp [Pi.single_eq_of_ne hne, linkEmb_eq_zero i xE hs]
    have hp₂ : |coordPart n p.1.1 (radialCoord k i)| < c₂ := by
      rwa [abs_of_nonneg]
      rw [hx]
      simp [linkEmb_radialCoord, hbot', hr]
    have hq₂ : |coordPart n q.1.1 (radialCoord k i)| < c₂ := by
      rw [hbot', abs_zero]
      exact (abs_nonneg _).trans_lt hp₂
    have hpR := hbound p v hp
    have hqR := hbound q vS hq
    refine ⟨?_, fun b v w f ↦ movedVector_cone i hR hcol ht hs hpR hqR hrel hp₂ hq₂ b v w f⟩
    have he := (change_eq_and_fibreDeriv_eq hR hpR hqR
      (IsConfigFeature.eventually_eq_of_collar i hcol hrel hp₂ hq₂) p.1.2 p.2).1
    refine (congrArg Prod.snd he).trans ?_
    show (F.change ((restrictCoords N q.1.1, p.1.2), p.2)).2 = timeChange F q
    rw [← ht, ← hs]
    rfl
  constructor
  · intro hz
    obtain ⟨p, v, hp, hfix, rfl⟩ := (hS' z).1 hz
    have hold : ((((coordPart n p.1.1, p.1.2), p.2) : Point n a.len), v) ∈ S :=
      (hS _).2 ⟨p, v, hp, hfix, rfl⟩
    obtain ⟨zS, hzS, lab, hlab, j, zE, hE, r, hr, h₁, h₂, h₃⟩ :=
      (hwidth (((coordPart n p.1.1, p.1.2), p.2), v) (htime p hzO) hzi hz₁).1 hold
    obtain ⟨q, vS, hq, hfixq, rfl⟩ := (hS zS).1 hzS
    have hjS : codim vS = (i : ℕ) + 1 := by
      show ((vS.1.ofTopology.1 : Fin (k + 1)) : ℕ) = _
      rw [show vS.1.ofTopology = _ from hlab]
      rfl
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨hx, ht⟩, hs⟩ := h₁
    obtain ⟨hchange, hvec⟩ := hover hp hq hjS ht.symm hs.symm _ r hr hx hz₂
    refine ⟨_, (hS' _).2 ⟨q, vS, hq, hfixq, rfl⟩, lab, hlab, j, zE, hE, r, hr,
      Prod.ext (Prod.ext hx ?_) hs, h₂, fun d ↦ ?_⟩
    · show p.1.2 + timeChange F p = q.1.2 + timeChange F q
      rw [hchange]
      exact congrArg (· + _) ht
    · have hd := h₃ d
      have hfixd : (movedValue F p v).2 d = movedVector F p (v.2 d) :=
        congrArg (fun y ↦ movedVector F ((y, p.1.2), p.2) (v.2 d)) hfix
      show if hd : (d : ℕ) < n - (j : ℕ) then
        IsConeVector X i lab j zE.1.1 _ ⟨d, hd⟩ ((movedValue F p v).2 d)
        else (movedValue F p v).2 d = 0
      rw [hfixd]
      split_ifs with hdj
      · rw [dif_pos hdj] at hd
        obtain ⟨zv, hzv, hzx, hzd, b, w, hb, he⟩ := hd
        refine ⟨zv, hzv, hzx, hzd, b, w, hb, ?_⟩
        show movedVector F p (v.2 d) = _
        rw [show v.2 d = _ from he]
        refine (hvec b _ (fun s ↦ w s) _).trans ?_
        simp only [movedValue, hfixq]
      · rw [dif_neg hdj] at hd
        show movedVector F p (v.2 d) = 0
        rw [show v.2 d = 0 from hd]
        exact map_zero (movedMap F p)
  · rintro ⟨zS, hzS, lab, hlab, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    obtain ⟨q, vS, hq, hfixq, rfl⟩ := (hS' zS).1 hzS
    have hjS : codim vS = (i : ℕ) + 1 := by
      show ((vS.1.ofTopology.1 : Fin (k + 1)) : ℕ) = _
      rw [show vS.1.ofTopology = _ from hlab]
      rfl
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨hx, ht⟩, hs⟩ := h₁
    -- the vectors before the move
    have hexists : ∀ d : Fin n, ∃ e : Ambient n, if hd : (d : ℕ) < n - (j : ℕ) then
        IsConeVector X i lab j zE.1.1 vS.2 ⟨d, hd⟩ e ∧
          ∀ p v, Old p v → p.1.2 = q.1.2 → p.2 = q.2 →
            coordPart n p.1.1 = z.1.1.1 → movedVector F p e = z.2.2 d
        else e = 0 ∧ z.2.2 d = 0 := fun d ↦ by
      have hd := h₃ d
      by_cases hdj : (d : ℕ) < n - (j : ℕ)
      · simp only [dif_pos hdj] at hd ⊢
        obtain ⟨zv, hzv, hzx, hzd, b, w, hb, he⟩ := hd
        refine ⟨(Pi.single (radialCoord k i) b + linkEmb k i zv.1.2.1 +
            ∑ s, w s • (vS.2 (s.castLE (Nat.sub_le _ _))).1,
          ∑ s, w s • (vS.2 (s.castLE (Nat.sub_le _ _))).2),
          ⟨zv, hzv, hzx, hzd, b, w, hb, rfl⟩, fun p v hp hpt hps hpx ↦ ?_⟩
        rw [he]
        refine ((hover hp hq hjS hpt.symm hps.symm _ r hr (hpx.trans hx)
          (by rw [hpx]; exact hz₂)).2 b _ (fun s ↦ w s) _).trans ?_
        simp only [movedValue, hfixq]
      · simp only [dif_neg hdj] at hd ⊢
        exact ⟨0, rfl, hd⟩
    choose e he using hexists
    have hold : ((((z.1.1.1, q.1.2), q.2) : Point n a.len), ((z.2.1, e) : ConfigValue X)) ∈
        coneSet i S := by
      refine ⟨(((coordPart n q.1.1, q.1.2), q.2), vS),
        (hS _).2 ⟨q, vS, hq, hfixq, rfl⟩, lab, hlab, j, zE, hE, r, hr,
        Prod.ext (Prod.ext hx rfl) rfl, h₂, fun d ↦ ?_⟩
      have hd := he d
      by_cases hdj : (d : ℕ) < n - (j : ℕ)
      · simp only [dif_pos hdj] at hd ⊢
        exact hd.1
      · simp only [dif_neg hdj] at hd ⊢
        exact hd.1
    have hqT' : timeParam q ∈ T ∪ Kt := htime q (by
      rw [← ht, ← hs]
      exact hzO)
    obtain ⟨p, v, hp, hfixp, hpz⟩ := (hS _).1
      ((hwidth (((z.1.1.1, q.1.2), q.2), (z.2.1, e)) hqT' hzi hz₁).2 hold)
    have hpx := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hpz
    have hpt := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hpz
    have hps := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hpz
    have hpl := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.2.1) hpz
    have hpf := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.2.2) hpz
    dsimp only at hpx hpt hps hpl hpf
    refine (hS' z).2 ⟨p, v, hp, hfixp,
      Prod.ext (Prod.ext (Prod.ext hpx ?_) (hs.trans hps)) (Prod.ext hpl ?_)⟩
    · show z.1.1.2 = p.1.2 + timeChange F p
      rw [ht, (hover hp hq hjS hpt hps _ r hr (hpx.symm.trans hx)
        (by rw [← hpx]; exact hz₂)).1]
      exact congrArg (· + _) hpt
    · funext d
      show z.2.2 d = movedVector F ((foldConfig n (k - codim v) p.1.1, p.1.2), p.2) (v.2 d)
      rw [hfixp, show v.2 d = e d from (congrFun hpf d).symm]
      have hd := he d
      by_cases hdj : (d : ℕ) < n - (j : ℕ)
      · simp only [dif_pos hdj] at hd
        exact (hd.2 p v hp hpt.symm hps.symm hpx.symm).symm
      · simp only [dif_neg hdj] at hd
        rw [hd.1, hd.2]
        exact (map_zero (movedMap F p)).symm

/-- Moved parts have exact collars. -/
theorem IsConfigPart.collar_moveConfig (hkn : k ≤ n) (hσ : IsConfigPart σ β)
    (hΦ : IsConfigFeature n k Φ) (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) (i : Fin k)
    {q₀ : (Fin n → ℝ) × TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
      timeParam z.1 ∈ O → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata (moveConfig σ h) β ↔ z ∈ coneSet i (strata (moveConfig σ h) β)) := by
  obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
  obtain ⟨Kt, hKt, hKbox, hsupp⟩ := hF.support
  obtain ⟨T, hT, hqT, hTbox⟩ := exists_compact_subset σ.family.intervals.isOpen_box hq₀
  obtain ⟨c₁, hc₁, hwidth⟩ := hσ.exists_collarWidth (hT.union hKt) (union_subset hTbox hKbox)
  obtain ⟨c₂, hc₂, hcol⟩ := hΦ.eq_of_collar i
  refine ⟨interior T, isOpen_interior, hqT, min c₁ c₂, lt_min hc₁ hc₂, fun z hzO hzi hzr ↦
    mem_moved_iff_mem_coneSet i hR hcol hsupp
      (Old := fun p v ↦ ∃ hp : p ∈ σ.family.part β,
        value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = v)
      (fun p _ ⟨hp, _⟩ ↦ hbound _ _ _ (σ.family.mem_total_of_mem_part hp))
      (fun p v ⟨hp, hv⟩ hj ↦ hσ.support ⟨p, _⟩ hp _
        (by rw [hv, hj]; exact radialCoord_notMem i))
      (fun z ↦ (hσ.mem_strata_iff_folded hkn z).trans
        ⟨fun ⟨p, hp, hf, he⟩ ↦ ⟨p, _, ⟨hp, rfl⟩, hf, he⟩,
          fun ⟨p, _, ⟨hp, rfl⟩, hf, he⟩ ↦ ⟨p, hp, hf, he⟩⟩)
      (fun z ↦ (mem_strata_moveConfig_iff hkn hσ hΦ hF h z).trans
        ⟨fun ⟨p, hp, hf, he⟩ ↦ ⟨p, _, ⟨hp, rfl⟩, hf, he⟩,
          fun ⟨p, _, ⟨hp, rfl⟩, hf, he⟩ ↦ ⟨p, hp, hf, he⟩⟩)
      (fun z hz hzi hzr ↦ hwidth i z hz hzi hzr) hzO hzi (hzr.trans_le (min_le_left _ _))
      (hzr.trans_le (min_le_right _ _))⟩

/-- **Moves by features keep configurations.** -/
theorem IsConfigPart.moveConfig (hkn : k ≤ n) (hσ : IsConfigPart σ β) (hΦ : IsConfigFeature n k Φ)
    (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) :
    IsConfigPart (Excision.moveConfig σ h) β := by
  have happ : ∀ p : Point n a.len, (F.apply p).1.1 = p.1.1 := fun p ↦ by rw [apply_eq hF]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun i q₀ hq₀ ↦ hσ.collar_moveConfig hkn hΦ hF h i hq₀⟩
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
    obtain ⟨hq, hqv⟩ := hσ.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp y hy hfold'
    obtain ⟨hq₁, -⟩ := hσ.exists_foldConfig hkn hq
    obtain ⟨hp₁, -⟩ := hσ.exists_foldConfig hkn hp
    rw [hqv] at hq₁
    obtain ⟨happly, hval⟩ := apply_and_movedValue_eq_of_fold hΦ hF h _
      (σ.family.mem_total_of_mem_part hq) (σ.family.mem_total_of_mem_part hp)
      (σ.family.mem_total_of_mem_part hq₁) (σ.family.mem_total_of_mem_part hp₁) hfold'
    have hq' : ((y, (F.apply p).1.2), (F.apply p).2) ∈ h.moveFamily.part β :=
      happly ▸ mem_image_of_mem _ hq
    refine ⟨hq', ?_⟩
    exact (congrArg (value (Excision.moveConfig σ h)) (Subtype.ext happly.symm)).trans
      ((value_moveConfig_apply h _ (σ.family.mem_total_of_mem_part hq)
        ((Excision.moveConfig σ h).family.mem_total_of_mem_part (mem_image_of_mem _ hq))).trans
        ((congrArg (movedValue F _) hqv).trans (hval.trans hv.symm)))
  · rw [hv]
    intro q hq
    show coordPart n (F.apply p).1.1 q = 0
    rw [happ]
    exact hσ.support ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp q hq
  · intro hpos
    rw [hv] at hpos ⊢
    have hpos' := fun q hq ↦
      (hpos q hq).trans_eq (congrArg (fun w ↦ coordPart n w q) (happ p))
    obtain ⟨hli, hd⟩ := hσ.frame ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp hpos'
    exact frame_movedValue hF h (σ.family.mem_total_of_mem_part hp)
      (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) hpos' hli hd

/-- A configuration moved by a feature move is a configuration. -/
theorem IsConfig.moveConfig (hkn : k ≤ n) (hσ : IsConfig σ) (hΦ : IsConfigFeature n k Φ)
    (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) :
    IsConfig (Excision.moveConfig σ h) := fun β ↦ (hσ β).moveConfig hkn hΦ hF h

end CobordismSingularities.Excision
