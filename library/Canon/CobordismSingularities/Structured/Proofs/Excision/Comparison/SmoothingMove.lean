import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.SmoothedTuple
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.SmoothingInputs
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.SmoothingPoints

/-!
# The moves of configurations along a smoothing of their doubles

For a smoothing of the doubles of a family of configurations the members along it, the feet, the
inverses of the feet and their derivatives are a family of moves of configurations over the
simplex times the interval, which moves nothing at time `0` and over the faces where the doubles
are kept.  So a roomy family which is smooth over some faces has moves to a roomy one whose
members come from tuples of disjoint bordisms, fixed over these faces.

## Main results

* `IsDoubleSmoothing.isConfigMove`, `IsDoubleSmoothing.fixed`.
* `IsConfigFamily.exists_configMove`.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart liftVector IsStandIn chartBox isOpen_chartBox fold
  timeBox chartIncl)
open CobordismSingularities.Generic (InLevel)
open CobordismSingularities.StrataSmoothing (StrataCoords foot IsFootFamily IsFootInverse
  radialIndex)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l M : ℕ}

/-- The part below a stratum is the projection in coordinates. -/
theorem belowPoint_inclLinear (hk : k ≤ M) (i : Fin k) (x : (Fin M → ℝ) × (Fin n → ℝ)) :
    belowPoint n k ((i : ℕ) + 1) (inclLinear n M x) =
      inclLinear n M ((configCoords n hk).proj i.succ x) := by
  classical
  rw [belowPoint_apply, configCoords_proj, inclLinear_eq, inclLinear_eq]
  refine Prod.ext (funext fun p ↦ ?_) rfl
  simp only [Set.indicator_apply, CobordismSingularities.Excision.mem_stratumCoords_iff_inLevel,
    Fin.val_succ]
  by_cases hp : p < M
  · simp [extendZero, hp, Generic.levelProj_fst]
  · simp [extendZero, hp]

/-- The coordinates of the part below a stratum. -/
theorem projLinear_belowPoint (hk : k ≤ M) (i : Fin k) (w : Ambient n) :
    projLinear n M (belowPoint n k ((i : ℕ) + 1) w) =
      (configCoords n hk).proj i.succ (projLinear n M w) := by
  classical
  rw [belowPoint_apply, configCoords_proj]
  refine Prod.ext (funext fun p ↦ ?_) rfl
  simp [projLinear, Generic.levelProj_fst, Set.indicator_apply,
    CobordismSingularities.Excision.mem_stratumCoords_iff_inLevel]

/-- The radial coordinate of a point given by coordinates. -/
theorem inclLinear_radialCoord (hk : k ≤ M) (i : Fin k) (x : (Fin M → ℝ) × (Fin n → ℝ)) :
    (inclLinear n M x).1 (radialCoord k i) = (configCoords n hk).radial i x := by
  rw [configCoords_radial, inclLinear_eq]
  exact CobordismSingularities.Generic.extendZero_val x.1 (radialIndex hk i)

/-- The radial coordinate of the coordinates of a point. -/
theorem radial_projLinear (hk : k ≤ M) (i : Fin k) (w : Ambient n) :
    (configCoords n hk).radial i (projLinear n M w) = w.1 (radialCoord k i) := by
  rw [configCoords_radial]
  rfl

/-- The radial unit vector in coordinates. -/
theorem projLinear_single (hk : k ≤ M) (i : Fin k) (a : ℝ) :
    projLinear n M ((Pi.single (radialCoord k i) a, 0) : Ambient n) =
        a • (configCoords n hk).dir i ∧
      inclLinear n M (a • (configCoords n hk).dir i) = (Pi.single (radialCoord k i) a, 0) := by
  have hdir : (configCoords n hk).dir i =
      ((Pi.single (radialIndex hk i) 1, 0) : (Fin M → ℝ) × (Fin n → ℝ)) := rfl
  have hlt : radialCoord k (i : ℕ) < M := (radialIndex hk i).isLt
  refine ⟨?_, ?_⟩
  · rw [hdir]
    refine Prod.ext (funext fun p ↦ ?_) (by simp [projLinear])
    rcases eq_or_ne p (radialIndex hk i) with rfl | hp
    · simp [projLinear, radialIndex]
    · have : (p : ℕ) ≠ radialCoord k i := fun h ↦ hp (Fin.ext h)
      simp [projLinear, hp, this]
  · rw [hdir, inclLinear_eq]
    refine Prod.ext (funext fun p ↦ ?_) (by simp)
    by_cases hp : p < M
    · rcases eq_or_ne p (radialCoord k i) with rfl | hp'
      · simp [extendZero, hp, radialIndex]
      · have : (⟨p, hp⟩ : Fin M) ≠ radialIndex hk i := fun h ↦ hp' (congrArg Fin.val h)
        simp [extendZero, hp, hp', this]
    · simp [extendZero, hp, show p ≠ radialCoord k i by omega]

/-- A lifted vector of the coordinates of the double. -/
theorem liftVector_inclLinear (u : (Fin M → ℝ) × (Fin n → ℝ)) :
    liftVector (inclLinear n M u) = inclLinear n (n + 2 + M) (chartIncl n M u) := by
  refine Prod.ext (funext fun p ↦ ?_) (by simp [inclLinear, chartIncl, liftVector])
  by_cases hp : p < n + 2
  · simp [inclLinear, chartIncl, liftVector, hp, show p < n + 2 + M by omega,
      show ¬ n + 2 ≤ p by omega]
  · by_cases hp' : p < n + 2 + M
    · simp [inclLinear, chartIncl, liftVector, hp, hp', show n + 2 ≤ p by omega,
        show p - (n + 2) < M by omega]
    · simp [inclLinear, liftVector, hp, hp', show ¬ p - (n + 2) < M by omega]

variable {X : ConfigShape n k} {K : Fin n → ℕ} {v : ExtSimplex l → ConfigMember X m K}
  {G : ParamFamily n n m K (ExtSimplex l)}

/-- The box of times of a member is the box of the tuple over it. -/
theorem mem_chartBox_iff_timeBox (hG : G.member = fun s ↦ (v s).base) {t : Fin n → ℝ}
    {s : ExtSimplex l} : (t, ExtSimplex.chart l s) ∈ chartBox G.grid ↔ t ∈ timeBox (v s).base := by
  rw [← show G.member s = (v s).base from congrFun hG s]
  simp only [chartBox, mem_ofPred_eq, Homeomorph.symm_apply_apply]
  exact Iff.rfl

namespace IsDoubleSmoothing

variable {hk : k ≤ M} {H : Set (Fin l → ℝ)} {δ : C((Fin l → ℝ), ℝ)}
  {ω : (Fin n → ℝ) × (Fin l → ℝ) → ℝ} {Γ : Set ((Fin l → ℝ) → Fin l → ℝ)}
  {g : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) → (Fin M → ℝ) × (Fin n → ℝ)}
  {W : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ))}
  {Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I))}
  (h : IsDoubleSmoothing hk v G H δ ω Γ g W Z)
  {F : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) →
    (Fin M → ℝ) × (Fin n → ℝ)}
  (hF : ∀ j, IsFootInverse (g j) (W j) (Z j) (F j))
  (hv : IsConfigFamily v) (hkn : k ≤ n) (hG : G.member = fun s ↦ (v s).base)
  (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β))
include h hF hv hkn hG hN

omit h hF in
/-- A point of the strata over a pair of a parameter and a time in coordinates. -/
theorem exists_coords {j : ℕ} {p : Ambient n × (ExtSimplex l × I)}
    (hp : p ∈ strataSet (fun q : ExtSimplex l × I ↦ v q.1) j) :
    ∃ i : Fin (k + 1), (i : ℕ) = j ∧ inclLinear n M (projLinear n M p.1) = p.1 ∧
      (projLinear n M p.1, ExtSimplex.chart l p.2.1) ∈ doubleSet (M := M) v (i : ℕ) := by
  obtain ⟨β, u, hz, rfl⟩ := hp
  obtain ⟨h₁, -, h₂⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  exact ⟨u.1, rfl, h₁, h₂⟩

/-- The moved vectors of frames are independent. -/
theorem linearIndependent_smoothingMoveMap {q : ExtSimplex l × I} {β : Fin m}
    {x : Ambient n} {j : Fin (k + 1)} {r : StratumRep X j}
    (hz : (x, mkValue j r) ∈ memberStrata (v q.1) β) :
    LinearIndependent ℝ fun d : Fin (n - j) ↦
      smoothingMoveMap F q j x (r.vec (d.castLE (Nat.sub_le _ _))) := by
  obtain ⟨-, -, hS₀⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  have hS : (projLinear n M x, ExtSimplex.chart l q.1) ∈ doubleSet (M := M) v (j : ℕ) := hS₀
  refine ((hv.frame_memberStrata hkn hz).1).map (f := smoothingMoveMap F q j x) ?_
  rw [Submodule.disjoint_def]
  intro w hw hw0
  have hle : Submodule.span ℝ (range fun d : Fin (n - j) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ≤
      (StrataCoords.tangent (doubleSet (M := M) v (j : ℕ))
        (projLinear n M x, ExtSimplex.chart l q.1)).map (inclLinear n M).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨h₁, h₂⟩ := hv.exists_tangent_vec hkn hG hN hz (d.castLE (Nat.sub_le _ _))
    exact ⟨_, h₂, h₁⟩
  obtain ⟨u, hu, rfl⟩ := hle hw
  have h0 : inclLinear n M (fibreDeriv (F j)
      (projLinear n M x, (ExtSimplex.chart l q.1, q.2)) u) = 0 := by
    have := (smoothingMoveMap_apply F q j x (inclLinear n M u)).symm.trans
      (LinearMap.mem_ker.1 hw0)
    rwa [Canon.Bordism.projLinear_inclLinear] at this
  have h1 : fibreDeriv (F j) (projLinear n M x, (ExtSimplex.chart l q.1, q.2)) u = 0 := by
    have := congrArg (projLinear n M) h0
    rwa [Canon.Bordism.projLinear_inclLinear, map_zero] at this
  have h2 := (h.fibreDeriv_footInverse hF (t := q.2) hS hu).2
  rw [h1, map_zero, sub_zero] at h2
  simp [← h2]

/-- In the bands the moves are products and keep their outside. -/
theorem band_smoothingMove (β : Fin m) (i : Fin k) (q₀ : (Fin n → ℝ) × (ExtSimplex l × I))
    (hq₀ : q₀.1 ∈ timeBox (v q₀.2.1).base) :
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q₀, ∀ z ∈ memberStrata (v q'.2.1) β, z.1.2 = q'.1 → codim z.2 ≤ i →
      (∀ a ≤ ε, a ≤ z.1.1 (radialCoord k i) →
        a ≤ (smoothingMove F q'.2 (codim z.2) z.1).1 (radialCoord k i)) ∧
      (z.1.1 (radialCoord k i) = 0 →
        IsProductMove i (smoothingMove F q'.2) (smoothingMoveMap F q'.2) ε (codim z.2) z.1) := by
  let c : (Fin n → ℝ) × (ExtSimplex l × I) → (Fin n → ℝ) × (Fin l → ℝ) :=
    fun q ↦ (q.1, ExtSimplex.chart l q.2.1)
  have hdom : c q₀ ∈ chartBox G.grid := (mem_chartBox_iff_timeBox hG).2 hq₀
  have hω := h.width_pos _ hdom
  refine ⟨ω (c q₀) / 64, by positivity, ?_⟩
  have hc : Continuous c := by fun_prop
  filter_upwards [((h.continuousOn_width.continuousAt ((isOpen_chartBox G.grid).mem_nhds
    hdom)).comp hc.continuousAt).eventually_const_lt (half_lt_self hω)] with q' hq' z hz ht hci
  obtain ⟨hincl, -, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  set j : Fin (k + 1) := z.2.1
  set x := projLinear n M z.1
  set r := ((ExtSimplex.chart l q'.2.1, q'.2.2) : (Fin l → ℝ) × I)
  have hij : j ≤ i.castSucc := Fin.le_def.2 hci
  have hwx : ω (c q₀) / 2 < ω (x.2, ExtSimplex.chart l q'.2.1) := by
    rw [show x.2 = q'.1 from ht]
    exact hq'
  have hidx : radialCoord k i < k - codim z.2 := by
    unfold radialCoord
    omega
  have hrad := radial_projLinear hk i z.1 (M := M)
  have hψ : smoothingMove F q'.2 (codim z.2) z.1 = inclLinear n M (F j (x, r)) :=
    smoothingMove_coe F q'.2 j z.1
  refine ⟨fun a ha hax ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hψ, inclLinear_radialCoord hk i]
    exact (h.footInverse_radial_nonneg hF hij hS
      (by rw [hrad]; exact memberStrata_nonneg hz _ hidx)).2 a (by linarith) (by rwa [hrad])
  have hb : |(configCoords n hk).radial i x| < ω (x.2, ExtSimplex.chart l q'.2.1) / 16 := by
    rw [hrad, h0, abs_zero]
    linarith
  obtain ⟨⟨hr, hp⟩, ⟨hDr, hDp, hDdir⟩, htr⟩ := h.footInverse_band hF hij hS hb (t := q'.2.2)
  have hψ' : smoothingMove F q'.2 ((i : ℕ) + 1) (belowPoint n k ((i : ℕ) + 1) z.1) =
      inclLinear n M (F i.succ ((configCoords n hk).proj i.succ x, r)) := by
    rw [← projLinear_belowPoint hk i z.1]
    exact smoothingMove_coe F q'.2 i.succ _
  have hD : ∀ w, smoothingMoveMap F q'.2 (codim z.2) z.1 w =
      inclLinear n M (fibreDeriv (F j) (x, r) (projLinear n M w)) :=
    smoothingMoveMap_apply F q'.2 j z.1
  have hshift : ∀ a : ℝ, projLinear n M ((Pi.single (radialCoord k i) a + z.1.1, z.1.2) :
      Ambient n) = x + a • (configCoords n hk).dir i := fun a ↦ by
    rw [← (projLinear_single hk i a).1, add_comm x]
    exact (congrArg (projLinear n M) (Prod.ext rfl (zero_add _).symm :
      ((Pi.single (radialCoord k i) a + z.1.1, z.1.2) : Ambient n) =
        ((Pi.single (radialCoord k i) a, 0) : Ambient n) + z.1)).trans (map_add _ _ _)
  refine ⟨?_, ?_, fun w ↦ ?_, fun w ↦ ?_, ?_, fun a ha₀ ha ↦ ?_, fun a ha₀ ha ↦ ?_⟩
  · rw [hψ, inclLinear_radialCoord hk i, hr, hrad, h0]
  · rw [hψ, belowPoint_inclLinear hk, hψ', hp]
  · rw [hD, belowPoint_inclLinear hk, hDp, ← projLinear_belowPoint hk i w,
      show (configCoords n hk).proj i.succ x = projLinear n M (belowPoint n k ((i : ℕ) + 1) z.1)
        from (projLinear_belowPoint hk i z.1).symm]
    exact (smoothingMoveMap_apply F q'.2 i.succ _ _).symm
  · rw [hD, inclLinear_radialCoord hk i, hDr, radial_projLinear]
  · rw [hD, (projLinear_single hk i 1).1, one_smul, hDdir, ← (projLinear_single hk i 1).2,
      one_smul]
  all_goals
    obtain ⟨-, hF', hD'⟩ := htr a (by
      rw [hrad, h0, zero_add, abs_of_nonneg ha₀]
      linarith)
  · refine (smoothingMove_coe F q'.2 j _).trans ?_
    rw [hshift, hF', map_add, (projLinear_single hk i a).2, hψ]
    exact Prod.ext (add_comm _ _) (add_zero _)
  · refine LinearMap.ext fun w ↦ (smoothingMoveMap_apply F q'.2 j _ w).trans ?_
    rw [hshift, hD', hD]

/-- The moves are injective on each stratum. -/
theorem smoothingMove_inj {q : ExtSimplex l × I} {β : Fin m} {z z' : Ambient n × ConfigValue X}
    (hz : z ∈ memberStrata (v q.1) β) (hz' : z' ∈ memberStrata (v q.1) β)
    (hc : codim z.2 = codim z'.2)
    (he : smoothingMove F q (codim z.2) z.1 = smoothingMove F q (codim z'.2) z'.1) :
    z.1 = z'.1 := by
  obtain ⟨hincl, -, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  obtain ⟨hincl', -, hS'⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz'
  have hj : z'.2.1 = z.2.1 := Fin.ext hc.symm
  have h₁ : smoothingMove F q (codim z.2) z.1 = _ := smoothingMove_coe F q z.2.1 z.1
  have h₂ : smoothingMove F q (codim z'.2) z'.1 = _ := smoothingMove_coe F q z'.2.1 z'.1
  have hF' := congrArg (projLinear n M) (h₁.symm.trans (he.trans h₂))
  rw [Canon.Bordism.projLinear_inclLinear, Canon.Bordism.projLinear_inclLinear, hj] at hF'
  rw [show (codim z'.2) = (z.2.1 : ℕ) from congrArg Fin.val hj] at hS'
  have hx := (h.foot_footInverse hF (t := q.2) hS).symm.trans
    ((congrArg (fun y ↦ foot (g z.2.1) (y, _)) hF').trans (h.foot_footInverse hF hS'))
  rw [← hincl, hx, hincl']

/-- Moved points and vectors use only the coordinates of their stratum. -/
theorem smoothingMove_support {q : ExtSimplex l × I} {β : Fin m}
    {z : Ambient n × ConfigValue X} (hz : z ∈ memberStrata (v q.1) β) {p : ℕ}
    (hp : p ∉ stratumCoords k (codim z.2)) :
    (smoothingMove F q (codim z.2) z.1).1 p = 0 ∧
      ∀ w, (smoothingMoveMap F q (codim z.2) z.1 w).1 p = 0 := by
  obtain ⟨-, -, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  obtain ⟨h₁, h₂⟩ := h.footInverse_support hF (h.mem_overBase (j := z.2.1) (t := q.2) hS)
  have key : ∀ y, (configCoords n hk).proj z.2.1 y = y → (inclLinear n M y).1 p = 0 :=
    fun y hy ↦ by
      rw [inclLinear_eq, ← hy, configCoords_proj]
      by_cases hpM : p < M
      · simp only [extendZero, dif_pos hpM, Generic.levelProj_fst]
        exact if_neg fun h' ↦
          hp (CobordismSingularities.Excision.mem_stratumCoords_iff_inLevel.2 h')
      · simp [extendZero, hpM]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [show smoothingMove F q (codim z.2) z.1 = _ from smoothingMove_coe F q z.2.1 z.1]
    exact key _ h₁
  · rw [show smoothingMoveMap F q (codim z.2) z.1 w = _ from
      smoothingMoveMap_apply F q z.2.1 z.1 w]
    exact key _ (h₂ _)

/-- Moved folded points are folded. -/
theorem smoothingMove_nonneg {q : ExtSimplex l × I} {β : Fin m}
    {z : Ambient n × ConfigValue X} (hz : z ∈ memberStrata (v q.1) β) {p : ℕ}
    (hp : p < k - codim z.2) : 0 ≤ (smoothingMove F q (codim z.2) z.1).1 p := by
  obtain ⟨-, -, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  rw [show smoothingMove F q (codim z.2) z.1 = _ from smoothingMove_coe F q z.2.1 z.1,
    inclLinear_eq]
  have hpM : p < M := by omega
  have h1 : Generic.IsRadialSigns k (1 : Fin M → ℝ) := fun _ ↦ ⟨Or.inl rfl, fun _ ↦ rfl⟩
  have := h.signFlip_footInverse_nonneg hF hv hkn (t := q.2) (p := ⟨p, hpM⟩) hS h1 hp
    (by rw [Pi.one_apply, one_mul]; exact memberStrata_nonneg hz p hp)
  simpa [extendZero, hpM] using this

/-- The moves are continuous on each stratum. -/
theorem continuousOn_smoothingMove (j : ℕ) :
    ContinuousOn (fun p : Ambient n × (ExtSimplex l × I) ↦ smoothingMove F p.2 j p.1)
      (strataSet (fun q : ExtSimplex l × I ↦ v q.1) j) := by
  by_cases hj : j < k + 1
  · refine ((inclLinear n M).continuous.comp_continuousOn ((hF ⟨j, hj⟩).smooth.continuousOn.comp
      (f := fun p : Ambient n × (ExtSimplex l × I) ↦
        (projLinear n M p.1, ((ExtSimplex.chart l p.2.1, p.2.2) : (Fin l → ℝ) × I)))
      (by fun_prop) fun p hp ↦ ?_)).congr fun p _ ↦ smoothingMove_coe F p.2 ⟨j, hj⟩ p.1
    obtain ⟨i, hi, -, hS⟩ := exists_coords hv hkn hG hN hp
    obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
    exact h.mem_overBase hS
  · intro p hp
    obtain ⟨i, rfl, -, -⟩ := exists_coords hv hkn hG hN hp
    exact absurd i.isLt hj

/-- The linear maps are continuous on each stratum. -/
theorem continuousOn_smoothingMoveMap (j : ℕ) :
    ContinuousOn (fun p : (Ambient n × (ExtSimplex l × I)) × Ambient n ↦
      smoothingMoveMap F p.1.2 j p.1.1 p.2)
      (strataSet (fun q : ExtSimplex l × I ↦ v q.1) j ×ˢ univ) := by
  by_cases hj : j < k + 1
  · let c : (Ambient n × (ExtSimplex l × I)) × Ambient n →
        ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) :=
      fun p ↦ (projLinear n M p.1.1, (ExtSimplex.chart l p.1.2.1, p.1.2.2))
    have hc : Continuous c := by fun_prop
    have hmaps : MapsTo c (strataSet (fun q : ExtSimplex l × I ↦ v q.1) j ×ˢ univ)
        (StrataSmoothing.overBase (W ⟨j, hj⟩)) := fun p hp ↦ by
      obtain ⟨i, hi, -, hS⟩ := exists_coords hv hkn hG hN hp.1
      obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
      exact h.mem_overBase hS
    have hD : ContinuousOn (fun p ↦ fibreDeriv (F ⟨j, hj⟩) (c p))
        (strataSet (fun q : ExtSimplex l × I ↦ v q.1) j ×ˢ univ) :=
      ((hF ⟨j, hj⟩).smooth.fibreDeriv (StrataSmoothing.isOpen_overBase
        (h.feet ⟨j, hj⟩).isOpen)).continuousOn.comp hc.continuousOn hmaps
    have hw : Continuous fun p : (Ambient n × (ExtSimplex l × I)) × Ambient n ↦
        projLinear n M p.2 := by fun_prop
    exact ((inclLinear n M).continuous.comp_continuousOn (hD.clm_apply hw.continuousOn)).congr
      fun p _ ↦ smoothingMoveMap_apply F p.1.2 ⟨j, hj⟩ p.1.1 p.2
  · intro p hp
    obtain ⟨i, rfl, -, -⟩ := exists_coords hv hkn hG hN hp.1
    exact absurd i.isLt hj

/-- Over a time and parameter the moves are smooth families. -/
theorem exists_smoothingMove_family (j : ℕ) (q₀ : (Fin n → ℝ) × (ExtSimplex l × I))
    (hq₀ : q₀.1 ∈ timeBox (v q₀.2.1).base) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ (M₀ M' : ℕ)
      (Φ : (Fin n → ℝ) × (ExtSimplex l × I) → (Fin M₀ → ℝ) → (Fin M' → ℝ)), IsSmoothFamily O Φ ∧
        ∀ p ∈ strataSet (fun q : ExtSimplex l × I ↦ v q.1) j, (p.1.2, p.2) ∈ O →
          p.1.1 = extendZero M₀ (fun r ↦ p.1.1 r) ∧
          (smoothingMove F p.2 j p.1).1 = extendZero M' (Φ (p.1.2, p.2) fun r ↦ p.1.1 r) ∧
          ∀ w : ℕ → ℝ, (smoothingMoveMap F p.2 j p.1 (w, 0)).1 = extendZero M'
            (fderiv ℝ (Φ (p.1.2, p.2)) (fun r ↦ p.1.1 r) fun r ↦ w r) := by
  by_cases hj : j < k + 1
  · obtain ⟨O, hO, hqO, Φ, hΦ, hval⟩ :=
      h.exists_isSmoothFamily hF hG hN ⟨j, hj⟩ q₀ ((mem_chartBox_iff_timeBox hG).2 hq₀)
    refine ⟨O, hO, hqO, M, M, Φ, hΦ, fun p hp hpO ↦ ?_⟩
    obtain ⟨i, hi, hincl, hS⟩ := exists_coords hv hkn hG hN hp
    obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
    obtain ⟨h₁, h₂⟩ := hval (projLinear n M p.1) p.2 hpO hS
    refine ⟨(congrArg Prod.fst (hincl.symm.trans (inclLinear_eq _))).trans rfl, ?_, fun w ↦ ?_⟩
    · exact (congrArg Prod.fst ((smoothingMove_coe F p.2 ⟨j, hj⟩ p.1).trans
        (inclLinear_eq _))).trans (congrArg (extendZero M) h₁)
    · exact (congrArg Prod.fst ((smoothingMoveMap_apply F p.2 ⟨j, hj⟩ p.1 (w, 0)).trans
        (inclLinear_eq _))).trans (congrArg (extendZero M) (h₂ fun r ↦ w r))
  · refine ⟨univ, isOpen_univ, trivial, 0, 0, fun _ _ ↦ 0,
      IsSmoothFamily.of_contDiff contDiff_const, fun p hp _ ↦ ?_⟩
    obtain ⟨i, rfl, -, -⟩ := exists_coords hv hkn hG hN hp
    exact absurd i.isLt hj

/-- At points in the orthant the moved vectors of frames are tangent. -/
theorem smoothingMoveMap_mem_tangent {q : ExtSimplex l × I} {β : Fin m} {e : Ambient n}
    (he : e ∈ (smoothingMember g v Z q).part β) {j : Fin (k + 1)} {r : StratumRep X j}
    (hu : (v q.1).value (smoothingFoot g e q) = some (mkValue j r))
    (hpos : ∀ p < k - (j : ℕ), 0 ≤ coordPart n e.1 p) (d : Fin n) :
    liftVector (smoothingMoveMap F q j
      (foldedCoord (smoothingFoot g e q).1 (mkValue j r), (smoothingFoot g e q).2) (r.vec d)) ∈
        Submodule.span ℝ (tangentConeAt ℝ (smoothingMember g v Z q).union e) := by
  obtain ⟨hst, hfold⟩ := h.standIn_and_foldedCoord hF hv hkn he hu
  set z₁ : Ambient n :=
    (foldedCoord (smoothingFoot g e q).1 (mkValue j r), (smoothingFoot g e q).2)
  have hz : (z₁, mkValue j r) ∈ memberStrata (v q.1) β := ⟨_, he.2.2, _, hu, rfl⟩
  obtain ⟨hincl, -, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  obtain ⟨-, hvec⟩ := hv.exists_tangent_vec hkn hG hN hz d
  have hco : foldedCoord e.1 (mkValue j r) = coordPart n e.1 := funext fun p ↦ by
    show fold (k - (j : ℕ)) _ p = _
    unfold fold
    split
    · exact abs_of_nonneg (hpos p ‹_›)
    · rfl
  have hx : doubleCoords M e = F j (projLinear n M z₁, (ExtSimplex.chart l q.1, q.2)) := by
    have h' := congrArg (projLinear n M) (hfold.trans (smoothingMove_coe F q j z₁))
    rw [hco, Canon.Bordism.projLinear_inclLinear] at h'
    exact (Prod.ext (funext fun p ↦ rfl) rfl : doubleCoords M e =
      projLinear n M ((coordPart n e.1, e.2) : Ambient n)).trans h'
  obtain ⟨hu', -⟩ := h.fibreDeriv_footInverse hF (t := q.2) hS hvec
  change IsStandIn n (j : ℕ) e.1 at hst
  rw [show smoothingMoveMap F q j z₁ (r.vec d) = _ from smoothingMoveMap_apply F q j z₁ _,
    liftVector_inclLinear]
  have hmem : (e, q) ∈ (h.smoothingTuple hG hkn hN).part β := by
    rw [← h.member_smoothingTuple hG hkn hN hv] at he
    exact he
  obtain ⟨-, j', hj', hzP⟩ := mem_standInPart_iff.1 hmem
  obtain rfl : j = j' := Fin.ext (Nat.cast_injective (hst.tag.symm.trans hj'.tag))
  rw [← h.member_smoothingTuple hG hkn hN hv,
    ← (h.smoothingTuple hG hkn hN).paramTangent_total_eq_span (e, q),
    (h.smoothingTuple hG hkn hN).paramTangent_total hmem]
  refine inclLinear_chartIncl_mem_paramTangent hkn hmem hst ?_
  rw [h.tangent_partDoubles hG hzP]
  show _ ∈ StrataCoords.tangent (Z j) (doubleCoords M e, _)
  rw [hx]
  exact hu'

/-- Moved points near a time and parameter come from a compact set of the box. -/
theorem exists_isCompact_time (q₀ : (Fin n → ℝ) × (ExtSimplex l × I))
    (hq₀ : q₀.1 ∈ timeBox (smoothingMember g v Z q₀.2)) :
    ∃ O T, IsOpen O ∧ q₀ ∈ O ∧ IsCompact T ∧ (∀ q' ∈ T, q'.1 ∈ timeBox (v q'.2.1).base) ∧
      ∀ β q, ∀ z ∈ memberStrata (v q.1) β,
        ((smoothingMove F q (codim z.2) z.1).2, q) ∈ O → (z.1.2, q) ∈ T := by
  obtain ⟨O, C, hO, hqO, hC, hCB, hOC⟩ := h.time_near
    (q₀.1, ExtSimplex.chart l q₀.2.1) ((mem_chartBox_iff_timeBox hG).2 hq₀)
  refine ⟨(fun q : (Fin n → ℝ) × (ExtSimplex l × I) ↦ (q.1, ExtSimplex.chart l q.2.1)) ⁻¹' O,
    (fun x : ((Fin n → ℝ) × (Fin l → ℝ)) × I ↦
      (x.1.1, ((ExtSimplex.chart l).symm x.1.2, x.2))) '' (C ×ˢ univ),
    hO.preimage (by fun_prop), hqO, (hC.prod isCompact_univ).image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine (mem_chartBox_iff_timeBox hG).1 ?_
    rw [Homeomorph.apply_symm_apply]
    exact hCB hx.1
  · intro β q z hz hzO
    obtain ⟨-, -, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
    rw [show smoothingMove F q (codim z.2) z.1 = _ from smoothingMove_coe F q z.2.1 z.1] at hzO
    have hC' := hOC z.2.1 _ ((hF z.2.1).mem _ (h.mem_overBase (t := q.2) hS)) hzO
    rw [h.foot_footInverse hF hS] at hC'
    exact ⟨((z.1.2, ExtSimplex.chart l q.1), q.2), ⟨hC', trivial⟩, by simp⟩

/-- **Moves of configurations.** The members along a smoothing of the doubles with the feet, the
inverses of the feet and their derivatives. -/
theorem isConfigMove : IsConfigMove (fun q : ExtSimplex l × I ↦ v q.1) (smoothingMember g v Z)
    (smoothingFoot g) (smoothingMove F) (smoothingMoveMap F) where
  family := h.isMemberFamily_smoothingMember hG hkn hN hv
  foot_mem _ _ _ he := he.2.2
  foot_spec _ _ _ he _ hu := h.standIn_and_foldedCoord hF hv hkn he hu
  continuous_foot := h.continuous_smoothingFoot
  mem_part _ _ _ hz _ hy hfold := h.overStandIn_mem_part hF hv hkn hG hN hz hy hfold
  inj _ _ _ hz _ hz' hc he := h.smoothingMove_inj hF hv hkn hG hN hz hz' hc he
  support _ _ _ hz _ hp := h.smoothingMove_support hF hv hkn hG hN hz hp
  nonneg _ _ _ hz _ hp := h.smoothingMove_nonneg hF hv hkn hG hN hz hp
  continuousOn_move := h.continuousOn_smoothingMove hF hv hkn hG hN
  continuousOn_map := h.continuousOn_smoothingMoveMap hF hv hkn hG hN
  smooth := h.exists_smoothingMove_family hF hv hkn hG hN
  linearIndependent β q z hz j r hzr := by
    obtain ⟨x, u⟩ := z
    subst hzr
    exact h.linearIndependent_smoothingMoveMap hF hv hkn hG hN hz
  tangent _ _ _ he _ _ hu hpos d := h.smoothingMoveMap_mem_tangent hF hv hkn hG hN he hu hpos d
  band β i q₀ hq₀ := h.band_smoothingMove hF hv hkn hG hN β i q₀ hq₀
  time := h.exists_isCompact_time hF hv hkn hG hN

/-- **Where the doubles are kept nothing moves.** -/
theorem fixed {s : ExtSimplex l} {t : I}
    (hfix : ∀ (j : Fin (k + 1)) z, (z, (ExtSimplex.chart l s, t)) ∈ Z j ↔
      (z, ExtSimplex.chart l s) ∈ doubleSet (M := M) v (j : ℕ)) :
    smoothingMember g v Z (s, t) = (v s).base ∧
      (∀ e ∈ (v s).base.union, smoothingFoot g e (s, t) = e) ∧
      ∀ β, ∀ z ∈ memberStrata (v s) β, smoothingMove F (s, t) (codim z.2) z.1 = z.1 ∧
        ∀ j r, z.2 = mkValue j r → ∀ d, smoothingMoveMap F (s, t) j z.1 (r.vec d) = r.vec d := by
  have hFx : ∀ (j : Fin (k + 1)) x, (x, ExtSimplex.chart l s) ∈ doubleSet (M := M) v (j : ℕ) →
      F j (x, (ExtSimplex.chart l s, t)) = x := fun j x hx ↦
    (hF j).eq_self ((hfix j x).2 hx) ((h.feet j).subset hx)
  refine ⟨h.smoothingMember_eq hG hkn hN hv hfix, fun e he ↦ ?_, fun β z hz ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 he
    obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
    have hst := (hv.member s).standIn γ e hγ _ (hw ⟨(e, s), he⟩).1
    rw [← show (G.member s).part = (v s).base.part from
      congrArg (fun μ : FamilyMember n m K ↦ μ.part) (congrFun hG s)] at hγ
    have h0 : ∀ p, n + 2 + M ≤ p → e.1 p = 0 := (hN γ).eq_zero (e, s) hγ
    rw [smoothingFoot_of_standIn g (j := (w ⟨(e, s), he⟩).1) hst,
      (h.feet _).foot_eq_self (q := (doubleCoords M e, (ExtSimplex.chart l s, t)))
        (hv.mem_doubleSet_of_mem_union hkn (Fin.is_le _) he hst h0),
      overStandIn_doubleCoords h0]
  obtain ⟨x, u⟩ := z
  obtain ⟨hincl, -, hS⟩ := hv.projLinear_mem_doubleSet hkn hG hN hz
  refine ⟨?_, fun j r hr d ↦ ?_⟩
  · rw [show smoothingMove F (s, t) (codim u) x = _ from smoothingMove_coe F (s, t) u.1 x,
      hFx _ _ hS, hincl]
  change u = mkValue j r at hr
  subst hr
  obtain ⟨h₁, hvec⟩ := hv.exists_tangent_vec hkn hG hN hz d
  obtain ⟨hu', hu''⟩ := h.fibreDeriv_footInverse hF (j := j) (t := t) hS hvec
  rw [hFx j _ hS] at hu' hu''
  have hfib : StrataCoords.tangent (Z j) (projLinear n M x, (ExtSimplex.chart l s, t)) =
      StrataCoords.tangent (doubleSet (M := M) v (j : ℕ))
        (projLinear n M x, ExtSimplex.chart l s) := by
    unfold StrataCoords.tangent
    rw [show {e | (e, (ExtSimplex.chart l s, t)) ∈ Z j} =
      {e | (e, ExtSimplex.chart l s) ∈ doubleSet (M := M) v (j : ℕ)} from Set.ext (hfix j)]
  rw [hfib, ← h.defect.ker_eq j (_, _) hS] at hu'
  have h₀ : fibreDeriv (g j) (projLinear n M x, ExtSimplex.chart l s)
      (fibreDeriv (F j) (projLinear n M x, (ExtSimplex.chart l s, t))
        (projLinear n M (r.vec d))) = 0 := hu'
  rw [h₀, sub_zero] at hu''
  rw [show smoothingMoveMap F (s, t) j x (r.vec d) = _ from smoothingMoveMap_apply F (s, t) j x _,
    hu'', h₁]

end IsDoubleSmoothing

/-- **Moves to smooth members.** A roomy family of configurations, smooth over some faces, has
moves over the interval which fix it at time `0` and over these faces, to a roomy family whose
members come, when the intervals are smooth, from tuples of disjoint bordisms. -/
theorem IsConfigFamily.exists_configMove (hv : IsConfigFamily v) (hX : IsLinkData X)
    (hkn : k ≤ n) (hr : IsRoomyFamily fun s ↦ (v s).base) {F : Finset (Fin (l + 1))}
    (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ b foot ψ D, IsConfigMove (fun q : ExtSimplex l × I ↦ v q.1) b foot ψ D ∧
      (∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → b (s, t) = (v s).base ∧
        (∀ e ∈ (v s).base.union, foot e (s, t) = e) ∧
        ∀ β, ∀ z ∈ memberStrata (v s) β, ψ (s, t) (codim z.2) z.1 = z.1 ∧
          ∀ j r, z.2 = mkValue j r → ∀ d, D (s, t) j z.1 (r.vec d) = r.vec d) ∧
      ((∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
          ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j) →
        ∃ p : StablePBordTuple n n m K l, p.toFamily.member = fun s ↦ b (s, 1)) ∧
      IsRoomyFamily (fun s ↦ b (s, 1)) := by
  obtain ⟨M, hk, G, hG, hN, δ, ω, Γ, g, W, Z, h⟩ := hv.exists_doubleSmoothing hX hkn hr hF
  choose Fi hFi using fun j ↦ (h.feet j).exists_footInverse
  refine ⟨smoothingMember g v Z, smoothingFoot g, smoothingMove Fi, smoothingMoveMap Fi,
    h.isConfigMove hFi hv hkn hG hN, fun s t hst ↦ h.fixed hFi hv hkn hG hN fun j z ↦ ?_,
    h.exists_stablePBordTuple hG hkn hN hv, h.isRoomyFamily_one hG hkn hN hv hr⟩
  rcases hst with rfl | ⟨i, hi, his⟩
  · exact (h.feet j).mem_zero_iff z _
  · exact h.mem_iff_of_mem j _ ⟨i, hi, by rw [Homeomorph.symm_apply_apply]; exact his⟩ z t

end CobordismSingularities.Structured.Excision
