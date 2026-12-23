/-
Existence of dual tubes: the manifold reglued along the twist of a tube.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Manifold.Regluing

/-!
# Existence of dual tubes

The based three-manifold is reglued along the punctured open solid torus of a tube by the twist
`Knot.Tube.dualTurn`: the result is closed, connected and oriented, and carries a dual tube.

## Main result

* `FloerAnalysis.exists_dualTube`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Knot.Tube

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The punctured open solid torus. -/
def puncturedTorus : Set X.carrier := T 0 '' {p | ‖p.2‖ < 1 ∧ p.2 ≠ 0}

open Classical in
/-- The twist of the punctured open solid torus, extended by the identity. -/
def torusTurn (y : X.carrier) : X.carrier :=
  if y ∈ puncturedTorus T then T.dualDescend T.dualTurnMap y else y

/-- The twist in polar coordinates. -/
theorem torusTurn_dualPolarMap {q : ℝ × ℂ} (h : ‖(dualPolarMap q).2‖ < 1) :
    torusTurn T (T 0 (dualPolarMap q)) = T 0 (dualPolarMap (dualTurn q)) := by
  rw [torusTurn, if_pos ⟨_, ⟨h, Complex.exp_ne_zero _⟩, rfl⟩,
    T.dualDescend_apply T.dualTurnMap_add_two_pi, T.dualTurnMap_dualPolarMap]

/-- Off the punctured torus the twist is the identity. -/
theorem torusTurn_of_notMem {y : X.carrier} (h : y ∉ puncturedTorus T) : torusTurn T y = y :=
  if_neg h

/-- The twist has order three. -/
theorem torusTurn_cube (y : X.carrier) : torusTurn T (torusTurn T (torusTurn T y)) = y := by
  by_cases hy : y ∈ puncturedTorus T
  · obtain ⟨p, ⟨hn, hp⟩, rfl⟩ := hy
    obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp⟩
    rw [torusTurn_dualPolarMap T hn,
      torusTurn_dualPolarMap T ((norm_snd_dualPolarMap_dualTurn q).trans_lt hn),
      torusTurn_dualPolarMap T (((norm_snd_dualPolarMap_dualTurn _).trans
        (norm_snd_dualPolarMap_dualTurn q)).trans_lt hn), dualTurn_cube]
  · rw [torusTurn_of_notMem T hy, torusTurn_of_notMem T hy, torusTurn_of_notMem T hy]

/-- The punctured torus is the open solid torus without its core. -/
theorem mem_puncturedTorus_iff {y : X.carrier} :
    y ∈ puncturedTorus T ↔ y ∉ range (K 0) ∧ y ∈ T.openTube := by
  constructor
  · rintro ⟨p, ⟨hn, hp⟩, rfl⟩
    exact ⟨fun h => hp (T.apply_mem_range_core_iff.1 h), T.apply_mem_openTube_iff.2 hn⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h2
    rw [Subsingleton.elim i 0] at h1 ⊢
    exact ⟨p, ⟨mem_ball_zero_iff.1 hp.2, fun h => h1 (T.apply_mem_range_core_iff.2 h)⟩, rfl⟩

/-- The twist preserves the punctured torus. -/
theorem torusTurn_mem {y : X.carrier} (hy : y ∈ puncturedTorus T) :
    torusTurn T y ∈ puncturedTorus T := by
  obtain ⟨p, ⟨hn, hp⟩, rfl⟩ := hy
  obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp⟩
  rw [torusTurn_dualPolarMap T hn]
  exact ⟨_, ⟨(norm_snd_dualPolarMap_dualTurn q).trans_lt hn, Complex.exp_ne_zero _⟩, rfl⟩

/-- The punctured torus is open. -/
theorem isOpen_puncturedTorus : IsOpen (puncturedTorus T) :=
  T.isOpenMap 0 _ ((isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const))

/-- On the punctured torus the twist is smooth and preserves orientation. -/
theorem contMDiffAt_torusTurn_and_preservesAt (hT : T.PreservesOrientation X.orientation)
    {y : X.carrier} (hy : y ∈ puncturedTorus T) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (torusTurn T) y ∧
      X.orientation.PreservesAt X.orientation (torusTurn T) y := by
  have hev : torusTurn T =ᶠ[𝓝 y] T.dualDescend T.dualTurnMap :=
    Filter.mem_of_superset ((isOpen_puncturedTorus T).mem_nhds hy) fun z hz => if_pos hz
  obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hy
  obtain ⟨hs, ho⟩ := T.contMDiffAt_dualTurnMap_and_preservesAt hT hp
  have h1 := T.contMDiffAt_dualDescend T.dualTurnMap_add_two_pi hs
  refine ⟨h1.congr_of_eventuallyEq hev,
    (Manifold.Orientation.PreservesAt.of_comp_right (j := T 0) (hT 0 p) ?_
      (h1.mdifferentiableAt (by simp)) ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      ).congr_of_eventuallyEq hev.symm⟩
  rwa [show T.dualDescend T.dualTurnMap ∘ T 0 = T.dualTurnMap from
    funext fun q => T.dualDescend_apply T.dualTurnMap_add_two_pi q]

/-- On the punctured torus the twist is continuous. -/
theorem continuousOn_torusTurn (hT : T.PreservesOrientation X.orientation) :
    ContinuousOn (torusTurn T) (puncturedTorus T) := fun _ hy =>
  (contMDiffAt_torusTurn_and_preservesAt T hT hy).1.continuousAt.continuousWithinAt

/-- The regluing data of the twist. -/
def dualRegluing (hT : T.PreservesOrientation X.orientation) : Manifold.Regluing X.carrier where
  U := ⟨(range (K 0))ᶜ, Knot.Tube.isOpen_compl_range K 0⟩
  Z := ⟨T.openTube, T.isOpen_openTube⟩
  σ := torusTurn T
  τ := torusTurn T ∘ torusTurn T
  cover y := by
    rcases eq_univ_iff_forall.1 (T.compl_range_union_range 0) y with h | h
    · exact Or.inl h
    · by_cases hk : y ∈ range (K 0)
      · obtain ⟨t, rfl⟩ := hk
        exact Or.inr (T.core 0 t ▸ T.apply_mem_openTube_iff.2 (by simp))
      · exact Or.inl hk
  τ_σ y := torusTurn_cube T y
  σ_τ y := torusTurn_cube T y
  σ_mem _ hU hZ := (mem_puncturedTorus_iff T).1
    (torusTurn_mem T ((mem_puncturedTorus_iff T).2 ⟨hU, hZ⟩))
  σ_of_notMem _ h := torusTurn_of_notMem T fun hy => h ((mem_puncturedTorus_iff T).1 hy)
  continuousOn_σ := (continuousOn_torusTurn T hT).mono fun _ hy =>
    (mem_puncturedTorus_iff T).2 hy
  continuousOn_τ := ((continuousOn_torusTurn T hT).comp (continuousOn_torusTurn T hT)
    fun _ hy => torusTurn_mem T hy).mono fun _ hy => (mem_puncturedTorus_iff T).2 hy

/-- The regluing is smooth. -/
theorem dualRegluing_isSmooth (hT : T.PreservesOrientation X.orientation) :
    (dualRegluing T hT).IsSmooth (𝓡 3) ∞ :=
  ⟨fun _ hU hZ => (contMDiffAt_torusTurn_and_preservesAt T hT
    ((mem_puncturedTorus_iff T).2 ⟨hU, hZ⟩)).1,
   fun y hU hZ => show ContMDiffAt (𝓡 3) (𝓡 3) ∞ (torusTurn T ∘ torusTurn T) y from
    ContMDiffAt.comp y
    (contMDiffAt_torusTurn_and_preservesAt T hT
      (torusTurn_mem T ((mem_puncturedTorus_iff T).2 ⟨hU, hZ⟩))).1
    (contMDiffAt_torusTurn_and_preservesAt T hT ((mem_puncturedTorus_iff T).2 ⟨hU, hZ⟩)).1⟩

/-- The reglued space is Hausdorff. -/
theorem t2Space_dualRegluing (hT : T.PreservesOrientation X.orientation) :
    T2Space (dualRegluing T hT).Space := by
  refine (dualRegluing T hT).t2Space fun a b haU haZ hbZ hbU => ?_
  have hcl : IsClosed (T 0 '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2))) :=
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous 0)).isClosed
  have hsub : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 / 2 →
      T 0 p ∈ T 0 '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)) := by
    intro p hp
    refine ⟨(toIcoMod Real.two_pi_pos 0 p.1, p.2), ⟨?_, mem_closedBall_zero_iff.2 hp⟩, ?_⟩
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
      rw [zero_add] at h
      exact Ico_subset_Icc_self h
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, toIcoMod Real.two_pi_pos 0 p.1 = p.1 + k * (2 * Real.pi) :=
        ⟨-toIcoDiv Real.two_pi_pos 0 p.1, by
          rw [toIcoMod]; simp [sub_eq_add_neg]⟩
      rw [hk]
      exact T.apply_add_two_pi_int p.1 k p.2
  refine ⟨_, T 0 '' {p | ‖p.2‖ < 1 / 2}, hcl.isOpen_compl,
    T.isOpenMap 0 _ (isOpen_lt continuous_snd.norm continuous_const), ?_, ?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact haZ (T.apply_mem_openTube_iff.2 (by linarith [mem_closedBall_zero_iff.1 hp.2]))
  · obtain ⟨t, rfl⟩ : b ∈ range (K 0) := not_not.1 hbU
    exact ⟨(t, 0), by simp, T.core 0 t⟩
  · rintro _ ⟨p, hp, rfl⟩ hU -
    have hp' : ‖p.2‖ < 1 / 2 := hp
    have hp0 : p.2 ≠ 0 := fun h => hU (T.apply_mem_range_core_iff.2 h)
    obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp0⟩
    show torusTurn T (T 0 (dualPolarMap q)) ∉ _
    rw [torusTurn_dualPolarMap T (by linarith), notMem_compl_iff]
    exact hsub _ (by rw [norm_snd_dualPolarMap_dualTurn]; exact hp'.le)

/-- The reglued space is compact. -/
theorem compactSpace_dualRegluing (hT : T.PreservesOrientation X.orientation) :
    CompactSpace (dualRegluing T hT).Space := by
  have ho : IsOpen (T 0 '' {p | ‖p.2‖ < 1 / 2}) :=
    T.isOpenMap 0 _ (isOpen_lt continuous_snd.norm continuous_const)
  refine (dualRegluing T hT).compactSpace (K₁ := (T 0 '' {p | ‖p.2‖ < 1 / 2})ᶜ)
    (K₂ := T 0 '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)))
    ho.isClosed_compl.isCompact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (T.continuous 0)) ?_ ?_ fun y => ?_
  · rintro y hy ⟨t, rfl⟩
    exact hy ⟨(t, 0), by simp, T.core 0 t⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact T.apply_mem_openTube_iff.2 (by linarith [mem_closedBall_zero_iff.1 hp.2])
  · by_cases hy : y ∈ (T 0 '' {p | ‖p.2‖ < 1 / 2})ᶜ
    · exact Or.inl hy
    · right
      obtain ⟨p, hp, rfl⟩ := not_not.1 hy
      have hp' : ‖p.2‖ < 1 / 2 := hp
      obtain ⟨p', hn, he⟩ : ∃ p', ‖p'.2‖ = ‖p.2‖ ∧
          torusTurn T (torusTurn T (T 0 p)) = T 0 p' := by
        by_cases hp0 : p.2 = 0
        · have hnot : T 0 p ∉ puncturedTorus T := fun h =>
            ((mem_puncturedTorus_iff T).1 h).1 (T.apply_mem_range_core_iff.2 hp0)
          exact ⟨p, rfl, by rw [torusTurn_of_notMem T hnot, torusTurn_of_notMem T hnot]⟩
        · obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp0⟩
          exact ⟨dualPolarMap (dualTurn (dualTurn q)),
            (norm_snd_dualPolarMap_dualTurn _).trans (norm_snd_dualPolarMap_dualTurn q),
            by rw [torusTurn_dualPolarMap T (by linarith), torusTurn_dualPolarMap T
              (by rw [norm_snd_dualPolarMap_dualTurn]; linarith)]⟩
      show torusTurn T (torusTurn T (T 0 p)) ∈ _
      rw [he]
      refine ⟨(toIcoMod Real.two_pi_pos 0 p'.1, p'.2),
        ⟨?_, mem_closedBall_zero_iff.2 (hn ▸ hp'.le)⟩, ?_⟩
      · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 p'.1
        rw [zero_add] at h
        exact Ico_subset_Icc_self h
      · rw [toIcoMod, sub_eq_add_neg, ← neg_smul, zsmul_eq_mul]
        exact T.apply_add_two_pi_int p'.1 _ p'.2

end FloerAnalysis

end
