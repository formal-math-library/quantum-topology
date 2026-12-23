/-
Fields turned over along a simple closed curve.
-/
import Canon.Lemmas.EulerStructure.LocalCoordinates
import Canon.Lemmas.EulerStructure.Locus.NullLoop
import Canon.Lemmas.FurtherTheory.ChargeChern.TwistCoordinates
import Canon.Lemmas.Manifold.TangentPullback

/-!
# Fields turned over along a simple closed curve

A regular neighbourhood of a simple closed curve in a three-manifold has coordinates `V (θ, r)` in
which a turn along the curve acts on the discs by an isometry `τ`, the identity or a reflection.
Every field without zeros is homologous to one that runs against the curve on the neighbourhood, and
such a field is turned over inside the neighbourhood so as to run along the curve.

## Main results

* `SmoothEulerStructure.exists_straight`: the field is made to run against the curve.
* `SmoothEulerStructure.exists_turned_over`: it is turned over.
-/

open scoped Manifold ContDiff
open Set Metric Manifold3.ZeroSurgery FurtherTheory.ChargeChern

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {V : ℝ × ℂ → M}
  {G : ∀ x : M, TangentSpace I x} {τ : ℂ ≃ₗᵢ[ℝ] ℂ} {R : ℝ}
  (hV : ∀ p q, V p = V q ↔ ∃ k : ℤ, q = (p.1 + k * (2 * Real.pi), (τ ^ k) p.2))
include hV

omit [TopologicalSpace M] in
/-- Points with the same image have the same distance from the curve. -/
theorem norm_snd_eq {p q : ℝ × ℂ} (h : V p = V q) : ‖p.2‖ = ‖q.2‖ := by
  obtain ⟨k, rfl⟩ := (hV p q).1 h
  exact ((τ ^ k).norm_map p.2).symm

/-- The neighbourhood is closed. -/
theorem isClosed_image_neighborhood [T2Space M] (hc : Continuous V) :
    IsClosed (V '' {p | ‖p.2‖ ≤ R}) := by
  have h2 := Real.two_pi_pos
  suffices h : V '' {p | ‖p.2‖ ≤ R} = V '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) R) by
    rw [h]
    exact ((isCompact_Icc.prod (isCompact_closedBall 0 R)).image hc).isClosed
  refine subset_antisymm ?_ (image_mono fun p hp => mem_closedBall_zero_iff.1 hp.2)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(p.1 + (-⌊p.1 / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi), (τ ^ (-⌊p.1 / (2 * Real.pi)⌋)) p.2),
    ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.2 (((τ ^ _).norm_map p.2).trans_le hp)⟩,
    ((hV _ _).2 ⟨_, rfl⟩).symm⟩
  · have := Int.floor_le (p.1 / (2 * Real.pi))
    rw [le_div_iff₀ h2] at this
    push_cast
    linarith
  · have := Int.lt_floor_add_one (p.1 / (2 * Real.pi))
    rw [div_lt_iff₀ h2] at this
    push_cast
    linarith

/-- The differential after `k` turns along the curve. -/
theorem mfderiv_turn (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V) (k : ℤ) (p a : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) I V (p.1 + k * (2 * Real.pi), (τ ^ k) p.2) (a.1, (τ ^ k) a.2) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) I V p a := by
  let L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((τ ^ k).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)
  have hS : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (fun r : ℝ × ℂ => (r.1 + k * (2 * Real.pi), (τ ^ k) r.2)) p L := by
    refine HasFDerivAt.hasMFDerivAt ?_
    exact (L.hasFDerivAt.add_const ((k * (2 * Real.pi) : ℝ), (0 : ℂ))).congr_of_eventuallyEq
      (.of_forall fun r => Prod.ext rfl (add_zero _).symm)
  have h1 := ((hd.contMDiff (p.1 + k * (2 * Real.pi), (τ ^ k) p.2)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p hS
  rw [show V ∘ (fun r : ℝ × ℂ => (r.1 + k * (2 * Real.pi), (τ ^ k) r.2)) = V from
    funext fun r => ((hV r _).2 ⟨k, rfl⟩).symm] at h1
  rw [h1.mfderiv]
  rfl

omit hV in
/-- A function which is reflected by each turn is changed by `τ ^ k` by `k` turns. -/
theorem apply_add_int_mul {f : ℝ → ℝ × ℂ} (hf : ∀ t, f (t + 2 * Real.pi) = ((f t).1, τ (f t).2))
    (k : ℤ) (t : ℝ) : f (t + k * (2 * Real.pi)) = ((f t).1, (τ ^ k) (f t).2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      t + ((n : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi by push_cast; ring, hf, ih,
      add_comm (n : ℤ) 1, zpow_one_add]
    rfl
  | pred n ih =>
    have h := hf (t + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [show t + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
      t + ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih] at h
    refine Prod.ext (congrArg Prod.fst h).symm (τ.injective ((congrArg Prod.snd h).symm.trans ?_))
    show (τ ^ (-n : ℤ)) (f t).2 = (τ * τ ^ (-n - 1 : ℤ)) (f t).2
    rw [← zpow_one_add, add_sub_cancel]

/-- **Straightening.**  A relative vector field is homologous to one which runs against the curve
on the neighbourhood. -/
theorem exists_straight [IsManifold I ∞ M] [T2Space M]
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V) (hτ : ∀ w, τ (τ w) = w)
    (hG : IsRelativeVectorField I G) :
    ∃ u : ∀ x : M, TangentSpace I x, IsRelativeVectorField I u ∧ Homologous I G u ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → u (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (-1, 0) := by
  -- the field in the coordinates
  let c : ℝ × ℂ → ℝ × ℂ := fun p => (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p).inverse (G (V p))
  have hcV : ∀ p, mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (c p) = G (V p) := fun p =>
    (isInvertible_mfderiv_of_isLocalDiffeomorph hd p).self_apply_inverse _
  have hc : Continuous c := by
    have h := Manifold.continuousOn_inverse_mfderiv (I := 𝓘(ℝ, ℝ × ℂ)) (I' := I) (f := V)
      (γ := id) (σ := fun p => G (V p)) (s := univ)
      (fun p _ => (hd.contMDiff.of_le (by simp)).contMDiffAt)
      (fun p _ => isInvertible_mfderiv_of_isLocalDiffeomorph hd p) continuousOn_id
      (hG.1.comp hd.contMDiff.continuous).continuousOn
    exact (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).continuous).comp (continuousOn_univ.1 h)
  have hc0 : ∀ p, c p ≠ 0 := fun p h => hG.2.1 (V p) <| by
    rw [← hcV p, h]
    exact map_zero _
  have hck : ∀ (k : ℤ) (p : ℝ × ℂ),
      c (p.1 + k * (2 * Real.pi), (τ ^ k) p.2) = ((c p).1, (τ ^ k) (c p).2) := fun k p => by
    refine (isInvertible_mfderiv_of_isLocalDiffeomorph hd _).injective ((hcV _).trans ?_)
    refine Eq.trans ?_ (mfderiv_turn hV hd k p (c p)).symm
    refine Eq.trans ?_ (hcV p).symm
    exact congrArg (fun x => (G x : E)) ((hV p _).2 ⟨k, rfl⟩).symm
  -- its values on the curve are contracted
  have hT0 : ∀ v : ℝ × ℂ, v ≠ 0 → (v.1, τ v.2) ≠ 0 := fun v hv h => hv <| by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
    exact Prod.ext h1 (τ.map_eq_zero_iff.1 h2)
  let T : {v : ℝ × ℂ // v ≠ 0} → {v : ℝ × ℂ // v ≠ 0} := fun v => ⟨(v.1.1, τ v.1.2), hT0 v.1 v.2⟩
  have := Locus.simplyConnectedSpace_ne_zero_of_finrank (F := ℝ × ℂ) (by simp)
  obtain ⟨K, hK, hKp, hK0, hK1⟩ := Locus.exists_twisted_homotopy_const (T := T)
    (Continuous.subtype_mk (by fun_prop) _) (fun v => Subtype.ext (Prod.ext rfl (hτ _)))
    (p := ⟨(-1, 0), by simp⟩) (Subtype.ext (by simp [T])) (c := fun t => ⟨c (t, 0), hc0 _⟩)
    (Continuous.subtype_mk (by fun_prop) _) fun t => Subtype.ext (by simpa using hck 1 (t, 0))
  have hKk : ∀ (k : ℤ) (s t : ℝ),
      (K (s, t + k * (2 * Real.pi))).1 = ((K (s, t)).1.1, (τ ^ k) (K (s, t)).1.2) := fun k s =>
    apply_add_int_mul (f := fun t => (K (s, t)).1) (fun t => congrArg Subtype.val (hKp s t)) k
  let a : ℝ → ℝ := fun r => max 0 (min 1 (4 - 2 * r))
  let b : ℝ → ℝ := fun r => max 0 (min 1 (3 - 2 * r))
  let early : ℝ → ℝ := fun s => max 0 (min 1 (2 * s))
  let late : ℝ → ℝ := fun s => max 0 (2 * s - 1)
  let g : ℝ × ℝ × ℂ → ℝ × ℂ := fun q => c (q.2.1, (1 - early q.1 * a ‖q.2.2‖) • q.2.2) +
    ((K (late q.1 * b ‖q.2.2‖, q.2.1)).1 - c (q.2.1, 0))
  have hb0 : ∀ r, 3 / 2 ≤ r → b r = 0 := fun r hr =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  -- in the first half the values move to those on the curve, in the second these are contracted
  have hfirst : ∀ s p, late s * b ‖p.2‖ = 0 →
      g (s, p) = c (p.1, (1 - early s * a ‖p.2‖) • p.2) := fun s p h => by
    simp [g, h, hK0 0 p.1 le_rfl]
  have hsecond : ∀ s p, late s * b ‖p.2‖ ≠ 0 → g (s, p) = (K (late s * b ‖p.2‖, p.1)).1 := by
    intro s p h
    obtain ⟨hs, hp⟩ := mul_ne_zero_iff.1 h
    have h1 : a ‖p.2‖ = 1 := by
      have : ‖p.2‖ < 3 / 2 := lt_of_not_ge fun hge => hp (hb0 _ hge)
      simp only [a]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have h2 : early s = 1 := by
      have : 0 < 2 * s - 1 := lt_of_not_ge fun hge => hs (max_eq_left hge)
      simp only [early]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [g, h1, h2]
  have hgk : ∀ (k : ℤ) (s : ℝ) (p : ℝ × ℂ), g (s, p.1 + k * (2 * Real.pi), (τ ^ k) p.2) =
      ((g (s, p)).1, (τ ^ k) (g (s, p)).2) := fun k s p => by
    have h1 := hck k (p.1, (1 - early s * a ‖p.2‖) • p.2)
    have h2 := hck k (p.1, 0)
    rw [map_smul] at h1
    rw [map_zero] at h2
    simp only [g, (τ ^ k).norm_map, h1, h2, hKk]
    exact Prod.ext rfl (by simp)
  obtain ⟨u, hu, hGu, hin, -⟩ := exists_homologous_of_isLocalDiffeomorph (R := 2) (g := g) hd
    (fun p q => norm_snd_eq hV) (isClosed_image_neighborhood hV hd.contMDiff.continuous) hG
    ((hc.comp (by fun_prop)).add ((continuous_subtype_val.comp (hK.comp (by fun_prop))).sub
      (hc.comp (by fun_prop))))
    (fun s p q h => by
      obtain ⟨k, rfl⟩ := (hV p q).1 h
      rw [hgk]
      exact (mfderiv_turn hV hd k p (g (s, p))).symm)
    (fun s p hp => by
      rw [hfirst s p (by rw [hb0 _ (by rw [hp]; norm_num), mul_zero]),
        show a ‖p.2‖ = 0 by simp [a, hp]; norm_num]
      simpa using hcV p)
    (fun p _ => by
      rw [hfirst 0 p (by simp [late]), show early 0 = 0 by simp [early]]
      simpa using hcV p)
    fun s _ p _ => by
      rcases eq_or_ne (late s * b ‖p.2‖) 0 with h | h
      · rw [hfirst s p h]
        exact hc0 _
      · rw [hsecond s p h]
        exact (K _).2
  refine ⟨u, hu, hGu, fun p hp => (hin p (hp.trans one_le_two)).trans ?_⟩
  have h1 : late 1 * b ‖p.2‖ = 1 := by
    simp only [late, b]
    rw [min_eq_left (by linarith)]
    norm_num
  rw [hsecond 1 p (by rw [h1]; exact one_ne_zero), h1, hK1 1 _ le_rfl]

/-- **A field that runs against the curve is turned over.** -/
theorem exists_turned_over [IsManifold I ∞ M] [T2Space M]
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V) (hG : IsRelativeVectorField I G)
    (h : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → G (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (-1, 0)) :
    ∃ v : ∀ x : M, TangentSpace I x, IsRelativeVectorField I v ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → v (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (twistCoords p.2)) ∧
      ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = G x := by
  have hc : Continuous fun p : ℝ × ℝ × ℂ => twistCoords p.2.2 := by
    unfold twistCoords
    have := Real.continuous_sinc
    fun_prop
  obtain ⟨F, hF, hin, hoff⟩ := exists_replace_of_isLocalDiffeomorph (R := 1) hd
    (fun p q => norm_snd_eq hV) (isClosed_image_neighborhood hV hd.contMDiff.continuous) hG.1 hc
    (fun s p q h => by
      obtain ⟨k, rfl⟩ := (hV p q).1 h
      have e : twistCoords ((τ ^ k) p.2) = ((twistCoords p.2).1, (τ ^ k) (twistCoords p.2).2) := by
        simp only [twistCoords, (τ ^ k).norm_map, ← Complex.real_smul, map_smul]
      dsimp only
      rw [e]
      exact (mfderiv_turn hV hd k p (twistCoords p.2)).symm)
    fun s p hp => by rw [twistCoords_of_norm_eq_one hp, h p hp.le]
  refine ⟨F 0, ⟨hF.comp (continuous_const.prodMk continuous_id), fun x => ?_, fun x hx => ?_⟩,
    hin 0, hoff 0⟩
  · by_cases hx : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V p = x
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hin 0 p hp]
      exact fun h0 => twistCoords_ne_zero p.2
        ((isInvertible_mfderiv_of_isLocalDiffeomorph hd p).injective (h0.trans (map_zero _).symm))
    · rw [hoff 0 x fun p hp e => hx ⟨p, hp, e⟩]
      exact hG.2.1 x
  · rw [hoff 0 x fun p _ e => notMem_boundary_of_isLocalDiffeomorph hd p (e ▸ hx)]
    exact hG.2.2 x hx

end SmoothEulerStructure
