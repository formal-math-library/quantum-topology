import Canon.Lemmas.Bordism.MorseFunction
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The regular interval theorem

A bordism carrying a smooth function without critical points which is the collar coordinate near
the two ends is a cylinder: it is equivalent to the bordism attached to an orientation-preserving
diffeomorphism of its incoming onto its outgoing end.

## Main results

* `BordismB.exists_equiv_ofDiffeo_of_mfderiv_ne_zero`: the regular interval theorem, in every
  dimension.
* `BordismB.IsMorseOn.exists_equiv_ofDiffeo`: a two-dimensional bordism with an adapted Morse
  function without critical points is equivalent to the bordism of a diffeomorphism.

## Route

* `BordismB.exists_isCollarAdapted`: by compactness the function `f` is the collar coordinate on
  collars of some height `ρ`, and the points of level below `a + ρ` or above `b - ρ` lie on these
  collars (`BordismB.IsCollarAdapted`).
* `BordismB.IsCollarAdapted.exists_field`: a partition of unity gives a smooth vector field `X`
  with `df X = 1` which is the direction of the collar coordinate near the incoming end and the
  opposite direction near the outgoing end.
* `BordismB.IsCollarAdapted.exists_isLevelFlow`: the field `X`, cut off near the boundary, has a
  complete flow (`Manifold.exists_contMDiff_flow`), which raises the level at unit speed away from
  the ends and moves along the lines of the collars (`BordismB.IsLevelFlow`).
* `BordismB.IsLevelFlow.exists_transfer`: flowing from a level of the in-collar to a level of the
  out-collar is a diffeomorphism `ψ` of the incoming onto the outgoing end.
* `BordismB.levelParam`, `BordismB.IsLevelFlow.exists_diffeomorph_cylinder`: the collars and the
  flow lines parametrise the bordism by the cylinder `[0, 1] × M`, after a reparametrisation of
  the levels (`BordismB.exists_levelReparam`) which makes the parametrisation agree with the
  standard collars of the cylinder near the boundary.
* `BordismB.exists_equiv_ofDiffeo_of_diffeomorph` recognises the bordism of `ψ`.
-/

open scoped Manifold ContDiff Topology Bundle
open Set Function Manifold Bundle

noncomputable section

namespace Manifold

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {A : Type*} [TopologicalSpace A] [ChartedSpace H' A]

/-- The velocity of a line `t ↦ c (s + σ t, x)` of a collar `c`, at a time where it is off the
end of the collar. -/
theorem hasMFDerivAt_collar_line {c : EuclideanHalfSpace 1 × X → A} (s σ : ℝ) (x : X) {t : ℝ}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c (halfLineMk (s + σ * t), x))
    (ht : 0 < s + σ * t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => c (halfLineMk (s + σ * t), x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk (s + σ * t), x)
        ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : E)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => s + σ * t) t
      (σ • ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id (𝕜 := ℝ) t).const_mul σ).const_add s).hasMFDerivAt
  have h2 := hasMFDerivAt_halfLineMk ht
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => halfLineMk (s + σ * t)) t
      (((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (σ • ContinuousLinearMap.id ℝ ℝ)) :=
    HasMFDerivAt.comp t h2 h1
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun _ : ℝ => x) t
      (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace J x) :=
    hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := J) x t
  have h5 := h3.prodMk h4
  have h6 := HasMFDerivAt.comp t hc.hasMFDerivAt h5
  refine h6.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
  show mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk (s + σ * t), x)
      (((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm (σ * r) : EuclideanSpace ℝ (Fin 1)),
        (0 : E)) =
    r • (σ • mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk (s + σ * t), x)
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : E)))
  have key : ∀ (L : EuclideanSpace ℝ (Fin 1) × E →L[ℝ] E') (u w : EuclideanSpace ℝ (Fin 1) × E)
      (k : ℝ), u = k • w → L u = k • L w := fun L u w k h => by rw [h, map_smul]
  rw [smul_smul]
  refine key _ _ _ _ (Prod.ext ?_ ?_)
  · ext i
    fin_cases i
    simp [mul_comm]
  · simp

/-- If a vector field `Y` is `σ` times the image of the unit field of the half line along a
collar `c` where the collar coordinate lies in `(α, β)`, and the integral curves of `Y` are the
orbits of `Θ`, then `Θ` moves the points of the collar along its lines. -/
theorem flow_collar_eq {Θ : ℝ → A → A} {Y : (x : A) → TangentSpace I x}
    (huniq : ∀ (γ : ℝ → A) (a b : ℝ), 0 ∈ Ioo a b → IsMIntegralCurveOn γ Y (Ioo a b) →
      ∀ t ∈ Ioo a b, γ t = Θ t (γ 0))
    {c : EuclideanHalfSpace 1 × X → A} (hc : ∀ p, MDifferentiableAt ((𝓡∂ 1).prod J) I c p)
    {σ α β : ℝ} (hα : 0 ≤ α)
    (hY : ∀ q : EuclideanHalfSpace 1 × X, halfLineCoord q.1 ∈ Ioo α β →
      Y (c q) = σ • mfderiv ((𝓡∂ 1).prod J) I c q
        ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : E)))
    {s t₁ t₂ : ℝ} (hint : ∀ t ∈ Ioo t₁ t₂, s + σ * t ∈ Ioo α β) (h0 : (0 : ℝ) ∈ Ioo t₁ t₂)
    {r : ℝ} (hr : r ∈ Ioo t₁ t₂) (x : X) :
    Θ r (c (halfLineMk s, x)) = c (halfLineMk (s + σ * r), x) := by
  have hγ : IsMIntegralCurveOn (fun t : ℝ => c (halfLineMk (s + σ * t), x)) Y (Ioo t₁ t₂) := by
    intro t ht
    have h1 := hint t ht
    have hpos : 0 < s + σ * t := lt_of_le_of_lt hα h1.1
    have h2 := hasMFDerivAt_collar_line (J := J) (I := I) s σ x (hc _) hpos
    have h3 := hY (halfLineMk (s + σ * t), x) (by
      rw [halfLineCoord_mk_of_nonneg hpos.le]
      exact h1)
    have h2' := h2.hasMFDerivWithinAt (s := Ioo t₁ t₂)
    rw [← h3] at h2'
    exact h2'
  have h4 := huniq _ t₁ t₂ h0 hγ r hr
  simp only [mul_zero, add_zero] at h4
  exact h4.symm

end Curve

end Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The function `f` on the bordism `W` is adapted to the collars up to height `ρ`, with values
`a` at the incoming and `b` at the outgoing end: on the collars of height `ρ` it is the collar
coordinate, shifted by `a` at the incoming end and subtracted from `b` at the outgoing end, and
the points where `f < a + ρ` or `b - ρ < f` lie in these collars. -/
structure IsCollarAdapted (W : BordismB M N) (f : W.carrier → ℝ) (a b ρ : ℝ) : Prop where
  /-- The height is positive. -/
  pos : 0 < ρ
  /-- The two collars of height `ρ` lie at different levels. -/
  lt : a + 2 * ρ < b
  /-- On the in-collar the function is the collar coordinate shifted by `a`. -/
  inCollar : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ρ →
    f (W.inCollar p) = a + p.1.1 0
  /-- On the out-collar the function is `b` minus the collar coordinate. -/
  outCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ρ →
    f (W.outCollar p) = b - p.1.1 0
  /-- The points of level below `a + ρ` lie in the in-collar. -/
  exists_inCollar : ∀ w, f w < a + ρ →
    ∃ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ρ ∧ W.inCollar p = w
  /-- The points of level above `b - ρ` lie in the out-collar. -/
  exists_outCollar : ∀ w, b - ρ < f w →
    ∃ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ρ ∧ W.outCollar p = w
  /-- All levels lie between `a` and `b`. -/
  mem_Icc : ∀ w, f w ∈ Icc a b

variable {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}

/-- The points of a bordism at which a continuous function, equal to `a` plus the collar
coordinate near the incoming end and larger than `a` off that end, takes values close to `a` lie
in the in-collar. -/
theorem exists_forall_lt_exists_inCollar (hf : Continuous f)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      f (W.inCollar p) = a + p.1.1 0)
    (hgt : ∀ w, w ∉ W.inCollar '' {p | p.1.1 0 = 0} → a < f w) :
    ∃ η : ℝ, 0 < η ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η → f (W.inCollar p) = a + p.1.1 0) ∧
      ∀ w, f w < a + η →
        ∃ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η ∧ W.inCollar p = w := by
  obtain ⟨ε, hε, hinε⟩ := hin
  set U : Set W.carrier := W.inCollar '' {p | p.1.1 0 < ε} with hU
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hUo : IsOpen U := W.isOpenEmbedding_inCollar.isOpenMap _ hopen
  have hK : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
  have hKgt : ∀ w ∈ Uᶜ, a < f w := by
    intro w hw
    refine hgt w ?_
    rintro ⟨p, hp, rfl⟩
    refine hw ⟨p, ?_, rfl⟩
    have hp0 : p.1.1 0 = 0 := hp
    show p.1.1 0 < ε
    rw [hp0]
    exact hε
  have key : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ w ∈ Uᶜ, a + η ≤ f w := by
    rcases (Uᶜ).eq_empty_or_nonempty with h0 | hne
    · exact ⟨ε, hε, le_rfl, fun w hw => by rw [h0] at hw; exact hw.elim⟩
    · obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      refine ⟨min ε (f w₀ - a), lt_min hε (sub_pos.2 (hKgt w₀ hw₀)), min_le_left _ _, ?_⟩
      intro w hw
      have h1 : f w₀ ≤ f w := hmin hw
      have h2 : min ε (f w₀ - a) ≤ f w₀ - a := min_le_right _ _
      linarith
  obtain ⟨η, hη, hηε, hηK⟩ := key
  refine ⟨η, hη, fun p hp => hinε p (lt_of_lt_of_le hp hηε), fun w hw => ?_⟩
  have hwU : w ∈ U := by
    by_contra hc
    have := hηK w hc
    linarith
  obtain ⟨p, hp, rfl⟩ := hwU
  refine ⟨p, ?_, rfl⟩
  have hp' : p.1.1 0 < ε := hp
  rw [hinε p hp'] at hw
  linarith

/-- The points of a bordism at which a continuous function, equal to `b` minus the collar
coordinate near the outgoing end and smaller than `b` off that end, takes values close to `b`
lie in the out-collar. -/
theorem exists_forall_lt_exists_outCollar (hf : Continuous f)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      f (W.outCollar p) = b - p.1.1 0)
    (hlt : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} → f w < b) :
    ∃ η : ℝ, 0 < η ∧
      (∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η → f (W.outCollar p) = b - p.1.1 0) ∧
      ∀ w, b - η < f w →
        ∃ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η ∧ W.outCollar p = w := by
  obtain ⟨ε, hε, houtε⟩ := hout
  set U : Set W.carrier := W.outCollar '' {p | p.1.1 0 < ε} with hU
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hUo : IsOpen U := W.isOpenEmbedding_outCollar.isOpenMap _ hopen
  have hK : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
  have hKlt : ∀ w ∈ Uᶜ, f w < b := by
    intro w hw
    refine hlt w ?_
    rintro ⟨p, hp, rfl⟩
    refine hw ⟨p, ?_, rfl⟩
    have hp0 : p.1.1 0 = 0 := hp
    show p.1.1 0 < ε
    rw [hp0]
    exact hε
  have key : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ w ∈ Uᶜ, f w ≤ b - η := by
    rcases (Uᶜ).eq_empty_or_nonempty with h0 | hne
    · exact ⟨ε, hε, le_rfl, fun w hw => by rw [h0] at hw; exact hw.elim⟩
    · obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
      refine ⟨min ε (b - f w₀), lt_min hε (sub_pos.2 (hKlt w₀ hw₀)), min_le_left _ _, ?_⟩
      intro w hw
      have h1 : f w ≤ f w₀ := hmax hw
      have h2 : min ε (b - f w₀) ≤ b - f w₀ := min_le_right _ _
      linarith
  obtain ⟨η, hη, hηε, hηK⟩ := key
  refine ⟨η, hη, fun p hp => houtε p (lt_of_lt_of_le hp hηε), fun w hw => ?_⟩
  have hwU : w ∈ U := by
    by_contra hc
    have := hηK w hc
    linarith
  obtain ⟨p, hp, rfl⟩ := hwU
  refine ⟨p, ?_, rfl⟩
  have hp' : p.1.1 0 < ε := hp
  rw [houtε p hp'] at hw
  linarith

/-- A continuous function on a bordism which is the collar coordinate near the two ends, shifted
by `a` at the incoming end and subtracted from `b` at the outgoing end, and takes values strictly
between `a` and `b` off the boundary, is adapted to the collars up to some height. -/
theorem exists_isCollarAdapted (hf : Continuous f) (hab : a < b)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      f (W.inCollar p) = a + p.1.1 0)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      f (W.outCollar p) = b - p.1.1 0)
    (hmem : ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier → f x ∈ Ioo a b) :
    ∃ ρ : ℝ, IsCollarAdapted W f a b ρ := by
  -- the values on the two ends
  have hin0 : ∀ w ∈ W.inCollar '' {p | p.1.1 0 = 0}, f w = a := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ε, hε, h⟩ := hin
    have hp0 : p.1.1 0 = 0 := hp
    rw [h p (by rw [hp0]; exact hε), hp0, add_zero]
  have hout0 : ∀ w ∈ W.outCollar '' {p | p.1.1 0 = 0}, f w = b := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ε, hε, h⟩ := hout
    have hp0 : p.1.1 0 = 0 := hp
    rw [h p (by rw [hp0]; exact hε), hp0, sub_zero]
  have hcases : ∀ w, w ∈ W.inCollar '' {p | p.1.1 0 = 0} ∨ w ∈ W.outCollar '' {p | p.1.1 0 = 0} ∨
      f w ∈ Ioo a b := by
    intro w
    by_cases hw : w ∈ (𝓡∂ (m + 1)).boundary W.carrier
    · rw [W.boundary_eq] at hw
      rcases hw with hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (hmem w hw))
  have hgt : ∀ w, w ∉ W.inCollar '' {p | p.1.1 0 = 0} → a < f w := by
    intro w hw
    rcases hcases w with h | h | h
    · exact (hw h).elim
    · rw [hout0 w h]; exact hab
    · exact h.1
  have hlt : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} → f w < b := by
    intro w hw
    rcases hcases w with h | h | h
    · rw [hin0 w h]; exact hab
    · exact (hw h).elim
    · exact h.2
  obtain ⟨η₁, hη₁, h1, h1'⟩ := exists_forall_lt_exists_inCollar hf hin hgt
  obtain ⟨η₂, hη₂, h2, h2'⟩ := exists_forall_lt_exists_outCollar hf hout hlt
  set ρ : ℝ := min (min η₁ η₂) ((b - a) / 4) with hρ
  have hρ1 : ρ ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ (b - a) / 4 := min_le_right _ _
  have hρpos : 0 < ρ := lt_min (lt_min hη₁ hη₂) (by linarith)
  refine ⟨ρ, hρpos, by linarith, fun p hp => h1 p (lt_of_lt_of_le hp hρ1),
    fun p hp => h2 p (lt_of_lt_of_le hp hρ2), fun w hw => ?_, fun w hw => ?_, fun w => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := h1' w (by linarith)
    refine ⟨p, ?_, rfl⟩
    rw [h1 p hp] at hw
    linarith
  · obtain ⟨p, hp, rfl⟩ := h2' w (by linarith)
    refine ⟨p, ?_, rfl⟩
    rw [h2 p hp] at hw
    linarith
  · rcases hcases w with h | h | h
    · rw [hin0 w h]; exact ⟨le_rfl, hab.le⟩
    · rw [hout0 w h]; exact ⟨hab.le, le_rfl⟩
    · exact ⟨h.1.le, h.2.le⟩

variable {ρ : ℝ}

/-- Along the in-collar a collar-adapted function has derivative `1` in the direction of the
collar coordinate. -/
theorem IsCollarAdapted.mfderiv_inCollar (h : IsCollarAdapted W f a b ρ)
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {p : EuclideanHalfSpace 1 × M.carrier}
    (hp : p.1.1 0 < ρ) :
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (W.inCollar p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar p
        ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin m)))) = (1 : ℝ) := by
  refine Manifold.mfderiv_apply_mfderiv_collar (κ := a) (σ := (1 : ℝ))
    ((W.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp)) ?_
  have hopen : IsOpen {q : EuclideanHalfSpace 1 × M.carrier | q.1.1 0 < ρ} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds hp] with q hq
  rw [h.inCollar q hq, one_mul]
  rfl

/-- Along the out-collar a collar-adapted function has derivative `-1` in the direction of the
collar coordinate. -/
theorem IsCollarAdapted.mfderiv_outCollar (h : IsCollarAdapted W f a b ρ)
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {p : EuclideanHalfSpace 1 × N.carrier}
    (hp : p.1.1 0 < ρ) :
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (W.outCollar p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar p
        ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin m)))) = (-1 : ℝ) := by
  refine Manifold.mfderiv_apply_mfderiv_collar (κ := b) (σ := (-1 : ℝ))
    ((W.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp)) ?_
  have hopen : IsOpen {q : EuclideanHalfSpace 1 × N.carrier | q.1.1 0 < ρ} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds hp] with q hq
  rw [h.outCollar q hq, neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- The image of the unit field of the half-line factor under a collar, transported to the
manifold by the inverse of the collar, is a smooth vector field on the image of the collar. -/
theorem contMDiffOn_collarField {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [Nonempty X]
    {c : EuclideanHalfSpace 1 × X → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hi : Injective c) :
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
      (fun y => (⟨y, mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (Function.invFun c y)
        ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin m)))⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier))
      (range c) := by
  rintro _ ⟨p, rfl⟩
  have hg : Function.invFun c (c p) = p := Function.leftInverse_invFun hi p
  have h1 : ContMDiffAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (Function.invFun c) (c p) :=
    (Manifold.isLocalDiffeomorphAt_invFun hc hi p).contMDiffAt
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)).tangent (𝓡∂ (m + 1)).tangent ∞
      (tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c) :=
    hc.contMDiff.contMDiff_tangentMap le_rfl
  have h3 := Manifold.contMDiff_halfLineField (J := 𝓡 m) (X := X)
  have h4 : ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
      (fun y => tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c
        (⟨Function.invFun c y, ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin m)))⟩ :
          TangentBundle ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × X))) (c p) :=
    (h2.comp h3).contMDiffAt.comp (c p) h1
  refine h4.contMDiffWithinAt.congr ?_ ?_
  · rintro _ ⟨q, rfl⟩
    have hq : Function.invFun c (c q) = q := Function.leftInverse_invFun hi q
    rw [hq]
    rfl
  · rw [hg]
    rfl

/-- A smooth function without critical points that is adapted to the collars has a smooth vector
field along which its derivative is `1` and which, on smaller collars, is the image of the
direction of the collar coordinate at the incoming end and of the opposite direction at the
outgoing end. -/
theorem IsCollarAdapted.exists_field (h : IsCollarAdapted W f a b ρ)
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) {δ : ℝ} (hδ : δ < ρ) :
    ∃ X : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x,
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier)) ∧
      (∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (X x) = (1 : ℝ)) ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 ≤ δ →
        X (W.inCollar p) = mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar p
          ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin m)))) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 ≤ δ →
        X (W.outCollar p) = -mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar p
          ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin m))) := by
  classical
  have hfc : Continuous f := hf.continuous
  -- the conditions on the value of the field at a point
  let t : (x : W.carrier) → Set (TangentSpace (𝓡∂ (m + 1)) x) := fun x =>
    {v | mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x v = (1 : ℝ) ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 ≤ δ → W.inCollar p = x →
        (v : EuclideanSpace ℝ (Fin (m + 1))) =
          mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar p
            ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
              (0 : EuclideanSpace ℝ (Fin m)))) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 ≤ δ → W.outCollar p = x →
        (v : EuclideanSpace ℝ (Fin (m + 1))) =
          -mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar p
            ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
              (0 : EuclideanSpace ℝ (Fin m)))}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v₁ hv₁ v₂ hv₂ c₁ c₂ _ _ hc
    have key : ∀ u : EuclideanSpace ℝ (Fin (m + 1)), c₁ • u + c₂ • u = u := fun u => by
      rw [← add_smul, hc, one_smul]
    refine ⟨?_, fun p hp hpx => ?_, fun p hp hpx => ?_⟩
    · rw [map_add, map_smul, map_smul, hv₁.1, hv₂.1]
      show c₁ * 1 + c₂ * 1 = 1
      rw [mul_one, mul_one, hc]
    · have e1 := hv₁.2.1 p hp hpx
      have e2 := hv₂.2.1 p hp hpx
      show c₁ • (v₁ : EuclideanSpace ℝ (Fin (m + 1))) + c₂ • (v₂ : EuclideanSpace ℝ (Fin (m + 1)))
        = _
      rw [e1, e2]
      exact key _
    · have e1 := hv₁.2.2 p hp hpx
      have e2 := hv₂.2.2 p hp hpx
      show c₁ • (v₁ : EuclideanSpace ℝ (Fin (m + 1))) + c₂ • (v₂ : EuclideanSpace ℝ (Fin (m + 1)))
        = _
      rw [e1, e2]
      exact key _
  have hloc : ∀ x₀ : W.carrier, ∃ U ∈ 𝓝 x₀,
      ∃ s : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x,
        ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
          (fun x => (⟨x, s x⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases h1 : f x₀ < a + ρ
    · -- near the incoming end: the image of the collar direction
      obtain ⟨p₀, -, -⟩ := h.exists_inCollar x₀ h1
      have : Nonempty M.carrier := ⟨p₀.2⟩
      refine ⟨f ⁻¹' Iio (a + ρ), (isOpen_Iio.preimage hfc).mem_nhds h1,
        fun y => mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar
          (Function.invFun W.inCollar y)
          ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin m))), ?_, ?_⟩
      · refine (contMDiffOn_collarField W.isLocalDiffeomorph_inCollar
          W.injective_inCollar).mono fun y hy => ?_
        obtain ⟨p, -, rfl⟩ := h.exists_inCollar y hy
        exact mem_range_self p
      · intro y hy
        obtain ⟨p, hp, rfl⟩ := h.exists_inCollar y hy
        have hg : Function.invFun W.inCollar (W.inCollar p) = p :=
          Function.leftInverse_invFun W.injective_inCollar p
        refine ⟨?_, fun p' _ hp' => ?_, fun q _ hq => ?_⟩
        · beta_reduce
          rw [hg]
          exact h.mfderiv_inCollar hf hp
        · beta_reduce
          rw [hg, W.injective_inCollar hp']
        · exact (W.inCollar_ne_outCollar p q hq.symm).elim
    · by_cases h2 : b - ρ < f x₀
      · -- near the outgoing end: the image of the opposite of the collar direction
        obtain ⟨p₀, -, -⟩ := h.exists_outCollar x₀ h2
        have : Nonempty N.carrier := ⟨p₀.2⟩
        refine ⟨f ⁻¹' Ioi (b - ρ), (isOpen_Ioi.preimage hfc).mem_nhds h2,
          fun y => -mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar
            (Function.invFun W.outCollar y)
            ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
              (0 : EuclideanSpace ℝ (Fin m))), ?_, ?_⟩
        · refine ((contMDiffOn_collarField W.isLocalDiffeomorph_outCollar
            W.injective_outCollar).mono fun y hy => ?_).neg_section
          obtain ⟨p, -, rfl⟩ := h.exists_outCollar y hy
          exact mem_range_self p
        · intro y hy
          obtain ⟨p, hp, rfl⟩ := h.exists_outCollar y hy
          have hg : Function.invFun W.outCollar (W.outCollar p) = p :=
            Function.leftInverse_invFun W.injective_outCollar p
          refine ⟨?_, fun q _ hq => ?_, fun p' _ hp' => ?_⟩
          · beta_reduce
            rw [hg, map_neg, h.mfderiv_outCollar hf hp]
            exact neg_neg (1 : ℝ)
          · exact (W.inCollar_ne_outCollar q p hq).elim
          · beta_reduce
            rw [hg, W.injective_outCollar hp']
      · -- away from the ends: a local field normalised by the function
        obtain ⟨U, hU, Z, hZ, hZ1⟩ := Manifold.exists_local_field_mfderiv_eq_one hf (hreg x₀)
        have h3 : a + δ < f x₀ := by linarith
        have h4 : f x₀ < b - δ := by linarith
        refine ⟨U ∩ f ⁻¹' Ioo (a + δ) (b - δ),
          Filter.inter_mem hU ((isOpen_Ioo.preimage hfc).mem_nhds ⟨h3, h4⟩), Z,
          hZ.mono inter_subset_left, fun y hy => ⟨hZ1 y hy.1, fun p hp hpy => ?_,
            fun p hp hpy => ?_⟩⟩
        · exfalso
          have e1 : f y = a + p.1.1 0 := by
            rw [← hpy]
            exact h.inCollar p (lt_of_le_of_lt hp hδ)
          have e2 : a + δ < f y := hy.2.1
          linarith
        · exfalso
          have e1 : f y = b - p.1.1 0 := by
            rw [← hpy]
            exact h.outCollar p (lt_of_le_of_lt hp hδ)
          have e2 : f y < b - δ := hy.2.2
          linarith
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ (m + 1))
    (TangentSpace (𝓡∂ (m + 1))) (n := ⊤) t ht hloc
  exact ⟨fun x => s x, s.contMDiff, fun x => (hs x).1, fun p hp => (hs _).2.1 p hp rfl,
    fun p hp => (hs _).2.2 p hp rfl⟩

/-- `Θ` is a flow on the bordism `W` which raises the level of the function `f`, adapted to the
collars up to height `8 ε`, at unit speed between the levels `a + 2 ε` and `b - 2 ε`, and which
moves along the lines of the collars where the collar coordinate lies between `2 ε` and
`7 ε`. -/
structure IsLevelFlow (W : BordismB M N) (f : W.carrier → ℝ) (a b ε : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) : Prop where
  /-- The function is adapted to the collars up to height `8 ε`. -/
  adapted : IsCollarAdapted W f a b (8 * ε)
  /-- The flow is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞
    (fun p : ℝ × W.carrier => Θ p.1 p.2)
  /-- At time `0` the flow is the identity. -/
  zero : ∀ w, Θ 0 w = w
  /-- The flow is additive in time. -/
  add : ∀ s t w, Θ (s + t) w = Θ s (Θ t w)
  /-- Between the levels `a + 2 ε` and `b - 2 ε` the flow raises the level at unit speed. -/
  level : ∀ w r, f w ∈ Icc (a + 2 * ε) (b - 2 * ε) → f w + r ∈ Icc (a + 2 * ε) (b - 2 * ε) →
    f (Θ r w) = f w + r
  /-- The flow moves the points of the in-collar along its lines. -/
  inCollar : ∀ s r x, s ∈ Ioo (2 * ε) (7 * ε) → s + r ∈ Ioo (2 * ε) (7 * ε) →
    Θ r (W.inCollar (halfLineMk s, x)) = W.inCollar (halfLineMk (s + r), x)
  /-- The flow moves the points of the out-collar backwards along its lines. -/
  outCollar : ∀ s r y, s ∈ Ioo (2 * ε) (7 * ε) → s - r ∈ Ioo (2 * ε) (7 * ε) →
    Θ r (W.outCollar (halfLineMk s, y)) = W.outCollar (halfLineMk (s - r), y)

/-- A smooth function without critical points that is adapted to the collars has a flow raising
its level at unit speed away from the ends. -/
theorem IsCollarAdapted.exists_isLevelFlow (h : IsCollarAdapted W f a b ρ)
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Θ : ℝ → W.carrier → W.carrier, IsLevelFlow W f a b (ρ / 8) Θ := by
  set ε := ρ / 8 with hε
  have hεpos : 0 < ε := by
    have := h.pos
    positivity
  have hρ : ρ = 8 * ε := by
    rw [hε]
    ring
  have hlt : a + 16 * ε < b := by
    have := h.lt
    linarith
  obtain ⟨X, hX, hX1, hXin, hXout⟩ := h.exists_field hf hreg (δ := 7 * ε) (by linarith)
  -- the cut-off function
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - (a + ε)) / ε) * Real.smoothTransition ((b - ε - t) / ε) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))
  have hχ0 : ∀ t, 0 ≤ χ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : ∀ t, χ t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hχin : ∀ t ∈ Icc (a + 2 * ε) (b - 2 * ε), χ t = 1 := by
    intro t ht
    have e1 : Real.smoothTransition ((t - (a + ε)) / ε) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hεpos]; linarith [ht.1])
    have e2 : Real.smoothTransition ((b - ε - t) / ε) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hεpos]; linarith [ht.2])
    simp only [hχ, e1, e2, mul_one]
  have hχout : ∀ t, t ∉ Icc (a + ε) (b - ε) → χ t = 0 := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have e1 : Real.smoothTransition ((t - (a + ε)) / ε) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hεpos.le)
      simp only [hχ, e1, zero_mul]
    · have e2 : Real.smoothTransition ((b - ε - t) / ε) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hεpos.le)
      simp only [hχ, e2, mul_zero]
  -- the cut-off field and its flow
  set Y : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x := fun x => χ (f x) • X x with hY
  have hYs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier)) :=
    ContMDiff.smul_section (hχs.contMDiff.comp hf) hX
  set K : Set W.carrier := f ⁻¹' Icc (a + ε) (b - ε) with hK
  have hKc : IsCompact K := (isClosed_Icc.preimage hf.continuous).isCompact
  have hKint : ∀ x ∈ K, (𝓡∂ (m + 1)).IsInteriorPoint x := by
    intro x hx
    by_contra hc
    have hb : x ∈ (𝓡∂ (m + 1)).boundary W.carrier :=
      ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_left hc
    rw [W.boundary_eq] at hb
    rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp0 : p.1.1 0 = 0 := hp
      have e1 := h.inCollar p (by rw [hp0]; exact h.pos)
      have e2 : a + ε ≤ f (W.inCollar p) := hx.1
      linarith
    · have hp0 : p.1.1 0 = 0 := hp
      have e1 := h.outCollar p (by rw [hp0]; exact h.pos)
      have e2 : f (W.outCollar p) ≤ b - ε := hx.2
      linarith
  have hsupp : ∀ x, x ∉ K → Y x = 0 := fun x hx => by
    simp only [hY]
    rw [hχout _ hx, zero_smul]
  obtain ⟨Θ, hΘs, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ :=
    Manifold.exists_contMDiff_flow hYs hKc hKint hsupp
  refine ⟨Θ, ⟨by rw [← hρ]; exact h, hΘs, hΘ0, hΘadd, ?_, ?_, ?_⟩⟩
  · -- the level rises at unit speed
    intro w r hw hr
    have hu : ∀ t, HasDerivAt (fun t => f (Θ t w)) (χ (f (Θ t w))) t := by
      intro t
      have h1 := Manifold.hasDerivAt_comp_of_hasMFDerivAt (f := f)
        ((hf _).mdifferentiableAt (by simp)) (hΘc w t)
      have e : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (Θ t w) (Y (Θ t w)) = χ (f (Θ t w)) := by
        simp only [hY]
        rw [map_smul, hX1]
        show χ (f (Θ t w)) * (1 : ℝ) = χ (f (Θ t w))
        exact mul_one _
      rw [e] at h1
      exact h1
    have h2 := Manifold.eq_add_of_hasDerivAt_comp hu hχ0 hχ1 hχin (r := r)
      (by rw [hΘ0]; exact hw) (by rw [hΘ0]; exact hr)
    rw [hΘ0] at h2
    exact h2
  · -- the lines of the in-collar
    intro s r x hs hr
    have h1 := Manifold.flow_collar_eq (σ := 1) hΘu
      (fun p => (W.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp))
      (α := 2 * ε) (β := 7 * ε) (by positivity) ?_ (s := s) (t₁ := 2 * ε - s) (t₂ := 7 * ε - s)
      ?_ ?_ (r := r) ?_ x
    · simpa using h1
    · intro q hq
      have hq1 : 2 * ε < q.1.1 0 := hq.1
      have hq2 : q.1.1 0 < 7 * ε := hq.2
      have e1 : f (W.inCollar q) = a + q.1.1 0 := h.inCollar q (by rw [hρ]; linarith)
      simp only [hY]
      rw [hXin q hq2.le, hχin _ (by rw [e1]; exact ⟨by linarith, by linarith⟩)]
    · intro t ht
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    · exact ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
  · -- the lines of the out-collar
    intro s r y hs hr
    have h1 := Manifold.flow_collar_eq (σ := -1) hΘu
      (fun p => (W.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))
      (α := 2 * ε) (β := 7 * ε) (by positivity) ?_ (s := s) (t₁ := s - 7 * ε) (t₂ := s - 2 * ε)
      ?_ ?_ (r := r) ?_ y
    · simpa [sub_eq_add_neg] using h1
    · intro q hq
      have hq1 : 2 * ε < q.1.1 0 := hq.1
      have hq2 : q.1.1 0 < 7 * ε := hq.2
      have e1 : f (W.outCollar q) = b - q.1.1 0 := h.outCollar q (by rw [hρ]; linarith)
      simp only [hY]
      rw [hXout q hq2.le, hχin _ (by rw [e1]; exact ⟨by linarith, by linarith⟩), one_smul,
        neg_one_smul]
    · intro t ht
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    · exact ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩

namespace IsLevelFlow

variable {ε : ℝ} {Θ : ℝ → W.carrier → W.carrier}

/-- The scale of a level flow is positive. -/
theorem pos (hΘ : IsLevelFlow W f a b ε Θ) : 0 < ε := by
  have := hΘ.adapted.pos
  linarith

/-- The two collars of a level flow are far apart. -/
theorem lt (hΘ : IsLevelFlow W f a b ε Θ) : a + 16 * ε < b := by
  have := hΘ.adapted.lt
  linarith

/-- The level of a point of the in-collar. -/
theorem level_inCollar (hΘ : IsLevelFlow W f a b ε Θ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 8 * ε)
    (x : M.carrier) : f (W.inCollar (halfLineMk s, x)) = a + s := by
  have h1 : (halfLineMk s).1 0 = s := halfLineCoord_mk_of_nonneg hs0
  have h2 := hΘ.adapted.inCollar (halfLineMk s, x) (by rw [h1]; exact hs)
  rw [h2, h1]

/-- The level of a point of the out-collar. -/
theorem level_outCollar (hΘ : IsLevelFlow W f a b ε Θ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 8 * ε)
    (y : N.carrier) : f (W.outCollar (halfLineMk s, y)) = b - s := by
  have h1 : (halfLineMk s).1 0 = s := halfLineCoord_mk_of_nonneg hs0
  have h2 := hΘ.adapted.outCollar (halfLineMk s, y) (by rw [h1]; exact hs)
  rw [h2, h1]

/-- A point of low level lies on the in-collar, at the height given by its level. -/
theorem exists_eq_inCollar (hΘ : IsLevelFlow W f a b ε Θ) {w : W.carrier}
    (hw : f w < a + 8 * ε) : ∃ x, w = W.inCollar (halfLineMk (f w - a), x) := by
  obtain ⟨p, hp, rfl⟩ := hΘ.adapted.exists_inCollar w hw
  refine ⟨p.2, ?_⟩
  have h1 := hΘ.adapted.inCollar p hp
  have h2 : halfLineMk (f (W.inCollar p) - a) = p.1 := by
    rw [h1, add_sub_cancel_left]
    exact halfLineMk_coord p.1
  rw [h2]

/-- A point of high level lies on the out-collar, at the height given by its level. -/
theorem exists_eq_outCollar (hΘ : IsLevelFlow W f a b ε Θ) {w : W.carrier}
    (hw : b - 8 * ε < f w) : ∃ y, w = W.outCollar (halfLineMk (b - f w), y) := by
  obtain ⟨p, hp, rfl⟩ := hΘ.adapted.exists_outCollar w hw
  refine ⟨p.2, ?_⟩
  have h1 := hΘ.adapted.outCollar p hp
  have h2 : halfLineMk (b - f (W.outCollar p)) = p.1 := by
    rw [h1, sub_sub_cancel]
    exact halfLineMk_coord p.1
  rw [h2]

/-- Flowing forwards and then backwards for the same time does nothing. -/
theorem flow_neg_flow (hΘ : IsLevelFlow W f a b ε Θ) (r : ℝ) (w : W.carrier) :
    Θ (-r) (Θ r w) = w := by
  rw [← hΘ.add, neg_add_cancel, hΘ.zero]

/-- Flowing backwards and then forwards for the same time does nothing. -/
theorem flow_flow_neg (hΘ : IsLevelFlow W f a b ε Θ) (r : ℝ) (w : W.carrier) :
    Θ r (Θ (-r) w) = w := by
  rw [← hΘ.add, add_neg_cancel, hΘ.zero]

/-- Every time map of a level flow is smooth. -/
theorem contMDiff_flow (hΘ : IsLevelFlow W f a b ε Θ) (r : ℝ) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Θ r) :=
  hΘ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- Every time map of a level flow is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flow (hΘ : IsLevelFlow W f a b ε Θ) (r : ℝ) :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Θ r) :=
  (Diffeomorph.mk ⟨Θ r, Θ (-r), hΘ.flow_neg_flow r, hΘ.flow_flow_neg r⟩ (hΘ.contMDiff_flow r)
    (hΘ.contMDiff_flow (-r))).isLocalDiffeomorph

/-- The flow carries the level `a + 4 ε` of the in-collar to the level `b - 5 ε` of the
out-collar. -/
theorem exists_flow_eq_outCollar (hΘ : IsLevelFlow W f a b ε Θ) (x : M.carrier) :
    ∃ y, Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x)) =
      W.outCollar (halfLineMk (5 * ε), y) := by
  have hε := hΘ.pos
  have hlt := hΘ.lt
  have h1 : f (W.inCollar (halfLineMk (4 * ε), x)) = a + 4 * ε :=
    hΘ.level_inCollar (by positivity) (by linarith) x
  have h2 : f (Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x))) = b - 5 * ε := by
    rw [hΘ.level _ _ (by rw [h1]; constructor <;> linarith)
      (by rw [h1]; constructor <;> linarith), h1]
    ring
  obtain ⟨y, hy⟩ := hΘ.exists_eq_outCollar
    (w := Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x))) (by rw [h2]; linarith)
  refine ⟨y, ?_⟩
  have e : b - (b - 5 * ε) = 5 * ε := by ring
  rw [h2, e] at hy
  exact hy

/-- The backwards flow carries the level `b - 5 ε` of the out-collar to the level `a + 4 ε` of
the in-collar. -/
theorem exists_flow_eq_inCollar (hΘ : IsLevelFlow W f a b ε Θ) (y : N.carrier) :
    ∃ x, Θ (-(b - a - 9 * ε)) (W.outCollar (halfLineMk (5 * ε), y)) =
      W.inCollar (halfLineMk (4 * ε), x) := by
  have hε := hΘ.pos
  have hlt := hΘ.lt
  have h1 : f (W.outCollar (halfLineMk (5 * ε), y)) = b - 5 * ε :=
    hΘ.level_outCollar (by positivity) (by linarith) y
  have h2 : f (Θ (-(b - a - 9 * ε)) (W.outCollar (halfLineMk (5 * ε), y))) = a + 4 * ε := by
    rw [hΘ.level _ _ (by rw [h1]; constructor <;> linarith)
      (by rw [h1]; constructor <;> linarith), h1]
    ring
  obtain ⟨x, hx⟩ := hΘ.exists_eq_inCollar
    (w := Θ (-(b - a - 9 * ε)) (W.outCollar (halfLineMk (5 * ε), y))) (by rw [h2]; linarith)
  refine ⟨x, ?_⟩
  have e : a + 4 * ε - a = 4 * ε := by ring
  rw [h2, e] at hx
  exact hx

/-- The flow of a level flow induces a diffeomorphism from the incoming to the outgoing
boundary. -/
theorem exists_transfer (hΘ : IsLevelFlow W f a b ε Θ) :
    ∃ ψ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier, ∀ x,
      Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x)) =
        W.outCollar (halfLineMk (5 * ε), ψ x) := by
  choose ψ₀ hψ₀ using hΘ.exists_flow_eq_outCollar
  choose φ₀ hφ₀ using hΘ.exists_flow_eq_inCollar
  have hleft : ∀ x, φ₀ (ψ₀ x) = x := by
    intro x
    have h1 := hφ₀ (ψ₀ x)
    rw [← hψ₀ x, hΘ.flow_neg_flow] at h1
    exact (Prod.ext_iff.1 (W.injective_inCollar h1)).2.symm
  have hright : ∀ y, ψ₀ (φ₀ y) = y := by
    intro y
    have h1 := hψ₀ (φ₀ y)
    rw [← hφ₀ y, hΘ.flow_flow_neg] at h1
    exact (Prod.ext_iff.1 (W.injective_outCollar h1)).2.symm
  have hψs : ContMDiff (𝓡 m) (𝓡 m) ∞ ψ₀ := by
    intro x
    have : Nonempty N.carrier := ⟨ψ₀ x⟩
    have h1 : ContMDiffAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (Function.invFun W.outCollar)
        (W.outCollar (halfLineMk (5 * ε), ψ₀ x)) :=
      (Manifold.isLocalDiffeomorphAt_invFun W.isLocalDiffeomorph_outCollar
        W.injective_outCollar _).contMDiffAt
    have h2 : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (fun x : M.carrier =>
        Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x))) :=
      (hΘ.contMDiff_flow _).comp (W.isLocalDiffeomorph_inCollar.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id))
    have h3 : ContMDiffAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞ (fun x' : M.carrier =>
        Function.invFun W.outCollar (Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x')))) x :=
      ContMDiffAt.comp x (by rw [hψ₀ x]; exact h1) h2.contMDiffAt
    refine (contMDiffAt_snd.comp x h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' => ?_)
    show ψ₀ x' = (Function.invFun W.outCollar
      (Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x')))).2
    rw [hψ₀ x', Function.leftInverse_invFun W.injective_outCollar]
  have hφs : ContMDiff (𝓡 m) (𝓡 m) ∞ φ₀ := by
    intro y
    have : Nonempty M.carrier := ⟨φ₀ y⟩
    have h1 : ContMDiffAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (Function.invFun W.inCollar)
        (W.inCollar (halfLineMk (4 * ε), φ₀ y)) :=
      (Manifold.isLocalDiffeomorphAt_invFun W.isLocalDiffeomorph_inCollar
        W.injective_inCollar _).contMDiffAt
    have h2 : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (fun y : N.carrier =>
        Θ (-(b - a - 9 * ε)) (W.outCollar (halfLineMk (5 * ε), y))) :=
      (hΘ.contMDiff_flow _).comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id))
    have h3 : ContMDiffAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞ (fun y' : N.carrier =>
        Function.invFun W.inCollar
          (Θ (-(b - a - 9 * ε)) (W.outCollar (halfLineMk (5 * ε), y')))) y :=
      ContMDiffAt.comp y (by rw [hφ₀ y]; exact h1) h2.contMDiffAt
    refine (contMDiffAt_snd.comp y h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' => ?_)
    show φ₀ y' = (Function.invFun W.inCollar
      (Θ (-(b - a - 9 * ε)) (W.outCollar (halfLineMk (5 * ε), y')))).2
    rw [hφ₀ y', Function.leftInverse_invFun W.injective_inCollar]
  exact ⟨⟨⟨ψ₀, φ₀, hleft, hright⟩, hψs, hφs⟩, hψ₀⟩

end IsLevelFlow

/-- The inverse of a reparametrisation `Λ` of the levels with `Λ a = 0` and `Λ b = 1` maps
`[0, 1]` into `[a, b]`. -/
theorem levelReparam_symm_mem_Icc {Λ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hΛ : StrictMono Λ)
    (hΛa : Λ a = 0) (hΛb : Λ b = 1) (u : Icc (0 : ℝ) 1) : Λ.symm u ∈ Icc a b := by
  constructor
  · rw [← hΛ.le_iff_le, hΛa, Λ.apply_symm_apply]
    exact u.2.1
  · rw [← hΛ.le_iff_le, hΛb, Λ.apply_symm_apply]
    exact u.2.2

section LevelCoord

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]

/-- The change of coordinate `u ↦ Λ⁻¹ u - d` from the interval `[0, 1]` to the half line, applied
to the first factor of a product, is a local diffeomorphism where it respects the ranges of the
two coordinates. -/
theorem isLocalDiffeomorphAt_halfLineMk_symm_sub (Λ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (d : ℝ) {V : Set ℝ}
    (hV : IsOpen V) (hA : ∀ t ∈ Icc (0 : ℝ) 1, Λ.symm t - d ∈ V → 0 ≤ Λ.symm t - d)
    (hB : ∀ s ∈ V, 0 ≤ s → Λ (d + s) ∈ Icc (0 : ℝ) 1) {p : Icc (0 : ℝ) 1 × X}
    (hp : Λ.symm p.1 - d ∈ V) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun p : Icc (0 : ℝ) 1 × X => (halfLineMk (Λ.symm p.1 - d), p.2)) p := by
  have hL : ContDiff ℝ ∞ (fun t : ℝ => Λ.symm t - d) :=
    (contMDiff_iff_contDiff.1 Λ.symm.contMDiff).sub contDiff_const
  have hΛ' : ContDiff ℝ ∞ (fun s : ℝ => Λ (d + s)) :=
    (contMDiff_iff_contDiff.1 Λ.contMDiff).comp (contDiff_const.add contDiff_id)
  exact isRealCoord_Icc.isLocalDiffeomorphAt_prod isRealCoord_halfLine
    (U := (fun t : ℝ => Λ.symm t - d) ⁻¹' V) (V := V) (hV.preimage hL.continuous) hV
    hL.contDiffOn hΛ'.contDiffOn (fun t ht hJ => ⟨ht, hA t hJ ht⟩)
    (fun s hs hJ => ⟨by
      show Λ.symm (Λ (d + s)) - d ∈ V
      rw [Λ.symm_apply_apply, add_sub_cancel_left]
      exact hs, hB s hs hJ⟩)
    (fun t _ _ => by
      show Λ (d + (Λ.symm t - d)) = t
      rw [add_sub_cancel, Λ.apply_symm_apply])
    (fun s _ _ => by
      show Λ.symm (Λ (d + s)) - d = s
      rw [Λ.symm_apply_apply, add_sub_cancel_left]) hp

/-- The change of coordinate `u ↦ d - Λ⁻¹ u` from the interval `[0, 1]` to the half line, applied
to the first factor of a product, is a local diffeomorphism where it respects the ranges of the
two coordinates. -/
theorem isLocalDiffeomorphAt_halfLineMk_sub_symm (Λ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (d : ℝ) {V : Set ℝ}
    (hV : IsOpen V) (hA : ∀ t ∈ Icc (0 : ℝ) 1, d - Λ.symm t ∈ V → 0 ≤ d - Λ.symm t)
    (hB : ∀ s ∈ V, 0 ≤ s → Λ (d - s) ∈ Icc (0 : ℝ) 1) {p : Icc (0 : ℝ) 1 × X}
    (hp : d - Λ.symm p.1 ∈ V) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun p : Icc (0 : ℝ) 1 × X => (halfLineMk (d - Λ.symm p.1), p.2)) p := by
  have hL : ContDiff ℝ ∞ (fun t : ℝ => d - Λ.symm t) :=
    contDiff_const.sub (contMDiff_iff_contDiff.1 Λ.symm.contMDiff)
  have hΛ' : ContDiff ℝ ∞ (fun s : ℝ => Λ (d - s)) :=
    (contMDiff_iff_contDiff.1 Λ.contMDiff).comp (contDiff_const.sub contDiff_id)
  exact isRealCoord_Icc.isLocalDiffeomorphAt_prod isRealCoord_halfLine
    (U := (fun t : ℝ => d - Λ.symm t) ⁻¹' V) (V := V) (hV.preimage hL.continuous) hV
    hL.contDiffOn hΛ'.contDiffOn (fun t ht hJ => ⟨ht, hA t hJ ht⟩)
    (fun s hs hJ => ⟨by
      show d - Λ.symm (Λ (d - s)) ∈ V
      rw [Λ.symm_apply_apply, sub_sub_cancel]
      exact hs, hB s hs hJ⟩)
    (fun t _ _ => by
      show Λ (d - (d - Λ.symm t)) = t
      rw [sub_sub_cancel, Λ.apply_symm_apply])
    (fun s _ _ => by
      show d - Λ.symm (Λ (d - s)) = s
      rw [Λ.symm_apply_apply, sub_sub_cancel]) hp

end LevelCoord

/-- The parametrisation of a bordism with a level flow `Θ` by the cylinder over its incoming
end.  The point `(u, x)` goes to the point of level `t = L u` on the line through `x`: on the
in-collar for `t ≤ a + 2 ε`, on the out-collar, through the transfer `ψ`, for `b - 4 ε ≤ t`, and
in between to the point reached by the flow from the level `a + 4 ε` of the in-collar. -/
def levelParam (W : BordismB M N) (Θ : ℝ → W.carrier → W.carrier) (a b ε : ℝ) (L : ℝ → ℝ)
    (ψ : M.carrier → N.carrier) (p : Icc (0 : ℝ) 1 × M.carrier) : W.carrier :=
  if L p.1 ≤ a + 2 * ε then W.inCollar (halfLineMk (L p.1 - a), p.2)
  else if L p.1 < b - 4 * ε then Θ (L p.1 - a - 4 * ε) (W.inCollar (halfLineMk (4 * ε), p.2))
  else W.outCollar (halfLineMk (b - L p.1), ψ p.2)

namespace IsLevelFlow

variable {ε : ℝ} {Θ : ℝ → W.carrier → W.carrier} {L : ℝ → ℝ} {ψ : M.carrier → N.carrier}

/-- Below the level `a + 3 ε` the parametrisation is the in-collar. -/
theorem levelParam_of_lt (hΘ : IsLevelFlow W f a b ε Θ) {p : Icc (0 : ℝ) 1 × M.carrier}
    (hp : L p.1 < a + 3 * ε) :
    levelParam W Θ a b ε L ψ p = W.inCollar (halfLineMk (L p.1 - a), p.2) := by
  have hε := hΘ.pos
  have hlt := hΘ.lt
  by_cases h : L p.1 ≤ a + 2 * ε
  · simp only [levelParam, if_pos h]
  · have h' : L p.1 < b - 4 * ε := by linarith
    simp only [levelParam, if_neg h, if_pos h']
    rw [hΘ.inCollar (4 * ε) (L p.1 - a - 4 * ε) p.2 ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩]
    congr 3
    ring

/-- Between the levels `a + 2 ε` and `b - 4 ε` the parametrisation is given by the flow. -/
theorem levelParam_of_mem {p : Icc (0 : ℝ) 1 × M.carrier} (hp : a + 2 * ε < L p.1)
    (hp' : L p.1 < b - 4 * ε) :
    levelParam W Θ a b ε L ψ p =
      Θ (L p.1 - a - 4 * ε) (W.inCollar (halfLineMk (4 * ε), p.2)) := by
  simp only [levelParam, if_neg (not_le.2 hp), if_pos hp']

/-- Above the level `b - 5 ε` the parametrisation is the out-collar. -/
theorem levelParam_of_gt (hΘ : IsLevelFlow W f a b ε Θ)
    (hψ : ∀ x, Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x)) =
      W.outCollar (halfLineMk (5 * ε), ψ x))
    {p : Icc (0 : ℝ) 1 × M.carrier} (hp : b - 5 * ε < L p.1) :
    levelParam W Θ a b ε L ψ p = W.outCollar (halfLineMk (b - L p.1), ψ p.2) := by
  have hε := hΘ.pos
  have hlt := hΘ.lt
  have h : ¬ L p.1 ≤ a + 2 * ε := by
    rw [not_le]
    linarith
  by_cases h' : L p.1 < b - 4 * ε
  · simp only [levelParam, if_neg h, if_pos h']
    have e : L p.1 - a - 4 * ε = (L p.1 - b + 5 * ε) + (b - a - 9 * ε) := by ring
    rw [e, hΘ.add, hψ, hΘ.outCollar (5 * ε) (L p.1 - b + 5 * ε) (ψ p.2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    congr 3
    ring
  · simp only [levelParam, if_neg h, if_neg h']

section Param

variable {Λ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} {ψ' : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}

/-- The parametrisation by the cylinder maps the point `(u, x)` to the level `Λ⁻¹ u`. -/
theorem level_levelParam (hΘ : IsLevelFlow W f a b ε Θ) (hΛ : StrictMono Λ) (hΛa : Λ a = 0)
    (hΛb : Λ b = 1) (p : Icc (0 : ℝ) 1 × M.carrier) :
    f (levelParam W Θ a b ε Λ.symm ψ p) = Λ.symm p.1 := by
  have hε := hΘ.pos
  have hlt := hΘ.lt
  have hL := levelReparam_symm_mem_Icc hΛ hΛa hΛb p.1
  by_cases h : Λ.symm p.1 ≤ a + 2 * ε
  · simp only [levelParam, if_pos h]
    rw [hΘ.level_inCollar (by linarith [hL.1]) (by linarith)]
    ring
  · by_cases h' : Λ.symm p.1 < b - 4 * ε
    · simp only [levelParam, if_neg h, if_pos h']
      have h1 : f (W.inCollar (halfLineMk (4 * ε), p.2)) = a + 4 * ε :=
        hΘ.level_inCollar (by positivity) (by linarith) p.2
      rw [not_le] at h
      rw [hΘ.level _ _ (by rw [h1]; constructor <;> linarith)
        (by rw [h1]; constructor <;> linarith), h1]
      ring
    · simp only [levelParam, if_neg h, if_neg h']
      rw [not_lt] at h'
      rw [hΘ.level_outCollar (by linarith [hL.2]) (by linarith)]
      ring

/-- The parametrisation by the cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorph_levelParam (hΘ : IsLevelFlow W f a b ε Θ) (hΛ : StrictMono Λ)
    (hΛa : Λ a = 0) (hΛb : Λ b = 1)
    (hψ : ∀ x, Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x)) =
      W.outCollar (halfLineMk (5 * ε), ψ' x)) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (levelParam W Θ a b ε Λ.symm ψ') := by
  intro p₀
  have hε := hΘ.pos
  have hlt := hΘ.lt
  have hLc : Continuous (fun p : Icc (0 : ℝ) 1 × M.carrier => Λ.symm (p.1 : ℝ)) :=
    Λ.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hmono : ∀ {s t : ℝ}, s ≤ t → Λ s ≤ Λ t := fun h => hΛ.monotone h
  rcases lt_or_ge (Λ.symm p₀.1) (a + 3 * ε) with h1 | h1
  · -- near the incoming end: the in-collar
    have hA := isLocalDiffeomorphAt_halfLineMk_symm_sub (m := m) (X := M.carrier) Λ a
      (V := Iio (3 * ε)) isOpen_Iio
      (fun t ht _ => by linarith [(levelReparam_symm_mem_Icc hΛ hΛa hΛb ⟨t, ht⟩).1])
      (fun s hs hs0 => ⟨by rw [← hΛa]; exact hmono (by linarith),
        by rw [← hΛb]; exact hmono (by linarith [show s < 3 * ε from hs])⟩)
      (p := p₀) (show Λ.symm p₀.1 - a < 3 * ε by linarith)
    have hB := IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier hA
      (W.isLocalDiffeomorph_inCollar _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hB ?_
    filter_upwards [(isOpen_Iio.preimage hLc).mem_nhds h1] with p hp
    exact (hΘ.levelParam_of_lt hp).symm
  · rcases lt_or_ge (b - 5 * ε) (Λ.symm p₀.1) with h2 | h2
    · -- near the outgoing end: the out-collar after the transfer
      have hG : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
          (fun p : Icc (0 : ℝ) 1 × M.carrier => (p.1, ψ' p.2)) p₀ :=
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr ψ').isLocalDiffeomorph p₀
      have hA := isLocalDiffeomorphAt_halfLineMk_sub_symm (m := m) (X := N.carrier) Λ b
        (V := Iio (5 * ε)) isOpen_Iio
        (fun t ht _ => by linarith [(levelReparam_symm_mem_Icc hΛ hΛa hΛb ⟨t, ht⟩).2])
        (fun s hs hs0 => ⟨by rw [← hΛa]; exact hmono (by linarith [show s < 5 * ε from hs]),
          by rw [← hΛb]; exact hmono (by linarith)⟩)
        (p := (p₀.1, ψ' p₀.2)) (show b - Λ.symm p₀.1 < 5 * ε by linarith)
      have hB := IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
        (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier) hG hA)
        (W.isLocalDiffeomorph_outCollar _)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq hB ?_
      filter_upwards [(isOpen_Ioi.preimage hLc).mem_nhds h2] with p hp
      exact (hΘ.levelParam_of_gt hψ hp).symm
    · -- in between: the flow from the level `a + 4 ε` of the in-collar
      set t₀ : ℝ := Λ.symm p₀.1 with ht₀
      have hA := isLocalDiffeomorphAt_halfLineMk_symm_sub (m := m) (X := M.carrier) Λ (t₀ - 4 * ε)
        (V := Ioo (3 * ε) (5 * ε)) isOpen_Ioo
        (fun t _ ht => by linarith [ht.1])
        (fun s hs _ => ⟨by rw [← hΛa]; exact hmono (by linarith [hs.1]),
          by rw [← hΛb]; exact hmono (by linarith [hs.2])⟩)
        (p := p₀) ⟨by rw [← ht₀]; linarith, by rw [← ht₀]; linarith⟩
      have hB := IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
        (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier hA (W.isLocalDiffeomorph_inCollar _))
        (hΘ.isLocalDiffeomorph_flow (t₀ - a - 4 * ε) _)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq hB ?_
      filter_upwards [(isOpen_Ioo.preimage hLc).mem_nhds
        (show t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) from ⟨by linarith, by linarith⟩)] with p hp
      have hp1 : t₀ - ε < Λ.symm p.1 := hp.1
      have hp2 : Λ.symm p.1 < t₀ + ε := hp.2
      rw [levelParam_of_mem (by linarith) (by linarith)]
      have e : Λ.symm p.1 - a - 4 * ε = (t₀ - a - 4 * ε) + (Λ.symm p.1 - t₀) := by ring
      rw [e, hΘ.add, hΘ.inCollar (4 * ε) (Λ.symm p.1 - t₀) p.2 ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩]
      show Θ (t₀ - a - 4 * ε) (W.inCollar (halfLineMk (Λ.symm p.1 - (t₀ - 4 * ε)), p.2)) = _
      congr 4
      ring

/-- The parametrisation by the cylinder is injective. -/
theorem injective_levelParam (hΘ : IsLevelFlow W f a b ε Θ) (hΛ : StrictMono Λ)
    (hΛa : Λ a = 0) (hΛb : Λ b = 1)
    (hψ : ∀ x, Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x)) =
      W.outCollar (halfLineMk (5 * ε), ψ' x)) :
    Injective (levelParam W Θ a b ε Λ.symm ψ') := by
  intro p q hpq
  have hε := hΘ.pos
  have hlt := hΘ.lt
  have hlev : Λ.symm p.1 = Λ.symm q.1 := by
    rw [← level_levelParam (ψ := ψ') hΘ hΛ hΛa hΛb p, ← level_levelParam (ψ := ψ') hΘ hΛ hΛa hΛb q,
      hpq]
  refine Prod.ext (Subtype.ext (Λ.symm.injective hlev)) ?_
  rcases lt_or_ge (Λ.symm p.1) (a + 3 * ε) with h1 | h1
  · rw [hΘ.levelParam_of_lt h1, hΘ.levelParam_of_lt (by rw [← hlev]; exact h1)] at hpq
    exact (Prod.ext_iff.1 (W.injective_inCollar hpq)).2
  · rcases lt_or_ge (b - 5 * ε) (Λ.symm p.1) with h2 | h2
    · rw [hΘ.levelParam_of_gt hψ h2, hΘ.levelParam_of_gt hψ (by rw [← hlev]; exact h2)] at hpq
      exact ψ'.injective (Prod.ext_iff.1 (W.injective_outCollar hpq)).2
    · rw [levelParam_of_mem (by linarith) (by linarith),
        levelParam_of_mem (by rw [← hlev]; linarith) (by rw [← hlev]; linarith), ← hlev] at hpq
      have h3 := congrArg (Θ (-(Λ.symm p.1 - a - 4 * ε))) hpq
      rw [hΘ.flow_neg_flow, hΘ.flow_neg_flow] at h3
      exact (Prod.ext_iff.1 (W.injective_inCollar h3)).2

/-- The parametrisation by the cylinder is surjective. -/
theorem surjective_levelParam (hΘ : IsLevelFlow W f a b ε Θ) (hΛ : StrictMono Λ)
    (hΛa : Λ a = 0) (hΛb : Λ b = 1)
    (hψ : ∀ x, Θ (b - a - 9 * ε) (W.inCollar (halfLineMk (4 * ε), x)) =
      W.outCollar (halfLineMk (5 * ε), ψ' x)) :
    Surjective (levelParam W Θ a b ε Λ.symm ψ') := by
  intro w
  have hε := hΘ.pos
  have hlt := hΘ.lt
  have hw := hΘ.adapted.mem_Icc w
  have hu : Λ (f w) ∈ Icc (0 : ℝ) 1 :=
    ⟨by rw [← hΛa]; exact hΛ.monotone hw.1, by rw [← hΛb]; exact hΛ.monotone hw.2⟩
  have hL : Λ.symm (Λ (f w)) = f w := Λ.symm_apply_apply _
  rcases lt_or_ge (f w) (a + 3 * ε) with h1 | h1
  · obtain ⟨x, hx⟩ := hΘ.exists_eq_inCollar (w := w) (by linarith)
    refine ⟨(⟨Λ (f w), hu⟩, x), ?_⟩
    rw [hΘ.levelParam_of_lt (by show Λ.symm (Λ (f w)) < _; rw [hL]; exact h1)]
    show W.inCollar (halfLineMk (Λ.symm (Λ (f w)) - a), x) = w
    rw [hL]
    exact hx.symm
  · rcases lt_or_ge (b - 5 * ε) (f w) with h2 | h2
    · obtain ⟨y, hy⟩ := hΘ.exists_eq_outCollar (w := w) (by linarith)
      refine ⟨(⟨Λ (f w), hu⟩, ψ'.symm y), ?_⟩
      rw [hΘ.levelParam_of_gt hψ (by show _ < Λ.symm (Λ (f w)); rw [hL]; exact h2)]
      show W.outCollar (halfLineMk (b - Λ.symm (Λ (f w))), ψ' (ψ'.symm y)) = w
      rw [hL, ψ'.apply_symm_apply]
      exact hy.symm
    · have h3 : f (Θ (-(f w - a - 4 * ε)) w) = a + 4 * ε := by
        rw [hΘ.level w _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
        ring
      obtain ⟨x, hx⟩ := hΘ.exists_eq_inCollar (w := Θ (-(f w - a - 4 * ε)) w)
        (by rw [h3]; linarith)
      have e : a + 4 * ε - a = 4 * ε := by ring
      rw [h3, e] at hx
      refine ⟨(⟨Λ (f w), hu⟩, x), ?_⟩
      rw [levelParam_of_mem (by show _ < Λ.symm (Λ (f w)); rw [hL]; linarith)
        (by show Λ.symm (Λ (f w)) < _; rw [hL]; linarith)]
      show Θ (Λ.symm (Λ (f w)) - a - 4 * ε) (W.inCollar (halfLineMk (4 * ε), x)) = w
      rw [hL, ← hx, hΘ.flow_flow_neg]

end Param

/-- A bordism with a level flow is diffeomorphic to the cylinder over its incoming end, by a
diffeomorphism which near the boundary carries the in-collar to the standard collar of the
bottom of the cylinder and the out-collar to the standard collar of its top, read through a
diffeomorphism of the incoming onto the outgoing end. -/
theorem exists_diffeomorph_cylinder (hΘ : IsLevelFlow W f a b ε Θ) :
    ∃ (e : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))
      (ψ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier),
      (∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < δ →
        e (W.inCollar p) = cylinderInCollar M.carrier p) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ →
        e (W.outCollar p) = cylinderOutCollar M.carrier (p.1, ψ.symm p.2) := by
  have hε := hΘ.pos
  have hlt := hΘ.lt
  obtain ⟨Λ, hΛ, ⟨η₁, hη₁, hΛin⟩, ⟨η₂, hη₂, hΛout⟩⟩ :=
    exists_levelReparam (a := a) (b := b) (by linarith)
  obtain ⟨ψ, hψ⟩ := hΘ.exists_transfer
  have hΛa : Λ a = 0 := by
    have h := hΛin 0 le_rfl hη₁
    simpa [collarProfile] using h
  have hΛb : Λ b = 1 := by
    have h := hΛout 0 le_rfl hη₂
    simpa [collarProfile] using h
  have hF := isLocalDiffeomorph_levelParam hΘ hΛ hΛa hΛb hψ
  have hFb : Bijective (levelParam W Θ a b ε Λ.symm ψ) :=
    ⟨injective_levelParam hΘ hΛ hΛa hΛb hψ, surjective_levelParam hΘ hΛ hΛa hΛb hψ⟩
  have hΛ0 : ∀ t, a ≤ t → 0 ≤ Λ t := fun t ht => by
    have h := hΛ.monotone ht
    rwa [hΛa] at h
  have hΛ1 : ∀ t, t ≤ b → Λ t ≤ 1 := fun t ht => by
    have h := hΛ.monotone ht
    rwa [hΛb] at h
  have hE : ∀ q, hF.diffeomorphOfBijective hFb q = levelParam W Θ a b ε Λ.symm ψ q := fun _ => rfl
  refine ⟨(hF.diffeomorphOfBijective hFb).symm, ψ,
    ⟨min η₁ (3 * ε), lt_min hη₁ (by positivity), fun p hp => ?_⟩,
    ⟨min η₂ (5 * ε), lt_min hη₂ (by positivity), fun p hp => ?_⟩⟩
  · -- the in-collar
    have hp0 : 0 ≤ p.1.1 0 := halfLineCoord_nonneg p.1
    have hp1 : p.1.1 0 < η₁ := lt_of_lt_of_le hp (min_le_left _ _)
    have hp2 : p.1.1 0 < 3 * ε := lt_of_lt_of_le hp (min_le_right _ _)
    have h1 : collarProfile (halfLineCoord p.1) = Λ (a + p.1.1 0) := (hΛin _ hp0 hp1).symm
    have hmem : Λ (a + p.1.1 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨hΛ0 _ (by linarith), hΛ1 _ (by linarith)⟩
    have h2 : cylinderInCollar M.carrier p = (⟨Λ (a + p.1.1 0), hmem⟩, p.2) := by
      simp only [cylinderInCollar, h1, projIcc_of_mem zero_le_one hmem]
    have hL : Λ.symm (Λ (a + p.1.1 0)) = a + p.1.1 0 := Λ.symm_apply_apply _
    have key : hF.diffeomorphOfBijective hFb (⟨Λ (a + p.1.1 0), hmem⟩, p.2) = W.inCollar p := by
      rw [hE, hΘ.levelParam_of_lt (by show Λ.symm (Λ (a + p.1.1 0)) < _; rw [hL]; linarith)]
      show W.inCollar (halfLineMk (Λ.symm (Λ (a + p.1.1 0)) - a), p.2) = W.inCollar p
      rw [hL, add_sub_cancel_left]
      congr 1
      exact Prod.ext (halfLineMk_coord p.1) rfl
    rw [h2, ← key]
    exact Diffeomorph.symm_apply_apply _ _
  · -- the out-collar
    have hp0 : 0 ≤ p.1.1 0 := halfLineCoord_nonneg p.1
    have hp1 : p.1.1 0 < η₂ := lt_of_lt_of_le hp (min_le_left _ _)
    have hp2 : p.1.1 0 < 5 * ε := lt_of_lt_of_le hp (min_le_right _ _)
    have h1 : 1 - collarProfile (halfLineCoord p.1) = Λ (b - p.1.1 0) := (hΛout _ hp0 hp1).symm
    have hmem : Λ (b - p.1.1 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨hΛ0 _ (by linarith), hΛ1 _ (by linarith)⟩
    have h2 : cylinderOutCollar M.carrier (p.1, ψ.symm p.2) =
        (⟨Λ (b - p.1.1 0), hmem⟩, ψ.symm p.2) := by
      simp only [cylinderOutCollar, h1, projIcc_of_mem zero_le_one hmem]
    have hL : Λ.symm (Λ (b - p.1.1 0)) = b - p.1.1 0 := Λ.symm_apply_apply _
    have key : hF.diffeomorphOfBijective hFb (⟨Λ (b - p.1.1 0), hmem⟩, ψ.symm p.2) =
        W.outCollar p := by
      rw [hE, hΘ.levelParam_of_gt hψ (by show _ < Λ.symm (Λ (b - p.1.1 0)); rw [hL]; linarith)]
      show W.outCollar (halfLineMk (b - Λ.symm (Λ (b - p.1.1 0))), ψ (ψ.symm p.2)) =
        W.outCollar p
      rw [hL, sub_sub_cancel, ψ.apply_symm_apply]
      congr 1
      exact Prod.ext (halfLineMk_coord p.1) rfl
    rw [h2, ← key]
    exact Diffeomorph.symm_apply_apply _ _

end IsLevelFlow

/-- **Regular interval theorem.**  A bordism `W` from `M` to `N` with a smooth function `f`
without critical points which, near the ends, is the collar coordinate, shifted by `a` at the
incoming end and subtracted from `b` at the outgoing end, and takes values strictly between `a`
and `b` off the boundary, is equivalent to the bordism attached to an orientation-preserving
diffeomorphism of `M` onto `N`. -/
theorem exists_equiv_ofDiffeo_of_mfderiv_ne_zero (W : BordismB M N) {f : W.carrier → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      f (W.inCollar p) = a + p.1.1 0)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      f (W.outCollar p) = b - p.1.1 0)
    (hmem : ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier → f x ∈ Ioo a b)
    (hreg : ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ (ψ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hψ : M.orientation.Preserves N.orientation ψ),
      W.Equiv (ofDiffeo ψ hψ) := by
  obtain ⟨ρ, hρ⟩ := exists_isCollarAdapted hf.continuous hab hin hout hmem
  obtain ⟨Θ, hΘ⟩ := hρ.exists_isLevelFlow hf hreg
  obtain ⟨e, ψ, he_in, he_out⟩ := hΘ.exists_diffeomorph_cylinder
  obtain ⟨hψ, h⟩ := W.exists_equiv_ofDiffeo_of_diffeomorph e ψ he_in he_out
  exact ⟨ψ, hψ, h⟩

/-- **Regular interval theorem for surfaces.**  A two-dimensional bordism with an adapted Morse
function without critical points is equivalent to the bordism attached to an
orientation-preserving diffeomorphism of its incoming onto its outgoing end. -/
theorem IsMorseOn.exists_equiv_ofDiffeo {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : W.carrier → ℝ} {a b : ℝ} (h : IsMorseOn W f a b) (h0 : criticalSet W f = ∅) :
    ∃ (ψ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hψ : M.orientation.Preserves N.orientation ψ),
      W.Equiv (ofDiffeo ψ hψ) := by
  refine W.exists_equiv_ofDiffeo_of_mfderiv_ne_zero h.lt h.contMDiff h.inCollar h.outCollar
    h.mem_Ioo fun x hx => ?_
  have hc : x ∈ criticalSet W f := ⟨(h.contMDiff x).mdifferentiableAt (by simp), hx⟩
  rw [h0] at hc
  exact hc

end BordismB
