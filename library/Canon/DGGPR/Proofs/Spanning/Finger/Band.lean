/-
The coloured band along the arch, in space and in a 3-manifold.
-/
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.DGGPR.Proofs.Spanning.Finger.Squash

/-!
# The band along the arch

The arch, framed by the first direction of space and coloured, is carried into the cube and into a
3-manifold by maps of space.  A curve of a diagram that runs along it has these coloured points,
and maps that agree near the arch carry them to the same points.

## Main definitions

* `DGGPR.Finger.cubeBand`, `DGGPR.Finger.archBand`: the band in space and in a 3-manifold.

## Main results

* `DGGPR.Finger.deriv_arch_ne_zero`, `DGGPR.Finger.linearIndependent_arch`.
* `DGGPR.Finger.strandPoints_eq_cubeBand`: a ribbon along the arch.
* `DGGPR.Finger.image_pushPoint_cubeBand`, `DGGPR.Finger.image_archBand`: the band under maps.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Filter Function

noncomputable section

universe v u

namespace DGGPR.Finger

/-- The direction across the arch. -/
def acrossDir : E3 :=
  EuclideanSpace.single 0 1

@[simp]
theorem planePart_acrossDir : planePart acrossDir = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [acrossDir]

/-- The velocity of the arch does not vanish. -/
theorem deriv_arch_ne_zero (b : ℝ) : deriv arch b ≠ 0 := by
  intro h
  set D := fderiv ℝ straighten (roundArch b) with hD
  have hr : HasDerivAt roundArch (!₂[0, 1, b] : E3) b := by
    have e : roundArch = fun b : ℝ => b • EuclideanSpace.single 1 1 +
        ((1 + b ^ 2) / 2) • EuclideanSpace.single 2 1 := by
      funext b
      ext i; fin_cases i <;> simp [roundArch, Canon.Arch.height]; ring
    rw [e]
    refine (((hasDerivAt_id b).smul_const (EuclideanSpace.single 1 1 : E3)).add
      ((((hasDerivAt_pow 2 b).const_add 1).div_const 2).smul_const
        (EuclideanSpace.single 2 1 : E3))).congr_deriv ?_
    ext i; fin_cases i <;> simp
  have hs := (straighten.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b hr
  have hd : ∀ i : Fin 3, HasDerivAt (fun b => straighten (roundArch b) i) (D !₂[0, 1, b] i) b :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt b hs
  have hc : ∀ i : Fin 3, HasDerivAt (fun b => arch b i) 0 b := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt b
      (contDiff_arch.differentiable (by simp) b).hasDerivAt
    rw [h, map_zero] at this
    exact this
  have h0 : D !₂[0, 1, b] 0 = 0 := (hd 0).unique (hc 0)
  have h1 : D !₂[0, 1, b] 1 = 0 := (hd 1).unique (hc 1)
  have h2 : deriv rise (straighten (roundArch b) 2) * D !₂[0, 1, b] 2 = 0 :=
    ((rise.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt.comp b (hd 2)).unique (hc 2)
  have hz : D !₂[0, 1, b] = 0 := by
    ext i; fin_cases i
    exacts [h0, h1, (mul_eq_zero.1 h2).resolve_left (deriv_rise_pos _).ne']
  have hinj : Injective D :=
    ((straighten.isLocalDiffeomorph (roundArch b)).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp injective_id |> fun h => by
        rw [hD, ← mfderiv_eq_fderiv]
        exact h
  simpa using congrArg (fun p : E3 => p 1) (hinj (hz.trans (map_zero D).symm))

/-- The velocity of the arch and the direction across it are independent. -/
theorem linearIndependent_arch (b : ℝ) : LinearIndependent ℝ ![deriv arch b, acrossDir] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 : deriv arch b 0 = 0 := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt b
      (contDiff_arch.differentiable (by simp) b).hasDerivAt
    exact this.unique ((hasDerivAt_const b (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall arch_apply_zero))
  obtain rfl : t = 0 := by simpa [h0, acrossDir] using congrArg (fun p : E3 => p 0) h
  exact ⟨(smul_eq_zero.1 (by simpa using h)).resolve_right (deriv_arch_ne_zero b), rfl⟩

variable {C : Type u}

/-- The coloured points, with their vectors, of the band along the arch moved into space by `Q`. -/
def cubeBand (Q : E3 → ℝ × ℝ × ℝ) (G : C) (I : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ b ∈ I, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
    z = (Q (arch b), α • fderiv ℝ Q (arch b) (deriv arch b),
      β • fderiv ℝ Q (arch b) acrossDir + γ • fderiv ℝ Q (arch b) (deriv arch b), G)}

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- The coloured points, with their vectors, of the band along the arch moved into a 3-manifold
by `Ψ`. -/
def archBand (Ψ : E3 → X) (G : C) (I : Set ℝ) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ b ∈ I, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
    z = ⟨Ψ (arch b), α • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) (deriv arch b),
      β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) acrossDir +
        γ • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) (deriv arch b), G⟩}

/-- The point of a band. -/
theorem fst_of_mem_archBand {Ψ : E3 → X} {G : C} {I : Set ℝ}
    {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ archBand Ψ G I) : ∃ b ∈ I, z.1 = Ψ (arch b) ∧ z.2.2.2 = G := by
  obtain ⟨b, hb, α, -, β, -, γ, rfl⟩ := hz
  exact ⟨b, hb, rfl, rfl⟩

/-- A ribbon whose core runs along the arch with the direction across as its framing has there
the points of the band. -/
theorem strandPoints_eq_cubeBand {γ ν : ℝ → ℝ × ℝ × ℝ} {Q : E3 → ℝ × ℝ × ℝ} {τ : ℝ → ℝ}
    {s d o : ℝ} (G : C) (hQ : DifferentiableAt ℝ Q (arch (τ s))) (hτ : HasDerivAt τ d s)
    (hod : 0 < o * d) (hγ : γ =ᶠ[𝓝 s] fun t => Q (arch (τ t)))
    (hν : ν s = fderiv ℝ Q (arch (τ s)) acrossDir) :
    {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (γ s, (a * o) • deriv γ s, b • ν s + c • deriv γ s, G)} = cubeBand Q G {τ s} := by
  have hd : deriv γ s = d • fderiv ℝ Q (arch (τ s)) (deriv arch (τ s)) := by
    rw [hγ.deriv_eq, ← map_smul]
    exact (hQ.hasFDerivAt.comp_hasDerivAt s
      (((contDiff_arch.differentiable (by simp) (τ s)).hasDerivAt).scomp s hτ)).deriv
  have hd0 : d ≠ 0 := fun h => by simp [h] at hod
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨τ s, rfl, a * (o * d), mul_pos ha hod, b, hb, c * d, ?_⟩
    rw [hγ.self_of_nhds, hd, hν, smul_smul, smul_smul, mul_assoc]
  · rintro ⟨_, rfl, α, hα, β, hβ, c, rfl⟩
    refine ⟨α / (o * d), div_pos hα hod, β, hβ, c / d, ?_⟩
    rw [hγ.self_of_nhds, hd, hν, smul_smul, smul_smul, div_mul_cancel₀ _ hd0,
      show α / (o * d) * o * d = α by rw [mul_assoc, div_mul_cancel₀ _ hod.ne']]

/-- Bands over unions of parameters. -/
theorem cubeBand_eq_iUnion (Q : E3 → ℝ × ℝ × ℝ) (G : C) (I : Set ℝ) :
    cubeBand Q G I = ⋃ b ∈ I, cubeBand Q G {b} := by
  ext z
  simp [cubeBand]

/-- An embedding that agrees near the arch with another reading of it carries the band to that
band. -/
theorem image_pushPoint_cubeBand {φ : ℝ × ℝ × ℝ → X} {Q : E3 → ℝ × ℝ × ℝ} {Ψ : E3 → X} (G : C)
    {I : Set ℝ} (hQ : ∀ b ∈ I, DifferentiableAt ℝ Q (arch b))
    (hφ : ∀ b ∈ I, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (Q (arch b)))
    (he : ∀ b ∈ I, φ ∘ Q =ᶠ[𝓝 (arch b)] Ψ) :
    pushPoint φ '' cubeBand Q G I = archBand Ψ G I := by
  have key : ∀ b ∈ I, φ (Q (arch b)) = Ψ (arch b) ∧ ∀ v : E3,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (Q (arch b)) (fderiv ℝ Q (arch b) v) :
        EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) v := by
    intro b hb
    refine ⟨(he b hb).self_of_nhds, fun v => ?_⟩
    rw [← (he b hb).mfderiv_eq, mfderiv_comp (arch b) (hφ b hb) (hQ b hb).mdifferentiableAt,
      mfderiv_eq_fderiv]
    rfl
  have hpt : ∀ b ∈ I, ∀ α β γ : ℝ, pushPoint φ (Q (arch b), α • fderiv ℝ Q (arch b) (deriv arch b),
      β • fderiv ℝ Q (arch b) acrossDir + γ • fderiv ℝ Q (arch b) (deriv arch b), G) =
      ⟨Ψ (arch b), α • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) (deriv arch b),
        β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) acrossDir +
          γ • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) (deriv arch b), G⟩ := by
    intro b hb α β γ
    set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (Q (arch b))
    have hL : ∀ v : E3, L (fderiv ℝ Q (arch b) v) = mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) v :=
      (key b hb).2
    refine figurePoint_ext (key b hb).1 ?_ ?_ _
    · show L (α • _) = _
      rw [map_smul, hL]
      rfl
    · show L (β • _ + γ • _) = _
      rw [map_add, map_smul, map_smul, hL, hL]
      rfl
  ext z
  constructor
  · rintro ⟨_, ⟨b, hb, α, hα, β, hβ, γ, rfl⟩, rfl⟩
    exact ⟨b, hb, α, hα, β, hβ, γ, hpt b hb α β γ⟩
  · rintro ⟨b, hb, α, hα, β, hβ, γ, rfl⟩
    exact ⟨_, ⟨b, hb, α, hα, β, hβ, γ, rfl⟩, hpt b hb α β γ⟩

/-- A map that agrees near the arch with another reading of it carries the band to that band. -/
theorem image_archBand {j : X → Y} {Ψ : E3 → X} {Ψ' : E3 → Y} (G : C) {I : Set ℝ}
    (hΨ : ∀ b ∈ I, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b))
    (hj : ∀ b ∈ I, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (arch b)))
    (he : ∀ b ∈ I, j ∘ Ψ =ᶠ[𝓝 (arch b)] Ψ') :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      archBand Ψ G I = archBand Ψ' G I := by
  have key : ∀ b ∈ I, j (Ψ (arch b)) = Ψ' (arch b) ∧ ∀ v : E3,
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (arch b))
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) v) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ' (arch b) v := by
    intro b hb
    refine ⟨(he b hb).self_of_nhds, fun v => ?_⟩
    rw [← (he b hb).mfderiv_eq, mfderiv_comp (arch b) (hj b hb) (hΨ b hb)]
    rfl
  have hpt : ∀ b ∈ I, ∀ α β γ : ℝ,
      (⟨j (Ψ (arch b)), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (arch b))
          (α • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) (deriv arch b)),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (arch b))
          (β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) acrossDir +
            γ • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b) (deriv arch b)), G⟩ :
        Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨Ψ' (arch b), α • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ' (arch b) (deriv arch b),
        β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ' (arch b) acrossDir +
          γ • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ' (arch b) (deriv arch b), G⟩ := by
    intro b hb α β γ
    set M : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (arch b))
    set D : E3 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch b)
    have hL : ∀ v : E3, M (D v) = mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ' (arch b) v := (key b hb).2
    refine figurePoint_ext (key b hb).1 ?_ ?_ _
    · exact (map_smul M α _).trans (congrArg (α • ·) (hL _))
    · exact (map_add M _ _).trans (congrArg₂ (· + ·)
        ((map_smul M β _).trans (congrArg (β • ·) (hL _)))
        ((map_smul M γ _).trans (congrArg (γ • ·) (hL _))))
  ext z
  constructor
  · rintro ⟨_, ⟨b, hb, α, hα, β, hβ, γ, rfl⟩, rfl⟩
    exact ⟨b, hb, α, hα, β, hβ, γ, hpt b hb α β γ⟩
  · rintro ⟨b, hb, α, hα, β, hβ, γ, rfl⟩
    exact ⟨_, ⟨b, hb, α, hα, β, hβ, γ, rfl⟩, hpt b hb α β γ⟩

end DGGPR.Finger

end
