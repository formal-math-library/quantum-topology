/-
The sides of a line of a collar.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.LineChart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted

/-!
# The sides of a line of a collar

The coordinate along the arc tells on which side of a line of a collar a vector points: with one
sign for the whole line it is positive exactly on the vectors which, followed by a vector along
the line to larger depth, are positive pairs.  A continuous field along the line points to the
positive side, with unit rate of the coordinate and no rate of the depth.

Route: the collar map over the arc is a drawing map, whose sign is the same at all points.

## Main results

* `DefectTQFT.FRS.IsCollarLineChart.exists_lineSide`: the sign and the field.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]
  {c : BoundaryCollar X} {d : X → ℝ} {π : X → X} {h : X → ℝ} {p : X}
  {γ : ℝ → c.base.carrier} {Y : X → ℝ} {C C₀ : EuclideanHalfSpace 1 × c.base.carrier → X} {ε : ℝ}

/-- **The sides of the line**: a sign and a field along it towards the positive side. -/
theorem IsCollarLineChart.exists_lineSide (hL : IsCollarLineChart c d π h p γ Y C C₀ ε)
    (o : Manifold.Orientation (𝓡∂ 2) X) (hd : IsCollar d π) :
    ∃ (σ : ℝ) (e : X → EuclideanSpace ℝ (Fin 2)), σ * σ = 1 ∧
      (∀ a : ℝ → ℝ, Continuous a → ContinuousOn (fun u => (⟨C (halfLineMk u, γ 0),
        a u • e (C (halfLineMk u, γ 0))⟩ : TangentBundle (𝓡∂ 2) X)) (Ioo 0 1)) ∧
      ∀ x, 0 < d x → d x < 1 → π x = p →
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x (e x) = (0 : ℝ) ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x (e x) = σ ∧
        (∀ v : TangentSpace (𝓡∂ 2) x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x v = (0 : ℝ) →
          mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x v = (0 : ℝ) → v = 0) ∧
        ∀ v w : TangentSpace (𝓡∂ 2) x, (0 : ℝ) < mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x w →
          mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x w = (0 : ℝ) →
          (IsPositivePair o x v w ↔
            (0 : ℝ) < σ * (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x v)) := by
  set U : Set Plane := {z | z 0 ∈ Ioo (0 : ℝ) 1}
  set Ψ : Plane → X := fun z => C (halfLineMk (z 0), γ (z 1)) with hΨdef
  have hUo : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hΨs : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ U :=
    hL.collar.contMDiff.comp_contMDiffOn (((contMDiffOn_iff_halfLineCoord_comp.2
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contMDiff.contMDiffOn.congr
        fun z (hz : z ∈ U) => halfLineCoord_mk_of_nonneg hz.1.le))).prodMk
      (hL.arc.contMDiff.comp
        (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contMDiff).contMDiffOn)
  have hval : ∀ z ∈ U, d (Ψ z) = z 0 ∧ π (Ψ z) = c.point 0 (γ (z 1)) ∧ Y (Ψ z) = z 1 :=
    fun z hz => ⟨(hL.coord_collar ⟨hz.1.le, hz.2.le⟩ (z 1)).1,
      (hL.collar_eq (halfLineMk (z 0), γ (z 1))
        (by rw [halfLineCoord_mk_of_nonneg hz.1.le]; exact hz.2.le)).2,
      (hL.coord_collar ⟨hz.1.le, hz.2.le⟩ (z 1)).2⟩
  obtain ⟨Ω, hΩ, hmem, hYs⟩ := hL.coord_contMDiffOn
  have hΨΩ : ∀ z ∈ U, Ψ z ∈ Ω := fun z hz => hmem (z 0) ⟨hz.1.le, hz.2⟩ (z 1)
  -- the rates of the two coordinates
  have hrate : ∀ z ∈ U, ∀ v : Plane,
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d (Ψ z) (drawDeriv Ψ U z v) : ℝ) = v 0 ∧
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y (Ψ z) (drawDeriv Ψ U z v) : ℝ) = v 1 := by
    intro z hz v
    have key : ∀ {g : X → ℝ} (i : Fin 2), MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) g (Ψ z) →
        (∀ w ∈ U, g (Ψ w) = w i) →
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (Ψ z) (drawDeriv Ψ U z v) : ℝ) = v i := fun {g} i hg hgi => by
      have h1 := hg.hasMFDerivAt.comp_hasMFDerivWithinAt z
        ((hΨs z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) (g ∘ Ψ) U z
          (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) :=
        (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
          |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hgi) (hgi z hz)
      exact DFunLike.congr_fun (UniqueMDiffWithinAt.eq (hUo.uniqueMDiffWithinAt hz) h1 h2) v
    exact ⟨key 0 (hd.1.contMDiff.mdifferentiableAt (by simp)) fun w hw => (hval w hw).1,
      key 1 ((hYs.contMDiffAt (hΩ.mem_nhds (hΨΩ z hz))).mdifferentiableAt (by simp))
        fun w hw => (hval w hw).2.2⟩
  have hdraw : IsDrawingMap Ψ U := by
    refine ⟨(convex_Ioo (0 : ℝ) 1).linear_preimage
        (EuclideanSpace.proj (0 : Fin 2)).toLinearMap,
      ⟨!₂[1 / 2, 0], by
        rw [hUo.interior_eq]
        show (!₂[(1 / 2 : ℝ), 0] : Plane) 0 ∈ Ioo (0 : ℝ) 1
        norm_num⟩, hΨs, fun z hz w hw he => ?_, fun z hz v w he => ?_⟩
    · have h0 : z 0 = w 0 := by rw [← (hval z hz).1, ← (hval w hw).1, he]
      have h1 : z 1 = w 1 := by rw [← (hval z hz).2.2, ← (hval w hw).2.2, he]
      ext i; fin_cases i <;> assumption
    · have h : drawDeriv Ψ U z v = drawDeriv Ψ U z w := he
      refine PiLp.ext fun i => ?_
      fin_cases i
      exacts [((hrate z hz v).1.symm.trans (h ▸ (hrate z hz w).1) :),
        ((hrate z hz v).2.symm.trans (h ▸ (hrate z hz w).2) :)]
  obtain ⟨σ₀, hσ₀, hsign⟩ := hdraw.exists_sign o
  have hσ : -σ₀ * -σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  set at₀ : ℝ → Plane := fun u => !₂[u, 0] with hat
  set e : X → EuclideanSpace ℝ (Fin 2) := fun x => drawDeriv Ψ U (at₀ (d x)) !₂[0, -σ₀]
  have hat₀ : ∀ u ∈ Ioo (0 : ℝ) 1, at₀ u ∈ U ∧ Ψ (at₀ u) = C (halfLineMk u, γ 0) := fun u hu =>
    ⟨by simpa [U, at₀] using hu, by simp [Ψ, at₀]⟩
  refine ⟨-σ₀, e, hσ, fun a ha => ?_, fun x hx0 hx1 hπ => ?_⟩
  · have hc : Continuous fun u =>
        (⟨at₀ u, a u • !₂[0, -σ₀]⟩ : TangentBundle 𝓘(ℝ, Plane) Plane) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Plane)).symm.continuous.comp
        ((by fun_prop : Continuous at₀).prodMk (ha.smul continuous_const))
    refine ((hΨs.continuousOn_tangentMapWithin (by simp) hUo.uniqueMDiffOn).comp hc.continuousOn
      fun u hu => (hat₀ u hu).1).congr fun u hu => ?_
    refine Bundle.TotalSpace.ext (hat₀ u hu).2.symm (heq_of_eq ?_)
    show a u • drawDeriv Ψ U (at₀ (d (C (halfLineMk u, γ 0)))) !₂[0, -σ₀] = _
    rw [(hL.coord_collar ⟨hu.1.le, hu.2.le⟩ 0).1]
    exact (ContinuousLinearMap.map_smul _ _ _).symm
  obtain ⟨hzU, hΨz⟩ := hat₀ (d x) ⟨hx0, hx1⟩
  rw [← hL.eq_of_proj hd hx1.le hπ] at hΨz
  have hr := hrate _ hzU
  have hsign' := hsign _ hzU
  rw [hΨz] at hr hsign'
  set L : Plane →L[ℝ] Plane := drawDeriv Ψ U (at₀ (d x))
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (hdraw.injective_drawDeriv hzU)
  refine ⟨(hr _).1.trans rfl, (hr _).2.trans rfl, fun v h0 h1 => ?_,
    fun v w hw0 hw1 => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj v
    have : a = 0 := PiLp.ext fun i => by
      fin_cases i
      exacts [((hr a).1.symm.trans h0 :), ((hr a).2.symm.trans h1 :)]
    rw [this]
    exact map_zero L
  · obtain ⟨a, rfl⟩ := hsurj v
    obtain ⟨b, rfl⟩ := hsurj w
    refine (hsign' a b).trans ?_
    have hb1 : b 1 = 0 := (hr b).2.symm.trans hw1
    have hb0 : 0 < b 0 := lt_of_lt_of_eq hw0 (hr b).1
    rw [(hr a).2, area, hb1, mul_zero, zero_sub]
    constructor <;> intro h <;> nlinarith

end DefectTQFT.FRS

end
