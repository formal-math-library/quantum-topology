/-
Circles, systems and their steps carried by diffeomorphisms of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ComplexModel

/-!
# Systems carried by diffeomorphisms

A diffeomorphism of surfaces carries systems to systems, steps to steps and crossing families to
crossing families: the velocity of an image curve is the image of the velocity under the
derivative.

## Main results

* `FloerAnalysis.MOV.velocity_comp`, `FloerAnalysis.MOV.crosses_comp`.
* `FloerAnalysis.MOV.IsSystem.map`, `FloerAnalysis.MOV.SystemsJoined.map`.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.MOV

open HeegaardFloer HeegaardFloer.CurveFamily

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The velocity of a curve is the derivative of its angular parametrisation. -/
theorem velocity_eq_mfderiv {c : Circle → X} {s : Circle}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0) :
    velocity c s = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 (1 : ℝ) := by
  rw [hc.mfderiv]
  simp [velocity, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rfl

/-- A smooth curve is differentiable in the angle. -/
theorem mdifferentiableAt_angle {c : Circle → X} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (s : Circle)
    (θ : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) θ :=
  (hc.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiable (by simp) θ

/-- The velocity of the image of a curve is the image of its velocity. -/
theorem velocity_comp {c : Circle → X} {φ : X → Y} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ) (s : Circle) :
    velocity (φ ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s) (velocity c s) := by
  rw [velocity_eq_mfderiv (mdifferentiableAt_angle (hφ.comp hc) s 0),
    velocity_eq_mfderiv (mdifferentiableAt_angle hc s 0)]
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (φ ∘ fun θ => c (s * Circle.exp θ)) 0 =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c (s * Circle.exp 0))).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0) :=
    mfderiv_comp 0 (hφ.mdifferentiable (by simp) _) (mdifferentiableAt_angle hc s 0)
  rw [Circle.exp_zero, mul_one] at h
  exact congrArg (fun L => L (1 : ℝ)) h

/-- A real linear map of the plane multiplies the oriented area of two vectors by its
determinant. -/
theorem im_conj_mul_apply (L : ℂ →L[ℝ] ℂ) (x y : ℂ) :
    (conj (L x) * L y).im = L.det * (conj x * y).im := by
  rw [det_eq_im_conj_mul]
  exact Cells.im_conj_mul_map L x y

/-- The derivative of a diffeomorphism is injective. -/
theorem injective_mfderiv (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) (x : X) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x) := by
  rw [← (φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ((φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective

/-- The derivative of a diffeomorphism has non-zero determinant. -/
theorem det_mfderiv_ne_zero (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) (x : X) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det ≠ 0 := by
  intro h0
  have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
  rw [LinearMap.ker_eq_bot.2] at hlt
  · exact lt_irrefl _ hlt
  · exact injective_mfderiv φ x

/-- Diffeomorphisms keep crossings. -/
theorem crosses_comp {n : ℕ} {a b : Fin n → Circle → X} (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)
    (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) (hb : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (h : Crosses a b) : Crosses (fun i => φ ∘ a i) (fun i => φ ∘ b i) := by
  intro i j s t hst
  have hst' : a i s = b j t := φ.injective hst
  rw [velocity_comp (ha i) φ.contMDiff, velocity_comp (hb j) φ.contMDiff, hst']
  exact (im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (b j t) : ℂ →L[ℝ] ℂ) (velocity (a i) s)
    (velocity (b j) t)).trans_ne (mul_ne_zero (det_mfderiv_ne_zero φ _) (h i j s t hst'))

variable [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] {avoid : Set X} {n : ℕ}
  {γ γ' : Fin n → Circle → X}

/-- A diffeomorphism carries a system to a system. -/
theorem IsSystem.map (h : IsSystem avoid γ) (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    IsSystem (φ '' avoid) fun i => φ ∘ γ i := by
  refine ⟨fun i => (h.isSmoothEmbedding i).diffeomorph_comp φ, fun i j hij => ?_, fun i => ?_, ?_⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective φ.injective (h.disjoint hij)
  · simp only [range_comp]
    exact disjoint_image_of_injective φ.injective (h.disjoint_avoid i)
  · simp only [range_comp, ← image_iUnion]
    rw [← image_compl_eq (f := φ) φ.bijective]
    exact h.isPreconnected_compl.image _ φ.continuous.continuousOn

/-- A diffeomorphism carries isotopies to isotopies. -/
theorem isSmoothCircleIsotopy_map (h : IsSmoothCircleIsotopy avoid γ γ')
    (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    IsSmoothCircleIsotopy (φ '' avoid) (fun i => φ ∘ γ i) fun i => φ ∘ γ' i := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have hr : ∀ G : Fin n → Circle → X,
      (range fun i => range fun u => φ (G i u)) = image φ '' range (range ∘ G) := fun G => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp φ (G i))
  refine ⟨fun i => φ ∘ F i, fun i => φ.contMDiff.comp (hF i), ?_, ?_, fun t hmem => ?_⟩
  · rw [show (range ∘ fun i => φ ∘ γ i) = fun i => range fun u => φ (γ i u) from rfl, hr, ← h0]
    exact hr fun i u => F i (0, u)
  · rw [show (range ∘ fun i => φ ∘ γ' i) = fun i => range fun u => φ (γ' i u) from rfl, hr, ← h1]
    exact hr fun i u => F i (1, u)
  · refine ⟨fun i => ⟨((ht t hmem).1 i).1.diffeomorph_comp φ, ?_⟩, fun i j hij => ?_⟩
    · rw [show (fun u => (φ ∘ F i) (t, u)) = φ ∘ fun u => F i (t, u) from rfl, range_comp]
      exact disjoint_image_of_injective φ.injective ((ht t hmem).1 i).2
    · change Disjoint (range (φ ∘ fun u => F i (t, u))) (range (φ ∘ fun u => F j (t, u)))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective φ.injective ((ht t hmem).2 hij)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] in
/-- A diffeomorphism carries handleslides to handleslides. -/
theorem isSmoothHandleslide_map (h : IsSmoothHandleslide avoid γ γ')
    (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    IsSmoothHandleslide (φ '' avoid) (fun i => φ ∘ γ i) fun i => φ ∘ γ' i := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := h
  refine ⟨σ, i, j, hij, fun l hlj => ?_, U, φ ∘ P, hU, hsub, φ.injective.comp_injOn hinj,
    φ.contMDiff.comp_contMDiffOn hP, fun ζ hζ => ?_, ?_, fun l hli hlj => ?_, ?_⟩
  · simp only [range_comp, hl l hlj]
  · rw [mfderiv_comp ζ (φ.mdifferentiable (by simp) _)
      ((hP.contMDiffAt (hU.mem_nhds hζ)).mdifferentiableAt (by simp))]
    exact (injective_mfderiv φ (P ζ)).comp (hdiff ζ hζ)
  · rw [image_comp]
    exact disjoint_image_of_injective φ.injective havoid
  · rw [image_comp, range_comp]
    exact disjoint_image_of_injective φ.injective (hdis l hli hlj)
  · simp only [image_comp, range_comp]
    have := congrArg (fun A => image φ '' A) hbd
    simpa only [image_insert_eq, image_singleton] using this

/-- A diffeomorphism carries joined systems to joined systems. -/
theorem SystemsJoined.map (h : SystemsJoined avoid γ γ') (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    SystemsJoined (φ '' avoid) (fun i => φ ∘ γ i) fun i => φ ∘ γ' i :=
  Relation.ReflTransGen.lift (fun δ : Fin n → Circle → X => fun i => φ ∘ δ i)
    (fun _ _ hs => ⟨hs.1.map φ, hs.2.1.map φ,
      hs.2.2.imp (isSmoothCircleIsotopy_map · φ) (isSmoothHandleslide_map · φ)⟩) _ _ h

end FloerAnalysis.MOV

end
