/-
A small unknot through the basepoint of a diagram of a three-manifold.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceBall
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.PushedArc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The small unknot through the basepoint

In a ball centred at the basepoint of a diagram with one basepoint, in which the Heegaard surface
is the horizontal plane, a vertical circle through the basepoint is a null-homologous knot, and
the diagram with the second point of the circle on the plane as further basepoint is a doubly
pointed diagram of this knot.

## Main definitions

* `FloerAnalysis.smallUnknot ψ`: the circle, in the ball `ψ`.

## Main results

* `FloerAnalysis.isNullHomologous_smallUnknot`: it is null-homologous.
* `FloerAnalysis.exists_isKnotDiagramOf_smallUnknot`: a diagram with one basepoint is a diagram
  of such a knot; `FloerAnalysis.exists_isKnotDiagram_smallUnknot_within`: the ball may be taken
  in any neighbourhood of the basepoint.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The vertical circle of diameter one through the origin and `(1, 0, 0)`, going upwards at the
origin. -/
def unknotCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - Real.cos t) / 2, 0, Real.sin t / 2]

theorem hasDerivAt_unknotCurve (t : ℝ) :
    HasDerivAt unknotCurve !₂[Real.sin t / 2, 0, Real.cos t / 2] t := by
  have h : ∀ i : Fin 3, HasDerivAt (fun t => unknotCurve t i)
      ((!₂[Real.sin t / 2, 0, Real.cos t / 2] : EuclideanSpace ℝ (Fin 3)) i) t := by
    intro i
    fin_cases i
    · simpa [unknotCurve] using ((Real.hasDerivAt_cos t).const_sub 1).div_const 2
    · simpa [unknotCurve] using hasDerivAt_const t (0 : ℝ)
    · simpa [unknotCurve] using (Real.hasDerivAt_sin t).div_const 2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 h)

theorem contDiff_unknotCurve : ContDiff ℝ ∞ unknotCurve := by
  refine contDiff_piLp _ |>.2 fun i => ?_
  fin_cases i <;> simp [unknotCurve] <;> fun_prop

theorem deriv_unknotCurve_ne_zero (t : ℝ) :
    (!₂[Real.sin t / 2, 0, Real.cos t / 2] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have h0 : Real.sin t = 0 := by simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have h2 : Real.cos t = 0 := by simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  have := Real.sin_sq_add_cos_sq t
  simp [h0, h2] at this

theorem norm_unknotCurve_le (t : ℝ) : ‖unknotCurve t‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨zero_le_one, ?_⟩
  simp [unknotCurve, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq t, Real.neg_one_le_cos t]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The small unknot of a ball: the image of the vertical circle. -/
def smallUnknot (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hinj : Injective ψ) :
    Knot.Link (𝓡 3) M 1 where
  toFun _ t := ψ (unknotCurve t)
  contMDiff' _ := hψ.contMDiff.comp contDiff_unknotCurve.contMDiff
  periodic' _ t := by simp [unknotCurve]
  mfderiv_ne_zero' _ t h := by
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 3) _ => L (1 : ℝ)) h
    rw [show (fun t => ψ (unknotCurve t)) = ψ ∘ unknotCurve from rfl,
      mfderiv_comp t (hψ.contMDiff.mdifferentiable (by simp) _)
      (hasDerivAt_unknotCurve t).differentiableAt.mdifferentiableAt] at h1
    simp only [mfderiv_eq_fderiv] at h1
    refine deriv_unknotCurve_ne_zero t ?_
    rw [← (hasDerivAt_unknotCurve t).deriv, ← fderiv_apply_one_eq_deriv]
    exact ((hψ _).mfderivToContinuousLinearEquiv (by simp)).injective
      (h1.trans (map_zero _).symm)
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) (hinj h)
    have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) (hinj h)
    simp [unknotCurve] at h0 h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (θ := s) (ψ := t) (by linarith) (by linarith))
    exact ⟨k, by rw [hk]; ring⟩

variable {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ}
    {hinj : Injective ψ}

omit [T2Space M] in
theorem smallUnknot_apply [T2Space M] (i : Fin 1) (t : ℝ) :
    smallUnknot ψ hψ hinj i t = ψ (unknotCurve t) :=
  rfl

/-- The small unknot is null-homologous: its loop contracts in the ball. -/
theorem isNullHomologous_smallUnknot : (smallUnknot ψ hψ hinj).IsNullHomologous := by
  let γ : Path (unknotCurve 0) (unknotCurve 0) :=
    { toFun := fun t => unknotCurve (2 * Real.pi * t)
      continuous_toFun := contDiff_unknotCurve.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp [unknotCurve] }
  have hγ : Path.Homotopic γ (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  have h1 : (smallUnknot ψ hψ hinj).loop = γ.map hψ.contMDiff.continuous := by
    ext t
    rfl
  have h2 : Path.Homotopic (smallUnknot ψ hψ hinj).loop (Path.refl _) := by
    rw [h1]
    have := hγ.map ⟨ψ, hψ.contMDiff.continuous⟩
    exact this
  unfold Knot.Link.IsNullHomologous
  rw [Path.Homotopic.Quotient.eq.2 h2]
  exact map_one Abelianization.of

variable {H₁ H₂ : Set M}

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The half disc of a pushed arc inside a ball with a horizontal surface. -/
theorem isPushedArc_of_ball (hc : Continuous ψ) (hinj : Injective ψ) {H H' C : Set M}
    {F : ℂ → EuclideanSpace ℝ (Fin 3)} (hF : Continuous F) (hFinj : Injective F)
    (hsub : ∀ u : ℂ, 0 ≤ u.im → ψ (F u) ∈ H)
    (hiff : ∀ u : ℂ, 0 ≤ u.im → (ψ (F u) ∈ H' ↔ u.im = 0)) (hC : Disjoint (range ψ) C) :
    Manifold3.IsPushedArc H H' C (ψ (F (-1))) (ψ (F 1))
      ((fun u => ψ (F u)) '' {u : ℂ | ‖u‖ = 1 ∧ 0 ≤ u.im}) := by
  refine ⟨fun u => ψ (F u), (hc.comp hF).continuousOn, (hinj.comp hFinj).injOn, ?_,
    fun u hu => hiff u hu.2, rfl, rfl, rfl, fun u _ _ h => disjoint_left.1 hC (mem_range_self _) h⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hsub u hu.2

/-- Every point of the upper half of the unit circle has an angle between zero and a half turn. -/
theorem exists_angle_upper {u : ℂ} (hu : ‖u‖ = 1) (him : 0 ≤ u.im) :
    ∃ θ ∈ Icc 0 Real.pi, u.re = Real.cos θ ∧ u.im = Real.sin θ := by
  have hne : u ≠ 0 := by
    intro h
    simp [h] at hu
  refine ⟨u.arg, ⟨Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi u⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hne, hu, div_one]
  · rw [Complex.sin_arg, hu, div_one]

/-- A diagram with one basepoint, with the second point of the small unknot on the surface, is
a diagram compatible with the small unknot. -/
theorem isKnotDiagram_smallUnknot {g k : ℕ} (hk : k = 1)
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (h₁ : ∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) (h₂ : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2)
    (hC : Disjoint (range ψ) (Manifold3.circleSet α ∪ Manifold3.circleSet β))
    (hw : ∀ i, w i = ψ 0) :
    Manifold3.IsKnotDiagram g k H₁ H₂ α β w (fun _ => ψ (EuclideanSpace.single 0 1))
      (smallUnknot ψ hψ hinj) := by
  subst hk
  obtain ⟨hd, htr, hwmem⟩ := Manifold3.isPointedHeegaardDiagram_one_iff.1 h
  have hcont : Continuous ψ := hψ.contMDiff.continuous
  have he : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
  have hzmem : ψ (EuclideanSpace.single 0 1) ∈
      (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) :=
    ⟨⟨(h₁ _).2 he.le, (h₂ _).2 he.ge⟩, fun hmem => disjoint_left.1 hC (mem_range_self _) hmem⟩
  have hne : ψ 0 ≠ ψ (EuclideanSpace.single 0 1) := fun e => by
    simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) (hinj e)
  rw [hw 0] at hwmem
  set F₁ : ℂ → EuclideanSpace ℝ (Fin 3) := fun u => !₂[(1 - u.re) / 2, 0, -u.im / 2] with hF₁
  set F₂ : ℂ → EuclideanSpace ℝ (Fin 3) := fun u => !₂[(1 + u.re) / 2, 0, u.im / 2] with hF₂
  have hF₁i : Injective F₁ := fun u u' e => by
    have e0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) e
    have e2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) e
    simp [hF₁] at e0 e2
    exact Complex.ext (by linarith) (by linarith)
  have hF₂i : Injective F₂ := fun u u' e => by
    have e0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) e
    have e2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) e
    simp [hF₂] at e0 e2
    exact Complex.ext (by linarith) (by linarith)
  have hF₁c : Continuous F₁ := by rw [hF₁]; fun_prop
  have hF₂c : Continuous F₂ := by rw [hF₂]; fun_prop
  have hz0 : F₁ (-1) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [hF₁]
  have hw0 : F₁ 1 = 0 := by ext i; fin_cases i <;> simp [hF₁]
  have hw0' : F₂ (-1) = 0 := by ext i; fin_cases i <;> simp [hF₂]
  have hz0' : F₂ 1 = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [hF₂]
  have hpi := Real.pi_pos
  have hA₁ := isPushedArc_of_ball (H := H₁) (H' := H₂) (C := Manifold3.circleSet α) hcont hinj
    hF₁c hF₁i (fun u hu => (h₁ _).2 (by simp [hF₁]; linarith))
    (fun u hu => by
      rw [h₂]
      simp [hF₁]
      constructor <;> intro <;> linarith)
    (hC.mono_right subset_union_left)
  have hA₂ := isPushedArc_of_ball (H := H₂) (H' := H₁) (C := Manifold3.circleSet β) hcont hinj
    hF₂c hF₂i (fun u hu => (h₂ _).2 (by simp [hF₂]; linarith))
    (fun u hu => by
      rw [h₁]
      simp [hF₂]
      constructor <;> intro <;> linarith)
    (hC.mono_right subset_union_right)
  rw [hz0, hw0] at hA₁
  rw [hw0', hz0'] at hA₂
  have himg₁ : (fun u => ψ (F₁ u)) '' {u : ℂ | ‖u‖ = 1 ∧ 0 ≤ u.im} =
      smallUnknot ψ hψ hinj 0 '' Icc Real.pi (2 * Real.pi) := by
    ext y
    constructor
    · rintro ⟨u, ⟨hu, him⟩, rfl⟩
      obtain ⟨θ, hθ, hre, hi⟩ := exists_angle_upper hu him
      refine ⟨2 * Real.pi - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
      rw [smallUnknot_apply]
      refine congrArg ψ ?_
      ext i; fin_cases i <;> simp [hF₁, unknotCurve, hre, hi]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨Real.cos t, -Real.sin t⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
        linarith [Real.sin_sq_add_cos_sq t, neg_sq (Real.sin t)]
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - Real.pi) (by linarith [ht.1])
          (by linarith [ht.2])
        rw [Real.sin_sub_pi] at this
        simpa using this
      · rw [smallUnknot_apply]
        refine congrArg ψ ?_
        ext i; fin_cases i <;> simp [hF₁, unknotCurve]
  have himg₂ : (fun u => ψ (F₂ u)) '' {u : ℂ | ‖u‖ = 1 ∧ 0 ≤ u.im} =
      smallUnknot ψ hψ hinj 0 '' Icc (2 * Real.pi) (Real.pi + 2 * Real.pi) := by
    ext y
    constructor
    · rintro ⟨u, ⟨hu, him⟩, rfl⟩
      obtain ⟨θ, hθ, hre, hi⟩ := exists_angle_upper hu him
      refine ⟨Real.pi - θ + 2 * Real.pi, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
      rw [(smallUnknot ψ hψ hinj).periodic 0, smallUnknot_apply]
      refine congrArg ψ ?_
      ext i; fin_cases i <;> simp [hF₂, unknotCurve, hre, hi]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨-Real.cos t, Real.sin t⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
        linarith [Real.sin_sq_add_cos_sq t, neg_sq (Real.cos t)]
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - 2 * Real.pi) (by linarith [ht.1])
          (by linarith [ht.2])
        rw [Real.sin_sub_two_pi] at this
        simpa using this
      · rw [smallUnknot_apply]
        refine congrArg ψ ?_
        ext i; fin_cases i <;> simp [hF₂, unknotCurve, sub_eq_add_neg]
  rw [himg₁] at hA₁
  rw [himg₂] at hA₂
  have hKs : smallUnknot ψ hψ hinj 0 Real.pi = ψ (EuclideanSpace.single 0 1) := by
    rw [smallUnknot_apply]
    refine congrArg ψ ?_
    ext i; fin_cases i <;> simp [unknotCurve]
  have hKt : smallUnknot ψ hψ hinj 0 (2 * Real.pi) = ψ 0 := by
    rw [smallUnknot_apply]
    refine congrArg ψ ?_
    ext i; fin_cases i <;> simp [unknotCurve]
  have hfin := Manifold3.isKnotDiagram_one_of_isPushedArc hd htr hwmem hzmem hne
    (by linarith : Real.pi < 2 * Real.pi) (by linarith) hKs hKt hA₁ hA₂
  have e1 : w = ![ψ 0] := funext fun i => by rw [hw i, Matrix.cons_val_fin_one]
  have e2 : (fun _ : Fin 1 => ψ (EuclideanSpace.single 0 1)) =
      ![ψ (EuclideanSpace.single 0 1)] := funext fun i => by rw [Matrix.cons_val_fin_one]
  rw [e1, e2]
  exact hfin

/-- A diagram with one basepoint, on its surface in an oriented three-manifold, is a doubly
pointed diagram of a small unknot in a positively oriented ball about its basepoint, in any
given neighbourhood of this. -/
theorem exists_isKnotDiagram_smallUnknot_within {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}
    (hk : D.k = 1) {H₁ H₂ : Set M} {ι : D.Surface → M}
    (hι : HeegaardFloer.IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) {N : Set M}
    (hN : ∀ i, N ∈ 𝓝 (ι (D.w i))) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
      (hinj : Injective ψ) (z : Fin D.k → D.Surface),
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧ range ψ ⊆ N ∧
        (∀ i, ψ 0 = ι (D.w i)) ∧ Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
          (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
          (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z)
          (smallUnknot ψ hψ hinj) := by
  obtain ⟨i₀⟩ : Nonempty (Fin D.k) := ⟨⟨0, hk ▸ one_pos⟩⟩
  set α := fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i)
  set β := fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)
  have hclosed : IsClosed (Manifold3.circleSet α ∪ Manifold3.circleSet β) :=
    (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hι.isPointed.lower_isEmbedding i).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hι.isPointed.upper_isEmbedding i).continuous).isClosed)
  have hN' : (Manifold3.circleSet α ∪ Manifold3.circleSet β)ᶜ ∩ N ∈ 𝓝 (ι (D.w i₀)) :=
    Filter.inter_mem (hclosed.isOpen_compl.mem_nhds (hι.isPointed.basepoint_mem i₀).2) (hN i₀)
  obtain ⟨ψ, hψ, hinj, ho, h0, hsub, h₁, h₂⟩ :=
    exists_ball_at_surface hι.complexStructure (D.w i₀) hN'
  obtain ⟨q, hq⟩ : ψ (EuclideanSpace.single 0 1) ∈ range ι := by
    rw [hι.complexStructure.range_eq]
    exact ⟨(h₁ _).2 (by simp), (h₂ _).2 (by simp)⟩
  have hall : ∀ i : Fin D.k, i = i₀ := fun i => by
    have h1 := i.isLt
    have h2 := i₀.isLt
    exact Fin.ext (by omega)
  refine ⟨ψ, hψ, hinj, fun _ => q, ho, hsub.trans inter_subset_right,
    fun i => by rw [hall i, h0], ?_⟩
  have h := isKnotDiagram_smallUnknot (hψ := hψ) (hinj := hinj) hk hι.isPointed h₁ h₂
    (disjoint_left.2 fun y hy hy' => (hsub hy).1 hy')
    (fun i => by rw [hall i]; exact h0.symm)
  simpa [α, β, Function.comp_def, hq] using h

/-- A diagram with one basepoint, on its surface in an oriented three-manifold, is a doubly
pointed diagram of a small unknot in a positively oriented ball. -/
theorem exists_isKnotDiagram_smallUnknot {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}
    (hk : D.k = 1) {H₁ H₂ : Set M} {ι : D.Surface → M}
    (hι : HeegaardFloer.IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
      (hinj : Injective ψ) (z : Fin D.k → D.Surface),
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
        Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
          (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
          (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z)
          (smallUnknot ψ hψ hinj) := by
  obtain ⟨ψ, hψ, hinj, z, ho, -, -, h⟩ :=
    exists_isKnotDiagram_smallUnknot_within hk hι fun _ => Filter.univ_mem
  exact ⟨ψ, hψ, hinj, z, ho, h⟩

/-- A diagram with one basepoint of an oriented three-manifold is a doubly pointed diagram of a
small unknot in a positively oriented ball. -/
theorem exists_isKnotDiagramOf_smallUnknot {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}
    (hk : D.k = 1) (hD : D.IsDiagramOf o) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
      (hinj : Injective ψ)
      (z : Fin D.k → D.Surface), (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
        D.IsKnotDiagramOf o z (smallUnknot ψ hψ hinj) := by
  obtain ⟨H₁, H₂, ι, hι⟩ := hD
  obtain ⟨ψ, hψ, hinj, z, ho, h⟩ := exists_isKnotDiagram_smallUnknot hk hι
  exact ⟨ψ, hψ, hinj, z, ho, H₁, H₂, ι, hι, h⟩

end FloerAnalysis

end
