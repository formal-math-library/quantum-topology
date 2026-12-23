/-
Forms, gauge transformations and the first operators along a diffeomorphism of framed manifolds.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph

/-!
# Naturality under diffeomorphisms: forms and operators

Let the differential of a diffeomorphism `f : M → N` carry the frame `e` to the frame `e'`.  Then
composition with `f` carries the calculus of forms in the frame `e'` to that in the frame `e`.

* `FarTopology.InstantonClosed.Carries`: the differential carries one frame to the other.
* `FarTopology.InstantonClosed.formPull`, `pairPull`, `pathPull`: composition with `f`.
* `Carries.starCurvature_pull`, `Carries.gaugeTransform_pull`, `Carries.extendedHessian_pull`,
  `Carries.holonomy_pull`, `Carries.l2Inner_pull`: the operators correspond.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

/-- The differential of `f` carries the frame `e` to the frame `e'`. -/
def Carries (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (e : OrientedFrame o) (e' : OrientedFrame o') : Prop :=
  ∀ x i, mfderiv (𝓡 3) (𝓡 3) f x (e.toFun i x) = e'.toFun i (f x)

variable (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)

/-- A form on `N` composed with `f`, component by component. -/
def formPull (A : Form N) : Form M := fun a x => A a (f x)

/-- A pair on `N` composed with `f`. -/
def pairPull (u : Pair N) : Pair M := (fun x => u.1 (f x), formPull f u.2)

/-- A path of pairs on `N` composed with `f`. -/
def pathPull (u : PairPath N) : PairPath M := fun t => pairPull f (u t)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Composition with a diffeomorphism is a bijection of forms. -/
theorem formPull_bijective : Function.Bijective (formPull f : Form N → Form M) :=
  ⟨fun A B h => funext fun a => funext fun y => by
      simpa [formPull] using congrFun (congrFun h a) (f.symm y),
    fun A => ⟨formPull f.symm A, by funext a x; simp [formPull]⟩⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Composition with the inverse undoes composition. -/
theorem formPull_symm (A : Form M) : formPull f (formPull f.symm A) = A := by
  funext a x; simp [formPull]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Composition with the inverse undoes composition of pairs. -/
theorem pairPull_symm (u : Pair M) : pairPull f (pairPull f.symm u) = u := by
  simp [pairPull, formPull_symm]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Composition with the inverse undoes composition of paths. -/
theorem pathPull_symm (u : PairPath M) : pathPull f (pathPull f.symm u) = u :=
  funext fun t => pairPull_symm f (u t)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A diffeomorphism does not change whether a map is differentiable. -/
theorem mdifferentiableAt_comp_diffeomorph_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : N → V} {x : M} : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) (g ∘ f) x ↔
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g (f x) := by
  refine ⟨fun h => ?_, fun h => h.comp x (f.mdifferentiable (by simp) x)⟩
  have hx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) (g ∘ f) (f.symm (f x)) := by simpa using h
  simpa [Function.comp_def] using hx.comp (f x) (f.symm.mdifferentiable (by simp) (f x))

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Composition with a diffeomorphism keeps smooth forms. -/
theorem isConnection_formPull {A : Form N} (hA : IsConnection A) : IsConnection (formPull f A) :=
  fun a => ⟨(hA a).1.comp f.contMDiff, fun x => (hA a).2 (f x)⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A form is a connection exactly when its composite with the diffeomorphism is one. -/
theorem isConnection_formPull_iff {A : Form N} :
    IsConnection (formPull f A) ↔ IsConnection A := by
  refine ⟨fun h => ?_, isConnection_formPull f⟩
  have h' := isConnection_formPull f.symm h
  rwa [show formPull f.symm (formPull f A) = A from funext fun a => funext fun y => by
    simp [formPull]] at h'

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A gauge transformation composed with a diffeomorphism is one. -/
theorem mem_gaugeGroup_comp_iff {g : N → ℍ[ℝ]} :
    (g ∘ f) ∈ gaugeGroup M ↔ g ∈ gaugeGroup N := by
  refine ⟨fun h => ⟨?_, fun y => ?_⟩, fun h => ⟨h.1.comp f.contMDiff, fun x => h.2 (f x)⟩⟩
  · simpa [Function.comp_def] using h.1.comp f.symm.contMDiff
  · simpa using h.2 (f.symm y)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A pair is smooth exactly when its composite with the diffeomorphism is. -/
theorem isSmoothPair_pairPull_iff {u : Pair N} :
    IsSmoothPair (pairPull f u) ↔ IsSmoothPair u := by
  refine ⟨fun h => ⟨?_, fun y => ?_, (isConnection_formPull_iff f).1 h.2.2⟩,
    fun h => ⟨h.1.comp f.contMDiff, fun x => h.2.1 (f x), isConnection_formPull f h.2.2⟩⟩
  · simpa [pairPull, Function.comp_def] using h.1.comp f.symm.contMDiff
  · simpa [pairPull] using h.2.1 (f.symm y)

variable {f} {e : OrientedFrame o} {e' : OrientedFrame o'}

namespace Carries

/-- The inverse carries the frames back. -/
theorem symm (hf : Carries f e e') : Carries f.symm e' e :=
  fun y i => Manifold.mfderiv_symm_of_diffeomorph hf y i

/-- The identification of the two framed manifolds. -/
theorem identification (hf : Carries f e e') :
    Manifold.IsFrameIdentification e.toFun e'.toFun f.toHomeomorph.toOpenPartialHomeomorph :=
  Manifold.isFrameIdentification_of_diffeomorph hf

/-- Derivatives along the frames correspond, for every function. -/
theorem deriv_comp (hf : Carries f e e') (a : Fin 3) (g : N → ℍ[ℝ]) (x : M) :
    e.deriv a (g ∘ f) x = e'.deriv a g (f x) := by
  by_cases hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g (f x)
  · exact hf.identification.frameDeriv_comp (mem_univ x) a hg
  · have h := mt (mdifferentiableAt_comp_diffeomorph_iff f (g := g) (x := x)).1 hg
    simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_zero_of_not_mdifferentiableAt hg,
      mfderiv_zero_of_not_mdifferentiableAt h]
    rfl

/-- Iterated derivatives along the frames correspond. -/
theorem iteratedDeriv_comp (hf : Carries f e e') (w : List (Fin 3)) (g : N → ℍ[ℝ]) :
    e.iteratedDeriv w (g ∘ f) = e'.iteratedDeriv w g ∘ f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    show e.deriv a (e.iteratedDeriv w (g ∘ f)) x = e'.deriv a (e'.iteratedDeriv w g) (f x)
    rw [ih, hf.deriv_comp]

/-- Structure functions correspond. -/
theorem structureFunction_eq (hf : Carries f e e') (i j k : Fin 3) (x : M) :
    Manifold.structureFunction e.isFrame i j k x =
      Manifold.structureFunction e'.isFrame i j k (f x) :=
  hf.identification.structureFunction_eq (mem_univ x) i j k

/-- Divergences correspond. -/
theorem frameDivergence_eq (hf : Carries f e e') (i : Fin 3) (x : M) :
    Manifold.frameDivergence e.isFrame i x = Manifold.frameDivergence e'.isFrame i (f x) :=
  hf.identification.frameDivergence_eq (mem_univ x) i

/-- The curvature corresponds. -/
theorem starCurvature_pull (hf : Carries f e e') (A : Form N) :
    starCurvature e (formPull f A) = formPull f (starCurvature e' A) := by
  funext a x
  have hd : ∀ i k, e.deriv i (formPull f A k) x = e'.deriv i (A k) (f x) := fun i k =>
    hf.deriv_comp i (A k) x
  simp only [starCurvature, formPull, hd, hf.structureFunction_eq]

/-- Gauge transformations correspond. -/
theorem gaugeTransform_pull (hf : Carries f e e') (g : N → ℍ[ℝ]) (A : Form N) :
    gaugeTransform e (g ∘ f) (formPull f A) = formPull f (gaugeTransform e' g A) := by
  funext a x
  simp only [gaugeTransform, formPull, Function.comp_apply, hf.deriv_comp]

/-- Irreducible connections correspond. -/
theorem isIrreducible_pull_iff (hf : Carries f e e') (A : Form N) :
    IsIrreducible e (formPull f A) ↔ IsIrreducible e' A := by
  constructor
  · intro h g hg hA
    refine (h (g ∘ f) ((mem_gaugeGroup_comp_iff f).2 hg) ?_).imp (fun h1 => ?_) (fun h1 => ?_)
    · rw [hf.gaugeTransform_pull, hA]
    all_goals
      funext y
      simpa using congrFun h1 (f.symm y)
  · intro h g hg hA
    have hgf : (g ∘ f.symm) ∘ f = g := by funext x; simp
    rw [← hgf] at hg hA
    rw [hf.gaugeTransform_pull] at hA
    refine (h (g ∘ f.symm) ((mem_gaugeGroup_comp_iff f).1 hg)
      ((formPull_bijective f).1 hA)).imp (fun h1 => ?_) (fun h1 => ?_)
    all_goals
      funext x
      simpa using congrFun h1 (f x)

/-- Covariant derivatives correspond. -/
theorem covDeriv_pull (hf : Carries f e e') (A : Form N) (γ : N → ℍ[ℝ]) :
    covDeriv e (formPull f A) (γ ∘ f) = formPull f (covDeriv e' A γ) := by
  funext a x
  simp only [covDeriv, formPull, Function.comp_apply, hf.deriv_comp]

/-- The extended Hessians correspond. -/
theorem extendedHessian_pull (hf : Carries f e e') (A : Form N) (u : Pair N) :
    extendedHessian e (formPull f A) (pairPull f u) = pairPull f (extendedHessian e' A u) := by
  have hd : ∀ i (g : N → ℍ[ℝ]) x, e.deriv i (fun y => g (f y)) x = e'.deriv i g (f x) :=
    fun i g x => hf.deriv_comp i g x
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [extendedHessian, covAdjoint, pairPull, hf.frameDivergence_eq]
    simp only [formPull]
    simp only [← hd]
    rfl
  · simp only [extendedHessian, covDeriv, starCovCurl, pairPull, formPull,
      hf.structureFunction_eq]
    simp only [← hd]
    rfl

/-- Components along curves correspond, for every curve. -/
theorem alongCurve_pull (hf : Carries f e e') (A : Form N) (c : ℝ → M) (τ : ℝ) :
    alongCurve e (formPull f A) c τ = alongCurve e' A (f ∘ c) τ := by
  unfold alongCurve
  refine Finset.sum_congr rfl fun a _ => congrArg (· • A a (f (c τ))) ?_
  by_cases hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c τ
  · rw [mfderiv_comp τ (f.mdifferentiable (by simp) (c τ)) hc]
    exact (hf.identification.coeff_mfderiv (mem_univ (c τ)) a _).symm
  · have hc' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ c) τ := fun h => hc (by
      simpa [Function.comp_def] using (f.symm.mdifferentiable (by simp) _).comp τ h)
    simp only [mfderiv_zero_of_not_mdifferentiableAt hc, mfderiv_zero_of_not_mdifferentiableAt hc']
    exact (map_zero _).trans (map_zero _).symm

/-- Transports correspond. -/
theorem isTransport_pull_iff (hf : Carries f e e') (A : Form N) (c : ℝ → M) (u : ℝ → ℍ[ℝ]) :
    IsTransport e (formPull f A) c u ↔ IsTransport e' A (f ∘ c) u := by
  simp [IsTransport, hf.alongCurve_pull]

/-- Holonomies correspond. -/
theorem holonomy_pull (hf : Carries f e e') (A : Form N) (c : ℝ → M) :
    holonomy e (formPull f A) c = holonomy e' A (f ∘ c) := by
  have h : IsTransport e (formPull f A) c = IsTransport e' A (f ∘ c) :=
    funext fun u => propext (hf.isTransport_pull_iff A c u)
  unfold holonomy
  rw [h]

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace M]

/-- Integrals correspond. -/
theorem integral_comp (hf : Carries f e e') (φ : N → ℝ) :
    ∫ x, φ (f x) ∂Manifold.frameVolume e.toFun = ∫ y, φ y ∂Manifold.frameVolume e'.toFun :=
  (Manifold.measurePreserving_of_diffeomorph hf).integral_comp
    f.toHomeomorph.measurableEmbedding φ

/-- The inner products correspond. -/
theorem l2Inner_pull (hf : Carries f e e') (ν b : Form N) :
    l2Inner e (formPull f ν) (formPull f b) = l2Inner e' ν b :=
  hf.integral_comp fun y => ∑ a, inner ℝ (ν a y) (b a y)

/-- The Sobolev norms correspond. -/
theorem sobolevNorm_pull (hf : Carries f e e') (m : ℕ) (p : ℝ) (b : Form N) :
    sobolevNorm e m p (formPull f b) = sobolevNorm e' m p b := by
  have hd : ∀ w (g : N → ℍ[ℝ]) x,
      e.iteratedDeriv w (fun y => g (f y)) x = e'.iteratedDeriv w g (f x) :=
    fun w g x => congrFun (hf.iteratedDeriv_comp w g) x
  unfold sobolevNorm
  rw [← hf.integral_comp fun y => ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a,
    ‖e'.iteratedDeriv (List.ofFn w) (b a) y‖ ^ p]
  simp only [← hd]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [CompactSpace M] in
/-- The bounds in the smooth norms correspond. -/
theorem hasCBound_pull_iff (hf : Carries f e e') (m : ℕ) (R : ℝ) (b : Form N) :
    HasCBound e m R (formPull f b) ↔ HasCBound e' m R b := by
  have hd : ∀ w a x, e.iteratedDeriv w (formPull f b a) x = e'.iteratedDeriv w (b a) (f x) :=
    fun w a x => congrFun (hf.iteratedDeriv_comp w (b a)) x
  simp only [HasCBound, hd]
  exact ⟨fun h w hw a y => by simpa using h w hw a (f.symm y),
    fun h w hw a x => h w hw a (f x)⟩

/-- The Chern-Simons functionals correspond. -/
theorem chernSimons_pull (hf : Carries f e e') (A : Form N) :
    chernSimons e (formPull f A) = chernSimons e' A := by
  unfold chernSimons
  rw [hf.starCurvature_pull, ← hf.l2Inner_pull]
  rfl

end Carries

end FarTopology.InstantonClosed
