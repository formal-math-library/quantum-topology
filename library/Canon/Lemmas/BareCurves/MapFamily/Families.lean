/-
Families of functions that solve the equation give families of holomorphic maps.
-/
import Canon.Lemmas.BareCurves.MapFamily.Projection

/-!
# Families of maps that are given by functions

## Main results

* `BareCurves.IsAddition.isOntoAt`: the linearised equation of the maps is onto if that of the
  functions is.
* `BareCurves.IsAddition.existsUnique_tangent`: the tangents of a family of maps.
* `BareCurves.IsAddition.exists_mem_family`: all holomorphic maps near one of the family are in the
  family if the solutions of the equation of functions are.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The derivative of a linear function of the first component. -/
theorem fderiv_clm_fst {V W W' Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : V → W × W'} {x : V} (hφ : DifferentiableAt ℝ φ x)
    (l : W →L[ℝ] Y) (v : V) : fderiv ℝ (fun x => l (φ x).1) x v = l (fderiv ℝ φ x v).1 :=
  congrArg (fun L : V →L[ℝ] Y => L v)
    ((l.comp (.fst ℝ W W')).hasFDerivAt.comp x hφ.hasFDerivAt).fderiv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {L : Set X} {u : S → X} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}
  {F : S → (Fin n → ℂ) → X} {ρ : ℝ}

/-- The derivatives of a family of maps that are given by functions. -/
theorem IsAddition.mfderiv_function [CompactSpace S] {Y V : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → Y × C(S, Fin n → ℂ)} {x : V}
    (hF : IsAddition L u a b F ρ) (hφ : DifferentiableAt ℝ φ x) {p : S}
    (hx : (φ x).2 p ∈ ball 0 ρ) (v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun x => F p ((φ x).2 p)) x v =
      (fibreDeriv F p ((φ x).2 p) ((fderiv ℝ φ x v).2 p) : E) := by
  let e : Y × C(S, Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (ContinuousMap.evalCLM ℝ p).comp (.snd ℝ _ _)
  have h1 : HasFDerivAt (fun x => (φ x).2 p) (e.comp (fderiv ℝ φ x)) x :=
    e.hasFDerivAt.comp x hφ.hasFDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F p) ((φ x).2 p) :=
    ((hF.contMDiffAt hx).comp _ (f := fun z => (p, z))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  exact congrArg (fun L : V →L[ℝ] E => L v) (h2.hasMFDerivAt.comp x h1.hasMFDerivAt).mfderiv

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S] {P Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ}
  {T : X → Set E} {I : S → E →L[ℝ] E} {R : S → Set E} {J' : P × Y → S → EndoField E X}
  {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {l : (Fin m → ℝ) →L[ℝ] Y} {l' : Y →L[ℝ] (Fin m → ℝ)} {J₁ : P × (Fin m → ℝ) → S → EndoField E X}
  {j₁ : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
  (hF : IsAddition L u a b F ρ)
include hF

omit [FiniteDimensional ℝ E] in
/-- Functions that are real at the boundary give fields that are tangent there. -/
theorem IsAddition.mem_borderedFields {z : S → Fin n → ℂ}
    (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z) (hzρ : ∀ p, z p ∈ ball 0 ρ)
    (hT : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ ζ : Fin n → ℂ, (∀ k, (ζ k).im = 0) →
      fibreDeriv F p (z p) ζ ∈ T (F p (z p))) {ζ : S → Fin n → ℂ} (hζ : ζ ∈ realFunctions S n) :
    (fun p => fibreDeriv F p (z p) (ζ p)) ∈ borderedFields T fun p => F p (z p) :=
  ⟨fun p => hF.contMDiffAt_fibreDeriv_apply contMDiffAt_id (hz p) (hzρ p) (hζ.1 p),
    fun p hp => hT p hp _ (hζ.2 p hp)⟩

variable (h : IsTangentSummand u I R a b) (he : IsExtension J' j l l' J₁ j₁ τ)
include h he

/-- **The linearised equation of the maps is onto** if that of the functions is. -/
theorem IsAddition.isOntoAt {q : P × (Fin m → ℝ)} {z : S → Fin n → ℂ}
    (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z) (hzρ : ∀ p, z p ∈ ball 0 ρ)
    (hT : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ ζ : Fin n → ℂ, (∀ k, (ζ k).im = 0) →
      fibreDeriv F p (z p) ζ ∈ T (F p (z p)))
    (hv : ∀ c (ζ : S → Fin n → ℂ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ ζ →
      ∃ f, HasVariation j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ) q z c ζ f ∧
        ∀ p v, fibreDeriv F p (z p) (f p v) = mapVariation J₁ j₁ q (fun p => F p (z p)) c
          (fun p => fibreDeriv F p (z p) (ζ p)) p v)
    (hs : ∀ f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ), ContMDiff (𝓡∂ 2).tangent
      𝓘(ℝ, Fin n → ℂ) ∞ (fun v : TangentBundle (𝓡∂ 2) S => f v.1 v.2) →
      (∀ p v, f p (j₁ q p v) = -mapStructure J₁ a b F q (p, z p) (f p v)) →
        ∃ η, ∃ ζ ∈ realFunctions S n, HasVariation j₁ (mapStructure J₁ a b F)
          (mapForm J₁ j₁ a b F τ) q z (0, η) ζ fun p => f p) :
    IsOntoAt T J' j (q.1, l q.2) fun p => F p (z p) := by
  intro f hf hfj
  rw [← he.structure_eq, ← he.surface_eq] at hfj
  let A (p : S) : E →L[ℝ] (Fin n → ℂ) := liftAlong (a p) (fibreDeriv F p (z p))
  have hA (p : S) (e : E) : fibreDeriv F p (z p) (A p e) = e :=
    apply_liftAlong (hF.eq_zero _ _ (hzρ p)) e
  have hAs : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞ fun v : TangentBundle (𝓡∂ 2) S =>
      A v.1 (f v.1 v.2) := fun v => hF.contMDiffAt_liftAlong
    (p := fun v : TangentBundle (𝓡∂ 2) S => v.1) (z := fun v => z v.1) ((Bundle.contMDiff_proj _) v)
      ((hz.comp (Bundle.contMDiff_proj _)) v) (hzρ _) h (hf v)
  obtain ⟨η, ζ, hζ, h1⟩ := hs (fun p => (A p).comp (f p)) hAs fun p v => by
    have h2 : a p (b p (A p (f p v))) = A p (f p v) := proj_liftAlong (h.apply_apply p) _
    have h3 : mapStructure J₁ a b F q (p, z p) (A p (f p v)) =
        A p (structureAt (J₁ q p) (F p (z p)) (fibreDeriv F p (z p) (A p (f p v)))) +
          Complex.I • (A p (f p v) - a p (b p (A p (f p v)))) := rfl
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h3, h2, sub_self, smul_zero,
      add_zero, hA, hfj, map_neg]
  obtain ⟨f', hf', h2⟩ := hv (0, η) ζ hζ.1
  refine ⟨l η, _, hF.mem_borderedFields hz hzρ hT hζ, fun p v => ?_⟩
  have h4 : f' p v = A p (f p v) := (hf' p v).unique (h1 p v)
  refine (he.mapVariation_eq q _ (0, η) _ p v).symm.trans ((h2 p v).symm.trans ?_)
  rw [h4, hA]

variable [CompactSpace S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : P × V → (Fin m → ℝ) × C(S, Fin n → ℂ)} {x : P × V}
  {π : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ)}
  (hπ : ∀ x, (π x).1 = l' (l x.1) ∧ ∀ p, (π x).2 p = a p (b p (x.2 p)))
include hπ

/-- **The tangents of a family of maps** are given by those of the family of functions. -/
theorem IsAddition.existsUnique_tangent (hφ : DifferentiableAt ℝ φ x)
    (hφx : ∀ᶠ x in 𝓝 x, π (φ x) = φ x) (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ (φ x).2)
    (hzρ : ∀ p, (φ x).2 p ∈ ball 0 ρ) {ξ : S → E}
    (hξ : IsSmoothAlong (fun p => F p ((φ x).2 p)) ξ) {e : P} {c : Y}
    (hs : ∀ ζ : C(S, Fin n → ℂ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ ζ →
      (∀ p, a p (b p (ζ p)) = ζ p) → (∀ p, fibreDeriv F p ((φ x).2 p) (ζ p) = ξ p) →
        ∃! v, fderiv ℝ φ x (e, v) = (l' c, ζ)) :
    ∃! v, fderiv ℝ (fun x => l (φ x).1) x (e, v) = c ∧
      ∀ p, ξ p = mfderiv 𝓘(ℝ, P × V) 𝓘(ℝ, E) (fun x => F p ((φ x).2 p)) x (e, v) := by
  have hζ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p =>
      liftAlong (a p) (fibreDeriv F p ((φ x).2 p)) (ξ p) := fun p =>
    hF.contMDiffAt_liftAlong contMDiffAt_id (hz p) (hzρ p) h (hξ p)
  obtain ⟨v, hv, hv'⟩ := hs ⟨_, hζ.continuous⟩ hζ (fun p => proj_liftAlong (h.apply_apply p) _)
    fun p => apply_liftAlong (hF.eq_zero _ _ (hzρ p)) _
  have h1 := fderiv_clm_fst hφ l
  refine ⟨v, ⟨?_, fun p => ?_⟩, fun v' hv'' => hv' v' ?_⟩
  · rw [h1, hv, he.apply_apply]
  · rw [hF.mfderiv_function hφ (hzρ p), hv]
    exact (apply_liftAlong (hF.eq_zero _ _ (hzρ p)) _).symm
  · have h2 : π (fderiv ℝ φ x (e, v')) = fderiv ℝ φ x (e, v') :=
      congrArg (fun L : P × V →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ) => L (e, v'))
        ((π.hasFDerivAt.comp x hφ.hasFDerivAt).unique (hφ.hasFDerivAt.congr_of_eventuallyEq hφx))
    refine Prod.ext ?_ (ContinuousMap.ext fun p => ?_)
    · exact (congrArg Prod.fst h2).symm.trans ((hπ _).1.trans
        (congrArg l' ((h1 _).symm.trans hv''.1)))
    · refine sub_eq_zero.1 (eq_zero_of_apply (b := b p) (hF.eq_zero p _ (hzρ p)) ?_ ?_)
      · rw [map_sub, ← hF.mfderiv_function hφ (hzρ p), ← hv''.2 p, sub_eq_zero]
        exact (apply_liftAlong (hF.eq_zero _ _ (hzρ p)) _).symm
      · rw [map_sub, map_sub]
        exact congrArg₂ (· - ·) (((hπ _).2 p).symm.trans (congrArg (fun x => x.2 p) h2))
          (proj_liftAlong (h.apply_apply p) _)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- **All holomorphic maps near one** are in a family of maps if all solutions are in the family of
functions. -/
theorem IsAddition.exists_mem_family {r : ℝ}
    (hC : IsCurveFamily r j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ)) (hx : π (φ x) = φ x)
    (hxr : (x.1, (φ x).1) ∈ ball 0 r) (hxρ : ‖(φ x).2‖ < ρ)
    (hD : ∀ ε > 0, ∃ D ∈ 𝓝ˢ (range fun p => (p, F p ((φ x).2 p))), ∀ w,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w → MapsTo w ((𝓡∂ 2).boundary S) L → (∀ p, (p, w p) ∈ D) →
        ∃ z : C(S, Fin n → ℂ), ⇑z ∈ realFunctions S n ∧ ‖z - (φ x).2‖ < ε ∧
          ∀ p, a p (b p (z p)) = z p ∧ F p (z p) = w p) {O : Set (P × V)}
    (hO : ∀ᶠ s in 𝓝 (x.1, φ x), π s.2 = s.2 →
      IsFamilySolution j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ) s.1 s.2 →
        ∃ c, (s.1, c) ∈ O ∧ φ (s.1, c) = s.2) :
    ∃ D ∈ 𝓝ˢ (range fun p => (p, F p ((φ x).2 p))), ∀ᶠ q in 𝓝 (x.1, l (φ x).1),
      ∀ w, IsMapSolution L (J' q) (j q) w → (∀ p, (p, w p) ∈ D) →
        ∃ c, (q.1, c) ∈ O ∧ l (φ (q.1, c)).1 = q.2 ∧ (fun p => F p ((φ (q.1, c)).2 p)) = w := by
  obtain ⟨ε, hε, hO⟩ := Metric.eventually_nhds_iff_ball.1 hO
  obtain ⟨D, hD, hw⟩ := hD (min ε (ρ - ‖(φ x).2‖)) (lt_min hε (sub_pos.2 hxρ))
  have h1 : l' (l (φ x).1) = (φ x).1 := (hπ (φ x)).1.symm.trans (congrArg Prod.fst hx)
  have h2 : ContinuousAt (fun q : P × Y => (q.1, l' q.2)) (x.1, l (φ x).1) := by fun_prop
  refine ⟨D, hD, ?_⟩
  filter_upwards [h2.eventually_mem (h1.symm ▸ isOpen_ball.mem_nhds hxr),
    h2.eventually_mem (ball_mem_nhds (x.1, l' (l (φ x).1)) hε)] with q hqr hqε w hsol hwD
  obtain ⟨z, hz, hzε, hzw⟩ := hw w hsol.contMDiff hsol.mapsTo hwD
  have h3 : (fun p => F p (z p)) = w := funext fun p => (hzw p).2
  have h4 : (q.1, l (l' q.2)) = q := Prod.ext rfl (he.apply_apply _)
  have h5 : J₁ (q.1, l' q.2) = J' q := (he.structure_eq _).trans (congrArg J' h4)
  have h6 : j₁ (q.1, l' q.2) = j q := (he.surface_eq _).trans (congrArg j h4)
  have h7 : IsFamilySolution j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ) q.1
      (l' q.2, z) := by
    refine ⟨hz, hF.familyTerm_eq_zero h (hz.1.mdifferentiable (by simp)) (fun p => ?_)
      (hC.surface_surface _ hqr) (fun p => (hzw p).1) (he.eq_zero _ _) ?_⟩
    · have h8 := norm_le_norm_add_norm_sub' z (φ x).2
      refine mem_ball_zero_iff.2 ((z.norm_coe_le_norm p).trans_lt (h8.trans_lt ?_))
      linarith [hzε.trans_le (min_le_right _ _)]
    · rw [h5, h6, h3]
      exact fun p v => (hzw p).2 ▸ hsol.isHolomorphic p v
  have h8 : (q.1, (l' q.2, z)) ∈ ball (x.1, φ x) ε := by
    rw [h1] at hqε
    exact max_lt ((le_max_left _ _).trans_lt hqε) (max_lt ((le_max_right _ _).trans_lt hqε)
      ((dist_eq_norm _ _).trans_lt (hzε.trans_le (min_le_left _ _))))
  have h9 : π (l' q.2, z) = (l' q.2, z) :=
    Prod.ext ((hπ _).1.trans (congrArg l' (he.apply_apply _))) (ContinuousMap.ext fun p =>
      ((hπ _).2 p).trans (hzw p).1)
  obtain ⟨c, hc, hφc⟩ := hO _ h8 h9 h7
  exact ⟨c, hc, hφc ▸ he.apply_apply _, hφc ▸ h3⟩

end BareCurves
