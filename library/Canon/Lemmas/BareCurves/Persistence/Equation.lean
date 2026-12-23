/-
The equation of holomorphic curves near a given one, for functions.
-/
import Canon.Lemmas.BareCurves.CurveFamily
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Persistence.Addition
import Canon.Lemmas.BareCurves.Persistence.Pullback
import Canon.Lemmas.BareCurves.Persistence.TiltedStructure

/-!
# The equation of curves near a given one

Small functions `z` give maps near a holomorphic curve.  Such a map is holomorphic for a changed
complex structure of the surface when `z` solves a Cauchy-Riemann equation with parameters.

## Main definitions

* `BareCurves.familySurface`, `BareCurves.familyStructure`, `BareCurves.familyForm`: the terms of
  this equation.  They are for lemmas only.

## Main result

* `BareCurves.IsAddition.isCurveFamily`: they are a smooth family of equations.
-/

open Filter Metric Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ} {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P} {i : M → X} {u : S → X}
  {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {ρ : ℝ}
  {m : ℕ} {μ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

section Fields

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {q₀ : N} {e : N → P}
  {g : N → X} {w w' : N → E}

/-- A smooth family of structures carries smooth families of vectors to smooth families. -/
theorem contMDiffAt_family_apply {O : Set P} (hJ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (O ×ˢ univ)) (hO : O ∈ 𝓝 (e q₀)) (he : ContMDiffAt K 𝓘(ℝ, P) ∞ e q₀)
    (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, structureAt (J' (e q)) (g q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ := by
  have h1 := (hJ.contMDiffAt (x := (e q₀, g q₀)) (prod_mem_nhds hO univ_mem)).comp q₀
    (he.prodMk (contMDiffAt_field_iff.1 hw).1)
  exact ContMDiffAt.clm_bundle_apply (E₁ := TangentSpace 𝓘(ℝ, E) (M := X))
    (E₂ := TangentSpace 𝓘(ℝ, E) (M := X)) (b := g) h1 hw

/-- Sums of smooth families of vectors are smooth. -/
theorem contMDiffAt_field_add
    (h : ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀)
    (h' : ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨g q, w' q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, w q + w' q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ :=
  contMDiffAt_field_iff.2 ⟨(contMDiffAt_field_iff.1 h).1,
    ((contMDiffAt_field_iff.1 h).2.add (contMDiffAt_field_iff.1 h').2).congr_of_eventuallyEq
      (.of_forall fun _ => map_add _ _ _)⟩

end Fields

/-- The complex structures of the surface. -/
def familySurface (P : Type)
    (μ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : P × (Fin m → ℝ)) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  tilted (∑ k, q.2 k • μ k p)

/-- The complex structures of `ℂ ^ n` for the maps `F · (z ·)`. -/
def familyStructure (J' : P → EndoField E X) (e₀ : P) (a : S → E →L[ℝ] (Fin n → ℂ))
    (b : S → (Fin n → ℂ) →L[ℝ] E) (F : S → (Fin n → ℂ) → X) (q : P × (Fin m → ℝ))
    (x : S × (Fin n → ℂ)) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  pullbackStructure (a x.1) (b x.1) (fibreDeriv F x.1 x.2)
    (structureAt (J' (e₀ + q.1)) (F x.1 x.2))

/-- The terms of order zero for the maps `F · (z ·)`. -/
def familyForm (J' : P → EndoField E X) (e₀ : P) (a : S → E →L[ℝ] (Fin n → ℂ))
    (b : S → (Fin n → ℂ) →L[ℝ] E) (F : S → (Fin n → ℂ) → X)
    (μ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (τ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) (q : P × (Fin m → ℝ))
    (x : TangentBundle (𝓡∂ 2) S × (Fin n → ℂ)) : Fin n → ℂ :=
  pullbackForm (a x.1.1) (b x.1.1) (fibreDeriv F x.1.1 x.2)
    (structureAt (J' (e₀ + q.1)) (F x.1.1 x.2)) (familySurface P μ q x.1.1)
    (curveDeriv (fun p => F p x.2) x.1.1) (∑ k, q.2 k • τ k x.1.1) x.1.2

section Addition

variable {L : Set X} (hF : IsAddition L u a b F ρ)
include hF

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The maps are smooth for small functions. -/
theorem IsAddition.contMDiffAt {p : S} {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) ρ) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => F q.1 q.2) (p, z) :=
  hF.contMDiffOn.contMDiffAt (prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hz))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The maps do not depend on the complementary part of the functions. -/
theorem IsAddition.fibreDeriv_proj (hb : ∀ p e, b p (a p e) = e) {p : S} {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) ρ) (c : Fin n → ℂ) :
    fibreDeriv F p z (a p (b p c)) = (fibreDeriv F p z c : E) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F p) z :=
    ((hF.contMDiffAt hz).comp z (f := fun z => (p, z))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  set d := c - a p (b p c) with hd
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) (fun t : ℝ => z + t • d) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight d) :=
    (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const d).const_add z).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F p) (z + (0 : ℝ) • d)
      (fibreDeriv F p z : (Fin n → ℂ) →L[ℝ] E) := by
    rw [zero_smul, add_zero]
    exact h1.hasMFDerivAt
  have h4 : F p ∘ (fun t : ℝ => z + t • d) = fun _ => F p z := by
    funext t
    rw [Function.comp_apply, ← hF.apply_proj, ← hF.apply_proj p z]
    simp [hd, hb]
  have h5 := h3.comp (0 : ℝ) h2
  rw [h4] at h5
  have h6 : (fibreDeriv F p z d : E) = 0 := by
    have h7 : (fibreDeriv F p z ((1 : ℝ) • d) : E) = 0 :=
      congrArg (fun L : ℝ →L[ℝ] E => L 1) (h5.mfderiv.symm.trans mfderiv_const)
    rwa [one_smul] at h7
  rw [hd, map_sub, sub_eq_zero] at h6
  exact h6.symm

/-- **The equations of curves near a given one** are a smooth family of equations for functions.
The parameters are those of the almost complex structures and the coefficients of the changes `μ` of
the complex structure of the surface and of the terms `τ` in the complement of the summand. -/
theorem IsAddition.isCurveFamily [FiniteDimensional ℝ E] [BorderedRiemannSurface S]
    (hJ : IsSmoothFamily J' e₀) (h : IsSummand (J' e₀) i u (fun _ => .id ℝ E) a b)
    (hu : IsBorderedCurve (J' e₀) i u)
    (hμ : ∀ k, ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, μ k v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S))
    (hμ' : ∀ k p v, μ k p (turn v) = -turn (μ k p v)) (hτ : ∀ k, τ k ∈ antilinearForms S n) :
    ∃ r > 0, r ≤ ρ ∧ IsCurveFamily r (familySurface P μ) (familyStructure J' e₀ a b F)
      (familyForm J' e₀ a b F μ τ) := by
  obtain ⟨O, hO, hO1, hO2⟩ := hJ
  obtain ⟨r', hr', hrO⟩ := Metric.nhds_basis_ball.mem_iff.1 hO
  have hba (p : S) (e : E) : b p (a p e) = e := (h.apply_apply p e).1
  have haI (p : S) (e : E) : a p (structureAt (J' e₀) (u p) e) = Complex.I • a p e :=
    (h.apply_apply p e).2.2
  have hbI (p : S) (z : Fin n → ℂ) : b p (Complex.I • z) = structureAt (J' e₀) (u p) (b p z) :=
    (h.proj_apply p z).2
  have hanti (q : P × (Fin m → ℝ)) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      (∑ k, q.2 k • μ k p) (turn v) = -turn ((∑ k, q.2 k • μ k p) v) := by
    simp [hμ', map_sum]
  have hr {q : P × (Fin m → ℝ)} (hq : q ∈ ball (0 : P × (Fin m → ℝ)) (min r' ρ)) :
      O ∈ 𝓝 (e₀ + q.1) := by
    refine mem_nhds_iff.2 ⟨ball e₀ r', hrO, isOpen_ball, ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (norm_fst_le q).trans_lt ((mem_ball_zero_iff.1 hq).trans_le (min_le_left _ _))
  have hz {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) (min r' ρ)) : z ∈ ball (0 : Fin n → ℂ) ρ :=
    ball_subset_ball (min_le_right _ _) hz
  have hA {q : P × (Fin m → ℝ)} (hq : q ∈ ball (0 : P × (Fin m → ℝ)) (min r' ρ)) (x : X) (e : E) :
      structureAt (J' (e₀ + q.1)) x (structureAt (J' (e₀ + q.1)) x e) = -e :=
    congrArg (fun L : E →L[ℝ] E => L e) ((hO1 _ (mem_of_mem_nhds (hr hq))).comp_self x)
  refine ⟨min r' ρ, lt_min hr' hF.pos, min_le_right _ _, lt_min hr' hF.pos, ?_, ?_, ?_,
    fun q _ p v => tilted_tilted (hanti q p) v, fun q hq p z hz' w => ?_, fun q hq p z hz' => ?_,
    fun p => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, P × (Fin m → ℝ)).prod (𝓡∂ 2).tangent)
        (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) ∞
        fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S => (x.1.2, x.2) :=
      (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ((contMDiff_tilted hμ hμ').comp h1).contMDiffOn
  · rintro ⟨q, p, z⟩ ⟨hq, -, hz'⟩
    have hFs := hF.contMDiffAt (p := p) (hz hz')
    have h1 := contMDiffAt_snd (I := 𝓘(ℝ, P × (Fin m → ℝ))) (J := (𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ))
      (n := ∞) (p := (q, (p, z)))
    have h2 : ContMDiffAt (𝓘(ℝ, P × (Fin m → ℝ)).prod ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ))) 𝓘(ℝ, P) ∞
        (fun x : (P × (Fin m → ℝ)) × S × (Fin n → ℂ) => e₀ + x.1.1) (q, (p, z)) :=
      contMDiffAt_const.add (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_fst)
    have h3 (c : Fin n → ℂ) := (contMDiffAt_fibreDeriv hFs c).comp (q, (p, z)) h1
    have h4 (c : Fin n → ℂ) : ContMDiffAt (𝓘(ℝ, P × (Fin m → ℝ)).prod ((𝓡∂ 2).prod
        𝓘(ℝ, Fin n → ℂ))) 𝓘(ℝ, Fin n → ℂ) ∞ (fun x : (P × (Fin m → ℝ)) × S × (Fin n → ℂ) =>
          (ContinuousLinearMap.id ℝ (Fin n → ℂ) - (a x.2.1).comp (b x.2.1)) c) (q, (p, z)) := by
      refine contMDiffAt_const.sub ?_
      exact ((h.contMDiff_comp.comp (contMDiff_fst.comp contMDiff_snd)).clm_apply contMDiff_const) _
    refine (contMDiffAt_clm fun c => contMDiffAt_of_field_apply
      (g := fun x : (P × (Fin m → ℝ)) × S × (Fin n → ℂ) => F x.2.1 x.2.2)
      (M := fun x => fibreDeriv F x.2.1 x.2.2)
      (π := fun x => .id ℝ (Fin n → ℂ) - (a x.2.1).comp (b x.2.1)) h3 h4 (fun v hv hv' => ?_) ?_
      ?_).contMDiffWithinAt
    · exact eq_zero_of_apply (hF.eq_zero p z (hz hz')) hv (sub_eq_zero.1 hv').symm
    · refine (contMDiffAt_family_apply (q₀ := (q, (p, z))) (e := fun x => e₀ + x.1.1) hO2 (hr hq) h2
        (h3 c)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show (q, (p, z)) ∈ _ from hz')] with x hx
      exact congrArg (fun v : E => (⟨F x.2.1 x.2.2, v⟩ : TangentBundle 𝓘(ℝ, E) X))
        (apply_pullbackStructure (haI _) (hbI _) (hF.fibreDeriv_proj hba (hz hx))
          (hF.eq_zero _ _ (hz hx)) c)
    · refine ((contDiff_const_smul Complex.I).contMDiff.contMDiffAt.comp _
        (h4 c)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      exact sub_pullbackStructure (hba _) (haI _) (hbI _) c
  · rintro ⟨q, w, z⟩ ⟨hq, -, hz'⟩
    have hFs := hF.contMDiffAt (p := w.1) (hz hz')
    let K := 𝓘(ℝ, P × (Fin m → ℝ)).prod ((𝓡∂ 2).tangent.prod 𝓘(ℝ, Fin n → ℂ))
    have hpz : ContMDiffAt K ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) ∞
        (fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) => (x.2.1.1, x.2.2))
        (q, (w, z)) :=
      (((Bundle.contMDiff_proj _).comp (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)) _
    have h2 : ContMDiffAt K 𝓘(ℝ, P) ∞
        (fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) => e₀ + x.1.1)
        (q, (w, z)) :=
      contMDiffAt_const.add (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_fst)
    have h3 (c : Fin n → ℂ) := (contMDiffAt_fibreDeriv hFs c).comp (q, (w, z)) hpz
    have hab := h.contMDiff_comp.contMDiffAt.comp (q, (w, z)) (contMDiffAt_fst.comp (q, (w, z)) hpz)
    have h4 {ζ : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → Fin n → ℂ}
        (hζ : ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞ ζ (q, (w, z))) :
        ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞
          (fun x => (ContinuousLinearMap.id ℝ (Fin n → ℂ) - (a x.2.1.1).comp (b x.2.1.1)) (ζ x))
          (q, (w, z)) := hζ.sub (hab.clm_apply hζ)
    have hv : ContMDiffAt K (𝓡∂ 2).tangent ∞
        (fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) =>
          (⟨x.2.1.1, x.2.1.2⟩ : TangentBundle (𝓡∂ 2) S)) (q, (w, z)) :=
      (contMDiff_fst.comp contMDiff_snd) _
    have hy : ContMDiffAt K 𝓘(ℝ, Fin m → ℝ) ∞
        (fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) => x.1.2) (q, (w, z)) :=
      (contDiff_snd.contMDiff.comp contMDiff_fst) _
    have hj : ContMDiffAt K (𝓡∂ 2).tangent ∞
        (fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) =>
          (⟨x.2.1.1, familySurface P μ x.1 x.2.1.1 x.2.1.2⟩ : TangentBundle (𝓡∂ 2) S))
        (q, (w, z)) :=
      (contMDiff_tilted hμ hμ').contMDiffAt.comp _ (hy.prodMk hv)
    have h5 {ξ : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) →
          EuclideanSpace ℝ (Fin 2)} (hξ : ContMDiffAt K (𝓡∂ 2).tangent ∞
            (fun x => (⟨x.2.1.1, ξ x⟩ : TangentBundle (𝓡∂ 2) S)) (q, (w, z))) :
        ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun x => (⟨F x.2.1.1 x.2.2,
          (curveDeriv (fun p => F p x.2.2) x.2.1.1 (ξ x) : E)⟩ : TangentBundle 𝓘(ℝ, E) X))
          (q, (w, z)) :=
      (contMDiffAt_familyDeriv (K' := 𝓘(ℝ, Fin n → ℂ)) (f := fun z p => F p z)
        (v := (z, ⟨w.1, ξ (q, (w, z))⟩)) (hFs.comp (z, w.1)
          (contMDiffAt_snd.prodMk contMDiffAt_fst))).comp (q, (w, z))
            ((contMDiffAt_snd.comp (q, (w, z)) hpz).prodMk hξ)
    have h6 {ξ : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) →
          EuclideanSpace ℝ (Fin 2)} (hξ : ContMDiffAt K (𝓡∂ 2).tangent ∞
            (fun x => (⟨x.2.1.1, ξ x⟩ : TangentBundle (𝓡∂ 2) S)) (q, (w, z))) :
        ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞ (fun x => (∑ k, x.1.2 k • τ k x.2.1.1) (ξ x))
          (q, (w, z)) := by
      refine (contMDiffAt_finsetSum (t := Finset.univ) fun k _ => (contMDiffAt_pi_space.1 hy k).smul
        (((hτ k).1.contMDiffAt (x := ⟨w.1, ξ (q, (w, z))⟩)).comp (q, (w, z))
          hξ)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      simp
    refine (contMDiffAt_of_field_apply
      (g := fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) => F x.2.1.1 x.2.2)
      (M := fun x => fibreDeriv F x.2.1.1 x.2.2)
      (π := fun x => .id ℝ (Fin n → ℂ) - (a x.2.1.1).comp (b x.2.1.1)) h3
      (fun c => h4 contMDiffAt_const) (fun v hv hv' => ?_) ?_ ?_).contMDiffWithinAt
    · exact eq_zero_of_apply (hF.eq_zero w.1 z (hz hz')) hv (sub_eq_zero.1 hv').symm
    · refine (contMDiffAt_field_add (h5 hv) (contMDiffAt_family_apply (q₀ := (q, (w, z)))
        (e := fun x => e₀ + x.1.1) hO2 (hr hq) h2 (h5 hj))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show (q, (w, z)) ∈ _ from hz')] with x hx
      exact congrArg (fun v : E => (⟨F x.2.1.1 x.2.2, v⟩ : TangentBundle 𝓘(ℝ, E) X))
        (apply_pullbackForm (hF.fibreDeriv_proj hba (hz hx)) (hF.eq_zero _ _ (hz hx)) x.2.1.2)
    · refine (h4 ((h6 hv).add ((contDiff_const_smul Complex.I).contMDiff.contMDiffAt.comp _
        (h6 hj)))).congr_of_eventuallyEq (.of_forall fun x => ?_)
      exact sub_pullbackForm (hba _) _
  · exact pullbackStructure_pullbackStructure (hba p) (haI p) (hbI p)
      (hF.fibreDeriv_proj hba (hz hz')) (hF.eq_zero p z (hz hz')) (hA hq _) w
  · exact ⟨⟨fun v w => map_add (pullbackForm _ _ _ _ _ _ _) v w,
      fun c v => map_smul (pullbackForm _ _ _ _ _ _ _) c v⟩, fun v =>
      pullbackForm_apply (hba p) (haI p) (hbI p) (hF.fibreDeriv_proj hba (hz hz'))
        (hF.eq_zero p z (hz hz')) (hA hq _) (tilted_tilted (hanti q p)) v⟩
  · have h1 : fibreDeriv F p 0 = b p := (hF.hasMFDerivAt p).mfderiv
    have h2 : familySurface P μ (0 : P × (Fin m → ℝ)) p = turn :=
      (congrArg tilted (Finset.sum_eq_zero fun k _ => zero_smul ℝ (μ k p))).trans tilted_zero
    have h3 : liftAlong (a p) (b p) = a p := by
      have h4 : (b p).comp (a p) = .id ℝ E := ContinuousLinearMap.ext (hba p)
      rw [liftAlong, h4, ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id]
    have h4 : structureAt (J' (e₀ + (0 : P × (Fin m → ℝ)).1)) (F p 0) =
        structureAt (J' e₀) (u p) := by
      rw [hF.apply_zero, Prod.fst_zero, add_zero]
    refine ⟨h2, fun w => ?_, fun v => ?_⟩
    · have h5 : familyStructure J' e₀ a b F (0 : P × (Fin m → ℝ)) (p, 0) w =
          a p (structureAt (J' e₀) (u p) (b p w)) + Complex.I • (w - a p (b p w)) := by
        rw [familyStructure, pullbackStructure, h1, h3, h4]
        rfl
      rw [h5, haI]
      module
    · have h5 : curveDeriv (E := E) (fun p => F p 0) p = curveDeriv u p :=
        congrArg (fun f => curveDeriv (E := E) f p) (funext hF.apply_zero)
      have h6 : ∑ k, (0 : P × (Fin m → ℝ)).2 k • τ k p = 0 :=
        Finset.sum_eq_zero fun k _ => zero_smul ℝ (τ k p)
      have h7 (v : EuclideanSpace ℝ (Fin 2)) :
          structureAt (J' e₀) (u p) (structureAt (J' e₀) (u p) (curveDeriv u p v)) =
            -curveDeriv (E := E) u p v :=
        congrArg (fun L : E →L[ℝ] E => L _) (hu.isAlmostComplexStructure.comp_self (u p))
      have h8 (v : EuclideanSpace ℝ (Fin 2)) :
          familyForm J' e₀ a b F μ τ (0 : P × (Fin m → ℝ)) (⟨p, v⟩, 0) = 0 := by
        rw [familyForm, pullbackForm, h1, h3, h4, h2, h5, h6]
        simp [hu.isHolomorphic, h7]
      exact h8 v

end Addition

end BareCurves
