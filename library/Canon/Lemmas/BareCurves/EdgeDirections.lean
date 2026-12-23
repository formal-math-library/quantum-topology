/-
The directions in which a curve leaves the threefold on which it has its boundary.
-/
import Canon.Lemmas.BareCurves.BoundaryCurves
import Canon.Lemmas.BareCurves.CurveValue

/-!
# Directions at the boundary

A curve is holomorphic at its boundary, which lies on a threefold.  So it leaves the threefold in
directions that are not tangent to it.  The threefold is one with a system of chains; then the
almost complex structure turns its tangent vectors into normal ones.

## Main results

* `BareCurves.exists_mfderiv_eq_velocity`, `BareCurves.exists_mfderiv_eq_boundary`: the velocity of
  a point on the threefold, and the tangents of the boundary of a surface, are tangent to it.
* `BareCurves.ChainSystem.eq_zero_of_eq`: the almost complex structure and the threefold.
* `BareCurves.ChainSystem.exists_edge`, `BareCurves.ChainSystem.ne_edge`: the directions of a curve
  at its boundary.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- A point that moves on the threefold has a velocity tangent to it. -/
theorem exists_mfderiv_eq_velocity {M : Type} [TopologicalSpace M] [ChartedSpace R3 M]
    {i : M → X} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {c : ℝ → X} {t : ℝ} (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c t)
    (h : ∀ᶠ s in 𝓝 t, c s ∈ range i) {m : M} (hm : i m = c t) :
    ∃ ζ : R3, (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m ζ) = velocity E c t := by
  classical
  let γ : ℝ → M := fun s => if h : c s ∈ range i then h.choose else m
  have h1 : i ∘ γ =ᶠ[𝓝 t] c := by
    filter_upwards [h] with s hs
    simp only [γ, Function.comp_apply, dif_pos hs]
    exact hs.choose_spec
  have hγ : γ t = m := hi.isEmbedding.injective (h1.self_of_nhds.trans hm.symm)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (i ∘ γ) t := hc.congr_of_eventuallyEq h1
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t :=
    (ContMDiffAt.iff_comp_isImmersionAt (hi.isImmersion.isImmersionAt (γ t))).2
      ⟨hi.isEmbedding.isInducing.continuousAt_iff.2 h2.continuousAt, h2⟩
  rw [← hγ]
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ), ?_⟩
  rw [velocity, ← h1.mfderiv_eq, mfderiv_comp t (hi.contMDiff.mdifferentiable (by simp) _)
    (h3.mdifferentiableAt (by simp))]
  rfl

/-- The boundary of a surface has tangents on the threefold. -/
theorem exists_mfderiv_eq_boundary {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {F : Set ℂ}
    {i : thickening F → X} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {f : S → X}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f)
    (hfb : MapsTo f ((𝓡∂ 2).boundary S) (range i)) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    {m : thickening F} (hm : i m = f p) :
    ∃ τ : R3, (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m τ) =
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 1 (1 : ℝ))) := by
  obtain ⟨n, γ, c, hγ, hc, -, -, hcd⟩ := exists_boundaryCurves hi hf hfb
  obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ.2 p hp
  obtain rfl := hi.isEmbedding.injective (hm.trans (hc j s).symm)
  have h1 := ((hγ.1 j).2 s).2.2.ne'
  refine ⟨(BorderedRiemannSurface.boundarySpeed (γ j) univ s)⁻¹ •
    deriv (fun s => (c j s : R3)) s, (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j s)) _ _).trans ?_⟩
  exact (congrArg (_ • ·) (hcd j s)).trans (inv_smul_smul₀ h1 _)

/-- The derivative of a motion. -/
theorem mfderiv_motion {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {w : ℝ → S → X}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ fun q : ℝ × S => w q.1 q.2) (t : ℝ) (p : S)
    (x : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (show E from mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) (fun q : ℝ × S => w q.1 q.2) (t, p) x) =
      x.1 • velocity E (fun t => w t p) t + (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (w t) p x.2) := by
  refine (mfderiv_prod_eq_add_apply (hw.mdifferentiable (by simp) (t, p))).trans
    (congrArg (· + _) ?_)
  have h := map_smul (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => w t p) t) x.1 (1 : ℝ)
  rwa [smul_eq_mul, mul_one] at h

variable {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X}

/-- The almost complex structure turns the tangent vectors of the threefold into normal ones. -/
theorem ChainSystem.eq_zero_of_eq (C : ChainSystem part J i)
    (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) (t : ℝ) (m : thickening F) {η τ : R3}
    (h : (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m η) =
      (show E from J t (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m τ))) : η = 0 ∧ τ = 0 := by
  have hm := (C.mem_piece_iff m m.2 _).2 rfl
  let e : C.piece (part m) → thickening F := fun m' => ⟨m', C.piece_le _ m'.2⟩
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ e := contMDiff_inclusion (C.piece_le _)
  have h1 := LinearMap.det_eq_zero_iff_ker_ne_bot.not.1 ((C.isCore t _).det_neg ⟨m, hm⟩).ne
  rw [not_not] at h1
  have h2 : Function.Surjective (show R3 →L[ℝ] R3 from mfderiv (𝓡 3) (𝓡 3) e ⟨m, hm⟩) := by
    have h3 := (Manifold.IsImmersion.of_opens (I := 𝓡 3) (n := ∞)
      (C.piece (part m))).injective_mfderiv (by simp) ⟨m, hm⟩
    rw [show (Subtype.val : C.piece (part m) → R3) = Subtype.val ∘ e from rfl,
      mfderiv_comp _ (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
        (he.mdifferentiable (by simp) _)] at h3
    exact LinearMap.injective_iff_surjective.1 (Function.Injective.of_comp h3)
  obtain ⟨η, rfl⟩ := h2 η
  have h3 : (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room)
      (fun m' : C.piece (part m) => C.room (i ⟨m', C.piece_le _ m'.2⟩)) ⟨m, hm⟩) η =
        normalMap C.room (J t) i m τ := by
    have h4 := mfderiv_comp (I' := 𝓡 3) (⟨m, hm⟩ : C.piece (part m))
      ((C.contMDiff_room.comp hi).mdifferentiable (by simp) _) (he.mdifferentiable (by simp) _)
    have h5 := mfderiv_comp (e ⟨m, hm⟩) (C.contMDiff_room.mdifferentiable (by simp) _)
      (hi.mdifferentiable (by simp) _)
    refine (congrArg (fun L : R3 →L[ℝ] Room => L η) (h4.trans (congrArg (fun L : R3 →L[ℝ] Room =>
      L.comp (show R3 →L[ℝ] R3 from mfderiv (𝓡 3) (𝓡 3) e ⟨m, hm⟩)) h5))).trans ?_
    exact congrArg (show E →L[ℝ] Room from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room (i m)) h
  have h4 := LinearMap.ker_eq_bot'.1 h1 (η, -τ) (by
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, h3, map_neg]
    exact (congrArg halves (add_neg_cancel _)).trans (map_zero _))
  rw [Prod.mk_eq_zero, neg_eq_zero] at h4
  exact ⟨(congrArg _ h4.1).trans (map_zero _), h4.2⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- The directions at the boundary of a surface that is, after a diffeomorphism of its domain,
holomorphic there. -/
theorem ChainSystem.exists_edge (C : ChainSystem part J i)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {t : ℝ} {v : BareMap (range i)}
    (hv : IsEdgeHolomorphic (J t) v.toFun) (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier)
    (hvd : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ Φ) p)) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) {m : thickening F} (hm : i m = v.toFun (Φ p)) :
    ∃ τ σ : R3, ∃ μ : ℝ, τ ≠ 0 ∧ μ ≠ 0 ∧
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ Φ) p (EuclideanSpace.single 1 (1 : ℝ))) =
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m τ) ∧
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ Φ) p (EuclideanSpace.single 0 (1 : ℝ))) =
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m σ) +
          μ • (show E from J t (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m τ)) := by
  have hΦ : Φ p ∈ (𝓡∂ 2).boundary v.carrier :=
    (Set.ext_iff.1 (Φ.isLocalDiffeomorph.preimage_boundary (by simp)) p).2 hp
  obtain ⟨τ, hτ⟩ := exists_mfderiv_eq_boundary hi (hv.1.comp Φ.contMDiff) (fun q hq =>
    v.mapsTo_boundary ((Set.ext_iff.1 (Φ.isLocalDiffeomorph.preimage_boundary (by simp)) q).2 hq))
      hp hm
  obtain ⟨σ, hσ⟩ := exists_mfderiv_eq_boundary hi hv.1 v.mapsTo_boundary hΦ hm
  let D := (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m)
  let Q : X → E →L[ℝ] E := fun x => J t x
  let A := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
    mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ p)
  let B := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v.toFun ∘ Φ) p)
  let e := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
  have hB : ∀ x, B x = (A x) 0 • Q (i m) (D σ) + (A x) 1 • D σ := fun x => by
    let V := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (Φ p))
    have h1 : B x = V (A x) := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L x)
      (mfderiv_comp p (hv.1.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) p))
    have h2 : V (e 0) = Q (i m) (D σ) := (hv.2 _ hΦ).trans (by
      rw [hm]
      exact congrArg (Q _) hσ.symm)
    have h3 : A x = (A x) 0 • e 0 + (A x) 1 • e 1 := by
      ext j
      fin_cases j <;> simp [e]
    exact h1.trans ((congrArg V h3).trans ((map_add V _ _).trans (congrArg₂ (· + ·)
      ((map_smul V _ _).trans (congrArg _ h2)) ((map_smul V _ _).trans (congrArg _ hσ.symm)))))
  have hA : Function.Injective A :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  have hτ0 : D τ ≠ 0 := fun h => by
    have h1 : e 1 = 0 := hvd p ((hτ.symm.trans h).trans (map_zero B).symm)
    simpa [e] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1
  have h1 : D (τ - (A (e 1)) 1 • σ) = Q (i m) (D ((A (e 1)) 0 • σ)) := by
    have h2 : D τ = _ := hτ.trans (hB (e 1))
    rw [map_sub, map_smul, h2, add_sub_cancel_right, map_smul, map_smul]
  obtain ⟨h2, h3⟩ := C.eq_zero_of_eq hi.contMDiff t m h1
  rw [sub_eq_zero] at h2
  have h4 : (A (e 1)) 1 ≠ 0 ∧ σ ≠ 0 := by
    rw [h2] at hτ0
    constructor
    · rintro h
      simp [h] at hτ0
    · rintro rfl
      simp at hτ0
  have h5 := (smul_eq_zero.1 h3).resolve_right h4.2
  have h6 : (A (e 0)) 0 ≠ 0 := fun h => by
    have h7 : A (e 0) = A (((A (e 0)) 1 * ((A (e 1)) 1)⁻¹) • e 1) := by
      rw [map_smul]
      ext j
      fin_cases j
      · simp [h, h5]
      · simp [h4.1]
    simpa [e] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) (hA h7)
  refine ⟨τ, (A (e 0)) 1 • σ, (A (e 0)) 0 * ((A (e 1)) 1)⁻¹, fun h => hτ0 (by rw [h, map_zero]),
    mul_ne_zero h6 (inv_ne_zero h4.1), hτ.symm, (hB (e 0)).trans ?_⟩
  have h7 : (A (e 0)) 0 • Q (i m) (D σ) =
      ((A (e 0)) 0 * ((A (e 1)) 1)⁻¹) • Q (i m) (D τ) := by
    rw [h2, map_smul, map_smul, smul_smul, inv_mul_cancel_right₀ h4.1]
  rw [add_comm]
  exact congrArg₂ (· + ·) (map_smul D _ _).symm h7

/-- A surface that is holomorphic at its boundary leaves the threefold there. -/
theorem ChainSystem.ne_edge (C : ChainSystem part J i)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {t : ℝ} {v : BareMap (range i)}
    (hv : IsEdgeHolomorphic (J t) v.toFun) (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier)
    {f : S → X} (hf : v.toFun ∘ Φ = f)
    (hfd : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p)) :
    ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = f p → ∀ η,
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m η) ≠
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ))) := by
  subst hf
  intro p hp m hm (η : R3) hη
  obtain ⟨τ, σ, μ, hτ, hμ, h1, h2⟩ := C.exists_edge hi hv Φ hfd hp hm
  let D := (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m)
  let Q := (show E →L[ℝ] E from J t (i m))
  have h3 : D η = D σ + μ • Q (D τ) := hη.trans h2
  exact smul_ne_zero hμ hτ (C.eq_zero_of_eq hi.contMDiff t m (η := η - σ) (τ := μ • τ) (by
    change D (η - σ) = Q (D (μ • τ))
    rw [map_sub, h3, add_sub_cancel_left, map_smul, map_smul])).2

end BareCurves
