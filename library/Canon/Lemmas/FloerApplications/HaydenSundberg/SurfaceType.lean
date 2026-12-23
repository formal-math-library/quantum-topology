/-
The type of the surface in the ball of a connected cobordism to the empty link.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.Knot.Cobordism.ChartOrientation
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Manifold.Orientation.Transverse

/-!
# The type of a connected surface of a cobordism to the empty link

A surface covered by positive parametrizations is oriented by the sign of the pair of forms on
its tangent planes.  So the surface of a cobordism from a knot to the empty link is a bordism from
the empty manifold to the circle, and if it is connected it gives a surface in the ball of some
genus.

## Main results

* `FarFloer.HaydenSundberg.isOrientableB_of_isPositiveChart`;
* `FarFloer.HaydenSundberg.exists_isProperBallSurface_of_connectedSpace`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Knot Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

section Orientable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
  {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {F : Set E}
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

omit [FiniteDimensional ℝ E] in
/-- The pair of forms on the images of two vectors of the plane is its value on the images of the
axes times their determinant. -/
theorem wedge_map_map (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (L : ℝ × ℝ →L[ℝ] E) (p q : ℝ × ℝ) :
    wedge ab (L p) (L q) = (p.1 * q.2 - p.2 * q.1) * wedge ab (L (1, 0)) (L (0, 1)) := by
  have e : ∀ r : ℝ × ℝ, L r = r.1 • L (1, 0) + r.2 • L (0, 1) := fun r => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (Prod.ext (by simp) (by simp))
  rw [e p, e q]
  simp only [wedge, map_add, map_smul, smul_eq_mul]
  ring

/-- **A surface covered by positive parametrizations is orientable**: the pair of forms orients
its tangent planes. -/
theorem isOrientableB_of_isPositiveChart (hFS : F ⊆ S)
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (Subtype.val : F → E))
    (hinj : ∀ x : F, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x))
    (hcov : ∀ x : F, ∃ V χ, IsPositiveChart S c V χ ∧ (x : E) ∈ χ '' V) :
    Manifold.IsOrientableB (𝓡∂ 2) F := by
  classical
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let σ : Fin 2 → Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := finCongr h2.symm
  let dι : ∀ x : F, EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E := fun x => ContinuousLinearMap.toLinearMap
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)
  let θ : ∀ _ : F, EuclideanSpace ℝ (Fin 2) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ :=
    fun x => (((Pi.basisFun ℝ (Fin 2)).det.compLinearMap
      ((LinearMap.pi ![(c x.1).1.toLinearMap, (c x.1).2.toLinearMap]).comp (dι x))).domDomCongr
        (finCongr h2.symm))
  have hθ : ∀ x v, θ x v = wedge (c x.1) (dι x (v (σ 0))) (dι x (v (σ 1))) := fun x v => by
    show (Pi.basisFun ℝ (Fin 2)).det _ = _
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, σ, wedge, dι]
  -- in a parametrization the form is a positive multiple of the Jacobian of the coordinate
  have hlocal : ∀ (g : F → ℂ) (V : Set (ℝ × ℝ)) (χ : ℝ × ℝ → E) (y : F),
      IsPositiveChart S c V χ → MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g y →
      Complex.equivRealProdCLM (g y) ∈ V →
      (∀ᶠ z : F in 𝓝 y, (z.1 : E) = χ (Complex.equivRealProdCLM (g z))) →
      ∃ P : ℝ, 0 < P ∧ ∀ u w : EuclideanSpace ℝ (Fin 2),
        wedge (c y.1) (dι y u) (dι y w) =
          ((((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) u).re *
              ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) w).im) -
            (((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) u).im *
              ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) w).re)) * P := by
    intro g V χ y hχ hg hV hev
    refine ⟨_, hχ.2.2.2.2 _ hV, fun u w => ?_⟩
    have hu := mfderiv_val_eq_of_coordinate hg (hχ.differentiableAt hV) hev u
    have hw := mfderiv_val_eq_of_coordinate hg (hχ.differentiableAt hV) hev w
    refine (congrArg₂ (wedge (c y.1)) hu hw).trans ?_
    rw [wedge_map_map, hev.self_of_nhds]
    rfl
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    finBasis ℝ _
  have hne : ∀ x : F, θ x ≠ 0 := by
    intro x h0
    obtain ⟨V, χ, hχ, hx⟩ := hcov x
    obtain ⟨g, hg⟩ := hχ.exists_coordinate hFS hι hx
    obtain ⟨hgs, hgV, -⟩ := hg.self_of_nhds
    have hev : ∀ᶠ z : F in 𝓝 x, (z.1 : E) = χ (Complex.equivRealProdCLM (g z)) :=
      hg.mono fun z hz => hz.2.2
    have hgd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g x := hgs.mdifferentiableAt (by simp)
    obtain ⟨P, hP, hval⟩ := hlocal g V χ x hχ hgd hgV hev
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ := ContinuousLinearMap.toLinearMap
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
    have hA : Function.Injective A := fun u w huw => hinj x (by
      have hu := mfderiv_val_eq_of_coordinate hgd (hχ.differentiableAt hgV) hev u
      have hw := mfderiv_val_eq_of_coordinate hgd (hχ.differentiableAt hgV) hev w
      exact hu.trans ((congrArg (fun z => fderiv ℝ χ (Complex.equivRealProdCLM (g x))
        (Complex.equivRealProdCLM z)) huw).trans hw.symm))
    let B := A.linearEquivOfInjective hA (by rw [h2, Complex.finrank_real_complex])
    have h1 := congrArg (fun φ : EuclideanSpace ℝ (Fin 2)
        [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ =>
      φ fun i => B.symm (if i = σ 0 then 1 else Complex.I)) h0
    simp only [hθ, hval] at h1
    have hB : ∀ z, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (B.symm z) =
        z := fun z => B.apply_symm_apply z
    have hσ : σ 1 ≠ σ 0 := fun h => absurd ((finCongr h2.symm).injective h) (by decide)
    simp [hB, hσ, hP.ne'] at h1
  let θ' : ∀ x : F, TangentSpace (𝓡∂ 2) x [⋀^Fin
    (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ := θ
  have hne' : ∀ x, θ' x ≠ 0 := hne
  refine ⟨{ toFun := fun x => rayOfNeZero ℝ (θ' x) (hne' x), locally_const := fun x₀ => ?_ }⟩
  obtain ⟨V, χ, hχ, hx⟩ := hcov x₀
  obtain ⟨g, hg⟩ := hχ.exists_coordinate hFS hι hx
  set L : F → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := inTangentCoordinates (𝓡∂ 2) 𝓘(ℝ, ℂ) id g
    (fun x => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x) x₀ with hL
  have hLc : ContinuousAt L x₀ :=
    ((hg.self_of_nhds.1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).mfderiv_const (m := 0)
      le_rfl).continuousAt
  have hLeq : ∀ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source, ∀ v : EuclideanSpace ℝ (Fin 2),
      L x v = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x (tangentCoordChange (𝓡∂ 2) x₀ x x v) := by
    intro x hx v
    rw [hL, inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℂ)) id g
      (fun x => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x) (x₀ := x₀) (x := x) hx (Set.mem_univ _),
      tangentBundleCore_coordChange_model_space]
    rfl
  set D : F → ℝ := fun x =>
    (L x (e (σ 0))).re * (L x (e (σ 1))).im - (L x (e (σ 0))).im * (L x (e (σ 1))).re with hD
  have hDc : ContinuousAt D x₀ := by
    have h : ∀ i, ContinuousAt (fun x => L x (e i)) x₀ := fun i =>
      hLc.clm_apply continuousAt_const
    exact ((Complex.continuous_re.continuousAt.comp (h _)).mul
      (Complex.continuous_im.continuousAt.comp (h _))).sub
        ((Complex.continuous_im.continuousAt.comp (h _)).mul
          (Complex.continuous_re.continuousAt.comp (h _)))
  have hfactor : ∀ᶠ y in 𝓝 x₀, ∀ hy : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source,
      ∃ P : ℝ, 0 < P ∧ θ y (fun i => tangentCoordChange (𝓡∂ 2) x₀ y y (e i)) = D y * P := by
    filter_upwards [hg, hg.eventually_nhds] with y hy hy' hys
    obtain ⟨P, hP, hval⟩ := hlocal g V χ y hχ (hy.1.mdifferentiableAt (by simp)) hy.2.1
      (hy'.mono fun z hz => hz.2.2)
    refine ⟨P, hP, ?_⟩
    rw [hD]
    simp only [hθ, hval, hLeq y hys]
  obtain ⟨P₀, hP₀, h₀⟩ := hfactor.self_of_nhds (mem_chart_source _ x₀)
  have hid : θ x₀ (fun i => tangentCoordChange (𝓡∂ 2) x₀ x₀ x₀ (e i)) = θ x₀ e :=
    congrArg (θ x₀) (funext fun i =>
      tangentCoordChange_self (I := 𝓡∂ 2) (mem_extChartAt_source x₀))
  rw [hid] at h₀
  have hne₀ : θ x₀ e ≠ 0 := Manifold.alternatingMap_apply_basis_ne_zero e (hne x₀)
  have hD₀ : D x₀ ≠ 0 := fun h => hne₀ (by rw [h₀, h, zero_mul])
  have hpos : ∀ᶠ y in 𝓝 x₀, 0 < D y * D x₀ :=
    (hDc.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.2 hD₀))
  filter_upwards [hpos, hfactor, (chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds
    (mem_chart_source _ x₀)] with y hy hf hys
  obtain ⟨P, hP, hfy⟩ := hf hys
  refine ⟨tangentCoordChangeEquiv hys, fun v => rfl, ?_⟩
  rw [_root_.Orientation.map_apply]
  refine Manifold.rayOfNeZero_eq_of_mul_pos e _ _ ?_
  show 0 < θ y (fun i => tangentCoordChange (𝓡∂ 2) x₀ y y (e i)) * θ x₀ e
  rw [hfy, h₀, show D y * P * (D x₀ * P₀) = D y * D x₀ * (P * P₀) by ring]
  exact mul_pos hy (mul_pos hP hP₀)

end Orientable

/-- **A connected cobordism from a knot to the empty link gives a surface in the ball.** -/
theorem exists_isProperBallSurface_of_connectedSpace
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    (C : LinkCobordism L E) [ConnectedSpace C.surface] :
    ∃ g, IsProperBallSurface L.toSphere C.ballSurface g := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := C.exists_chartedSpace
  let _ := cs
  have _ := hm
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact'
  have hι := hsd.contMDiff
  obtain ⟨o⟩ := isOrientableB_of_isPositiveChart (F := C.surface) inter_subset_left hι hinj
    fun x => by
      obtain ⟨V, χ, h1, h2⟩ := C.exists_chart' x.1 x.2.1
      exact ⟨V, χ, h1, h2⟩
  obtain ⟨ε, hε, -, hb₀, hb₁⟩ := C.exists_end_bands
  obtain ⟨c₀, hc₀, hc₀i, -, -, hc₀e⟩ := exists_cylinderEndCollar hsd (one_mul (1 : ℝ)) hε hb₀
  have htop : ∀ x : C.surface, x.1.2 ≠ 1 := fun x hx => by
    have h := ((hb₁ x.1 (by rw [hx]; simpa using hε)).1 x.2).1
    simp [Link.carrier] at h
  -- one of the two orientations is reversed by the collar
  have hloc : ∀ p ∈ (univ : Set (EuclideanHalfSpace 1 × Circle)),
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₀ p := fun p _ => hc₀ p
  obtain ⟨o', hrev⟩ : ∃ o' : Manifold.Orientation (𝓡∂ 2) C.surface,
      (BordismB.halfLine.prod BordismB.circle.orientation).Reverses o' c₀ := by
    rcases Manifold.Orientation.preservesAt_or_neg
      (BordismB.halfLine.prod BordismB.circle.orientation) o
      (((hc₀ (Manifold.halfLineMk 0, (1 : Circle))).mfderivToContinuousLinearEquiv
        (by simp)).bijective) with h | h
    · refine ⟨-o, Manifold.Orientation.reverses_neg_iff.2 fun p => ?_⟩
      exact h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ hloc (mem_univ _) (mem_univ p)
    · exact ⟨o, fun p => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ hloc (mem_univ _) (mem_univ p)⟩
  let W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle :=
    { carrier := C.surface
      orientation := o'
      inCollar := fun p => isEmptyElim p.2
      outCollar := c₀
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      preserves_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := hc₀
      injective_outCollar := hc₀i
      reverses_outCollar := hrev
      disjoint_range := Set.disjoint_left.2 fun x h => by
        obtain ⟨p, -⟩ := h
        exact isEmptyElim p.2
      boundary_eq := by
        refine hbd.trans ?_
        refine Eq.trans ?_ (congrArg (_ ∪ ·) hc₀e).symm
        ext x
        simp only [mem_preimage, mem_ofPred_eq, htop x, or_false, mem_union, mem_image]
        exact ⟨Or.inr, fun h => h.elim (fun ⟨p, _⟩ => isEmptyElim p.2) id⟩ }
  obtain ⟨g, hg, -, -⟩ := W.exists_isOfType_of_homeomorph (Homeomorph.refl C.surface)
  exact ⟨g, C.isProperBallSurface_ballSurface hg⟩

end FarFloer.HaydenSundberg

end
