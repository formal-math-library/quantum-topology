/-
Families of gradient equations with a phase symmetry: derivatives at the zeros.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Bordered
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Phase
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Symmetric families with a phase symmetry

Let `D` be included by `j` in a Hilbert space `H`, let a group `G` act on `D` by affine maps and
let `Φ (t, x)` be a family of equations, equivariant, with symmetric derivative and orthogonal to
the direction `J (j x)` of the phases.  At a zero the direction of the phases is killed by the
derivative and is orthogonal to the derivative in `t`, and the bordered operators are carried
along the orbits.

## Main definitions and results

* `SymmetricFamilyCount.IsPhaseFamily`: the hypotheses on a family.
* `SymmetricFamilyCount.spaceDeriv`, `SymmetricFamilyCount.timeDeriv`: the derivatives.
* `SymmetricFamilyCount.borderedAt`: the bordered operator at a point of the family.
* `SymmetricFamilyCount.IsPhaseFamily.bijective_borderedAt_smul_iff`: invariance along orbits.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [Group G] [MulAction G D]

/-- The derivative of the family in the second variable. -/
noncomputable def spaceDeriv (Φ : ℝ × D → H) (z : ℝ × D) : D →L[ℝ] H :=
  (fderiv ℝ Φ z).comp (.inr ℝ ℝ D)

/-- The derivative of the family in the parameter. -/
noncomputable def timeDeriv (Φ : ℝ × D → H) (z : ℝ × D) : H :=
  fderiv ℝ Φ z (1, 0)

theorem fderiv_apply_eq (Φ : ℝ × D → H) (z : ℝ × D) (s : ℝ) (w : D) :
    fderiv ℝ Φ z (s, w) = spaceDeriv Φ z w + s • timeDeriv Φ z := by
  have : ((s, w) : ℝ × D) = (0, w) + s • ((1 : ℝ), (0 : D)) := by simp
  rw [this, map_add, map_smul]
  simp [spaceDeriv, timeDeriv]

/-- The bordered operator of the family at the point `z` with corner `l`. -/
noncomputable def borderedAt (j : D →L[ℝ] H) (J : H →L[ℝ] H) (Φ : ℝ × D → H) (z : ℝ × D)
    (l : ℝ) : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ :=
  bordered j (spaceDeriv Φ z) (J (j z.2)) (timeDeriv Φ z) l

/-- The hypotheses on a family of gradient equations with a phase symmetry: `J` is skew with
cube `-J` and lifts to `JD`; the action is affine with linear parts `A g`, isometric for `j`
through `U g`, and contains the phases; the family is of class `C¹` on the open invariant set
`W`, equivariant, orthogonal to the phases and symmetric, its bordered operators are bijective
when injective, and the phases move its zeros. -/
structure IsPhaseFamily (j : D →L[ℝ] H) (J : H →L[ℝ] H) (JD : D →L[ℝ] D)
    (A : G → D ≃L[ℝ] D) (U : G → H ≃ₗᵢ[ℝ] H) (Φ : ℝ × D → H) (W : Set (ℝ × D)) : Prop where
  injective : Function.Injective j
  skew : ∀ y y' : H, ⟪J y, y'⟫ = -⟪y, J y'⟫
  cube : ∀ y : H, J (J (J y)) = -J y
  lift : ∀ x : D, j (JD x) = J (j x)
  hasFDerivAt_smul : ∀ (g : G) (x : D), HasFDerivAt (g • ·) (A g : D →L[ℝ] D) x
  incl_smul : ∀ (g : G) (w : D), j (A g w) = U g (j w)
  skew_smul : ∀ (g : G) (x : D), J (j (g • x)) = U g (J (j x))
  phase : ∀ θ : ℝ, ∃ g : G, ∀ x : D, g • x = phaseRot JD θ x
  isOpen : IsOpen W
  smul_mem : ∀ (g : G) (z : ℝ × D), z ∈ W → (z.1, g • z.2) ∈ W
  contDiff : ContDiffOn ℝ 1 Φ W
  equivariant : ∀ (g : G) (z : ℝ × D), z ∈ W → Φ (z.1, g • z.2) = U g (Φ z)
  orthogonal : ∀ z ∈ W, ⟪Φ z, J (j z.2)⟫ = 0
  symm : ∀ z ∈ W, ∀ a a', ⟪spaceDeriv Φ z a, j a'⟫ = ⟪j a, spaceDeriv Φ z a'⟫
  fredholm : ∀ z ∈ W, Φ z = 0 → ∀ l, Function.Injective (borderedAt j J Φ z l) →
    Function.Bijective (borderedAt j J Φ z l)
  moved : ∀ z ∈ W, Φ z = 0 → J (j z.2) ≠ 0

namespace IsPhaseFamily

variable {j : D →L[ℝ] H} {J : H →L[ℝ] H} {JD : D →L[ℝ] D} {A : G → D ≃L[ℝ] D}
  {U : G → H ≃ₗᵢ[ℝ] H} {Φ : ℝ × D → H} {W : Set (ℝ × D)}
  (h : IsPhaseFamily j J JD A U Φ W)

include h

theorem cube_lift (x : D) : JD (JD (JD x)) = -JD x :=
  h.injective (by simp [h.lift, h.cube])

theorem hasFDerivAt {z : ℝ × D} (hz : z ∈ W) : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
  ((h.contDiff.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt

theorem continuousOn_spaceDeriv : ContinuousOn (spaceDeriv Φ) W :=
  (h.contDiff.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).clm_comp continuousOn_const

theorem continuousOn_timeDeriv : ContinuousOn (timeDeriv Φ) W :=
  (h.contDiff.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).clm_apply continuousOn_const

/-- The pairing of the phase direction `J (j z)` with its rotated copy. -/
theorem inner_skew_skew (z x : D) :
    ⟪J (j z), j (JD (JD x))⟫ = -⟪J (j z), j x⟫ := by
  rw [h.lift, h.lift]
  have e : ⟪J (j z), J (J (j x))⟫ = -⟪j z, J (J (J (j x)))⟫ := h.skew _ _
  rw [e, h.cube, inner_neg_right, h.skew]

/-- At a zero the derivative kills the direction of the phases. -/
theorem spaceDeriv_skew {z : ℝ × D} (hz : z ∈ W) (h0 : Φ z = 0) :
    spaceDeriv Φ z (JD z.2) = 0 := by
  have hrot : HasDerivAt (fun θ : ℝ => phaseRot JD θ z.2) (JD z.2) 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) z.2).add
      ((Real.hasDerivAt_sin 0).smul_const (JD z.2))).add
      (((Real.hasDerivAt_cos 0).const_sub (1 : ℝ)).smul_const (JD (JD z.2)))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)).congr_deriv (by simp)
    simp [phaseRot_apply]
  have hz' : (z.1, phaseRot JD 0 z.2) = z := by simp [phaseRot_apply]
  have hd := (h.hasFDerivAt hz).comp_hasDerivAt_of_eq (0 : ℝ)
    (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z.1) hrot) hz'.symm
  have h00 : ∀ θ : ℝ, Φ (z.1, phaseRot JD θ z.2) = 0 := fun θ => by
    obtain ⟨g, hg⟩ := h.phase θ
    rw [← hg, h.equivariant g z hz, h0, map_zero]
  have := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : H)).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => h00 θ))
  rwa [fderiv_apply_eq, zero_smul, add_zero] at this

/-- The derivative in the parameter is orthogonal to the direction of the phases. -/
theorem inner_timeDeriv {z : ℝ × D} (hz : z ∈ W) : ⟪timeDeriv Φ z, J (j z.2)⟫ = 0 := by
  have hl : HasDerivAt (fun s : ℝ => (s, z.2)) ((1 : ℝ), (0 : D)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  have hd := ((h.hasFDerivAt hz).comp_hasDerivAt_of_eq z.1 hl rfl).inner (𝕜 := ℝ)
    (hasDerivAt_const z.1 (J (j z.2)))
  have hev : ∀ᶠ s in 𝓝 z.1, (s, z.2) ∈ W :=
    hl.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hz)
  have := hd.unique ((hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq
    (hev.mono fun s hs => h.orthogonal _ hs))
  simpa [timeDeriv] using this

/-- At a zero the derivative is orthogonal to the direction of the phases. -/
theorem inner_spaceDeriv {z : ℝ × D} (hz : z ∈ W) (h0 : Φ z = 0) (w : D) :
    ⟪spaceDeriv Φ z w, J (j z.2)⟫ = 0 := by
  rw [← h.lift, h.symm z hz, h.spaceDeriv_skew hz h0, inner_zero_right]

theorem spaceDeriv_smul (g : G) {z : ℝ × D} (hz : z ∈ W) (w : D) :
    spaceDeriv Φ (z.1, g • z.2) (A g w) = U g (spaceDeriv Φ z w) ∧
      timeDeriv Φ (z.1, g • z.2) = U g (timeDeriv Φ z) := by
  set T : ℝ × D → ℝ × D := fun y => (y.1, g • y.2)
  have hT : HasFDerivAt T ((ContinuousLinearMap.fst ℝ ℝ D).prod
      ((A g : D →L[ℝ] D).comp (.snd ℝ ℝ D))) z :=
    hasFDerivAt_fst.prodMk ((h.hasFDerivAt_smul g z.2).comp z hasFDerivAt_snd)
  have h1 := (h.hasFDerivAt (h.smul_mem g z hz)).comp z (f := T) hT
  have h2 := ((U g).toContinuousLinearEquiv.hasFDerivAt.comp z (h.hasFDerivAt hz))
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [h.isOpen.mem_nhds hz] with y hy
    exact h.equivariant g y hy))
  refine ⟨?_, ?_⟩
  · simpa [spaceDeriv] using congrArg (fun L : ℝ × D →L[ℝ] H => L (0, w)) h3
  · simpa [timeDeriv] using congrArg (fun L : ℝ × D →L[ℝ] H => L (1, 0)) h3

/-- The bordered operators along an orbit are conjugate. -/
theorem borderedAt_smul (g : G) {z : ℝ × D} (hz : z ∈ W) (l : ℝ) (p : D × ℝ × ℝ) :
    borderedAt j J Φ (z.1, g • z.2) l (A g p.1, p.2) =
      (U g (borderedAt j J Φ z l p).1, (borderedAt j J Φ z l p).2) := by
  obtain ⟨h1, h2⟩ := h.spaceDeriv_smul g hz p.1
  simp only [borderedAt, bordered_apply, h1, h2, h.skew_smul, h.incl_smul, map_add, map_smul,
    LinearIsometryEquiv.inner_map_map]

theorem bijective_borderedAt_smul_iff (g : G) {z : ℝ × D} (hz : z ∈ W) (l : ℝ) :
    Function.Bijective (borderedAt j J Φ (z.1, g • z.2) l) ↔
      Function.Bijective (borderedAt j J Φ z l) := by
  have he : borderedAt j J Φ (z.1, g • z.2) l ∘ ((A g).toEquiv.prodCongr (Equiv.refl _)) =
      ((U g).toEquiv.prodCongr (Equiv.refl (ℝ × ℝ))) ∘ borderedAt j J Φ z l :=
    funext fun p => h.borderedAt_smul g hz l p
  rw [← Function.Bijective.of_comp_iff _
    ((A g).toEquiv.prodCongr (Equiv.refl (ℝ × ℝ))).bijective, he,
    Function.Bijective.of_comp_iff'
      ((U g).toEquiv.prodCongr (Equiv.refl (ℝ × ℝ))).bijective]

theorem eventually_bijective_borderedAt [CompleteSpace D] [CompleteSpace H] {z : ℝ × D}
    (hz : z ∈ W) {l : ℝ} (hl : Function.Bijective (borderedAt j J Φ z l)) :
    ∀ᶠ y in 𝓝 z, Function.Bijective (borderedAt j J Φ y l) := by
  have hc : ContinuousAt (fun y => borderedAt j J Φ y l) z := by
    have hA := h.continuousOn_spaceDeriv.continuousAt (h.isOpen.mem_nhds hz)
    have hb := h.continuousOn_timeDeriv.continuousAt (h.isOpen.mem_nhds hz)
    have hprod : ∀ (f : D × ℝ × ℝ →L[ℝ] H) (g : D × ℝ × ℝ →L[ℝ] ℝ × ℝ),
        f.prod g = .inl ℝ H (ℝ × ℝ) ∘L f + .inr ℝ H (ℝ × ℝ) ∘L g := fun f g => by
      ext <;> simp
    have hprod' : ∀ (f g : D × ℝ × ℝ →L[ℝ] ℝ),
        f.prod g = .inl ℝ ℝ ℝ ∘L f + .inr ℝ ℝ ℝ ∘L g := fun f g => by
      ext <;> simp
    have hsr : ∀ (f : D × ℝ × ℝ →L[ℝ] ℝ) (y : H),
        f.smulRight y = ContinuousLinearMap.smulRightL ℝ (D × ℝ × ℝ) H f y := fun f y => rfl
    unfold borderedAt bordered
    simp only [hprod, hprod', hsr]
    fun_prop
  have hopen : IsOpen {T : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ | Function.Bijective T} := by
    have : {T : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ | Function.Bijective T} =
        range fun e : (D × ℝ × ℝ) ≃L[ℝ] (H × ℝ × ℝ) => e.toContinuousLinearMap := by
      ext T
      refine ⟨fun hT => ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
        (LinearMap.range_eq_top.mpr hT.2), ?_⟩, ?_⟩
      · exact ContinuousLinearMap.ext fun p => rfl
      · rintro ⟨e, rfl⟩
        exact e.bijective
    rw [this]
    exact ContinuousLinearEquiv.isOpen
  exact hc.preimage_mem_nhds (hopen.mem_nhds hl)

end IsPhaseFamily

end SymmetricFamilyCount
