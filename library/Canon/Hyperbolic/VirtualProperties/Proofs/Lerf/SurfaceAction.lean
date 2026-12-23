/-
A closed surface group as a cocompact group of isometries of the hyperbolic plane.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Hyperbolic
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.AxisPeriod
import Canon.Lemmas.GroupTheory.WordHyperbolicSurface
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# The action of a surface group on the plane

A group isomorphic to that of a closed orientable surface of genus at least two acts properly and
coboundedly on the hyperbolic plane by matrices of determinant one, every element other than `1`
translating along an axis.

## Main results

* `LowDimensionalTopology.Lerf.isAxis_of_diagonal`
* `LowDimensionalTopology.Lerf.exists_surfaceAction`
-/

noncomputable section

open Set Metric Function Matrix
open scoped MatrixGroups UpperHalfPlane

namespace LowDimensionalTopology.Lerf

/-- A matrix that is diagonal in a frame translates along the axis of the frame. -/
theorem isAxis_of_diagonal {f : ℍ ≃ᵢ ℍ} {P M : SL(2, ℝ)} (hf : ∀ z, f z = M • z) {l : ℝ}
    (hl : 1 < |l|)
    (hD : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l]) :
    IsAxis f (fun t => P • UpperHalfPlane.imAxis t) (2 * Real.log |l|) := by
  have hl0 : l ≠ 0 := abs_pos.1 (by linarith)
  refine ⟨fun s t => by rw [dist_smul, UpperHalfPlane.isometry_imAxis.dist_eq, Real.dist_eq],
    by have := Real.log_pos hl; linarith, fun u => ?_⟩
  show f (P • UpperHalfPlane.imAxis u) = P • UpperHalfPlane.imAxis _
  rw [hf, show M • P • UpperHalfPlane.imAxis u = P • (P⁻¹ * M * P) • UpperHalfPlane.imAxis u by
    rw [← mul_smul, ← mul_smul]; congr 1; group]
  congr 1
  refine UpperHalfPlane.ext ?_
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [hD, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  apply Complex.ext <;>
    simp [UpperHalfPlane.imAxis, Real.exp_add, two_mul]
  rw [← Real.exp_add, ← two_mul, ← Real.log_abs, show (2 : ℝ) * Real.log |l| = Real.log (|l| ^ 2)
    by rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos (abs_pos.2 hl0) 2), sq_abs]
  ring

/-- **A surface group acts on the plane.** -/
theorem exists_surfaceAction {U : Type*} [Group U] {g : ℕ} (hg : 2 ≤ g)
    (e : U ≃* PresentedGroup {Canon.SurfaceWord.orientableWord g}) :
    ∃ ρ : U →* (ℍ ≃ᵢ ℍ), Injective ρ ∧
      (∀ r : ℝ, {u : U | dist UpperHalfPlane.I (ρ u UpperHalfPlane.I) ≤ r}.Finite) ∧
      (∃ D : ℝ, ∀ z : ℍ, ∃ u : U, dist z (ρ u UpperHalfPlane.I) ≤ D) ∧
      (∀ u : U, ∃ M : SL(2, ℝ), (∀ z : ℍ, ρ u z = M • z) ∧
        (u ≠ 1 → 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|)) ∧
      ∀ u : U, u ≠ 1 → ∃ γ ℓ, IsAxis (ρ u) γ ℓ := by
  -- the two presentations
  let em : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
      invFun := fun z => if z.2 = 0 then Sum.inl z.1 else Sum.inr z.1
      left_inv := by rintro (i | i) <;> simp
      right_inv := fun z => by
        obtain ⟨i, b⟩ := z
        fin_cases b <;> simp }
  have hrel : FreeGroup.freeGroupCongr em (Surface.surfaceRelator g) =
      Canon.SurfaceWord.orientableWord g := by
    rw [Surface.surfaceRelator, Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
    simp [em, commutatorElement_def]
  let e' : U ≃* PresentedGroup {Surface.surfaceRelator g} := e.trans
    (((PresentedGroup.equivPresentedGroup _ em).trans
      (QuotientGroup.quotientMulEquivOfEq (by rw [image_singleton, hrel]))).symm)
  -- the representation
  obtain ⟨ρ₀, hinj, hdisc, C, hC, hcov⟩ := Hyperbolic.FuchsianSurface.exists_cocompact_rep hg
  let σ : U →* PSL(2, ℝ) := ρ₀.comp e'.toMonoidHom
  choose L hL using fun u => QuotientGroup.mk_surjective (σ u)
  let act : MulAction U ℍ :=
    MulAction.compHom ℍ (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp σ)
  have hsmul : ∀ (u : U) (M : SL(2, ℝ)) (z : ℍ), (M : PSL(2, ℝ)) = σ u → u • z = M • z := by
    intro u M z hM
    show Matrix.ProjectiveSpecialLinearGroup.toPGL (σ u) • z = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ z
  have hiso : ∀ u : U, Isometry fun z : ℍ => u • z := fun u => by
    simpa only [hsmul u (L u) _ (hL u)] using isometry_smul ℍ (L u)
  let ρ : U →* (ℍ ≃ᵢ ℍ) :=
    { toFun := fun u => ⟨MulAction.toPerm u, hiso u⟩
      map_one' := IsometryEquiv.ext fun z => show (1 : U) • z = z from one_smul _ z
      map_mul' := fun a b => IsometryEquiv.ext fun z =>
        show (a * b) • z = a • b • z from mul_smul a b z }
  have hρ : ∀ u z, ρ u z = L u • z := fun u z => hsmul u (L u) z (hL u)
  have h₀ : FockGoncharov.IsDiscreteFaithful σ := by
    refine ⟨hinj.comp e'.injective, ?_⟩
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e'.surjective, ← MonoidHom.range_eq_map]
    exact hdisc
  have hcov' : ∀ x : SL(2, ℝ), ∃ (u : U) (M : SL(2, ℝ)),
      (M : PSL(2, ℝ)) = σ u ∧ M⁻¹ * x ∈ C := fun x => by
    obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov x
    exact ⟨e'.symm γ, M, by simp [σ, hM], by simpa⟩
  have htf : ∀ u : U, IsOfFinOrder u → u = 1 := fun u hu => by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
    exact e'.map_eq_one_iff.1 (Surface.eq_one_of_pow_eq_one_surfaceRelator hg hn.ne'
      (by rw [← map_pow, hpow, map_one]))
  have htr : ∀ u : U, u ≠ 1 → 2 < |(L u : Matrix (Fin 2) (Fin 2) ℝ).trace| := fun u hu =>
    GarsideBaxter.HigherTeichmuller.two_lt_abs_trace h₀ hC hcov' htf hu (hL u)
  refine ⟨ρ, fun a b hab => ?_, fun r => ?_, ?_, fun u => ⟨L u, hρ u, htr u⟩, fun u hu => ?_⟩
  · -- an element acting trivially has a scalar lift
    by_contra hne
    have h1 : b⁻¹ * a ≠ 1 := fun h => hne (inv_mul_eq_one.1 h).symm
    obtain ⟨P, M, l, hl, hM, hD, -, -⟩ :=
      GarsideBaxter.HigherTeichmuller.exists_axis_frame h₀ hC hcov' htf h1
    have hax := isAxis_of_diagonal (f := ρ (b⁻¹ * a)) (fun z => hsmul _ M z hM) hl hD
    have h2 : ρ (b⁻¹ * a) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
    have h3 := hax.apply_eq 0
    rw [h2] at h3
    have h4 : |(0 : ℝ) - (0 + 2 * Real.log |l|)| = 0 := by
      rw [← hax.dist_eq]; exact dist_eq_zero.2 h3
    have := hax.pos
    rw [abs_eq_zero] at h4
    linarith
  · let Γ := σ.range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
    have : DiscreteTopology σ.range := h₀.2
    have : DiscreteTopology Γ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk σ.range
    have hK := isCompact_closedBall UpperHalfPlane.I r
    let l : U → Γ := fun u => ⟨L u, u, (hL u).symm⟩
    refine Set.Finite.of_finite_image (f := l)
        ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := Γ) (isCompact_singleton (x := UpperHalfPlane.I)) hK).subset ?_)
      fun a _ b _ hab => h₀.1 ((hL a).symm.trans
        ((congrArg (fun m : Γ => (m.1 : PSL(2, ℝ))) hab).trans (hL b)))
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨ρ u UpperHalfPlane.I, ⟨_, rfl, (hρ u _).symm⟩, ?_⟩
    rw [mem_closedBall, dist_comm]
    exact hu
  · obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn
      (f := fun c : SL(2, ℝ) => dist UpperHalfPlane.I (c • UpperHalfPlane.I))
      (Continuous.continuousOn (continuous_const.dist (continuous_id.smul continuous_const)))
    refine ⟨D, fun z => ?_⟩
    obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
    obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov x
    refine ⟨e'.symm γ, ?_⟩
    show dist _ (e'.symm γ • UpperHalfPlane.I) ≤ D
    rw [hsmul _ M _ (by simp [σ, hM]), mul_smul, dist_smul, dist_comm]
    exact (le_abs_self _).trans (hD c hc)
  · obtain ⟨P, M, l, hl, hM, hD, -, -⟩ :=
      GarsideBaxter.HigherTeichmuller.exists_axis_frame h₀ hC hcov' htf hu
    exact ⟨_, _, isAxis_of_diagonal (fun z => hsmul _ M z hM) hl hD⟩

end LowDimensionalTopology.Lerf
