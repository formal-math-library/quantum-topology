/-
The spin values of the quantum SU(2) invariant on the results of surgery.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Bridge.Proofs.SpinModular.Link.GradedVanishing
import Canon.Bridge.Proofs.SpinModular.Link.RefinedInvariant
import Canon.Bridge.Proofs.SpinModular.SU2.LevelFermion
import Canon.Bridge.Proofs.SpinModular.SU2.SpinValue

/-!
# Spin values as graded values of classes at a level

At a level divisible by four a spin value of a structure is `D` times a graded value of its class
of frames in the category of the level, and the normalised brackets of the parities that do not
solve the linking equations vanish.

## Main results

* `WRT.IsKirbyMelvinSpinValue.exists_isClassGradedValue`
* `WRT.normalised_parityColouredValue_eq_zero`
-/

noncomputable section

open Module Metric _root_.SpinModular
open scoped Manifold ContDiff
open Canon

namespace WRT

attribute [local instance 10000] RibbonCategory.pivotalCategory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {k : ℕ} [Fintype (SimpleClass (Sl2Level k))]
  [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep]

omit [Fintype (SimpleClass (Sl2Level k))] [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- The number `D` squares to the dimension of the category of the level. -/
theorem levelNorm_sq_eq_sphericalDim :
    ((levelNorm (k + 2) : ℝ) : ℂ) ^ 2 = sphericalDim ℂ (Sl2Level k) := by
  have := Sl2Level.isModularCategory_level k
  rw [sphericalDim_eq_globalDim, Sl2Level.globalDim_eq_levelNorm_sq]

/-- **A spin value is `D` times a graded value of the class of the structure.** -/
theorem IsKirbyMelvinSpinValue.exists_isClassGradedValue [IsModularCategory ℂ (Sl2Level k)]
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} {σ : Manifold.SpinStructureB o p₀} {z : ℂ}
    (hz : IsKirbyMelvinSpinValue (k + 2) σ z) :
    ∃ w, Canon.SpinModular.IsClassGradedValue ((levelNorm (k + 2) : ℝ) : ℂ) (Sl2Level.parity k)
        (Additive.ofMul (-1 : ℤˣ)) o (frameClassEquiv finrank_euclideanSpace_fin p₀ σ.1) w ∧
      z = ((levelNorm (k + 2) : ℝ) : ℂ) * w := by
  obtain ⟨m, L, T, g, d, F, hex, hd, hF, rfl⟩ := hz
  obtain ⟨L₀, v, hv, hiso, hfr, -, hval⟩ := normalised_parityColouredValue_eq_gradedValue hF
  obtain ⟨τ, ψ, σg, hτ, hg, hiff⟩ := exists_gluing_isMeridianValue_iff hex hiso hfr
  refine ⟨_, ⟨⟨L₀.toPeriodOne, v, hv⟩, τ, ψ, σg, _, hτ, hg, (hiff (by simp) p₀ σ d).1 hd, rfl⟩,
    hval.trans (congrArg (_ * ·) (congrArg _ (funext fun i => ?_)))⟩
  exact congrArg Additive.ofMul (Int.units_inv_eq_self (d i)).symm

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}

omit [Fintype (SimpleClass (Sl2Level k))] [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- **The normalised bracket of parities that do not solve the linking equations is zero.** -/
theorem normalised_parityColouredValue_eq_zero (hk : k % 4 = 2) {d : Fin m → ℤˣ} {F : ℂ}
    (hF : IsParityColouredValue (k + 2) (wittenRoot (k + 2)) L d F)
    (hd : ¬∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
      (-1 : ℤˣ) ^ L.toLink.linkingMatrix L.framing i i) :
    ((levelNorm (k + 2) : ℝ) : ℂ) ^ (-(m : ℤ)) *
      levelPhase (k + 2) ^
        (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) * F = 0 := by
  classical
  have := Sl2Level.hasScalarEnd_rep (k := k)
  have := Sl2Level.isModularCategory_level k
  let _ := Fintype.ofFinite (SimpleClass (Sl2Level k))
  obtain ⟨L₀, v, hv, -, -, hmat, hval⟩ := normalised_parityColouredValue_eq_gradedValue hF
  obtain ⟨J, hJ, hJ0, hJθ⟩ := Sl2Level.exists_isBraidingClass_parity hk
  rw [hval, Canon.SpinModular.gradedValue_eq_zero IsModularCategory.isUnit_sMatrix
    (Sl2Level.isDegree_parity k) J hJ _ hJ0 hJθ, mul_zero]
  refine fun h' => hd fun i => (prod_zpow_eq_iff _ d _ _).2 ?_
  have hii : (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix i i =
      (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i := dif_pos rfl
  rw [hmat]
  refine (eq_neg_of_add_eq_zero_left (h' i)).trans ?_
  rw [← smul_neg, neg_eq_of_add_eq_zero_left (SpinModular.ofMul_add_self (c := (-1 : ℤˣ)) (by simp))]
  exact congrArg (· • Additive.ofMul (-1 : ℤˣ)) hii.symm

end WRT

end
