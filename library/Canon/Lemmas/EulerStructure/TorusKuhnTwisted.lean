/-
A complex spin structure of the three-torus whose torsion is not one.
-/
import Canon.Lemmas.EulerStructure.TorsionAction
import Canon.Lemmas.EulerStructure.TorusKuhnShear
import Canon.Lemmas.EulerStructure.TorusKuhnTorsion
import Canon.Lemmas.SingularHomology.WindingCochain

/-!
# A value of the torsion of the three-torus that differs from its inverse

The Euler chain in the sheared cube and the Euler chain in the cube differ by a loop that winds
once along the first coordinate: they lift the barycentre of one edge differently, and no other
one.  So for the character `a ^ k`, `k` the winding number along the first coordinate up to sign,
the Euler structure of the sheared field has the torsion `a`, for every number `a ≠ 1`.

## Main results

* `TorusKuhn.exists_isCanonical_isEulerTorsion_apply`: the torsion `ψ h` of the sheared field,
  for every non-trivial character `ψ`.
* `TorusKuhn.exists_isCanonical_isEulerTorsion_eq`: every `a ≠ 1` is the torsion of the
  triangulated torus for some complex spin structure and some character.
-/

open scoped Manifold
open Set Metric Topology Topology.CWComplex AlgebraicTopology Manifold.FlatTorus

namespace TorusKuhn

/-- Two representatives of one point of the circle at a distance less than one are equal. -/
theorem eq_of_coe_eq_of_abs_sub_lt {s t : ℝ} (h : (s : UnitAddCircle) = t) (h1 : |s - t| < 1) :
    s = t := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((s - t : ℝ) : UnitAddCircle) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_eq_mul, mul_one] at hk
  rw [← hk] at h1
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hk0, Int.cast_zero] at hk
  linarith

/-- The first coordinate on the cube has a lift with values between `1 / 48` and `49 / 48`, and
that on the sheared cube one with values in that interval moved by `7 / 24` times the cut-off. -/
theorem exists_lift_cube_shear :
    (∃ θ : C(↥(cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1), ℝ),
      ∀ y, ((θ y : ℝ) : UnitAddCircle) = y.1 0 ∧ θ y ∈ Ioo (1 / 48 : ℝ) (49 / 48)) ∧
    ∃ θ : C(↥((shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1), ℝ),
      ∀ y, ((θ y : ℝ) : UnitAddCircle) = y.1 0 ∧
        θ y - 7 / 24 * shearCutoff y.1 ∈ Ioo (1 / 48 : ℝ) (49 / 48) := by
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => cubeCentre 0 + squash (100 * w 0) / 2
  have hF : Continuous F := continuous_const.add
    ((continuous_squash.comp (continuous_const.mul (EuclideanSpace.proj 0).continuous)).div_const 2)
  have hFcoe : ∀ w, ((F w : ℝ) : UnitAddCircle) = cubeChart cubeCentre w 0 := fun w => rfl
  have hFmem : ∀ w, F w ∈ Ioo (1 / 48 : ℝ) (49 / 48) := fun w => by
    have h := abs_lt.1 (abs_squash_lt_one (100 * w 0))
    have hc : cubeCentre 0 = 25 / 48 := rfl
    constructor <;> simp only [F, hc] <;> linarith
  have h₁ := (isOpenEmbedding_cubeChart cubeCentre).isEmbedding
  have h₂ := shear.isEmbedding.comp h₁
  refine ⟨⟨⟨fun y => F (h₁.toHomeomorph.symm ⟨y.1, image_subset_range _ _ y.2⟩),
      hF.comp (h₁.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))⟩, fun y => ?_⟩,
    ⟨fun y => F (h₂.toHomeomorph.symm ⟨y.1, image_subset_range _ _ y.2⟩) +
        7 / 24 * shearCutoff y.1,
      (hF.comp (h₂.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).add
          (continuous_const.mul (continuous_shearCutoff.comp continuous_subtype_val))⟩,
    fun y => ?_⟩
  · refine ⟨(hFcoe _).trans ?_, hFmem _⟩
    have h := congrArg Subtype.val
      (h₁.toHomeomorph.apply_symm_apply ⟨y.1, image_subset_range _ _ y.2⟩)
    exact congrFun h 0
  · set w := h₂.toHomeomorph.symm ⟨y.1, image_subset_range _ _ y.2⟩
    have h : shearMap (7 / 24) (cubeChart cubeCentre w) = y.1 := congrArg Subtype.val
      (h₂.toHomeomorph.apply_symm_apply ⟨y.1, image_subset_range _ _ y.2⟩)
    refine ⟨?_, ?_⟩
    · show ((F w + 7 / 24 * shearCutoff y.1 : ℝ) : UnitAddCircle) = y.1 0
      rw [← h, shearMap_apply_zero, shearCutoff_shearMap, AddCircle.coe_add, hFcoe]
    · show F w + 7 / 24 * shearCutoff y.1 - 7 / 24 * shearCutoff y.1 ∈ _
      rw [add_sub_cancel_right]
      exact hFmem w

attribute [local instance] torusKuhnCW finite_torusKuhnCW

/-- The signed sum over the simplices of the differences of the two lifts at the barycentres
is `-1`. -/
theorem signedCellSum_lift_sub
    (θ : C(↥(cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1), ℝ))
    (hθ : ∀ y, ((θ y : ℝ) : UnitAddCircle) = y.1 0 ∧ θ y ∈ Ioo (1 / 48 : ℝ) (49 / 48))
    (θ' : C(↥((shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1), ℝ))
    (hθ' : ∀ y, ((θ' y : ℝ) : UnitAddCircle) = y.1 0 ∧
      θ' y - 7 / 24 * shearCutoff y.1 ∈ Ioo (1 / 48 : ℝ) (49 / 48))
    (hm : ∀ k : Σ n, cell (Set.univ : Set (Manifold.FlatTorus 3)) n,
      (triangulation 3).barycentre k.2.down.1 k.2.down.2.1 ∈
        cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hm' : ∀ k : Σ n, cell (Set.univ : Set (Manifold.FlatTorus 3)) n,
      (triangulation 3).barycentre k.2.down.1 k.2.down.2.1 ∈
        (shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    signedCellSum (fun k => θ' ⟨_, hm' k⟩ - θ ⟨_, hm k⟩) = -1 := by
  have hedge : circleEdge ∈ (triangulation 3).faces := circleEdge_mem.1
  obtain ⟨hedge', hrest⟩ := exists_barycentre_circle_edge
  let k₀ : Σ n, cell (Set.univ : Set (Manifold.FlatTorus 3)) n :=
    ⟨1, ULift.up ⟨circleEdge, hedge, circleEdge_mem.2⟩⟩
  unfold signedCellSum
  rw [finsum_eq_single _ k₀ fun k hk => ?_]
  · obtain ⟨hx, hχ⟩ := hedge' hedge
    obtain ⟨h1, h2⟩ := hθ ⟨_, hm k₀⟩
    obtain ⟨h3, h4⟩ := hθ' ⟨_, hm' k₀⟩
    have e : θ ⟨_, hm k₀⟩ = 1 / 6 := eq_of_coe_eq_of_abs_sub_lt (h1.trans hx)
      (abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    have e' : θ' ⟨_, hm' k₀⟩ = 7 / 6 := eq_of_coe_eq_of_abs_sub_lt
      (h3.trans (hx.trans (by
        rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, AddCircle.coe_add, AddCircle.coe_period,
          add_zero])))
      (abs_lt.2 ⟨by linarith [h4.1, hχ], by linarith [h4.2, hχ]⟩)
    show ((-1) ^ 1 : ℤ) • (θ' ⟨_, hm' k₀⟩ - θ ⟨_, hm k₀⟩) = -1
    rw [e, e']
    norm_num
  · obtain ⟨n, ⟨t⟩⟩ := k
    have hne : t.1 ≠ circleEdge := fun he => hk (by
      obtain ⟨s, hs, hcard⟩ := t
      obtain rfl : s = circleEdge := he
      obtain rfl : n = 1 := by
        have : n + 1 = 2 := hcard.symm.trans circleEdge_mem.2
        omega
      rfl)
    obtain ⟨h1, h2⟩ := hθ ⟨_, hm ⟨n, ⟨t⟩⟩⟩
    obtain ⟨h3, h4⟩ := hθ' ⟨_, hm' ⟨n, ⟨t⟩⟩⟩
    suffices h : θ' ⟨_, hm' ⟨n, ⟨t⟩⟩⟩ = θ ⟨_, hm ⟨n, ⟨t⟩⟩⟩ by
      show ((-1) ^ n : ℤ) • (θ' ⟨_, hm' ⟨n, ⟨t⟩⟩⟩ - θ ⟨_, hm ⟨n, ⟨t⟩⟩⟩) = 0
      rw [h, sub_self, smul_zero]
    by_cases hχ : shearCutoff ((triangulation 3).barycentre t.1 t.2.1) = 0
    · refine eq_of_coe_eq_of_abs_sub_lt (h3.trans h1.symm) (abs_lt.2 ⟨?_, ?_⟩)
      · linarith [h2.2, h4.1, hχ]
      · linarith [h2.1, h4.2, hχ]
    · obtain ⟨x, hx, hx0⟩ := hrest t.1 t.2.1 hne hχ
      have hb := shearCutoff_mem_Icc ((triangulation 3).barycentre t.1 t.2.1)
      rw [eq_of_coe_eq_of_abs_sub_lt (h3.trans hx0)
          (abs_lt.2 ⟨by linarith [h4.1, hb.1, hx.2], by linarith [h4.2, hb.2, hx.1]⟩),
        eq_of_coe_eq_of_abs_sub_lt (h1.trans hx0)
          (abs_lt.2 ⟨by linarith [h2.1, hx.2], by linarith [h2.2, hx.1]⟩)]

/-- **The torsion of the sheared field**: for a class `h` of `H₁`, which homomorphisms send to
every number, a complex spin structure of the torus and a corresponding Euler structure of the
triangulation by cubes and simplices have, for every non-trivial `ψ` and every canonical homology
orientation, the torsion `ψ h`. -/
theorem exists_isCanonical_isEulerTorsion_apply [ConnectedSpace (Manifold.FlatTorus 3)] :
    ∃ (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3)))
      (σ : SmoothEulerStructure (𝓡 3) (Manifold.FlatTorus 3))
      (e : EulerStructure (Manifold.FlatTorus 3)),
      (∀ a : ℂˣ, ∃ φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3))) →* ℂˣ,
          φ (Multiplicative.ofAdd h) = a) ∧
      SmoothEulerStructure.IsCanonical (𝓡 3) (triangulation 3) e σ ∧
      ∀ (ψ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3))) →* ℂˣ) (g),
        ψ g ≠ 1 → ∀ ω, Manifold.IsCanonicalHomologyOrientation (orientation 3) ω →
          Topology.CWComplex.IsEulerTorsion
            (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp ψ)).toRingHom e ω
              ((ψ (Multiplicative.ofAdd h) : ℂˣ) : ℂ) := by
  classical
  obtain ⟨ξ, hξ, ⟨ζ, hζ⟩, -⟩ := exists_eulerChain_isCanonical_torusFrame
  obtain ⟨ξ', c, hξ', hmem', ⟨ζ', hζ'⟩, hc, hc0, hout⟩ := exists_eulerChain_shear
  have hm : ∀ k : Σ n, cell (Set.univ : Set (Manifold.FlatTorus 3)) n,
      (triangulation 3).barycentre k.2.down.1 k.2.down.2.1 ∈
        cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun k =>
    mem_ball_of_singularCoeff_eq le_rfl fun j => by
      rw [singularCoeff_barycentre k.2.down.1 k.2.down.2.1]
      rfl
  have hm' : ∀ k : Σ n, cell (Set.univ : Set (Manifold.FlatTorus 3)) n,
      (triangulation 3).barycentre k.2.down.1 k.2.down.2.1 ∈
        (shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun k =>
    hξ' k ▸ hmem' k
  have hpts : ξ'.point = ξ.point := funext fun k => (hξ' k).trans (hξ k).symm
  set K := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3)) with hK
  have hd : (K.d 1 0).hom (ξ'.chain - ξ.chain) = 0 := by
    rw [map_sub, ξ'.d_chain, ξ.d_chain, hpts, sub_self]
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero K 0 _ hd
  obtain ⟨P, hP, hPU⟩ := exists_windingCochain
    (⟨fun q => q 0, continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) 0⟩ :
      C(Manifold.FlatTorus 3, UnitAddCircle))
  obtain ⟨⟨θ, hθ⟩, θ', hθ'⟩ := exists_lift_cube_shear
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := Manifold.FlatTorus 3)
    (n := 0) (M := ℝ) fun s => if h : s (stdSimplex.vertex 0) ∈
        cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then
      θ ⟨_, h⟩ - (AddCircle.equivIco (1 : ℝ) 0 (s (stdSimplex.vertex 0) 0) : ℝ) else 0
  obtain ⟨Λ', hΛ'⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := Manifold.FlatTorus 3)
    (n := 0) (M := ℝ) fun s => if h : s (stdSimplex.vertex 0) ∈
        (shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 then
      θ' ⟨_, h⟩ - (AddCircle.equivIco (1 : ℝ) 0 (s (stdSimplex.vertex 0) 0) : ℝ) else 0
  have hPξ := hPU _ θ (fun y => (hθ y).1) ζ Λ fun y => (hΛ _).trans (dif_pos y.2)
  have hPξ' := hPU _ θ' (fun y => (hθ' y).1) ζ' Λ' fun y => (hΛ' _).trans (dif_pos y.2)
  rw [hζ] at hPξ
  rw [hζ'] at hPξ'
  have hval : P ((K.iCycles 1).hom z) = -1 := by
    rw [hz, map_sub]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hPξ, hPξ', ξ'.d_chain, ξ.d_chain, hpts, ← LinearMap.sub_apply]
    refine (map_signedCellSum (Λ' - Λ).toAddMonoidHom _).trans
      (Eq.trans (congrArg signedCellSum (funext fun k => ?_))
        (signedCellSum_lift_sub θ hθ θ' hθ' hm hm'))
    show Λ' _ - Λ _ = _
    rw [hΛ, hΛ']
    simp only [ContinuousMap.const_apply, hξ k]
    rw [dif_pos (hm k), dif_pos (hm' k)]
    abel
  refine ⟨(K.homologyπ 1).hom z, _, EulerStructure.mk ξ', fun a => ?_, isCanonical_mk hξ'
    (shear.isOpenEmbedding.comp (isOpenEmbedding_cubeChart cubeCentre)) ⟨ζ', hζ'⟩ hc hc0 hout rfl,
    fun ψ g hg ω hω => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_monoidHom_homology_of_cochain a⁻¹ P hP
    refine ⟨φ, (hφ z).trans ?_⟩
    rw [hval, zpow_neg, zpow_one, inv_inv]
  let h₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3)) :=
    (K.homologyπ 1).hom z
  have h := (isEulerTorsion_one ψ hg hω hξ ⟨ζ, hζ⟩).vadd h₀
  have he : EulerStructure.mk ξ' = h₀ +ᵥ EulerStructure.mk ξ := by
    rw [EulerStructure.vadd_mk ξ z (rfl : _ = h₀)]
    refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range hpts ?_)
    show ξ'.chain - (ξ.chain + (K.iCycles 1).hom z) ∈ _
    rw [hz, add_sub_cancel, sub_self]
    exact zero_mem _
  rw [he]
  refine (congrArg _ ?_).mp h
  show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp ψ)) (MonoidAlgebra.of ℤ _ _) * 1 = _
  rw [MonoidAlgebra.lift_of, mul_one]
  rfl

/-- **The torsion of the triangulated three-torus takes every value `a ≠ 1`**: for every such
number there are a homomorphism `φ` with the value `a`, a complex spin structure and an Euler
structure of the triangulation by cubes and simplices that corresponds to it, whose torsion
twisted by `φ` is `a`, for every canonical homology orientation.  For `a` other than `±1` it
differs from its inverse. -/
theorem exists_isCanonical_isEulerTorsion_eq [ConnectedSpace (Manifold.FlatTorus 3)]
    (a : ℂˣ) (ha : a ≠ 1) :
    ∃ (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3))) →* ℂˣ)
      (σ : SmoothEulerStructure (𝓡 3) (Manifold.FlatTorus 3))
      (e : EulerStructure (Manifold.FlatTorus 3)),
      (∃ g, φ g = a) ∧ SmoothEulerStructure.IsCanonical (𝓡 3) (triangulation 3) e σ ∧
        ∀ ω, Manifold.IsCanonicalHomologyOrientation (orientation 3) ω →
          Topology.CWComplex.IsEulerTorsion
            (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω (a : ℂ) := by
  obtain ⟨h, σ, e, hφ, hcan, htor⟩ := exists_isCanonical_isEulerTorsion_apply
  obtain ⟨φ, hφa⟩ := hφ a
  refine ⟨φ, σ, e, ⟨_, hφa⟩, hcan, fun ω hω => ?_⟩
  rw [← hφa]
  exact htor φ _ (fun h1 => ha (hφa.symm.trans h1)) ω hω

end TorusKuhn
