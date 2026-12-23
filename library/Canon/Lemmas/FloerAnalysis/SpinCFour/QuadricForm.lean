/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.Signature
import Canon.Lemmas.Duality.Oriented.RelativeInertia

/-!
# The rational cup form of the disc bundle of the quadric

The disc bundle of the tangent bundle of the sphere has a rational relative class that is not
zero, and every such class has negative square on a fundamental cycle of the complex orientation.
The square of a class with value `t` on the zero section is exactly `-t² / 2`.
-/

open scoped Manifold ContDiff
open Set Module AlgebraicTopology Manifold3

noncomputable section

namespace FloerAnalysis.QuadricForm

/-- A cycle that generates the relative cycles rationally, with nonzero value for a real relative
cocycle, has the value one for a rational relative cocycle, and that cocycle detects the
rational relative classes. -/
theorem exists_rational_cocycle {Y : Type} [TopologicalSpace Y] {T : Set Y}
    {g : singularChain Y 2} (hg : singularChainBoundary Y 2 g = 0)
    (hgen : ∀ c : singularChain Y 2,
      singularChainBoundary Y 2 c ∈ singularChainsIn Y T (2 - 1) →
        ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel T (n • c) (k • g))
    (κ : relativeCocycles ℝ Y ℝ T 2) (hκ : Finsupp.linearCombination ℤ κ.1 g ≠ 0) :
    ∃ φ : relativeCocycles ℚ Y ℚ T 2,
      (Submodule.Quotient.mk φ : relativeCohomology ℚ Y ℚ T 2) ≠ 0 ∧
      ∀ c ∈ relativeCycles Y T 2,
        ((Finsupp.linearCombination ℤ φ.1 c : ℚ) : ℝ) =
          Finsupp.linearCombination ℤ κ.1 c / Finsupp.linearCombination ℤ κ.1 g := by
  have hκS : IsVanishingOn κ.1 T :=
    mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 κ.2).1
  have hκδ : singularCoboundary ℝ Y ℝ 2 κ.1 = 0 :=
    mem_singularCocycles_iff.1 (Submodule.mem_inf.1 κ.2).2
  have hrat : ∀ c : relativeCycles Y T 2, ∃ q : ℚ, (q : ℝ) =
      Finsupp.linearCombination ℤ κ.1 (c : singularChain Y 2) /
        Finsupp.linearCombination ℤ κ.1 g := by
    intro c
    obtain ⟨n, k, hn, h⟩ := hgen c c.2
    refine ⟨(k : ℚ) / n, ?_⟩
    have h1 := HomologousRel.linearCombination_eq (R := ℝ) hκS hκδ h
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h1
    have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    push_cast
    field_simp
    linear_combination -h1
  choose q hq using hrat
  let l : relativeCycles Y T 2 →ₗ[ℤ] ℚ :=
    (AddMonoidHom.mk' q fun a b => Rat.cast_injective (α := ℝ) <| by
      rw [Rat.cast_add, hq, hq, hq, Submodule.coe_add, map_add, add_div]).toIntLinearMap
  have hl : ∀ c, ((l c : ℚ) : ℝ) = Finsupp.linearCombination ℤ κ.1 (c : singularChain Y 2) /
      Finsupp.linearCombination ℤ κ.1 g := hq
  obtain ⟨φ, hφS, hφδ, hφl⟩ := exists_isVanishingOn_cocycle_eq (R := ℚ)
    (Module.Baer.of_divisible ℚ) l
    (fun c hc => Rat.cast_injective (α := ℝ) <| by
      rw [hl, linearCombination_eq_zero_of_mem_relativeCochains (Submodule.mem_inf.1 κ.2).1 hc,
        zero_div, Rat.cast_zero])
    (fun w c hc => Rat.cast_injective (α := ℝ) <| by
      rw [hl, hc, ← linearCombination_singularCoboundary_eq (R := ℝ), hκδ,
        Finsupp.linearCombination_zero, LinearMap.zero_apply, zero_div, Rat.cast_zero])
  refine ⟨⟨φ, mem_relativeCochains_iff_forall.2 hφS, mem_singularCocycles_iff.2 hφδ⟩,
    fun h0 => ?_, fun c hc => (congrArg Rat.cast (hφl ⟨c, hc⟩)).trans (hl ⟨c, hc⟩)⟩
  obtain ⟨η, hη, hηφ⟩ := mem_relativeCoboundaries_iff.1
    (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h0))
  have hgc : g ∈ relativeCycles Y T 2 := by
    rw [mem_relativeCycles, hg]
    exact Submodule.zero_mem _
  have h1 : Finsupp.linearCombination ℤ φ g = 0 := by
    have h2 := congrArg (fun θ => Finsupp.linearCombination ℤ θ g) hηφ
    simp only [linearCombination_singularCoboundaryTo, hg, map_zero] at h2
    exact h2.symm
  have h3 := (congrArg Rat.cast (hφl ⟨g, hgc⟩)).trans (hl ⟨g, hgc⟩)
  rw [h1, Rat.cast_zero, div_self hκ] at h3
  exact zero_ne_one h3

/-- A rational relative cocycle read in the reals is a relative cocycle. -/
theorem realCochain_mem_relativeCocycles {Y : Type} [TopologicalSpace Y] {T : Set Y}
    (φ : relativeCocycles ℚ Y ℚ T 2) : realCochain φ.1 ∈ relativeCocycles ℝ Y ℝ T 2 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, mem_singularCocycles_iff.2 ?_⟩
  · change ((φ.1 σ : ℚ) : ℝ) = 0
    rw [mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 φ.2).1 σ hσ, Rat.cast_zero]
  · rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
      mem_singularCocycles_iff.1 (Submodule.mem_inf.1 φ.2).2]
    funext τ
    simp

/-- The image of the triangulated sphere. -/
def sphereImage {Y : Type} [TopologicalSpace Y]
    (s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y)) : singularChain Y 2 :=
  singularChainPush 2 s (Manifold.sphereTriangulationOrientation 2).singularChain

/-- It is a cycle. -/
theorem singularChainBoundary_sphereImage {Y : Type} [TopologicalSpace Y]
    (s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y)) :
    singularChainBoundary Y 2 (sphereImage s) = 0 := by
  rw [sphereImage, singularChainBoundary_singularChainPush,
    (Manifold.isFundamentalCycle_sphereTriangulation 2).boundary_eq_zero, map_zero]

/-- Its boundary is carried by every set. -/
theorem singularChainBoundary_sphereImage_mem {Y : Type} [TopologicalSpace Y]
    (s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y)) (T : Set Y) :
    singularChainBoundary Y 2 (sphereImage s) ∈ singularChainsIn Y T (2 - 1) := by
  rw [singularChainBoundary_sphereImage]
  exact Submodule.zero_mem _

section DiscBundle

variable {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
  (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
  (j : W.carrier → Quadric.Space) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
  (hinj : Function.Injective j)
  (hr : Set.range j =
    {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
  (ho : ∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w)
  (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
    (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64)
  {z : singularChain W.carrier (2 + 2)}

include hj hinj hr ho hint

/-- On the zero section the cocycle of square `-2` has the value `-2`. -/
theorem exists_cocycle_value (hz : Manifold.IsFundamentalCycle W.orientation z)
    {s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.carrier)}
    (hs : ∀ x, (j (s x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0)) :
    ∃ κ : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ.1 κ.1) z = -2 ∧
        Finsupp.linearCombination ℤ κ.1 (sphereImage s) = -2 := by
  obtain ⟨κ, hκ, hκs⟩ :=
    Quadric.exists_relativeCocycle_cup_eq_and_value W j hj hinj hr ho hint (z := z) hz
  refine ⟨κ, hκ, (hκs s hs).resolve_left fun h => ?_⟩
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (X := W.carrier) (S := (𝓡∂ 4).boundary W.carrier) (m := 2) (z := z) hz.2.1
  have hinj' := relativeCohomology.evalChain_injective_of_forall_homologousRel
    (sphereImage s) (singularChainBoundary_sphereImage_mem s _)
    (Quadric.exists_zsmul_homologousRel_zeroSection W j hj.continuous hinj hr hs)
  have h0 : (Submodule.Quotient.mk κ :
      relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) = 0 :=
    hinj' ((relativeCohomology.evalChain_mk _ _ _).trans (h.trans (map_zero _).symm))
  have h2 := (hQ κ).trans hκ
  rw [h0, map_zero] at h2
  norm_num at h2

/-- **The square is minus half the square of the value on the zero section.** -/
theorem linearCombination_cup_eq_zeroSection (hz : Manifold.IsFundamentalCycle W.orientation z)
    {s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.carrier)}
    (hs : ∀ x, (j (s x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0))
    (φ : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) z =
      -(Finsupp.linearCombination ℤ φ.1 (sphereImage s)) ^ 2 / 2 := by
  obtain ⟨κ, hκ, hκg⟩ := exists_cocycle_value W j hj hinj hr ho hint hz hs
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (X := W.carrier) (S := (𝓡∂ 4).boundary W.carrier) (m := 2) (z := z) hz.2.1
  have hgS := singularChainBoundary_sphereImage_mem s ((𝓡∂ 4).boundary W.carrier)
  have hinj' := relativeCohomology.evalChain_injective_of_forall_homologousRel
    (sphereImage s) hgS
    (Quadric.exists_zsmul_homologousRel_zeroSection W j hj.continuous hinj hr hs)
  let x : relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2 :=
    Submodule.Quotient.mk ⟨_, realCochain_mem_relativeCocycles φ⟩
  have hxc : relativeCohomology.evalChain ℝ ℝ (sphereImage s) hgS x =
      ((Finsupp.linearCombination ℤ φ.1 (sphereImage s) : ℚ) : ℝ) :=
    (relativeCohomology.evalChain_mk _ _ _).trans (linearCombination_comp_addMonoidHom _ φ.1 _)
  have he : x = (((Finsupp.linearCombination ℤ φ.1 (sphereImage s) : ℚ) : ℝ) / -2) •
      Submodule.Quotient.mk κ := by
    refine hinj' ?_
    rw [hxc, map_smul, relativeCohomology.evalChain_mk, hκg, smul_eq_mul]
    ring
  have hval : Q x = ((Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) z : ℚ) : ℝ) := by
    rw [hQ, cochainCup_realCochain, realCochain, linearCombination_comp_addMonoidHom]
    rfl
  rw [he, QuadraticMap.map_smul, hQ, hκ, smul_eq_mul] at hval
  apply Rat.cast_injective (α := ℝ)
  rw [← hval]
  push_cast
  ring

/-- A rational relative cocycle has the value one on the zero section. -/
theorem exists_cocycle_eq_one (hz : Manifold.IsFundamentalCycle W.orientation z)
    {s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.carrier)}
    (hs : ∀ x, (j (s x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0)) :
    ∃ φ : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
      Finsupp.linearCombination ℤ φ.1 (sphereImage s) = 1 := by
  obtain ⟨κ, -, hκg⟩ := exists_cocycle_value W j hj hinj hr ho hint hz hs
  have hne : Finsupp.linearCombination ℤ κ.1 (sphereImage s) ≠ 0 := hκg.trans_ne (by norm_num)
  obtain ⟨φ, -, hφ⟩ := exists_rational_cocycle (singularChainBoundary_sphereImage s)
    (Quadric.exists_zsmul_homologousRel_zeroSection W j hj.continuous hinj hr hs) κ hne
  refine ⟨φ, Rat.cast_injective (α := ℝ) ?_⟩
  rw [hφ _ (mem_relativeCycles.2 (singularChainBoundary_sphereImage_mem s _)), div_self hne,
    Rat.cast_one]

end DiscBundle

/-- On the disc bundle of the tangent bundle of the sphere, in the complex orientation, every
rational relative class that is not zero has negative square, and there is such a class. -/
theorem forall_square_neg {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
    (j : W.carrier → Quadric.Space) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j)
    (hr : Set.range j =
      {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64)
    {z : singularChain W.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle W.orientation z) :
    (∃ φ : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
      (Submodule.Quotient.mk φ :
        relativeCohomology ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2) ≠ 0) ∧
    ∀ φ : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
      (Submodule.Quotient.mk φ :
          relativeCohomology ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2) ≠ 0 →
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) z < 0 := by
  obtain ⟨-, s, hs, -⟩ :=
    Quadric.exists_homotopy_of_range_eq (⟨j, hj.continuous⟩ : C(W.carrier, Quadric.Space)) hinj hr
  obtain ⟨φ₁, hφ₁⟩ := exists_cocycle_eq_one W j hj hinj hr ho hint hz hs
  have hgS := singularChainBoundary_sphereImage_mem s ((𝓡∂ 4).boundary W.carrier)
  refine ⟨⟨φ₁, fun h => ?_⟩, fun φ hφ => ?_⟩
  · have h1 := congrArg (relativeCohomology.evalChain ℚ ℚ (sphereImage s) hgS) h
    rw [relativeCohomology.evalChain_mk, hφ₁, map_zero] at h1
    exact one_ne_zero h1
  rw [linearCombination_cup_eq_zeroSection W j hj hinj hr ho hint hz hs φ]
  have hinj' := relativeCohomology.evalChain_injective_of_forall_homologousRel (sphereImage s) hgS
    (Quadric.exists_zsmul_homologousRel_zeroSection W j hj.continuous hinj hr hs)
  have hne : Finsupp.linearCombination ℤ φ.1 (sphereImage s) ≠ 0 := by
    intro h
    apply hφ
    have h0 : (Submodule.Quotient.mk ⟨_, realCochain_mem_relativeCocycles φ⟩ :
        relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) = 0 := by
      refine hinj' ((relativeCohomology.evalChain_mk _ _ _).trans
        ((linearCombination_comp_addMonoidHom _ φ.1 _).trans ?_))
      rw [map_zero, h, map_zero]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2 ?_)
    obtain ⟨η, hη, hηφ⟩ := mem_relativeCoboundaries_succ_iff.1
      (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h0))
    obtain ⟨χ, hχS, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ) (m := 1)
      (S := (𝓡∂ 4).boundary W.carrier) (φ := φ.1) (Module.Baer.of_divisible ℚ) fun c hc => by
        apply Rat.cast_injective (α := ℝ)
        have e : singularCoboundary ℝ W.carrier ℝ 1 η = realCochain φ.1 := hηφ
        refine (linearCombination_comp_addMonoidHom (Rat.castHom ℝ).toAddMonoidHom φ.1 c).symm.trans
          ?_
        change Finsupp.linearCombination ℤ (realCochain φ.1) c = ((0 : ℚ) : ℝ)
        rw [← e, linearCombination_singularCoboundary_eq (R := ℝ), Rat.cast_zero]
        exact linearCombination_eq_zero_of_mem_relativeCochains hη hc
    exact mem_relativeCoboundaries_succ_iff.2
      ⟨χ, mem_relativeCochains_iff_forall.2 hχS, hχ⟩
  have := pow_two_pos_of_ne_zero hne
  linarith

end FloerAnalysis.QuadricForm
