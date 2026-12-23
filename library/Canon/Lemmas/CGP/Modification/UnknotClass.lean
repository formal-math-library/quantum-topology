/-
The classes of the standing unknot and of its local modification in the 3-sphere.
-/
import Canon.Lemmas.CGP.Modification.CubeClass
import Canon.Lemmas.CGP.Modification.SphereClass
import Canon.Lemmas.CGP.Modification.UnknotDiagram
import Canon.Lemmas.RibbonGraph.SphereGraph

/-!
# The classes of the standing unknot and of its modification

The directions of the functions `CGP.StandingUnknot.curveFunction` map the complements of the
two graphs drawn in the 3-sphere to the circle; the pairs of the directions of the two curves,
and twice that of the circle, map them to the torus.  A class of the torus with the values `a`
and `b` on the two factors pulls back to classes with the values `a + b` on the meridians of the
unknot and of the kept arc, and `a`, `b` on the meridians of the two middle ribbons.

## Main definitions and results

* `CGP.torusPairClass a b`: the class of the torus.
* `CGP.StandingUnknot.circleMap`, `CGP.StandingUnknot.modifiedMap`: the two maps to the torus.
* `CGP.StandingUnknot.evalLoop_circle_of_isMeridian`,
  `CGP.StandingUnknot.evalLoop_modified_of_isMeridian`: the values on the meridians.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

section Pair

variable {A : Type*} [AddCommGroup A]

/-- The class of the torus with the values `a` and `b` on the loops around the two factors. -/
def torusPairClass (a b : A) : singularCohomologyB ℤ (Circle × Circle) A 1 :=
  singularCohomologyB.map ℤ A 1 (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))
      (circleValueClass A a) +
    singularCohomologyB.map ℤ A 1 (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))
      (circleValueClass A b)

/-- The value on a loop of the pull-back of the class of the torus. -/
theorem evalLoop_map_torusPairClass {X : Type} [TopologicalSpace X] (ℓ₁ ℓ₂ : C(X, Circle)) (a b : A)
    {x : X} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ A γ
        (singularCohomologyB.map ℤ A 1 (ℓ₁.prodMk ℓ₂) (torusPairClass a b)) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ℓ₁ x)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ₁.continuous)))) • a +
        Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ℓ₂ x)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ₂.continuous)))) • b := by
  rw [torusPairClass, map_add, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, map_add]
  exact congrArg₂ _ (evalLoop_map_circleValueClass ℓ₁ a γ) (evalLoop_map_circleValueClass ℓ₂ b γ)

end Pair

namespace StandingUnknot

/-- The extension by `1` of a function of space to the 3-sphere. -/
def sphereFunction (c : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  open Classical in if h : ∃ p, stereoCoords p = y then curveFunction c h.choose else 1

theorem sphereFunction_apply (c : ℝ) (p : ℝ × ℝ × ℝ) :
    sphereFunction c (stereoCoords p) = curveFunction c p := by
  have h : ∃ q, stereoCoords q = stereoCoords p := ⟨p, rfl⟩
  rw [sphereFunction, dif_pos h, injective_stereoCoords h.choose_spec]

theorem sphereFunction_eq_one {c : ℝ} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ stereoCoords '' Icc 0 1) : sphereFunction c y = 1 := by
  by_cases h : ∃ p, stereoCoords p = y
  · obtain ⟨p, rfl⟩ := h
    rw [sphereFunction_apply]
    exact curveFunction_eq_one_of_notMem fun hp => hy ⟨p, hp, rfl⟩
  · rw [sphereFunction, dif_neg h]

theorem continuous_sphereFunction (c : ℝ) : Continuous (sphereFunction c) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : ∃ p, stereoCoords p = y
  · obtain ⟨p, rfl⟩ := h
    rw [← isOpenEmbedding_stereoCoords.continuousAt_iff]
    exact ((continuous_curveFunction c).congr fun q =>
      (sphereFunction_apply c q).symm).continuousAt
  · have hK : IsCompact (stereoCoords '' Icc (0 : ℝ × ℝ × ℝ) 1) :=
      isCompact_Icc.image isOpenEmbedding_stereoCoords.continuous
    have hy : y ∈ (stereoCoords '' Icc (0 : ℝ × ℝ × ℝ) 1)ᶜ := fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
    refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact (sphereFunction_eq_one hz).symm

/-- Away from the image of the cube the functions on the 3-sphere agree. -/
theorem sphereFunction_eq_of_notMem {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ stereoCoords '' tubeImage) (c : ℝ) : sphereFunction c y = sphereFunction 0 y := by
  by_cases h : ∃ p, stereoCoords p = y
  · obtain ⟨p, rfl⟩ := h
    rw [sphereFunction_apply, sphereFunction_apply]
    exact curveFunction_eq_of_notMem (fun hp => hy ⟨p, hp, rfl⟩) c
  · rw [sphereFunction, sphereFunction, dif_neg h, dif_neg h]

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem strands_sphereGraph (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (sphereGraph Λ).strands = (Figure.image (𝓡 3) stereoCoords Λ.figure).1 := by
  show (Figure.image (𝓡 3)
    (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) Λ.figure).1 = _
  rw [stereoInv_coords_eq]
  rfl

theorem support_sphereGraph (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (sphereGraph Λ).support = stereoCoords '' Λ.support := by
  rw [sphereGraph_support, stereoInv_coords_eq]
  rfl

theorem zeros_circle (P : C) : ∀ y, sphereFunction 0 y = 0 →
    y ∈ (sphereGraph (circleDiagram P)).support := by
  intro y hy
  by_cases h : ∃ p, stereoCoords p = y
  · obtain ⟨p, rfl⟩ := h
    rw [sphereFunction_apply, curveFunction_zero_eq_zero_iff] at hy
    rw [support_sphereGraph, circleDiagram_support]
    exact mem_image_of_mem _ hy
  · rw [sphereFunction, dif_neg h] at hy
    exact absurd hy one_ne_zero

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

theorem zeros_modified {c : ℝ} (hc : c = -1 ∨ c = 1) : ∀ y, sphereFunction c y = 0 →
    y ∈ (sphereGraph (modifiedDiagram f g)).support := by
  intro y hy
  by_cases h : ∃ p, stereoCoords p = y
  · obtain ⟨p, rfl⟩ := h
    rw [sphereFunction_apply] at hy
    rw [support_sphereGraph]
    exact mem_image_of_mem _ (mem_support_modifiedDiagram f g hc hy)
  · rw [sphereFunction, dif_neg h] at hy
    exact absurd hy one_ne_zero

/-- Twice the direction of the function of the circle. -/
def circleMap (P : C) : C(↥((sphereGraph (circleDiagram P)).support)ᶜ, Circle × Circle) :=
  (direction (continuous_sphereFunction 0) (zeros_circle P)).prodMk
    (direction (continuous_sphereFunction 0) (zeros_circle P))

/-- The directions of the functions of the two curves. -/
def modifiedMap : C(↥((sphereGraph (modifiedDiagram f g)).support)ᶜ, Circle × Circle) :=
  (direction (continuous_sphereFunction (-1)) (zeros_modified f g (Or.inl rfl))).prodMk
    (direction (continuous_sphereFunction 1) (zeros_modified f g (Or.inr rfl)))

/-- A disc crossed at its centre along a curve of positive crossing winds once. -/
theorem winding_crossing {c : ℝ} {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : ∀ y, sphereFunction c y = 0 → y ∈ S)
    {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hN : IsOpen N) (hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ β N)
    (hβo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) β 0)
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    {p u v : ℝ × ℝ × ℝ} {k : ℝ} (hk : 0 < k) (hu : u = k • v)
    (hL : curveFunction c p = 0 ∧ ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (curveFunction c) L p ∧
      ∀ u₁ u₂, (L u₁).re * (L u₂).im - (L u₁).im * (L u₂).re = det3 u₁ u₂ v)
    (h0β : β 0 = stereoCoords p) {a : ℝ × ℝ × ℝ} (ha : 0 < a.2.2)
    (hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 a : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) stereoCoords p u)
    (μ : C(Circle, ↥Sᶜ)) (hμ : ∀ z : Circle,
      (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop μ).map
        (direction (continuous_sphereFunction c) hS).continuous))) =
      Multiplicative.ofAdd 1 := by
  obtain ⟨h0, L, hL, hdet⟩ := hL
  refine winding_disc_pos _ _ hN hdisc hβ hβo hmeet (isOrientedCube_stereoCoords.1 p)
    (isOrientedCube_stereoCoords.2.1 p)
    (Filter.Eventually.of_forall fun q => sphereFunction_apply c q) h0 hL
    (κ := 1 / k) (one_div_pos.2 hk) ?_ h0β ha hτ μ hμ
  intro u₁ u₂
  rw [hdet, hu]
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp

variable {A : Type*} [AddCommGroup A] (a b : A)

/-- The class of the complement of the unknot takes `a + b` on its meridians. -/
theorem evalLoop_circle_of_isMeridian (P : C) {e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {μ : C(Circle, ↥((sphereGraph (circleDiagram P)).support)ᶜ)}
    (hμ : (sphereGraph (circleDiagram P)).IsMeridian e μ) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ)
      (singularCohomologyB.map ℤ A 1 (circleMap P) (torusPairClass a b)) = a + b := by
  rw [circleMap, evalLoop_map_torusPairClass]
  obtain ⟨N, β, hN, hdisc, hβ, -, hβo, hmeet, ⟨X', τ, ν, -, -, hτpos, hstrand⟩, hμz⟩ := hμ
  rw [strands_sphereGraph, circleDiagram_figure] at hstrand
  obtain ⟨z, hz, hzeq⟩ := hstrand
  obtain ⟨h0β, hvec⟩ := eq_of_sigma_tangent_eq hzeq
  obtain ⟨p, hp, k, hk, _, _, _, rfl⟩ := hz
  have hw := winding_crossing (zeros_circle P) hN hdisc hβ
    (hβo 0 (hdisc 0 (by simp))) hmeet hk rfl
    (exists_hasFDerivAt_arc (c := 0) (by simp) (Or.inr ⟨rfl, hp⟩)) h0β.symm hτpos
    (congrArg Prod.fst hvec).symm μ hμz
  rw [hw, toAdd_ofAdd, one_zsmul, one_zsmul]

/-- **The values of the class of the modified unknot on meridians**: `a + b` at the colour `P`,
`a` at `V` and `b` at `W`. -/
theorem evalLoop_modified_of_isMeridian {X : C}
    {e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {μ : C(Circle, ↥((sphereGraph (modifiedDiagram f g)).support)ᶜ)}
    (he : (sphereGraph (modifiedDiagram f g)).IsEdge e X)
    (hμ : (sphereGraph (modifiedDiagram f g)).IsMeridian e μ) :
    (X = P ∧ singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ)
        (singularCohomologyB.map ℤ A 1 (modifiedMap f g) (torusPairClass a b)) = a + b) ∨
      (X = V ∧ singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ)
        (singularCohomologyB.map ℤ A 1 (modifiedMap f g) (torusPairClass a b)) = a) ∨
      (X = W ∧ singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ)
        (singularCohomologyB.map ℤ A 1 (modifiedMap f g) (torusPairClass a b)) = b) := by
  rw [modifiedMap, evalLoop_map_torusPairClass]
  obtain ⟨N, β, hN, hdisc, hβ, -, hβo, hmeet, ⟨X', τ, ν, he', -, hτpos, hstrand⟩, hμz⟩ := hμ
  obtain rfl : X = X' := InManifold.IsEdge.colour_eq he he'
  have hβ0 := hβo 0 (hdisc 0 (by simp))
  rw [strands_sphereGraph] at hstrand
  obtain ⟨z, hz, hzeq⟩ := hstrand
  obtain ⟨h0β, hvec⟩ := eq_of_sigma_tangent_eq hzeq
  have hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 τ : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) stereoCoords z.1 z.2.1 := (congrArg Prod.fst hvec).symm
  have hX : z.2.2.2 = X := congrArg (fun t => t.2.2) hvec
  rw [modifiedDiagram_figure_fst] at hz
  rcases hz with ⟨p, hp, k, hk, _, _, _, rfl⟩ | ⟨p, hp, k, hk, _, _, _, rfl⟩ |
    ⟨p, hp, k, hk, _, _, _, rfl⟩
  · refine Or.inl ⟨hX.symm, ?_⟩
    rw [winding_crossing (zeros_modified f g (Or.inl rfl)) hN hdisc hβ hβ0 hmeet hk rfl
        (exists_hasFDerivAt_arc (by simp) (Or.inl hp)) h0β.symm hτpos hτ μ hμz,
      winding_crossing (zeros_modified f g (Or.inr rfl)) hN hdisc hβ hβ0 hmeet hk rfl
        (exists_hasFDerivAt_arc (by simp) (Or.inl hp)) h0β.symm hτpos hτ μ hμz,
      toAdd_ofAdd, one_zsmul, one_zsmul]
  · obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
    refine Or.inr (Or.inl ⟨hX.symm, ?_⟩)
    rw [winding_crossing (zeros_modified f g (Or.inl rfl)) hN hdisc hβ hβ0 hmeet hk rfl
        (exists_hasFDerivAt_curve (by simp) ht) h0β.symm hτpos hτ μ hμz,
      winding_disc_of_ne_zero (continuous_sphereFunction 1) (zeros_modified f g (Or.inr rfl))
        hdisc hβ.continuousOn hmeet (by
          rw [← h0β, sphereFunction_apply]
          exact curveFunction_tube_line_ne_zero (by simp) (by simp) (by norm_num) ht) μ hμz,
      toAdd_ofAdd, toAdd_ofAdd, one_zsmul, zero_zsmul, add_zero]
  · obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
    refine Or.inr (Or.inr ⟨hX.symm, ?_⟩)
    rw [winding_crossing (zeros_modified f g (Or.inr rfl)) hN hdisc hβ hβ0 hmeet hk rfl
        (exists_hasFDerivAt_curve (by simp) ht) h0β.symm hτpos hτ μ hμz,
      winding_disc_of_ne_zero (continuous_sphereFunction (-1)) (zeros_modified f g (Or.inl rfl))
        hdisc hβ.continuousOn hmeet (by
          rw [← h0β, sphereFunction_apply]
          exact curveFunction_tube_line_ne_zero (by simp) (by simp) (by norm_num) ht) μ hμz,
      toAdd_ofAdd, toAdd_ofAdd, one_zsmul, zero_zsmul, zero_add]

end Graphs

end StandingUnknot

end CGP
