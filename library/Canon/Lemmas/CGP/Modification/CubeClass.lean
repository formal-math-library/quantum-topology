/-
The class of the complement of a modified graph drawn in a coordinate cube.
-/
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.CGP.Modification.Bigon
import Canon.Lemmas.CGP.Modification.DiscWinding
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.Lemmas.Skein.RibbonSkein.Sphere

/-!
# The class of the complement of a modified graph in a coordinate cube

Let a closed expression `A ≫ Γ ≫ B` in elementary graphs be drawn in an oriented 3-manifold
through an oriented coordinate cube `φ` which is an open embedding of space, where `Γ` is the
graph of a local modification (`RibbonDiagramB.bigon`).  The function `CGP.bigonFunction`, read
in the slab of the cube where `Γ` is drawn, extends by `1` to a continuous complex function on
the manifold whose zeros are points of the graph.  Its direction is a map of the complement of
the graph to the circle, and pulls the class of the circle with the value `a` back to a class of
the complement, which takes the value `a` on the meridians of the ribbon coloured `V`, the value
`-a` on those of the ribbon coloured `W` and the value `0` on all the other meridians.

## Main definitions and results

* `CGP.cubeFunction φ`: the function on the manifold.
* `CGP.circleValueClass A a`: the class of the circle with the value `a` on the loop that runs
  once around it.
* `CGP.bigonGraph`, `CGP.bigonDirection`: the graph and the direction of the function.
* `CGP.winding_bigonDirection_of_isMeridian`: the winding numbers of the meridians.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- The map of space that undoes `RibbonSkein.slab`: the height `t` becomes `4 t - 2`. -/
def unslab (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 4 * p.2.2 - 2)

/-- The map `unslab` undoes the map `slab`. -/
theorem unslab_slab (q : ℝ × ℝ × ℝ) : unslab (slab q) = q := by
  rw [slab_apply, unslab]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 4 * (1 / 2 + q.2.2 / 4) - 2 = q.2.2
  ring

/-- The map `slab` undoes the map `unslab`. -/
theorem slab_unslab (p : ℝ × ℝ × ℝ) : slab (unslab p) = p := by
  rw [slab_apply, unslab]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 1 / 2 + (4 * p.2.2 - 2) / 4 = p.2.2
  ring

/-- The derivative of `CGP.unslab`: heights are multiplied by `4`. -/
def unslabL : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((4 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The linear map `unslabL` keeps the first two coordinates and multiplies the height by `4`. -/
theorem unslabL_apply (v : ℝ × ℝ × ℝ) : unslabL v = (v.1, v.2.1, 4 * v.2.2) :=
  rfl

/-- The map `unslab` is differentiable at every point, with derivative `unslabL`. -/
theorem hasFDerivAt_unslab (p : ℝ × ℝ × ℝ) : HasFDerivAt unslab unslabL p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  exact h1.prodMk (h2.prodMk ((h3.const_mul 4).sub_const 2))

/-- The function `CGP.bigonFunction` read in the slab `1 / 2 ≤ t ≤ 3 / 4` of the cube. -/
def slabFunction (p : ℝ × ℝ × ℝ) : ℂ :=
  bigonFunction (unslab p)

/-- On the slab the function `slabFunction` is the function `bigonFunction` of the cube. -/
theorem slabFunction_slab (q : ℝ × ℝ × ℝ) : slabFunction (slab q) = bigonFunction q := by
  rw [slabFunction, unslab_slab]

/-- The function `slabFunction` is continuous. -/
theorem continuous_slabFunction : Continuous slabFunction :=
  continuous_bigonFunction.comp (by unfold unslab; fun_prop)

/-- Outside the slab of the cube the function is `1`. -/
theorem slabFunction_eq_one {p : ℝ × ℝ × ℝ} (hp : p ∉ slab '' Icc 0 1) : slabFunction p = 1 := by
  refine bigonFunction_eq_one_of_notMem_openCube fun h => hp ⟨unslab p, ?_, slab_unslab p⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact mem_Icc_space_iff.2 ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩, ⟨h3.1.le, h3.2.le⟩⟩

section Class

variable (A : Type*) [AddCommGroup A]

/-- The class of `H¹(S¹; A)` which takes the value `a` on the loop that runs once
counterclockwise around the circle. -/
def circleValueClass (a : A) : singularCohomologyB ℤ Circle A 1 :=
  relativeCohomology.forget ℤ Circle A ∅ 1
    (windingClass ℤ (ContinuousMap.id Circle) ∅ subsingleton_empty a)

variable {A}

/-- The value on a loop of the pull-back of the class of the circle along a map `ℓ` to the
circle is the winding number of the image of the loop times `a`. -/
theorem evalLoop_map_circleValueClass {X : Type} [TopologicalSpace X] (ℓ : C(X, Circle)) (a : A)
    {x : X} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ A γ (singularCohomologyB.map ℤ A 1 ℓ (circleValueClass A a)) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ℓ x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous)))) • a := by
  rw [singularCohomologyB.evalLoop_map, circleValueClass, singularCohomologyB.evalLoop_forget,
    evalLoop_windingClass]
  rfl

/-- The pull-back of the class of the circle along a constant map is zero. -/
theorem map_const_circleValueClass {X : Type} [TopologicalSpace X] (z : Circle) (a : A) :
    singularCohomologyB.map ℤ A 1 (ContinuousMap.const X z) (circleValueClass A a) = 0 := by
  rw [singularCohomologyB.map_const ℤ A one_ne_zero, LinearMap.zero_apply]

end Class

section Sigma

variable {C : Type u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Two equal coloured points of a manifold with tangent and framing vectors have the same
point, the same vectors and the same colour. -/
theorem eq_of_sigma_tangent_eq {x y : M} {a : TangentSpace I x × TangentSpace I x × C}
    {b : TangentSpace I y × TangentSpace I y × C}
    (h : (⟨x, a⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) = ⟨y, b⟩) :
    x = y ∧ (a : E × E × C) = b := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
  exact ⟨rfl, eq_of_heq h2⟩

end Sigma

section Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {φ : ℝ × ℝ × ℝ → M}

/-- The function on the manifold which is `CGP.slabFunction` through the inverse stereographic
projection, and `1` at the pole. -/
def cubeFunction (φ : ℝ × ℝ × ℝ → M) (y : M) : ℂ :=
  open Classical in if h : ∃ p, φ p = y then slabFunction h.choose else 1

omit [TopologicalSpace M] [T2Space M] in
/-- Through the coordinate cube the function on the manifold is `slabFunction`. -/
theorem cubeFunction_apply (hφ : Function.Injective φ) (p : ℝ × ℝ × ℝ) :
    cubeFunction φ (φ p) = slabFunction p := by
  have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
  rw [cubeFunction, dif_pos h, hφ h.choose_spec]

omit [TopologicalSpace M] [T2Space M] in
/-- Outside the image of the slab of the cube the function on the manifold is `1`. -/
theorem cubeFunction_eq_one (hφ : Function.Injective φ) {y : M}
    (hy : y ∉ φ '' (slab '' Icc 0 1)) : cubeFunction φ y = 1 := by
  by_cases h : ∃ p, φ p = y
  · obtain ⟨p, rfl⟩ := h
    rw [cubeFunction_apply hφ]
    exact slabFunction_eq_one fun hp => hy ⟨p, hp, rfl⟩
  · rw [cubeFunction, dif_neg h]

variable (hφ : Topology.IsOpenEmbedding φ)

include hφ

/-- The function on the manifold is continuous. -/
theorem continuous_cubeFunction : Continuous (cubeFunction φ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : ∃ p, φ p = y
  · obtain ⟨p, rfl⟩ := h
    rw [← hφ.continuousAt_iff]
    exact (continuous_slabFunction.congr fun q =>
      (cubeFunction_apply hφ.injective q).symm).continuousAt
  · have hK : IsCompact (φ '' (slab '' Icc 0 1)) :=
      ((isCompact_Icc.image (by unfold slab squeeze; fun_prop)).image
        hφ.continuous)
    have hy : y ∈ (φ '' (slab '' Icc 0 1))ᶜ := fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
    refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact (cubeFunction_eq_one hφ.injective hz).symm

variable (hc : IsOrientedCube o φ)

include hc

/-- **The ribbon coloured `V` is crossed positively.**  Along the boundary of a disc that the
ribbon `y = 1 / 2 - w(t)` of `Γ`, drawn in the manifold, crosses from below to above at its
centre, the direction of `CGP.cubeFunction φ` winds once in the positive sense. -/
theorem winding_cubeFunction_left {S : Set (M)}
    (hS : ∀ y, cubeFunction φ y = 0 → y ∈ S)
    {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → M}
    (hN : IsOpen N) (hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ β N)
    (hβo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o β 0)
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3))
    {p u : ℝ × ℝ × ℝ} (hp : p = slab (1 / 2, 1 / 2 - bigonWidth t, t))
    {σ : ℝ} (hσ : 0 < σ) (hu : u = squeezeL (squeezeL (σ • ((0 : ℝ), -bigonSlope t, (1 : ℝ)))))
    (h0β : β 0 = φ p) {a : ℝ × ℝ × ℝ} (ha : 0 < a.2.2)
    (hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0 a : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) φ p u)
    (μ : C(Circle, ↥Sᶜ)) (hμ : ∀ z : Circle,
      (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop μ).map (direction (continuous_cubeFunction hφ) hS).continuous))) =
        Multiplicative.ofAdd 1 := by
  subst hp hu
  have hw := (bigonWidth_mem t).1
  have hL : HasFDerivAt slabFunction ((bigonDerivLeft t).comp unslabL)
      (slab (1 / 2, 1 / 2 - bigonWidth t, t)) := by
    have h := hasFDerivAt_bigonFunction_left ht
    rw [← unslab_slab (1 / 2, 1 / 2 - bigonWidth t, t)] at h
    exact h.comp _ (hasFDerivAt_unslab _)
  refine winding_disc_pos _ _ hN hdisc hβ hβo hmeet
    (hc.1 _) (hc.2.1 _)
    (Filter.Eventually.of_forall (cubeFunction_apply hφ.injective)) ?_ hL
    (κ := 64 * bigonWidth t / σ) (div_pos (by linarith) hσ) ?_ h0β ha hτ μ hμ
  · rw [slabFunction_slab, bigonFunction_eq_zero_iff]
    refine ⟨rfl, ?_⟩
    rw [bigonCap_of_mem ht]
    ring
  · intro u₁ u₂
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, bigonDerivLeft_det]
    simp only [det3, unslabL_apply, squeezeL_apply, Prod.smul_mk, smul_eq_mul]
    field_simp
    ring

/-- **The ribbon coloured `W` is crossed negatively.**  Along the boundary of a disc that the
ribbon `y = 1 / 2 + w(t)` of `Γ`, drawn in the manifold, crosses from below to above at its
centre, the direction of `CGP.cubeFunction φ` winds once in the negative sense. -/
theorem winding_cubeFunction_right {S : Set (M)}
    (hS : ∀ y, cubeFunction φ y = 0 → y ∈ S)
    {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → M}
    (hN : IsOpen N) (hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ β N)
    (hβo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o β 0)
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3))
    {p u : ℝ × ℝ × ℝ} (hp : p = slab (1 / 2, 1 / 2 + bigonWidth t, t))
    {σ : ℝ} (hσ : 0 < σ) (hu : u = squeezeL (squeezeL (σ • ((0 : ℝ), bigonSlope t, (1 : ℝ)))))
    (h0β : β 0 = φ p) {a : ℝ × ℝ × ℝ} (ha : 0 < a.2.2)
    (hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0 a : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) φ p u)
    (μ : C(Circle, ↥Sᶜ)) (hμ : ∀ z : Circle,
      (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop μ).map (direction (continuous_cubeFunction hφ) hS).continuous))) =
        Multiplicative.ofAdd (-1) := by
  subst hp hu
  have hw := (bigonWidth_mem t).1
  have hL : HasFDerivAt slabFunction ((bigonDerivRight t).comp unslabL)
      (slab (1 / 2, 1 / 2 + bigonWidth t, t)) := by
    have h := hasFDerivAt_bigonFunction_right ht
    rw [← unslab_slab (1 / 2, 1 / 2 + bigonWidth t, t)] at h
    exact h.comp _ (hasFDerivAt_unslab _)
  refine winding_disc_neg _ _ hN hdisc hβ hβo hmeet
    (hc.1 _) (hc.2.1 _)
    (Filter.Eventually.of_forall (cubeFunction_apply hφ.injective)) ?_ hL
    (κ := -(64 * bigonWidth t / σ)) (neg_neg_of_pos (div_pos (by linarith) hσ)) ?_ h0β ha hτ μ hμ
  · rw [slabFunction_slab, bigonFunction_eq_zero_iff]
    refine ⟨rfl, ?_⟩
    rw [bigonCap_of_mem ht]
    ring
  · intro u₁ u₂
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, bigonDerivRight_det]
    simp only [det3, unslabL_apply, squeezeL_apply, Prod.smul_mk, smul_eq_mul]
    field_simp
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)
  (A : RibbonDiagramB C FreeMonoidalCategory.unit (FreeMonoidalCategory.of (P, true)))
  (B : RibbonDiagramB C (FreeMonoidalCategory.of (P, true)) FreeMonoidalCategory.unit)

omit hφ in
/-- The graph drawn in the manifold by the closed expression `A ≫ Γ ≫ B`, where `Γ` is the graph
of a local modification. -/
def bigonGraph : InManifold C o :=
  cubeGraph hc (A.comp ((RibbonDiagramB.bigon f g).comp B))

omit [CompleteSpace E] [T2Space M] in
/-- The zeros of the function on the manifold are points of the graph. -/
theorem mem_support_of_cubeFunction_eq_zero {y : M}
    (hy : cubeFunction φ y = 0) : y ∈ (bigonGraph hc f g A B).support := by
  by_cases h : y ∈ φ '' (slab '' Icc 0 1)
  swap
  · rw [cubeFunction_eq_one hφ.injective h] at hy
    exact absurd hy one_ne_zero
  obtain ⟨_, ⟨q, -, rfl⟩, rfl⟩ := h
  rw [cubeFunction_apply hφ.injective, slabFunction_slab] at hy
  have hmem := mem_figure_bigon_of_bigonFunction_eq_zero f g hy
  have hslab : slab q ∈ Prod.fst '' ((RibbonDiagramB.bigon f g).figure.map slab).1 ∪
      ⋃ w ∈ ((RibbonDiagramB.bigon f g).figure.map slab).2, range w.1 := by
    rw [Figure.image_fst_union_iUnion_range_map]
    exact mem_image_of_mem _ hmem
  rw [InManifold.support_eq_figure]
  show φ (slab q) ∈ Sigma.fst '' (bigonGraph hc f g A B).figure.1 ∪
    ⋃ w ∈ (bigonGraph hc f g A B).figure.2, range w.1
  rw [bigonGraph, figure_cubeGraph, Figure.image_fst_union_iUnion_range,
    RibbonDiagramB.figure_comp_comp]
  refine mem_image_of_mem _ ?_
  rcases hslab with h | h
  · exact Or.inl (image_mono subset_union_right h)
  · obtain ⟨w, hw, hq⟩ := mem_iUnion₂.1 h
    exact Or.inr (mem_iUnion₂.2 ⟨w, Or.inr hw, hq⟩)

/-- The direction of the function on the manifold, a map of the complement of the graph to the
circle. -/
def bigonDirection : C(↥((bigonGraph hc f g A B).support)ᶜ, Circle) :=
  direction (continuous_cubeFunction hφ) fun _ => mem_support_of_cubeFunction_eq_zero hφ hc f g A B

omit [CompleteSpace E] in
/-- Where the function on the manifold is `1`, its direction is `1`. -/
theorem bigonDirection_eq_one {y : ↥((bigonGraph hc f g A B).support)ᶜ}
    (hy : cubeFunction φ y = 1) : bigonDirection hφ hc f g A B y = 1 := by
  have h0 : cubeFunction φ y ≠ 0 := by
    rw [hy]
    exact one_ne_zero
  refine Circle.ext ?_
  show (Circle.unitVector (cubeFunction φ y) h0 : ℂ) = 1
  rw [Circle.coe_unitVector, hy]
  simp

/-- **The meridians of the modified graph.**  Along a meridian of an edge of the graph coloured
`X`, the direction of the function winds once in the positive sense and `X = V`, or once in the
negative sense and `X = W`, or it does not wind and `X` is `P` or the colour of a ribbon of `A`
or of `B`. -/
theorem winding_bigonDirection_of_isMeridian {X : C} {e : Set M}
    {μ : C(Circle, ↥((bigonGraph hc f g A B).support)ᶜ)}
    (he : (bigonGraph hc f g A B).IsEdge e X) (hμ : (bigonGraph hc f g A B).IsMeridian e μ) :
    ((X = P ∨ (∃ z ∈ A.figure.1, z.2.2.2 = X) ∨ ∃ z ∈ B.figure.1, z.2.2.2 = X) ∧
      Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop μ).map (bigonDirection hφ hc f g A B).continuous))) =
          Multiplicative.ofAdd 0) ∨
    (X = V ∧
      Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop μ).map (bigonDirection hφ hc f g A B).continuous))) =
          Multiplicative.ofAdd 1) ∨
    (X = W ∧
      Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop μ).map (bigonDirection hφ hc f g A B).continuous))) =
          Multiplicative.ofAdd (-1)) := by
  obtain ⟨N, β, hN, hdisc, hβ, -, hβo, hmeet, ⟨X', a, ν, he', -, ha, hstrand⟩, hμz⟩ := hμ
  obtain rfl : X = X' := InManifold.IsEdge.colour_eq he he'
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (by simp)
  have hfig : (bigonGraph hc f g A B).strands =
      (Figure.image 𝓘(ℝ, E) φ
        (A.comp ((RibbonDiagramB.bigon f g).comp B)).figure).1 :=
    congrArg Prod.fst (figure_cubeGraph _ _)
  rw [hfig, RibbonDiagramB.figure_comp_comp] at hstrand
  obtain ⟨z, hz, hzeq⟩ := hstrand
  obtain ⟨h0β, hvec⟩ := eq_of_sigma_tangent_eq hzeq
  have hX : z.2.2.2 = X := congrArg (fun t => t.2.2) hvec
  have hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) φ z.1 z.2.1 : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0 a := congrArg Prod.fst hvec
  have hst : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
  have hsf : Differentiable ℝ (squeeze false) :=
    (contDiff_squeeze false).differentiable (by simp)
  -- the point lies on `Γ`, or outside the slab on `A` or on `B`
  have key : z ∈ (((RibbonDiagramB.bigon f g).figure.map (squeeze false)).map (squeeze true)).1 ∨
      (z.1 ∉ slab '' Icc 0 1 ∧
        z ∈ (A.figure.map (squeeze false) ⊔ (B.figure.map (squeeze true)).map (squeeze true)).1) := by
    have hslab : ((RibbonDiagramB.bigon f g).figure.map (squeeze false)).map (squeeze true) =
        (RibbonDiagramB.bigon f g).figure.map slab := Figure.map_map hsf hst _
    rw [hslab]
    rcases hz with hz | hz
    · by_cases hs : z.1 ∈ slab '' Icc 0 1
      · exact Or.inl ((RibbonDiagramB.stack_outer A B).2.2.1 _ z hz hs)
      · exact Or.inr ⟨hs, hz⟩
    · exact Or.inl hz
  rcases key with hz | ⟨hs, hz⟩
  · rw [Figure.map_squeeze, Figure.map_squeeze] at hz
    obtain ⟨z₁, ⟨z₀, hz₀, hz₁⟩, hzz⟩ := hz
    have hp : z.1 = slab z₀.1 := by
      rw [← hzz, ← hz₁]
      rfl
    have hu : z.2.1 = squeezeL (squeezeL z₀.2.1) := by
      rw [← hzz, ← hz₁]
    have hcolX : z₀.2.2.2 = X := by
      rw [← hX, ← hzz, ← hz₁]
    rcases mem_figure_bigon f g hz₀ with ⟨hcol, t, ht, hpt⟩ | ⟨hcol, t, ht, hpt, σ, hσ, htan⟩ |
      ⟨hcol, t, ht, hpt, σ, hσ, htan⟩
    · -- a point of the ends coloured `P`: the function does not vanish
      refine Or.inl ⟨Or.inl (hcolX.symm.trans hcol), ?_⟩
      refine winding_disc_of_ne_zero _ _ hdisc hβ.continuousOn hmeet ?_ μ hμz
      rw [← h0β, cubeFunction_apply hφ.injective, hp, slabFunction_slab, hpt]
      exact bigonFunction_axis_ne_zero ht
    · -- a point of the ribbon coloured `V`
      rw [hpt] at hp
      rw [htan] at hu
      exact Or.inr (Or.inl ⟨hcolX.symm.trans hcol, winding_cubeFunction_left hφ hc _ hN hdisc hβ
        (hβo 0 h0N) hmeet ht hp hσ hu h0β.symm ha hτ.symm μ hμz⟩)
    · -- a point of the ribbon coloured `W`
      rw [hpt] at hp
      rw [htan] at hu
      exact Or.inr (Or.inr ⟨hcolX.symm.trans hcol, winding_cubeFunction_right hφ hc _ hN hdisc hβ
        (hβo 0 h0N) hmeet ht hp hσ hu h0β.symm ha hτ.symm μ hμz⟩)
  · -- a point of `A` or of `B` outside the slab: the function is `1`
    refine Or.inl ⟨Or.inr ?_, ?_⟩
    · rcases hz with hz | hz
      · obtain ⟨z', hz', rfl⟩ := hz
        exact Or.inl ⟨z', hz', hX⟩
      · obtain ⟨_, ⟨z', hz', rfl⟩, rfl⟩ := hz
        exact Or.inr ⟨z', hz', hX⟩
    · refine winding_disc_of_ne_zero _ _ hdisc hβ.continuousOn hmeet ?_ μ hμz
      rw [← h0β, cubeFunction_apply hφ.injective, slabFunction_eq_one hs]
      exact one_ne_zero

end Cube

end CGP
