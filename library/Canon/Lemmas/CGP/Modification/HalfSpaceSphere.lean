/-
The graph of a local modification in the 3-sphere charted over the half-space, and its class.
-/
import Canon.Lemmas.CGP.Modification.Colours
import Canon.Lemmas.CGP.Modification.Parts
import Canon.Lemmas.CGP.Modification.SphereClass
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.CGP.HalfSpaceStereo
import Canon.Lemmas.CGP.Modification.CubeClass

/-!
# The modified graph in the 3-sphere charted over the half-space

Let `P`, `W` be weight modules of the unrolled quantum group, `α` a complex number, and
`f : P → V_α ⊗ W`, `g : V_α ⊗ W → P` morphisms.  Let `A ≫ Γ ≫ B` be a closed expression in
elementary graphs, where `Γ` is the coupon `g` on top of the coupon `f`, drawn in the 3-sphere
charted over the half-space by the inverse stereographic projection.  When `P` and the colours of
`A` and `B` are homogeneous of degree `0` and `W` of the degree opposite to that of `V_α`, the
class of the direction of `CGP.cubeFunction`, carried to the half-space chart, is compatible
with this graph, vanishes away from the cube in which `Γ` is drawn, and takes on closed curves
the integer multiples of the degree `α + r - 1` of `V_α`.

## Main results

* `CGP.exists_isTripleDiffeomorphism_map`: a diffeomorphism that carries a graph onto another
  one is a diffeomorphism of triples for the pull-backs of a class along a map of the
  complement of the first graph and along its transport to the complement of the second.
* `CGP.isCompatible_bigonGraph`: the class of the modified graph is compatible.
* `CGP.exists_isCompatible_halfSpaceSphere`: the class of the modified graph in the 3-sphere
  charted over the half-space.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
  QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

section Transport

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {G : Type*} [AddCommGroup G] {Y : Type} [TopologicalSpace Y]

/-- **Transport of a pulled-back class.**  Let an orientation-preserving diffeomorphism `ψ`
carry the ribbon graph `T` onto the ribbon graph `T'`, and let `ℓ` be a map of the complement of
`T` to a space `Y`.  Then `ℓ ∘ ψ⁻¹` is a map `ℓ'` of the complement of `T'` to `Y`, and `ψ` is a
diffeomorphism of triples from `T` with the pull-back along `ℓ` of a class of `Y` to `T'` with
the pull-back of the same class along `ℓ'`. -/
theorem exists_isTripleDiffeomorphism_map (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ)
    {T : InManifold C o} {T' : InManifold C o'} (hC : T.Carries ψ T')
    (ℓ : C(↥(T.support)ᶜ, Y)) (c : singularCohomologyB ℤ Y G 1) :
    ∃ ℓ' : C(↥(T'.support)ᶜ, Y),
      (∀ y : ↥(T'.support)ᶜ, ∃ hy : ψ.symm y ∈ (T.support)ᶜ, ℓ' y = ℓ ⟨ψ.symm y, hy⟩) ∧
        IsTripleDiffeomorphism ψ T (singularCohomologyB.map ℤ G 1 ℓ c) T'
          (singularCohomologyB.map ℤ G 1 ℓ' c) := by
  have hsupp : ψ '' T.support = T'.support := hC.image_support
  have hm : MapsTo ψ (T.support)ᶜ (T'.support)ᶜ := by
    intro x hx hx'
    rw [← hsupp] at hx'
    obtain ⟨x', hx', he⟩ := hx'
    exact hx (ψ.injective he ▸ hx')
  have hm' : MapsTo ψ.symm (T'.support)ᶜ (T.support)ᶜ := by
    intro y hy hy'
    exact hy (hsupp ▸ ⟨ψ.symm y, hy', ψ.apply_symm_apply y⟩)
  refine ⟨ℓ.comp ⟨hm'.restrict ψ.symm _ _,
    (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun y => ⟨hm' y.2, rfl⟩, hψ,
    hC, hm, ?_⟩
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  congr 2
  ext x
  exact congrArg ℓ (Subtype.ext (ψ.symm_apply_apply x))

end Transport

variable {r : ℕ} [NeZero r]

variable {P W : WeightModuleB r} {α : ℂ} (f : P ⟶ typicalModule r α ⊗ W)
  (g : typicalModule r α ⊗ W ⟶ P)
  (A : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit
    (FreeMonoidalCategory.of (P, true)))
  (B : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (P, true))
    FreeMonoidalCategory.unit)

/-- **The class of the modified graph is compatible**, in an oriented 3-manifold with a
coordinate cube which is an open embedding of space: the ribbon coloured `V_α` has the degree
`α + r - 1` of `V_α`, the ribbon coloured `W` the opposite degree, and all the other ribbons the
degree `0`. -/
theorem isCompatible_bigonGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M} {φ : ℝ × ℝ × ℝ → M}
    (hφ : Topology.IsOpenEmbedding φ) (hc : IsOrientedCube o φ)
    (hP : WeightModuleB.hasDegree r 0 P)
    (hW : WeightModuleB.hasDegree r
      (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W)
    (hA : ∀ z ∈ A.figure.1, WeightModuleB.hasDegree r 0 z.2.2.2)
    (hB : ∀ z ∈ B.figure.1, WeightModuleB.hasDegree r 0 z.2.2.2) :
    IsCompatible r (bigonGraph hc f g A B)
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (bigonDirection hφ hc f g A B)
        (circleValueClass (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) := by
  intro e X he μ hμ
  rw [evalLoop_map_circleValueClass]
  rcases winding_bigonDirection_of_isMeridian hφ hc f g A B he hμ with
    ⟨hX, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · rw [hw, toAdd_ofAdd, zero_zsmul]
    rcases hX with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    exacts [hP, hA z hz, hB z hz]
  · rw [hw, toAdd_ofAdd, one_zsmul]
    exact (hasDegree_typicalModule_iff r α _).2 rfl
  · rw [hw, toAdd_ofAdd, neg_zsmul, one_zsmul]
    exact hW

/-- **The class of the modified graph**, in the 3-sphere charted over the half-space.  The graph
drawn by `A ≫ Γ ≫ B` carries a class which is compatible, whose restriction to the complement of
any set that contains the cube in which `Γ` is drawn is zero, and whose values on closed curves
are integer multiples of the degree `α + r - 1` of `V_α`. -/
theorem exists_isCompatible_halfSpaceSphere (hP : WeightModuleB.hasDegree r 0 P)
    (hW : WeightModuleB.hasDegree r
      (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W)
    (hA : ∀ z ∈ A.figure.1, WeightModuleB.hasDegree r 0 z.2.2.2)
    (hB : ∀ z ∈ B.figure.1, WeightModuleB.hasDegree r 0 z.2.2.2) :
    ∃ w' : singularCohomologyB ℤ
        ↥((cubeGraph isOrientedCube_halfSpaceStereo
          (A.comp ((RibbonDiagramB.bigon f g).comp B))).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsCompatible r (cubeGraph isOrientedCube_halfSpaceStereo
        (A.comp ((RibbonDiagramB.bigon f g).comp B))) w' ∧
      (∀ (S : Set (Manifold.OverHalfSpace 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
          (ι' : C(↥Sᶜ, ↥((cubeGraph isOrientedCube_halfSpaceStereo
            (A.comp ((RibbonDiagramB.bigon f g).comp B))).support)ᶜ)),
        (halfSpaceStereo ∘ slab) '' Icc 0 1 ⊆ S → (∀ y, (ι' y).1 = y.1) →
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' w' = 0) ∧
      ∀ (y : ↥((cubeGraph isOrientedCube_halfSpaceStereo
          (A.comp ((RibbonDiagramB.bigon f g).comp B))).support)ᶜ) (γ : Path y y),
        ∃ k : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w' =
          k • ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have hψ := preserves_diffeomorph_overHalfSpace_sphere
  -- the modified graph is the image of the graph drawn in the 3-sphere
  have hC : (bigonGraph isOrientedCube_stereoCoords f g A B).Carries
      (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (cubeGraph isOrientedCube_halfSpaceStereo
        (A.comp ((RibbonDiagramB.bigon f g).comp B))) := by
    have h := cubeGraph_comp_diffeomorph isOrientedCube_stereoCoords _ hψ
      (A.comp ((RibbonDiagramB.bigon f g).comp B))
    rw [show cubeGraph isOrientedCube_halfSpaceStereo
      (A.comp ((RibbonDiagramB.bigon f g).comp B)) = _ from h]
    exact InManifold.carries_mapDiffeomorph _ _ hψ
  obtain ⟨ℓ', hℓ', htriple⟩ := exists_isTripleDiffeomorphism_map _ hψ hC (bigonDirection isOpenEmbedding_stereoCoords isOrientedCube_stereoCoords f g A B)
    (circleValueClass (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
  refine ⟨singularCohomologyB.map ℤ _ 1 ℓ' (circleValueClass _ _),
    htriple.isCompatible_iff.2 (isCompatible_bigonGraph f g A B isOpenEmbedding_stereoCoords
      isOrientedCube_stereoCoords hP hW hA hB),
    fun S ι' hS hι' => ?_, fun y γ => ⟨_, evalLoop_map_circleValueClass ℓ' _ γ⟩⟩
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  have hconst : ∀ y, ℓ'.comp ι' y = 1 := by
    intro y
    obtain ⟨hy, he⟩ := hℓ' (ι' y)
    rw [ContinuousMap.comp_apply]
    refine he.trans (bigonDirection_eq_one isOpenEmbedding_stereoCoords
      isOrientedCube_stereoCoords f g A B (cubeFunction_eq_one injective_stereoCoords ?_))
    rintro ⟨_, ⟨q, hq, rfl⟩, hqe⟩
    refine y.2 (hS ⟨q, hq, ?_⟩)
    show Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
      (stereoCoords (slab q)) = y.1
    rw [hqe, Diffeomorph.apply_symm_apply]
    exact hι' y
  rw [show ℓ'.comp ι' = ContinuousMap.const _ 1 from ContinuousMap.ext hconst,
    map_const_circleValueClass]

section Coupons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

open RibbonDiagramB in
/-- The ribbons of a coupon from the empty row to the row `P` are coloured `P`. -/
theorem colour_eq_of_mem_figure_coupon_unit_of {P : C} (a : 𝟙_ C ⟶ P)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (RibbonDiagramB.coupon FreeMonoidalCategory.unit
      (FreeMonoidalCategory.of (P, true)) a).figure.1) : z.2.2.2 = P := by
  simp only [RibbonDiagramB.figure, places, ends, List.zip_nil_right, List.zip_cons_cons,
    List.mem_cons, List.not_mem_nil, or_false, iSup_false, iSup_bot, iSup_iSup_eq_left,
    bot_sup_eq] at hz
  rcases hz with hz | hz
  · obtain ⟨s, -, x, -, b, -, c, rfl⟩ := hz
    rfl
  · exact hz.elim

open RibbonDiagramB in
/-- The ribbons of a coupon from the row `P` to the empty row are coloured `P`. -/
theorem colour_eq_of_mem_figure_coupon_of_unit {P : C} (b : P ⟶ 𝟙_ C)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
      FreeMonoidalCategory.unit b).figure.1) : z.2.2.2 = P := by
  simp only [RibbonDiagramB.figure, places, ends, List.zip_nil_right, List.zip_cons_cons,
    List.mem_cons, List.not_mem_nil, or_false, iSup_false, iSup_bot, iSup_iSup_eq_left,
    sup_bot_eq] at hz
  rcases hz with hz | hz
  · obtain ⟨s, -, x, -, b, -, c, rfl⟩ := hz
    rfl
  · exact hz.elim

open RibbonDiagramB in
/-- The vertical ribbon over the row `P` is coloured `P`. -/
theorem colour_eq_of_mem_figure_id_of {P : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure.1) :
    z.2.2.2 = P := by
  obtain ⟨a, ha, t, -, c, -, d, -, e, rfl⟩ := hz
  rw [show a = ((1 / 2, 1 / 2), (1, 0), P, true) from ha]

end Coupons

end CGP
