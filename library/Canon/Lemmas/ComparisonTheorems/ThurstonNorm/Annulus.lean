/-
Chains and cocycles of the annulus.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.Links2.FundamentalChain
import Canon.Lemmas.RelativeCohomology.CapCycle
import Canon.Lemmas.SingularCohomology.Relative

/-!
# The annulus

The annulus `[0, 1] × S¹` is the sum of two triangles, up to signs, with boundary the outer minus
the inner circle.  The winding number around the circle is a cocycle of the annulus, whose cap
product with this chain is an arc from the inner to the outer circle.  The number of crossings from
the inner to the outer circle is a relative cocycle, with the value `1` on the arc.

## Main definitions

* `ComparisonTheorems.ThurstonNorm.Annulus.chain`: the sum of the triangles.
* `ComparisonTheorems.ThurstonNorm.Annulus.winding`: the winding number.
* `ComparisonTheorems.ThurstonNorm.Annulus.arc`: the arc.
* `ComparisonTheorems.ThurstonNorm.Annulus.crossing`: the number of crossings.

## Main results

* `ComparisonTheorems.ThurstonNorm.Annulus.capChain_winding_chain`: the cap product is the arc.
* `ComparisonTheorems.ThurstonNorm.Annulus.eq_of_relChainClass_arc`: the class of the arc has infinite
  order.
-/

open AlgebraicTopology CategoryTheory Set SingularSimplex

noncomputable section

namespace ComparisonTheorems.ThurstonNorm.Annulus

/-- The two boundary circles of the annulus. -/
def ends : Set (unitInterval × Circle) := {x | x.1 ∈ ({0, 1} : Set unitInterval)}

/-! ### The two triangles -/

/-- The circle, as a singular simplex. -/
def circleSimplex : (TopCat.toSSet.obj (TopCat.of Circle)).obj
    (Opposite.op (SimplexCategory.mk 1)) := ofPath (Circle.loop 0 1)

/-- The parallel circle of the annulus at the height `t`. -/
abbrev slice (t : unitInterval) : C(Circle, unitInterval × Circle) :=
  homotopySlice (ContinuousMap.id (unitInterval × Circle)) t

/-- The arc that crosses the annulus from the inner to the outer circle. -/
def arc : Path ((0, Circle.exp 0) : unitInterval × Circle) (1, Circle.exp 0) where
  toFun t := (t, Circle.exp 0)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The two triangles that make up the annulus: the first has an edge on the outer circle, the
second on the inner circle. -/
def triangle (i : Fin 2) : (TopCat.toSSet.obj (TopCat.of (unitInterval × Circle))).obj
    (Opposite.op (SimplexCategory.mk 2)) :=
  prismSimplex (ContinuousMap.id (unitInterval × Circle)) circleSimplex i

/-- The annulus, as a chain. -/
def chain : singularChain (unitInterval × Circle) 2 :=
  Finsupp.single (triangle 0) 1 - Finsupp.single (triangle 1) 1

/-- The annulus is the prism over the circle. -/
theorem chain_eq_prismOperator : chain = prismOperator (ContinuousMap.id (unitInterval × Circle)) 1
    (Finsupp.single circleSimplex 1) := by
  rw [prismOperator_single, Fin.sum_univ_two, chain, triangle, triangle]
  simp [sub_eq_add_neg]

/-- The boundary of the annulus lies on the two boundary circles. -/
theorem boundary_chain_mem : singularChainBoundary (unitInterval × Circle) 2 chain ∈
    singularChainsIn (unitInterval × Circle) ends 1 := by
  have h : singularChainBoundary Circle 1 (Finsupp.single circleSimplex 1) = 0 := by
    simp [circleSimplex, singularChainBoundary, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
  have h1 := singularChainBoundary_prismOperator_succ
    (ContinuousMap.id (unitInterval × Circle)) 0 (Finsupp.single circleSimplex 1)
  have h2 (t : unitInterval) (ht : t ∈ ({0, 1} : Set unitInterval)) :
      singularChainPush 1 (slice t) (Finsupp.single circleSimplex 1) ∈
        singularChainsIn (unitInterval × Circle) ends 1 :=
    singularChainPush_mem_singularChainsIn_of_forall 1 (slice t) (fun _ => ht) _
  rw [h, map_zero, sub_zero, ← chain_eq_prismOperator] at h1
  exact h1 ▸ Submodule.sub_mem _ (h2 1 (by simp)) (h2 0 (by simp))

/-- The vertical edges of the triangles are the arc. -/
theorem prismSimplex_vertexAt : prismSimplex (ContinuousMap.id (unitInterval × Circle))
    (vertexAt (Circle.exp 0)) 0 = ofPath arc := ext_toMap fun s => by
  rw [toMap_ofPath, prismSimplex, toMap_ofMap]
  refine Prod.ext (Subtype.ext ?_) (by
    change toMap (vertexAt (Circle.exp 0)) _ = Circle.exp 0
    rw [vertexAt, toMap_ofMap]
    rfl)
  change (coordSum (Finset.univ.filter fun k : Fin 2 => Fin.castSucc (0 : Fin 1) < k) s : ℝ) = s 1
  rw [coe_coordSum, Finset.sum_filter, Fin.sum_univ_two]
  simp

/-- The front edge of the first triangle is the arc. -/
theorem front_triangle_zero : (TopCat.toSSet.obj (TopCat.of (unitInterval × Circle))).map
    (frontFace 1 2).op (triangle 0) = ofPath arc := by
  have h : frontFace 1 2 = SimplexCategory.δ 2 := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  refine (δ_succ_prismSimplex_castSucc _ circleSimplex (i := 0) (k := 1) (by decide)).trans ?_
  rw [circleSimplex, δ_one_ofPath, prismSimplex_vertexAt]

/-- The back edge of the first triangle is the outer circle. -/
theorem back_triangle_zero : (TopCat.toSSet.obj (TopCat.of (unitInterval × Circle))).map
    (backFace 1 2).op (triangle 0) = singularSimplexMap 1 (slice 1) circleSimplex := by
  have h : backFace 1 2 = SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  exact (δ_castSucc_prismSimplex _ circleSimplex 0).trans (prismLevelSimplex_zero _ circleSimplex)

/-- The front edge of the second triangle is the inner circle. -/
theorem front_triangle_one : (TopCat.toSSet.obj (TopCat.of (unitInterval × Circle))).map
    (frontFace 1 2).op (triangle 1) = singularSimplexMap 1 (slice 0) circleSimplex := by
  have h : frontFace 1 2 = SimplexCategory.δ 2 := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  exact (δ_succ_prismSimplex _ circleSimplex 1).trans (prismLevelSimplex_succ _ circleSimplex)

/-- The back edge of the second triangle is the arc. -/
theorem back_triangle_one : (TopCat.toSSet.obj (TopCat.of (unitInterval × Circle))).map
    (backFace 1 2).op (triangle 1) = ofPath arc := by
  have h : backFace 1 2 = SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  refine (δ_castSucc_prismSimplex_succ _ circleSimplex (i := 0) (k := 0) (by decide)).trans ?_
  rw [circleSimplex, δ_zero_ofPath, prismSimplex_vertexAt]

/-! ### The winding number -/

/-- The cocycle of the annulus whose value on a loop is the winding number around the circle. -/
def winding : singularCocyclesB ℤ (unitInterval × Circle) ℤ 1 :=
  singularCocycleMap ℤ ℤ 1 ⟨Prod.snd, continuous_snd⟩ ⟨circleCochain ℤ 1, by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles ℤ 1⟩

/-- The parallel circles of the annulus have the winding number `1`. -/
theorem winding_slice (t : unitInterval) : (winding : singularCochain (unitInterval × Circle) ℤ 1)
    (singularSimplexMap 1 (slice t) circleSimplex) = 1 := by
  have h : singularSimplexMap 1 ⟨Prod.snd, continuous_snd⟩ (singularSimplexMap 1 (slice t)
      circleSimplex) = circleSimplex := ext_toMap fun s => by
    rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
    rfl
  refine (congrArg (circleCochain ℤ 1) h).trans ?_
  rw [circleSimplex, circleCochain_ofPath, Circle.fundamentalGroupEquiv_loop]
  rfl

/-- The arc does not wind around the circle. -/
theorem winding_arc :
    (winding : singularCochain (unitInterval × Circle) ℤ 1) (ofPath arc) = 0 := by
  have h : singularSimplexMap 1 ⟨Prod.snd, continuous_snd⟩ (ofPath arc) =
      ofPath (Path.refl (Circle.exp 0)) := ext_toMap fun s => by
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    rfl
  exact (congrArg (circleCochain ℤ 1) h).trans
    (SingularCochain.map_ofPath_refl (circleCochain_mem_oneCocycles ℤ 1) _)

/-- **The cap product of the winding number with the annulus is the arc.** -/
theorem capChain_winding_chain :
    capChain 1 1 2 (winding : singularCochain (unitInterval × Circle) ℤ 1) chain =
      Finsupp.single (ofPath arc) 1 := by
  rw [chain, map_sub, capChain, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    front_triangle_zero, back_triangle_zero, back_triangle_one, winding_slice, winding_arc,
    Finsupp.single_zero, smul_zero, sub_zero, one_smul]

/-! ### The number of crossings -/

/-- The function on the annulus that is `1` on the outer circle and `0` elsewhere, as a cochain. -/
def height : singularCochain (unitInterval × Circle) ℤ 0 := fun σ =>
  if (toMap σ (stdSimplex.vertex 0)).1 = 1 then 1 else 0

/-- The value of the cochain at a point. -/
theorem height_vertexAt (x : unitInterval × Circle) :
    height (vertexAt x) = if x.1 = 1 then 1 else 0 := by
  rw [height, vertexAt, toMap_ofMap]
  rfl

/-- The cochain that counts the crossings of a path from the inner to the outer circle. -/
def crossing : singularCochain (unitInterval × Circle) ℤ 1 :=
  singularCoboundary ℤ (unitInterval × Circle) ℤ 0 height

/-- The number of crossings is a cocycle modulo the boundary circles. -/
theorem crossing_mem : crossing ∈ relativeCocycles ℤ (unitInterval × Circle) ℤ ends 1 := by
  refine ⟨LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℤ).2 fun σ hσ => ?_),
    LinearMap.mem_ker.2 (singularCoboundary_sq_apply ℤ _ ℤ 0 height)⟩
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.eqOn_const_of_mapsTo
    (f := fun s => (toMap σ s).1) (T := {0, 1}) (toFinite _).isDiscrete
    (by fun_prop) (fun s _ => hσ s) ⟨0, by simp⟩
  have h : (toMap σ (stdSimplex.vertex 1)).1 = (toMap σ (stdSimplex.vertex 0)).1 :=
    (ht (mem_univ (stdSimplex.vertex 1))).trans (ht (mem_univ (stdSimplex.vertex 0))).symm
  rw [crossing, ← ofPath_edgePath σ, singularCoboundary_zero_ofPath, height_vertexAt,
    height_vertexAt, h, sub_self]

/-- The arc crosses the annulus once. -/
theorem crossing_arc : crossing (ofPath arc) = 1 := by
  rw [crossing, singularCoboundary_zero_ofPath, height_vertexAt, height_vertexAt]
  simp

/-- The end points of the arc lie on the boundary circles. -/
theorem boundary_arc_mem : singularChainBoundary (unitInterval × Circle) 1
    (Finsupp.single (ofPath arc) 1) ∈ singularChainsIn (unitInterval × Circle) ends 0 := by
  have h (x : unitInterval × Circle) (hx : x ∈ ends) : (Finsupp.single (vertexAt x) (1 : ℤ) :
      singularChain (unitInterval × Circle) 0) ∈ singularChainsIn (unitInterval × Circle) ends 0 :=
    single_mem_singularChainsIn_of_forall_mem _ (fun t => by rwa [vertexAt, toMap_ofMap]) _
  have h1 : singularChainBoundary (unitInterval × Circle) 1 (Finsupp.single (ofPath arc) 1) =
      Finsupp.single (vertexAt (1, Circle.exp 0)) 1 -
        Finsupp.single (vertexAt (0, Circle.exp 0)) 1 := by
    simp [singularChainBoundary, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath, sub_eq_add_neg]
  exact h1 ▸ Submodule.sub_mem _ (h _ (Or.inr rfl)) (h _ (Or.inl rfl))

/-- **The multiples of the arc, modulo the boundary circles, are different.** -/
theorem eq_of_relChainClass_arc {a b : ℤ}
    (h : relChainClass ends 1 (Finsupp.single (ofPath arc) a) =
      relChainClass ends 1 (Finsupp.single (ofPath arc) b)) : a = b := by
  have h1 (c : ℤ) : singularChainBoundary (unitInterval × Circle) 1
      (Finsupp.single (ofPath arc) c) ∈ singularChainsIn (unitInterval × Circle) ends 0 := by
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    exact Submodule.smul_mem _ _ boundary_arc_mem
  obtain ⟨v, u, hu, hv⟩ :=
    Published2.FundamentalChain.homologousRel_of_relChainClass_eq (n := 1) (h1 a) (h1 b) h
  have h2 := linearCombination_eq_of_mem_relativeCocycles crossing_mem hu hv
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, crossing_arc] at h2
  simpa using h2.symm

end ComparisonTheorems.ThurstonNorm.Annulus
