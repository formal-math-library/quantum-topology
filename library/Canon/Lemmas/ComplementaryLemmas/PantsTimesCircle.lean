/-
The pair of pants times the circle with generators of its fundamental group and its boundary tori.
-/
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Basic
import Canon.Bordism.Ends
import Canon.Lemmas.SharedLemmasB.OrientedThreeManifolds
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsGroup

/-!
# The pair of pants times the circle

The pair of pants is a disc with two holes, whose fundamental group is free on loops around the
holes, and their product is the outer circle.  So the fundamental group of its product with the
circle is `F₂ × ℤ`, by generators that lie on the three boundary tori.

## Main definitions

* `ComplementaryLemmas.PantsTimesCircle.Carrier`: the product as a smooth manifold with boundary.
* `ComplementaryLemmas.PantsTimesCircle.IsMarking`: generators of the fundamental group on the boundary
  tori.

## Main results

* `ComplementaryLemmas.PantsTimesCircle.exists_isMarking`: the product has such generators.
-/

open Set Topology FundamentalGroup BordismB GoldmanTuraev DijkgraafWitten
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PantsTimesCircle

/-- The plane in real coordinates. -/
private abbrev toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The unit disc with two holes. -/
private def surface : PlanarSurface 2 where
  centre := 0
  radius := 1
  holeCentre := ![toPlane (-1 / 4), toPlane (1 / 4)]
  holeRadius _ := 1 / 12
  baseAngle := 0
  radius_pos := one_pos
  holeRadius_pos _ := by norm_num
  subset_ball i := by
    refine Metric.closedBall_subset_ball' ?_
    fin_cases i
    · show 1 / 12 + dist (toPlane (-1 / 4)) 0 < 1
      rw [dist_zero_right, LinearIsometryEquiv.norm_map]
      norm_num
    · show 1 / 12 + dist (toPlane (1 / 4)) 0 < 1
      rw [dist_zero_right, LinearIsometryEquiv.norm_map]
      norm_num
  disjoint i j h := by
    refine Metric.closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · show (1 / 12 + 1 / 12 : ℝ) < dist (toPlane (-1 / 4)) (toPlane (1 / 4))
      rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
      norm_num
    · show (1 / 12 + 1 / 12 : ℝ) < dist (toPlane (1 / 4)) (toPlane (-1 / 4))
      rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
      norm_num
    · exact absurd rfl h

/-- The boundary circles of the pair of pants, run clockwise: the two holes and the outer circle. -/
def boundaryCircle (i : Fin 3) : C(Circle, pants.carrier) :=
  (![pants.inEnd.comp ⟨Sum.inl, continuous_inl⟩, pants.inEnd.comp ⟨Sum.inr, continuous_inr⟩,
    pants.outEnd] i : C(Circle, pants.carrier)).comp ⟨Inv.inv, continuous_inv⟩

/-- The pair of pants in the complex plane is the disc with two holes. -/
private theorem mem_surface_iff (z : ℂ) :
    z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ↔
      toPlane z ∈ surface.carrier := by
  have h0 : dist (toPlane z) surface.centre = ‖z‖ := by
    rw [show surface.centre = 0 from rfl, dist_zero_right, toPlane.norm_map]
  have h1 : dist (toPlane z) (surface.holeCentre 0) = ‖z + 1 / 4‖ := by
    rw [show surface.holeCentre 0 = toPlane (-1 / 4) from rfl, toPlane.dist_map, dist_eq_norm]
    congr 1
    ring
  have h2 : dist (toPlane z) (surface.holeCentre 1) = ‖z - 1 / 4‖ := by
    rw [show surface.holeCentre 1 = toPlane (1 / 4) from rfl, toPlane.dist_map, dist_eq_norm]
  simp only [PlanarSurface.carrier, mem_sdiff, mem_iUnion, Metric.mem_closedBall, Metric.mem_ball,
    Fin.exists_fin_two, h0, h1, h2, not_or, not_lt, mem_ofPred_eq]
  rfl

/-- The fundamental group of the pair of pants is free on loops around the holes whose product is
the outer circle. -/
theorem exists_generators :
    ∃ g : Fin 2 → FundamentalGroup.Concat pants.carrier (boundaryCircle 2 1),
      Function.Bijective (FreeGroup.lift g) ∧
        ∀ i : Fin 3, RepresentsLoop (![g 0, g 1, g 0 * g 1] i).unop (boundaryCircle i) := by
  obtain ⟨ι, ⟨hι, hs, -, -⟩, hr, hl₁, hl₂, hl₀⟩ := pants_spec
  have hc : IsEmbedding ι := (hs.continuous.isClosedEmbedding hι).isEmbedding
  have hz : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  let h : pants.carrier ≃ₜ surface.carrier := hc.toHomeomorph.trans
    (toPlane.toHomeomorph.subtype fun z => (Set.ext_iff.1 hr z).trans (mem_surface_iff z))
  obtain ⟨γ, hγ, hhole, hprod⟩ := surface.exists_isStandardSystem
  have hout : ∀ u : Circle, (h (boundaryCircle 2 u)).1 = toPlane ((u⁻¹ : Circle) : ℂ) := fun u => by
    refine congrArg toPlane ((hl₀ (Manifold.halfLineMk 0, u⁻¹)).trans ?_)
    rw [hz]
    simp
  have hbase : h (boundaryCircle 2 1) = surface.basePoint := by
    refine Subtype.ext ((hout 1).trans ?_)
    show _ = PlanarSurface.circlePoint 0 1 0
    ext i
    fin_cases i <;> simp [PlanarSurface.circlePoint]
  let E := MulEquiv.ofBijective _
    (FurtherProofs.GraphManifold.bijective_mapOfEq_homeomorph h hbase)
  have key : ∀ (x : surface.Pi) (i : Fin 3),
      RepresentsLoop x.unop ((h : C(pants.carrier, surface.carrier)).comp (boundaryCircle i)) →
        RepresentsLoop (E.symm x.unop) (boundaryCircle i) := fun x i hx => by
    refine (FurtherProofs.GraphManifold.representsLoop_mapOfEq_iff h hbase).1 ?_
    rwa [show mapOfEq (h : C(pants.carrier, surface.carrier)) hbase (E.symm x.unop) = x.unop from
      E.apply_symm_apply _]
  refine ⟨fun i => .op (E.symm (γ i).unop), ?_, fun i => ?_⟩
  · have he : FreeGroup.lift (fun i => MulOpposite.op (E.symm (γ i).unop)) =
        (MulEquiv.op E.symm).toMonoidHom.comp (FreeGroup.lift γ) :=
      FreeGroup.ext_hom _ _ fun i => by simp
    rw [he]
    exact (MulEquiv.op E.symm).bijective.comp hγ
  · fin_cases i
    · refine key (γ 0) 0 (FurtherProofs.GraphManifold.representsLoop_of_classOf
        ((hhole 0).trans (congrArg Goldman.FreeLoopClass.mk
          (ContinuousMap.ext fun u => Subtype.ext (Eq.symm ?_)))))
      refine (congrArg toPlane ((hl₁ (Manifold.halfLineMk 0, u⁻¹)))).trans ?_
      rw [hz]
      show _ = toPlane (-1 / 4) + (1 / 12 : ℝ) • !₂[(u : ℂ).re, -(u : ℂ).im]
      ext i
      fin_cases i <;> simp
    · refine key (γ 1) 1 (FurtherProofs.GraphManifold.representsLoop_of_classOf
        ((hhole 1).trans (congrArg Goldman.FreeLoopClass.mk
          (ContinuousMap.ext fun u => Subtype.ext (Eq.symm ?_)))))
      refine (congrArg toPlane ((hl₂ (Manifold.halfLineMk 0, u⁻¹)))).trans ?_
      rw [hz]
      show _ = toPlane (1 / 4) + (1 / 12 : ℝ) • !₂[(u : ℂ).re, -(u : ℂ).im]
      ext i
      fin_cases i <;> simp
    · have hp : γ 0 * γ 1 = surface.outerLoop := by
        simpa [-Concat.one_eq_mk_refl] using hprod
      show RepresentsLoop (E.symm (γ 1).unop * E.symm (γ 0).unop) _
      rw [← map_mul, ← MulOpposite.unop_mul, hp]
      refine key surface.outerLoop 2 (representsLoop_fromPath _ _ fun t => Subtype.ext ?_)
      refine (hout _).trans ?_
      show _ = PlanarSurface.circlePoint 0 1 (0 - 2 * Real.pi * t)
      rw [← Circle.exp_neg]
      ext i
      fin_cases i
      · simpa [PlanarSurface.circlePoint, -Circle.exp_neg] using
          Complex.exp_ofReal_mul_I_re (-(2 * Real.pi * t))
      · simpa [PlanarSurface.circlePoint, -Circle.exp_neg] using
          Complex.exp_ofReal_mul_I_im (-(2 * Real.pi * t))

/-- The component of a point in a finite union of disjoint closed connected sets. -/
theorem connectedComponentIn_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι] {R : ι → Set X}
    (hc : ∀ i, IsClosed (R i)) (hp : ∀ i, IsPreconnected (R i))
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) {i : ι} {x : X} (hx : x ∈ R i) :
    connectedComponentIn (⋃ j, R j) x = R i := by
  refine Subset.antisymm ?_ ((hp i).subset_connectedComponentIn hx (subset_iUnion R i))
  have hxU : x ∈ ⋃ j, R j := mem_iUnion_of_mem i hx
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn (R i)
    (⋃ j : {j // j ≠ i}, R j) (hc i) (isClosed_iUnion_of_finite fun j => hc j)
    (fun y hy => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    rcases eq_or_ne j i with rfl | h
    · exact .inl hj
    · exact .inr (mem_iUnion_of_mem ⟨j, h⟩ hj)
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨⟨j, h⟩, hj⟩ := mem_iUnion.1 hy.2.2
    exact disjoint_left.1 (hd h) hj hy.2.1
  · obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 (h (mem_connectedComponentIn hxU))
    exact disjoint_left.1 (hd hj) hxj hx

/-- An element that the tail of a boundary component carries to the image of a loop of the
component lies in the image of its group. -/
theorem mem_range_restrict {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {x₀ : M} (B : BasedBoundaryComponent M x₀) {g : FundamentalGroup M x₀}
    {c : FundamentalGroup B.carrier B.base}
    (h : fundamentalGroupMulEquivOfPath B.tail g = map B.incl B.base c) :
    MulOpposite.op g ∈ B.restrict.range := by
  refine ⟨.op c, ?_⟩
  show (FundamentalGroup.Concat.basepointChange B.tail).symm (.op (mapOfEq B.incl rfl c)) = _
  rw [MulEquiv.symm_apply_eq]
  refine congrArg MulOpposite.op (Eq.trans ?_ h.symm)
  exact congrFun (funext fun p => mapOfEq_rfl_apply B.incl p) c

/-- The boundary circles are closed embeddings. -/
theorem isClosedEmbedding_boundaryCircle (i : Fin 3) : IsClosedEmbedding (boundaryCircle i) := by
  refine (boundaryCircle i).continuous.isClosedEmbedding fun u v h => ?_
  fin_cases i
  · exact inv_injective (Sum.inl_injective (congrArg Prod.snd (pants.injective_inCollar h)))
  · exact inv_injective (Sum.inr_injective (congrArg Prod.snd (pants.injective_inCollar h)))
  · exact inv_injective (congrArg Prod.snd (pants.injective_outCollar h))

/-- The boundary circles are disjoint. -/
theorem pairwise_disjoint_boundaryCircle :
    Pairwise fun i j => Disjoint (range (boundaryCircle i)) (range (boundaryCircle j)) := by
  have h01 : Disjoint (range (boundaryCircle 0)) (range (boundaryCircle 1)) := by
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, h⟩
    exact Sum.inr_ne_inl (congrArg Prod.snd (pants.injective_inCollar h))
  have h2 : range (boundaryCircle 2) ⊆ range pants.outCollar := by
    rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  have h02 : Disjoint (range (boundaryCircle 0)) (range (boundaryCircle 2)) := by
    refine pants.disjoint_range.mono ?_ h2
    rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  have h12 : Disjoint (range (boundaryCircle 1)) (range (boundaryCircle 2)) := by
    refine pants.disjoint_range.mono ?_ h2
    rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  intro i j h
  fin_cases i <;> fin_cases j
  exacts [absurd rfl h, h01, h02, h01.symm, absurd rfl h, h12, h02.symm, h12.symm, absurd rfl h]

/-- The boundary circles are the boundary. -/
theorem iUnion_range_boundaryCircle :
    ⋃ i, range (boundaryCircle i) = (𝓡∂ 2).boundary pants.carrier := by
  have hz : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = Manifold.halfLineMk 0 := fun t ht => by
    refine Subtype.ext (PiLp.ext fun j => ?_)
    rw [Subsingleton.elim j 0, ht]
    simp [Manifold.halfLineMk]
  have hz0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  rw [pants.boundary_eq]
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    fin_cases i
    · exact .inl ⟨_, hz0, rfl⟩
    · exact .inl ⟨_, hz0, rfl⟩
    · exact .inr ⟨_, hz0, rfl⟩
  · rintro (⟨⟨t, u | u⟩, ht, rfl⟩ | ⟨⟨t, u⟩, ht, rfl⟩) <;> obtain rfl := hz t ht
    · exact ⟨0, (show Circle from u)⁻¹,
        congrArg (fun v : Circle => pants.inEnd (.inl v)) (inv_inv _)⟩
    · exact ⟨1, (show Circle from u)⁻¹,
        congrArg (fun v : Circle => pants.inEnd (.inr v)) (inv_inv _)⟩
    · exact ⟨2, (show Circle from u)⁻¹, congrArg (fun v : Circle => pants.outEnd v) (inv_inv _)⟩

/-- The pair of pants times the circle, charted over the half-space. -/
abbrev Carrier : Type := CircleBordism.carrier pants

/-- The pair of pants times the circle as a product. -/
def ofProd : pants.carrier × Circle ≃ₜ Carrier := (CircleBordism.toProd pants).symm.toHomeomorph

/-- The pair of pants times the circle is connected. -/
instance : ConnectedSpace Carrier :=
  have := connectedSpace_pants
  ofProd.surjective.connectedSpace ofProd.continuous

/-- The boundary of the pair of pants times the circle. -/
theorem boundary_carrier :
    (𝓡∂ 3).boundary Carrier = ofProd '' ((𝓡∂ 2).boundary pants.carrier ×ˢ univ) := by
  ext w
  rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
    ModelWithCorners.boundary_of_boundaryless_left]
  constructor
  · rintro ⟨⟨z, y⟩, hy, rfl⟩
    exact ⟨(y, z), ⟨hy.2, trivial⟩, rfl⟩
  · rintro ⟨⟨y, z⟩, hy, rfl⟩
    exact ⟨(z, y), ⟨trivial, hy.1⟩, rfl⟩

/-- The boundary tori of the pair of pants times the circle. -/
def torusMap (i : Fin 3) : C(Circle × Circle, Carrier) :=
  (ofProd : C(pants.carrier × Circle, Carrier)).comp ((boundaryCircle i).prodMap (.id Circle))

/-- The boundary tori are the boundary circles times the circle. -/
theorem range_torusMap (i : Fin 3) :
    range (torusMap i) = ofProd '' (range (boundaryCircle i) ×ˢ univ) := by
  show range (ofProd ∘ Prod.map (boundaryCircle i) id) = _
  rw [range_comp, range_prodMap, range_id]

/-- The boundary tori are closed embeddings. -/
theorem isClosedEmbedding_torusMap (i : Fin 3) : IsClosedEmbedding (torusMap i) :=
  ofProd.isClosedEmbedding.comp ((isClosedEmbedding_boundaryCircle i).prodMap .id)

/-- The boundary tori are disjoint. -/
theorem pairwise_disjoint_torusMap :
    Pairwise fun i j => Disjoint (range (torusMap i)) (range (torusMap j)) := fun i j h => by
  show Disjoint (range (torusMap i)) (range (torusMap j))
  rw [range_torusMap, range_torusMap, disjoint_image_iff ofProd.injective]
  exact Disjoint.set_prod_left (pairwise_disjoint_boundaryCircle h) _ _

/-- The boundary tori are the boundary. -/
theorem iUnion_range_torusMap : ⋃ i, range (torusMap i) = (𝓡∂ 3).boundary Carrier := by
  simp_rw [range_torusMap, ← image_iUnion, ← iUnion_prod_const, iUnion_range_boundaryCircle,
    boundary_carrier]

/-- A boundary torus joined to the base point. -/
def component {x₀ : Carrier} (i : Fin 3) (q : Path x₀ (torusMap i (1, 1))) :
    BasedBoundaryComponent Carrier x₀ where
  carrier := Circle × Circle
  base := (1, 1)
  incl := torusMap i
  isEmbedding_incl := (isClosedEmbedding_torusMap i).isEmbedding
  range_incl_subset := iUnion_range_torusMap ▸ subset_iUnion (fun i => range (torusMap i)) i
  range_incl_eq := by
    rw [← iUnion_range_torusMap]
    exact (connectedComponentIn_iUnion (fun j => (isClosedEmbedding_torusMap j).isClosed_range)
      (fun j => isPreconnected_range (torusMap j).continuous) pairwise_disjoint_torusMap
        (mem_range_self _)).symm
  tail := q

/-- The loops and the boundary tori of the pair of pants times the circle, as
`DijkgraafWitten.MarkedPantsTimesCircle` asks for them. -/
structure IsMarking {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {x₀ : M} (loop : FreeGroup (Fin 2) × Multiplicative ℤ →* FundamentalGroup.Concat M x₀)
    (B : Fin 3 → BasedBoundaryComponent M x₀) : Prop where
  bijective : Function.Bijective loop
  disjoint : Pairwise fun i j => Disjoint (range (B i).incl) (range (B j).incl)
  iUnion_range : ⋃ i, range (B i).incl = (𝓡∂ 3).boundary M
  mem_range : ∀ i, loop
    (![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 0 * FreeGroup.of 1)⁻¹] i, 1) ∈
      (B i).restrict.range
  fibre_mem_range : ∀ i, loop (1, Multiplicative.ofAdd 1) ∈ (B i).restrict.range

/-- The pair of pants times the circle is marked. -/
theorem exists_isMarking : ∃ (x₀ : Carrier)
    (loop : FreeGroup (Fin 2) × Multiplicative ℤ →* FundamentalGroup.Concat Carrier x₀)
    (B : Fin 3 → BasedBoundaryComponent Carrier x₀), IsMarking loop B := by
  obtain ⟨g, hg, hr⟩ := exists_generators
  choose q hq using hr
  let b : pants.carrier := boundaryCircle 2 1
  let N : FreeGroup (Fin 2) × Multiplicative ℤ ≃*
      FundamentalGroup (pants.carrier × Circle) (b, 1) :=
    (((MulEquiv.ofBijective _ hg).trans (MulEquiv.inv' _).symm).prodCongr
      (Circle.fundamentalGroupEquiv 1).symm).trans (prodMulEquiv b 1).symm
  let H : FundamentalGroup (pants.carrier × Circle) (b, 1) →*
      FundamentalGroup Carrier (ofProd (b, 1)) :=
    map (ofProd : C(pants.carrier × Circle, Carrier)) (b, 1)
  have hH : Function.Bijective H := map_homeomorph_bijective ofProd (b, 1)
  let L := (N.trans (MulEquiv.ofBijective H hH)).trans (MulEquiv.inv' _)
  let B : Fin 3 → BasedBoundaryComponent Carrier (ofProd (b, 1)) := fun i =>
    component i (((q i).prod (Path.refl 1)).map ofProd.continuous)
  have key : ∀ (i : Fin 3) (k : ℤ) (ζ : FundamentalGroup Circle 1),
      MulOpposite.op (H ((prodMulEquiv b 1).symm ((![g 0, g 1, g 0 * g 1] i).unop ^ k, ζ))) ∈
        (B i).restrict.range := fun i k ζ => by
    refine mem_range_restrict (B i)
      (c := (prodMulEquiv 1 1).symm (FurtherProofs.GraphManifold.circleGenerator ^ k, ζ)) ?_
    refine (map_fundamentalGroupMulEquivOfPath (ofProd : C(pants.carrier × Circle, Carrier))
      ((q i).prod (Path.refl 1)) _).symm.trans ?_
    refine Eq.trans ?_ (map_comp_apply (ofProd : C(pants.carrier × Circle, Carrier))
      ((boundaryCircle i).prodMap (.id Circle)) (1, 1) _).symm
    refine congrArg (map (ofProd : C(pants.carrier × Circle, Carrier)) (boundaryCircle i 1, 1))
      ((prodMulEquiv (boundaryCircle i 1) 1).injective ?_)
    refine (FurtherProofs.GraphManifold.prodMulEquiv_mulEquivOfPath _ _ _).trans
      (Eq.trans ?_ (FurtherProofs.GraphManifold.prodMulEquiv_map_prodMap (boundaryCircle i)
        (.id Circle) (x := 1) (y := 1) _).symm)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_zpow, map_zpow,
      FurtherProofs.GraphManifold.map_circleGenerator, map_id_apply,
      fundamentalGroupMulEquivOfPath_refl, hq]
    rfl
  have hL : ∀ (i : Fin 3) (k : ℤ) (w : FreeGroup (Fin 2)) (n : Multiplicative ℤ),
      FreeGroup.lift g w⁻¹ = ![g 0, g 1, g 0 * g 1] i ^ k → L (w, n) ∈ (B i).restrict.range :=
    fun i k w n h => by
      have h' : (FreeGroup.lift g w).unop⁻¹ = (![g 0, g 1, g 0 * g 1] i).unop ^ k :=
        congrArg MulOpposite.unop ((map_inv (FreeGroup.lift g) w).symm.trans h)
      rw [← inv_mem_iff, show (L (w, n))⁻¹ = .op (H ((prodMulEquiv b 1).symm
        ((FreeGroup.lift g w).unop⁻¹, (Circle.fundamentalGroupEquiv 1).symm n))) from
          congrArg MulOpposite.op (inv_inv _), h']
      exact key i k _
  refine ⟨_, L.toMonoidHom, B, L.bijective, pairwise_disjoint_torusMap, iUnion_range_torusMap,
    fun i => ?_, fun i => hL i 0 _ _ (by simp)⟩
  fin_cases i
  · exact hL 0 (-1) _ _ (by simp)
  · exact hL 1 (-1) _ _ (by simp)
  · exact hL 2 1 _ _ (by simp)

end ComplementaryLemmas.PantsTimesCircle
