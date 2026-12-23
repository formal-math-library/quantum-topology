import Canon.Bridge.Proofs.Slope.RayExterior
import Canon.Bridge.Proofs.Slope.StateEuler
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Straight
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.StateSlope

/-!
# State surfaces in the exterior, straight near the boundary torus

The surface of the all-`A` state of an `A`-adequate knot diagram with crossings meets the exterior
of a Seifert framed tube in an injective, boundary injective surface with one boundary circle of
slope `-2 c₋`, the product with it in a collar of the boundary torus. Its Euler characteristic is
the number of circles less the number of crossings, and that of a double covering is twice this.

## Main definitions

* `Canon.StateSurface.StraightExterior`: a surface in the exterior of a Seifert framed tube that
  is straight in a collar, with these properties.

## Main results

* `Canon.StateSurface.Crossings.nonempty_straightExterior`
* `Canon.StateSurface.exists_straightExterior`
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon.StateSurface

/-- An injective, boundary injective surface of slope `m` and Euler characteristic `χ` in the
exterior of a Seifert framed tube about a knot, straight in a collar of the boundary torus. -/
structure StraightExterior (K : Knot) (m χ : ℤ) where
  /-- The tube. -/
  tube : SolidTorus → SphereThree
  isTube : IsTube tube
  isOrientationPreserving : IsOrientationPreservingTube tube
  isSeifertFramed : IsSeifertFramed tube
  tubeCore_eq : tubeCore tube = K.1.sphereImage
  /-- The surface. -/
  carrier : Set (knotExterior tube)
  isProperlyEmbedded : IsProperlyEmbeddedSurface carrier
  isPathConnected : IsPathConnected carrier
  isLocallyFlat : ∀ p ∈ carrier, ∃ e : OpenPartialHomeomorph (knotExterior tube)
    (EuclideanHalfSpace 3), p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ carrier ↔ (e x).1 2 = 0
  /-- The collar of the boundary torus. -/
  collar : Torus × Ico (0 : ℝ) 1 → knotExterior tube
  isOpenEmbedding_collar : IsOpenEmbedding collar
  collar_zero : ∀ x, collar (x, ⟨0, by simp⟩) = isTube.isTubeFamily.boundaryTorus () x
  collar_mem_iff : ∀ x r, collar (x, r) ∈ carrier ↔ CableSurface.lineAngle m x = 1
  isPi1Injective : IsPi1Injective carrier
  eq_zero_of_meridian : ∀ (j : ℤ) (z : carrier) (γ : Path z z)
    (δ : Path (z : knotExterior tube) z) (p : Torus),
    (∀ t, δ t = isTube.isTubeFamily.boundaryTorus () (p.1, p.2 * Circle.exp (2 * π * j * t))) →
    (γ.map continuous_subtype_val).Homotopic δ → j = 0
  isBoundaryInjective : ∀ (x y : carrier) (α : Path x y) (β : Path (x : knotExterior tube) y),
    (∀ t, β t ∈ range (isTube.isTubeFamily.boundaryTorus ())) →
    (α.map continuous_subtype_val).Homotopic β →
    ∃ γ : Path x y,
      (∀ t, (γ t : knotExterior tube) ∈ range (isTube.isTubeFamily.boundaryTorus ())) ∧
        α.Homotopic γ
  hasEulerChar : HasEulerChar carrier χ
  hasEulerChar_covering : ∀ (E : Type) [TopologicalSpace E] [CompactSpace E] [T2Space E]
    (q : E → carrier), IsCoveringMap q → (∀ a, Nat.card (q ⁻¹' {a}) = 2) →
      HasEulerChar E (2 * χ)

namespace Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

include X in
/-- The surface of the all-`A` state of an `A`-adequate knot diagram with crossings is straight
of slope `-2 c₋`, of Euler characteristic the circles less the crossings. -/
theorem nonempty_straightExterior [Nonempty (Fin D.numCrossings)]
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) :
    Nonempty (StraightExterior K (-2 * D.numNegative)
      ((D.stateCircles ∅ : ℤ) - D.numCrossings)) := by
  have : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  have hfree : ∀ i, ∃ x, X.comp x = i :=
    fun i => ⟨(Classical.arbitrary _, true), Subsingleton.elim _ _⟩
  have hpc := X.isPathConnected_openStateSurface hfree hA hconn
  obtain ⟨δ, ⟨⟨e, he, hsweep, hdeg⟩, heven⟩, hδ⟩ := (((X.eventually_exists_sweep hfree).and
    (X.eventually_map_loop_eq_one hfree (X.stateCircle_cornerSlot_ne hfree hA) hpc)).and
      self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ
  -- the directions turn once back for each crossing
  set d : ℤ := -(D.numCrossings : ℤ)
  obtain ⟨η, hη⟩ := hdeg 1 one_pos
  let u₀ : C(Circle, Circle) := ⟨fun z => Circle.exp (η z) * z ^ d, by fun_prop⟩
  have hd : (⟨fun z => z ^ d, by fun_prop⟩ : C(Circle, Circle)).Homotopic u₀ :=
    ⟨{  toFun := fun p => Circle.exp ((p.1 : ℝ) * η p.2) * p.2 ^ d
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp
        map_one_left := fun z => by simp [u₀] }⟩
  -- the tube in whose discs the surface is a ray
  obtain ⟨ε, hε, hN⟩ := Metric.continuousAt_iff.1
    (slopeGauge.continuous.continuousAt (x := (0 : ℂ))) (min δ (1 / 2)) (lt_min hδ one_half_pos)
  obtain ⟨f, -, hsmall, hf0, ⟨δ', hδ', rfl⟩, hdir, hf, τ, hτf, hτ, ho, hsf, hK⟩ :=
    X.exists_seifertTube_straight slopeGauge he one_pos (u₀ := u₀) (fun z => (hη z).symm) hd
      (lt_min hε hδ)
  set f := slopeGauge.straightening e δ' (-D.writhe - d) with hfdef
  have hgauge : ∀ p, slopeGauge (f p).2 ≤ min δ (1 / 2) := fun p => by
    have h := hN (x := (f p).2) (by simpa using (hsmall p).2.trans_le (min_le_left _ _))
    rw [Real.dist_eq, slopeGauge.map_zero, sub_zero] at h
    exact (le_abs_self _).trans h.le
  let u : C(Circle, Circle) := ⟨fun z => z ^ (D.writhe + d), by fun_prop⟩
  have hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
      (toSphereThree (X.ribbonMap (f (z, w))) ∈ planeHeightToSphere '' X.stateSurface ↔
        w = ‖w‖ * (u z : ℂ)) := by
    intro z w _
    have hT : toSphereThree (X.ribbonMap (f (z, w))) ∈ planeHeightToSphere '' X.stateSurface ↔
        f (z, w) ∈ X.sweptSet :=
      ⟨fun ⟨q, hq, e⟩ => by
        show planeHeightHomeomorph.symm _ ∈ X.stateSurface
        rw [← toSphereThree_injective e, planeHeightHomeomorph.symm_apply_apply]
        exact hq,
      fun h => ⟨_, h, congrArg toSphereThree (planeHeightHomeomorph.apply_symm_apply _)⟩⟩
    rw [hT]
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hf0, X.zero_mem_sweptSet hfree]
    obtain ⟨hne, hiff⟩ := hdir z w hw
    have hfw : f (z, w) = (z, (f (z, w)).2) := Prod.ext (hsmall (z, w)).1 rfl
    conv_lhs => rw [hfw]
    rw [hsweep z _ hne ((hgauge (z, w)).trans (min_le_left _ _)), hiff, ← Circle.coe_inj,
        Gauge.coe_direction hw,
      div_eq_iff (by simpa using hw), mul_comm]
    exact Iff.rfl
  have hm : D.writhe + d = -2 * (D.numNegative : ℤ) := by
    have := D.numPositive_add_numNegative
    simp only [d, LinkDiagram.writhe_eq_sub]
    omega
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  let g : Circle × ℂ → SphereThree := fun p => toSphereThree (X.ribbonMap (f p))
  let S' : Set SphereThree := planeHeightToSphere '' X.stateSurface
  have hS' : IsClosed S' :=
    ((X.isCompact_stateSurface hfree).image planeHeightToSphere.continuous).isClosed
  have hinj := X.injective_map_openSurfaceMap hfree hP hA hconn
  have hflat' : ∀ p ∈ S', p ∉ tubeCore τ → ∃ e : OpenPartialHomeomorph SphereThree ((ℝ × ℝ) × ℝ),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S' ↔ (e x).2 = 0 := by
    rintro _ ⟨q, hq, rfl⟩ hqK
    obtain ⟨e, hqe, he⟩ := X.exists_flatChart hfree ⟨hq, fun h => hqK (hK ▸
      planeHeightToSphere_mem_sphereImage_iff.2 h)⟩
    have : Nonempty ((ℝ × ℝ) × ℝ) := ⟨q⟩
    let σ : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      { toFun := fun y => ((y.1.2, y.2), y.1.1)
        invFun := fun y => ((y.2, y.1.1), y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨(isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm.trans
      (e.transHomeomorph σ), ⟨⟨q, mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · show (isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm
        (planeHeightToSphere q) ∈ e.source
      rwa [isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph_left_inv]
    · rintro _ ⟨⟨y, -, rfl⟩, hy⟩
      change (isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm
        (planeHeightToSphere y) ∈ e.source at hy
      show _ ↔ (σ (e ((isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm
        (planeHeightToSphere y)))).2 = 0
      rw [isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph_left_inv] at hy ⊢
      exact (isOpenEmbedding_planeHeightToSphere.injective.mem_set_image).trans (he y hy)
  -- the surface less the core is the spatial surface less the knot
  have hsd : planeHeightToSphere '' X.openStateSurface = S' \ tubeCore τ := by
    rw [hK]
    ext x
    constructor
    · rintro ⟨q, ⟨hq, hqK⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hq, fun h => hqK (planeHeightToSphere_mem_sphereImage_iff.1 h)⟩
    · rintro ⟨⟨q, hq, rfl⟩, hqK⟩
      exact ⟨q, ⟨hq, fun h => hqK (planeHeightToSphere_mem_sphereImage_iff.2 h)⟩, rfl⟩
  let θ : X.openStateSurface ≃ₜ (S' \ tubeCore τ : Set SphereThree) :=
    (isOpenEmbedding_planeHeightToSphere.isEmbedding.homeomorphImage X.openStateSurface).trans
      (Homeomorph.setCongr hsd)
  have hθ : ∀ x, (θ x : SphereThree) = planeHeightToSphere x := fun _ => rfl
  let κ : C(↥(tubeCore τ)ᶜ, ↥(K.1.sphereImage)ᶜ) :=
    ⟨fun x => ⟨x.1, hK ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι : C((S' \ tubeCore τ : Set SphereThree), ↥(tubeCore τ)ᶜ) :=
    ⟨fun y => ⟨y.1, y.2.2⟩, by fun_prop⟩
  have hκ : ∀ (z : X.openStateSurface) (γ : Path z z), ((γ.map θ.continuous).map ι.continuous).map κ.continuous =
      γ.map (K.1.complementMap.comp (sdiffToComplement K X.stateSurface)).continuous := fun z γ =>
    Path.ext (funext fun t => rfl)
  have hinj' : ∀ y, Function.Injective (FundamentalGroup.map ι y) := by
    intro y a b hab
    induction a using Path.Homotopic.Quotient.ind with
    | mk γ =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk δ =>
    have h1 := (Path.Homotopic.Quotient.eq.1 hab).map κ
    let γ' := γ.map θ.symm.continuous
    let δ' := δ.map θ.symm.continuous
    have h2 : (γ'.map (K.1.complementMap.comp (sdiffToComplement K X.stateSurface)).continuous).Homotopic
        (δ'.map (K.1.complementMap.comp (sdiffToComplement K X.stateSurface)).continuous) := by
      obtain ⟨H⟩ := h1
      have he : ∀ x, κ (ι x) = K.1.complementMap (sdiffToComplement K X.stateSurface (θ.symm x)) := fun x => by
        conv_lhs => rw [← θ.apply_symm_apply x]
        rfl
      exact ⟨{
        toFun := fun q => H q
        continuous_toFun := map_continuous H
        map_zero_left := fun t => (H.apply_zero t).trans (he _)
        map_one_left := fun t => (H.apply_one t).trans (he _)
        prop' := fun s t ht => (H.prop' s t ht).trans (he _) }⟩
    have h3 : (γ'.map (sdiffToComplement K X.stateSurface).continuous).Homotopic
        (δ'.map (sdiffToComplement K X.stateSurface).continuous) :=
      Path.Homotopic.Quotient.eq.1 ((K.1.bijective_map_complementMap _).1
        (Path.Homotopic.Quotient.eq.2 h2))
    have h4 : γ'.Homotopic δ' :=
      Path.Homotopic.Quotient.eq.1 (@hinj _ (Path.Homotopic.Quotient.mk γ')
        (Path.Homotopic.Quotient.mk δ') (Path.Homotopic.Quotient.eq.2 h3))
    obtain ⟨H⟩ := h4.map ⟨θ, θ.continuous⟩
    exact Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun q => H q
      continuous_toFun := map_continuous H
      map_zero_left := fun t => (H.apply_zero t).trans (θ.apply_symm_apply _)
      map_one_left := fun t => (H.apply_one t).trans (θ.apply_symm_apply _)
      prop' := fun s t ht => (H.prop' s t ht).trans (θ.apply_symm_apply _) }⟩
  have hpc' : IsPathConnected (S' \ tubeCore τ) :=
    hsd ▸ hpc.image planeHeightToSphere.continuous
  have hsurf := isProperlyEmbeddedSurface_exterior hf hτf hray hflat' hS'
  have hT := preimage_boundaryTorus_exterior (f := g) hτf hray hτ
  have hπ := isPi1Injective_exterior hf hτf hray hinj'
  have hmer : ∀ (j : ℤ) (z : (Subtype.val ⁻¹' S' : Set (knotExterior τ))) (γ : Path z z)
      (δ : Path (z : knotExterior τ) z) (p : Torus),
      (∀ t, δ t = hτ.isTubeFamily.boundaryTorus () (p.1, p.2 * Circle.exp (2 * π * j * t))) →
      (γ.map continuous_subtype_val).Homotopic δ → j = 0 := by
    have hmer := X.eq_zero_of_straightened_meridian hfree hP hA hconn (min_le_right δ (1 / 2))
      (fun z x hx h => hsweep z x hx (h.trans (min_le_left _ _))) hδ' _ hgauge hf hτf hK
      (u := u) (fun z => by simp [u, add_comm]) hray
    intro j z γ δ p hδ hγδ
    let e : C((Subtype.val ⁻¹' S' : Set (knotExterior τ)), X.openStateSurface) :=
      ⟨fun y => θ.symm (toSdiffCore τ S' y), θ.symm.continuous.comp (toSdiffCore τ S').continuous⟩
    let T : C(knotExterior τ, ↥(K.1.sphereImage)ᶜ) := κ.comp (knotExteriorToCompl τ)
    have he : ∀ y : (Subtype.val ⁻¹' S' : Set (knotExterior τ)),
        T y.1 = K.1.complementMap (sdiffToComplement K X.stateSurface (e y)) :=
      fun y => Subtype.ext (congrArg Subtype.val (θ.apply_symm_apply (toSdiffCore τ S' y))).symm
    refine hmer j (e z) (γ.map e.continuous) ((δ.map T.continuous).cast (he z).symm (he z).symm)
      p (fun t => congrArg (fun x : knotExterior τ => (x : SphereThree)) (hδ t)) ?_
    obtain ⟨H⟩ := hγδ.map T
    exact ⟨{
      toFun := fun q => H q
      continuous_toFun := map_continuous H
      map_zero_left := fun t => (H.apply_zero t).trans (he _)
      map_one_left := fun t => H.apply_one t
      prop' := fun s t ht => (H.prop' s t ht).trans (he _) }⟩
  have hM := hτ.manifoldBoundary_knotExterior hX
  refine ⟨{
    tube := τ
    isTube := hτ
    isOrientationPreserving := ho
    isSeifertFramed := hsf
    tubeCore_eq := hK
    carrier := Subtype.val ⁻¹' S'
    isProperlyEmbedded := hsurf
    isPathConnected := isPathConnected_exterior hf hτf hray hpc'
    isLocallyFlat := isLocallyFlat_exterior hf hτf hray hflat'
    collar := rayCollar hf hτf
    isOpenEmbedding_collar := isOpenEmbedding_rayCollar hf hτf
    collar_zero := rayCollar_zero hf hτf hτ
    collar_mem_iff := fun x r => ?_
    isPi1Injective := hπ
    eq_zero_of_meridian := hmer
    isBoundaryInjective := fun x y α β hβ hαβ => ?_
    hasEulerChar := hasEulerChar_exterior hf hτf hray
      ((X.hasEulerChar_openStateSurface hfree hA).of_homeomorph θ)
    hasEulerChar_covering := fun E _ _ _ q hq hcard => hasEulerChar_exterior_covering hf hτf hray
      hq hcard two_ne_zero fun F _ p hp hp2 => by
        refine X.hasEulerChar_covering hfree hA (hp.homeomorph_comp θ.symm) (fun o => ?_)
          two_ne_zero
        rw [preimage_comp, show θ.symm ⁻¹' {o} = {θ o} from
          ext fun w => θ.symm_apply_eq]
        exact hp2 _ }⟩
  · refine (rayCollar_mem_iff hf hτf hray x r).trans ?_
    show x.2 = x.1 ^ (D.writhe + d) ↔ x.1 ^ (-(-2 * (D.numNegative : ℤ))) * x.2 = 1
    rw [← hm, zpow_neg, inv_mul_eq_one, eq_comm]
  · have hbd : ∀ a : (Subtype.val ⁻¹' S' : Set (knotExterior τ)),
        a ∈ manifoldBoundary 2 (Subtype.val ⁻¹' S' : Set (knotExterior τ)) ↔
          (a : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ()) := fun a => by
      rw [← Subtype.val_injective.mem_set_image, hsurf.boundary_eq, hM, mem_inter_iff,
        and_iff_right a.2]
    obtain ⟨γ, hγ, hαγ⟩ := exists_homotopic_boundary hτ hX hsurf u hT hπ hmer x y
      ((hbd x).2 (by simpa using hβ 0)) ((hbd y).2 (by simpa using hβ 1)) α
      ⟨β, fun t => hM ▸ hβ t, hαβ⟩
    exact ⟨γ, fun t => (hbd _).1 (hγ t), hαγ⟩

end Crossings

/-- A knot with an `A`-adequate diagram with crossings is isotopic to one with a straight surface
of slope `-2 c₋` in the exterior, of Euler characteristic the circles less the crossings. -/
theorem exists_straightExterior {D : LinkDiagram} {K : Knot} (hD : D.Represents K.1)
    (hA : D.IsAAdequate) (hc : 0 < D.numCrossings) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧ Nonempty (StraightExterior K' (-2 * D.numNegative)
      ((D.stateCircles ∅ : ℤ) - D.numCrossings)) := by
  have : Nonempty (Fin D.numCrossings) := ⟨⟨0, hc⟩⟩
  obtain ⟨K', hiso, ⟨X⟩⟩ := exists_crossings K hD
  exact ⟨K', hiso, X.nonempty_straightExterior hD.choose_spec.2.isPlanar hA
    (hD.isKnotDiagram_iff.2 K.2).isConnected⟩

end Canon.StateSurface

end
