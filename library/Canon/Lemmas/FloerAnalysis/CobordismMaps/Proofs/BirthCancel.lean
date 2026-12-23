/-
A one-handle cancelled by a two-handle through its meridian.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.CycleMap
import Canon.Lemmas.FloerAnalysis.OneHandle.ChainMap
import Canon.Lemmas.FloerAnalysis.OneHandle.Proofs.SummandTriangle

/-!
# A birth of a one-handle and a two-handle

On the connected sum with `S¹ × S²` a third family is made of the old one and the meridian of the
summand, which meets the lower circle once.  When the structures over the triangle are split on
the two pieces, the triangle map at the top of the summand and the crossing of the upper circle
with the meridian is the triangle map of the old families with the crossing of the lower circle
and the meridian added.  So the map of a one-handle followed by that of the two-handle on the
meridian is the map of the stabilisation (Ozsváth and Szabó, holomorphic triangles and invariants
for smooth four-manifolds, section 4.3, the cancellation of a one- and a two-handle).

## Main definitions

* `FloerAnalysis.OneHandle.summandTriangle`: the triangle of the summand in the model.
* `FloerAnalysis.OneHandle.addCrossing`: adding a crossing of the summand to a chain.

## Main results

* `FloerAnalysis.OneHandle.isSplitTriple_birth`: the split triple.
* `FloerAnalysis.OneHandle.triangleMap_birth`: the triangle maps.
* `FloerAnalysis.OneHandle.withCycle_birth`: with a cycle in the second variable.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real TensorProduct

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {γ : Fin D.d → Circle → D.Surface}

variable (c hc) in
/-- The triangle of the summand in the model. -/
def summandTriangle : C(closedBall (0 : ℂ) 1, ModelSurface c) :=
  (exists_summandTriangle c hc).choose

/-- The complement of the band and the meridian is connected. -/
theorem isPreconnected_compl_core_meridian :
    IsPreconnected (handleCore ∪ range handleMeridian)ᶜ := by
  set a := Circle.exp (π / 2)
  have ha : ({a}ᶜ : Set Circle) = (fun u => a * u) '' {1}ᶜ :=
    Set.ext fun u => ⟨fun hu => ⟨a⁻¹ * u, fun h => hu (inv_mul_eq_one.1 h).symm,
      mul_inv_cancel_left a u⟩, by
        rintro ⟨v, hv, rfl⟩ h
        exact hv (mul_eq_left.1 (mem_singleton_iff.1 h))⟩
  have h : (handleCore ∪ range handleMeridian)ᶜ = (fun q : Circle × Circle =>
      AngleTorus.mk q.1 q.2) '' ({a}ᶜ ×ˢ ((fun q : AngleTorus => q.2) '' handleCoreᶜ)) := by
    refine Set.ext fun q => ⟨fun hq => ⟨(q.1, q.2), ⟨fun h1 => hq (Or.inr ⟨q.2, ?_⟩),
      ⟨q, fun h2 => hq (Or.inl h2), rfl⟩⟩, rfl⟩, ?_⟩
    · exact Prod.ext (mem_singleton_iff.1 h1).symm rfl
    · rintro ⟨⟨u, v⟩, ⟨hu, w, hw, rfl⟩, rfl⟩ (h | ⟨t, ht⟩)
      · exact hw h
      · exact hu (congrArg Prod.fst ht).symm
  rw [h, ha]
  exact ((isPreconnected_compl_one.image _ (continuous_const.mul continuous_id).continuousOn).prod
    (isPreconnected_compl_handleCore.image _ AngleTorus.continuous_snd.continuousOn)).image _
      (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn

/-- The three circles of the summand cross one another transversally. -/
theorem transverse_handleMeridian (s t : Circle) :
    ((starRingEnd ℂ) (velocity torusLower s) * velocity handleMeridian t).im ≠ 0 ∧
      ((starRingEnd ℂ) (velocity handleUpper s) * velocity handleMeridian t).im ≠ 0 := by
  rw [contMDiff_handleMeridian.2, velocity_handleUpper,
    show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s]
  simp

omit hc in
/-- An old common point with a crossing of two circles of the summand is a common point of the new
tori. -/
theorem gluePoint_mem_torus {α β : Fin D.d → Circle → D.Surface} {δ δ' : Circle → AngleTorus}
    {q : AngleTorus} (hq : q ∈ range δ ∩ range δ') {y : SymmetricProductSpace D.Surface D.d}
    (hy : y ∈ torus (range ∘ α) ∩ torus (range ∘ β)) :
    gluePoint (oldPiece c) (y, newMap c q) ∈
      torus (range ∘ modelCircles D c α δ) ∩ torus (range ∘ modelCircles D c β δ') := by
  obtain ⟨⟨s, rfl⟩, t, ht⟩ := hq
  constructor
  · show _ ∈ torus fun i => range (modelCircles D c α δ i)
    rw [torus_modelCircles, torus_cons]
    exact mem_image_of_mem _ ⟨hy.1, s, rfl⟩
  · show _ ∈ torus fun i => range (modelCircles D c β δ' i)
    rw [torus_modelCircles, torus_cons]
    exact mem_image_of_mem _ ⟨hy.2, t, congrArg (newMap c) ht⟩

variable (c) in
/-- The chains of two old families with a crossing of two circles of the summand added. -/
def addCrossing {α β : Fin D.d → Circle → D.Surface} {δ δ' : Circle → AngleTorus}
    {q : AngleTorus} (hq : q ∈ range δ ∩ range δ') :
    (↥(torus (range ∘ α) ∩ torus (range ∘ β)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ modelCircles D c α δ) ∩ torus (range ∘ modelCircles D c β δ')) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun y =>
    ⟨gluePoint (oldPiece c) (y.1, newMap c q), gluePoint_mem_torus hq y.2⟩

/-- Adding the only crossing of two circles of the summand is a bijection of the common points. -/
theorem bijective_gluePoint_crossing {α β : Fin D.d → Circle → D.Surface}
    {δ δ' : Circle → AngleTorus} {q : AngleTorus} (hq : q ∈ range δ ∩ range δ')
    (hδ : range (newMap c ∘ δ) ∩ range (newMap c ∘ δ') = {newMap c q})
    (hα : ∀ i, range (α i) ⊆ (oldPiece c).source) (hβ : ∀ i, range (β i) ⊆ (oldPiece c).source)
    (hA : range (newMap c ∘ δ) ⊆ torusBand c) (hB : range (newMap c ∘ δ') ⊆ torusBand c) :
    Function.Bijective fun v : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) =>
      (⟨gluePoint (oldPiece c) (v.1, newMap c q), gluePoint_mem_torus hq v.2⟩ :
        ↥(torus (range ∘ modelCircles D c α δ) ∩ torus (range ∘ modelCircles D c β δ'))) := by
  have hd := disjoint_oldPiece_torusBand c
  have hr : newMap c q ∈ torusBand c := hA (hδ.ge (mem_singleton _)).1
  refine ⟨fun v v' hv => Subtype.ext (congrArg Prod.fst
      (injOn_gluePoint hd (mem_piece_of_mem_torus hα v.2.1 hr)
        (mem_piece_of_mem_torus hα v'.2.1 hr) (congrArg Subtype.val hv))), fun v' => ?_⟩
  have hv : v'.1 ∈ torus (fun i => range (modelCircles D c α δ i)) ∩
      torus (fun i => range (modelCircles D c β δ' i)) := v'.2
  rw [torus_modelCircles, torus_modelCircles, torus_cons_inter hd hα hβ hA hB hδ] at hv
  obtain ⟨v, hv, he⟩ := hv
  exact ⟨⟨v, hv⟩, Subtype.ext he⟩

/-- The crossing of the upper circle with the meridian. -/
theorem upperCorner_mem : upperCorner ∈ range handleUpper ∩ range handleMeridian :=
  handleMeridian_inter.2.ge rfl

/-- The crossing of the lower circle with the meridian. -/
theorem lowerCorner_mem : lowerCorner ∈ range torusLower ∩ range handleMeridian :=
  handleMeridian_inter.1.ge rfl

/-- The lower circle and the meridian cross once in the model. -/
theorem lower_inter_meridian (c : BoundaryCoordinates D.Surface 1)
    (hc : (c.coord 0).target = ball 0 4) :
    range (newMap c ∘ torusLower) ∩ range (newMap c ∘ handleMeridian) =
      {newMap c lowerCorner} := by
  have hsub : range torusLower ∪ range handleMeridian ⊆ (newMap c).source := by
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> rw [newMap_source c hc] <;>
      refine notMem_small_disc torusCoordinates ?_
    exacts [notMem_torusCoord_source_of_mem_core (torusLower_mem_core t),
      handleMeridian_notMem t]
  rw [range_comp (newMap c) torusLower, range_comp (newMap c) handleMeridian,
    ← ((newMap c).injOn.mono hsub).image_inter subset_union_left subset_union_right,
    handleMeridian_inter.1, image_singleton]

variable (hγs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
  (hγp : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
  (hγd : ∀ i t, γ i t ∉ (c.coord 0).source) (hγw : ∀ m i, D.w m ∉ range (γ i))

include hc hγs hγp hγd

/-- The third family of the model is a family of curves. -/
theorem isCurveFamily_birth (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) :
    CurveFamily.IsCurveFamily (modelCircles D c γ handleMeridian) := by
  have hγo : ∀ i t, γ i t ∈ (oldMap c).source := fun i t => by
    rw [oldMap_source]; exact notMem_small_disc c (hγd i t)
  exact PointedDiagram.isCurveFamily_of_isSmoothEmbedding (oneHandleDiagram D c hc hdis)
    (isSmoothEmbedding_modelCircles hc hγo hγs handleMeridian_notMem
      (fun _ _ h => congrArg Prod.snd h) contMDiff_handleMeridian.1
      fun s => by rw [contMDiff_handleMeridian.2]; exact Complex.I_ne_zero)
    (disjoint_modelCircles hc hγo hγp handleMeridian_notMem)

omit hγs hγp in
include hdis in
/-- The third family crosses the two others when the old one does. -/
theorem crosses_birth (h₁ : CurveFamily.Crosses D.lower γ) (h₂ : CurveFamily.Crosses D.upper γ) :
    CurveFamily.Crosses (oneHandleDiagram D c hc hdis).lower
        (modelCircles D c γ handleMeridian) ∧
      CurveFamily.Crosses (oneHandleDiagram D c hc hdis).upper
        (modelCircles D c γ handleMeridian) := by
  obtain ⟨hl, hu, -⟩ := notMem_coord_source D c hdis
  exact ⟨crosses_modelCircles hc hl hγd h₁
      (fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t))
      handleMeridian_notMem fun s t _ => (transverse_handleMeridian s t).1,
    crosses_modelCircles hc hu hγd h₂
      (fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t))
      handleMeridian_notMem fun s t _ => (transverse_handleMeridian s t).2⟩

omit hγs hγp in
include hdis in
/-- The lower crossing added is an isomorphism of the chains: the stabilisation. -/
theorem bijective_addCrossing_lower :
    Function.Bijective (addCrossing (α := D.lower) (β := γ) c lowerCorner_mem) := by
  obtain ⟨hls, -, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have h := bijective_gluePoint_crossing (α := D.lower) (β := γ) lowerCorner_mem
    (lower_inter_meridian c hc) hls
    (fun i => range_subset_iff.2 fun t => mem_oldPiece_source c hc (hγd i t))
    ((summandCircles_subset c).1.trans (summandCore_subset_torusBand c hc))
    (range_subset_iff.2 fun t => newMap_mem_torusBand c hc (handleMeridian_notMem t))
  exact ⟨Finsupp.mapDomain_injective h.1, Finsupp.mapDomain_surjective h.2⟩

include hdis in
/-- Adding the triangle of the summand keeps the index of every class. -/
theorem keepsIndex_birth (h₁ : CurveFamily.Crosses D.lower γ)
    (h₂ : CurveFamily.Crosses D.upper γ) :
    IsSplitTriple.KeepsIndex (oldPiece c) (summandTriangle c hc) (summandTop c)
      (newMap c upperCorner) (newMap c lowerCorner) (range ∘ D.lower) (range ∘ D.upper) (range ∘ γ)
      (range ∘ (oneHandleDiagram D c hc hdis).lower)
      (range ∘ (oneHandleDiagram D c hc hdis).upper)
      (range ∘ modelCircles D c γ handleMeridian) := by
  obtain ⟨φ, hφ, hw, hcore, -, hstr, -⟩ := (exists_summandTriangle c hc).choose_spec
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  obtain ⟨cl, vl⟩ := contMDiff_newMap_comp c hc (δ := torusLower)
    (fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t))
    (AngleTorus.contMDiff_fst 1)
    fun s => by
      rw [show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s]
      exact one_ne_zero
  obtain ⟨cu, vu⟩ := contMDiff_newMap_comp c hc (δ := handleUpper)
    (fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t))
    contMDiff_handleUpper velocity_handleUpper_ne_zero
  obtain ⟨cm, vm⟩ := contMDiff_newMap_comp c hc handleMeridian_notMem contMDiff_handleMeridian.1
    fun s => by rw [contMDiff_handleMeridian.2]; exact Complex.I_ne_zero
  obtain ⟨hx₁, hx₂⟩ := crosses_birth (hdis := hdis) hγd h₁ h₂
  exact keepsIndex_of_isStraightTriangle (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2 hφ
    (fun z => summandCore_subset_torusBand c hc (hcore z)) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c)
    D.isCurveFamily_lower D.isCurveFamily_upper
    (PointedDiagram.isCurveFamily_of_isSmoothEmbedding D hγs hγp) D.crosses h₂ h₁
    (oneHandleDiagram D c hc hdis).isCurveFamily_lower
    (oneHandleDiagram D c hc hdis).isCurveFamily_upper
    (isCurveFamily_birth (hc := hc) hγs hγp hγd hdis) (oneHandleDiagram D c hc hdis).crosses hx₂ hx₁
    (finRotate (D.d + 1)) cl cu cm vl vu vm
    (range_modelCircles D.lower torusLower) (range_modelCircles D.upper handleUpper)
    (range_modelCircles γ handleMeridian) hls hus
    (fun i => range_subset_iff.2 fun t => mem_oldPiece_source c hc (hγd i t)) hw hstr

omit hγs hγp in
include hγw hdis in
/-- The old basepoints are off the third family of the model. -/
theorem w_notMem_birth (i : Fin D.k) (j : Fin (D.d + 1)) :
    oldMap c (D.w i) ∉ range (modelCircles D c γ handleMeridian j) := by
  obtain ⟨-, -, hws⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hi : oldMap c (D.w i) ∉
      oldMap c '' (⋃ k, range (γ k)) ∪ newMap c '' range handleMeridian := by
    rintro (⟨x, hx, he⟩ | h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      obtain ⟨t, rfl⟩ := hk
      exact hγw i k ⟨t, (oldMap c).injOn
        (oldPiece_source_subset c (mem_oldPiece_source c hc (hγd k t)))
        (oldPiece_source_subset c (hws i)) he⟩
    · exact oldMap_notMem_newMap_image c (oldPiece_source_subset c (hws i))
        (Set.disjoint_right.2 (forall_mem_range.2 handleMeridian_notMem)) hc h
  rw [← iUnion_range_modelCircles] at hi
  exact fun h => hi (mem_iUnion.2 ⟨j, h⟩)

include hdis in
/-- The neck of a birth lies in the regions of a basepoint, when the point of the sum does. -/
theorem neck_birth {m : Fin D.k}
    (hm : c.point 0 ∈ connectedComponentIn
      (⋃ j, range (D.lower j) ∪ range (D.upper j) ∪ range (γ j))ᶜ (D.w m)) :
    (∀ p, p ∉ (oldPiece c).source → p ∈ connectedComponentIn
      (⋃ j, range (D.lower j) ∪ range (D.upper j) ∪ range (γ j))ᶜ (D.w m)) ∧
    ∀ p, p ∉ (oldPiece c).target ∪ torusBand c → p ∈ connectedComponentIn
      (⋃ j, range ((oneHandleDiagram D c hc hdis).lower j) ∪
        range ((oneHandleDiagram D c hc hdis).upper j) ∪
        range (modelCircles D c γ handleMeridian j))ᶜ (oldMap c (D.w m)) := by
  obtain ⟨hl, hu, hw0⟩ := notMem_coord_source D c hdis
  have hγc := PointedDiagram.isCurveFamily_of_isSmoothEmbedding D hγs hγp
  set Cv : Set D.Surface := ⋃ j, range (D.lower j) ∪ range (D.upper j) ∪ range (γ j) with hCv
  have hCvc : IsClosed Cv := isClosed_iUnion_of_finite fun j =>
    ((D.isClosed_circles j).1.union (D.isClosed_circles j).2).union
      (isCompact_range (hγc.continuous j)).isClosed
  have hCvd : Disjoint (c.coord 0).source Cv := Set.disjoint_right.2 fun x hx => by
    obtain ⟨j, (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩⟩ := mem_iUnion.1 hx
    exacts [hl j t, hu j t, hγd j t]
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hp' : p ∈ (c.coord 0).source := not_not.1 fun h => hp (mem_oldPiece_source c hc h)
    rw [connectedComponentIn_eq hm]
    refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0)
      (fun x hx hU => Set.disjoint_left.1 hCvd hx hU) hp'
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  · have hU : IsClosed (handleCore ∪ range handleMeridian) :=
      isCompact_handleCore.isClosed.union
        (isCompact_range (AngleTorus.continuous_mk continuous_const continuous_id)).isClosed
    have h := mem_component_neck (hc := hc) hCvc hCvd (hw0 m) hm hU.isOpen_compl
      isPreconnected_compl_core_meridian
      (fun y hy hy' => hy'.elim (fun h => notMem_torusCoord_source_of_mem_core h hy)
        fun ⟨t, ht⟩ => handleMeridian_notMem t (ht ▸ hy))
      (T := range torusLower ∪ range handleUpper ∪ range handleMeridian)
      (disjoint_compl_left.mono_right (union_subset_union_left _ circles_subset_handleCore)) hp
    show p ∈ connectedComponentIn _ (oldMap c (D.w m))
    convert h using 3
    refine congrArg (fun V : Set (ModelSurface c) => connectedComponentIn Vᶜ (oldMap c (D.w m))) ?_
    rw [hCv, iUnion_union_distrib, iUnion_union_distrib]
    show (⋃ i, range (modelCircles D c D.lower torusLower i)) ∪
      (⋃ i, range (modelCircles D c D.upper handleUpper i)) ∪
      (⋃ i, range (modelCircles D c γ handleMeridian i)) = _
    simp only [iUnion_range_modelCircles, iUnion_union_distrib, image_union]
    ac_rfl

variable (hreg : ∃ m, c.point 0 ∈ connectedComponentIn
    (⋃ j, range (D.lower j) ∪ range (D.upper j) ∪ range (γ j))ᶜ (D.w m))
  {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℂ → ∀ x : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x}
  (hstd : ∀ p, p ∉ (oldPiece c).source ∨ p ∈ range D.w → IsFamilyStandardNear J p)
  (hstd' : ∀ p, p ∉ (oldPiece c).target ∪ torusBand c ∨ p ∈ range (oldMap c ∘ D.w) →
    IsFamilyStandardNear J' p)
  (hsplit : ∃ K : ℂ → ModelSurface c → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
    (∀ z ∈ ball (0 : ℂ) 1, Stab.IsSplit (oldPiece c) (torusBand c) (fun _ => K z) fun _ => J' z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ q ∈ summandCore c, ∀ x : SymmetricProductSpace D.Surface D.d,
        (∀ p ∈ points x, p ∈ (oldPiece c).source) → K z q x = J z x)

include hdis hγw hreg hstd hstd' hsplit

/-- **The split triple of a birth.** -/
theorem isSplitTriple_birth :
    IsSplitTriple (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ handleUpper)) (range (newMap c ∘ handleMeridian)) (summandTop c)
      (newMap c upperCorner) (newMap c lowerCorner) (summandTriangle c hc)
      (range ∘ D.lower) (range ∘ D.upper) (range ∘ γ) D.w J
      (range ∘ (oneHandleDiagram D c hc hdis).lower)
      (range ∘ (oneHandleDiagram D c hc hdis).upper)
      (range ∘ modelCircles D c γ handleMeridian) (oldMap c ∘ D.w) J' := by
  obtain ⟨φ, hφ, hw, hcore, hol, hstr, huniq⟩ := (exists_summandTriangle c hc).choose_spec
  obtain ⟨hls, hus, hws⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  obtain ⟨hsl, hsu⟩ := summandCircles_subset c
  have hband := summandCore_subset_torusBand c hc
  obtain ⟨m₀, hm₀⟩ := hreg
  obtain ⟨hn, hn'⟩ := neck_birth (hc := hc) (hdis := hdis) hγs hγp hγd hm₀
  refine
    { contMDiffOn := (contMDiffOn_oldPiece c).1
      contMDiffOn_symm := (contMDiffOn_oldPiece c).2
      disjoint := disjoint_oldPiece_torusBand c
      isOpen := isOpen_torusBand c
      lower_new := hsl.trans hband
      middle_new := hsu.trans hband
      upper_new := range_subset_iff.2 fun t =>
        newMap_mem_torusBand c hc (handleMeridian_notMem t)
      triangle := hw
      triangle_mem := fun z => hband (hcore z)
      triangle_smooth := hol
      triangle_unique := huniq
      lower_source := hls
      middle_source := hus
      upper_source := fun i => range_subset_iff.2 fun t => mem_oldPiece_source c hc (hγd i t)
      torus_lower := torus_modelCircles D.lower torusLower
      torus_middle := torus_modelCircles D.upper handleUpper
      torus_upper := torus_modelCircles γ handleMeridian
      w_off := fun i j => ⟨(D.w_notMem_circle i j).1, (D.w_notMem_circle i j).2, hγw i j⟩
      w_off' := fun i j => ⟨((oneHandleDiagram D c hc hdis).w_notMem_circle i j).1,
        ((oneHandleDiagram D c hc hdis).w_notMem_circle i j).2,
        w_notMem_birth (hc := hc) (hdis := hdis) hγd hγw i j⟩
      w_source := hws
      w_eq := fun i => rfl
      standard_w := fun i => hstd _ (Or.inr ⟨i, rfl⟩)
      standard_w' := fun i => hstd' _ (Or.inr ⟨i, rfl⟩)
      exists_split := ?_
      neck := fun p hp => ⟨⟨m₀, hn p hp⟩, hstd p (Or.inl hp)⟩
      neck' := fun p hp => ⟨⟨m₀, hn' p hp⟩, hstd' p (Or.inl hp)⟩ }
  obtain ⟨K, hK, hKJ⟩ := hsplit
  refine ⟨K, hK, fun z hz x hx => ?_⟩
  rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
  exact hKJ z hz _ (hcore _) x hx

/-- **The triangle map of a birth**: at the top of the summand and the crossing of the upper
circle with the meridian it is the old one with the crossing of the lower circle and the meridian
added. -/
theorem triangleMap_birth (h₁ : CurveFamily.Crosses D.lower γ)
    (h₂ : CurveFamily.Crosses D.upper γ) :
    triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ (oneHandleDiagram D c hc hdis).upper)
          (range ∘ modelCircles D c γ handleMeridian) (oldMap c ∘ D.w) J' ∘ₗ
        TensorProduct.map (oneHandleMap hc hdis)
          (addCrossing (α := D.upper) (β := γ) c upperCorner_mem) =
      addCrossing (α := D.lower) (β := γ) c lowerCorner_mem ∘ₗ
        triangleMap (range ∘ D.lower) (range ∘ D.upper) (range ∘ γ) D.w J :=
  (isSplitTriple_birth (hdis := hdis) hγs hγp hγd hγw hreg hstd hstd' hsplit).triangleMap_comp
    (keepsIndex_birth (hdis := hdis) hγs hγp hγd h₁ h₂) (lower_inter_meridian c hc)

/-- **The cancellation**: the map of the one-handle, then the triangle map with an old cycle and
the crossing of the upper circle with the meridian, is the old map followed by the stabilisation. -/
theorem withCycle_birth (h₁ : CurveFamily.Crosses D.lower γ)
    (h₂ : CurveFamily.Crosses D.upper γ)
    (θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ γ)) →₀ ZMod 2) :
    TwoHandle.withCycle
        (triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ (oneHandleDiagram D c hc hdis).upper)
          (range ∘ modelCircles D c γ handleMeridian) (oldMap c ∘ D.w) J')
        (addCrossing (α := D.upper) (β := γ) c upperCorner_mem θ) ∘ₗ oneHandleMap hc hdis =
      addCrossing (α := D.lower) (β := γ) c lowerCorner_mem ∘ₗ
        TwoHandle.withCycle (triangleMap (range ∘ D.lower) (range ∘ D.upper) (range ∘ γ) D.w J) θ :=
  LinearMap.ext fun x => LinearMap.congr_fun
    (triangleMap_birth (hdis := hdis) hγs hγp hγd hγw hreg hstd hstd' hsplit h₁ h₂) (x ⊗ₜ θ)

end FloerAnalysis.OneHandle
