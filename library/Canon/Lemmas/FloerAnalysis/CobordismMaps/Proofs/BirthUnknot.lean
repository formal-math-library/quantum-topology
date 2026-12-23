/-
A two-handle on an unknot cancelled by a three-handle.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.BirthCancel
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.OneHandle.Proofs.MirrorTriangle

/-!
# A birth of a two-handle and a three-handle

On the connected sum with `S¹ × S²` a third family is made of the old one and the meridian of the
summand.  With this family in the middle the triangles between the lower circle, the meridian and
the upper circle end at the bottom, so when the structures over the triangle are split on the two
pieces, the map of a three-handle after the triangle map at the two crossings of the meridian is
the triangle map of the old families.  So the map of the two-handle on a small unknot with framing
zero, which starts from the stabilisation, followed by that of the three-handle is the map of the
old two-handles (Ozsváth and Szabó, holomorphic triangles and invariants for smooth
four-manifolds, section 4.3, the cancellation of a two- and a three-handle).

## Main definitions

* `FloerAnalysis.OneHandle.bottomTriangle`: the triangle at the bottom in the model.

## Main results

* `FloerAnalysis.OneHandle.isSplitTriple_unknot`: the split triple.
* `FloerAnalysis.OneHandle.threeHandleMap_triangleMap_unknot`: the triangle maps.
* `FloerAnalysis.OneHandle.withCycle_unknot`: with a cycle in the second variable.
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
/-- The triangle at the bottom of the summand in the model. -/
def bottomTriangle : C(closedBall (0 : ℂ) 1, ModelSurface c) :=
  (exists_bottomTriangle c hc).choose

variable (hγs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
  (hγp : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
  (hγd : ∀ i t, γ i t ∉ (c.coord 0).source) (hγw : ∀ m i, D.w m ∉ range (γ i))

include hc hdis hγs hγp hγd

/-- Adding the triangle at the bottom keeps the index of every class. -/
theorem keepsIndex_unknot (h₁ : CurveFamily.Crosses D.lower γ)
    (h₂ : CurveFamily.Crosses D.upper γ) :
    IsSplitTriple.KeepsIndex (oldPiece c) (bottomTriangle c hc) (newMap c lowerCorner)
      (newMap c upperCorner) (summandBottom c) (range ∘ D.lower) (range ∘ γ) (range ∘ D.upper)
      (range ∘ (oneHandleDiagram D c hc hdis).lower)
      (range ∘ modelCircles D c γ handleMeridian)
      (range ∘ (oneHandleDiagram D c hc hdis).upper) := by
  obtain ⟨φ, hφ, hw, hcore, -, hstr, -⟩ := (exists_bottomTriangle c hc).choose_spec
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
    (disjoint_oldPiece_torusBand c) D.isCurveFamily_lower
    (PointedDiagram.isCurveFamily_of_isSmoothEmbedding D hγs hγp) D.isCurveFamily_upper
    h₁ (Duality.crosses_symm h₂) D.crosses
    (oneHandleDiagram D c hc hdis).isCurveFamily_lower
    (isCurveFamily_birth (hc := hc) hγs hγp hγd hdis)
    (oneHandleDiagram D c hc hdis).isCurveFamily_upper
    hx₁ (Duality.crosses_symm hx₂) (oneHandleDiagram D c hc hdis).crosses
    (finRotate (D.d + 1)) cl cm cu vl vm vu
    (range_modelCircles D.lower torusLower) (range_modelCircles γ handleMeridian)
    (range_modelCircles D.upper handleUpper) hls
    (fun i => range_subset_iff.2 fun t => mem_oldPiece_source c hc (hγd i t)) hus hw hstr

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

include hγw hreg hstd hstd' hsplit

/-- **The split triple of a birth of a two- and a three-handle.** -/
theorem isSplitTriple_unknot :
    IsSplitTriple (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ handleMeridian)) (range (newMap c ∘ handleUpper)) (newMap c lowerCorner)
      (newMap c upperCorner) (summandBottom c) (bottomTriangle c hc)
      (range ∘ D.lower) (range ∘ γ) (range ∘ D.upper) D.w J
      (range ∘ (oneHandleDiagram D c hc hdis).lower)
      (range ∘ modelCircles D c γ handleMeridian)
      (range ∘ (oneHandleDiagram D c hc hdis).upper) (oldMap c ∘ D.w) J' := by
  obtain ⟨φ, hφ, hw, hcore, hol, hstr, huniq⟩ := (exists_bottomTriangle c hc).choose_spec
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
      middle_new := range_subset_iff.2 fun t =>
        newMap_mem_torusBand c hc (handleMeridian_notMem t)
      upper_new := hsu.trans hband
      triangle := hw
      triangle_mem := fun z => hband (hcore z)
      triangle_smooth := hol
      triangle_unique := huniq
      lower_source := hls
      middle_source := fun i => range_subset_iff.2 fun t => mem_oldPiece_source c hc (hγd i t)
      upper_source := hus
      torus_lower := torus_modelCircles D.lower torusLower
      torus_middle := torus_modelCircles γ handleMeridian
      torus_upper := torus_modelCircles D.upper handleUpper
      w_off := fun i j => ⟨(D.w_notMem_circle i j).1, hγw i j, (D.w_notMem_circle i j).2⟩
      w_off' := fun i j => ⟨((oneHandleDiagram D c hc hdis).w_notMem_circle i j).1,
        w_notMem_birth (hc := hc) (hdis := hdis) hγd hγw i j,
        ((oneHandleDiagram D c hc hdis).w_notMem_circle i j).2⟩
      w_source := hws
      w_eq := fun i => rfl
      standard_w := fun i => hstd _ (Or.inr ⟨i, rfl⟩)
      standard_w' := fun i => hstd' _ (Or.inr ⟨i, rfl⟩)
      exists_split := ?_
      neck := fun p hp => ⟨⟨m₀, ?_⟩, hstd p (Or.inl hp)⟩
      neck' := fun p hp => ⟨⟨m₀, ?_⟩, hstd' p (Or.inl hp)⟩ }
  · obtain ⟨K, hK, hKJ⟩ := hsplit
    refine ⟨K, hK, fun z hz x hx => ?_⟩
    rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
    exact hKJ z hz _ (hcore _) x hx
  · simpa only [Function.comp_apply, union_right_comm] using hn p hp
  · have h := hn' p hp
    simp only [union_right_comm] at h
    exact h

/-- **The triangle map of a birth of a two- and a three-handle**: the map of a three-handle after
it, at the crossings of the meridian, is the old one. -/
theorem threeHandleMap_triangleMap_unknot (h₁ : CurveFamily.Crosses D.lower γ)
    (h₂ : CurveFamily.Crosses D.upper γ) :
    threeHandleMap hc hdis ∘ₗ
        triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ modelCircles D c γ handleMeridian)
          (range ∘ (oneHandleDiagram D c hc hdis).upper) (oldMap c ∘ D.w) J' ∘ₗ
        TensorProduct.map (addCrossing (α := D.lower) (β := γ) c lowerCorner_mem)
          (addCrossing (α := γ) (β := D.upper) c upperCorner_mem.symm) =
      triangleMap (range ∘ D.lower) (range ∘ γ) (range ∘ D.upper) D.w J := by
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  have : Finite ↥((torus (range ∘ (oneHandleDiagram D c hc hdis).lower :
        Fin (D.d + 1) → Set (ModelSurface c)) ∩
      torus (range ∘ (oneHandleDiagram D c hc hdis).upper :
        Fin (D.d + 1) → Set (ModelSurface c))) :
      Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))) :=
    (oneHandleDiagram D c hc hdis).finite_generator
  exact (isSplitTriple_unknot (hdis := hdis) hγs hγp hγd hγw hreg hstd hstd'
    hsplit).lcomapDomain_triangleMap (keepsIndex_unknot (hdis := hdis) hγs hγp hγd h₁ h₂)

/-- **The cancellation**: the triangle map with an old cycle and the crossing of the meridian with
the upper circle, from a stabilised chain, then the map of the three-handle, is the old map. -/
theorem withCycle_unknot (h₁ : CurveFamily.Crosses D.lower γ)
    (h₂ : CurveFamily.Crosses D.upper γ)
    (θ : ↥(torus (range ∘ γ) ∩ torus (range ∘ D.upper)) →₀ ZMod 2) :
    threeHandleMap hc hdis ∘ₗ
        TwoHandle.withCycle
          (triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
            (range ∘ modelCircles D c γ handleMeridian)
            (range ∘ (oneHandleDiagram D c hc hdis).upper) (oldMap c ∘ D.w) J')
          (addCrossing (α := γ) (β := D.upper) c upperCorner_mem.symm θ) ∘ₗ
        addCrossing (α := D.lower) (β := γ) c lowerCorner_mem =
      TwoHandle.withCycle (triangleMap (range ∘ D.lower) (range ∘ γ) (range ∘ D.upper) D.w J) θ :=
  LinearMap.ext fun x => LinearMap.congr_fun
    (threeHandleMap_triangleMap_unknot (hdis := hdis) hγs hγp hγd hγw hreg hstd hstd' hsplit
      h₁ h₂) (x ⊗ₜ θ)

end FloerAnalysis.OneHandle
