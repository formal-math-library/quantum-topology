/-
Births of cancelling handles on homology.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.BirthUnknot

/-!
# Births on homology

Adding the only crossing of two circles of the summand commutes with the differentials of split
paths.  So with an old cycle the crossing of the upper circle with the meridian gives a cycle, and
on homology the map of a one-handle followed by that of the two-handle is the old map followed
by the stabilisation, and that of the two-handle on a small unknot followed by that of the
three-handle, from a stabilised class, is the old map (Ozsváth and Szabó, holomorphic triangles
and invariants for smooth four-manifolds, section 4.3).

## Main results

* `FloerAnalysis.OneHandle.addCrossing_comp_hatFloerDifferential`: the differentials.
* `FloerAnalysis.OneHandle.cycleMap_birth`: a birth of indices one and two.
* `FloerAnalysis.OneHandle.cycleMap_unknot`: a birth of indices two and three.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real TensorProduct

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}

/-- **Adding a lone crossing commutes with the differentials**: when two circles of the summand
cross once and the paths are split, adding the crossing carries the hat differential of two old
families with finitely many counted discs to that of the families of the model. -/
theorem addCrossing_comp_hatFloerDifferential {α β : Fin D.d → Circle → D.Surface}
    [Finite ↥(torus (range ∘ α) ∩ torus (range ∘ β))]
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) {δ δ' : Circle → AngleTorus}
    (hα' : CurveFamily.IsCurveFamily (modelCircles D c α δ))
    (hβ' : CurveFamily.IsCurveFamily (modelCircles D c β δ'))
    (hαβ' : CurveFamily.Crosses (modelCircles D c α δ) (modelCircles D c β δ'))
    {q : AngleTorus} (hq : q ∈ range δ ∩ range δ')
    (hδ : range (newMap c ∘ δ) ∩ range (newMap c ∘ δ') = {newMap c q})
    {C : Set (ModelSurface c)}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace (ModelSurface c) (D.d + 1),
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x}
    (h : IsSplitAlong (oldPiece c) (torusBand c) (range (newMap c ∘ δ)) (range (newMap c ∘ δ')) C
      (range ∘ α) (range ∘ β) D.w J (range ∘ modelCircles D c α δ) (range ∘ modelCircles D c β δ')
      (oldMap c ∘ D.w) J')
    (hfin : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)),
      Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1 //
          IsCounted (range ∘ α) (range ∘ β) D.w φ},
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1
          φ.1)) :
    addCrossing c hq ∘ₗ
        hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ β) D.w D.w J =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ modelCircles D c α δ)
          (range ∘ modelCircles D c β δ') (oldMap c ∘ D.w) (oldMap c ∘ D.w) J' ∘ₗ
        addCrossing c hq := by
  have hb := bijective_gluePoint_crossing hq hδ h.lower_source h.upper_source h.lower_new
    h.upper_new
  have : Finite ↥(torus (range ∘ modelCircles D c α δ) ∩ torus (range ∘ modelCircles D c β δ')) :=
    Finite.of_surjective _ hb.2
  refine (Finsupp.basisSingleOne (R := ZMod 2)).ext fun x => ?_
  simp only [Finsupp.coe_basisSingleOne]
  ext v
  obtain ⟨y, rfl⟩ := hb.2 v
  refine Eq.trans (Finsupp.mapDomain_apply hb.1 _ _) ?_
  have e : addCrossing c hq (Finsupp.single x 1) =
      Finsupp.single ⟨gluePoint (oldPiece c) (x.1, newMap c q), gluePoint_mem_torus hq x.2⟩ 1 :=
    Finsupp.mapDomain_single
  have hp : newMap c q ∈ range (newMap c ∘ δ) ∩ range (newMap c ∘ δ') := hδ.ge (mem_singleton _)
  refine Eq.trans ?_ (congrArg (fun w => hatFloerDifferential SymmetricProductSpace.mk
    (range ∘ modelCircles D c α δ) (range ∘ modelCircles D c β δ') (oldMap c ∘ D.w)
    (oldMap c ∘ D.w) J' w _) e).symm
  exact (h.single_apply_eq hp (fun u hu hu' hs μ =>
    hasClassMaslovIndex_glueDisk_iff h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint hα hβ
      hαβ hα' hβ' hαβ' (finRotate (D.d + 1)) h.lower_new hp.1 hp.2 (range_modelCircles α δ)
      (range_modelCircles β δ') h.lower_source h.upper_source hs hu hu' μ)
    x.2 y.2 _ _ (hfin x y)).symm

variable {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {γ : Fin D.d → Circle → D.Surface}
  (hγs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
  (hγp : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
  (hγd : ∀ i t, γ i t ∉ (c.coord 0).source) (hγw : ∀ m i, D.w m ∉ range (γ i))
  (hreg : ∃ m, c.point 0 ∈ connectedComponentIn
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
  (h₁ : CurveFamily.Crosses D.lower γ) (h₂ : CurveFamily.Crosses D.upper γ)

include hγs hγp hγd hγw hreg hstd hstd' hsplit h₁ h₂

/-- **A birth of a one- and a two-handle on homology**: when the maps below are chain maps, the
map of the one-handle followed by that of the two-handle on the meridian, at the cycle made of an
old one and the crossing of the upper circle with the meridian, is the old map followed by the
stabilisation. -/
theorem cycleMap_birth {dA : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2)}
    {dA' : ((oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2) →ₗ[ZMod 2]
      ((oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2)}
    {dB : (↥(torus (range ∘ D.upper) ∩ torus (range ∘ γ)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ D.upper) ∩ torus (range ∘ γ)) →₀ ZMod 2)}
    {dB' : (↥(torus (range ∘ (oneHandleDiagram D c hc hdis).upper) ∩
        torus (range ∘ modelCircles D c γ handleMeridian)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ (oneHandleDiagram D c hc hdis).upper) ∩
        torus (range ∘ modelCircles D c γ handleMeridian)) →₀ ZMod 2)}
    {dC : (↥(torus (range ∘ D.lower) ∩ torus (range ∘ γ)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ D.lower) ∩ torus (range ∘ γ)) →₀ ZMod 2)}
    {dC' : (↥(torus (range ∘ (oneHandleDiagram D c hc hdis).lower) ∩
        torus (range ∘ modelCircles D c γ handleMeridian)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ (oneHandleDiagram D c hc hdis).lower) ∩
        torus (range ∘ modelCircles D c γ handleMeridian)) →₀ ZMod 2)}
    (hf : dC ∘ₗ triangleMap (range ∘ D.lower) (range ∘ D.upper) (range ∘ γ) D.w J =
      triangleMap (range ∘ D.lower) (range ∘ D.upper) (range ∘ γ) D.w J ∘ₗ
        tensorDifferential dA dB)
    (hf' : dC' ∘ₗ triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ (oneHandleDiagram D c hc hdis).upper)
          (range ∘ modelCircles D c γ handleMeridian) (oldMap c ∘ D.w) J' =
      triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ (oneHandleDiagram D c hc hdis).upper)
          (range ∘ modelCircles D c γ handleMeridian) (oldMap c ∘ D.w) J' ∘ₗ
        tensorDifferential dA' dB')
    (hone : oneHandleMap hc hdis ∘ₗ dA = dA' ∘ₗ oneHandleMap hc hdis)
    (hB : addCrossing (α := D.upper) (β := γ) c upperCorner_mem ∘ₗ dB =
      dB' ∘ₗ addCrossing (α := D.upper) (β := γ) c upperCorner_mem)
    (hC : addCrossing (α := D.lower) (β := γ) c lowerCorner_mem ∘ₗ dC =
      dC' ∘ₗ addCrossing (α := D.lower) (β := γ) c lowerCorner_mem)
    (θ : LinearMap.ker dB) :
    TwoHandle.cycleMap hf' ⟨_, mem_ker_of_chainMap _ hB θ⟩ ∘ₗ
        homologyMap (oneHandleMap hc hdis) hone =
      homologyMap (addCrossing (α := D.lower) (β := γ) c lowerCorner_mem) hC ∘ₗ
        TwoHandle.cycleMap hf θ := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, rfl⟩ := homologyMk_surjective dA a
  exact congrArg (homologyMk dC') (Subtype.ext (LinearMap.congr_fun
    (withCycle_birth (hdis := hdis) hγs hγp hγd hγw hreg hstd hstd' hsplit h₁ h₂ θ.1) x.1))

/-- **A birth of a two- and a three-handle on homology**: when the maps below are chain maps,
from a stabilised class the map of the two-handle on the meridian, at the cycle made of an old one
and the crossing of the meridian with the upper circle, followed by that of the three-handle is the
old map. -/
theorem cycleMap_unknot
    {dA : (↥(torus (range ∘ D.lower) ∩ torus (range ∘ γ)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ D.lower) ∩ torus (range ∘ γ)) →₀ ZMod 2)}
    {dA' : (↥(torus (range ∘ (oneHandleDiagram D c hc hdis).lower) ∩
        torus (range ∘ modelCircles D c γ handleMeridian)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ (oneHandleDiagram D c hc hdis).lower) ∩
        torus (range ∘ modelCircles D c γ handleMeridian)) →₀ ZMod 2)}
    {dB : (↥(torus (range ∘ γ) ∩ torus (range ∘ D.upper)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ γ) ∩ torus (range ∘ D.upper)) →₀ ZMod 2)}
    {dB' : (↥(torus (range ∘ modelCircles D c γ handleMeridian) ∩
        torus (range ∘ (oneHandleDiagram D c hc hdis).upper)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus (range ∘ modelCircles D c γ handleMeridian) ∩
        torus (range ∘ (oneHandleDiagram D c hc hdis).upper)) →₀ ZMod 2)}
    {dC : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2)}
    {dC' : ((oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2) →ₗ[ZMod 2]
      ((oneHandleDiagram D c hc hdis).Generator →₀ ZMod 2)}
    (hf : dC ∘ₗ triangleMap (range ∘ D.lower) (range ∘ γ) (range ∘ D.upper) D.w J =
      triangleMap (range ∘ D.lower) (range ∘ γ) (range ∘ D.upper) D.w J ∘ₗ
        tensorDifferential dA dB)
    (hf' : dC' ∘ₗ triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ modelCircles D c γ handleMeridian)
          (range ∘ (oneHandleDiagram D c hc hdis).upper) (oldMap c ∘ D.w) J' =
      triangleMap (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ modelCircles D c γ handleMeridian)
          (range ∘ (oneHandleDiagram D c hc hdis).upper) (oldMap c ∘ D.w) J' ∘ₗ
        tensorDifferential dA' dB')
    (hthree : threeHandleMap hc hdis ∘ₗ dC' = dC ∘ₗ threeHandleMap hc hdis)
    (hA : addCrossing (α := D.lower) (β := γ) c lowerCorner_mem ∘ₗ dA =
      dA' ∘ₗ addCrossing (α := D.lower) (β := γ) c lowerCorner_mem)
    (hB : addCrossing (α := γ) (β := D.upper) c upperCorner_mem.symm ∘ₗ dB =
      dB' ∘ₗ addCrossing (α := γ) (β := D.upper) c upperCorner_mem.symm)
    (θ : LinearMap.ker dB) :
    homologyMap (threeHandleMap hc hdis) hthree ∘ₗ
        TwoHandle.cycleMap hf' ⟨_, mem_ker_of_chainMap _ hB θ⟩ ∘ₗ
        homologyMap (addCrossing (α := D.lower) (β := γ) c lowerCorner_mem) hA =
      TwoHandle.cycleMap hf θ := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, rfl⟩ := homologyMk_surjective dA a
  exact congrArg (homologyMk dC) (Subtype.ext (LinearMap.congr_fun
    (withCycle_unknot (hdis := hdis) hγs hγp hγd hγw hreg hstd hstd' hsplit h₁ h₂ θ.1) x.1))

end FloerAnalysis.OneHandle
