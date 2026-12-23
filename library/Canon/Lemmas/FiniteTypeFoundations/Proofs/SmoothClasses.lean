/-
Smooth and topological cobordisms of surfaces have the same classes.
-/
import Canon.Bordism.SigmaManifold
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.SmoothOrientation
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.SideReparam
import Canon.Lemmas.Manifold.LocalSignCycle
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.TopologicalOrientation
import Canon.Lemmas.StatementNotions.RelativeHandlebody.BaseCobordism
import Canon.Lemmas.MixedLemmas.SmoothManifold.TopologicalOrientation
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.Published3.Manifold.TopologicalOrientation
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Smooth and topological cobordisms

The category of cobordisms of surfaces is often built from smooth three-manifolds up to
diffeomorphism; here its morphisms are classes of topological manifolds up to homeomorphism.  The
two kinds of classes are the same: a three-manifold has a smooth structure, a parametrisation of its
boundary is isotopic to a diffeomorphism, and a homeomorphism relative to the boundary is isotopic
to a diffeomorphism.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_sigmaManifold`: every cobordism has a smooth model.
* `FiniteTypeFoundations.exists_equiv_classes`: the bijection of the classes, for any smooth model
  of the boundary.
* `FiniteTypeFoundations.exists_equiv_smoothClasses`: the bijection, with the orientations.
-/

open AlgebraicTopology Set Topology TopManifold BordismB
open FiniteTypeFoundations.LocalDegree
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

section Agree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {μ : TopManifold.Orientation 3 M}

/-- The topological orientation of a smooth orientation, given by small simplices in charts, is the
one which every positive continuous embedding of an open set of space carries to it. -/
theorem isTopologicalOrientation_of_isLocalCycleAt [IsManifold (𝓡∂ 3) 1 M]
    {o : Manifold.Orientation (𝓡∂ 3) M} (h : Published3.IsTopologicalOrientation o μ) :
    UniversalPairing.IsTopologicalOrientation o μ := by
  intro f U z hU hz hc hi hfz hf
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω⟩ := exists_simplex_around (hU.mem_nhds hz)
  refine (hasSimplexClass_iff_carries hc hi hU Subset.rfl hz (localClass μ)).1 ?_
  rw [hasSimplexClass_iff_relChainClass hc hi (hU.mem_nhds hz) ha ht₀ h₀ hw hω]
  obtain ⟨z', hz', hzμ⟩ := h ⟨f z, hfz⟩
  exact (Published3.relChainClass_eq_of_isLocalCycleAt finrank_euclideanSpace_fin
    ((ComparisonTheorems.ThurstonNorm.isInteriorPoint_iff_notMem_boundary _).2 hfz)
    (hf.isLocalCycleAt hU hc hi a ha t₀ ht₀ h₀ w hw hω) hz').trans
      (hzμ.trans (localClass_eq μ ⟨f z, hfz⟩))

/-- A parametrisation of the boundary of a smooth orientable manifold preserves one of its smooth
orientations. -/
theorem exists_orientation_preservesBoundaryOrientation [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (hM : IsTopologicalManifold 3 M) {m : C(modelSurface g f, M)} (hm : IsEmbedding m)
    (hr : range m = manifoldBoundary 3 M) (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ o' : Manifold.Orientation (𝓡∂ 3) M, ∀ μ : TopManifold.Orientation 3 M,
      UniversalPairing.IsTopologicalOrientation o' μ → PreservesBoundaryOrientation μ m := by
  obtain ⟨ψ, hψ⟩ := exists_isPatch hM hm hr
  have hc : ContinuousOn ψ patchInterior := hψ.continuousOn.mono patchInterior_subset
  have hi : InjOn ψ patchInterior := hψ.injOn.mono patchInterior_subset
  have key : ∀ o' : Manifold.Orientation (𝓡∂ 3) M,
      o'.HasLocalSign ψ !₂[0, 3 / 4, 1 / 2] 1 → ∀ μ : TopManifold.Orientation 3 M,
      UniversalPairing.IsTopologicalOrientation o' μ → PreservesBoundaryOrientation μ m := by
    intro o' h μ hμ
    refine preservesBoundaryOrientation_iff.2 ⟨ψ, hψ, fun q hq => ?_⟩
    exact hμ isOpen_patchInterior hq hc hi (hψ.mapsTo_interior hq)
      (h.of_isPreconnected (by norm_num) isOpen_patchInterior hc hi isPreconnected_patchInterior
        Subset.rfl patchInterior_nonempty hq)
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o isOpen_patchInterior
    hc hi patchInterior_nonempty
  rcases hs.eq_one_or_neg_one with rfl | rfl
  · exact ⟨o, key o hs⟩
  · exact ⟨-o, key (-o) (by simpa using hs.neg)⟩

end Agree

section Boundary

variable {S : ClosedOrientedManifold 2}

/-- A manifold bounded by a surface is a topological manifold. -/
private theorem isTopologicalManifold_sigmaManifold (A : SigmaManifold S) :
    IsTopologicalManifold 3 A.carrier :=
  isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩

/-- The boundary of a manifold bounded by a surface, parametrised by the model of the surface. -/
def boundaryParam (A : SigmaManifold S) (h : S.carrier ≃ₜ modelSurface g f) :
    C(modelSurface g f, A.carrier) :=
  ⟨fun p => A.boundaryMap (h.symm p),
    A.contMDiff_boundaryMap.continuous.comp h.symm.continuous⟩

variable {h : S.carrier ≃ₜ modelSurface g f}

/-- The parametrisation is an embedding. -/
theorem isEmbedding_boundaryParam (A : SigmaManifold S) : IsEmbedding (boundaryParam A h) :=
  A.isBoundary_boundaryMap.2.1.comp h.symm.isEmbedding

/-- The parametrisation has the boundary as its image. -/
theorem range_boundaryParam (A : SigmaManifold S) :
    range (boundaryParam A h) = manifoldBoundary 3 A.carrier := by
  refine (h.symm.surjective.range_comp A.boundaryMap).trans ?_
  rw [A.isBoundary_boundaryMap.2.2.1]
  exact boundary_eq_modelBoundary.symm

/-- **The surface determines the sign**: if its identification with the model preserves the
orientation of one manifold which it bounds, it preserves that of every such manifold. -/
theorem preservesBoundaryOrientation_boundaryParam {A A' : SigmaManifold S}
    {μ : TopManifold.Orientation 3 A.carrier} {μ' : TopManifold.Orientation 3 A'.carrier}
    (hμ : UniversalPairing.IsTopologicalOrientation A.orientation μ)
    (hμ' : UniversalPairing.IsTopologicalOrientation A'.orientation μ')
    (hA : PreservesBoundaryOrientation μ (boundaryParam A h)) :
    PreservesBoundaryOrientation μ' (boundaryParam A' h) := by
  have hM := isTopologicalManifold_sigmaManifold A
  have hM' := isTopologicalManifold_sigmaManifold A'
  obtain ⟨a, ha⟩ := A.exists_isCollar
  obtain ⟨a', ha'⟩ := A'.exists_isCollar
  have hO := UniversalPairing.isOpenEmbedding_of_isCollar ha
  have hO' := UniversalPairing.isOpenEmbedding_of_isCollar ha'
  have hI : boundary 3 A.carrier ⊆ range a := by
    rw [boundary_eq_modelBoundary, ← A.isBoundary_boundaryMap.2.2.1]
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ha.2.2 p⟩
  obtain ⟨ψ, hψ, hψa⟩ := exists_isPatch_subset hM (isEmbedding_boundaryParam (h := h) A)
    (range_boundaryParam A) hO.isOpen_range hI
  obtain ⟨ψ₀, hψ₀, hc₀⟩ := preservesBoundaryOrientation_iff.1 hA
  -- the change of the collar
  obtain ⟨u₀, -⟩ := hψa (patchInterior_subset patchInterior_nonempty)
  let φ : A.carrier → A'.carrier := Function.extend a a' fun _ => a' u₀
  have hφ : ∀ q, φ (a q) = a' q := ha.2.1.extend_apply a' _
  have hφe : IsOpenEmbedding ((range a).domRestrict φ) := by
    convert hO'.comp hO.isEmbedding.toHomeomorph.symm.isOpenEmbedding using 1
    refine funext fun ⟨_, q, hq⟩ => ?_
    subst hq
    exact (hφ q).trans (congrArg a' (hO.isEmbedding.toHomeomorph.symm_apply_apply q).symm)
  refine preservesBoundaryOrientation_iff.2 ⟨φ ∘ ψ, ⟨?_, ?_, ?_⟩, fun q hq => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.2 hφe.continuous).comp hψ.continuousOn hψa
  · exact hφe.comp (IsOpenEmbedding.of_comp (fun q : patchBox => (⟨ψ q, hψa q.2⟩ : range a))
      hO.isOpen_range.isOpenEmbedding_subtypeVal hψ.isOpenEmbedding)
  · intro p q h2 hpq
    have h1 := hψ.eq_param p q h2 hpq
    show A'.boundaryMap (h.symm p) = φ (ψ q)
    rw [← h1, ← ha'.2.2, ← hφ]
    exact congrArg φ (ha.2.2 _)
  · obtain ⟨u, hu⟩ := hψa (patchInterior_subset hq)
    have h1 : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ φ (a u) :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ha.1 u) (ha'.1 u)
        (Filter.Eventually.of_forall hφ)
    have h2 : A.orientation.PreservesAt A'.orientation φ (a u) :=
      Manifold.Orientation.preservesAt_neg_neg_iff.1 (Manifold.Orientation.PreservesAt.of_comp_right
        (A.isBoundary_boundaryMap.reverses_collar ha.1 ha.2.2 u)
        ((A'.isBoundary_boundaryMap.reverses_collar ha'.1 ha'.2.2 u).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => (hφ q).symm))
        (h1.mdifferentiableAt (by simp)) ((ha.1 u).mdifferentiableAt (by simp)))
    rw [hu] at h1 h2
    exact (hψ.carries_of_carries hψ₀ hM (isFamilyOn_localClass μ hM) hc₀ hq).comp
      (hμ.carries_of_preservesAt hμ' hM hM' (hψ.mapsTo_interior hq) h1 h2)

end Boundary

/-- The oriented boundary of a compact oriented smooth manifold is a closed surface. -/
theorem exists_boundarySurface {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ (B : ClosedOrientedManifold 2) (j : B.carrier → M),
      ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j ∧ B.orientation.IsBoundary j o := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  exact ⟨⟨(𝓡∂ 3).boundary M, oB⟩, Subtype.val,
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs, hoB⟩

namespace Cobordism

/-- A cobordism has a smooth structure, and its tangent spaces an orientation. -/
theorem exists_smoothStructure (M : Cobordism g f) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) M.carrier) (_ : IsManifold (𝓡∂ 3) ∞ M.carrier),
      Nonempty (Manifold.Orientation (𝓡∂ 3) M.carrier) := by
  have := M.isTopologicalManifold.t2Space
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace M.isTopologicalManifold
  obtain ⟨ρ⟩ := M.orientation.nonempty_rOrientation
  exact ⟨cs, hcs, ComparisonTheorems.ThurstonNorm.nonempty_orientation ρ⟩

/-- A surface embedded onto the boundary is homeomorphic to the model by the parametrisation. -/
theorem exists_homeomorph_modelSurface (M : Cobordism g f) {B : Type} [TopologicalSpace B]
    {j : B → M.carrier} (hj : IsEmbedding j) (hr : range j = boundary 3 M.carrier) :
    ∃ e : B ≃ₜ modelSurface g f, ∀ b, M.param (e b) = j b :=
  ⟨hj.toHomeomorph.trans ((Homeomorph.setCongr (hr.trans M.range_param.symm)).trans
    M.isEmbedding_param.toHomeomorph.symm), fun _ =>
      congrArg Subtype.val (M.isEmbedding_param.toHomeomorph.apply_symm_apply _)⟩

/-- **Every cobordism is a smooth manifold** bounded by a given smooth model of its boundary. -/
theorem exists_sigmaManifold (M : Cobordism g f) {S : ClosedOrientedManifold 2}
    (h : S.carrier ≃ₜ modelSurface g f) :
    ∃ (A : SigmaManifold S) (F : A.carrier ≃ₜ M.carrier),
      ∀ p, F (A.boundaryMap p) = M.param (h p) := by
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface g f)
  have : PreconnectedSpace S.carrier := h.symm.surjective.denseRange.preconnectedSpace
    h.symm.continuous
  obtain ⟨cs, hcs, ⟨o⟩⟩ := M.exists_smoothStructure
  obtain ⟨B, j, hj, hjo⟩ := exists_boundarySurface o
  obtain ⟨e, he⟩ := M.exists_homeomorph_modelSurface hjo.2.1
    (hjo.2.2.1.trans boundary_eq_modelBoundary.symm)
  obtain ⟨d, G, hG, hG0, hG1⟩ := Canon.exists_diffeomorph_areIsotopic (h.trans e.symm)
  let Φ : C(modelSurface g f × unitInterval, modelSurface g f) :=
    ⟨fun q => e (G (q.2, d.symm (e.symm q.1))).2, by fun_prop⟩
  have hbij : ∀ t, Function.Bijective fun x => (G (t, x)).2 := fun t =>
    ⟨fun x y hxy => by
        have e₁ : G (t, x) = G (t, y) := Prod.ext ((hG (t, x)).trans (hG (t, y)).symm) hxy
        exact congrArg Prod.snd (G.injective e₁),
      fun b => by
        obtain ⟨⟨s, x⟩, hx⟩ := G.surjective (t, b)
        obtain rfl : s = t := (hG (s, x)).symm.trans (congrArg Prod.fst hx)
        exact ⟨x, congrArg Prod.snd hx⟩⟩
  obtain ⟨F, hF⟩ := M.exists_homeomorph_of_isotopy Φ
    (fun t => e.bijective.comp ((hbij t).comp (d.symm.bijective.comp e.symm.bijective)))
    fun p => by simp [Φ, hG1]
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡∂ 3) M.carrier,
      S.orientation.IsBoundary (j ∘ d) o' := by
    rcases S.orientation.preserves_or_neg_of_diffeomorph B.orientation d with hd | hd
    · exact ⟨o, hjo.comp_of_preserves (d.contMDiff.of_le (by simp)) d.toHomeomorph.isEmbedding
        d.surjective hd⟩
    · exact ⟨-o, hjo.neg.comp_of_preserves (d.contMDiff.of_le (by simp))
        d.toHomeomorph.isEmbedding d.surjective hd⟩
  refine ⟨⟨M.carrier, o', j ∘ d, hj.comp d.contMDiff, ho'⟩, F, fun p => ?_⟩
  show F (j (d p)) = M.param (h p)
  rw [← he, hF]
  simp [Φ, hG0]

end Cobordism

variable {S : ClosedOrientedManifold 2}

/-- A connected manifold bounded by a smooth model of the boundary is a cobordism. -/
theorem exists_cobordism (A : SigmaManifold S) (hA : ConnectedSpace A.carrier)
    (h : S.carrier ≃ₜ modelSurface g f) :
    ∃ (M : Cobordism g f) (F : A.carrier ≃ₜ M.carrier),
      ∀ p, F (A.boundaryMap p) = M.param (h p) := by
  have hM := isTopologicalManifold_sigmaManifold A
  obtain ⟨μ, hμ⟩ := exists_preservesBoundaryOrientation hM (isEmbedding_boundaryParam (h := h) A)
    (range_boundaryParam A)
    (UniversalPairing.exists_isTopologicalOrientation hM A.orientation).nonempty
  exact ⟨⟨A.carrier, hM, inferInstance, hA, μ, boundaryParam A h, isEmbedding_boundaryParam A,
    range_boundaryParam A, hμ⟩, Homeomorph.refl _, fun p =>
      congrArg A.boundaryMap (h.symm_apply_apply p).symm⟩

/-- Smooth and topological cobordisms have the same classes, for any smooth model of the boundary:
the class of a connected smooth manifold which it bounds corresponds to that of the cobordisms
homeomorphic to the manifold relative to the boundary. -/
theorem exists_equiv_classes (h : S.carrier ≃ₜ modelSurface g f) :
    ∃ c : {x : SigmaManifold.Class S // ∃ A : SigmaManifold S, .mk A = x ∧
        ConnectedSpace A.carrier} ≃ CobordismClass g f,
      ∀ (A : SigmaManifold S) (hA : ConnectedSpace A.carrier) (M : Cobordism g f),
        c ⟨.mk A, A, rfl, hA⟩ = .mk M ↔
          ∃ F : A.carrier ≃ₜ M.carrier, ∀ p, F (A.boundaryMap p) = M.param (h p) := by
  choose A hA hAc using fun x : {x : SigmaManifold.Class S // ∃ A : SigmaManifold S, .mk A = x ∧
    ConnectedSpace A.carrier} => x.2
  choose N F hF using fun x => exists_cobordism (A x) (hAc x) h
  have key : ∀ x (A' : SigmaManifold S) (M : Cobordism g f), .mk A' = x.1 →
      (CobordismClass.mk (N x) = .mk M ↔
        ∃ F : A'.carrier ≃ₜ M.carrier, ∀ p, F (A'.boundaryMap p) = M.param (h p)) := by
    intro x A' M hx
    obtain ⟨d, -, hd⟩ := SigmaManifold.Class.mk_eq_mk.1 ((hA x).trans hx.symm)
    constructor
    · intro e
      obtain ⟨G, hG, -⟩ := Cobordism.equivalent_of_mk_eq e
      refine ⟨d.toHomeomorph.symm.trans ((F x).trans G), fun p => ?_⟩
      rw [← hG, ← hF, ← hd]
      simp
    · rintro ⟨F', hF'⟩
      refine Quot.sound (Cobordism.equivalent_of_homeomorph
        ((F x).symm.trans (d.toHomeomorph.trans F')) fun p => ?_)
      obtain ⟨p, rfl⟩ := h.surjective p
      rw [← hF', ← hF, ← hd]
      simp
  refine ⟨.ofBijective (fun x => .mk (N x)) ⟨fun x y e => ?_, fun y => ?_⟩,
    fun A' hA' M => key _ A' M rfl⟩
  · obtain ⟨G, hG⟩ := (key x (A x) (N y) (hA x)).1 e
    refine Subtype.ext ((hA x).symm.trans (Eq.trans ?_ (hA y)))
    refine UniversalPairing.classMk_eq_of_homeomorph (fun z => ?_) (G.trans (F y).symm) fun p => ?_
    · have := hAc x
      obtain ⟨p⟩ := (isPathConnected_modelSurface g f).nonempty.to_subtype
      exact ⟨h.symm p, (PreconnectedSpace.connectedComponent_eq_univ z).symm ▸ mem_univ _⟩
    · rw [Homeomorph.trans_apply, hG, ← hF, Homeomorph.symm_apply_apply]
  · obtain ⟨M, rfl⟩ := Quot.exists_rep y
    obtain ⟨A', F', hF'⟩ := M.exists_sigmaManifold h
    have := M.connectedSpace
    have hA' : ConnectedSpace A'.carrier := F'.symm.surjective.connectedSpace F'.symm.continuous
    exact ⟨⟨.mk A', A', rfl, hA'⟩, (key _ A' M rfl).2 ⟨F', hF'⟩⟩

variable (g f) in
/-- A smooth model of the boundary whose orientation is that of the boundary of the cobordisms. -/
theorem exists_orientedModel : ∃ (S : ClosedOrientedManifold 2) (h : S.carrier ≃ₜ modelSurface g f),
    ∀ (A : SigmaManifold S) (μ : TopManifold.Orientation 3 A.carrier),
      UniversalPairing.IsTopologicalOrientation A.orientation μ →
        PreservesBoundaryOrientation μ (boundaryParam A h) := by
  obtain ⟨M, -⟩ := StatementNotions.exists_baseCobordism f g
  have := M.compactSpace
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  obtain ⟨_, _, ⟨o⟩⟩ := M.exists_smoothStructure
  obtain ⟨o', ho'⟩ := exists_orientation_preservesBoundaryOrientation hM M.isEmbedding_param
    M.range_param o
  obtain ⟨B, j, hj, hjo⟩ := exists_boundarySurface o'
  obtain ⟨e, he⟩ := M.exists_homeomorph_modelSurface hjo.2.1
    (hjo.2.2.1.trans boundary_eq_modelBoundary.symm)
  obtain ⟨μ, hμ⟩ := UniversalPairing.exists_isTopologicalOrientation hM o'
  have h₀ : boundaryParam (⟨M.carrier, o', j, hj, hjo⟩ : SigmaManifold B) e = M.param :=
    ContinuousMap.ext fun p => (he _).symm.trans (congrArg M.param (e.apply_symm_apply p))
  exact ⟨B, e, fun A ν hν => preservesBoundaryOrientation_boundaryParam
    (A := ⟨M.carrier, o', j, hj, hjo⟩) hμ hν (h₀ ▸ ho' μ hμ)⟩

/-- **Smooth and topological cobordisms have the same classes.**  For a smooth surface `S`, a model
of the boundary, the connected smooth manifolds with oriented boundary `S`, up to diffeomorphism
relative to `S`, correspond to the cobordisms up to equivalence: the class of `A` goes to that of
`M` exactly when a homeomorphism `A → M` preserves the orientations and is the parametrisation of
`M` on the boundary. -/
theorem exists_equiv_smoothClasses (g f : ℕ) :
    ∃ (S : ClosedOrientedManifold 2) (h : S.carrier ≃ₜ modelSurface g f)
      (c : {x : SigmaManifold.Class S // ∃ A : SigmaManifold S, .mk A = x ∧
        ConnectedSpace A.carrier} ≃ CobordismClass g f),
      ∀ (A : SigmaManifold S) (hA : ConnectedSpace A.carrier) (M : Cobordism g f),
        c ⟨.mk A, A, rfl, hA⟩ = .mk M ↔
          ∃ (F : A.carrier ≃ₜ M.carrier) (μ : TopManifold.Orientation 3 A.carrier),
            Published3.IsTopologicalOrientation A.orientation μ ∧
              μ.PreservesOn M.orientation F univ ∧
                ∀ p, F (A.boundaryMap p) = M.param (h p) := by
  obtain ⟨S, h, hS⟩ := exists_orientedModel g f
  obtain ⟨c, hc⟩ := exists_equiv_classes h
  refine ⟨S, h, c, fun A hA M => (hc A hA M).trans ⟨fun ⟨F, hF⟩ => ?_, fun ⟨F, _, _, _, hF⟩ =>
    ⟨F, hF⟩⟩⟩
  obtain ⟨μ, hμ⟩ := Published3.exists_isTopologicalOrientation A.orientation
  refine ⟨F, μ, hμ, preservesOn_of_param (isTopologicalManifold_sigmaManifold A)
    M.isTopologicalManifold (hS A μ (isTopologicalOrientation_of_isLocalCycleAt hμ))
    M.preservesBoundaryOrientation F fun p => ?_, hF⟩
  exact (hF _).trans (congrArg M.param (h.apply_symm_apply p))

end FiniteTypeFoundations
