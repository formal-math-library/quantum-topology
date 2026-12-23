/-
Triangulations of closed smooth 3-manifolds are piecewise linearly homeomorphic, by a map
homotopic to the identity.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.Compatible
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.Diffeomorph
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# Arbitrary triangulations of a closed smooth 3-manifold

A triangulation becomes one of class `C¹` after a homeomorphism homotopic to the identity:
it is smoothed, and the homeomorphism to the given smooth structure is homotopic to a
diffeomorphism.  So any two triangulations have piecewise linearly homeomorphic complexes, by a map
under which their homeomorphisms are homotopic.

* `TriangulationB.exists_plHomeomorph_homotopic`.
-/

open Set Function Geometry
open scoped Manifold ContDiff

universe u u'

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type u'} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A triangulation of class `C¹` is carried to one by a map homotopic to a given homeomorphism. -/
theorem exists_homeomorph_isC1Triangulation {f : E → M}
    (h : Canon.IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f) (e : M ≃ₜ N) :
    ∃ Φ : M ≃ₜ N, (Φ : C(M, N)).Homotopic (e : C(M, N)) ∧
      Canon.IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ N) K (Φ ∘ f) := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_homotopic_of_boundaryless e
  exact ⟨Φ.toHomeomorph, hΦ, isC1Triangulation_comp_diffeomorph h Φ⟩

end Manifold3

namespace TriangulationB

open Canon AbstractSimplicialComplex

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [cs₀ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [hcs₀ : IsManifold (𝓡 3) ∞ M]

/-- A triangulation of a compact smooth 3-manifold without boundary, composed with a
homeomorphism homotopic to the identity, is of class `C¹` on a subdivision. -/
theorem exists_isC1Triangulation_homotopic [Nonempty M] (T : TriangulationB M) :
    ∃ (K : SimplicialComplex ℝ (Fin T.numVertices → ℝ)) (h : M ≃ₜ M)
      (f : (Fin T.numVertices → ℝ) → M),
      K.faces.Finite ∧ K.space = T.complex.stdRealization ∧
      (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ y : T.complex.stdRealization, f y = h (T.toHomeomorph y)) ∧
      IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f := by
  classical
  let T' : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  let f : (Fin T.numVertices → ℝ) → M := fun y =>
    if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩ else Classical.arbitrary M
  have hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y := fun y => dif_pos y.2
  have hsp : T'.geometricComplex.space = T.complex.stdRealization := T'.space_geometricComplex
  have hbij : BijOn f T'.geometricComplex.space univ := by
    rw [hsp]
    exact ⟨mapsTo_univ _ _, fun a ha b hb h => by
        rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩] at h
        exact congrArg Subtype.val (T.toHomeomorph.injective h),
      fun p _ => ⟨_, (T.toHomeomorph.symm p).2,
        (hf _).trans (T.toHomeomorph.apply_symm_apply p)⟩⟩
  have hcont : ∀ s ∈ T'.geometricComplex.faces,
      ContinuousOn f (convexHull ℝ (s : Set (Fin T.numVertices → ℝ))) := fun s hs => by
    refine ContinuousOn.mono ?_
      ((T'.geometricComplex.convexHull_subset_space hs).trans hsp.subset)
    rw [continuousOn_iff_continuous_domRestrict]
    exact T.toHomeomorph.continuous.congr fun y => (hf y).symm
  obtain ⟨cs, hcs, hC1⟩ := Manifold3.exists_smoothStructure_isC1Triangulation hbij hcont
    fun C _ => T'.finite_faces_geometricComplex.subset fun s hs => hs.1
  obtain ⟨Φ, hΦ, hC1'⟩ := @Manifold3.exists_homeomorph_isC1Triangulation _ _ _ _ M _ _ _ cs hcs
    M _ cs₀ hcs₀ f hC1 (Homeomorph.refl M)
  exact ⟨_, Φ, Φ ∘ f, T'.finite_faces_geometricComplex, hsp, hΦ,
    fun y => congrArg Φ (hf y), hC1'⟩

/-- Any two triangulations of a compact smooth 3-manifold without boundary have piecewise
linearly homeomorphic complexes, by a map under which their homeomorphisms are homotopic. -/
theorem exists_plHomeomorph_homotopic (T T' : TriangulationB M) :
    ∃ (h : Canon.PLHomeomorph T.complex T'.complex)
      (c : C(T.complex.stdRealization, T'.complex.stdRealization)),
      (∀ y, (c y : Fin T'.numVertices → ℝ) = h.toFun y) ∧
        (T.toHomeomorph : C(T.complex.stdRealization, M)).Homotopic
          ((T'.toHomeomorph : C(T'.complex.stdRealization, M)).comp c) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hE : IsEmpty T.complex.stdRealization := T.toHomeomorph.toEquiv.isEmpty
    have hE' : IsEmpty T'.complex.stdRealization := T'.toHomeomorph.toEquiv.isEmpty
    have he : geometricRealization T.complex = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hE.false ⟨y, hy⟩
    have he' : geometricRealization T'.complex = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hE'.false ⟨y, hy⟩
    let c : C(T.complex.stdRealization, T'.complex.stdRealization) :=
      ⟨fun y => isEmptyElim y, continuous_of_discreteTopology⟩
    refine ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      mapsTo := fun y hy => absurd hy (he ▸ notMem_empty y)
      mapsTo_inv := fun y hy => absurd hy (he' ▸ notMem_empty y)
      leftInvOn := fun y hy => absurd hy (he ▸ notMem_empty y)
      rightInvOn := fun y hy => absurd hy (he' ▸ notMem_empty y)
      isPiecewiseAffineOn := ⟨continuousOn_const, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
      isPiecewiseAffineOn_inv :=
        ⟨continuousOn_const, fun y hy => absurd hy (he' ▸ notMem_empty y)⟩ },
      c, fun y => isEmptyElim y, ?_⟩
    rw [show (T.toHomeomorph : C(T.complex.stdRealization, M)) =
      (T'.toHomeomorph : C(T'.complex.stdRealization, M)).comp c from
      ContinuousMap.ext fun y => isEmptyElim y]
  classical
  obtain ⟨K, e, f, hKfin, hK, he, hf, hfC⟩ := T.exists_isC1Triangulation_homotopic
  obtain ⟨L, e', g, -, hL, he', hg, hgC⟩ := T'.exists_isC1Triangulation_homotopic
  obtain ⟨Φ, Γ, hΦ, hΓ, hΦf, hΓg, hc⟩ :=
    hfC.exists_compatible_homotopic Manifold3.isC1Atlas_maximalAtlas
      (fun p => ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p⟩) hgC
  set τ := fun z => invFunOn (Γ ∘ g) L.space ((Φ ∘ f) z)
  have hτ : IsPiecewiseAffineOn τ K.space := by
    have := hKfin.to_subtype
    refine isPiecewiseAffineOn_of_finite_cover
      (s := fun s : K.faces =>
        convexHull ℝ ((s.1 : Finset (Fin T.numVertices → ℝ)) : Set (Fin T.numVertices → ℝ)))
      (fun s => s.1.finite_toSet.isClosed_convexHull ℝ)
      (fun z hz => ?_) fun s => ?_
    · obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hzs⟩
    · exact (hc s s.2).mono fun z hz => ⟨hz.2, mem_univ _⟩
  have hτmem : ∀ z ∈ K.space, τ z ∈ L.space ∧ Γ (g (τ z)) = Φ (f z) := fun z _ => by
    have h : (Φ ∘ f) z ∈ (Γ ∘ g) '' L.space := hΓg.bijOn.image_eq.symm ▸ mem_univ _
    exact ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hinj : InjOn τ K.space := fun a ha b hb hab => hΦf.bijOn.injOn ha hb <| by
    simp only [comp_apply, ← (hτmem a ha).2, ← (hτmem b hb).2, hab]
  obtain ⟨-, τi, -, -, hτi, hleft⟩ := exists_inverse_of_injOn hKfin hτ hinj
  have himg : τ '' K.space = L.space := by
    refine subset_antisymm (image_subset_iff.2 fun z hz => (hτmem z hz).1) fun y hy => ?_
    obtain ⟨z, hz, hzy⟩ := hΦf.bijOn.surjOn (mem_univ ((Γ ∘ g) y))
    exact ⟨z, hz, hΓg.bijOn.injOn (hτmem z hz).1 hy ((hτmem z hz).2.trans hzy)⟩
  have hKT : K.space = geometricRealization T.complex := hK
  have hLT : L.space = geometricRealization T'.complex := hL
  have hmaps' : MapsTo τi L.space K.space := fun y hy => by
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rwa [hleft hz]
  have hright : RightInvOn τi τ L.space := fun y hy => by
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hleft hz]
  let h : Canon.PLHomeomorph T.complex T'.complex :=
    { toFun := τ
      invFun := τi
      mapsTo := hKT ▸ hLT ▸ fun z hz => (hτmem z hz).1
      mapsTo_inv := hKT ▸ hLT ▸ hmaps'
      leftInvOn := hKT ▸ hleft
      rightInvOn := hLT ▸ hright
      isPiecewiseAffineOn := hKT ▸ hτ
      isPiecewiseAffineOn_inv := hLT ▸ (himg ▸ hτi) }
  let c : C(T.complex.stdRealization, T'.complex.stdRealization) :=
    ⟨fun y => ⟨τ y, h.mapsTo y.2⟩, Continuous.subtype_mk
      (h.isPiecewiseAffineOn.1.comp_continuous continuous_subtype_val fun y => y.2) _⟩
  refine ⟨h, c, fun y => rfl, ?_⟩
  -- the two displaced homeomorphisms agree along the map
  let tT : C(T.complex.stdRealization, M) := T.toHomeomorph
  let tT' : C(T'.complex.stdRealization, M) := T'.toHomeomorph
  have hkey : (Φ : C(M, M)).comp ((e : C(M, M)).comp tT) =
      (Γ : C(M, M)).comp ((e' : C(M, M)).comp (tT'.comp c)) :=
    ContinuousMap.ext fun y => by
      change Φ (e (T.toHomeomorph y)) = Γ (e' (T'.toHomeomorph (c y)))
      rw [← hf, ← hg]
      exact ((hτmem y (hK.symm ▸ y.2)).2).symm
  have h₁ := hΦ.comp (he.comp (ContinuousMap.Homotopic.refl tT))
  have h₂ := hΓ.comp (he'.comp (ContinuousMap.Homotopic.refl (tT'.comp c)))
  simp only [ContinuousMap.id_comp] at h₁ h₂
  exact h₁.symm.trans (hkey ▸ h₂)

end TriangulationB
