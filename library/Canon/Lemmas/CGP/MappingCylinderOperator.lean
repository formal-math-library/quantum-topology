/-
The linear maps induced by mapping cylinders which carry the Lagrangian subspace.
-/
import Canon.CGP.GradedStateSpace
import Canon.Lemmas.CGP.CylinderSumIdentity
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.UnionUnique
import Canon.Lemmas.CGP.VectorEq

/-!
# Maps induced by mapping cylinders on state spaces

A diffeomorphism `f` which carries the decoration and the Lagrangian subspace sends a filling of
`S` to the same manifold with the boundary read through `f`.  The pairings of the relabelled
filling are those of the filling with relabelled cobordisms, so this defines a linear map of
state spaces; it is induced by the mapping cylinders of `f` and gives a morphism of the graded
state spaces.

## Main results

* `CGP.pairingValues_relabelOut`: the pairings of a relabelled filling.
* `CGP.exists_stateSpace_relabelOut`: the linear map on the state spaces.
* `CGP.exists_isGradedStateMap_mappingCylinder`: the morphism induced by a mapping cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set CategoryTheory

noncomputable section

namespace CGP

variable {r : ℕ}

namespace DecoratedSurface

/-- If `f` carries the Lagrangian subspace of `S` to that of `S'`, so does `f⁻¹` backwards. -/
theorem map_symm_lagrangian {S S' : DecoratedSurface r}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hL : S'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian) :
    S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩) =
      S'.lagrangian := by
  have hi : (⟨f, f.continuous⟩ : C(S.surface.carrier, S'.surface.carrier)).comp
      ⟨f.symm, f.symm.continuous⟩ = ContinuousMap.id _ :=
    ContinuousMap.ext f.apply_symm_apply
  rw [← hL, ← Submodule.map_comp, ← singularCohomologyB.map_comp, hi, singularCohomologyB.map_id,
    Submodule.map_id]

/-- If `f` keeps the Lagrangian subspace of `S`, then `f ⊔ id` keeps that of `S ⊔ T`. -/
theorem map_sumCongr_refl_lagrangian {S : DecoratedSurface r} (T : DecoratedSurface r)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian) :
    (S.sum T).lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞),
          (ClosedOrientedManifold.sumCongr f
            (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)).continuous⟩) =
      (S.sum T).lagrangian := by
  let g : C(S.surface.carrier ⊕ T.surface.carrier, S.surface.carrier ⊕ T.surface.carrier) :=
    ⟨Sum.map f id, f.continuous.sumMap continuous_id⟩
  let g' : C(S.surface.carrier ⊕ T.surface.carrier, S.surface.carrier ⊕ T.surface.carrier) :=
    ⟨Sum.map f.symm id, f.symm.continuous.sumMap continuous_id⟩
  have hg : g'.comp g = ContinuousMap.id _ := by
    ext (x | y)
    · exact congrArg Sum.inl (f.symm_apply_apply x)
    · rfl
  have hsurj : Function.Surjective (singularCohomologyB.map ℝ ℝ 1 g) := fun a =>
    ⟨singularCohomologyB.map ℝ ℝ 1 g' a, by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hg, singularCohomologyB.map_id,
        LinearMap.id_apply]⟩
  have hl : g.comp ContinuousMap.sumInl = ContinuousMap.sumInl.comp ⟨f, f.continuous⟩ := rfl
  have hr : g.comp ContinuousMap.sumInr =
      (ContinuousMap.sumInr : C(T.surface.carrier, S.surface.carrier ⊕ T.surface.carrier)) := rfl
  have hcomap : (sumLagrangian S.lagrangian T.lagrangian).comap
      (singularCohomologyB.map ℝ ℝ 1 g) = sumLagrangian S.lagrangian T.lagrangian := by
    let inlC : C(S.surface.carrier, S.surface.carrier ⊕ T.surface.carrier) :=
      ContinuousMap.sumInl
    let inrC : C(T.surface.carrier, S.surface.carrier ⊕ T.surface.carrier) :=
      ContinuousMap.sumInr
    show ((S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 inlC)) ⊓
        (T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 inrC))).comap
          (singularCohomologyB.map ℝ ℝ 1 g) =
      (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 inlC)) ⊓
        (T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 inrC))
    rw [Submodule.comap_inf, ← Submodule.comap_comp, ← Submodule.comap_comp,
      ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp]
    erw [hl, hr]
    rw [singularCohomologyB.map_comp, Submodule.comap_comp, hL]
  show (sumLagrangian S.lagrangian T.lagrangian).map (singularCohomologyB.map ℝ ℝ 1 g) =
    sumLagrangian S.lagrangian T.lagrangian
  conv_lhs => rw [← hcomap]
  exact Submodule.map_comap_eq_of_surjective hsurj _

end DecoratedSurface

variable [NeZero r] {S T : DecoratedSurface r}
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
  (hf : S.surface.orientation.Preserves T.surface.orientation f)
  (hmarks : MarkedPoint.map f '' S.marks = T.marks)
  (hbase : ∀ i, f (S.base i) ∈ range T.base)
  (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
    S.cohomologyClass T.cohomologyClass)

/-- A filling of `S` with its boundary read through `f⁻¹`, a filling of `T`. -/
def Filling.relabelOut (W : Filling S) : Filling T :=
  ⟨W.1, DecoratedCobordism.relabelOut W.2 f.symm (preserves_symm f hf)
    (MarkedPoint.map_symm_image f hmarks) (DecoratedSurface.symm_base_mem_range hbase)
    (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass)⟩

/-- When `f` carries the Lagrangian subspace, the values of the pairing of `N` with the
relabelled filling are those of the pairing of the relabelled `N` with the filling. -/
theorem pairingValues_relabelOut
    (hL : T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    {E' : DecoratedSurface r} (N : DecoratedCobordism T E') (W : Filling S) :
    pairingValues N (W.relabelOut f hf hmarks hbase hclass) =
      pairingValues (N.relabelIn f hf hmarks hbase hclass) W := by
  have hm := MarkedPoint.map_symm_image f hmarks
  have hb := DecoratedSurface.symm_base_mem_range hbase
  have hc := DecoratedSurface.isPullbackOn_symm hbase hmarks hclass
  ext v
  constructor
  · rintro ⟨M'', X, hd, hg, hv⟩
    obtain ⟨w, hw, hwX⟩ := hg.relabel_middle f hf hmarks hbase hclass
    rw [hwX hL] at hw
    refine ⟨_, X, ?_, hw, hv⟩
    have h := hd.relabelOut f hf hmarks hbase hclass
    rwa [show DecoratedCobordism.relabelOut (W.relabelOut f hf hmarks hbase hclass).2 f hf hmarks
      hbase hclass = W.2 from W.2.relabelOut_symm_relabelOut hf hmarks hbase hclass] at h
  · rintro ⟨M', X, hd, hg, hv⟩
    obtain ⟨w, hw, hwX⟩ := hg.relabel_middle f.symm (preserves_symm f hf) hm hb hc
    rw [hwX (DecoratedSurface.map_symm_lagrangian f hL),
      N.relabelIn_relabelIn_symm hf hmarks hbase hclass] at hw
    exact ⟨_, X, hd.relabelOut f.symm (preserves_symm f hf) hm hb hc, hw, hv⟩

/-- A diffeomorphism which carries the decoration and the Lagrangian subspace gives a linear map
of the state spaces, which sends the vector of a filling to the vector of the relabelled
filling. -/
theorem exists_stateSpace_relabelOut
    (hL : T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian) :
    ∃ L : StateSpace r S →ₗ[ℂ] StateSpace r T,
      ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S),
        L (StateSpace.of W) = StateSpace.of (W.relabelOut f.symm (preserves_symm f hf)
          (MarkedPoint.map_symm_image f hmarks) (DecoratedSurface.symm_base_mem_range hbase)
          (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass)) := by
  have hle : stateKernel S ≤ (stateKernel T).comap
      (Finsupp.lmapDomain ℂ ℂ (Filling.relabelOut f hf hmarks hbase hclass)) := by
    refine fun a ha => Submodule.mem_comap.2 ?_
    simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker] at ha ⊢
    intro E' N z
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    refine ha E' (N.relabelIn f hf hmarks hbase hclass)
      ⟨fun W => z.1 (W.relabelOut f hf hmarks hbase hclass), fun W => ⟨?_, fun M' h => ?_⟩⟩
    · rw [← pairingValues_relabelOut f hf hmarks hbase hclass hL N W]
      exact (z.2 _).1
    · exact (z.2 (W.relabelOut f hf hmarks hbase hclass)).2 _
        (h.relabelOut f.symm (preserves_symm f hf) _ _ _)
  refine ⟨Submodule.mapQ _ _ _ hle, fun E _ W => ?_⟩
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  exact congrArg (Submodule.Quotient.mk (p := stateKernel T)) Finsupp.mapDomain_single

/-- The map given by relabelling is induced by every disjoint union of a mapping cylinder `M` of
`f` and an identity cylinder of `A`, on the state space of `S ⊔ A`. -/
theorem exists_isStateMap_union {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {M : DecoratedCobordism S S} (hM : M.IsMappingCylinder f)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    (A : DecoratedSurface r) :
    ∃ L : StateSpace r (S.sum A) →ₗ[ℂ] StateSpace r (S.sum A),
      (∃ (I : DecoratedCobordism A A) (X : DecoratedCobordism (S.sum A) (S.sum A)),
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) A.surface.carrier ∞) ∧
          M.IsDisjointUnion I X) ∧
      ∀ (I : DecoratedCobordism A A) (X : DecoratedCobordism (S.sum A) (S.sum A)),
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) A.surface.carrier ∞) →
          M.IsDisjointUnion I X → IsStateMap X L := by
  have hgf := ClosedOrientedManifold.preserves_sumCongr hf
    (show A.surface.orientation.Preserves A.surface.orientation
      (Diffeomorph.refl (𝓡 2) A.surface.carrier ∞) from Manifold.Orientation.Preserves.id _)
  have hgm := DecoratedSurface.map_sumCongr_refl_image_marks A hmarks
  have hgb := DecoratedSurface.sumCongr_refl_base_mem_range A hbase
  have hgc := DecoratedSurface.isPullbackOn_sumCongr_refl A hbase hmarks hclass
  have hgL := DecoratedSurface.map_sumCongr_refl_lagrangian A f hL
  obtain ⟨L, hLm⟩ := exists_stateSpace_relabelOut (S := S.sum A) (T := S.sum A)
    (ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) A.surface.carrier ∞)) hgf hgm hgb
    hgc hgL
  obtain ⟨X₀, hX₀, hglue⟩ := DecoratedCobordism.exists_isGluing_isMappingCylinder
    (S' := S.sum A) (T := S.sum A)
    (ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) A.surface.carrier ∞)) hgf hgm hgb
    hgc
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl A
  refine ⟨L, ⟨I, X₀, hI, hM.isDisjointUnion hI hX₀⟩, fun J X hJ hX => ?_⟩
  intro E _ W Y hY
  rw [hLm E W]
  exact (((hglue E W).2 hgL).isDiffeomorphic
    (hY.congr_isDisjointUnion hX (hM.isDisjointUnion hJ hX₀))).mk_eq_mk

/-- **Maps induced by mapping cylinders.**  A mapping cylinder `M` of a diffeomorphism which
keeps the decoration and the Lagrangian subspace of `S` induces an endomorphism of the graded
state space: on `V(S ⊔ Ŝ_{-m})` it reads the boundary of a filling through the inverse of
`f ⊔ id`. -/
theorem exists_isGradedStateMap_mappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      S.surface.carrier} {M : DecoratedCobordism S S} (hM : M.IsMappingCylinder f)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian) :
    ∃ L : GradedStateSpace S ⟶ GradedStateSpace S, IsGradedStateMap M L := by
  choose L hX hLm using fun m : ℤ =>
    exists_isStateMap_union hM hf hmarks hbase hclass hL (sphere r (-m))
  exact ⟨fun m => ModuleCat.ofHom
    { toFun := L m, map_add' := (L m).map_add, map_smul' := fun c x => (L m).map_smul c.down x },
    fun m => ⟨hX m, fun J X hJ hJX => ⟨L m, hLm m J X hJ hJX, fun _ => rfl⟩⟩⟩

end CGP
