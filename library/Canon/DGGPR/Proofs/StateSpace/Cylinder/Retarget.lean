/-
Changing the Lagrangian subspaces of the ends of decorated cobordisms.
-/
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Weight
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.LinearAlgebra.LagrangianTransport

/-!
# Cobordisms between the same surfaces with other Lagrangian subspaces

The manifold and the graph of a decorated cobordism do not use the Lagrangian subspaces of its
ends, which enter only the weights of gluings.  So every diffeomorphism that preserves the
orientation and the marked points becomes an isomorphism of decorated surfaces once the Lagrangian
subspace of its source is changed.  Hence it has mapping cylinders, these compose up to the
weight, and a diffeomorphism of two cobordisms over diffeomorphisms of their ends gives a square
that commutes up to a scalar.

## Main definitions

* `DGGPR.DecoratedSurface.withLagrangian`, `DGGPR.DecoratedCobordism.retarget`.

## Main results

* `DGGPR.exists_surfaceIso_withLagrangian`.
* `DGGPR.DecoratedCobordism.exists_isMappingCylinder_of_image_marks`.
* `DGGPR.DecoratedCobordism.IsMappingCylinder.of_isGluing`.
* `DGGPR.IsAdmissibleTQFT.exists_smul_square`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- The decorated surface with another Lagrangian subspace. -/
def DecoratedSurface.withLagrangian (S : DecoratedSurface C)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) : DecoratedSurface C where
  surface := S.surface
  lagrangian := L
  isLagrangian := hL
  marks := S.marks
  finite_marks := S.finite_marks
  injOn_pt := S.injOn_pt

/-- A diffeomorphism that preserves the orientation and the marked points is an isomorphism of
decorated surfaces from its source with some Lagrangian subspace. -/
theorem exists_surfaceIso_withLagrangian {S T : DecoratedSurface C}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) :
    ∃ (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
      (hL : S.surface.IsLagrangianB L) (g : SurfaceIso (S.withLagrangian L hL) T),
      g.toDiffeomorph = f := by
  let F := singularCohomologyB.map ℝ ℝ 1 (⟨f, f.continuous⟩ : C(S.surface.carrier, _))
  let G := singularCohomologyB.map ℝ ℝ 1 (⟨f.symm, f.symm.continuous⟩ : C(T.surface.carrier, _))
  have hGF : G.comp F = LinearMap.id := by
    rw [← singularCohomologyB.map_comp, ← singularCohomologyB.map_id]
    exact congrArg _ (ContinuousMap.ext f.apply_symm_apply)
  have hFG : F.comp G = LinearMap.id := by
    rw [← singularCohomologyB.map_comp, ← singularCohomologyB.map_id]
    exact congrArg _ (ContinuousMap.ext f.symm_apply_apply)
  let e : singularCohomologyB ℝ T.surface.carrier ℝ 1 ≃ₗ[ℝ]
      singularCohomologyB ℝ S.surface.carrier ℝ 1 :=
    LinearEquiv.ofLinearMap F G hFG hGF
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  obtain ⟨β', hβ', hL'⟩ := T.isLagrangian
  have hL : S.surface.IsLagrangianB (T.lagrangian.map F) := ⟨β, hβ,
    (LinearMap.BilinForm.isLagrangianB_map_equiv_iff e
      (fun a b => hβ.apply_map_map (k := 1) hβ' f hf a b) T.lagrangian).2 hL'⟩
  exact ⟨_, hL, ⟨f, hf, hm, Submodule.comap_map_eq_of_injective e.injective _⟩, rfl⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DecoratedCobordism

variable {S T U R R' S' : DecoratedSurface C}

/-- A cobordism as one between the same surfaces with other Lagrangian subspaces and with the
weight `n`. -/
def retarget (M : DecoratedCobordism S T)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') (n : ℤ) :
    DecoratedCobordism (S.withLagrangian L hL) (T.withLagrangian L' hL') where
  toBordismB := M.toBordismB
  graph :=
    { bottom := M.graph.bottom
      top := M.graph.top
      diagram := M.graph.diagram
      nhd := M.graph.nhd
      chart := M.graph.chart
      isOpen_nhd := M.graph.isOpen_nhd
      support_subset_nhd := M.graph.support_subset_nhd
      contMDiffOn_chart := M.graph.contMDiffOn_chart
      injOn_chart := M.graph.injOn_chart
      preservesAt_chart := M.graph.preservesAt_chart
      bottom_end := M.graph.bottom_end
      marks_bottom := M.graph.marks_bottom
      top_end := M.graph.top_end
      marks_top := M.graph.marks_top }
  weight := n

/-- Diffeomorphic cobordisms stay diffeomorphic when they get one new weight. -/
theorem IsDiffeomorphic.withWeight {M M' : DecoratedCobordism S T} (h : M.IsDiffeomorphic M')
    (n : ℤ) :
    ({ M with weight := n } : DecoratedCobordism S T).IsDiffeomorphic { M' with weight := n } := by
  obtain ⟨ψ, hψ, hfig, -⟩ := h
  exact ⟨ψ, hψ, hfig, rfl⟩

/-- Diffeomorphic cobordisms stay diffeomorphic between other Lagrangian subspaces. -/
theorem IsDiffeomorphic.retarget {M M' : DecoratedCobordism S T} (h : M.IsDiffeomorphic M')
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') (n : ℤ) :
    (M.retarget L hL L' hL' n).IsDiffeomorphic (M'.retarget L hL L' hL' n) := by
  obtain ⟨ψ, hψ, hfig, -⟩ := h
  exact ⟨ψ, hψ, hfig, rfl⟩

/-- A mapping cylinder is one between the surfaces with other Lagrangian subspaces. -/
theorem IsMappingCylinder.retarget {A : DecoratedCobordism S T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hA : A.IsMappingCylinder f)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') :
    IsMappingCylinder (S := S.withLagrangian L hL) (S' := T.withLagrangian L' hL') f
      (A.retarget L hL L' hL' 0) := by
  obtain ⟨ψ, hψ, hfig, -⟩ := hA
  exact ⟨ψ, hψ, hfig, rfl⟩

/-- A gluing is, with some weight, a gluing between other Lagrangian subspaces. -/
theorem IsGluing.exists_retarget {M : DecoratedCobordism S T} {N : DecoratedCobordism T U}
    {X : DecoratedCobordism S U} (h : M.IsGluing N X) (a b : ℤ)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L')
    (L'' : Submodule ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1))
    (hL'' : U.surface.IsLagrangianB L'') :
    ∃ n, (M.retarget L hL L' hL' a).IsGluing (N.retarget L' hL' L'' hL'' b)
      (X.retarget L hL L'' hL'' n) := by
  obtain ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, -⟩ := h
  exact ⟨_, j₁, j₂, hj, hs, h₁, h₂, β, hβ, rfl⟩

/-- A cobordism diffeomorphic to a mapping cylinder is one. -/
theorem IsMappingCylinder.of_isDiffeomorphic {M M' : DecoratedCobordism S T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hM : M.IsMappingCylinder f)
    (h : M.IsDiffeomorphic M') : M'.IsMappingCylinder f := by
  obtain ⟨ψ, ⟨ho, ε, hε, hin, hout⟩, hfig, hw⟩ := hM
  obtain ⟨θ, ⟨hθ, ⟨ε₁, hε₁, hθin⟩, ε₂, hε₂, hθout⟩, hθfig, hw'⟩ := h
  refine ⟨θ.symm.trans ψ, ⟨hθ.diffeomorph_symm.diffeomorph_trans ho, min ε (min ε₁ ε₂),
    lt_min hε (lt_min hε₁ hε₂), fun p hp => ?_, fun p hp => ?_⟩, ?_, hw'.symm.trans hw⟩
  · change ((ψ (θ.symm _)).1 : ℝ) = _ ∧ (ψ (θ.symm _)).2 = _
    rw [← hθin p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))), θ.symm_apply_apply]
    exact hin p (hp.trans_le (min_le_left _ _))
  · change ((ψ (θ.symm _)).1 : ℝ) = _ ∧ (ψ (θ.symm _)).2 = _
    rw [← hθout p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))), θ.symm_apply_apply]
    exact hout p (hp.trans_le (min_le_left _ _))
  · have hd := fun t (ht : t ∈ Ioo (0 : ℝ) 1) x => (ψ.symm.contMDiff.contMDiffAt.comp (t, x)
      (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)
    rw [← hθfig, hfig, verticalFigure_map]
    · rfl
    · exact fun p _ t _ => θ.mdifferentiable (by simp) _
    · exact hd
    · exact fun t ht x => ((θ.contMDiff.comp ψ.symm.contMDiff).contMDiffAt.comp (t, x)
        (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)

/-- **Every diffeomorphism that preserves the orientation and the marked points has an admissible
mapping cylinder.** -/
theorem exists_isMappingCylinder_of_image_marks
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) :
    ∃ M : DecoratedCobordism S T, M.IsAdmissible ∧ M.IsMappingCylinder f := by
  obtain ⟨L, hL, g, rfl⟩ := exists_surfaceIso_withLagrangian f hf hm
  obtain ⟨A, hAa, hA⟩ := exists_isMappingCylinder g
  exact ⟨A.retarget S.lagrangian S.isLagrangian T.lagrangian T.isLagrangian 0, hAa,
    hA.retarget S.lagrangian S.isLagrangian T.lagrangian T.isLagrangian⟩

/-- **A gluing of mapping cylinders is, up to the weight, a mapping cylinder of the composite.** -/
theorem IsMappingCylinder.of_isGluing {A : DecoratedCobordism S T} {B : DecoratedCobordism T U}
    {X : DecoratedCobordism S U}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hfm : MarkedPoint.map f '' S.marks = T.marks) (hA : A.IsMappingCylinder f)
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    (hg : T.surface.orientation.Preserves U.surface.orientation g)
    (hgm : MarkedPoint.map g '' T.marks = U.marks) (hB : B.IsMappingCylinder g)
    (h : A.IsGluing B X) :
    ({ X with weight := 0 } : DecoratedCobordism S U).IsMappingCylinder (f.trans g) := by
  obtain ⟨L', hL', g', rfl⟩ := exists_surfaceIso_withLagrangian g hg hgm
  obtain ⟨L, hL, f', rfl⟩ :=
    exists_surfaceIso_withLagrangian (T := T.withLagrangian L' hL') f hf hfm
  obtain ⟨n, hX⟩ := h.exists_retarget 0 0 L hL L' hL' U.lagrangian U.isLagrangian
  obtain ⟨Y, -, hY⟩ := exists_isMappingCylinder (f'.trans g')
  have hd := (IsMappingCylinder.isDiffeomorphic_gluing (g := f') (h := g')
    (hA.retarget L hL L' hL') (hB.retarget L' hL' U.lagrangian U.isLagrangian) hX hY).symm
  have hw : Y.weight = 0 := by
    obtain ⟨_, _, _, hw⟩ := hY
    exact hw
  have hd' := hd.withWeight 0
  rw [show ({ Y with weight := 0 } : DecoratedCobordism _ _) = Y from hw ▸ rfl] at hd'
  obtain ⟨ψ, hψ, hfig, hw'⟩ := hY.of_isDiffeomorphic hd'
  exact ⟨ψ, hψ, hfig, hw'⟩

end DecoratedCobordism

/-- **Squares.** A diffeomorphism of cobordisms over diffeomorphisms of their ends makes the
images of the cobordisms and of the two mapping cylinders commute up to a scalar. -/
theorem IsAdmissibleTQFT.exists_smul_square {k : Type v} [Field k]
    {obj : DecoratedSurface C → FGModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      M.IsAdmissible → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (htq : IsAdmissibleTQFT obj map μ u) {R R' S S' : DecoratedSurface C}
    {M : DecoratedCobordism R S} {M' : DecoratedCobordism R' S'} (hM : M.IsAdmissible)
    (hM' : M'.IsAdmissible)
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hfm : MarkedPoint.map f '' R.marks = R'.marks)
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hgm : MarkedPoint.map g '' S.marks = S'.marks)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = M'.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar (p.1, g p.2))
    (hfig : M.graph.figure.map ψ = M'.graph.figure)
    {A : DecoratedCobordism R R'} (hA : A.IsMappingCylinder f) (hAa : A.IsAdmissible)
    {B : DecoratedCobordism S S'} (hB : B.IsMappingCylinder g) (hBa : B.IsAdmissible) :
    ∃ c : k, c ≠ 0 ∧ map A hAa ≫ map M' hM' = c • (map M hM ≫ map B hBa) := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M B
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing A M'
  rw [← htq.map_comp A M' Y hAa hM' (hY.isAdmissible hAa hM') hY,
    ← htq.map_comp M B X hM hBa (hX.isAdmissible hM hBa) hX]
  refine htq.exists_map_eq_smul X Y _ _ ?_
  obtain ⟨LR, hLR, f', rfl⟩ := exists_surfaceIso_withLagrangian f hf hfm
  obtain ⟨LS, hLS, g', rfl⟩ := exists_surfaceIso_withLagrangian g hg hgm
  obtain ⟨nX, hX'⟩ :=
    hX.exists_retarget M.weight 0 LR hLR LS hLS S'.lagrangian S'.isLagrangian
  obtain ⟨nY, hY'⟩ := hY.exists_retarget 0 M'.weight LR hLR R'.lagrangian R'.isLagrangian
    S'.lagrangian S'.isLagrangian
  have h₁ := (DecoratedCobordism.IsMappingCylinder.gluing_right (g := g')
    (hB.retarget LS hLS S'.lagrangian S'.isLagrangian) hX').withWeight Y.weight
  have h₂ := (DecoratedCobordism.IsMappingCylinder.gluing_left (g := f')
    (hA.retarget LR hLR R'.lagrangian R'.isLagrangian) hY').withWeight Y.weight
  have h₃ : ({ (M.retarget LR hLR LS hLS M.weight).relabelOut g' with weight := Y.weight } :
      DecoratedCobordism (R.withLagrangian LR hLR) S').IsDiffeomorphic
      { (M'.retarget R'.lagrangian R'.isLagrangian S'.lagrangian S'.isLagrangian
        M'.weight).relabelIn f' with weight := Y.weight } := by
    obtain ⟨ε, hε, hout⟩ := hout
    exact ⟨ψ, ⟨hψ, hin, ε, hε, fun p hp => (hout (p.1, g'.toDiffeomorph.symm p.2) hp).trans
      (congrArg M'.toBordismB.outCollar
        (Prod.ext rfl (g'.toDiffeomorph.apply_symm_apply p.2)))⟩, hfig, rfl⟩
  obtain ⟨θ, hθ, hfigθ, hw⟩ := (h₁.trans h₃).trans h₂.symm
  exact ⟨θ, hθ, hfigθ, hw⟩

end DGGPR

end
