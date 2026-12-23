/-
Mapping cylinders of diffeomorphisms which carry the rays of the framings.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DefectTQFT.RT.Reframe

/-!
# Diffeomorphisms which carry rays

A mapping cylinder needs a diffeomorphism which carries framings up to positive factors.  Through
the surface with the carried marked points the laws of exact isomorphisms apply to it.

## Main definitions

* `DefectTQFT.MappingCylinder.rayTarget T g`: the target with the carried marked points.

## Main results

* `DefectTQFT.MappingCylinder.exists_cylinder_of_sameRays`: cylinders exist.
* `DefectTQFT.MappingCylinder.exists_map_eq_comp`: the covariance of fillings.
* `DefectTQFT.MappingCylinder.comp_of_sameRays`: composites have no anomaly.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v u

namespace DefectTQFT.MappingCylinder

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- A mapping cylinder with its outgoing end read through an isomorphism is a mapping cylinder
of the composite. -/
theorem isMappingCylinder_relabelOut {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {M : DecoratedCobordism R S} (hM : M.IsMappingCylinder f) (g : SurfaceIso S T) :
    (M.relabelOut g).IsMappingCylinder (f.trans g.toDiffeomorph) := by
  obtain ⟨ψ, ⟨ho, ε, hε, hin, hout⟩, hfig, hw⟩ := hM
  let Φ : (Icc (0 : ℝ) 1 × S.surface.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × T.surface.carrier) :=
    (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr g.toDiffeomorph
  have hΦo : ((Manifold.Orientation.icc 0 1).prod S.surface.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod T.surface.orientation) Φ := fun p =>
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ p.1)
      (g.preserves p.2) mdifferentiableAt_id (g.toDiffeomorph.mdifferentiable (by simp) p.2)
  refine ⟨ψ.trans Φ, ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho hΦo, ε, hε,
    fun p hp => ⟨(hin p hp).1, congrArg g.toDiffeomorph (hin p hp).2⟩, fun p hp =>
      ⟨(hout (p.1, g.toDiffeomorph.symm p.2) hp).1,
        (congrArg g.toDiffeomorph (hout (p.1, g.toDiffeomorph.symm p.2) hp).2).trans
          (g.toDiffeomorph.apply_symm_apply p.2)⟩⟩, ?_, hw⟩
  refine hfig.trans ?_
  set j : ℝ → S.surface.carrier → M.toBordismB.carrier :=
    fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x) with hj
  set j' : ℝ → T.surface.carrier → M.toBordismB.carrier :=
    fun t y => j t (g.toDiffeomorph.symm y) with hj'
  show verticalFigure S j = verticalFigure T j'
  have hjt : ∀ t, MDifferentiable (𝓡 2) (𝓡∂ (2 + 1)) (j t) := fun t =>
    (ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have key : ∀ (p : MarkedPoint C S.surface) (τ a b c : ℝ),
      ((⟨j τ p.pt, (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) τ 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j τ) p.pt p.vec +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) τ 1, p.colour⟩ :
        Σ x : M.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) =
      ⟨j' τ (g.toDiffeomorph p.pt), (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j' s (g.toDiffeomorph p.pt)) τ 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' τ) (g.toDiffeomorph p.pt)
            (mfderiv (𝓡 2) (𝓡 2) g.toDiffeomorph p.pt p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j' s (g.toDiffeomorph p.pt)) τ 1,
        p.colour⟩ := by
    intro p τ a b c
    have h1 : ∀ s, j' s (g.toDiffeomorph p.pt) = j s p.pt := fun s => by
      simp [hj']
    have h2 : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' τ) (g.toDiffeomorph p.pt)
        (mfderiv (𝓡 2) (𝓡 2) g.toDiffeomorph p.pt p.vec) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j τ) p.pt p.vec := by
      have hd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j' τ) (g.toDiffeomorph p.pt) :=
        (hjt τ _).comp _ (g.toDiffeomorph.symm.mdifferentiable (by simp) _)
      rw [← mfderiv_comp_apply p.pt hd (g.toDiffeomorph.mdifferentiable (by simp) _)]
      congr 2
      funext x
      simp [hj']
    rw [show (fun s => j' s (g.toDiffeomorph p.pt)) = fun s => j s p.pt from funext h1]
    rw [h2]
    exact Sigma.ext (h1 τ).symm HEq.rfl
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨p, hp, τ, hτ, a, ha, b, hb, c, rfl⟩
    exact ⟨MarkedPoint.map g.toDiffeomorph p, g.image_marks ▸ mem_image_of_mem _ hp, τ, hτ, a, ha,
      b, hb, c, key p τ a b c⟩
  · rintro ⟨q, hq, τ, hτ, a, ha, b, hb, c, rfl⟩
    rw [← g.image_marks] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, hp, τ, hτ, a, ha, b, hb, c, (key p τ a b c).symm⟩

variable {m : Set (MarkedPoint C T.surface)} (hfin : m.Finite) (hinj : InjOn MarkedPoint.pt m)
  (h : SameRays T.marks m)

/-- Cylinders stay cylinders. -/
theorem isMappingCylinder_reframeOut {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {A : DecoratedCobordism S T} (hA : A.IsMappingCylinder f) :
    DecoratedCobordism.IsMappingCylinder (S' := withMarks T m hfin hinj) f
      (reframeOut A hfin hinj h) := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := hA
  refine ⟨ψ, hψ, ?_, hw⟩
  rw [figure_reframeOut, hfig]
  exact (verticalFigure_withMarks hfin hinj h _).symm

/-- Gluings stay gluings. -/
theorem isGluing_reframeOut {M : DecoratedCobordism R S} {A : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (hX : M.IsGluing A X) :
    M.IsGluing (reframeOut A hfin hinj h) (reframeOut X hfin hinj h) := by
  obtain ⟨j₁, j₂, hglue, hsupp, hfig, hcoup, hw⟩ := hX
  refine ⟨j₁, j₂, hglue, ?_, ?_, ?_, hw⟩
  · rw [support_reframeOut, support_reframeOut]
    exact hsupp
  · rw [figure_reframeOut, figure_reframeOut]
    exact hfig
  · rw [figure_reframeOut, figure_reframeOut]
    exact hcoup

/-- Diffeomorphic cobordisms stay diffeomorphic. -/
theorem isDiffeomorphic_reframeOut {M M' : DecoratedCobordism S T} (hM : M.IsDiffeomorphic M') :
    (reframeOut M hfin hinj h).IsDiffeomorphic (reframeOut M' hfin hinj h) := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := hM
  refine ⟨ψ, hψ, ?_, hw⟩
  rw [figure_reframeOut, figure_reframeOut]
  exact hfig

/-- Two changes that end where they started give a diffeomorphic cobordism. -/
theorem isDiffeomorphic_reframeOut_reframeOut (M : DecoratedCobordism S T) :
    (reframeOut (T := withMarks T m hfin hinj) (reframeOut M hfin hinj h) T.finite_marks
      T.injOn_pt h.symm).IsDiffeomorphic M := by
  obtain ⟨ψ, hψ, hfig, -⟩ := DecoratedCobordism.isDiffeomorphic_refl M
  refine ⟨ψ, hψ, ?_, rfl⟩
  refine Eq.trans (congrArg (BordismFigure.map ψ) ?_) hfig
  exact (figure_reframeOut _ _ _ _).trans (figure_reframeOut M hfin hinj h)

variable (T) in
/-- The target with the marked points carried by `g`. -/
def rayTarget (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) : DecoratedSurface C :=
  withMarks T (MarkedPoint.map g '' S.marks) (S.finite_marks.image _) (by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    rw [S.injOn_pt hp hq (g.injective e)])

/-- A diffeomorphism which carries orientation and Lagrangian subspace, as an isomorphism onto
the target with the carried marked points. -/
def rayIso (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : S.surface.orientation.Preserves T.surface.orientation g)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = T.lagrangian) :
    SurfaceIso S (rayTarget T g) where
  toDiffeomorph := g
  preserves := hg
  image_marks := rfl
  comap_lagrangian := hL

variable {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  (hg : S.surface.orientation.Preserves T.surface.orientation g)
  (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = T.lagrangian)
  (hr : SameRays (MarkedPoint.map g '' S.marks) T.marks)

/-- A cobordism into the target of `g`, read as one into `T`. -/
def readRays {R : DecoratedSurface C} (M : DecoratedCobordism R (rayTarget T g)) :
    DecoratedCobordism R T :=
  reframeOut M T.finite_marks T.injOn_pt hr

include hg hL hr

/-- **Cylinders exist** for diffeomorphisms which carry rays. -/
theorem exists_cylinder_of_sameRays :
    ∃ A : DecoratedCobordism S T, A.IsMappingCylinder g := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder (rayIso g hg hL)
  exact ⟨readRays hr A, isMappingCylinder_reframeOut (T := rayTarget T g) T.finite_marks
    T.injOn_pt hr hA⟩

/-- Gluing a cylinder of `g` to the outgoing end reads that end through `g`. -/
theorem gluing_right_of_sameRays {M : DecoratedCobordism R S} {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder g) {X : DecoratedCobordism R T} (hX : M.IsGluing A X) :
    X.IsDiffeomorphic (readRays hr (M.relabelOut (rayIso g hg hL))) := by
  have hA' := isMappingCylinder_reframeOut (T := T) (S.finite_marks.image _)
    (rayTarget T g).injOn_pt hr.symm hA
  have hX' := isGluing_reframeOut (T := T) (S.finite_marks.image _) (rayTarget T g).injOn_pt
    hr.symm hX
  have h1 := DecoratedCobordism.IsMappingCylinder.gluing_right (g := rayIso g hg hL) hA' hX'
  exact (isDiffeomorphic_reframeOut_reframeOut (T := T) (S.finite_marks.image _)
    (rayTarget T g).injOn_pt hr.symm X).symm.trans
      (isDiffeomorphic_reframeOut (T := rayTarget T g) T.finite_marks T.injOn_pt hr h1)

variable {k : Type v} [Field k] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- **Covariance of fillings.**  The filling read through `g` has the map of the filling followed
by any cylinder of `g`. -/
theorem map_readRays_relabelOut (M : DecoratedCobordism R S) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder g) :
    map (readRays hr (M.relabelOut (rayIso g hg hL))) = map M ≫ map A := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M A
  rw [← hZ.map_comp M A X hX]
  exact (hZ.map_congr X _ (gluing_right_of_sameRays hg hL hr hA hX)).symm

/-- **Composites have no anomaly.**  For diffeomorphisms which carry rays and Lagrangian
subspaces the operators compose. -/
theorem comp_of_sameRays {φ : obj R ⟶ obj S} {ψ : obj S ⟶ obj T}
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hA : IsCylinderOperator map f φ) (hB : IsCylinderOperator map g ψ) :
    IsCylinderOperator map (f.trans g) (φ ≫ ψ) := by
  obtain ⟨A, hA, rfl⟩ := hA
  obtain ⟨B, hB, rfl⟩ := hB
  refine ⟨_, ?_, map_readRays_relabelOut hg hL hr hZ A hB⟩
  exact isMappingCylinder_reframeOut (T := rayTarget T g) T.finite_marks T.injOn_pt hr
    (isMappingCylinder_relabelOut hA (rayIso g hg hL))

end DefectTQFT.MappingCylinder

end
