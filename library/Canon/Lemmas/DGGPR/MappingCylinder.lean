/-
Mapping cylinders of surfaces without marks: existence, direction and the identity law.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The direction of a mapping cylinder

A mapping cylinder determines its diffeomorphism up to homotopy.  So the cylinder of a Dehn twist
of the torus is no mapping cylinder of the inverse twist, whose action on the first cohomology is
another.  The identity cylinder of a surface without marks is neutral for composition.

* `DGGPR.DecoratedCobordism.isMappingCylinder_plainRelabel`: existence without marks.
* `DGGPR.DecoratedCobordism.IsMappingCylinder.homotopic`: **the direction is determined**.
* `DGGPR.DecoratedCobordism.exists_isMappingCylinder_dehnTwist`: the twist, not its inverse.
* `DGGPR.DecoratedCobordism.exists_isGluing_plain_cylinder`: **the identity cylinder is neutral**.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- The cylinder over a surface without marks, its incoming end read through an orientation
preserving `f`, is a mapping cylinder of `f`. -/
theorem isMappingCylinder_plainRelabel (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) :
    (plain hS hS' ((BordismB.cylinder S'.surface).relabelIn f hf) 0).IsMappingCylinder f := by
  refine ⟨cylinderDiffeomorph S'.surface, CGP.isCylinderMap_relabelIn_cylinder f hf, ?_, rfl⟩
  refine (CobordismGraph.figure_withoutRibbons hS hS' _).trans (Prod.ext ?_ rfl)
  refine (eq_empty_of_forall_notMem ?_).symm
  rintro z ⟨p, hp, -⟩
  rw [hS'] at hp
  exact hp

/-- **The direction is determined**: two diffeomorphisms with one mapping cylinder are
homotopic. -/
theorem IsMappingCylinder.homotopic {M : DecoratedCobordism S S'}
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (hf : M.IsMappingCylinder f)
    (hg : M.IsMappingCylinder g) :
    (⟨f, f.continuous⟩ : C(S.surface.carrier, S'.surface.carrier)).Homotopic
      ⟨g, g.continuous⟩ := by
  obtain ⟨ψ, ⟨-, ε, hε, hin, hout⟩, -⟩ := hf
  obtain ⟨φ, ⟨-, δ, hδ, hin', hout'⟩, -⟩ := hg
  have h0 : ∀ r : ℝ, 0 < r → (Manifold.halfLineMk 0).1 0 < r := fun r hr => by
    simpa [Manifold.halfLineMk] using hr
  let pr : C(M.toBordismB.carrier, S'.surface.carrier) :=
    ⟨fun w => (ψ w).2, continuous_snd.comp ψ.continuous⟩
  let pr' : C(M.toBordismB.carrier, S'.surface.carrier) :=
    ⟨fun w => (φ w).2, continuous_snd.comp φ.continuous⟩
  have hf' : pr.comp M.toBordismB.inEnd = ⟨f, f.continuous⟩ :=
    ContinuousMap.ext fun x => (hin (Manifold.halfLineMk 0, x) (h0 ε hε)).2
  have hg' : pr'.comp M.toBordismB.inEnd = ⟨g, g.continuous⟩ :=
    ContinuousMap.ext fun x => (hin' (Manifold.halfLineMk 0, x) (h0 δ hδ)).2
  have hp : pr.comp M.toBordismB.outEnd = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => (hout (Manifold.halfLineMk 0, y) (h0 ε hε)).2
  have hone : ∀ y, M.toBordismB.outEnd y = φ.symm (⟨1, by norm_num⟩, y) := fun y => by
    obtain ⟨h1, h2⟩ := hout' (Manifold.halfLineMk 0, y) (h0 δ hδ)
    refine φ.injective ((Prod.ext (Subtype.ext (h1.trans ?_)) h2).trans
      (φ.apply_symm_apply _).symm)
    simp [Manifold.halfLineMk]
  have H : (ContinuousMap.id M.toBordismB.carrier).Homotopic (M.toBordismB.outEnd.comp pr') := by
    refine ⟨⟨⟨fun q => φ.symm (projIcc (0 : ℝ) 1 zero_le_one
      ((1 - (q.1 : ℝ)) * ((φ q.2).1 : ℝ) + q.1), (φ q.2).2), ?_⟩, fun w => ?_, fun w => ?_⟩⟩
    · exact φ.symm.continuous.comp ((continuous_projIcc.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp
          (continuous_fst.comp (φ.continuous.comp continuous_snd)))).add
        (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_snd.comp (φ.continuous.comp continuous_snd)))
    · show φ.symm (projIcc (0 : ℝ) 1 zero_le_one ((1 - (0 : ℝ)) * ((φ w).1 : ℝ) + 0), (φ w).2) = w
      rw [sub_zero, one_mul, add_zero, projIcc_val]
      exact φ.symm_apply_apply w
    · show φ.symm (projIcc (0 : ℝ) 1 zero_le_one ((1 - (1 : ℝ)) * ((φ w).1 : ℝ) + 1), (φ w).2) =
        M.toBordismB.outEnd (φ w).2
      rw [sub_self, zero_mul, zero_add, hone, projIcc_of_right_le _ le_rfl]
  have key := ((ContinuousMap.Homotopic.refl pr).comp H).comp
    (ContinuousMap.Homotopic.refl M.toBordismB.inEnd)
  rw [ContinuousMap.comp_id, hf', ← ContinuousMap.comp_assoc, hp, ContinuousMap.id_comp,
    hg'] at key
  exact key

/-- **The Dehn twist of the torus has a mapping cylinder which is none of its inverse.** -/
theorem exists_isMappingCylinder_dehnTwist
    (L : Submodule ℝ (singularCohomologyB ℝ (BordismB.flatTorus).carrier ℝ 1))
    (hL : BordismB.flatTorus.IsLagrangianB L) :
    ∃ M : DecoratedCobordism (DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩ :
        DecoratedSurface C) (DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩),
      M.IsMappingCylinder Manifold.FlatTorus.dehnTwist ∧
        ¬ M.IsMappingCylinder Manifold.FlatTorus.dehnTwist.symm := by
  refine ⟨_, isMappingCylinder_plainRelabel rfl rfl _ Manifold.FlatTorus.preserves_dehnTwist,
    fun h => ?_⟩
  have hh := singularCohomologyB.map_eq_of_homotopic (R := ℝ) (A := ℝ) 1
    ((isMappingCylinder_plainRelabel (C := C)
      (S := DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩)
      (S' := DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩) rfl rfl _
      Manifold.FlatTorus.preserves_dehnTwist).homotopic h)
  let T : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) :=
    ⟨Manifold.FlatTorus.dehnTwist, Manifold.FlatTorus.dehnTwist.continuous⟩
  let T' : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) :=
    ⟨Manifold.FlatTorus.dehnTwist.symm, Manifold.FlatTorus.dehnTwist.symm.continuous⟩
  have hT : T'.comp T = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Manifold.FlatTorus.dehnTwist.symm_apply_apply x
  have e1 : singularCohomologyB.map ℝ ℝ 1 T' (Manifold.FlatTorus.windingClassOne ℝ) =
      Manifold.FlatTorus.windingClassOne ℝ + Manifold.FlatTorus.windingClassTwo ℝ :=
    (LinearMap.congr_fun hh (Manifold.FlatTorus.windingClassOne ℝ)).symm.trans
      (Manifold.FlatTorus.map_dehnTwist_windingClassOne ℝ)
  have e2 := congrArg (singularCohomologyB.map ℝ ℝ 1 T) e1
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hT, singularCohomologyB.map_id,
    LinearMap.id_apply, map_add, Manifold.FlatTorus.map_dehnTwist_windingClassOne,
    Manifold.FlatTorus.map_dehnTwist_windingClassTwo, add_assoc, left_eq_add,
    ← two_smul ℝ, smul_eq_zero] at e2
  exact Manifold.FlatTorus.windingClassTwo_ne_zero ℝ (e2.resolve_left two_ne_zero)

/-- **The identity cylinder is neutral**: a cobordism without ribbons glued to the identity
cylinder of its outgoing surface is that cobordism. -/
theorem exists_isGluing_plain_cylinder (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) (n : ℤ) :
    ∃ M : DecoratedCobordism S' S', M.IsMappingCylinder (Diffeomorph.refl _ _ _) ∧
      (plain hS hS' W n).IsGluing M (plain hS hS' W n) := by
  refine ⟨plain hS' hS' (BordismB.cylinder S'.surface) 0,
    ⟨cylinderDiffeomorph S'.surface, CGP.isCylinderMap_cylinder _, ?_, rfl⟩, ?_⟩
  · refine (CobordismGraph.figure_withoutRibbons hS' hS' _).trans (Prod.ext ?_ rfl)
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro z ⟨p, hp, -⟩
    rw [hS'] at hp
    exact hp
  obtain ⟨j₁, j₂, hj⟩ := BordismB.exists_isGluing_self_cylinder W
  obtain ⟨β, hβ, hL⟩ := S'.isLagrangian
  refine ⟨j₁, j₂, hj, ?_, ?_, ?_, β, hβ, ?_⟩
  · simp only [plain, CobordismGraph.support_withoutRibbons, image_empty]
    exact (union_empty _).symm
  · simp only [plain, CobordismGraph.figure_withoutRibbons, BordismFigure.map, image_empty]
    exact Set.ext fun z => ⟨fun hz => hz.1.elim,
      by rintro (⟨_, h, -⟩ | ⟨_, h, -⟩) <;> exact h.elim⟩
  · simp only [plain, CobordismGraph.figure_withoutRibbons, BordismFigure.map, image_empty]
    exact (union_empty _).symm
  · have h2 : (BordismB.cylinder S'.surface).pullLagrangian S'.lagrangian = S'.lagrangian :=
      map_comap_map_outEnd_cylinder _ _
    show n = n + 0 - β.maslovIndexB (W.pushLagrangian S.lagrangian) S'.lagrangian
      ((BordismB.cylinder S'.surface).pullLagrangian S'.lagrangian)
    rw [h2, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β hL.1
      fun x _ y hy hxy => by simpa using S'.lagrangian.sub_mem hxy hy]
    simp

end DGGPR.DecoratedCobordism

end
