/-
States carried by diffeomorphisms of surfaces and states with renumbered circles.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.States
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Carrying and renumbering states

An orientation preserving diffeomorphism of surfaces which carries circles to circles carries
their states, and the marked surface of the image is the image of the marked surface.  States
which differ only in the numbering of their circles have one marked surface.

## Main definitions and results

* `FieldTheoryResults.RTDefect.circleModelMap`, `FieldTheoryResults.RTDefect.circleMarksMap`: the carried states.
* `FieldTheoryResults.RTDefect.marks_circleModelMap`: their marks are the images of the marks.
* `FieldTheoryResults.RTDefect.IsRenumbering`, `FieldTheoryResults.RTDefect.IsRenumbering.marked_eq`.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR AlgebraicTopology
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {S S' : BordismB.ExtendedSurface}

section Map

variable (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (hf : S.surface.orientation.Preserves S'.surface.orientation f)

/-- The circles of a model carried by a diffeomorphism. -/
def circleModelMap (P : CircleModel θ S) : CircleModel θ S' where
  count := P.count
  annulus a := f ∘ P.annulus a
  isLocalDiffeomorph a x :=
    (P.isLocalDiffeomorph a x).comp (𝓡 2) S'.surface.carrier (f.isLocalDiffeomorph _)
  preserves a x := Manifold.Orientation.PreservesAt.comp (hf _) (P.preserves a x)
    (f.mdifferentiable (by simp) _) ((P.isLocalDiffeomorph a x).mdifferentiableAt (by simp))
  injective := fun _ _ h => P.injective (f.injective h)
  algebra := P.algebra

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The marks of the carried circles are the images of the marks. -/
theorem marks_circleModelMap (P : CircleModel θ S) (positive : Bool) :
    ((circleModelMap f hf P).marked positive).marks =
      MarkedPoint.map f '' (P.marked positive).marks := by
  have h : ∀ a, (circleModelMap f hf P).mark positive a = MarkedPoint.map f (P.mark positive a) :=
    fun a => MarkedPoint.ext_of rfl rfl (congrArg
      (fun L : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (0, 1))
      (mfderiv_comp ((1 : Circle), (0 : ℝ)) (f.mdifferentiable (by simp) _)
        ((P.isLocalDiffeomorph a _).mdifferentiableAt (by simp)))) rfl
  exact (congrArg range (funext h)).trans (range_comp (MarkedPoint.map f) (P.mark positive))

/-- The isomorphism of marked surfaces of a diffeomorphism which carries circles. -/
def markedIso (P : CircleModel θ S) (positive : Bool)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S'.lagrangian) :
    SurfaceIso (P.marked positive) ((circleModelMap f hf P).marked positive) where
  toDiffeomorph := f
  preserves := hf
  image_marks := (marks_circleModelMap f hf P positive).symm
  comap_lagrangian := hL

variable {W : WallPattern θ S.surface.carrier} {W' : WallPattern θ S'.surface.carrier}

/-- A motion seen through a homeomorphism. -/
def motionMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : X ≃ₜ Y) (m : Motion X) :
    Motion Y where
  toHomeomorph s := (g.symm.trans (m.toHomeomorph s)).trans g
  continuous_uncurry := g.continuous.comp (m.continuous_uncurry.comp
    (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))
  zero_apply y := (congrArg g (m.zero_apply _)).trans (g.apply_symm_apply y)

/-- The state carried by a diffeomorphism which carries circles to circles. -/
def circleMarksMap (hc : W.IsCarried f W') (a : CircleMarks W) : CircleMarks W' where
  motion := motionMap f.toHomeomorph a.motion
  model := circleModelMap f hf a.model
  image_support := by
    have hs : W'.support = f '' W.support := by
      ext y
      refine ⟨fun hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩, ?_⟩
      · rwa [← hc.mem_support_iff, f.apply_symm_apply]
      · rintro ⟨x, hx, rfl⟩
        exact (hc.mem_support_iff x).2 hx
    rw [hs, image_image]
    refine Eq.trans ?_ (range_comp f fun p : Fin a.model.count × Circle =>
      a.model.annulus p.1 (p.2, 0)).symm
    rw [← a.image_support, image_image]
    exact image_congr fun x _ => congrArg f (congrArg a.motion.last (f.symm_apply_apply x))
  front b z := by
    have ht : Tendsto (fun r => a.motion.last.symm (a.model.annulus b (z, r))) (𝓝 0)
        (𝓝 (a.motion.last.symm (a.model.annulus b (z, 0)))) :=
      ((a.motion.last.symm.continuous.comp
        (a.model.isLocalDiffeomorph b).contMDiff.continuous).comp
          (Continuous.prodMk continuous_const continuous_id)).tendsto 0
    have hmem : a.motion.last.symm (a.model.annulus b (z, 0)) ∈ W.support := by
      have : a.model.annulus b (z, 0) ∈ a.motion.last '' W.support :=
        a.image_support ▸ mem_range_self (b, z)
      obtain ⟨x, hx, he⟩ := this
      rw [← he, a.motion.last.symm_apply_apply]
      exact hx
    have he := ht.eventually (hc.mem_front_iff _ hmem)
    have key : ∀ r, (motionMap f.toHomeomorph a.motion).last.symm
        ((circleModelMap f hf a.model).annulus b (z, r)) =
          f (a.motion.last.symm (a.model.annulus b (z, r))) := fun r => by
      rw [Homeomorph.symm_apply_eq]
      refine (congrArg f ?_).symm
      exact (congrArg a.motion.last (f.symm_apply_apply _)).trans (a.motion.last.apply_symm_apply _)
    exact ⟨((a.front b z).1.and (he.filter_mono nhdsWithin_le_nhds)).mono
        fun r hr => key r ▸ hr.2.2 hr.1,
      ((a.front b z).2.and (he.filter_mono nhdsWithin_le_nhds)).mono
        fun r hr => key r ▸ fun h => hr.1 (hr.2.1 h)⟩
  colour_eq b z h := by
    have key : (motionMap f.toHomeomorph a.motion).last.symm
        ((circleModelMap f hf a.model).annulus b (z, 0)) =
          f (a.motion.last.symm (a.model.annulus b (z, 0))) := by
      rw [Homeomorph.symm_apply_eq]
      refine (congrArg f ?_).symm
      exact (congrArg a.motion.last (f.symm_apply_apply _)).trans (a.motion.last.apply_symm_apply _)
    have hx : a.motion.last.symm (a.model.annulus b (z, 0)) ∈ W.support :=
      (hc.mem_support_iff _).1 (key ▸ h)
    exact (congrArg W'.colour (Subtype.ext key)).trans
      ((hc.colour_eq ⟨_, hx⟩).trans (a.colour_eq b z hx))

end Map

variable {W : WallPattern θ S.surface.carrier}

/-- Two states with one motion whose circles differ in their numbering only. -/
structure IsRenumbering (a b : CircleMarks W) : Prop where
  motion_eq : a.motion = b.motion
  exists_equiv : ∃ σ : Fin a.model.count ≃ Fin b.model.count,
    ∀ i, b.model.annulus (σ i) = a.model.annulus i ∧ b.model.algebra (σ i) = a.model.algebra i

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Renumbered circles have one marked surface. -/
theorem IsRenumbering.marked_eq {a b : CircleMarks W} (h : IsRenumbering a b) (positive : Bool) :
    a.model.marked positive = b.model.marked positive := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv
  have hm : ∀ i, b.model.mark positive (σ i) = a.model.mark positive i := fun i =>
    MarkedPoint.ext_of (congrFun (hσ i).1 (1, 0)) rfl
      (congrArg (fun g : Circle × ℝ → S.surface.carrier =>
        ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) g (1, 0)
          ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) : EuclideanSpace ℝ (Fin 2))) (hσ i).1)
      (congrArg WallAlgebra.obj (hσ i).2)
  simp only [CircleModel.marked]
  congr 1
  rw [← σ.surjective.range_comp (b.model.mark positive)]
  exact congrArg range (funext fun i => (hm i).symm)

end FieldTheoryResults.RTDefect

end
