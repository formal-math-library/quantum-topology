/-
Functions on components: maps of cobordisms in which mapping cylinders act by permutations.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.CGP.CylinderEnds
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Surface.MappingClassGroup
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Functions on components

To a decorated surface we give the complex functions on its components and to a cobordism the map
that reads a function at a component of the incoming end joined to the given one.  A mapping
cylinder then acts by the permutation of the components, so this gives a projective representation
of mapping classes; on three spheres the class of the cyclic permutation is not its own inverse.

## Main results

* `DefectTQFT.Components.map_eq_of_isMappingCylinder`: cylinders permute.
* `DefectTQFT.Components.exists_representation`: the projective action of mapping classes.
* `DefectTQFT.Components.mk_cycle_ne_mk_symm`: three spheres.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v u

namespace DefectTQFT.Components

variable {C : Type u}

/-- The functions on the components of a surface. -/
def obj (S : DecoratedSurface C) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (ConnectedComponents S.surface.carrier → ℂ)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- The components `s` and `t` of the two ends are joined in the cobordism. -/
def Joined (M : DecoratedCobordism S T) (s : ConnectedComponents S.surface.carrier)
    (t : ConnectedComponents T.surface.carrier) : Prop :=
  ∃ x y, ConnectedComponents.mk x = s ∧ ConnectedComponents.mk y = t ∧
    M.toBordismB.outEnd y ∈ connectedComponent (M.toBordismB.inEnd x)

open Classical in
/-- A function is read at a component of the incoming end that is joined to the given one. -/
def linMap (M : DecoratedCobordism S T) :
    (ConnectedComponents S.surface.carrier → ℂ) →ₗ[ℂ]
      (ConnectedComponents T.surface.carrier → ℂ) where
  toFun g t := if h : ∃ s, Joined M s t then g h.choose else 0
  map_add' g g' := by funext t; dsimp; split_ifs <;> simp
  map_smul' c g := by funext t; dsimp; split_ifs <;> simp

/-- The map of a cobordism. -/
def map (M : DecoratedCobordism S T) : obj S ⟶ obj T := ModuleCat.ofHom (linMap M)

/-- The bijection of components of a homeomorphism. -/
def componentsEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := f.continuous.connectedComponentsMap
  invFun := f.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg _ (f.symm_apply_apply x)
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg _ (f.apply_symm_apply x)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The permutation of the functions that a homeomorphism of surfaces induces. -/
def permute (f : S.surface.carrier ≃ₜ T.surface.carrier) : obj S ≃ₗ[ℂ] obj T :=
  LinearEquiv.funCongrLeft ℂ ℂ (componentsEquiv f).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The value of a permuted function. -/
theorem permute_apply (f : S.surface.carrier ≃ₜ T.surface.carrier)
    (g : ConnectedComponents S.surface.carrier → ℂ) (y : T.surface.carrier) :
    (permute f g : ConnectedComponents T.surface.carrier → ℂ) (ConnectedComponents.mk y) =
      g (ConnectedComponents.mk (f.symm y)) :=
  rfl

/-- **A mapping cylinder permutes the components.** -/
theorem map_eq_of_isMappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {M : DecoratedCobordism S T} (hM : M.IsMappingCylinder f) :
    map M = ModuleCat.ofHom (permute f.toHomeomorph).toLinearMap := by
  obtain ⟨ψ, hψ, -, -⟩ := hM
  refine ModuleCat.hom_ext (LinearMap.ext fun g => funext fun t => ?_)
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe t
  have h : ∃ s, Joined M s (ConnectedComponents.mk y) := by
    refine ⟨_, f.symm y, y, rfl, rfl, ?_⟩
    simpa using hψ.outEnd_mem_connectedComponent (f.symm y)
  classical
  change dite _ _ _ = g (ConnectedComponents.mk (f.symm y))
  rw [dif_pos h]
  obtain ⟨x, y', hx, hy', hj⟩ := h.choose_spec
  refine congrArg g (hx.symm.trans ?_)
  have h1 : ConnectedComponents.mk y' = ConnectedComponents.mk (f x) :=
    ConnectedComponents.coe_eq_coe'.2 (hψ.mem_connectedComponent_of_outEnd_mem hj)
  have h2 := congrArg f.symm.continuous.connectedComponentsMap (hy'.symm.trans h1)
  exact (h2.trans (congrArg ConnectedComponents.mk (f.symm_apply_apply x))).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Permutations compose. -/
theorem permute_mul
    (f g : S.surface.carrier ≃ₜ S.surface.carrier) : permute (f * g) = permute f * permute g := by
  refine LinearEquiv.ext fun a => funext fun c => ?_
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The identity permutes nothing. -/
theorem permute_one : permute (1 : S.surface.carrier ≃ₜ S.surface.carrier) = 1 := by
  refine LinearEquiv.ext fun a => funext fun c => ?_
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- An orientation-preserving diffeomorphism of surfaces without marked points has a cylinder. -/
theorem exists_cylinder (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    ∃ M : DecoratedCobordism S T, M.IsMappingCylinder f := by
  refine ⟨DecoratedCobordism.plain hS hT ((BordismB.cylinder T.surface).relabelIn f hf) 0,
    BordismB.cylinderDiffeomorph T.surface, CGP.isCylinderMap_relabelIn_cylinder f hf, ?_, rfl⟩
  refine (CobordismGraph.figure_withoutRibbons hS hT _).trans (Prod.ext ?_ rfl)
  refine (Set.eq_empty_of_forall_notMem ?_).symm
  rintro z ⟨p, hp, -⟩
  rw [hT] at hp
  exact hp

/-- The permutation of a diffeomorphism is the image of one of its mapping cylinders. -/
theorem exists_cylinder_map (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    ∃ M : DecoratedCobordism S T, M.IsMappingCylinder f ∧
      map M = ModuleCat.ofHom (permute f.toHomeomorph).toLinearMap := by
  obtain ⟨M, hM⟩ := exists_cylinder hS hT f hf
  exact ⟨M, hM, map_eq_of_isMappingCylinder hM⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The projective action on the functions on components**: mapping classes act by their
permutations. -/
theorem exists_representation (S : DecoratedSurface C) :
    ∃ ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (obj S ≃ₗ[ℂ] obj S) ⧸ Subgroup.center (obj S ≃ₗ[ℂ] obj S),
      ∀ f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
        ρ (QuotientGroup.mk f) =
          QuotientGroup.mk (permute (f : S.surface.carrier ≃ₜ S.surface.carrier)) := by
  let R : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier) →*
      (obj S ≃ₗ[ℂ] obj S) :=
    MonoidHom.mk' (fun f => permute (f : S.surface.carrier ≃ₜ S.surface.carrier))
      fun f g => permute_mul _ _
  have hker : Surface.smoothIsotopicToOne S.surface.orientation (∅ : Set S.surface.carrier) ≤
      ((QuotientGroup.mk' (Subgroup.center (obj S ≃ₗ[ℂ] obj S))).comp R).ker := by
    intro f hf
    obtain ⟨F, -, hs, h0, h1⟩ := hf
    have hR : R f = 1 := by
      refine LinearEquiv.ext fun a => funext fun c => ?_
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      change a (ConnectedComponents.mk ((f : S.surface.carrier ≃ₜ S.surface.carrier).symm y)) =
        a (ConnectedComponents.mk y)
      refine congrArg a ?_
      let x := (f : S.surface.carrier ≃ₜ S.surface.carrier).symm y
      have hconn : IsPreconnected (range fun t : ℝ => F t x) :=
        isPreconnected_range (hs.continuous.comp (continuous_id.prodMk continuous_const))
      have e0 : F 0 x = y := by
        rw [h0]
        exact Homeomorph.apply_symm_apply _ y
      have e1 : F 1 x = x := by rw [h1]; rfl
      exact ConnectedComponents.coe_eq_coe'.2 (hconn.subset_connectedComponent
        (x := y) ⟨0, e0⟩ ⟨1, e1⟩)
    exact (congrArg (QuotientGroup.mk (s := Subgroup.center (obj S ≃ₗ[ℂ] obj S))) hR).trans rfl
  exact ⟨QuotientGroup.lift _ _ hker, fun f => rfl⟩

section ThreeSpheres

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The sphere without marked points. -/
def sphere : DecoratedSurface C := DecoratedSurface.ofExtended BordismB.StereoSphere.extended

/-- Three spheres. -/
def three : DecoratedSurface C := (sphere.sum sphere).sum sphere

/-- Three spheres have no marked points. -/
theorem marks_three : (three (C := C)).marks = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p (⟨q, (⟨q', hq', -⟩ | ⟨q', hq', -⟩), -⟩ | ⟨q, hq, -⟩) <;>
    first | exact hq' | exact hq

/-- The cyclic permutation of three spheres. -/
def cycle : (three (C := C)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (three (C := C)).surface.carrier :=
  (ClosedOrientedManifold.sumComm (sphere.surface.sum sphere.surface) sphere.surface).trans
    (ClosedOrientedManifold.sumAssoc sphere.surface sphere.surface sphere.surface).symm

/-- The cyclic permutation preserves orientation. -/
theorem preserves_cycle :
    (three (C := C)).surface.orientation.Preserves (three (C := C)).surface.orientation cycle :=
  Manifold.Orientation.Preserves.diffeomorph_trans
    (ClosedOrientedManifold.preserves_sumComm _ _)
    (ClosedOrientedManifold.preserves_sumAssoc_symm _ _ _)

/-- The cyclic permutation is a member of the group of diffeomorphisms. -/
theorem cycle_mem : (cycle (C := C)).toHomeomorph ∈
    Surface.diffeoGroup (three (C := C)).surface.orientation
      (∅ : Set (three (C := C)).surface.carrier) :=
  ⟨⟨⟨cycle.contMDiff, cycle.symm.contMDiff, preserves_cycle⟩,
      fun x hx => absurd hx (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])⟩,
    by simp [Homeomorph.preserving]⟩

/-- A point of a sphere. -/
def point : (sphere (C := C)).surface.carrier :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- **The class of the cyclic permutation of three spheres is not its own inverse.** -/
theorem mk_cycle_ne_mk_symm :
    (QuotientGroup.mk (permute (cycle (C := C)).toHomeomorph) :
        (obj (three (C := C)) ≃ₗ[ℂ] obj three) ⧸ Subgroup.center (obj (three (C := C)) ≃ₗ[ℂ] obj three)) ≠
      QuotientGroup.mk (permute (cycle (C := C)).toHomeomorph).symm := by
  intro h
  rw [QuotientGroup.eq, Subgroup.mem_center_iff] at h
  let c : ConnectedComponents (three (C := C)).surface.carrier :=
    ConnectedComponents.mk (Sum.inl (Sum.inl point))
  classical
  let w : obj (three (C := C)) ≃ₗ[ℂ] obj three :=
    LinearEquiv.piCongrRight fun d =>
      LinearEquiv.smulOfUnit (if d = c then Units.mk0 (2 : ℂ) two_ne_zero else 1)
  have h' := congrArg (fun e : obj (three (C := C)) ≃ₗ[ℂ] obj three =>
    (e (fun _ => (1 : ℂ)) : ConnectedComponents (three (C := C)).surface.carrier → ℂ)
      (ConnectedComponents.mk (Sum.inl (Sum.inr point)))) (h w)
  have hne : ∀ {a b : (three (C := C)).surface.carrier} (χ : _ → Bool), Continuous χ →
      χ a ≠ χ b → ConnectedComponents.mk a ≠ ConnectedComponents.mk b := fun χ hχ hab he =>
    hab (congrArg hχ.connectedComponentsLift he)
  have h1 : ConnectedComponents.mk (Sum.inl (Sum.inr point) : (three (C := C)).surface.carrier) ≠
      c :=
    hne (Sum.elim (Sum.elim (fun _ => true) fun _ => false) fun _ => false)
      (continuous_sum_dom.2 ⟨continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩,
        continuous_const⟩) Bool.false_ne_true
  change ((if ConnectedComponents.mk (Sum.inl (Sum.inr point)) = c then
        Units.mk0 (2 : ℂ) two_ne_zero else 1 : ℂˣ) : ℂ) * 1 =
    ((if c = c then Units.mk0 (2 : ℂ) two_ne_zero else 1 : ℂˣ) : ℂ) * 1 at h'
  rw [mul_one, mul_one] at h'
  have h2 : ((1 : ℂˣ) : ℂ) = (Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) :=
    ((congrArg Units.val (if_neg h1)).symm.trans h').trans (congrArg Units.val (if_pos rfl))
  norm_num at h2

end ThreeSpheres

end DefectTQFT.Components

end
