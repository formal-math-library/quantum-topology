import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Topology.Compactness.Paracompact


open CategoryTheory MonoidalCategory Limits
open Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval

noncomputable section

universe u v w u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄


def cornerJacobianSign {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanQuadrant 2) N] (f : M → N) (x : M) : SignType :=
  SignType.sign (mfderiv (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) f x : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))).det

structure OrientedMfldCorners where
  carrier : Type
  [str : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [paracompact : ParacompactSpace carrier]
  [charted : ChartedSpace (EuclideanQuadrant 2) carrier]
  [smooth : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ carrier]
  sign : carrier → SignType
  sign_ne_zero (x : carrier) : sign x ≠ 0
  eventually_eq (e : OpenPartialHomeomorph carrier (EuclideanQuadrant 2))
    (he : e ∈ atlas (EuclideanQuadrant 2) carrier) (x : carrier) (hx : x ∈ e.source) :
    ∀ᶠ y in 𝓝 x, sign y * cornerJacobianSign e y = sign x * cornerJacobianSign e x

namespace OrientedMfldCorners

attribute [instance] str t2 paracompact charted smooth

instance instCategory : Category OrientedMfldCorners where
  Hom M N := {f : M.carrier → N.carrier // IsOpenEmbedding f ∧ IsLocalDiffeomorph (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞ f ∧
    ∀ x, N.sign (f x) = M.sign x * cornerJacobianSign f x}
  id M := ⟨id, .id, (Diffeomorph.refl (modelWithCornersEuclideanQuadrant 2) M.carrier ∞).isLocalDiffeomorph, fun x => by
    have h : cornerJacobianSign (id : M.carrier → M.carrier) x = 1 := by
      unfold cornerJacobianSign; erw [mfderiv_id]
      exact (congrArg _ LinearMap.det_id).trans sign_one
    rw [h, mul_one]; rfl⟩
  comp {M N P} f g := ⟨g.1 ∘ f.1, g.2.1.comp f.2.1, fun x => (f.2.2.1 x).comp _ _ (g.2.2.1 (f.1 x)),
    fun x => by
      have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
      have h : cornerJacobianSign (g.1 ∘ f.1) x =
          cornerJacobianSign g.1 (f.1 x) * cornerJacobianSign f.1 x := by
        unfold cornerJacobianSign
        erw [mfderiv_comp x (g.2.2.1.contMDiff.mdifferentiableAt hne)
          (f.2.2.1.contMDiff.mdifferentiableAt hne)]
        refine Eq.trans ?_ (sign_mul _ _)
        exact congrArg _ (LinearMap.det_comp _ _)
      change P.sign (g.1 (f.1 x)) = _
      rw [h, g.2.2.2, f.2.2.2, mul_assoc, mul_comm (cornerJacobianSign f.1 x)]⟩

instance instFunLikeHom (M N : OrientedMfldCorners) : FunLike (M ⟶ N) M.carrier N.carrier where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

instance instTopologicalSpaceHom (M N : OrientedMfldCorners) : TopologicalSpace (M ⟶ N) :=
  .induced (fun f => (⟨f.1, f.2.1.continuous⟩ : C(M.carrier, N.carrier))) inferInstance

abbrev empty : OrientedMfldCorners where
  carrier := Empty
  charted := ChartedSpace.empty _ _
  sign _ := 1
  sign_ne_zero _ := one_ne_zero
  eventually_eq _ _ x := x.elim





instance paracompactSpace_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ParacompactSpace X] [ParacompactSpace Y] : ParacompactSpace (X ⊕ Y) where
  locallyFinite_refinement ι s ho hc := by
    obtain ⟨β₁, t₁, ht₁o, ht₁c, ht₁f, ht₁s⟩ := ParacompactSpace.locallyFinite_refinement ι
      (fun i => Sum.inl ⁻¹' s i) (fun i => (ho i).preimage continuous_inl)
      (by rw [← Set.preimage_iUnion, hc, Set.preimage_univ])
    obtain ⟨β₂, t₂, ht₂o, ht₂c, ht₂f, ht₂s⟩ := ParacompactSpace.locallyFinite_refinement ι
      (fun i => Sum.inr ⁻¹' s i) (fun i => (ho i).preimage continuous_inr)
      (by rw [← Set.preimage_iUnion, hc, Set.preimage_univ])
    refine ⟨β₁ ⊕ β₂, Sum.elim (fun b => Sum.inl '' t₁ b) (fun b => Sum.inr '' t₂ b),
      ?_, ?_, ?_, ?_⟩
    · rintro (b | b)
      · exact isOpenMap_inl _ (ht₁o b)
      · exact isOpenMap_inr _ (ht₂o b)
    · refine Set.eq_univ_of_forall ?_
      rintro (x | x)
      · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (ht₁c ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨.inl b, x, hb, rfl⟩
      · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (ht₂c ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨.inr b, x, hb, rfl⟩
    · rintro (x | x)
      · obtain ⟨U, hU, hfin⟩ := ht₁f x
        refine ⟨Sum.inl '' U, isOpenMap_inl.image_mem_nhds hU, (hfin.image Sum.inl).subset ?_⟩
        rintro (b | b) ⟨_, ⟨y, hy, rfl⟩, ⟨z, hz, hzy⟩⟩
        · exact ⟨b, ⟨y, hy, Sum.inl_injective hzy ▸ hz⟩, rfl⟩
        · exact (Sum.inl_ne_inr hzy).elim
      · obtain ⟨U, hU, hfin⟩ := ht₂f x
        refine ⟨Sum.inr '' U, isOpenMap_inr.image_mem_nhds hU, (hfin.image Sum.inr).subset ?_⟩
        rintro (b | b) ⟨_, ⟨y, hy, rfl⟩, ⟨z, hz, hzy⟩⟩
        · exact (Sum.inr_ne_inl hzy).elim
        · exact ⟨b, ⟨y, hy, Sum.inr_injective hzy ▸ hz⟩, rfl⟩
    · rintro (b | b)
      · obtain ⟨i, hi⟩ := ht₁s b
        exact ⟨i, Set.image_subset_iff.2 hi⟩
      · obtain ⟨i, hi⟩ := ht₂s b
        exact ⟨i, Set.image_subset_iff.2 hi⟩


def disjointUnion (M N : OrientedMfldCorners) : OrientedMfldCorners where
  carrier := M.carrier ⊕ N.carrier
  sign := Sum.elim M.sign N.sign
  sign_ne_zero
    | .inl x => M.sign_ne_zero x
    | .inr x => N.sign_ne_zero x
  eventually_eq e he x hx := by
    have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
    rcases ChartedSpace.mem_atlas_sum he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · have key (y) (hy : y ∈ f.source) :
          cornerJacobianSign (f.lift_openEmbedding (X' := M.carrier ⊕ N.carrier)
            IsOpenEmbedding.inl) (Sum.inl y) = cornerJacobianSign f y := by
        have hc : f.lift_openEmbedding (X' := M.carrier ⊕ N.carrier) IsOpenEmbedding.inl ∘
            Sum.inl = f := funext fun z => f.lift_openEmbedding_apply _
        unfold cornerJacobianSign
        conv_rhs => rw [← hc]
        erw [mfderiv_comp y (mdifferentiableAt_atlas he ⟨y, hy, rfl⟩)
          ((ContMDiff.inl : ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞ (@Sum.inl M.carrier N.carrier)) y
            |>.mdifferentiableAt hne),
          mfderiv_sumInl (p := Sum.inl y)]
        rfl
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      rw [← IsOpenEmbedding.inl.map_nhds_eq, Filter.eventually_map]
      filter_upwards [M.eventually_eq f hf x₀ hx₀, f.open_source.mem_nhds hx₀] with y hy hys
      rw [key y hys, key x₀ hx₀]
      exact hy
    · have key (y) (hy : y ∈ f.source) :
          cornerJacobianSign (f.lift_openEmbedding (X' := M.carrier ⊕ N.carrier)
            IsOpenEmbedding.inr) (Sum.inr y) = cornerJacobianSign f y := by
        have hc : f.lift_openEmbedding (X' := M.carrier ⊕ N.carrier) IsOpenEmbedding.inr ∘
            Sum.inr = f := funext fun z => f.lift_openEmbedding_apply _
        unfold cornerJacobianSign
        conv_rhs => rw [← hc]
        erw [mfderiv_comp y (mdifferentiableAt_atlas he ⟨y, hy, rfl⟩)
          ((ContMDiff.inr : ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞ (@Sum.inr M.carrier N.carrier)) y
            |>.mdifferentiableAt hne),
          mfderiv_sumInr]
        rfl
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      rw [← IsOpenEmbedding.inr.map_nhds_eq, Filter.eventually_map]
      filter_upwards [N.eventually_eq f hf x₀ hx₀, f.open_source.mem_nhds hx₀] with y hy hys
      rw [key y hys, key x₀ hx₀]
      exact hy

theorem sign_inl (M N : OrientedMfldCorners) (x : M.carrier) :
    (disjointUnion M N).sign (Sum.inl x) =
      M.sign x * cornerJacobianSign (N := (disjointUnion M N).carrier) Sum.inl x := by
  have h : cornerJacobianSign (N := (disjointUnion M N).carrier) Sum.inl x = 1 := by
    unfold cornerJacobianSign
    erw [mfderiv_sumInl (p := Sum.inl x)]; exact (congrArg _ LinearMap.det_id).trans sign_one
  rw [h, mul_one]; rfl

theorem sign_inr (M N : OrientedMfldCorners) (x : N.carrier) :
    (disjointUnion M N).sign (Sum.inr x) =
      N.sign x * cornerJacobianSign (N := (disjointUnion M N).carrier) Sum.inr x := by
  have h : cornerJacobianSign (N := (disjointUnion M N).carrier) Sum.inr x = 1 := by
    unfold cornerJacobianSign
    erw [mfderiv_sumInr]; exact (congrArg _ LinearMap.det_id).trans sign_one
  rw [h, mul_one]; rfl

def inl (M N : OrientedMfldCorners) : M ⟶ disjointUnion M N :=
  ⟨Sum.inl, IsOpenEmbedding.inl, fun x =>
    ⟨{ toFun := Sum.inl
       invFun := Sum.elim id fun _ => x
       source := Set.univ
       target := Set.range Sum.inl
       map_source' := fun y _ => ⟨y, rfl⟩
       map_target' := fun _ _ => trivial
       left_inv' := fun _ _ => rfl
       right_inv' := by rintro _ ⟨y, rfl⟩; rfl
       open_source := isOpen_univ
       open_target := isOpen_range_inl
       contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
       contMDiffOn_invFun := (contMDiff_id.sumElim contMDiff_const).contMDiffOn },
      trivial, fun _ _ => rfl⟩, sign_inl M N⟩

def inr (M N : OrientedMfldCorners) : N ⟶ disjointUnion M N :=
  ⟨Sum.inr, IsOpenEmbedding.inr, fun x =>
    ⟨{ toFun := Sum.inr
       invFun := Sum.elim (fun _ => x) id
       source := Set.univ
       target := Set.range Sum.inr
       map_source' := fun y _ => ⟨y, rfl⟩
       map_target' := fun _ _ => trivial
       left_inv' := fun _ _ => rfl
       right_inv' := by rintro _ ⟨y, rfl⟩; rfl
       open_source := isOpen_univ
       open_target := isOpen_range_inr
       contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
       contMDiffOn_invFun := (contMDiff_const.sumElim contMDiff_id).contMDiffOn },
      trivial, fun _ _ => rfl⟩, sign_inr M N⟩

def IsDiskUnion (bdry : Bool) : ObjectProperty OrientedMfldCorners := fun M =>
  ∃ (n : ℕ) (V : Fin n → Opens M.carrier), Pairwise (Function.onFun Disjoint V) ∧
    iSup V = ⊤ ∧ ∀ i, Nonempty (V i ≃ₘ^∞⟮(modelWithCornersEuclideanQuadrant 2), 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)))⟯ (EuclideanSpace ℝ (Fin 2))) ∨ bdry = true ∧
      (Nonempty (V i ≃ₘ^∞⟮(modelWithCornersEuclideanQuadrant 2), 𝓡∂ 2⟯ EuclideanHalfSpace 2) ∨
        Nonempty (V i ≃ₘ^∞⟮(modelWithCornersEuclideanQuadrant 2), (modelWithCornersEuclideanQuadrant 2)⟯ EuclideanQuadrant 2))

end OrientedMfldCorners

abbrev CornerDisc (bdry : Bool) : Type 1 := (OrientedMfldCorners.IsDiskUnion bdry).FullSubcategory

namespace CornerDisc

instance (bdry : Bool) (X Y : CornerDisc bdry) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun g : X ⟶ Y => g.hom) inferInstance









end CornerDisc

open MonoidalLeftAction in
structure IsInternalEnd {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction A M] (O : M) where
  algebra : Mon A
  [modObj : ModObj algebra.X O]
  bijective (a : A) :
    Function.Bijective fun f : a ⟶ algebra.X => (f ⊵ₗ O) ≫ ModObj.smul (M := algebra.X)

def Bialgebra.invariants (k H R : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
    [AddCommMonoid R] [Module k R] [Module H R] [IsScalarTower k H R] : Submodule k R where
  carrier := {x | ∀ h : H, h • x = CoalgebraStruct.counit (R := k) h • x}
  add_mem' hx hy h := by rw [smul_add, smul_add, hx h, hy h]
  zero_mem' h := by rw [smul_zero, smul_zero]
  smul_mem' c x hx h := by
    rw [← algebraMap_smul H c x, smul_smul, ← Algebra.commutes, ← smul_smul, hx h,
      algebraMap_smul, smul_comm, algebraMap_smul]
