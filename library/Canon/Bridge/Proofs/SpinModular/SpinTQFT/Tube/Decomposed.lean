/-
Two connected spin surfaces are decomposed into connected ones.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Cut
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Split
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.PuncturedCylinder
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.Spheres
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.TraceObject

/-!
# Connected sums inside the cylinder

The identity of a spin surface with two components is the composite of two balls beside a
cylinder with the punctured cylinder.  Where the balls are, under all closings, a combination of
necks, it is so one of composites with a connected level surface, hence it is decomposed into
morphisms through connected spin surfaces.

## Main results

* `Canon.SpinTQFT.isDecomposed_of_vector_eq_sum`
* `BordismB.ExtendedSpinSurface.exists_balls_comp`
* `BordismB.ExtendedSpinSurface.isDecomposed_pair`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped ContDiff Topology
open Set Function Filter Canon.SpinTQFT Canon.SpinTQFT.Space
open Canon (SpinLinkedBordism LinkedBordism Bordism collarModel)
open Canon (differential)

namespace Canon.SpinTQFT

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ}

/-- If a morphism into an end beside an object, followed by a morphism to the object, is the
identity and is under all closings a combination of ones that give morphisms through objects with
`P`, the object is decomposed. -/
theorem isDecomposed_of_vector_eq_sum {P : 𝒞 → Prop} {A Z : 𝒞} {B : 𝟙_ 𝒞 ⟶ A} (R : A ⊗ Z ⟶ Z)
    (hR : (λ_ Z).inv ≫ B ▷ Z ≫ R = 𝟙 Z) {ι : Type} [Fintype ι] (c : ι → ℂ) (k : ι → (𝟙_ 𝒞 ⟶ A))
    (hv : vector τ B = ∑ i, c i • vector τ (k i))
    (hk : ∀ i, ∃ S, P S ∧ ∃ (n : Z ⟶ S) (m : S ⟶ Z), (λ_ Z).inv ≫ k i ▷ Z ≫ R = n ≫ m) :
    IsDecomposed τ P Z := by
  choose S hS n m hnm using hk
  refine ⟨ι, inferInstance, S, n, m, c, hS, fun W x y => ?_⟩
  have key : ∀ b : 𝟙_ 𝒞 ⟶ A, b ≫ (ρ_ A).inv ≫ A ◁ x ≫ (α_ A Z W).inv ≫ R ▷ W ≫ y =
      x ≫ ((λ_ Z).inv ≫ b ▷ Z ≫ R) ▷ W ≫ y := fun b => by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← unitors_inv_equal,
      ← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left_assoc]
    simp only [comp_whiskerRight, Category.assoc, leftUnitor_tensor_inv, Iso.hom_inv_id_assoc]
  have h := congrArg (Space.evaluate ((ρ_ A).inv ≫ A ◁ x ≫ (α_ A Z W).inv ≫ R ▷ W ≫ y)) hv
  simp only [map_sum, map_smul, evaluate_vector, smul_eq_mul, key, hR, hnm, id_whiskerRight,
    Category.id_comp] at h
  exact h

end Canon.SpinTQFT

namespace BordismB.ExtendedSpinSurface

variable {τ : (𝟙_ ExtendedSpinSurface ⟶ 𝟙_ ExtendedSpinSurface) → ℂ}

/-- The cylinder of a surface, two points of which meet all components, is two balls beside it
followed by a piece whose composite with the neck beside the cylinder has a function with a
connected regular level. -/
theorem exists_plain_tube (Z : ExtendedSpinSurface) (w : ℤ) {a b : Z.toExtendedSurface.surface.carrier}
    (hab : a ≠ b) (hcomp : ∀ z, a ∈ connectedComponent z ∨ b ∈ connectedComponent z) :
    ∃ n : LinkedBordism (sphereEnds.sum Z.toExtendedSurface).toOther Z.toExtendedSurface.toOther,
      n.link.support = ∅ ∧
      ((balls.sumOver (Canon.LinkedBordism.unitCylinder Z.toExtendedSurface)).comp n).weight = w ∧
      (∃ φ : Diffeomorph (collarModel 2) (collarModel 2)
          ((balls.sumOver (Canon.LinkedBordism.unitCylinder
            Z.toExtendedSurface)).comp n).bordism.carrier
          ((Canon.SpinLinkedBordism.idCylinder Z).precomp (SpinIso.emptySum Z)).bordism.carrier ∞,
        ((balls.sumOver (Canon.LinkedBordism.unitCylinder
            Z.toExtendedSurface)).comp n).bordism.orientationB.Preserves
          ((Canon.SpinLinkedBordism.idCylinder Z).precomp
            (SpinIso.emptySum Z)).bordism.orientationB φ ∧
        (∀ x, φ ∘ ((balls.sumOver (Canon.LinkedBordism.unitCylinder
            Z.toExtendedSurface)).comp n).bordism.inCollar =ᶠ[𝓝 (x, 0)]
          ((Canon.SpinLinkedBordism.idCylinder Z).precomp (SpinIso.emptySum Z)).bordism.inCollar) ∧
        ∀ y, φ ∘ ((balls.sumOver (Canon.LinkedBordism.unitCylinder
            Z.toExtendedSurface)).comp n).bordism.outCollar =ᶠ[𝓝 (y, 0)]
          ((Canon.SpinLinkedBordism.idCylinder Z).precomp (SpinIso.emptySum Z)).bordism.outCollar) ∧
      ∃ f : ((neck.bordism.sumOver (Canon.LinkedBordism.unitCylinder
          Z.toExtendedSurface).bordism).comp n.bordism).carrier → ℝ,
        ContMDiff (collarModel 2) (modelWithCornersSelf ℝ ℝ) ∞ f ∧
        (∀ x, f (((neck.bordism.sumOver (Canon.LinkedBordism.unitCylinder
          Z.toExtendedSurface).bordism).comp n.bordism).inCollar (x, 0)) < 0) ∧
        (∀ z, 0 < f (((neck.bordism.sumOver (Canon.LinkedBordism.unitCylinder
          Z.toExtendedSurface).bordism).comp n.bordism).outCollar (z, 0))) ∧
        (∀ x, f x = 0 → differential (collarModel 2) (modelWithCornersSelf ℝ ℝ) f x ≠ 0) ∧
        IsConnected (f ⁻¹' {0}) := by
  obtain ⟨R₀, g, ⟨φ, hφ, hin, hout⟩, hg, hgin, hgout, hreg, hconn⟩ :=
    Canon.PuncturedCylinder.exists_puncturedCylinder
      (Z := Z.toExtendedSurface.toOther.surface) hab hcomp
  have hid : Canon.IsOrientationPreserving
      (sphereEnds.sum Z.toExtendedSurface).toOther.surface.orientation
      (Canon.PuncturedCylinder.Ends Z.toExtendedSurface.toOther.surface).orientation
      (Diffeomorph.refl (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) _ ∞) := by
    have e := ClosedOrientedManifold.toOther_sum_orientation sphereEnds.surface
      Z.toExtendedSurface.surface
    show Canon.IsOrientationPreserving (sphereEnds.surface.orientation.sum
      Z.toExtendedSurface.surface.orientation).toOther _ id
    rw [e]
    exact Canon.isOrientationPreserving_id _
  let W : Bordism (sphereEnds.sum Z.toExtendedSurface).toOther.surface
      Z.toExtendedSurface.toOther.surface :=
    R₀.precomp (X := Canon.PuncturedCylinder.Ends Z.toExtendedSurface.toOther.surface)
      (Diffeomorph.refl (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) _ ∞) hid
  let m := balls.sumOver (Canon.LinkedBordism.unitCylinder Z.toExtendedSurface)
  let n₀ : LinkedBordism (sphereEnds.sum Z.toExtendedSurface).toOther
      Z.toExtendedSurface.toOther :=
    { bordism := W
      weight := 0
      link := Canon.FramedLink.emptyLink _ _
      link_subset_interior := by
        simp [Canon.FramedLink.image, Canon.FramedLink.support, Canon.FramedLink.emptyLink] }
  refine ⟨{ n₀ with weight := w - (m.comp n₀).weight }, ?_, ?_, ⟨φ, ?_, ?_, hout⟩,
    Canon.Neck.exists_neckLevel (Canon.LinkedBordism.unitCylinder Z.toExtendedSurface).bordism R₀
      hg hgin (fun z => by
        have h : g (R₀.outCollar (z, 0)) = 1 / 2 := (hgout z).self_of_nhds
        rw [h]
        norm_num) hreg hconn⟩
  · simp [n₀, Canon.FramedLink.support, Canon.FramedLink.emptyLink]
  · show m.weight + (w - (m.weight + 0 - _)) - _ = _
    ring
  · -- the two middle surfaces differ by how their orientations are written
    let C₀ := Canon.PuncturedCylinder.capping Z.toExtendedSurface.toOther.surface
    have h₁ : ∀ v ∈ (C₀.gluing R₀).away₁, Canon.PreservesOrientationAt C₀.orientation _
        (φ ∘ (C₀.gluing R₀).inl) v := fun v hv =>
      Canon.PreservesOrientationAt.comp (hφ _) ((C₀.gluing R₀).preservesOrientationAt_inl
          (hc₁ := C₀.isOrientationPreserving_gluing₁ R₀)
          (hc₂ := C₀.isOrientationReversing_gluing₂ R₀) hv) (φ.mdifferentiable (by simp) _)
        (((C₀.gluing R₀).isLocalDiffeomorphAt_inl hv).mdifferentiableAt (by simp))
    have h₂ : ∀ v ∈ (C₀.gluing R₀).away₂, Canon.PreservesOrientationAt R₀.orientation _
        (φ ∘ (C₀.gluing R₀).inr) v := fun v hv =>
      Canon.PreservesOrientationAt.comp (hφ _) ((C₀.gluing R₀).preservesOrientationAt_inr
          (hc₁ := C₀.isOrientationPreserving_gluing₁ R₀)
          (hc₂ := C₀.isOrientationReversing_gluing₂ R₀) hv) (φ.mdifferentiable (by simp) _)
        (((C₀.gluing R₀).isLocalDiffeomorphAt_inr hv).mdifferentiableAt (by simp))
    exact (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      ((m.bordism.gluing W).isOrientationPreserving_of_away
        (hc₁ := m.bordism.isOrientationPreserving_gluing₁ W)
        (hc₂ := m.bordism.isOrientationReversing_gluing₂ W) φ.isLocalDiffeomorph h₁ h₂)
  · rintro (x | z)
    · exact isEmptyElim x
    · let c : C((ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier ⊕
          Z.toExtendedSurface.surface.carrier) × EuclideanHalfSpace 1,
          (((Canon.ClosedOrientedManifold.empty 2).disjointUnion
            (Canon.ClosedOrientedManifold.empty 2)).carrier ⊕
            Z.toExtendedSurface.surface.carrier) × EuclideanHalfSpace 1) :=
        ⟨Prod.map (Sum.map (fun x => isEmptyElim x) id) id,
          ((continuous_of_discreteTopology).sumMap continuous_id).prodMap continuous_id⟩
      have hc := (c.continuous.tendsto' (Sum.inr z, 0) (Sum.inr z, 0) rfl).eventually
        (hin (Sum.inr z))
      filter_upwards [hc] with p hp
      obtain ⟨x | y, t⟩ := p
      · exact isEmptyElim x
      · exact hp

/-- The identity of a spin surface, two points of which meet all components, is two balls beside
it followed by a morphism that makes every neck a morphism through a connected spin surface, when
spin linked bordisms are cut at connected levels. -/
theorem exists_balls_comp
    (hcut : ∀ {S T : ExtendedSpinSurface} (X : SpinLinkedBordism S T), X.link.support = ∅ →
      ∀ f : X.bordism.carrier → ℝ, ContMDiff (collarModel 2) (modelWithCornersSelf ℝ ℝ) ∞ f →
      (∀ x, f (X.bordism.inCollar (x, 0)) < 0) → (∀ z, 0 < f (X.bordism.outCollar (z, 0))) →
      (∀ x, f x = 0 → differential (collarModel 2) (modelWithCornersSelf ℝ ℝ) f x ≠ 0) →
      IsConnected (f ⁻¹' {0}) →
        ∃ (U : ExtendedSpinSurface) (n : SpinLinkedBordism S U) (m : SpinLinkedBordism U T),
          ConnectedSpace U.toExtendedSurface.surface.carrier ∧ (n.comp m).IsEquivalent X)
    (Z : ExtendedSpinSurface) {a b : Z.toExtendedSurface.surface.carrier} (hab : a ≠ b)
    (hcomp : ∀ z, a ∈ connectedComponent z ∨ b ∈ connectedComponent z) :
    ∃ (σ : _root_.Manifold.RigidSpinStructure sphereEnds.surface.orientation)
      (B : SpinLinkedBordism ExtendedSpinSurface.empty ⟨sphereEnds, σ⟩)
      (R : (ExtendedSpinSurface.mk sphereEnds σ) ⊗ Z ⟶ Z),
      B.toLinkedBordism = balls ∧ (λ_ Z).inv ≫ homMk B ▷ Z ≫ R = 𝟙 Z ∧
      ∀ N : SpinLinkedBordism ExtendedSpinSurface.empty ⟨sphereEnds, σ⟩, N.toLinkedBordism = neck →
        ∃ S : ExtendedSpinSurface, ConnectedSpace S.toExtendedSurface.surface.carrier ∧
          ∃ (n : Z ⟶ S) (m : S ⟶ Z), (λ_ Z).inv ≫ homMk N ▷ Z ≫ R = n ≫ m := by
  have hc : (Canon.LinkedBordism.unitCylinder Z.toExtendedSurface).link.support = ∅ :=
    Canon.LinkedBordism.support_cylinder _ _
  have hb : balls.link.support = ∅ := by
    simp [Canon.FramedLink.support, Canon.FramedLink.emptyLink]
  let X := (Canon.SpinLinkedBordism.idCylinder Z).precomp (SpinIso.emptySum Z)
  obtain ⟨n, hn, hw, ⟨φ, hφ, hin, hout⟩, f, hf, hfin, hfout, hfreg, hfconn⟩ :=
    exists_plain_tube Z X.weight hab hcomp
  have hm : (balls.sumOver (Canon.LinkedBordism.unitCylinder
      Z.toExtendedSurface)).link.support = ∅ := by
    rw [Canon.LinkedBordism.support_sumOver, hb, hc]
    simp
    rfl
  obtain ⟨σ, M, N, hM, hN, hMN⟩ := Canon.SpinLinkedBordism.exists_cut X _ n hm hn hw φ hφ hin
    hout hc
  obtain ⟨σ₁, σ₂, M₁, M₂, gi, hM₁, hM₂, hgi, hgM⟩ :=
    Canon.SpinLinkedBordism.exists_split M _ _ hb hc hM
  let R : (ExtendedSpinSurface.mk sphereEnds σ₁) ⊗ Z ⟶ Z :=
    (ExtendedSpinSurface.mk sphereEnds σ₁) ◁ homMk M₂ ≫ ofIso gi ≫ homMk N
  have hcompose : ∀ K : SpinLinkedBordism ExtendedSpinSurface.empty ⟨sphereEnds, σ₁⟩,
      homMk K ▷ Z ≫ R = homMk (((K.sum M₂).postcomp gi).comp N) := fun K => by
    rw [← homMk_comp_homMk, ← homMk_comp_ofIso, ← homMk_tensor_homMk,
      MonoidalCategory.tensorHom_def]
    exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
  refine ⟨σ₁, M₁, R, hM₁, ?_, fun K hK => ?_⟩
  · rw [hcompose, ← homMk_comp_homMk, homMk_eq_iff.2 hgM, homMk_comp_homMk,
      homMk_eq_iff.2 hMN, ← ofIso_comp_homMk, ← id_eq_homMk, Category.comp_id]
    exact (λ_ Z).inv_hom_id
  obtain ⟨LK, qK, hKi, hKo, hKt⟩ := K
  obtain rfl : LK = neck := hK
  obtain ⟨L₂, q₂, h2i, h2o, h2t⟩ := M₂
  obtain rfl : L₂ = Canon.LinkedBordism.unitCylinder Z.toExtendedSurface := hM₂
  obtain ⟨LN, qN, hNi, hNo, hNt⟩ := N
  obtain rfl : LN = n := hN
  obtain ⟨gd, gp, gl, gs⟩ := gi
  obtain rfl : gd = Diffeomorph.refl (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) _ ∞ := hgi
  have hs : (neck.sumOver (Canon.LinkedBordism.unitCylinder
      Z.toExtendedSurface)).link.support = ∅ := by
    rw [Canon.LinkedBordism.support_sumOver, hc]
    simp [Canon.FramedLink.support, Canon.FramedLink.emptyLink]
    rfl
  obtain ⟨U, n', m', hU, he⟩ := hcut
    ((((⟨neck, qK, hKi, hKo, hKt⟩ : SpinLinkedBordism ExtendedSpinSurface.empty ⟨sphereEnds, σ₁⟩).sum
      (⟨_, q₂, h2i, h2o, h2t⟩ : SpinLinkedBordism Z ⟨Z.toExtendedSurface, σ₂⟩)).postcomp
        (T' := ⟨sphereEnds.sum Z.toExtendedSurface, σ⟩)
        ⟨Diffeomorph.refl (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) _ ∞, gp, gl, gs⟩).comp
          ⟨LN, qN, hNi, hNo, hNt⟩)
    (by
      refine (Canon.LinkedBordism.support_comp _ _).trans ?_
      refine (congrArg₂ (· ∪ ·) ((congrArg (image _) hs).trans (image_empty _))
        ((congrArg (image _) hn).trans (image_empty _))).trans (union_self _))
    f hf hfin hfout hfreg hfconn
  exact ⟨U, hU, (λ_ Z).inv ≫ homMk n', homMk m', by
    rw [hcompose, ← homMk_eq_iff.2 he, Category.assoc, homMk_comp_homMk]⟩

/-- **The disjoint union of two connected spin surfaces is decomposed into connected ones**, when
two balls are, under all closings, combinations of necks and spin linked bordisms are cut at
connected levels. -/
theorem isDecomposed_pair
    (hcut : ∀ {S T : ExtendedSpinSurface} (X : SpinLinkedBordism S T), X.link.support = ∅ →
      ∀ f : X.bordism.carrier → ℝ, ContMDiff (collarModel 2) (modelWithCornersSelf ℝ ℝ) ∞ f →
      (∀ x, f (X.bordism.inCollar (x, 0)) < 0) → (∀ z, 0 < f (X.bordism.outCollar (z, 0))) →
      (∀ x, f x = 0 → differential (collarModel 2) (modelWithCornersSelf ℝ ℝ) f x ≠ 0) →
      IsConnected (f ⁻¹' {0}) →
        ∃ (U : ExtendedSpinSurface) (n : SpinLinkedBordism S U) (m : SpinLinkedBordism U T),
          ConnectedSpace U.toExtendedSurface.surface.carrier ∧ (n.comp m).IsEquivalent X)
    (hsphere : ∀ (σ : _root_.Manifold.RigidSpinStructure sphereEnds.surface.orientation)
      (B : SpinLinkedBordism ExtendedSpinSurface.empty ⟨sphereEnds, σ⟩), B.toLinkedBordism = balls →
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
          (N : ι → SpinLinkedBordism ExtendedSpinSurface.empty ⟨sphereEnds, σ⟩),
          (∀ i, (N i).toLinkedBordism = neck) ∧
            vector τ (homMk B) = ∑ i, c i • vector τ (homMk (N i)))
    (P Q : ExtendedSpinSurface) (hP : ConnectedSpace P.toExtendedSurface.surface.carrier)
    (hQ : ConnectedSpace Q.toExtendedSurface.surface.carrier) :
    IsDecomposed τ (fun T => ConnectedSpace T.toExtendedSurface.surface.carrier) (P ⊗ Q) := by
  obtain ⟨p⟩ := hP.toNonempty
  obtain ⟨q⟩ := hQ.toNonempty
  obtain ⟨σ, B, R, hB, hR, hneck⟩ := exists_balls_comp hcut (P ⊗ Q) (a := Sum.inl p)
    (b := Sum.inr q) Sum.inl_ne_inr <| by
      rintro (z | z)
      · exact Or.inl ((isPreconnected_range _root_.continuous_inl).subset_connectedComponent
          (mem_range_self z) (mem_range_self p))
      · exact Or.inr ((isPreconnected_range _root_.continuous_inr).subset_connectedComponent
          (mem_range_self z) (mem_range_self q))
  obtain ⟨ι, _, c, N, hN, hv⟩ := hsphere σ B hB
  exact isDecomposed_of_vector_eq_sum R hR c (fun i => homMk (N i)) hv fun i => hneck _ (hN i)

end BordismB.ExtendedSpinSurface

end
