import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Skeleton
import Canon.AlgebraicTopology.Spectrum.Symmetric.Skeleton
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

universe v u

open CategoryTheory Limits Simplicial ZeroObject

namespace SSet.SymmetricSpectrum

theorem barSphere_X_zero_subsingleton (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((barSphere.{u}.X 0).obj k) := by
  refine ⟨?_⟩
  rintro ⟨x, hx | rfl⟩ ⟨y, hy | rfl⟩
  · exact (hx rfl).elim
  · exact (hx rfl).elim
  · exact (hy rfl).elim
  · rfl

theorem barSphereι_surjective (n : ℕ) (hn : n ≠ 0) (k : SimplexCategoryᵒᵖ)
    (x : (sphereSpectrum.{u}.X n).obj k) : ∃ y, (Hom.app barSphereι n).app k y = x :=
  ⟨Subtype.mk x (Or.inl hn), rfl⟩

theorem truncatedSphere_one : truncatedSphere.{u} 1 = barSphere.{u} := by
  unfold truncatedSphere barSphere
  congr 1
  funext n
  exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem truncatedSphere_zero_surjective (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (sphereSpectrum.{u}.X n).obj k) :
    ∃ y, (Hom.app (sphereTruncationι _ _ : truncatedSphere.{u} 0 ⟶ sphereSpectrum) n).app k y = x :=
  ⟨Subtype.mk x (Or.inl (Nat.zero_le n)), rfl⟩

theorem truncatedSphere_X_subsingleton {k n : ℕ} (h : n < k) (j : SimplexCategoryᵒᵖ) :
    Subsingleton (((truncatedSphere.{u} k).X n).obj j) := by
  refine ⟨?_⟩
  rintro ⟨x, hx | rfl⟩ ⟨y, hy | rfl⟩
  · exact absurd (show k ≤ n from hx) (by omega)
  · exact absurd (show k ≤ n from hx) (by omega)
  · exact absurd (show k ≤ n from hy) (by omega)
  · rfl

end SSet.SymmetricSpectrum

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

theorem barLatching_generator_zero {X : SymmetricSpectrum C}
    (P : SmashProduct X SSet.SymmetricSpectrum.barSphere) (p : ℕ) (j : SimplexCategoryᵒᵖ)
    (a : (SSet.SymmetricSpectrum.barSphere.X 0).obj j) :
    levelHom (C := C) ((P.ι.b p 0 p rfl).app j a) = (toLevel C j).map (0 : X.X p ⟶ P.pt.X p) := by
  obtain ⟨x, hx | rfl⟩ := a
  · exact (hx rfl).elim
  · exact congrArg (fun φ => φ.app j PUnit.unit) (P.ι.base p 0 p rfl)

variable [PointedSimplicialCategory C]

theorem barLatchingMap_generator {X : SymmetricSpectrum C}
    (P : SmashProduct X SSet.SymmetricSpectrum.barSphere) (p q : ℕ) (hq : q ≠ 0)
    (j : SimplexCategoryᵒᵖ) (v : SSet.OpenCube.{v} q j) :
    levelHom (C := C) ((P.ι.b p q (p + q) rfl).app j ⟨some v, Or.inl hq⟩) ≫
        (toLevel C j).map (barLatchingMap P (p + q)).hom =
      iterStructureMap X.σ p j q v.1 :=
  (P.universal X ((Bimorphism.unit X).precompRight
    SSet.SymmetricSpectrum.barSphereι)).exists.choose_spec p q (p + q) rfl j ⟨some v, Or.inl hq⟩

theorem barLatchingMap_one_generator {X : SymmetricSpectrum C}
    (P : SmashProduct X SSet.SymmetricSpectrum.barSphere) (j : SimplexCategoryᵒᵖ)
    (v : SSet.OpenCube.{v} 1 j) :
    levelHom (C := C) ((P.ι.b 0 1 1 rfl).app j ⟨some v, Or.inl one_ne_zero⟩) ≫
        (toLevel C j).map (barLatchingMap P 1).hom =
      levelHom (C := C) ((X.σ 0).app j (v.1 0)) :=
  (barLatchingMap_generator P 0 1 one_ne_zero j v).trans
    (Category.id_comp (obj := EnrichedLevel C j) _)

variable [HasPushouts (SymmetricSpectrum C)] [∀ k, (ev C k).IsRightAdjoint]

theorem isZero_latchingObject_zero (X : SymmetricSpectrum C) : IsZero (latchingObject X 0).V :=
  isZero_zero C

theorem latchingMap_zero_hom (X : SymmetricSpectrum C) : (latchingMap X 0).hom = 0 :=
  rfl

theorem isPushout_skeleton (X : SymmetricSpectrum C) (k : ℕ) :
    IsPushout ((semifree C k).map (latchingMap X k))
      ((Adjunction.ofIsRightAdjoint (ev C k)).counit.app (skeletonAux X k).1)
      (pushout.inl _ _) (skeletonMap X k) :=
  IsPushout.of_hasPushout _ _

theorem relativeSkeleton_fromTrivial (Y : SymmetricSpectrum C) (m : ℕ) :
    relativeSkeleton (fromTrivial Y) m = skeleton Y m :=
  rfl

omit [PointedSimplicialCategory C] in
theorem relativeLatchingMap_zero_hom {A X : SymmetricSpectrum C} (f : A ⟶ X) :
    (relativeLatchingMap f 0).hom = Hom.app f 0 :=
  rfl

omit [PointedSimplicialCategory C] in
theorem isIso_relativeSkeletonι_id (Y : SymmetricSpectrum C) (m : ℕ) :
    IsIso (relativeSkeletonι (𝟙 Y) m) := by
  have key : ∀ m, IsIso (relativeSkeletonAux (𝟙 Y) m).2 := by
    intro m
    induction m with
    | zero => exact inferInstanceAs (IsIso (𝟙 Y))
    | succ m ih =>
      have : IsIso (pushout.inr ((semifree C m).map ((ev C m).map (relativeSkeletonAux (𝟙 Y) m).2))
          ((Adjunction.ofIsRightAdjoint (ev C m)).counit.app (relativeSkeletonAux (𝟙 Y) m).1)) :=
        pushout_inr_iso_of_left_iso _ _
      exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ this ih (pushout.inr_desc _ _ _)
  exact key (m + 1)

theorem skeletonMap_comp_skeletonι (X : SymmetricSpectrum C) (k : ℕ) :
    skeletonMap X k ≫ skeletonι X k = (skeletonAux X k).2 :=
  pushout.inr_desc _ _ _

omit [HasPushouts (SymmetricSpectrum C)] [∀ k, (ev C k).IsRightAdjoint] in
theorem fromTrivial_trivial : fromTrivial (trivial C) = 𝟙 (trivial C) := by
  have key : ∀ f g : Hom (trivial C) (trivial C), f = g := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩
    congr
    funext n
    exact (isZero_zero C).eq_of_src _ _
  exact key _ _

theorem isIso_skeletonι_trivial (k : ℕ) : IsIso (skeletonι (trivial C) k) := by
  change IsIso (relativeSkeletonι (fromTrivial (trivial C)) k)
  rw [fromTrivial_trivial]
  exact isIso_relativeSkeletonι_id _ _

end CategoryTheory.SimplicialCategory.SymmetricSpectrum
