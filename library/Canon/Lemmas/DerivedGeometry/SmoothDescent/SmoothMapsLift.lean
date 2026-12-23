import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SmoothDescent.EquivalentPointsDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Equivalences lift to the affines smooth over a prestack with smooth maps

Smoothness of a map of algebras is unchanged along an invertible transformation, and so is that of
a point.  So the points equivalent to those of the affines smooth over a prestack, with smooth
maps between them, are connected to them inside these affines.

## Main results

* `DerivedGeometry.animatedAlgebras.isSmooth_app_iff_of_transformation`
* `DerivedGeometry.Prestack.exists_equivalentPoints_lift_smoothAffinesSmoothMaps`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An invertible transformation carries a map to one that is smooth exactly when it is. -/
theorem animatedAlgebras.isSmooth_app_iff_of_transformation {A : SSet.{u + 1}}
    (F : A ⊗ Δ[1] ⟶ animatedAlgebras k) (hF : IsInvertibleTransformation F) (p : A _⦋1⦌) :
    animatedAlgebras.IsSmooth ((ι₀ ≫ F).app _ p) ↔
      animatedAlgebras.IsSmooth ((ι₁ ≫ F).app _ p) := by
  have := animatedAlgebras.quasicategory k
  let q := SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
  let e := SSet.Edge.mk' p
  have sq := LocalizationExistence.homMk_square F e q
  let p₀ := (LocalizationExistence.pairEdge e
    (SSet.Edge.id ((Δ[1] : SSet.{u + 1}).δ 1 (SSet.yonedaEquiv (𝟙 _))))).map F
  let p₁ := (LocalizationExistence.pairEdge e
    (SSet.Edge.id ((Δ[1] : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv (𝟙 _))))).map F
  have h₀ : ((ι₀ ≫ F).app _ p) = p₀.edge :=
    congrArg (F.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
      ext (i : Fin 2); fin_cases i <;> rfl)))
  have h₁ : ((ι₁ ≫ F).app _ p) = p₁.edge :=
    congrArg (F.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
      ext (i : Fin 2); fin_cases i <;> rfl)))
  have hinv : ∀ a : A _⦋0⦌, InfinityCat.IsInvertibleEdge
      ((LocalizationExistence.pairEdge (SSet.Edge.id a) q).map F) := fun a =>
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) (by
      exact congrArg (F.app _) (Prod.ext
        (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => A.map θ.op a) (Subsingleton.elim _ _)) rfl)) (hF a)
  obtain ⟨I⟩ := (hinv (A.δ 1 p)).nonempty_invStruct
  obtain ⟨J⟩ := (hinv (A.δ 0 p)).nonempty_invStruct
  have hI : InfinityCat.IsInvertibleEdge I.inv := ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hJ : InfinityCat.IsInvertibleEdge J.inv := ⟨_, _, ⟨J.invHomId⟩, ⟨J.homInvId⟩⟩
  have hI₁ := (SSet.Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
    (SSet.Truncated.HomotopyCategory.homMk_id _)
  have hJ₁ := (SSet.Truncated.HomotopyCategory.homMk_comp_homMk J.homInvId.toTruncated).trans
    (SSet.Truncated.HomotopyCategory.homMk_id _)
  rw [h₀, h₁]
  constructor
  · refine animatedAlgebras.IsSmooth.of_homMk_eq (e := p₀) (e' := p₁) hI (hinv (A.δ 0 p)) ?_
    rw [sq, reassoc_of% hI₁]
  · refine animatedAlgebras.IsSmooth.of_homMk_eq (e := p₁) (e' := p₀) (hinv (A.δ 1 p)) hJ ?_
    rw [← reassoc_of% sq, hJ₁, Category.comp_id]

/-- **Equivalences lift to the affines smooth over a prestack with smooth maps.** -/
theorem Prestack.exists_equivalentPoints_lift_smoothAffinesSmoothMaps (Y : Prestack k) :
    ∃ G : (equivalentPoints (smoothAffinesSmoothMaps Y).ι : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (smoothAffinesSmoothMaps Y).unop,
      ι₀ ≫ G = (equivalentPoints (smoothAffinesSmoothMaps Y).ι).ι ≫ fst _ _ ∧
      G ≫ (smoothAffinesSmoothMaps Y).ι =
        equivalentPointsArrows (smoothAffinesSmoothMaps Y).ι := by
  have := animatedAlgebras.quasicategory k
  have hY : SSet.leftFibrations Y.proj := Y.2
  have := hY.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let W := (smoothAffinesSmoothMaps Y).unop
  obtain ⟨H, hH⟩ : ∃ H, H = equivalentPointsArrows W.ι := ⟨_, rfl⟩
  have hHi : IsInvertibleTransformation H :=
    hH ▸ invertibleArrows.isInvertibleTransformation_cylinder _
  have h₀ : ι₀ ≫ H = (equivalentPoints W.ι).ι ≫ fst _ _ ≫ W.ι :=
    hH ▸ ι₀_equivalentPointsArrows W.ι
  have hproj : ∀ {B : SSet.{u + 1}} (f : B ⊗ Δ[1] ⟶ Y.points), IsInvertibleTransformation f →
      IsInvertibleTransformation (f ≫ Y.proj) := fun f hf b =>
    (InfinityCat.isInvertibleEdge_iff_edge _).2 (LocalizationExistence.isInvertibleEdge_app Y.proj
      ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hf b)))
  have hvert : ∀ y, IsSmoothPoint Y (H.app _ y) := fun y => by
    have hle := invertibleArrows.range_le_fullSubcomplex_of_isInvertibleTransformation hHi
      {z | IsSmoothPoint Y z} (fun e he hx => IsSmoothPoint.of_isInvertibleEdge hx e he)
      fun t => by
        rw [h₀]
        have h := (((equivalentPoints W.ι).ι ≫ fst _ _).app _ t).2 (SimplexCategory.σ 0)
        have h' := h.1
        rwa [show Y.points.δ 1 (Y.points.map (SimplexCategory.σ 0).op _) = _ from
          SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _] at h'
    exact (vertex_mem_fullSubcomplex_iff _).1 (hle _ ⟨y, rfl⟩)
  have hedge : ∀ w, animatedAlgebras.IsSmooth (Y.proj.app _ (H.app (op ⦋1⦌) w)) := fun w => by
    have h := animatedAlgebras.isSmooth_app_iff_of_transformation
      (invertibleArrows.endSquare H ≫ Y.proj)
      (hproj _ (invertibleArrows.isInvertibleTransformation_endSquare hHi)) w
    rw [reassoc_of% (invertibleArrows.ι₀_endSquare H),
      reassoc_of% (invertibleArrows.ι₁_endSquare H)] at h
    refine h.2 ((animatedAlgebras.isSmooth_app_iff_of_transformation (H ≫ Y.proj) (hproj _ hHi)
      ((fst _ Δ[1]).app _ w)).1 ?_)
    rw [reassoc_of% h₀]
    have h' := ((((equivalentPoints W.ι).ι ≫ fst _ _).app _ ((fst _ Δ[1]).app _ w)).2 (𝟙 _)).2.2
    rwa [op_id, Functor.map_id_apply] at h'
  have hle : Subcomplex.range H ≤ W := by
    rintro d _ ⟨w, rfl⟩ e
    rw [← NatTrans.naturality_apply]
    refine ⟨?_, ?_, hedge _⟩
    · rw [← SSet.δ_naturality_apply]
      exact hvert _
    · rw [← SSet.δ_naturality_apply]
      exact hvert _
  subst hH
  exact ⟨Subcomplex.lift _ hle, (cancel_mono W.ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, h₀, Category.assoc]),
    Subcomplex.lift_ι _ _⟩

end DerivedGeometry

end
