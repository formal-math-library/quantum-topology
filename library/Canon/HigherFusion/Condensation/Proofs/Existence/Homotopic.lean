import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.Condensation.Envelope
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# Full faithfulness up to homotopy

Full faithfulness of a functor into an injectively fibrant complete n-fold Segal space depends
only on its class in the space of functors, and it passes from a composite with a Dwyer–Kan
equivalence to the second factor.

## Main results

* `HigherFusion.Condensation.exists_pathLift_of_π₀_eq`
* `HigherFusion.Condensation.isFullyFaithful_iff_of_π₀_eq`
* `HigherFusion.Condensation.isFullyFaithful_of_comp`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- Strict maps in one class into an injectively fibrant diagram are the two ends of a map into
its paths. -/
theorem exists_pathLift_of_π₀_eq {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    (hY : Canon.IsInjectivelyFibrant Y) {f f' : X ⟶ Y}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans f) = SSet.π₀.mk (coherentNat.ofNatTrans f')) :
    ∃ (P : NUpleSimplicialSpace.{u} n) (H : X ⟶ P) (e : Fin 2 → (P ⟶ Y)),
      (∀ K, SSet.KanComplex (P.obj K)) ∧ (∀ i K, IsWeakEquivalence ((e i).app K)) ∧
        H ≫ e 0 = f ∧ H ≫ e 1 = f' := by
  have h' : SSet.π₀.mk (Canon.mapSpace.ofHom f) = SSet.π₀.mk (Canon.mapSpace.ofHom f') :=
    (isWeakEquivalence_ofMapSpace X hY).bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom]
      exact h)
  obtain ⟨G, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hY h'
  let e : Fin 2 → (Y ⋙ ihom (Δ[1] : SSet.{u}) ⟶ Y) := fun i =>
    { app := fun K => pathSpace.ev (Y.obj K) i
      naturality := fun _ _ φ => pathSpace.map_ev (Y.map φ) i }
  let H : X ⟶ Y ⋙ ihom (Δ[1] : SSet.{u}) :=
    { app := fun K => MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (X.obj K)).hom ≫ G.app K)
      naturality := fun K K' φ => by
        change X.map φ ≫ MonoidalClosed.curry _ =
          MonoidalClosed.curry _ ≫ (ihom (Δ[1] : SSet.{u})).map (Y.map φ)
        rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right,
          BraidedCategory.braiding_naturality_right_assoc, Category.assoc, ← G.naturality φ]
        rfl }
  have hends : ∀ (i : Fin 2) (g : X ⟶ Y),
      (∀ K, pathSpace.incl (X.obj K) i ≫ (β_ (Δ[1] : SSet.{u}) (X.obj K)).hom ≫ G.app K =
        g.app K) → H ≫ e i = g := fun i g hg => NatTrans.ext (funext fun K => by
    change MonoidalClosed.curry _ ≫ pathSpace.ev (Y.obj K) i = _
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    exact hg K)
  refine ⟨_, H, e, fun K => ?_, fun i K => isWeakEquivalence_pathSpace_ev _ i, hends 0 f fun K =>
      ?_,
    hends 1 f' fun K => ?_⟩
  · have := hY.kanComplex_obj K
    exact kanComplex_pathSpace _
  · refine Eq.trans ?_ (h₀ K)
    rw [← Category.assoc]
    refine congrArg (· ≫ G.app K) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [pathSpace.incl, SSet.ι₀]
  · refine Eq.trans ?_ (h₁ K)
    rw [← Category.assoc]
    refine congrArg (· ≫ G.app K) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [pathSpace.incl, SSet.ι₁]

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- Composition with a levelwise weak equivalence does not change full faithfulness. -/
theorem isFullyFaithful_comp_iff {Z : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (w : Y ⟶ Z)
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z)
    (hw : ∀ K, IsWeakEquivalence (w.app K)) :
    IsFullyFaithful f ↔ IsFullyFaithful (f ≫ w) := by
  refine forall_congr' fun x => forall_congr' fun x' => ?_
  refine isDwyerKanEquivalence_iff_of_levelwise (a := 𝟙 _)
    (b := homSpaceMapOfEq w (x := objMap f x) (y := objMap f x') (x' := objMap (f ≫ w) x)
      (y' := objMap (f ≫ w) x') rfl rfl) ?_
    (hX.homSpace _ _) (hY.homSpace _ _) (hX.homSpace _ _) (hZ.homSpace _ _)
    (fun _ => isWeakEquivalence_id _)
    (fun K => isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl hY.kanComplex_level
      hZ.kanComplex_level hw K)
    (kanComplex_homSpace_obj hX.kanComplex_level _ _)
    (kanComplex_homSpace_obj hY.kanComplex_level _ _)
    (kanComplex_homSpace_obj hX.kanComplex_level _ _)
    (kanComplex_homSpace_obj hZ.kanComplex_level _ _)
  rw [Category.id_comp, ← homSpaceMapOfEq_rfl, ← homSpaceMapOfEq_rfl]
  exact (homSpaceMapOfEq_comp f w rfl rfl rfl rfl rfl rfl).symm

/-- **Full faithfulness is invariant under homotopy.** -/
theorem isFullyFaithful_iff_of_π₀_eq (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (hY' : Canon.IsInjectivelyFibrant Y) {f f' : X ⟶ Y}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans f) = SSet.π₀.mk (coherentNat.ofNatTrans f')) :
    IsFullyFaithful f ↔ IsFullyFaithful f' := by
  obtain ⟨P, H, e, kP, he, rfl, rfl⟩ := exists_pathLift_of_π₀_eq hY' h
  have hP : IsNFoldSegal P :=
    (isNFoldSegal_iff_of_levelwise (e 0) kP hY.kanComplex_level (he 0)).2 hY
  exact (isFullyFaithful_comp_iff H (e 0) hX hP hY (he 0)).symm.trans
    (isFullyFaithful_comp_iff H (e 1) hX hP hY (he 1))

/-- If a composite with a Dwyer–Kan equivalence is fully faithful, so is the second factor. -/
theorem isFullyFaithful_of_comp {N : NUpleSimplicialSpace.{u} (n + 1)} (σ : N ⟶ X) (g : X ⟶ Y)
    (hσ : IsDwyerKanEquivalence σ) (hN : IsNFoldSegal N) (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (h : IsFullyFaithful (σ ≫ g)) : IsFullyFaithful g := by
  intro y₀ y₁
  obtain ⟨x₀, hx₀⟩ := hσ.1 y₀
  obtain ⟨x₁, hx₁⟩ := hσ.1 y₁
  have e := h x₀ x₁
  rw [homSpaceMap_comp] at e
  exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ (@isDwyerKanEquivalence_iff_of_levelwise n)
    g hX.1 hY.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hx₀)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hx₁)).1
      (IsDwyerKanEquivalence.of_comp_left_of_isCompleteNFoldSegal (hσ.2 x₀ x₁) e
        (hN.homSpace _ _) (isCompleteNFoldSegal_homSpace hX _ _)
        (isCompleteNFoldSegal_homSpace hY _ _))

end HigherFusion.Condensation
