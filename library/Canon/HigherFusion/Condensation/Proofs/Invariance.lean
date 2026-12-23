import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherFusion.Condensation.Proofs.Existence.Monad

/-!
# Invariance of condensation completeness

Condensation completeness of a complete n-fold Segal space is invariant under levelwise weak
homotopy equivalences, equivalently under Dwyer–Kan equivalences of complete n-fold Segal spaces,
and whether an n-category of morphisms is condensation complete depends only on the path
components of its two objects.

## Main results

* `HigherFusion.Condensation.isCondensationComplete_iff_of_levelwise`
* `HigherFusion.Condensation.isCondensationComplete_iff_of_isDwyerKanEquivalence`
* `HigherFusion.Condensation.isCondensationComplete_homSpace_iff_of_π₀`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- Splitting of every monad is invariant under levelwise weak homotopy equivalences. -/
theorem forall_splits_iff_of_levelwise {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (w : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hw : ∀ K, IsWeakEquivalence (w.app K)) {R : NUpleSimplicialSpace.{u} n}
    (i : condensationPresentation.{u} n ⟶ R) :
    (∀ φ : (coherentNat (modelMonad i) X) _⦋0⦌, SplitsIn i φ) ↔
      ∀ φ : (coherentNat (modelMonad i) Y) _⦋0⦌, SplitsIn i φ := by
  have hM := (Bridge.isWeakEquivalence_postcomp (modelMonad i) hw kX
      kY).bijective_mapπ₀
  have hR := (Bridge.isWeakEquivalence_postcomp R hw kX kY).bijective_mapπ₀
  refine ⟨fun h φ => ?_, fun h φ => ?_⟩
  · obtain ⟨c, hc⟩ := hM.2 (SSet.π₀.mk φ)
    obtain ⟨φ₀, rfl⟩ := c.mk_surjective
    rw [SSet.mapπ₀_mk] at hc
    exact SplitsIn.congr hc (SplitsIn.postcomp w (h φ₀))
  · obtain ⟨ψ, hψ⟩ := h ((coherentNat.postcomp _ w).app (op ⦋0⦌) φ)
    obtain ⟨c, hc⟩ := hR.2 (SSet.π₀.mk ψ)
    obtain ⟨ψ₀, rfl⟩ := c.mk_surjective
    refine ⟨ψ₀, hM.1 ?_⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hψ, ← SSet.mapπ₀_mk (f := coherentNat.precomp _ Y), ← hc,
      SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) ψ₀))
      (coherentNat.precomp_postcomp (modelMonadι i) w).symm

/-- If condensation completeness is invariant under levelwise weak homotopy equivalences one
level down, then condensation completeness of an n-category of morphisms depends only on the path
components of the two objects. -/
theorem isCondensationComplete_homSpace_iff_of_π₀_of {n : ℕ}
    (H : ∀ {A B : NUpleSimplicialSpace.{u} n} (v : A ⟶ B), IsCompleteNFoldSegal A →
      IsCompleteNFoldSegal B → (∀ K, IsWeakEquivalence (v.app K)) →
      (IsCondensationComplete A ↔ IsCondensationComplete B))
    {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X) {x x' y y' : X.Obj}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    IsCondensationComplete (X.homSpace x y) ↔ IsCondensationComplete (X.homSpace x' y') := by
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  obtain ⟨P, -, -, e, -, -, kP, -, he, -, hpath⟩ := exists_pathMap (𝟙 X) kX kX
  obtain ⟨γ, rfl, rfl⟩ := hpath x x' hx
  obtain ⟨δ, rfl, rfl⟩ := hpath y y' hy
  have hP : IsCompleteNFoldSegal P :=
    (isCompleteNFoldSegal_iff_of_levelwise (e 0) kP kX (he 0)).2 hX
  have key : ∀ v : Fin 2, IsCondensationComplete (P.homSpace γ δ) ↔
      IsCondensationComplete (X.homSpace (objMap (e v) γ) (objMap (e v) δ)) := fun v =>
    H (homSpaceMapOfEq (e v) (x := γ) (y := δ) rfl rfl) (isCompleteNFoldSegal_homSpace hP γ δ)
      (isCompleteNFoldSegal_homSpace hX _ _)
      (fun K => isWeakEquivalence_homSpaceMapOfEq_app (e v) rfl rfl kP kX (he v) K)
  exact (key 0).symm.trans (key 1)

/-- If condensation completeness is invariant under levelwise weak homotopy equivalences one
level down, then so is local condensation completeness. -/
theorem isLocallyCondensationComplete_iff_of_levelwise_of {n : ℕ}
    (H : ∀ {A B : NUpleSimplicialSpace.{u} n} (v : A ⟶ B), IsCompleteNFoldSegal A →
      IsCompleteNFoldSegal B → (∀ K, IsWeakEquivalence (v.app K)) →
      (IsCondensationComplete A ↔ IsCondensationComplete B))
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} (w : X ⟶ Y) (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (hw : ∀ K, IsWeakEquivalence (w.app K)) :
    IsLocallyCondensationComplete X ↔ IsLocallyCondensationComplete Y := by
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  have kY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hY.2.1 K.unop
  have key : ∀ x x' : X.Obj, IsCondensationComplete (X.homSpace x x') ↔
      IsCondensationComplete (Y.homSpace (objMap w x) (objMap w x')) := fun x x' =>
    H (homSpaceMapOfEq w (x := x) (y := x') rfl rfl)
      (isCompleteNFoldSegal_homSpace hX _ _) (isCompleteNFoldSegal_homSpace hY _ _)
      (fun K => isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl kX kY hw K)
  refine ⟨fun h y y' => ?_, fun h x x' => (key x x').2 (h _ _)⟩
  obtain ⟨a, ha⟩ := (hw (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨b, hb⟩ := (hw (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk y')
  obtain ⟨x, rfl⟩ := a.mk_surjective
  obtain ⟨x', rfl⟩ := b.mk_surjective
  rw [SSet.mapπ₀_mk] at ha hb
  exact (isCondensationComplete_homSpace_iff_of_π₀_of H hY ha hb).1 ((key x x').1 (h x x'))

/-- **Condensation completeness is invariant under levelwise weak homotopy equivalences.** -/
theorem isCondensationComplete_iff_of_levelwise : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    (w : X ⟶ Y), IsCompleteNFoldSegal X → IsCompleteNFoldSegal Y →
    (∀ K, IsWeakEquivalence (w.app K)) →
    (IsCondensationComplete X ↔ IsCondensationComplete Y)
  | 0, _, _, _, _, _, _ => ⟨fun _ => trivial, fun _ => trivial⟩
  | n + 1, X, Y, w, hX, hY, hw => by
    have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
    have kY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hY.2.1 K.unop
    have hloc : IsLocallyCondensationComplete X ↔ IsLocallyCondensationComplete Y :=
      isLocallyCondensationComplete_iff_of_levelwise_of
        (fun v hA hB hv => isCondensationComplete_iff_of_levelwise v hA hB hv) w hX hY hw
    exact ⟨fun h => ⟨hloc.1 h.1,
        (forall_splits_iff_of_levelwise w kX kY hw (condensationShapeUnit (n + 1))).1 h.2⟩,
      fun h => ⟨hloc.2 h.1,
        (forall_splits_iff_of_levelwise w kX kY hw (condensationShapeUnit (n + 1))).2 h.2⟩⟩

/-- Local condensation completeness is invariant under levelwise weak homotopy equivalences. -/
theorem isLocallyCondensationComplete_iff_of_levelwise {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} (w : X ⟶ Y) (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (hw : ∀ K, IsWeakEquivalence (w.app K)) :
    IsLocallyCondensationComplete X ↔ IsLocallyCondensationComplete Y :=
  isLocallyCondensationComplete_iff_of_levelwise_of
    (fun v hA hB hv => isCondensationComplete_iff_of_levelwise v hA hB hv) w hX hY hw

/-- Condensation completeness of an n-category of morphisms depends only on the path components
of the two objects. -/
theorem isCondensationComplete_homSpace_iff_of_π₀ {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x x' y y' : X.Obj}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    IsCondensationComplete (X.homSpace x y) ↔ IsCondensationComplete (X.homSpace x' y') :=
  isCondensationComplete_homSpace_iff_of_π₀_of
    (fun v hA hB hv => isCondensationComplete_iff_of_levelwise v hA hB hv) hX hx hy

/-- Condensation completeness is invariant under Dwyer–Kan equivalences of complete n-fold Segal
spaces. -/
theorem isCondensationComplete_iff_of_isDwyerKanEquivalence {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} (hf : IsDwyerKanEquivalence f)
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) :
    IsCondensationComplete X ↔ IsCondensationComplete Y :=
  isCondensationComplete_iff_of_levelwise f hX hY
    (hf.isWeakEquivalence_app_of_isCompleteNFoldSegal hX hY)

end HigherFusion.Condensation
