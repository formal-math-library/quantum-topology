import Canon.Bridge.Proofs.HigherCat.Completion.FullyFaithful
import Canon.Bridge.Proofs.HigherCat.Completion.Stages

/-!
# Dwyer–Kan equivalences of complete spaces are levelwise weak equivalences

Between injectively fibrant complete n-fold Segal spaces, a map that meets every component of
objects and is a levelwise weak equivalence on spaces of morphisms is a levelwise weak equivalence:
each line of the first direction is a complete Segal space at every index, and the map is fully
faithful on it, every object being in the component of a degenerate one. By induction on the
number of directions, surjective Dwyer–Kan equivalences of such spaces are levelwise weak
equivalences.

## Main results

* `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_of_mapHom`
* `HigherCat.IsSurjDwyerKan.isLevelwiseWeakEquivalence`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ}

/-- The spaces of morphisms of an injectively fibrant complete n-fold Segal space are complete
n-fold Segal spaces. -/
theorem IsCompleteNFoldSegalSpace.hom {X : MultiSimplicialSpace.{u} (n + 1)}
    (hC : X.IsCompleteNFoldSegalSpace) (hX : IsInjectivelyFibrant X) (x y : X.Object) :
    (Hom x y).IsCompleteNFoldSegalSpace where
  toIsNFoldSegalSpace := hC.toIsNFoldSegalSpace.hom hX x y
  isComplete _ _ _ := isCompleteSegalSpace_direction_hom hX
    (hC.isCompleteSegalSpace_direction hX _ _) (hC.isCompleteSegalSpace_direction hX _ _) x y

variable {X Y : MultiSimplicialSpace.{u} (n + 1)}

/-- A map that is a weak equivalence on a space of morphisms is fully faithful on the two degenerate
objects along the first direction. -/
theorem isWeakEquivalence_edgesBetweenMap_of_mapHom (u : X ⟶ Y) (c c' : X.Object)
    (k : MultiSimplex n) (h : IsWeakEquivalence ((mapHom u c c').app (op k))) :
    IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor 0 ((MultiSimplex.cons n).obj (⦋0⦌, k))).op u :
        X.direction 0 ((MultiSimplex.cons n).obj (⦋0⦌, k)) ⟶
          Y.direction 0 ((MultiSimplex.cons n).obj (⦋0⦌, k)))
      (degenerate c ((directionFunctor 0 ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj ⦋0⦌))
      (degenerate c' ((directionFunctor 0 ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj ⦋0⦌))) := by
  let p := (MultiSimplex.cons n).obj (⦋0⦌, k)
  let ψ : X.slice.flip.obj (op k) ⟶ Y.slice.flip.obj (op k) :=
    { app := fun a ↦ (sliceMap u a).app (op k)
      naturality := fun a b g ↦ u.naturality _ }
  let eX : X.slice.flip.obj (op k) ≅ X.direction 0 p := (directionFirstIso X).app (op p)
  let eY : Y.slice.flip.obj (op k) ≅ Y.direction 0 p := (directionFirstIso Y).app (op p)
  have hpt : ∀ {Z : MultiSimplicialSpace.{u} (n + 1)} (d : Z.Object),
      ((((directionFirstIso Z).app (op p)).inv.app _).app _
        (degenerate d ((directionFunctor 0 p).obj ⦋0⦌)) :) = objectSimplex d k :=
    fun d ↦ map_degenerate_self d _
  have e : (mapHom u c c').app (op k) ≫ homEdges (c.map u) (c'.map u) (op k) =
      homEdges c c' (op k) ≫ edgesBetweenMapTo ψ (x := objectSimplex c k)
        (y := objectSimplex c' k) (x' := objectSimplex (c.map u) k)
        (y' := objectSimplex (c'.map u) k) (map_degenerate u c _) (map_degenerate u c' _) :=
    (cancel_mono (edgesBetween _ _).ι).1 rfl
  have hψ : IsWeakEquivalence (edgesBetweenMapTo ψ (x := objectSimplex c k)
      (y := objectSimplex c' k) (x' := objectSimplex (c.map u) k)
      (y' := objectSimplex (c'.map u) k) (map_degenerate u c _) (map_degenerate u c' _)) := by
    refine (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso (homEdges c c' (op k)))).1 ?_
    rw [← e]
    exact h.comp (IsWeakEquivalence.of_isIso _)
  have hψ' : IsWeakEquivalence (edgesBetweenMap ψ (objectSimplex c k) (objectSimplex c' k)) := by
    have cast : ∀ {z w : ((Y.slice.flip.obj (op k)) _⦋0⦌) _⦋0⦌}
        (hz : ((ψ.app _).app _ (objectSimplex c k) :) = z)
        (hw : ((ψ.app _).app _ (objectSimplex c' k) :) = w),
        IsWeakEquivalence (edgesBetweenMapTo ψ hz hw) →
          IsWeakEquivalence (edgesBetweenMap ψ (objectSimplex c k) (objectSimplex c' k)) := by
      rintro _ _ rfl rfl h'
      exact h'
    exact cast _ _ hψ
  exact isWeakEquivalence_edgesBetweenMapTo_of_iso
    (f := (Functor.whiskerLeft (directionFunctor 0 p).op u : X.direction 0 p ⟶ Y.direction 0 p))
    (f' := ψ) eX.symm eY.symm
    (NatTrans.ext (funext fun a ↦ (u.naturality _).symm)) rfl rfl (hpt c) (hpt c') hψ'

/-- A map of injectively fibrant complete n-fold Segal spaces that meets every component of objects
and is a levelwise weak equivalence on spaces of morphisms is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_of_mapHom (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y) (cX : X.IsCompleteNFoldSegalSpace)
    (cY : Y.IsCompleteNFoldSegalSpace) (u : X ⟶ Y)
    (h₀ : ∀ d : Y.Object, ∃ c : X.Object, SSet.π₀.mk (c.map u) = SSet.π₀.mk d)
    (hh : ∀ c c' : X.Object, IsLevelwiseWeakEquivalence (mapHom u c c')) :
    IsLevelwiseWeakEquivalence u := by
  intro q
  let p : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (⦋0⦌, fun l ↦ q.unop l.succ)
  let v := (directionFunctor 0 p).obj ⦋0⦌
  have hv : v 0 = ⦋0⦌ := directionFunctor_obj_self _
  have deg : ∀ {Z : MultiSimplicialSpace.{u} (n + 1)}, Z.IsNFoldSegalSpace →
      IsWeakEquivalence (Z.map (MultiSimplex.toZero v).op) := fun {Z} hN ↦
    isWeakEquivalence_map_of_zero hN (i := 0) _ hv rfl fun l hl ↦ by
      obtain rfl : l = 0 := Fin.le_zero_iff.1 hl
      exact ⟨hv, @Subsingleton.elim _ (by
        rw [show MultiSimplex.zero (n + 1) 0 = ⦋0⦌ from rfl]; infer_instance) _ _⟩
  have near : ∀ {Z : MultiSimplicialSpace.{u} (n + 1)}, Z.IsNFoldSegalSpace →
      ∀ x : (Z.obj (op v)) _⦋0⦌, ∃ c : Z.Object,
        SSet.π₀.mk (degenerate c v) = SSet.π₀.mk x := fun {Z} hN x ↦ by
    obtain ⟨c, hc⟩ := (deg hN).bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨c, rfl⟩ := c.mk_surjective
    exact ⟨c, hc⟩
  have := hX.kanComplex_obj (op v)
  have := hY.kanComplex_obj (op v)
  have hff : ∀ x y, IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor 0 p).op u : X.direction 0 p ⟶ Y.direction 0 p)
      x y) := fun x y ↦ by
    obtain ⟨c, hc⟩ := near cX.toIsNFoldSegalSpace x
    obtain ⟨c', hc'⟩ := near cX.toIsNFoldSegalSpace y
    exact @isWeakEquivalence_edgesBetweenMap_of_π₀_eq (X.direction 0 p) (Y.direction 0 p)
      (isDiscretelyFibrant_direction hX 0 p) (isDiscretelyFibrant_direction hY 0 p)
      (hX.kanComplex_obj _) (hY.kanComplex_obj _) _ _ _ _ _ hc hc'
      (isWeakEquivalence_edgesBetweenMap_of_mapHom u c c' _ (hh c c' _))
  have hw := SimplicialSpace.isWeakEquivalence_app_of_fullyFaithful
    (isDiscretelyFibrant_direction hX 0 p) (isDiscretelyFibrant_direction hY 0 p)
    (cX.isCompleteSegalSpace_direction hX 0 p) (cY.isCompleteSegalSpace_direction hY 0 p)
    (Functor.whiskerLeft (directionFunctor 0 p).op u) hff (fun y ↦ by
      obtain ⟨d, hd⟩ := near cY.toIsNFoldSegalSpace y
      obtain ⟨c, hc⟩ := h₀ d
      refine ⟨degenerate c v, (congrArg SSet.π₀.mk (map_degenerate u c v)).trans ?_⟩
      refine Eq.trans ?_ hd
      exact congrArg (SSet.mapπ₀ (Y.map (MultiSimplex.toZero v).op)) hc) (op (q.unop 0))
  have hq : (directionFunctor 0 p).obj (q.unop 0) = q.unop := funext fun l ↦ by
    cases l using Fin.cases with
    | zero => exact directionFunctor_obj_self _
    | succ l => exact directionFunctor_obj_of_ne (Fin.succ_ne_zero l) _
  have hu : IsWeakEquivalence (u.app (op ((directionFunctor 0 p).obj (q.unop 0)))) := hw
  rw [hq] at hu
  exact hu

end Canon.MultiSimplicialSpace

namespace HigherCat

open Canon.MultiSimplicialSpace (mapHom)

/-- A surjective Dwyer–Kan equivalence of injectively fibrant complete n-fold Segal spaces is a
levelwise weak equivalence. -/
theorem IsSurjDwyerKan.isLevelwiseWeakEquivalence {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y} (hf : IsSurjDwyerKan f) (hX : Canon.IsInjectivelyFibrant X)
    (hY : Canon.IsInjectivelyFibrant Y)
    (cX : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace X)
    (cY : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace Y) :
    Canon.IsLevelwiseWeakEquivalence f := by
  induction n with
  | zero =>
    intro K
    rw [show K = op (zeroIndex 0) from
      congrArg op (Subsingleton.elim K.unop _)]
    exact (Bridge.isWeakEquivalence_iff _).2 hf
  | succ n ih =>
    exact Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_of_mapHom hX hY cX cY f hf.1
      fun c c' => ih ((isSurjDwyerKan_mapHom_iff hX hY f c c').2 (hf.2 c c'))
        (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom c c' hX)
        (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _ hY)
        (cX.hom hX c c') (cY.hom hY _ _)

end HigherCat
