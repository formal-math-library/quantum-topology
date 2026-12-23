import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalParts
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.HigherFusion.Condensation.Proofs.Locality.InclusionMono
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Backward
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherFusion.Condensation.CompletenessModels

/-!
# Condensation completeness tested on suspensions

Maps out of a suspension with given ends are maps into the strict morphisms between the ends, so
if coherent transformations into a space extend along the suspension of a monomorphism, those into
each of its spaces of arrows extend along the monomorphism. Hence a space into which they extend
along all iterated suspensions of inclusions of the walking condensation monad is condensation
complete.

## Main results

* `HigherFusion.Condensation.surjective_precomp_homSpace`
* `HigherFusion.Condensation.isCondensationComplete_of_surjective_precomp`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom homι)

namespace HigherFusion.Condensation

variable {n : ℕ}

section Extension

variable {A B G G' : NUpleSimplicialSpace.{u} n}

/-- Surjectivity of restriction on components is invariant under levelwise weak equivalences of
targets with Kan levels. -/
theorem surjective_precomp_iff_of_levelwise (f : A ⟶ B) (w : G ⟶ G')
    (kG : ∀ K, SSet.KanComplex (G.obj K)) (kG' : ∀ K, SSet.KanComplex (G'.obj K))
    (hw : ∀ K, IsWeakEquivalence (w.app K)) :
    Function.Surjective (SSet.mapπ₀ (coherentNat.precomp f G)) ↔
      Function.Surjective (SSet.mapπ₀ (coherentNat.precomp f G')) := by
  have hA := (Bridge.isWeakEquivalence_postcomp A hw kG kG').bijective_mapπ₀
  have hB := (Bridge.isWeakEquivalence_postcomp B hw kG kG').bijective_mapπ₀
  rw [← Function.Surjective.of_comp_iff (SSet.mapπ₀ (coherentNat.precomp f G')) hB.surjective,
    ← Function.Surjective.of_comp_iff' hA (SSet.mapπ₀ (coherentNat.precomp f G))]
  refine iff_of_eq (congrArg Function.Surjective (funext fun c => ?_))
  simp only [Function.comp_apply, ← SSet.mapπ₀_comp_apply, coherentNat.precomp_postcomp]

/-- Into an injectively fibrant space, restriction along a monomorphism is surjective on
components exactly when all maps extend. -/
theorem surjective_precomp_iff_exists_extension (f : A ⟶ B) [Mono f]
    (hG : Canon.IsInjectivelyFibrant G) :
    Function.Surjective (SSet.mapπ₀ (coherentNat.precomp f G)) ↔
      ∀ v : A ⟶ G, ∃ w : B ⟶ G, f ≫ w = v := by
  have hA := (isWeakEquivalence_ofMapSpace A hG).bijective_mapπ₀
  have hB := (isWeakEquivalence_ofMapSpace B hG).bijective_mapπ₀
  have := Canon.mapSpace.fibration_precomp f hG
  have := Canon.mapSpace.kanComplex (X := A) hG
  refine ⟨fun h v => ?_, fun h c => ?_⟩
  · obtain ⟨c, hc⟩ := h (SSet.mapπ₀ (ofMapSpace A G) (SSet.π₀.mk (Canon.mapSpace.ofHom v)))
    obtain ⟨c, rfl⟩ := hB.surjective c
    obtain ⟨y, rfl⟩ := c.mk_surjective
    rw [← SSet.mapπ₀_comp_apply, ofMapSpace_precomp, SSet.mapπ₀_comp_apply] at hc
    have hc' := (SSet.mapπ₀_mk _ _).symm.trans (hA.injective hc)
    obtain ⟨y', hy'⟩ := Bridge.exists_app_eq_of_π₀_mk_eq _ y _ hc'
    obtain ⟨w, rfl⟩ := Canon.mapSpace.ofHom_surjective y'
    rw [Canon.mapSpace.precomp_ofHom] at hy'
    exact ⟨w, Canon.mapSpace.ofHom_injective hy'⟩
  · obtain ⟨c, rfl⟩ := hA.surjective c
    obtain ⟨y, rfl⟩ := c.mk_surjective
    obtain ⟨v, rfl⟩ := Canon.mapSpace.ofHom_surjective y
    obtain ⟨w, rfl⟩ := h v
    refine ⟨SSet.mapπ₀ (ofMapSpace B G) (SSet.π₀.mk (Canon.mapSpace.ofHom w)), ?_⟩
    rw [← SSet.mapπ₀_comp_apply, ofMapSpace_precomp, SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk,
      Canon.mapSpace.precomp_ofHom]

end Extension

section Suspension

variable {X : NUpleSimplicialSpace.{u} (n + 1)} {A B : NUpleSimplicialSpace.{u} n} {a b : X.Obj}

/-- The ends of the map out of a suspension given by a map into strict morphisms. -/
theorem objMap_suspensionDesc_suspensionPt (g : A ⟶ Hom a b) (v : Fin 2) :
    objMap (suspensionDesc g) (suspensionPt A v) = ![a, b] v := by
  have h : (toZero (zeroIndex (n + 1))).op = 𝟙 (op (zeroIndex (n + 1))) :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  change (X.obj (op (zeroIndex (n + 1)))).map _ _ = _
  rw [h, X.map_id, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  rfl

/-- The arrows of the map given by a map into strict morphisms are those strict morphisms. -/
theorem suspensionEdge_comp_suspensionDesc (g : A ⟶ Hom a b) :
    suspensionEdge A ≫ (curryMap (suspensionDesc g)).app (op ⦋1⦌) = arrowsOf g := by
  ext k j z
  have h : spread (K := (consFunctor n).obj (⦋1⦌, k.unop)) (𝟙 ⦋1⦌) = 𝟙 _ := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  change (X.map (spread (K := (consFunctor n).obj (⦋1⦌, k.unop)) (𝟙 ⦋1⦌)).op).app j
    (((arrowsOf g).app k).app j z) = _
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app j _) h |>.trans
    (congrArg (fun t : X.obj _ ⟶ X.obj _ => t.app j _) (X.map_id _))

/-- The inclusion of the arrows is natural. -/
theorem suspensionEdge_naturality (f : A ⟶ B) :
    f ≫ suspensionEdge B = suspensionEdge A ≫ (curryMap (suspension.map f)).app (op ⦋1⦌) := by
  ext k j z
  exact SuspensionSimplex.ext rfl rfl

/-- An extension along a suspension gives one into strict morphisms. -/
theorem exists_extension_hom (f : A ⟶ B)
    (h : ∀ v : suspension.obj A ⟶ X, ∃ w : suspension.obj B ⟶ X, suspension.map f ≫ w = v)
    (g : A ⟶ Hom a b) : ∃ g' : B ⟶ Hom a b, f ≫ g' = g := by
  obtain ⟨w, hw⟩ := h (suspensionDesc g)
  have hend : ∀ v, objMap w (suspensionPt B v) = ![a, b] v := fun v =>
    (congrArg (fun t => objMap t (suspensionPt A v)) hw).trans
      (objMap_suspensionDesc_suspensionPt g v)
  refine ⟨suspensionHom w (hend 0) (hend 1), ?_⟩
  have e : f ≫ suspensionEdge B ≫ (curryMap w).app (op ⦋1⦌) ≫ (sliceIso X).inv.app (op ⦋1⦌) =
      g ≫ homι a b := by
    rw [← Category.assoc, suspensionEdge_naturality, Category.assoc,
      ← Category.assoc ((curryMap (suspension.map f)).app _)]
    have hc : (curryMap (suspension.map f)).app (op ⦋1⦌) ≫ (curryMap w).app (op ⦋1⦌) =
        (curryMap (suspensionDesc g)).app (op ⦋1⦌) := by
      rw [← hw]
      rfl
    rw [hc, ← Category.assoc, suspensionEdge_comp_suspensionDesc, arrowsOf, Category.assoc,
      Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Category.comp_id]
  ext k j z
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e k) j) z
  exact Subtype.ext h'

/-- **Suspension tests.** If restriction along the suspension of a monomorphism is surjective on
components of transformations into a space with Kan levels, so is restriction along the
monomorphism into each of its spaces of arrows. -/
theorem surjective_precomp_homSpace {G : NUpleSimplicialSpace.{u} (n + 1)} (f : A ⟶ B) [Mono f]
    (kG : ∀ K, SSet.KanComplex (G.obj K))
    (h : Function.Surjective (SSet.mapπ₀ (coherentNat.precomp (suspension.map f) G)))
    (x y : G.Obj) :
    Function.Surjective (SSet.mapπ₀ (coherentNat.precomp f (G.homSpace x y))) := by
  let R : NUpleSimplicialSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj G
  let w : G ⟶ R := Canon.InjectiveReplacement.unit G
  have hw : ∀ K, IsWeakEquivalence (w.app K) := isWeakEquivalence_cobar_unit G
  have hR : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant kG
  have hH := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom (objMap w x) (objMap w y) hR
  rw [surjective_precomp_iff_of_levelwise f (homSpaceMap w x y) (kanComplex_homSpace_obj kG x y)
      (kanComplex_homSpace_obj hR.kanComplex_obj _ _)
      (isWeakEquivalence_homSpaceMap_app w kG hR.kanComplex_obj hw x y),
    ← surjective_precomp_iff_of_levelwise f (homTo R (objMap w x) (objMap w y)) hH.kanComplex_obj
      (kanComplex_homSpace_obj hR.kanComplex_obj _ _) (isWeakEquivalence_homTo hR _ _),
    surjective_precomp_iff_exists_extension f hH]
  exact exists_extension_hom f <| (surjective_precomp_iff_exists_extension _ hR).1
    ((surjective_precomp_iff_of_levelwise _ w kG hR.kanComplex_obj hw).1 h)

end Suspension

/-- **Testing completeness.** A space with Kan levels such that restriction along every test map
is surjective on components of transformations into it is condensation complete. -/
theorem isCondensationComplete_of_surjective_precomp {n : ℕ} {G : NUpleSimplicialSpace.{u} n}
    (kG : ∀ K, SSet.KanComplex (G.obj K))
    (h : ∀ {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B), IsSuspendedMonadInclusion f →
      Function.Surjective (SSet.mapπ₀ (coherentNat.precomp f G))) :
    IsCondensationComplete G := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine isCondensationComplete_succ_of_models (fun x y => ?_) fun R i hi φ => ?_
    · refine ih (kanComplex_homSpace_obj kG x y) fun f hf => ?_
      have := hf.mono
      exact surjective_precomp_homSpace f kG (h _ hf.suspend) x y
    · obtain ⟨c, hc⟩ := h _ (IsSuspendedMonadInclusion.monad hi) (SSet.π₀.mk φ)
      obtain ⟨ψ, rfl⟩ := c.mk_surjective
      exact ⟨ψ, (SSet.mapπ₀_mk _ _).symm.trans hc⟩

/-- A space with Kan levels such that restriction along every suspended monad inclusion is a
weak equivalence of transformations into it is condensation complete. -/
theorem isCondensationComplete_of_isWeakEquivalence_precomp {n : ℕ}
    {G : NUpleSimplicialSpace.{u} n} (kG : ∀ K, SSet.KanComplex (G.obj K))
    (h : ∀ {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B), IsSuspendedMonadInclusion f →
      IsWeakEquivalence (coherentNat.precomp f G)) :
    IsCondensationComplete G :=
  isCondensationComplete_of_surjective_precomp kG fun f hf => (h f hf).bijective_mapπ₀.2

end HigherFusion.Condensation
