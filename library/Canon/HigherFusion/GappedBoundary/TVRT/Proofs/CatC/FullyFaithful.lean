import Canon.Bordism.Higher.RelativeTheory
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeFamiliesSegal
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LoopMap
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexPresentation
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.SmallLoops
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringFunctors
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringsTwoVect

/-!
# The endomorphisms of the unit embed into `Cat_ℂ`

Let the 1-morphisms from each unit of a symmetric monoidal 3-category to itself be semisimple linear
categories. Then the endomorphisms of the unit form a symmetric monoidal 2-category of 2-vector
spaces. Its strings map fully faithfully to the strings of right exact functors, and so it embeds
into a model of the 2-category of finitely cocomplete linear categories.

## Main results

* `FurtherProofs.CatC.exists_fullyFaithful_loops`: fully faithful maps out of loops at any object.
* `FurtherProofs.CatC.exists_fullyFaithful_truncationTarget`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  BraidedDualizability.BrTensModel.Universe HigherFusion HigherFusion.Condensation
  CobordismLurie FurtherProofs.TVRT

universe u

noncomputable section

namespace FurtherProofs.CatC

/-- A symmetric monoidal fold Segal space whose Segal maps are levelwise weak equivalences has
Dwyer–Kan equivalences as Segal maps. -/
theorem isSymmetricMonoidalSegal_of_isSymmetricMonoidal {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsSymmetricMonoidal A) :
    IsSymmetricMonoidalSegal A :=
  have hK : ∀ (j : SegalGamma) k, SSet.KanComplex ((A.obj j).obj k) :=
    fun j k => (h.1 j).1.kanComplex_obj 0 k.unop
  ⟨h.1, fun m => isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (hK _)
    (kanComplex_pi_obj _ fun _ => hK _) fun k =>
      (isWeakEquivalence_pi_lift_app_iff _ _ k).2 (h.2 m k)⟩

/-- The resolution of a symmetric monoidal complete fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_resolution {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete (symmMonoidalFun.resolution A) :=
  ⟨isSymmetricMonoidal_resolution h.1, fun m => (isCompleteNFoldSegal_iff_of_isWeakEquivalence
    ((symmMonoidalFun.resolutionUnit A).app m)
      (fun M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ M)
      (fun M => (h.2 m).2.1 M.unop) fun _ => inferInstance).1 (h.2 m)⟩

/-- An `n`-fold Segal space that is levelwise equivalent to an `n`-category is an `n`-category. -/
theorem isNCategory_of_levelwise {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y)
    (hf : ∀ K, IsWeakEquivalence (f.app K)) (h : IsNCategory X) : IsNCategory Y :=
  (isTruncatedMap_id_iff_isNCategory hY).1 (isTruncatedMap_id_map_of_levelwise f
    (fun K => hX.2.1 K.unop) (fun K => hY.2.1 K.unop) hf
      ((isTruncatedMap_id_iff_isNCategory hX).2 h))

/-- **Change of the base point.** If the loops at one object map fully faithfully to a complete
fibrant functor, so do the loops at every other object. -/
theorem exists_fullyFaithful_loops {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (2 + 1)}
    (hD : IsSymmetricMonoidalComplete D) {e : (D.obj (0 : ℕ)).Obj} (e' : (D.obj (0 : ℕ)).Obj)
    {K : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hK : ∀ m, IsCompleteNFoldSegal (K.obj m))
    (hK' : Canon.IsInjectivelyFibrant (Bridge.toGammaSpace K)) {g : loopGamma 1 D e ⟶ K}
    (hg : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (g.app (1 : ℕ)) x y)) :
    ∃ g' : loopGamma 1 D e' ⟶ K,
      ∀ x y, IsDwyerKanEquivalence (homSpaceMap (g'.app (1 : ℕ)) x y) := by
  have kD (m M) : SSet.KanComplex ((D.obj m).obj M) := (hD.2 m).2.1 M.unop
  have kP (m M) : SSet.KanComplex (((pathGamma D).obj m).obj M) :=
    have := kD m M
    kanComplex_pathSpace _
  have hP : IsSymmetricMonoidal (pathGamma D) :=
    (isSymmetricMonoidal_iff_of_levelwise (pathGamma.ev D 0) kP kD
      fun m M => isWeakEquivalence_pathSpace_ev _ 0).2 hD.1
  obtain ⟨γ, h₀, h₁⟩ := FusionFieldTheory.Core.exists_pathUple_obj (hD.2 (0 : ℕ))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hD.2 (0 : ℕ)) e e').2
      (hD.1.π₀_mk_obj_zero_eq e e'))
  have hq (i : Fin 2) {a : (D.obj (0 : ℕ)).Obj} (h : objMap ((pathGamma.ev D i).app (0 : ℕ)) γ = a)
      (m : SegalGamma) : IsDwyerKanEquivalence ((loopGammaMap 1 (pathGamma.ev D i) h).app m) :=
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      ((hP.loopGamma (k := 1) γ).1 m).kanComplex_level
      ((hD.1.loopGamma (k := 1) a).1 m).kanComplex_level fun M =>
        isWeakEquivalence_iteratedLoopingMap_app 1 ((pathGamma.ev D i).app m)
          (objMap_app_gammaBase_of_eq _ h m) (kP m) (kD m)
          (fun _ => isWeakEquivalence_pathSpace_ev _ i) M
  exact exists_fullyFaithful_extension (f := loopGammaMap 1 (pathGamma.ev D 0) h₀ ≫ g)
    (hP.loopGamma (k := 1) γ).1 (hD.1.loopGamma (k := 1) e').1 (hq 1 h₁) hK hK'
    (fullyFaithful_comp (hq 0 h₀ (1 : ℕ)).2 hg (hK (1 : ℕ)).1)

/-- **The endomorphisms of the unit embed fully faithfully into a model of `Cat_ℂ`** when they are
semisimple linear categories. -/
theorem exists_fullyFaithful_truncationTarget {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {hA : IsSymmetricMonoidalComplete A} (hT : FurtherNotions.HasVectorLoops hA)
    (hA' : IsNCategory (A.obj (1 : ℕ)))
    (Z : (symmMonoidalFun framedBordThree.{1} (liftGamma.{1} A)).Obj) :
    ∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (_ : CatCPresentation K)
      (J : truncationTarget emptyBordBase Z ⟶ K),
      ∀ x y, IsDwyerKanEquivalence (homSpaceMap (J.app (1 : ℕ)) x y) := by
  obtain ⟨K, i, hK, hK', hi, ⟨P⟩⟩ := exists_catCPresentation
  refine ⟨K, P, ?_⟩
  obtain ⟨a⟩ := HigherBord.nonempty_obj_zero hA.1
  have kA (m M) : SSet.KanComplex ((A.obj m).obj M) := (hA.2 m).2.1 M.unop
  obtain ⟨e, s, hs⟩ := exists_resolutionLoops kA a
  obtain ⟨d, ζ, hζ⟩ := exists_liftLoops.{1} kA a
  have hR := isSymmetricMonoidalComplete_resolution hA
  have hZ : IsSymmetricMonoidalComplete (loopGamma 1 (symmMonoidalFun.resolution A) e) :=
    ⟨IsSymmetricMonoidal.loopGamma (k := 1) hR.1 e,
      fun m => isCompleteNFoldSegal_homSpace (hR.2 m) _ _⟩
  obtain ⟨L, r, hL, hL', hr⟩ := exists_fibrantCompletion
    (isSymmetricMonoidalSegal_of_isSymmetricMonoidal hZ.1) fun m k => (hZ.2 m).2.1 k.unop
  have hw : ∀ m K, IsWeakEquivalence ((r.app m).app K) := fun m =>
    (hr m).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal (hZ.2 m) (hL.2 m)
  have hf := fun m => hasVertexFibrations hL' m
  have hG : IsStringGamma (stringCats L) := ⟨fun m => isStringColumn_stringCats (hf m) (hL.2 m).1,
    fun m => isDiscrete_stringCats L m⟩
  have hN : IsNCategory ((loopGamma 1 (symmMonoidalFun.resolution A) e).obj (1 : ℕ)) :=
    (isNCategory_of_levelwise (hA.2 _) (hR.2 _) ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _) hA').2 _ _
  have hNL : IsNCategory (L.obj (1 : ℕ)) :=
    isNCategory_of_levelwise (hZ.2 _) (hL.2 _) (r.app (1 : ℕ)) (hw _) hN
  have hD : IsSymmetricMonoidalComplete (symmMonoidalFun.resolution (liftGamma.{1} A)) :=
    isSymmetricMonoidalComplete_resolution ⟨AnyUniverse.isSymmetricMonoidal_liftGamma.{1} hA.1,
      fun m => AnyUniverse.isCompleteNFoldSegal_uliftFunctor.{1} (hA.2 m)⟩
  have hZ₀ := (hA.1.loopGamma (k := 1) a).1
  have hM := (hD.1.loopGamma (k := 1) d).1
  have hζ' : ∀ m, IsDwyerKanEquivalence (ζ.app m) := fun m =>
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (AnyUniverse.isNFoldSegal_uliftFunctor (hZ₀ m)).kanComplex_level
      (hM m).kanComplex_level (hζ m)
  obtain ⟨b, -⟩ := Images.eval_surjective
    (F := (Functor.curry.obj (stringCats L)).flip.obj (op ⦋0⦌)) (m := (0 : ℕ))
    (stringPoint (L.obj (0 : ℕ)) (objMap (r.app (0 : ℕ)) (idHom _ _)))
  obtain ⟨_, _, hu⟩ := exists_isTwoVect_strings hT e hL.2 hf hw b rfl
  obtain ⟨J, hJ, hb, he⟩ := exists_stringFunctors (hasEdgeFamilies_stringCats
    (isSymmetricMonoidalSegal_of_isSymmetricMonoidal hL.1) hf) b rfl hu
  have hS := isSpecialDiagram_rexDiagram
  have : IsDiscrete (rexDiagram.obj ((1 : ℕ), op ⦋0⦌)) :=
    { subsingleton := fun x y => (hS.isStringColumn (1 : ℕ)).isThin x y
      eq_of_hom := fun f => hS.eq_of_hom _ _ _ f }
  obtain ⟨g₀, hg₀⟩ := exists_loopMap hζ' hM hZ₀ (fun m M => (hs m M).comp (hw m M)) (r := s ≫ r) hL'
    hL.2 hNL hJ hb he (hi (1 : ℕ)).2 hK.2 hK'
  obtain ⟨g, hg⟩ := exists_fullyFaithful_loops hD (objMap
    ((symmMonoidalFun.strictify Z).app (0 : ℕ)) emptyBordBase) hK.2 hK' hg₀
  exact ⟨g, hg⟩

end FurtherProofs.CatC
