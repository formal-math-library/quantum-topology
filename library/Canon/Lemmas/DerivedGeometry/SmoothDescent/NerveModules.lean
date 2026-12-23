import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.InfinityCat.NerveToHomotopy

/-!
# The modules of a sheaf along a diagram of algebras

A quasi-coherent sheaf on a prestack has a value at every dg point, a module over a dg algebra.
Along a diagram of dg points over the resolutions of a diagram of algebras the homology in degree
zero of these values is a diagram of modules over the algebras, and flat maps of algebras induce
base changes.

## Main definitions and results

* `DerivedGeometry.Prestack.nerveModules`: the diagram of modules.
* `DerivedGeometry.Prestack.nerveModulesRing`: its algebras are those of the diagram.
* `DerivedGeometry.Prestack.isSemilinearBaseChange_nerveModules`: flat base change.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) {J : Type (u + 1)} [Category.{u} J]

/-- Homology in degree zero of a sheaf along a diagram of dg points. -/
abbrev nerveModules (s : nerve J ⟶ (dgPoints Y : SSet.{u + 1})) : J ⥤ RingModule k :=
  nerveToHo ⋙ mapHomotopyCategory ((SSet.truncation 2).map s) ⋙ sheafPointHomology F

variable {s : nerve J ⟶ (dgPoints Y : SSet.{u + 1})}

/-- The map along an arrow is that of the edge of dg points. -/
theorem nerveModules_map {i j : J} (f : i ⟶ j) :
    (nerveModules F s).map f =
      SemifreePair.ringHomologyMap (sheafEdge F ((nerve.edgeMk f).map s)) :=
  sheafPointHomology_map_homMk F ((nerve.edgeMk f).map s)

variable {G : J ⥤ CommAlgCat.{u} k}
  (hs : s ≫ dgPoints.algebra Y = nerveMap G ≫ resolvedPoints k)
include hs

/-- The dg algebra at an object is the resolution of its algebra. -/
theorem alg_sheafPair_of_resolved (i : J) :
    (sheafPair F (s.app _ (nerveEquiv.symm i))).alg = resolvedObj k (G.obj i) :=
  (alg_sheafPair F _).trans (congrArg algebraOf
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (nerveEquiv.symm i)))

/-- The edge of algebras of an arrow is that of the map of resolutions. -/
theorem algebraEdge_sheafEdge_of_resolved {i j : J} (f : i ⟶ j) :
    (algebraEdge (SemifreePair.algMap (sheafEdge F ((nerve.edgeMk f).map s)))).edge =
      (algebraEdge (R := resolvedObj k (G.obj i)) (S := resolvedObj k (G.obj j))
        (resolutionMap ((degreeZeroAlgebras k).map (G.map f)))).edge := by
  refine (algebraEdge_sheafEdge F ((nerve.edgeMk f).map s)).trans ?_
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) (nerve.edgeMk f).edge
  have h₂ : (nerveMap G).app (op ⦋1⦌) (nerve.edgeMk f).edge = ComposableArrows.mk₁ (G.map f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₃ : (nerveMap (resolvedSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ (G.map f)) =
      ComposableArrows.mk₁ (algebraMapHom (R := resolvedObj k (G.obj i))
        (S := resolvedObj k (G.obj j)) (resolutionMap ((degreeZeroAlgebras k).map (G.map f)))) := by
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact Subtype.ext rfl
  refine Eq.trans ?_ (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) h₃)
  refine Eq.trans ?_ (congrArg ((resolvedPoints k).app _) h₂)
  exact h₁

omit hs in
variable (k) in
/-- An algebra is `H₀` of its resolution. -/
def resolvedRing (A : CommAlgCat.{u} k) : A ≅ CommAlgCat.of k (resolvedObj k A).1.zeroHomology :=
  CommAlgCat.isoMk ((AlgEquiv.ofBijective
    (CommDGAlgCat.zeroHomologyMap (resolutionProj (CommDGAlgCat.ofAlgebra k A)))
    (bijective_zeroHomologyMap_resolutionProj A)).trans
      (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k A)).symm

omit hs in
/-- This is natural. -/
theorem resolvedRing_naturality {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    f ≫ (resolvedRing k B).hom = (resolvedRing k A).hom ≫ CommAlgCat.ofHom
      (CommDGAlgCat.zeroHomologyMap (resolutionMap ((degreeZeroAlgebras k).map f))) := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  exact CommAlgCat.hom_ext (AlgHom.ext fun c => (resolvedZeroHomologyEquiv_natural f c).symm)

/-- The algebra of the module at an object is that of the object. -/
def nerveModulesRing (i : J) : G.obj i ≅ ((nerveModules F s).obj i).ring :=
  resolvedRing k (G.obj i) ≪≫ eqToIso (congrArg
    (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
      (alg_sheafPair_of_resolved F hs i).symm)

/-- The identifications of algebras are natural. -/
theorem nerveModulesRing_naturality {i j : J} (f : i ⟶ j) :
    G.map f ≫ (nerveModulesRing F hs j).hom =
      (nerveModulesRing F hs i).hom ≫ ((nerveModules F s).map f).ring := by
  have key : ∀ {A B : CommAlgCat.{u} k} (g : A ⟶ B)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : resolvedObj k A = R)
      (hS : resolvedObj k B = S) (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        (algebraEdge (R := resolvedObj k A) (S := resolvedObj k B)
          (resolutionMap ((degreeZeroAlgebras k).map g))).edge →
      g ≫ (resolvedRing k B).hom ≫ eqToHom (congrArg
          (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
            hS) =
        ((resolvedRing k A).hom ≫ eqToHom (congrArg
          (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
            hR)) ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ) := by
    rintro A B g R S rfl rfl φ h
    obtain rfl : φ = resolutionMap ((degreeZeroAlgebras k).map g) := eq_of_algebraEdge_eq h
    simpa using resolvedRing_naturality g
  refine (key (G.map f) (alg_sheafPair_of_resolved F hs i).symm
    (alg_sheafPair_of_resolved F hs j).symm _ (algebraEdge_sheafEdge_of_resolved F hs f)).trans ?_
  exact congrArg ((nerveModulesRing F hs i).hom ≫ ·) (congrArg RingModule.Hom.ring
    (nerveModules_map F f)).symm

/-- **Flat base change.**  Along an arrow over a flat map of algebras the modules are base
changed. -/
theorem isSemilinearBaseChange_nerveModules {i j : J} (f : i ⟶ j)
    (hf : (G.map f).hom.toRingHom.Flat) :
    (RingModule.Hom.semilinear ((nerveModules F s).map f)).IsSemilinearBaseChange := by
  have key : ∀ {A B : CommAlgCat.{u} k} (g : A ⟶ B) (_ : g.hom.toRingHom.Flat)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (_ : resolvedObj k A = R)
      (_ : resolvedObj k B = S) (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        (algebraEdge (R := resolvedObj k A) (S := resolvedObj k B)
          (resolutionMap ((degreeZeroAlgebras k).map g))).edge → CommDGAlgCat.IsFlatMap φ := by
    rintro A B g hg R S rfl rfl φ h
    obtain rfl : φ = resolutionMap ((degreeZeroAlgebras k).map g) := eq_of_algebraEdge_eq h
    exact isFlatMap_resolutionMap_degreeZero g hg
  rw [nerveModules_map]
  exact (SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange _
    (key (G.map f) hf (alg_sheafPair_of_resolved F hs i).symm
      (alg_sheafPair_of_resolved F hs j).symm _ (algebraEdge_sheafEdge_of_resolved F hs f))).1
        (isCoCartesianEdge_edge_sheafEdge F _) 0

end DerivedGeometry.Prestack
