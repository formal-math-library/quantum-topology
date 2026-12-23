import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsZigzag
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Folds
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Zigzags
import Canon.HigherCat.KDualizable
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows

/-!
# Duals of objects from exact pairings in the homotopy category

If the symmetric monoidal homotopy category on points of a symmetric monoidal Segal space `T`
has a dual for every object, the delooping of `T` admits adjoints for 1-morphisms: the four
sides of an adjunction are lifted to one object over `⟨4⟩`, along whose triangles the zigzags of
the plane of duals are the zigzags of the pairing.

## Main results

* `BraidedDualizability.admitsAdjoints_one_deloopingSpace`
* `BraidedDualizability.isKDualizable_one_of_exactPairing`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory

namespace BraidedDualizability

variable {m : ℕ} {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)} (hT : IsSymmetricMonoidal T)

/-- A pairing is an adjunction cell of the plane whose middle sides are the two objects up to
paths. -/
theorem exists_isAdjunctionCell_of_exactPairing (x y : gammaLevel (hoPointsDiagram hT) 1)
    (h : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory; ExactPairing x y) :
    ∃ W : gammaLevel (hoPointsDiagram hT) 4,
      AdmitsAdjoints.IsAdjunctionCell (Bridge.deloopingPlane T) W.point ∧
        Nonempty (edgeObj hT W 1 2 ≅ x) ∧ Nonempty (edgeObj hT W 2 3 ≅ y) := by
  let hP := segalDiagram_hoPointsDiagram hT
  let := hP.monoidalCategory
  let := h
  let hW := isPinned_plane hT
  let W := hP.lift ![y, x, y, x]
  have he : ∀ i : Fin 4, edgeHom i.castSucc i.succ = SegalGamma.segalMorphism 4 i := by
    intro i
    refine SegalGamma.hom_ext ?_
    revert i
    decide
  have hside : ∀ i : Fin 4, Nonempty (![y, x, y, x] i ≅ edgeObj hT W i.castSucc i.succ) :=
    fun i => ⟨hP.liftIso ![y, x, y, x] i ≪≫
      eqToIso (congrArg (fun f => (gammaPr (hoPointsDiagram hT) f).obj W) (he i).symm)⟩
  obtain ⟨ia⟩ : Nonempty (y ≅ edgeObj hT W 0 1) := hside 0
  obtain ⟨ib⟩ : Nonempty (x ≅ edgeObj hT W 1 2) := hside 1
  obtain ⟨ic⟩ : Nonempty (y ≅ edgeObj hT W 2 3) := hside 2
  obtain ⟨id'⟩ : Nonempty (x ≅ edgeObj hT W 3 4) := hside 3
  let g : 𝟙_ _ ⟶ edgeObj hT W 1 2 ⊗ edgeObj hT W 2 3 := η_ x y ≫ (ib.hom ⊗ₘ ic.hom)
  let e : edgeObj hT W 0 1 ⊗ edgeObj hT W 1 2 ⟶ 𝟙_ _ := (ia.inv ⊗ₘ ib.inv) ≫ ε_ x y
  let e' : edgeObj hT W 2 3 ⊗ edgeObj hT W 3 4 ⟶ 𝟙_ _ := (ic.inv ⊗ₘ id'.inv) ≫ ε_ x y
  let eta : edgeObj hT W 1 1 ⟶ edgeObj hT W 1 3 :=
    (unitEdge hT W 1).inv ≫ g ≫ (comparison hT W (i := 1) (j := 2) (k := 3) (by decide)
      (by decide)).hom
  let eps : edgeObj hT W 0 2 ⟶ edgeObj hT W 2 2 :=
    (comparison hT W (i := 0) (j := 1) (k := 2) (by decide) (by decide)).inv ≫ e ≫
      (unitEdge hT W 2).hom
  let eps' : edgeObj hT W 2 4 ⟶ edgeObj hT W 2 2 :=
    (comparison hT W (i := 2) (j := 3) (k := 4) (by decide) (by decide)).inv ≫ e' ≫
      (unitEdge hT W 2).hom
  have hκ : (⟨Bridge.levelMap (W := Bridge.deloopingPlane T)
        (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) W.point⟩ : HoPoint (hW.segal 0)) =
      ⟨Bridge.levelMap (W := Bridge.deloopingPlane T)
        (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) W.point⟩ := by
    have : SegalGamma.ofSimplex.map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3).op =
        SegalGamma.ofSimplex.map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1).op :=
      SegalGamma.hom_ext (by decide)
    exact congrArg (fun f => (gammaPr (hoPointsDiagram hT) f).obj W) this
  refine ⟨W, ?_, ⟨ib.symm⟩, ⟨ic.symm⟩⟩
  refine hW.isAdjunctionCell_of_isIso_zigzags eta eps eps' (eqToHom hκ) ⟨ib.symm ≪≫ id'⟩
    ⟨ia.symm ≪≫ ic⟩ ?_ ?_
  · have hR := (folded_rightZigzag (unitEdge hT W 1) (unitEdge hT W 2)
        (comparison hT W (i := 0) (j := 1) (k := 2) (by decide) (by decide))
        (comparison hT W (i := 1) (j := 2) (k := 3) (by decide) (by decide))
        (comparison hT W (i := 0) (j := 1) (k := 1) (by decide) (by decide))
        (comparison hT W (i := 2) (j := 2) (k := 3) (by decide) (by decide))
        (comparison hT W (i := 0) (j := 1) (k := 3) (by decide) (by decide))
        (comparison hT W (i := 0) (j := 2) (k := 3) (by decide) (by decide)) g e _ _
        (comparison_hcomp hT W (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 3)
          (by decide) (by decide) (by decide) (by decide) (𝟙 _) eta)
        (comparison_hcomp hT W (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
          (by decide) (by decide) (by decide) (by decide) eps (𝟙 _))
        (comparison_unit_right hT W (by decide)) (comparison_unit_left hT W (by decide))
        (comparison_assoc hT W (by decide) (by decide) (by decide))).trans
      (pairing_rightZigzag ia ib ic)
    exact (congrArg IsIso hR).mpr (ia.symm ≪≫ ic).isIso_hom
  · have hdeg : hW.degenerateCell 3 1 (eqToHom hκ) ≫ eta =
        (unitEdge hT W 3).inv ≫ g ≫ (comparison hT W (i := 1) (j := 2) (k := 3) (by decide)
          (by decide)).hom := by
      have hfg : ∀ {p q : HoPoint (hW.segal 0)} (h : p = q) {p' q' : HoPoint (hW.segal 1)}
          (hp : Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) p.point = p'.point)
          (hq : Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) q.point = q'.point),
          ∃ h' : p' = q', hW.face (SimplexCategory.σ (0 : Fin 1)) hp hq (eqToHom h) =
            eqToHom h' := by
        intro p q h p' q' hp hq
        subst h
        obtain ⟨p'⟩ := p'
        obtain ⟨q'⟩ := q'
        dsimp only at hp hq
        subst hp hq
        exact ⟨rfl, hW.face_id _ _⟩
      obtain ⟨h', hd⟩ := hfg hκ (p' := edgeObj hT W 3 3) (q' := edgeObj hT W 1 1)
        (Bridge.IsPinned.levelMap_levelMap (W := Bridge.deloopingPlane T)
          (φ := SimplexCategory.σ (0 : Fin 1))
          (θ := SimplexCategory.const ⦋0⦌ ⦋4⦌ 3)
          (ψ := SimplexCategory.mkOfLe (3 : Fin 5) (3 ⊔ 3) le_sup_left) (by decide) W.point)
        (Bridge.IsPinned.levelMap_levelMap (W := Bridge.deloopingPlane T)
          (φ := SimplexCategory.σ (0 : Fin 1))
          (θ := SimplexCategory.const ⦋0⦌ ⦋4⦌ 1)
          (ψ := SimplexCategory.mkOfLe (1 : Fin 5) (1 ⊔ 1) le_sup_left) (by decide) W.point)
      have hu : eqToHom h' ≫ (unitEdge hT W 1).inv = (unitEdge hT W 3).inv := by
        simp only [unitEdge, Iso.trans_inv, eqToIso.inv]
        exact eqToHom_trans_assoc _ _ _
      exact (congrArg (fun t => t ≫ eta) hd).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ g ≫ (comparison hT W (i := 1)
          (j := 2) (k := 3) (by decide) (by decide)).hom) hu))
    have hX := comparison_hcomp hT W (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
      (by decide) (by decide) (by decide) (by decide)
      (hW.degenerateCell 3 1 (eqToHom hκ) ≫ eta) (𝟙 _)
    have hL := (folded_leftZigzag (unitEdge hT W 3) (unitEdge hT W 2)
        (comparison hT W (i := 1) (j := 2) (k := 3) (by decide) (by decide))
        (comparison hT W (i := 2) (j := 3) (k := 4) (by decide) (by decide))
        (comparison hT W (i := 3) (j := 3) (k := 4) (by decide) (by decide))
        (comparison hT W (i := 1) (j := 2) (k := 2) (by decide) (by decide))
        (comparison hT W (i := 1) (j := 3) (k := 4) (by decide) (by decide))
        (comparison hT W (i := 1) (j := 2) (k := 4) (by decide) (by decide)) g e' _ _
        (hX.trans (congrArg (fun t => (t ⊗ₘ 𝟙 _) ≫ _) hdeg))
        (comparison_hcomp hT W (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) (𝟙 _) eps')
        (comparison_unit_left hT W (by decide)) (comparison_unit_right hT W (by decide))
        (comparison_assoc hT W (by decide) (by decide) (by decide))).trans
      (pairing_leftZigzag ib ic id')
    exact (congrArg IsIso hL).mpr (id'.symm ≪≫ ib).isIso_hom

/-- The inverse of an isomorphism of diagrams of spaces undoes it on points. -/
theorem inv_app_hom_app {I J K : Type*} [Category I] [Category J] [Category K]
    {F G : I ⥤ J ⥤ K ⥤ Type u} (e : F ≅ G) (a : I) (b : J) (c : K) (x : ((F.obj a).obj b).obj c) :
    ((e.inv.app a).app b).app c (((e.hom.app a).app b).app c x) = x :=
  congrArg (fun t => ((t.app a).app b).app c x) e.hom_inv_id

/-- An isomorphism of the category at `⟨1⟩` is an invertible 2-morphism of the plane. -/
theorem exists_isIso_hoArrow {x y : gammaLevel (hoPointsDiagram hT) 1} (φ : x ≅ y) :
    ∃ e : HoArrow ((Bridge.deloopingPlane T) _⦋1⦌), e.IsIso ∧ e.src = x.point ∧ e.tgt = y.point :=
  ⟨HoPoint.arrow φ.hom, (HoPoint.isIso_iff φ.hom).1 φ.isIso_hom, rfl, rfl⟩

/-- The delooping of a symmetric monoidal Segal space admits adjoints for 1-morphisms when every
object of the homotopy category on points is the left and the right member of exact pairings. -/
theorem admitsAdjoints_one_deloopingSpace
    (h : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
      ∀ x : gammaLevel (hoPointsDiagram hT) 1, ∃ y,
        Nonempty (ExactPairing x y)) :
    AdmitsAdjoints 1 (deloopingSpace T) := by
  let hP := segalDiagram_hoPointsDiagram hT
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  let ι := Bridge.deloopingPlaneIso T
  intro f
  let p : gammaLevel (hoPointsDiagram hT) 1 :=
    ⟨((ι.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f⟩
  have hf : ((ι.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) p.point = f :=
    inv_app_hom_app ι _ _ _ f
  obtain ⟨q, ⟨hpq⟩⟩ := h p
  have pair : ∀ {a b : gammaLevel (hoPointsDiagram hT) 1}, ExactPairing a b →
      AdmitsAdjoints.IsAdjointPair (Bridge.deloopingPlane T) a.point b.point := fun hab => by
    obtain ⟨W, hW, ⟨i⟩, ⟨j⟩⟩ := exists_isAdjunctionCell_of_exactPairing hT _ _ hab
    exact ⟨W.point, hW, exists_isIso_hoArrow hT i.symm, exists_isIso_hoArrow hT j.symm⟩
  exact ⟨⟨_, hf ▸ CobordismLow.DualLink.isAdjointPair_map ι.inv
      (pair (@BraidedCategory.exactPairing_swap _ _ _ _ p q hpq))⟩,
    ⟨_, hf ▸ CobordismLow.DualLink.isAdjointPair_map ι.inv (pair hpq)⟩⟩

/-- A symmetric monoidal Segal space in whose homotopy category on points every object has an
exact pairing is 1-dualizable. -/
theorem isKDualizable_one_of_exactPairing
    (h : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
      ∀ x : gammaLevel (hoPointsDiagram hT) 1, ∃ y,
        Nonempty (ExactPairing x y)) :
    IsKDualizable 1 T :=
  ⟨admitsAdjoints_one_deloopingSpace hT h, fun j h₁ h₂ => absurd h₂ (by omega)⟩

end BraidedDualizability
