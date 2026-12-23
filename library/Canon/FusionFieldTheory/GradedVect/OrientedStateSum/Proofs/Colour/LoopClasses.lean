/-
Loops of loops of objects as automorphisms of the identity arrow.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.FusionFieldTheory.Framed.Proofs.Converse.VectDoubleLoops
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Proofs.Boundary.EdgeLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoopGroups

/-!
# Loops of loops of objects

In a complete fold Segal space the loops of objects at an object are, up to the union of
components of the invertible ones, the endomorphism arrows of the object. So the automorphisms of
the constant loop are the automorphisms of the identity arrow, naturally in maps of spaces.

* `FusionFieldTheory.Colour.loopsToHom`: the map of spaces.
* `FusionFieldTheory.Colour.loopClass`: **the isomorphism of the groups of automorphisms.**
* `FusionFieldTheory.Colour.map_loopClass`: its naturality.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink

noncomputable section

namespace FusionFieldTheory.Colour

open FusionFieldTheory.Dualizable (zeroFunctor levelsMap)
open CobordismLow.DimensionTwo.DualPart (isPath_of_isIso)

/-- The arrow under the image of a loop is the degenerate one. -/
theorem pathToInvArrow_fst (Z : SimplicialObject SSet.{0}) (x : (Z _⦋0⦌) _⦋0⦌) :
    (Core.pathToInvArrow Z x x ≫ Core.invMapInclusion Z x x) ≫ hoPullback.fst _ _ =
      SSet.const ((Z.σ 0).app (op ⦋0⦌) x) := by
  refine (Category.assoc _ _ _).trans ((congrArg (Core.pathToInvArrow Z x x ≫ ·)
    (hoPullback.map_fst _ _ _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (pathToDiagonalFibre _ _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (invSpace Z).ι)
      (hoPullback.map_fst _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (toInvSpace_ι Z)))))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.σ 0)
    (pathToDiagonalFibre_fst _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans
    (SSet.comp_const _ _))

/-- The path under the image of a loop is the constant one paired with the loop. -/
theorem pathToInvArrow_path (Z : SimplicialObject SSet.{0}) (x : (Z _⦋0⦌) _⦋0⦌) :
    (Core.pathToInvArrow Z x x ≫ Core.invMapInclusion Z x x) ≫ hoPullback.path _ _ =
      pathSpace.pair (SSet.const ((pathSpace.const _).app (op ⦋0⦌) x))
        (hoPullback.path (SSet.const x : Δ[0] ⟶ Z _⦋0⦌) (SSet.const x : Δ[0] ⟶ Z _⦋0⦌)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (Core.pathToInvArrow Z x x ≫ ·)
    ((hoPullback.map_path _ _ _ _ _).trans ((congrArg (_ ≫ ·)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (pathToDiagonalFibre _ _ ≫ ·)
    ((hoPullback.map_path _ _ _ _ _).trans ((congrArg (_ ≫ ·)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))).trans ?_)
  refine (pathToDiagonalFibre_path _ _).trans ?_
  exact congrArg (pathSpace.pair · _) ((congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans
    (SSet.comp_const _ _))

/-- The loops of objects at the constant loop go to the identity arrow. -/
theorem pathToInvArrow_constantLoop (Z : SimplicialObject SSet.{0}) (x : (Z _⦋0⦌) _⦋0⦌) :
    (Core.pathToInvArrow Z x x ≫ Core.invMapInclusion Z x x).app (op ⦋0⦌) (constantLoop x) =
      mapSpace.idPoint Z x := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathToInvArrow_fst Z x)).trans
      ((SSet.comp_const _ _).trans (hoPullback.lift_fst _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathToInvArrow_path Z x)).trans ?_)
    refine Eq.trans ?_ (hoPullback.lift_path _).symm
    refine (pathSpace.comp_pair _ _ _).trans ((congrArg₂ pathSpace.pair
      ((SSet.comp_const _ _).trans (SSet.const_comp x (pathSpace.const _)).symm)
      ((hoPullback.lift_path _).trans (Category.id_comp _))).trans ?_)
    refine (pathSpace.pair_const _ _).trans ?_
    exact (congrArg (· ≫ pathSpace.const _)
      ((mapSpace.idPoint_comm Z x).trans (Category.id_comp _))).symm.trans (Category.assoc _ _ _)

/-- Pairs of families of paths are natural in maps of the factors. -/
theorem pair_comp_map_tensorHom {P X Y X' Y' : SSet.{0}} (p₁ : P ⟶ pathSpace X)
    (p₂ : P ⟶ pathSpace Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    pathSpace.pair p₁ p₂ ≫ (ihom Δ[1]).map (f ⊗ₘ g) =
      pathSpace.pair (p₁ ≫ (ihom Δ[1]).map f) (p₂ ≫ (ihom Δ[1]).map g) := by
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_natural_right _ _).trans ?_
  simp only [pathSpace.pair, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right]
  ext : 1 <;> simp

/-- The images of loops under maps of simplicial spaces. -/
theorem loopsMap_comp_pathToInvArrow {Z Z' : SimplicialObject SSet.{0}} (φ : Z ⟶ Z')
    {x : (Z _⦋0⦌) _⦋0⦌} {x' : (Z' _⦋0⦌) _⦋0⦌} (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x')
    (h₁ : lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) =
      φ.app (op ⦋1⦌) ≫ lift (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (h₂ : lift (SSet.const x) (SSet.const x) ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) =
      𝟙 (Δ[0] : SSet.{0}) ≫ lift (SSet.const x') (SSet.const x')) :
    loopsMap (φ.app (op ⦋0⦌)) hx ≫
        (Core.pathToInvArrow Z' x' x' ≫ Core.invMapInclusion Z' x' x') =
      (Core.pathToInvArrow Z x x ≫ Core.invMapInclusion Z x x) ≫
        hoPullback.map (φ.app (op ⦋1⦌)) (𝟙 _) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) h₁ h₂ := by
  subst hx
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathToInvArrow_fst _ _)).trans
      (SSet.comp_const _ _))).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app (op ⦋1⦌))
      (pathToInvArrow_fst _ _)).trans ((SSet.const_comp _ _).trans ?_))
    exact congrArg SSet.const (congrArg (fun ψ => ψ.app (op ⦋0⦌) x)
      (φ.naturality (SimplexCategory.σ (0 : Fin 1)).op))
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathToInvArrow_path _ _)).trans
      (pathSpace.comp_pair _ _ _))).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (hoPullback.map_path _ _ _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pathToInvArrow_path _ _)).trans ((pair_comp_map_tensorHom _ _ _ _).trans ?_))
    refine congrArg₂ pathSpace.pair ((SSet.const_comp _ _).trans
      (Eq.trans ?_ (SSet.comp_const _ _).symm)) (hoPullback.map_path _ _ _ _ _).symm
    exact congrArg SSet.const (congrArg (fun ψ => ψ.app (op ⦋0⦌) x)
      (pathSpace.const_map (φ.app (op ⦋0⦌))))

variable {m : ℕ} {Y Y' : NUpleSimplicialSpace.{0} (m + 2)} (t : Y.Obj)

/-- A loop of objects, as an endomorphism arrow of the object. -/
def loopsToHom : loopsAt (Y.objZero t) ⟶ (Y.homSpace t t).zeroSlice _⦋0⦌ :=
  Core.pathToInvArrow Y.zeroSlice (Y.objZero t) (Y.objZero t) ≫
    Core.invMapInclusion Y.zeroSlice (Y.objZero t) (Y.objZero t) ≫
      (Y.homSpace t t).map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op

/-- The constant loop goes to the identity arrow. -/
theorem loopsToHom_constantLoop :
    (loopsToHom t).app (op ⦋0⦌) (constantLoop (Y.objZero t)) =
      (Y.homSpace t t).objZero (Y.idHom t) := by
  rw [Y.idHom_eq_idPoint, ← pathToInvArrow_constantLoop]
  rfl

/-- Loops go to arrows naturally in maps of spaces. -/
theorem loopsMap_comp_loopsToHom (g : Y ⟶ Y') :
    loopsMap ((levelsMap g).app (op ⦋0⦌)) (objZero_objMap g t).symm ≫
        loopsToHom (objMap g t) =
      loopsToHom t ≫ (levelsMap (homSpaceMap g t t)).app (op ⦋0⦌) := by
  let G := homSpaceMap g t t
  have key : loopsMap ((levelsMap g).app (op ⦋0⦌)) (objZero_objMap g t).symm ≫
      (Core.pathToInvArrow Y'.zeroSlice _ _ ≫ Core.invMapInclusion Y'.zeroSlice _ _) =
      (Core.pathToInvArrow Y.zeroSlice _ _ ≫ Core.invMapInclusion Y.zeroSlice _ _) ≫
        G.app (op (zeroIndex (m + 1))) :=
    loopsMap_comp_pathToInvArrow (levelsMap g) (objZero_objMap g t).symm
      (by generalize levelsMap g = φ; ext : 1 <;> simp)
      (by
        have h : (SSet.const (Y.objZero t) : Δ[0] ⟶ _) ≫ (levelsMap g).app (op ⦋0⦌) =
            SSet.const (Y'.objZero (objMap g t)) :=
          (SSet.const_comp _ _).trans (congrArg SSet.const (objZero_objMap g t).symm)
        exact (lift_map _ _ _ _).trans ((congrArg₂ lift h h).trans (Category.id_comp _).symm))
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (G.naturality (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _))

/-- **Loops of objects are the invertible endomorphism arrows**: a weak equivalence onto a union
of components. -/
theorem isComponentEquivalence_loopsToHom (hY : IsCompleteNFoldSegal Y) :
    IsComponentEquivalence (loopsToHom t) := by
  have h := isCompleteSegalSpace_zeroSlice hY
  have h' := isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hY t t)
  have := h.1.1 0
  have : SSet.KanComplex ((Y.homSpace t t).zeroSlice _⦋0⦌) := h'.1.1 0
  have := kanComplex_tensor (Y.zeroSlice _⦋0⦌) (Y.zeroSlice _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := h.1.1 1
  have : SSet.KanComplex (mapSpace Y.zeroSlice (Y.objZero t) (Y.objZero t)) :=
    kanComplex_hoPullback _ _
  have hi : IsComponentInclusion
      (Core.invMapInclusion Y.zeroSlice (Y.objZero t) (Y.objZero t)) :=
    (isComponentInclusion_invSpace_ι h.1.1).hoPullback_map (.of_isIso _) (.of_isIso _) _ _
  have hc : IsComponentEquivalence (Core.pathToInvArrow Y.zeroSlice (Y.objZero t) (Y.objZero t) ≫
      Core.invMapInclusion Y.zeroSlice (Y.objZero t) (Y.objZero t)) :=
    ⟨_, _, _, Core.isWeakEquivalence_pathToInvArrow _ _ _ h, hi, rfl⟩
  have := Converse.isIso_core_to_zeroSlice (X := Y.homSpace t t)
  have : SSet.KanComplex ((Y.homSpace t t).obj (op ((consFunctor m).obj (⦋0⦌, zeroIndex m)))) :=
    h'.1.1 0
  have e := hc.comp_isWeakEquivalence (isWeakEquivalence_of_isIso
    ((Y.homSpace t t).map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op))
  exact (congrArg IsComponentEquivalence (Category.assoc _ _ _)).mp e

variable (hY : IsCompleteNFoldSegal Y)
  (hA : IsSegalSpace (constSimplicialSpace (loopsAt (Y.objZero t))))

/-- The automorphisms of the constant loop as arrows of arrows. -/
abbrev loopFunctor :
    HoPoint hA ⥤
      HoPoint (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hY t t)).1 :=
  HoPoint.map (constSpaceMap (loopsToHom t) ≫ constMap (Y.homSpace t t).zeroSlice)

/-- The constant loop goes to the identity arrow of the object. -/
theorem loopFunctor_obj : (loopFunctor t hY hA).obj ⟨constantLoop (Y.objZero t)⟩ =
    (zeroFunctor (isCompleteNFoldSegal_homSpace hY t t)).obj (hoCat.mk (Y.idHom t)) :=
  congrArg HoPoint.mk ((NatTrans.comp_app_apply _ _ _ _).trans
    ((constMap_app_zero_apply _ _).trans (loopsToHom_constantLoop t)))

include hY in
/-- The functor is bijective on the automorphisms of the constant loop. -/
theorem bijective_loopFunctor_mapAut :
    Function.Bijective ((loopFunctor t hY hA).mapAut ⟨constantLoop (Y.objZero t)⟩) := by
  have h := isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hY t t)
  have : SSet.KanComplex ((Y.homSpace t t).zeroSlice _⦋0⦌) := h.1.1 0
  have : SSet.KanComplex (loopsAt (Y.objZero t)) := hA.1 0
  let hC : IsSegalSpace (constSimplicialSpace ((Y.homSpace t t).zeroSlice _⦋0⦌)) :=
    isSegalSpace_const _
  obtain ⟨K, φ, i, hφ, hi, hφi⟩ := isComponentEquivalence_loopsToHom t hY
  have hb : ∀ p q : (loopsAt (Y.objZero t)) _⦋0⦌, Function.Bijective
      (SSet.mapπ₀ (mapSpace.map (constSpaceMap (loopsToHom t)) p q)) := fun p q => by
    rw [← hφi]
    exact bijective_mapπ₀_map_of_componentInclusion hφ hi p q
  refine ⟨fun a b e => Iso.ext ?_, fun x => ?_⟩
  · have e' := congrArg (fun w => HoPoint.arrow w.hom) e
    change HoPoint.arrow ((loopFunctor t hY hA).map a.hom) =
    HoPoint.arrow ((loopFunctor t hY hA).map b.hom) at e'
    rw [HoPoint.arrow_map, HoPoint.arrow_map, ← HoArrow.map_map, ← HoArrow.map_map,
      ← HoPoint.arrow_map (hZ' := hC), ← HoPoint.arrow_map (hZ' := hC),
      ← HoPoint.arrow_map (hZ' := h.1), ← HoPoint.arrow_map (hZ' := h.1)] at e'
    exact (hb _ _).1 (injective_mapπ₀_map_constMap h _ _ (HoPoint.arrow_injective e'))
  · have := Iso.isIso_hom (x : (loopFunctor t hY hA).obj _ ≅ _)
    obtain ⟨g, hs, ht, hg⟩ := isPath_of_isIso h x.hom
    obtain ⟨c, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hC) g
      (p := ⟨(loopsToHom t).app (op ⦋0⦌) (constantLoop (Y.objZero t))⟩)
      (q := ⟨(loopsToHom t).app (op ⦋0⦌) (constantLoop (Y.objZero t))⟩)
      (hs.trans ((NatTrans.comp_app_apply _ _ _ _).trans (constMap_app_zero_apply _ _)))
      (ht.trans ((NatTrans.comp_app_apply _ _ _ _).trans (constMap_app_zero_apply _ _)))
    obtain ⟨d, hd⟩ := (hb _ _).2 c
    have := HoPoint.isIso_constSpace (hK := hA) (p := ⟨constantLoop (Y.objZero t)⟩)
      (q := ⟨constantLoop (Y.objZero t)⟩) d
    refine ⟨@asIso _ _ _ _ d this, Iso.ext (HoPoint.arrow_injective ?_)⟩
    refine Eq.trans ?_ hg
    rw [← hd]
    exact (HoArrow.map_map _ _ (HoPoint.arrow (hZ := hA) (p := ⟨constantLoop (Y.objZero t)⟩)
      (q := ⟨constantLoop (Y.objZero t)⟩) d)).symm

/-- **The automorphisms of the constant loop are those of the identity arrow.** -/
def loopClass : Aut (⟨constantLoop (Y.objZero t)⟩ : HoPoint hA) ≃*
    Aut (hoCat.mk (Y.idHom t) : hoCat (Y.homSpace t t)) :=
  (MulEquiv.ofBijective _ (bijective_loopFunctor_mapAut t hY hA)).trans
    ((eqToIso (loopFunctor_obj t hY hA)).conjAut.trans
      ((Functor.FullyFaithful.ofFullyFaithful
        (zeroFunctor (isCompleteNFoldSegal_homSpace hY t t))).autMulEquivOfFullyFaithful _).symm)

/-- The arrow of the class of an automorphism of the constant loop is its image. -/
theorem arrow_loopClass (a : Aut (⟨constantLoop (Y.objZero t)⟩ : HoPoint hA)) :
    HoPoint.arrow
        ((zeroFunctor (isCompleteNFoldSegal_homSpace hY t t)).map (loopClass t hY hA a).hom) =
      (HoPoint.arrow a.hom).map (constSpaceMap (loopsToHom t) ≫ constMap _) := by
  have key : ∀ {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {p q : HoPoint hZ}
      (h : p = q) (u : Aut p),
      HoPoint.arrow ((eqToIso h).conjAut u).hom = HoPoint.arrow u.hom := by
    rintro Z hZ p q rfl u
    rw [Iso.conjAut_hom]
    simp [Iso.conj_apply]
  simp only [loopClass, MulEquiv.trans_apply, Functor.FullyFaithful.autMulEquivOfFullyFaithful]
  refine (congrArg HoPoint.arrow ?_).trans
    ((key (loopFunctor_obj t hY hA) ((loopFunctor t hY hA).mapAut _ a)).trans
      (HoPoint.arrow_map _ a.hom))
  exact (Functor.FullyFaithful.ofFullyFaithful
    (zeroFunctor (isCompleteNFoldSegal_homSpace hY t t))).map_preimage _

/-- The functors of points and arrows are natural in maps of spaces. -/
theorem arrow_zeroFunctor_map_hoCat_map {k : ℕ} {V V' : NUpleSimplicialSpace.{0} (k + 1)}
    (hV : IsCompleteNFoldSegal V) (hV' : IsCompleteNFoldSegal V') (G : V ⟶ V') {p q : hoCat V}
    (f : p ⟶ q) :
    HoPoint.arrow ((zeroFunctor hV').map ((hoCat.map G).map f)) =
      (HoPoint.arrow ((zeroFunctor hV).map f)).map (levelsMap G) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hV).1 f
  rw [Dualizable.arrow_zeroFunctor_map_homMk, hoCat.map_map_homMk]
  exact (Dualizable.arrow_zeroFunctor_map_homMk hV' _).trans (Dualizable.zeroArrow_objMap G a)

variable [SSet.KanComplex (Y.zeroSlice _⦋0⦌)] [SSet.KanComplex (Y'.zeroSlice _⦋0⦌)]

/-- The loops of loops at the image of an object as automorphisms of the image of the identity
arrow. -/
def sideClass (g : Y ⟶ Y') (hY' : IsCompleteNFoldSegal Y') :
    Aut (pathPoint (constantLoop (Y'.objZero (objMap g t)))) ≃*
      Aut ((hoCat.map (homSpaceMap g t t)).obj (hoCat.mk (Y.idHom t))) :=
  (loopClass (objMap g t) hY' (isSegalSpace_const _)).trans
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom g t)).symm).conjAut

/-- **The classes of loops are natural.** -/
theorem map_loopClass (g : Y ⟶ Y') (hY' : IsCompleteNFoldSegal Y')
    (a : Aut (pathPoint (constantLoop (Y.objZero t)))) :
    (hoCat.map (homSpaceMap g t t)).mapIso (loopClass t hY (isSegalSpace_const _) a) =
      sideClass t g hY'
        (loopsAut ((levelsMap g).app (op ⦋0⦌)) (objZero_objMap g t).symm a) := by
  have h' := isCompleteNFoldSegal_homSpace hY' (objMap g t) (objMap g t)
  have key : ∀ {p q : hoCat (Y'.homSpace (objMap g t) (objMap g t))} (h : p = q) (u : Aut p),
      HoPoint.arrow ((zeroFunctor h').map ((eqToIso h).conjAut u).hom) =
        HoPoint.arrow ((zeroFunctor h').map u.hom) := by
    rintro p q rfl u
    rw [Iso.conjAut_hom]
    simp [Iso.conj_apply]
  refine Iso.ext ((zeroFunctor h').map_injective (HoPoint.arrow_injective ?_))
  refine Eq.trans ?_ ((key _ _).trans (arrow_loopClass (objMap g t) hY' _ _)).symm
  refine (arrow_zeroFunctor_map_hoCat_map (isCompleteNFoldSegal_homSpace hY t t) h' _ _).trans
    ((congrArg (HoArrow.map _) (arrow_loopClass t hY _ a)).trans ?_)
  refine (HoArrow.map_map _ _ _).trans
    (Eq.trans ?_ (congrArg (HoArrow.map _) (arrow_pathsAut _ _ a)).symm)
  refine Eq.trans ?_ (HoArrow.map_map _ _ _).symm
  refine congrArg (fun w => (HoPoint.arrow a.hom).map w) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constMap_naturality _).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ constMap _) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (loopsMap_comp_loopsToHom t g).symm).trans (Functor.map_comp _ _ _)))

end FusionFieldTheory.Colour
