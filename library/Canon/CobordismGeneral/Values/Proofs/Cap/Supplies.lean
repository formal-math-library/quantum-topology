import Canon.CobordismGeneral.Values.Proofs.Cap.Directions
import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBase
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBottom

/-!
# The inputs of caps to the pairs of a theory and a cap

A cap in `j + 2` directions is presented on some diagram isomorphic to the cube times the corner.
The components of universal caps are those of the isomorphic ones, they are their left sides up to
contractible choice, and a theory whose left sides leave the bottom without a label has such left
sides. These are the hypotheses about caps in
`CobordismGeneral.Values.isWeakEquivalence_capPairs_of_halves`.

## Main definitions

* `CobordismGeneral.Values.presentedCaps`: universal caps on an isomorphic presentation.
* `CobordismGeneral.Values.leftSideClasses`: the components of their left sides.
* `CobordismGeneral.Values.prefixHom`: a map out of the index of a pair, with the cube in front.

## Main results

* `CobordismGeneral.Values.exists_isWeakEquivalence_presentedCaps`: caps are their left sides.
* `CobordismGeneral.Values.π₀_mk_mem_leftSideClasses`: idle theories have such left sides.
-/

open CategoryTheory MonoidalCategory Opposite Limits HigherCat HigherCat.Bridge
  CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

open CobordismGeneral.Generation (prefixIndex cubeWith)

/-- A map out of an index in two directions, with the identities of the cube in front. -/
def prefixHom : (j : ℕ) → {p : Fin 2 → SimplexCategory} → {d : Local.Index 2} →
    (Local.Index.mk 1 p ⟶ d) → (Local.Index.mk 1 (prefixIndex j p) ⟶ (lastTwo j).obj d)
  | 0, _, _, z => z
  | j + 1, _, _, z =>
    ((prefixHom j z).1,
      Quiver.Hom.op (Fin.cases (𝟙 (SimplexCategory.mk 1)) fun i ↦ (prefixHom j z).2.unop i))

open Simplicial

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- The components of universal caps, on a diagram presenting the cube times the corner. -/
def presentedCaps (hC : IsSymmetricMonoidalComplete C) {B : Local.Diagram (j + 2)}
    (β : cubePart j Local.pairCorner ⟶ B) : Set (SSet.π₀ (mapSpace B (Local.model C))) :=
  SSet.mapπ₀ (mapSpace.precomp β (Local.model C)) ⁻¹' capClasses hC

/-- The components of left sides of universal caps. -/
def leftSideClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (cubePart j Local.cornerLeft) (Local.model C))) :=
  SSet.mapπ₀ (cubeLeftSides j (Local.model C)) '' capClasses hC

/-- **Caps are their left sides.** The restriction `r` of maps out of a presentation of the cap
to the left sides is a weak equivalence from the universal caps onto their left sides. -/
theorem exists_isWeakEquivalence_presentedCaps (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) {B : Local.Diagram (j + 2)}
    (β : cubePart j Local.pairCorner ⟶ B) [IsIso β]
    {r : mapSpace B (Local.model C) ⟶ mapSpace (cubePart j Local.cornerLeft) (Local.model C)}
    (hr : r = mapSpace.precomp β (Local.model C) ≫ cubeLeftSides j (Local.model C)) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift (leftSideClasses hC)
      ((componentsSubcomplex _ (presentedCaps hC β)).ι ≫ r) h) := by
  subst hr
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have hK := fun W : Local.Diagram (j + 2) ↦ Canon.mapSpace.kanComplex hF (X := W)
  let q := mapSpace.precomp β (Local.model C)
  let P := cubeLeftSides j (Local.model C)
  let ι := (componentsSubcomplex _ (presentedCaps hC β)).ι
  have hmem : ∀ z, SSet.π₀.mk ((ι ≫ q).app (op ⦋0⦌) z) ∈ capClasses hC := fun z ↦ by
    have hz := Canon.π₀_mk_mem_of_componentsSubcomplex (presentedCaps hC β) z
    change SSet.mapπ₀ q (SSet.π₀.mk (ι.app (op ⦋0⦌) z)) ∈ capClasses hC at hz
    rw [SSet.mapπ₀_mk] at hz
    rw [NatTrans.comp_app_apply]
    exact hz
  have hb : Canon.IsWeakEquivalence q := by
    have : IsIso q := ⟨mapSpace.precomp (inv β) _, by
      rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, mapSpace.precomp_id], by
      rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, mapSpace.precomp_id]⟩
    exact .of_isIso _
  let k := componentsLift (capClasses hC) (ι ≫ q) hmem
  have hk : Canon.IsWeakEquivalence k :=
    Canon.isWeakEquivalence_componentsLift hb
      (fun _ ↦ Iff.rfl) (Canon.componentsLift_ι _ _ _)
  have h' : ∀ z, SSet.π₀.mk ((ι ≫ q ≫ P).app (op ⦋0⦌) z) ∈ leftSideClasses hC := fun z ↦ by
    refine ⟨_, hmem z, (SSet.mapπ₀_mk _ _).trans ?_⟩
    rw [← Category.assoc, NatTrans.comp_app_apply (ι ≫ q) P]
  refine ⟨h', ?_⟩
  have e : componentsLift (leftSideClasses hC) (ι ≫ q ≫ P) h' =
      k ≫ componentsImage P (capClasses hC) :=
    (cancel_mono (componentsSubcomplex _ (leftSideClasses hC)).ι).1
      ((Canon.componentsLift_ι _ _ _).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ P) (Canon.componentsLift_ι _ _ _).symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (k ≫ ·) (Canon.componentsLift_ι _ _ _).symm).trans
              (Category.assoc _ _ _).symm)))))
  rw [e]
  exact hk.comp (isWeakEquivalence_capClasses_leftSides hC hA)

/-- **Caps are their left sides, larger left sides.** The same for left sides `L` whose
restriction `q` to the cube times the left sides is a weak equivalence of maps. -/
theorem exists_isWeakEquivalence_presentedCaps_of_sides (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) {B L : Local.Diagram (j + 2)}
    (β : cubePart j Local.pairCorner ⟶ B) [IsIso β] {σ : cubePart j Local.cornerLeft ⟶ L}
    (hσ : Canon.IsWeakEquivalence (mapSpace.precomp σ (Local.model C)))
    {r : mapSpace B (Local.model C) ⟶ mapSpace L (Local.model C)}
    (hr : r ≫ mapSpace.precomp σ (Local.model C) =
      mapSpace.precomp β (Local.model C) ≫ cubeLeftSides j (Local.model C)) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift
      (SSet.mapπ₀ (mapSpace.precomp σ (Local.model C)) ⁻¹' leftSideClasses hC)
      ((componentsSubcomplex _ (presentedCaps hC β)).ι ≫ r) h) := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have := Canon.mapSpace.kanComplex hF (X := L)
  have := Canon.mapSpace.kanComplex hF (X := cubePart j Local.cornerLeft)
  obtain ⟨h, hw⟩ := exists_isWeakEquivalence_presentedCaps hC hA β hr
  have h' : ∀ z, SSet.π₀.mk
      (((componentsSubcomplex _ (presentedCaps hC β)).ι ≫ r).app (op ⦋0⦌) z) ∈
        SSet.mapπ₀ (mapSpace.precomp σ (Local.model C)) ⁻¹' leftSideClasses hC := fun z ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Category.assoc]
    exact h z
  exact ⟨h', CobordismLow.Slices.isWeakEquivalence_componentsLift_preimage hσ _
    (Category.assoc _ _ _) hw h'⟩

/-- **Idle theories have the left sides of caps.** A theory on `G`, read along `a`, has the left
sides of a universal cap when `a` sends the bottom, in the cube, to a simplex without a label. -/
theorem π₀_mk_mem_leftSideClasses (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) {G : Local.Diagram (j + 2)}
    (a : cubePart j Local.cornerLeft ⟶ G) (x : (mapSpace G (Local.model C)) _⦋0⦌)
    (g₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    {h : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)) (pairFace
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈
        Local.cornerLeft}
    (hw : ∃ w, (a.app ((lastTwo j).obj
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)))).app (op ⦋0⦌)
        (((cubeUnit j (Local.part Local.cornerLeft).toDiagram).app
          (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌)
          ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
            (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0), h⟩) =
      ((lastTwo j ⋙ G).map ((g₀, 𝟙 _) :
        Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
          Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌) w) :
    SSet.π₀.mk ((mapSpace.precomp a (Local.model C)).app (op ⦋0⦌) x) ∈ leftSideClasses hC := by
  exact mem_image_capClasses_of_idle hC hA a x g₀ (h := h) hw

/-- **Idle theories have the larger left sides of caps.** -/
theorem π₀_mk_mem_preimage_leftSideClasses (hC : IsSymmetricMonoidalComplete C)
    {L G : Local.Diagram (j + 2)} {σ : cubePart j Local.cornerLeft ⟶ L} (a : L ⟶ G)
    (x : (mapSpace G (Local.model C)) _⦋0⦌)
    (hx : SSet.π₀.mk ((mapSpace.precomp (σ ≫ a) (Local.model C)).app (op ⦋0⦌) x) ∈
      leftSideClasses hC) :
    SSet.π₀.mk ((mapSpace.precomp a (Local.model C)).app (op ⦋0⦌) x) ∈
      SSet.mapπ₀ (mapSpace.precomp σ (Local.model C)) ⁻¹' leftSideClasses hC := by
  rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← mapSpace.precomp_comp]
  exact hx

/-- A face of the relative faces, read in the last two directions, is that face with the cube in
front. -/
theorem cubeUnit_cubeSide_val {s t : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t)
    (j : ℕ) (d : Local.Index 2) (l : SimplexCategoryᵒᵖ)
    (z : ((Local.part s).toDiagram.obj d).obj l) :
    (((cubeSide hst j).app ((lastTwo j).obj d)).app l
      (((cubeUnit j (Local.part s).toDiagram).app d).app l z)).1 = prefixHom j z.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact Prod.ext (congrArg Prod.fst ih :) (Quiver.Hom.unop_inj (funext fun i ↦ by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun (congrArg (fun f ↦ f.2.unop) ih) i))

/-- **Theories with an idle bottom have the left sides of caps**, for the left sides with the
ends of the cube: the map `a` of the sides is only asked to send the cube times the bottom to a
simplex without a label. -/
theorem π₀_mk_mem_preimage_leftSideClasses_of_bottom (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) {t : LowerSet (Local.Face 1 Local.pairIndex)}
    (hst : Local.cornerLeft ≤ t) {G : Local.Diagram (j + 2)}
    (a : (Local.part (cubeWith j t Local.cornerLeft)).toDiagram ⟶ G)
    (x : (mapSpace G (Local.model C)) _⦋0⦌) (g₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (hw : ∀ h, ∃ w, (a.app ((lastTwo j).obj
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)))).app (op ⦋0⦌)
        ⟨prefixHom j (pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)), h⟩ =
      ((lastTwo j ⋙ G).map ((g₀, 𝟙 _) :
        Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
          Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌) w) :
    SSet.π₀.mk ((mapSpace.precomp a (Local.model C)).app (op ⦋0⦌) x) ∈
      SSet.mapπ₀ (mapSpace.precomp (cubeSide hst j) (Local.model C)) ⁻¹' leftSideClasses hC := by
  refine π₀_mk_mem_preimage_leftSideClasses hC a x
    (π₀_mk_mem_leftSideClasses hC hA (cubeSide hst j ≫ a) x g₀
      (h := Slices.bottom_mem_cornerLeft) ?_)
  let z : ((Local.part Local.cornerLeft).toDiagram.obj
      (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))) _⦋0⦌ :=
    ⟨_, Slices.bottom_mem_cornerLeft⟩
  let y := ((cubeSide hst j).app _).app (op ⦋0⦌)
    (((cubeUnit j (Local.part Local.cornerLeft).toDiagram).app _).app (op ⦋0⦌) z)
  have hy : y.1 = _ := cubeUnit_cubeSide_val hst j _ _ z
  obtain ⟨w, hw⟩ := hw (hy ▸ y.2)
  exact ⟨w, (congrArg _ (Subtype.ext hy)).trans hw⟩

end CobordismGeneral.Values
