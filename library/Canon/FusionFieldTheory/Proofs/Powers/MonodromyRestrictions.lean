/-
Monodromies of one family of arrows restricted along loops of parameters.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CircleAction
import Canon.FusionFieldTheory.Proofs.Powers.CircleMorphisms
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyDescent
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyHomSpace

/-!
# Monodromies along loops of parameters

Let a family over `S` of composable arrows between a constant arrow and a moving one be given,
and restrict it along maps of the circle to `S` with base point `s`. The composite is a family
`M` of endomorphisms of the constant arrow, and with one comparison of values at `s` the
absorptions of the monodromies of the middle arrow are the monodromies of the restrictions of `M`.
These multiply as the loops of parameters do.

* `FusionFieldTheory.exists_monodromy_restrictions`: **one family along loops.**
* `FusionFieldTheory.exists_monodromy_family_action`: **its monodromies multiply.**
* `FusionFieldTheory.exists_descent_data`: **the absorptions and monodromies of loops.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (pt arr arrFunctor zeroArrow zeroFunctor exists_arrFunctor_obj_eq)
open FusionFieldTheory.Boundary
open MonoidalClosed (pre)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {S : SSet.{0}} {s : S _⦋0⦌}

/-- A family over `S` restricted along a map has at a vertex the value at its image. -/
theorem whiskerLeft_pre_evalPower {J : Type} [SmallCategory J] (Z : J ⥤ SSet.{0})
    {K : SSet.{0}} {f : K ⟶ S} {x : K _⦋0⦌} (hf : f.app (op ⦋0⦌) x = s) :
    Functor.whiskerLeft Z (pre f) ≫ evalPower Z x = evalPower Z s := by
  subst hf
  exact NatTrans.ext (funext fun j ↦ Canon.pre_evalVertex f x (Z.obj j))

/-- Constant families restrict to constant families. -/
theorem constPower_whiskerLeft_pre {J : Type} [SmallCategory J] (Z : J ⥤ SSet.{0})
    {K : SSet.{0}} (f : K ⟶ S) :
    constPower Z S ≫ Functor.whiskerLeft Z (pre f) = constPower Z K :=
  NatTrans.ext (funext fun _ ↦ (MonoidalClosed.curry_pre_app _ _).trans
    (congrArg MonoidalClosed.curry (CartesianMonoidalCategory.whiskerRight_snd _ _)))

section Action

variable {k : ℕ} {W : NUpleSimplicialSpace.{0} (k + 1)} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]
  (hW : IsCompleteNFoldSegal W)

include hW in
/-- **Monodromies of one family multiply.** A family over `S` has along loops of parameters with
composite classes monodromies at one value which compose as the loops. -/
theorem exists_monodromy_family_action {G : Type*} [Mul G] (l : G → (Δ[1] ⟶ S))
    (hl : ∀ g i, intervalVertex i ≫ l g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (l g)) (pathArrow (l h)) (pathArrow (l (g * h))))
    (M : (powerSpace S W).Obj) :
    ∃ (c : G → (circle ⟶ S))
      (ν : G → (hoCat.mk (objMap (evalPower W s) M) ⟶ hoCat.mk (objMap (evalPower W s) M))),
      (∀ g, circleProj ≫ c g = l g) ∧ (∀ g, (c g).app (op ⦋0⦌) circleBase = s) ∧
      (∀ g, HoPoint.arrow ((zeroFunctor hW).map (ν g)) =
        (pathSpaceArrow (circleLoop (W := W.zeroSlice) ((powerSpace circle W).objZero
          (objMap (Functor.whiskerLeft W (pre (c g))) M)))).map (constMap W.zeroSlice)) ∧
      ∀ g h, ν g ≫ ν h = ν (g * h) := by
  obtain ⟨w, rfl⟩ := Canon.ihomVertex_surjective M
  let m := w ≫ W.map (toZero ((consFunctor k).obj (⦋0⦌, zeroIndex k))).op
  have hv : objMap (evalPower W s) (Canon.ihomVertex w) = w.app (op ⦋0⦌) s :=
    Canon.evalVertex_ihomVertex w s
  obtain ⟨c, a, hc, hc₀, ha, hmula⟩ :=
    exists_monodromy_action (isCompleteSegalSpace_zeroSlice hW).1 l hl hmul m
  have hP : (⟨m.app (op ⦋0⦌) s⟩ : HoPoint (isCompleteSegalSpace_zeroSlice hW).1) =
      (zeroFunctor hW).obj (hoCat.mk (objMap (evalPower W s) (Canon.ihomVertex w))) :=
    congrArg HoPoint.mk (congrArg W.objZero hv).symm
  choose ν hν using fun g ↦ (zeroFunctor hW).map_surjective
    (eqToHom hP.symm ≫ a g ≫ eqToHom hP)
  refine ⟨c, ν, hc, hc₀, fun g ↦ ?_, fun g h ↦ (zeroFunctor hW).map_injective ?_⟩
  · rw [hν, HoPoint.arrow_eqToHom_comp_comp_eqToHom, ha]
    refine congrArg (HoArrow.map _) ((arrow_circleLoop_objZero (c g ≫ w)).symm.trans ?_)
    exact congrArg (fun x ↦ pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero x))) (Canon.pre_app_ihomVertex (c g) w).symm
  · rw [(zeroFunctor hW).map_comp, hν, hν, hν, ← hmula g h]
    simp

end Action

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2 + 1)} {x y : Y.Obj}

/-- A family over `S` of arrows between constant families, restricted. -/
abbrev restrictFamily (f : circle ⟶ S) :
    (powerSpace S Y).homSpace (constObj S x) (constObj S y) ⟶ constArrows x y :=
  homSpaceMapOfEq (Functor.whiskerLeft Y (pre f))
    (congrArg (fun F ↦ objMap F x) (constPower_whiskerLeft_pre Y f))
    (congrArg (fun F ↦ objMap F y) (constPower_whiskerLeft_pre Y f))

/-- A family over `S` of arrows between constant families read at `s`. -/
abbrev familyArrowValue (s : S _⦋0⦌) :
    (powerSpace S Y).homSpace (constObj S x) (constObj S y) ⟶ Y.homSpace x y :=
  homSpaceMapOfEq (evalPower Y s) (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y)

/-- Restrictions have the value at the image of the base point. -/
theorem restrictFamily_arrowValue {f : circle ⟶ S} (hf : f.app (op ⦋0⦌) circleBase = s) :
    restrictFamily (x := x) (y := y) f ≫ arrowValue x y = familyArrowValue s :=
  have e := whiskerLeft_pre_evalPower Y hf
  have h : ∀ z : Y.Obj, objMap (Functor.whiskerLeft Y (pre f) ≫ evalPower Y circleBase)
      (constObj S z) = z := fun z ↦
    (congrArg (fun F ↦ objMap F (constObj S z)) e).trans (objMap_evalPower_constObj s z)
  (homSpaceMapOfEq_comp _ _ _ _ _ _ (h x) (h y)).symm.trans
    (homSpaceMapOfEq_congr e _ _ _ _)

/-- Constant families of arrows restrict to constant families. -/
theorem constPower_restrictFamily (f : circle ⟶ S) :
    homSpaceMap (constPower Y S) x y ≫ restrictFamily f = constArrow x y :=
  (homSpaceMapOfEq_comp (constPower Y S) _ (rfl : _ = constObj S x) (rfl : _ = constObj S y)
    _ _ (congrArg (fun F ↦ objMap F x) (constPower_whiskerLeft_pre Y f))
    (congrArg (fun F ↦ objMap F y) (constPower_whiskerLeft_pre Y f))).symm.trans
      (homSpaceMapOfEq_congr (constPower_whiskerLeft_pre Y f) _ _
        (rfl : _ = constObj circle x) (rfl : _ = constObj circle y))

/-- Constant families of arrows have their values. -/
theorem constPower_familyArrowValue (s : S _⦋0⦌) :
    homSpaceMap (constPower Y S) x y ≫ familyArrowValue s = 𝟙 (Y.homSpace x y) :=
  (congrArg (· ≫ familyArrowValue s) (constPower_powerHomSpace S Y x y).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (constPower (Y.homSpace x y) S ≫ ·)
      (powerHomSpace_evalPower S Y s x y _ _)).trans
        (NatTrans.ext (funext fun _ ↦ Canon.constantFamilyMaps_evalVertex s _))))

variable {v : (Y.homSpace x y).Obj}

/-- A family over `S` of endomorphisms of an arrow as an arrow between constant families. -/
abbrev familyEndo (M : (powerSpace S ((Y.homSpace x y).homSpace v v)).Obj) :
    (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v)
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj :=
  objMap (homSpaceMapOfEq (powerHomSpace S Y x y) (objMap_powerHomSpace_constObj S Y x y v)
    (objMap_powerHomSpace_constObj S Y x y v)) (objMap (powerHomSpace S (Y.homSpace x y) v v) M)

/-- Families of endomorphisms in spaces over named ones restrict as families do. -/
theorem objMap_powerHomSpace_pre (f : circle ⟶ S) {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1 + 1)}
    {A B : NUpleSimplicialSpace.{0} (m + 1 + 1)} (φ : powerSpace S W ⟶ A)
    (φ' : powerSpace circle W ⟶ B) (R : A ⟶ B) (e : φ ≫ R = Functor.whiskerLeft W (pre f) ≫ φ')
    {c : W.Obj} {a : A.Obj} {a' : B.Obj} (hφ : objMap φ (constObj S c) = a)
    (hR : objMap R a = a') (hφ' : objMap φ' (constObj circle c) = a')
    (M : (powerSpace S (W.homSpace c c)).Obj) :
    objMap (homSpaceMapOfEq R hR hR)
        (objMap (homSpaceMapOfEq φ hφ hφ) (objMap (powerHomSpace S W c c) M)) =
      objMap (homSpaceMapOfEq φ' hφ' hφ') (objMap (powerHomSpace circle W c c)
        (objMap (Functor.whiskerLeft (W.homSpace c c) (pre f)) M)) := by
  have hp : objMap (Functor.whiskerLeft W (pre f)) (constObj S c) = constObj circle c :=
    congrArg (fun F ↦ objMap F c) (constPower_whiskerLeft_pre W f)
  have hχ : objMap (Functor.whiskerLeft W (pre f) ≫ φ') (constObj S c) = a' :=
    (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg (objMap φ') hp).trans hφ')
  have h₁ := objMap_homSpaceMapOfEq_of_comp_eq φ R e hφ hφ hR hR hχ hχ
    (objMap (powerHomSpace S W c c) M)
  have h₂ := objMap_homSpaceMapOfEq_of_comp_eq (Functor.whiskerLeft W (pre f)) φ' rfl hp hp hφ' hφ'
    hχ hχ (objMap (powerHomSpace S W c c) M)
  have h₃ : objMap (powerHomSpace circle W c c)
      (objMap (Functor.whiskerLeft (W.homSpace c c) (pre f)) M) =
        objMap (homSpaceMapOfEq (Functor.whiskerLeft W (pre f)) hp hp)
          (objMap (powerHomSpace S W c c) M) :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      ((congrArg (fun F ↦ objMap F M) (powerHomSpace_pre f W c c hp hp)).trans
        (NatTrans.comp_app_apply _ _ _ _))
  exact h₁.trans (h₂.symm.trans (congrArg (objMap (homSpaceMapOfEq φ' hφ' hφ')) h₃).symm)

/-- Families of endomorphisms restrict as families do. -/
theorem restrictFamily_familyEndo (f : circle ⟶ S)
    (hv : objMap (restrictFamily f) (objMap (homSpaceMap (constPower Y S) x y) v) =
      objMap (constArrow x y) v)
    (M : (powerSpace S ((Y.homSpace x y).homSpace v v)).Obj) :
    objMap (homSpaceMapOfEq (restrictFamily f) hv hv) (familyEndo M) =
      familyArrow (powerHomSpace circle Y x y) (constArrow x y)
        (constPower_powerHomSpace circle Y x y)
        (objMap (Functor.whiskerLeft ((Y.homSpace x y).homSpace v v) (pre f)) M) :=
  objMap_powerHomSpace_pre f (powerHomSpace S Y x y) (powerHomSpace circle Y x y) (restrictFamily f)
    (powerHomSpace_pre f Y x y _ _).symm (objMap_powerHomSpace_constObj S Y x y v) hv
    (objMap_map_constObj (powerHomSpace circle Y x y) (constArrow x y)
      (constPower_powerHomSpace circle Y x y) v) M

/-- Every such arrow is a family of endomorphisms. -/
theorem exists_familyEndo_eq
    (P : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v)
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj) :
    ∃ M, familyEndo M = P := by
  have := isIso_homSpaceMapOfEq (powerHomSpace S Y x y) (objMap_powerHomSpace_constObj S Y x y v)
    (objMap_powerHomSpace_constObj S Y x y v)
  let ψ := powerHomSpace S (Y.homSpace x y) v v ≫ homSpaceMapOfEq (powerHomSpace S Y x y)
    (objMap_powerHomSpace_constObj S Y x y v) (objMap_powerHomSpace_constObj S Y x y v)
  refine ⟨objMap (inv ψ) P, ?_⟩
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans ((NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun F ↦ objMap F P) (IsIso.inv_hom_id ψ)))

/-- The value at `s` of a family of endomorphisms. -/
theorem familyEndo_value (M : (powerSpace S ((Y.homSpace x y).homSpace v v)).Obj) :
    objMap (homSpaceMapOfEq (familyArrowValue s)
      (objMap_const _ _ (constPower_familyArrowValue s) v)
      (objMap_const _ _ (constPower_familyArrowValue s) v)) (familyEndo M) =
        objMap (evalPower ((Y.homSpace x y).homSpace v v) s) M :=
  (objMap_homSpaceMapOfEq_of_comp_eq (powerHomSpace S Y x y) (familyArrowValue s)
      (powerHomSpace_evalPower S Y s x y _ _) _ _ _ _
      (objMap_evalPower_constObj s v) (objMap_evalPower_constObj s v) _).trans
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun F ↦ objMap F M)
        (powerHomSpace_evalPower S (Y.homSpace x y) s v v _ _)))

variable [SSet.KanComplex ((Y.homSpace x y).zeroSlice _⦋0⦌)]
  [SSet.KanComplex (((Y.homSpace x y).homSpace v v).zeroSlice _⦋0⦌)]

/-- **One family along loops.** The composite of two arrows of families over `S` between a
constant arrow and `b` is a family `M`; with one comparison `ζ₀` of values at `s`, each absorption
of the monodromy of `b` along a loop is the monodromy of the restriction of `M` conjugated. -/
theorem exists_monodromy_restrictions (hY : IsCompleteNFoldSegal Y)
    (hYS : IsCompleteNFoldSegal (powerSpace S Y))
    (hYc : IsCompleteNFoldSegal (powerSpace circle Y)) {I : Type*} (f : I → (circle ⟶ S))
    (hf : ∀ i, (f i).app (op ⦋0⦌) circleBase = s)
    {b : ((powerSpace S Y).homSpace (constObj S x) (constObj S y)).Obj}
    {a : I → ((Y.homSpace x y).homSpace (objMap (familyArrowValue s) b)
      (objMap (familyArrowValue s) b)).Obj}
    (ha : ∀ i, zeroArrow (a i) = (pathSpaceArrow (L := (Y.homSpace x y).zeroSlice _⦋0⦌)
      ((pathUple (Y.homSpace x y)).objZero (objMap (restrictArrows x y)
        (objMap (restrictFamily (f i)) b)))).map (constMap (Y.homSpace x y).zeroSlice))
    (u : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v) b).Obj)
    (u' : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace b
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj) :
    ∃ (M : (powerSpace S ((Y.homSpace x y).homSpace v v)).Obj)
      (ζ₀ : arr (isCompleteNFoldSegal_homSpace hY x y)
          (objMap (evalPower ((Y.homSpace x y).homSpace v v) s) M) ≅
        arr (isCompleteNFoldSegal_homSpace hY x y) (valueOut
            (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
            (homSpaceMap (constPower Y S) x y)
            (familyArrowValue s) (constPower_familyArrowValue s) u) ≫
          arr (isCompleteNFoldSegal_homSpace hY x y) (valueIn
              (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
              (homSpaceMap (constPower Y S) x y)
              (familyArrowValue s) (constPower_familyArrowValue s) u')),
      ∀ i, hoCat.homMk (familyArrow (powerHomSpace circle Y x y) (constArrow x y)
              (constPower_powerHomSpace circle Y x y)
              (objMap (Functor.whiskerLeft ((Y.homSpace x y).homSpace v v) (pre (f i))) M)) =
          hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily (f i))
              (objMap_restriction_const (constArrow x y) (homSpaceMap (constPower Y S) x y)
                (fun i ↦ restrictFamily (f i)) (fun i ↦ constPower_restrictFamily (f i)) i v)
              rfl) u) ≫
            hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily (f i)) rfl
              (objMap_restriction_const (constArrow x y) (homSpaceMap (constPower Y S) x y)
                (fun i ↦ restrictFamily (f i)) (fun i ↦ constPower_restrictFamily (f i)) i v)) u') ∧
        ∃ (φu : arr (isCompleteNFoldSegal_homSpace hY x y)
              (valueOut (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
                (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
                (constPower_familyArrowValue s) u) ≫
            arr (isCompleteNFoldSegal_homSpace hY x y) (a i) ≅
          arr (isCompleteNFoldSegal_homSpace hY x y) (valueOut
              (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
              (homSpaceMap (constPower Y S) x y)
              (familyArrowValue s) (constPower_familyArrowValue s) u))
          (ψu : arr (isCompleteNFoldSegal_homSpace hY x y)
              (valueIn (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
                (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
                (constPower_familyArrowValue s) u') ≅
            arr (isCompleteNFoldSegal_homSpace hY x y) (a i) ≫
              arr (isCompleteNFoldSegal_homSpace hY x y)
                (valueIn (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
                  (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
                  (constPower_familyArrowValue s) u')),
          ∀ ν : hoCat.mk (objMap (evalPower ((Y.homSpace x y).homSpace v v) s) M) ⟶ _,
            HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace
                (isCompleteNFoldSegal_homSpace hY x y) v v)).map ν) =
              (pathSpaceArrow (circleLoop (W := ((Y.homSpace x y).homSpace v v).zeroSlice)
                ((powerSpace circle ((Y.homSpace x y).homSpace v v)).objZero
                  (objMap (Functor.whiskerLeft ((Y.homSpace x y).homSpace v v) (pre (f i)))
                    M)))).map
                    (constMap ((Y.homSpace x y).homSpace v v).zeroSlice) →
            absorption φu ψu =
              ζ₀.inv ≫ (arrFunctor (isCompleteNFoldSegal_homSpace hY x y) v v).map ν ≫ ζ₀.hom := by
  let hX := isCompleteNFoldSegal_homSpace hY x y
  let hXS := isCompleteNFoldSegal_homSpace hYS (constObj S x) (constObj S y)
  let hXK := isCompleteNFoldSegal_homSpace hYc (constObj circle x) (constObj circle y)
  obtain ⟨P, hP⟩ := exists_arrFunctor_obj_eq hXS _ _ (arr hXS u ≫ arr hXS u')
  obtain ⟨M, hM⟩ := exists_familyEndo_eq P
  obtain ⟨ζ₀, h⟩ := exists_monodromy_descent hX hXK (powerHomSpace circle Y x y) (arrowValue x y)
    (constArrow x y) (powerHomSpace_evalPower circle Y circleBase x y _ _)
    (constPower_powerHomSpace circle Y x y) (constArrow_arrowValue x y) hXS (familyArrowValue s)
    (homSpaceMap (constPower Y S) x y) (constPower_familyArrowValue s)
    (fun i ↦ restrictFamily (f i)) (fun i ↦ restrictFamily_arrowValue (hf i))
    (fun i ↦ constPower_restrictFamily (f i)) ha u u' (familyEndo M)
    (eqToIso ((congrArg (arr hXS) hM).trans hP))
    (fun i ↦ objMap (Functor.whiskerLeft ((Y.homSpace x y).homSpace v v) (pre (f i))) M)
    (fun i ↦ restrictFamily_familyEndo (f i) _ M)
  refine ⟨M, (eqToIso (congrArg (arr hX) (familyEndo_value M))).symm ≪≫ ζ₀, fun i ↦ ?_⟩
  obtain ⟨hi, -, φu, ψu, hν⟩ := h i
  refine ⟨hi, φu, ψu, fun ν hν' ↦ ?_⟩
  have e := congrArg hoCat.mk (familyEndo_value (s := s) M)
  refine (hν (eqToHom e ≫ ν ≫ eqToHom e.symm) ?_).trans ?_
  · simpa [eqToHom_map, HoPoint.arrow_eqToHom_comp_comp_eqToHom] using hν'
  · simp [eqToHom_map, arr]

/-- Maps out of the circle are their loops. -/
theorem circle_hom_ext {K : SSet.{0}} {a b : circle ⟶ K}
    (h : circleProj ≫ a = circleProj ≫ b) : a = b :=
  Limits.pushout.hom_ext h (by
    rw [inr_eq_vertex_circleProj]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm))

/-- **The data of the descent along loops.** For loops of parameters with composite classes, the
restrictions of one family of composites have monodromies `ν` which multiply, and with one
comparison `ζ₀` the absorptions of the middle monodromies are these conjugated. -/
theorem exists_descent_data (hY : IsCompleteNFoldSegal Y)
    (hYS : IsCompleteNFoldSegal (powerSpace S Y))
    (hYc : IsCompleteNFoldSegal (powerSpace circle Y)) {G : Type*} [Mul G] (f : G → (circle ⟶ S))
    (hf : ∀ g, (f g).app (op ⦋0⦌) circleBase = s)
    (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ f g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ f g)) (pathArrow (circleProj ≫ f h))
      (pathArrow (circleProj ≫ f (g * h))))
    {b : ((powerSpace S Y).homSpace (constObj S x) (constObj S y)).Obj}
    {a : G → ((Y.homSpace x y).homSpace (objMap (familyArrowValue s) b)
      (objMap (familyArrowValue s) b)).Obj}
    (ha : ∀ g, zeroArrow (a g) = (pathSpaceArrow (L := (Y.homSpace x y).zeroSlice _⦋0⦌)
      ((pathUple (Y.homSpace x y)).objZero (objMap (restrictArrows x y)
        (objMap (restrictFamily (f g)) b)))).map (constMap (Y.homSpace x y).zeroSlice))
    (u : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v) b).Obj)
    (u' : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace b
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj) :
    ∃ (z : ((Y.homSpace x y).homSpace v v).Obj) (ν : G → (hoCat.mk z ⟶ hoCat.mk z))
      (m : G → (powerSpace circle ((Y.homSpace x y).homSpace v v)).Obj)
      (ζ₀ : arr (isCompleteNFoldSegal_homSpace hY x y) z ≅
        arr (isCompleteNFoldSegal_homSpace hY x y) (valueOut
            (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
            (homSpaceMap (constPower Y S) x y)
            (familyArrowValue s) (constPower_familyArrowValue s) u) ≫
          arr (isCompleteNFoldSegal_homSpace hY x y) (valueIn
              (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
              (homSpaceMap (constPower Y S) x y)
              (familyArrowValue s) (constPower_familyArrowValue s) u'))
      (φ : ∀ g, arr (isCompleteNFoldSegal_homSpace hY x y)
            (valueOut (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
              (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
              (constPower_familyArrowValue s) u) ≫
          arr (isCompleteNFoldSegal_homSpace hY x y) (a g) ≅
        arr (isCompleteNFoldSegal_homSpace hY x y) (valueOut
            (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
            (homSpaceMap (constPower Y S) x y)
            (familyArrowValue s) (constPower_familyArrowValue s) u))
      (ψ : ∀ g, arr (isCompleteNFoldSegal_homSpace hY x y)
            (valueIn (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
              (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
              (constPower_familyArrowValue s) u') ≅
          arr (isCompleteNFoldSegal_homSpace hY x y) (a g) ≫
        arr (isCompleteNFoldSegal_homSpace hY x y) (valueIn
            (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
            (homSpaceMap (constPower Y S) x y)
            (familyArrowValue s) (constPower_familyArrowValue s) u')),
      (∀ g h, ν g ≫ ν h = ν (g * h)) ∧
      (∀ g, objMap (evalPower ((Y.homSpace x y).homSpace v v) circleBase) (m g) = z ∧
        HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace
            (isCompleteNFoldSegal_homSpace hY x y) v v)).map (ν g)) =
          (pathSpaceArrow (circleLoop (W := ((Y.homSpace x y).homSpace v v).zeroSlice)
            ((powerSpace circle ((Y.homSpace x y).homSpace v v)).objZero (m g)))).map
              (constMap ((Y.homSpace x y).homSpace v v).zeroSlice) ∧
        hoCat.homMk (familyArrow (powerHomSpace circle Y x y) (constArrow x y)
              (constPower_powerHomSpace circle Y x y) (m g)) =
          hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily (f g))
              (objMap_restriction_const (constArrow x y) (homSpaceMap (constPower Y S) x y)
                (fun i ↦ restrictFamily (f i)) (fun i ↦ constPower_restrictFamily (f i)) g v)
              rfl) u) ≫
            hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily (f g)) rfl
              (objMap_restriction_const (constArrow x y) (homSpaceMap (constPower Y S) x y)
                (fun i ↦ restrictFamily (f i)) (fun i ↦ constPower_restrictFamily (f i)) g v))
              u')) ∧
      ∀ g, absorption (φ g) (ψ g) =
        ζ₀.inv ≫ (arrFunctor (isCompleteNFoldSegal_homSpace hY x y) v v).map (ν g) ≫ ζ₀.hom := by
  obtain ⟨M, ζ₀, h⟩ := exists_monodromy_restrictions hY hYS hYc f hf ha u u'
  choose e φ ψ hD using h
  obtain ⟨c, ν, hc, -, hν, hmulν⟩ := exists_monodromy_family_action
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hY x y) v v)
    (fun g ↦ circleProj ≫ f g) hl hmul M
  obtain rfl : c = f := funext fun g ↦ circle_hom_ext (hc g)
  exact ⟨_, ν, fun g ↦ objMap (Functor.whiskerLeft _ (pre (c g))) M, ζ₀, φ, ψ, hmulν,
    fun g ↦ ⟨congrArg (fun F ↦ objMap F M) (whiskerLeft_pre_evalPower _ (hf g)), hν g, e g⟩,
    fun g ↦ hD g (ν g) (hν g)⟩

end FusionFieldTheory
