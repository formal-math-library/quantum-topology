import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FlatTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QuasiIsoCartesian
import Canon.Lemmas.DerivedGeometry.SimplicialModules.UnitDetection
import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.NerveStrictSquare
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Base change of modules over strict pushouts of simplicial algebras

Over a square of simplicial algebras that is a pushout, with one side flat at every level, a
square of the family of modules with coCartesian sides out of the flat side takes a Cartesian
edge to a Cartesian edge: transport and restriction commute up to total quasi-isomorphism.

## Main results

* `DerivedGeometry.isCartesianEdge_simplicialModules_of_strictPushout`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

namespace SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- A map over a map of algebras gives an edge over that of the algebras and the constant
position. -/
theorem unit_app_mk₁_proj {A B : SimplicialObject (CommAlgCat.{u} k)}
    {X : (base k).Fiber (singleBase A)} {Y : (base k).Fiber (singleBase B)} {f : A ⟶ B}
    (h : X.1 ⟶ Y.1) [(base k).IsHomLift (pushBase f) h] :
    (simplicialModuleFamilyProj k).app _
        ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _
          (nerve.edgeMk h).edge) =
      (nerveBase k).app (op ⦋1⦌) (nerve.edgeMk.{u, u + 1}
        (C := SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) (pushBase f)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (unit_comp_proj (k := k)) (op ⦋1⦌))
    _).trans ?_
  rw [← nerveMap_base_comp]
  refine congrArg ((nerveBase k).app _) ((nerveMap_app_mk₁ (base k) h).trans ?_)
  exact ComposableArrows.ext₁ X.2 Y.2 (IsHomLift.fac' (base k) (pushBase f) h)

/-- A map over a map of algebras with a strongly cocartesian property gives a coCartesian
edge. -/
theorem isCoCartesianEdge_unit_app_mk₁ {a b : SimplicialModuleTuple k} (θ : a ⟶ b)
    {i j : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} {f : i ⟶ j}
    (hθ : (base k).IsStronglyCocartesian f θ) :
    IsCoCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _
        (ComposableArrows.mk₁ θ)) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : Quasicategory (relativeLocalization (proj k) (quasiIsoEdges k)) :=
    inferInstanceAs (Quasicategory (simplicialModuleFamily k))
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k))
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)) := by
    rw [show nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k) from
      funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x)]
    exact isLocalizationAt_relativeLocalization_unit (proj k) (quasiIsoEdges k)
  let q : simplicialModuleFamily k ⟶
      nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) :=
    simplicialModuleFamilyProj k ≫ inv (nerveBase k)
  have hLq : relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫ q = nerveMap (base k) := by
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inv (nerveBase k)) (unit_comp_proj (k := k)))).trans ?_
    rw [← nerveMap_base_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have key := isCoCartesianEdge_app_mk₁ (fun X {i} f => X.exists_isStronglyCocartesian f)
    (isStableVertical_verticalQuasiIso k) hLq hL θ (isStronglyCocartesian_map_self f θ)
  have key' := Monadicity.isCoCartesianEdge_comp_iso (p := q) (nerveBase k) key
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at key'

/-- Every module over an algebra at one position is equivalent, over the constant edge, to a
tuple with one position over the algebra. -/
theorem exists_invertibleEdge_to_unit (B : SimplicialObject (CommAlgCat.{u} k))
    (x : (simplicialModuleFamily k) _⦋0⦌)
    (hx : (simplicialModuleFamilyProj k).app _ x = fibreVertex B) :
    ∃ (Y : (base k).Fiber (singleBase B))
      (e : Edge x ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _
        (nerveEquiv.symm Y.1))),
      (simplicialModuleFamily k).IsInvertibleEdge e.edge ∧
        (simplicialModuleFamilyProj k).app _ e.edge = SimplicialObject.σ ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}) 0 (fibreVertex B) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : Quasicategory (relativeLocalization (proj k) (quasiIsoEdges k)) :=
    inferInstanceAs (Quasicategory (simplicialModuleFamily k))
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k))
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)) := by
    rw [show nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k) from
      funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x)]
    exact isLocalizationAt_relativeLocalization_unit (proj k) (quasiIsoEdges k)
  let q : simplicialModuleFamily k ⟶
      nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) :=
    simplicialModuleFamilyProj k ≫ inv (nerveBase k)
  have hLq : relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫ q = nerveMap (base k) := by
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inv (nerveBase k)) (unit_comp_proj (k := k)))).trans ?_
    rw [← nerveMap_base_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hp := fun (X : SimplicialModuleTuple k) {i} (f : (base k).obj X ⟶ i) =>
    X.exists_isStronglyCocartesian f
  have hW := isStableVertical_verticalQuasiIso k
  have := (exists_fibre_localization (E := simplicialModuleFamily k) hp hW hLq hL).1.1
  let s : (nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (singleBase B)
  have hqx : q.app _ x = s :=
    (congrArg ((inv (nerveBase k)).app _) hx).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (nerveBase k)) (op ⦋0⦌)) _)
  have : Quasicategory (fibre q (nerveEquiv.symm (singleBase B)) : SSet.{u + 1}) :=
    quasicategory_fibre q (nerveEquiv.symm (singleBase B))
  let x' : (fibre q s : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, show q.app _ x ∈ (Subcomplex.ofSimplex s).obj _ by
      rw [hqx]
      exact Subcomplex.mem_ofSimplex_obj _⟩
  obtain ⟨a, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt
    (B := (fibre q (nerveEquiv.symm (singleBase B)) : SSet.{u + 1}))
    (isLocalizationAt_fibreLift hp hW hLq hL (singleBase B)) x'
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq i.inv
  have hd' : SSet.IsInvertibleEdge _ d.edge :=
    (SSet.isInvertibleEdge_iff_isIso_homMk d).2 (by rw [hd]; exact Iso.isIso_inv i)
  refine ⟨nerveEquiv a, (d.map (fibre q s).ι).ofEq rfl ?_, ?_, ?_⟩
  · change _ = (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌) _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreLift_ι hLq (singleBase B))
      (op ⦋0⦌)) a).trans ?_
    exact congrArg ⇑(ConcreteCategory.hom
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌)))
        (ComposableArrows.ext₀ rfl)
  · obtain ⟨I⟩ := hd'
    exact ⟨(I.map (fibre q s).ι).ofEq rfl⟩
  · have h : q.app _ ((fibre q s).ι.app _ d.edge) = SimplicialObject.σ (nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) : SSet.{u + 1}) 0 s := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp q s) (op ⦋1⦌))
        _).trans ?_
      change (nerve _).map _ s = (nerve _).map _ s
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    have h' := congrArg ((nerveBase k).app _) h
    rw [σ_naturality_apply] at h'
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id (nerveBase k))).trans
        (Category.comp_id (simplicialModuleFamilyProj k)))) (op ⦋1⦌)) _).symm.trans h'

end SimplicialModuleTuple

open SimplicialModuleTuple

variable (k : Type u) [CommRing k]

/-- The levels of a pushout of simplicial algebras are pushouts of rings. -/
theorem isPushout_algebraRingMap {A B A' B' : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}
    {χ : A ⟶ A'} {ψ : B ⟶ B'} {φ' : A' ⟶ B'} (h : IsPushout φ χ ψ φ') (n : SimplexCategoryᵒᵖ) :
    IsPushout ((algebraRingMap φ).app n) ((algebraRingMap χ).app n)
      ((algebraRingMap ψ).app n) ((algebraRingMap φ').app n) :=
  (h.map ((evaluation SimplexCategoryᵒᵖ (CommAlgCat.{u} k)).obj n)).map
    ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙ Under.forget _)

variable {k}

/-- **Base change of modules over a strict pushout of simplicial algebras.** -/
theorem isCartesianEdge_simplicialModules_of_strictPushout
    (S : Fin 2 × Fin 2 ⥤ SimplicialObject (CommAlgCat.{u} k))
    (hS : IsPushout (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)))
      (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)))
      (S.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)))
      (S.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))))
    (hflat : ∀ n, ((S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).app
      n).hom.toRingHom.Flat)
    (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (fibre (simplicialModuleFamilyProj k ≫ snd _ _) (NFin.pt 1) : SSet.{u + 1}))
    (hz : z ≫ familyAt (simplicialModuleFamilyProj k) (NFin.pt 1) =
      CoherentNerve.squareNerveMap S)
    (h₀ : IsCoCartesianEdge (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
      (z.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁ : IsCoCartesianEdge (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
      (z.app _ (unitSquareEdge 0 1 1 1).edge))
    (hc : SSet.IsCartesianEdge (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
      (z.app _ (unitSquareEdge 0 0 0 1).edge)) :
    SSet.IsCartesianEdge (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
      (z.app _ (unitSquareEdge 1 0 1 1).edge) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have hp := isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)
  have := hp.1
  have sq := isPullback_familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1)
  have hq := IsCoCartesianFibration.of_isPullback sq hp
  have := hq.1
  have : Quasicategory
      (fibre (simplicialModuleFamilyProj k ≫ snd _ _) (NFin.pt 1) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  let φ := S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))
  let χ := S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide))
  let ψ := S.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide))
  let φ' := S.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))
  let t := (fibre (simplicialModuleFamilyProj k ≫ snd _ _) (NFin.pt.{u + 1} 1)).ι
  let L := relativeLocalization.unit (proj k) (quasiIsoEdges k)
  let x := z.app _ (unitSquareVertex 0 1)
  have hx : (simplicialModuleFamilyProj k).app _ (t.app _ x) = fibreVertex (S.obj (0, 1)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) x).trans
      (congrArg ⇑(ConcreteCategory.hom
          ((lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))).app (op ⦋0⦌)))
        (show (familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1)).app (op ⦋0⦌) x = _ from
          (ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋0⦌)) _).trans
            (CoherentNerve.squareNerveMap_vertex S 0 1)))
  obtain ⟨Y, e, he, hep⟩ := exists_invertibleEdge_to_unit (S.obj (0, 1)) (t.app _ x) hx
  -- the strict square of tuples
  have hsq : φ ≫ ψ = χ ≫ φ' := hS.w
  let X := (restrictTuple φ).obj Y
  have hφ := isHomLift_restrictCounit φ Y
  have hφ' := isHomLift_exchangeHom hsq Y
  have hw : pushLift χ X ≫ exchangeHom hsq Y = restrictCounit φ Y ≫ pushLift ψ Y :=
    have := isHomLift_restrictCounit_comp_pushLift hsq Y
    Functor.IsStronglyCocartesian.fac (base k) (pushBase χ) _ (g := pushBase φ') rfl _
  let T := CoherentNerve.squareOf hw
  have hχ := isStronglyCocartesian_pushLift χ X
  have hψ := isStronglyCocartesian_pushLift ψ Y
  have e₁ : ((CoherentNerve.squareNerveMap T).app _ (unitSquareEdge 0 0 1 0).edge :
      (nerve (SimplicialModuleTuple k)) _⦋1⦌) = ComposableArrows.mk₁ (pushLift χ X) :=
    (CoherentNerve.squareNerveMap_edge T 0 0 1 0 _ _).trans
      (congrArg ComposableArrows.mk₁ (CoherentNerve.squareOf_first hw _))
  have e₂ : ((CoherentNerve.squareNerveMap T).app _ (unitSquareEdge 1 0 1 1).edge :
      (nerve (SimplicialModuleTuple k)) _⦋1⦌) = ComposableArrows.mk₁ (exchangeHom hsq Y) :=
    (CoherentNerve.squareNerveMap_edge T 1 0 1 1 _ _).trans
      (congrArg ComposableArrows.mk₁ (CoherentNerve.squareOf_third hw _))
  have e₃ : ((CoherentNerve.squareNerveMap T).app _ (unitSquareEdge 0 0 0 1).edge :
      (nerve (SimplicialModuleTuple k)) _⦋1⦌) = ComposableArrows.mk₁ (restrictCounit φ Y) :=
    (CoherentNerve.squareNerveMap_edge T 0 0 0 1 _ _).trans
      (congrArg ComposableArrows.mk₁ (CoherentNerve.squareOf_second hw _))
  have e₄ : ((CoherentNerve.squareNerveMap T).app _ (unitSquareEdge 0 1 1 1).edge :
      (nerve (SimplicialModuleTuple k)) _⦋1⦌) = ComposableArrows.mk₁ (pushLift ψ Y) :=
    (CoherentNerve.squareNerveMap_edge T 0 1 1 1 _ _).trans
      (congrArg ComposableArrows.mk₁ (CoherentNerve.squareOf_fourth hw _))
  have hTS : (CoherentNerve.squareNerveMap T ≫ L) ≫ simplicialModuleFamilyProj k =
      CoherentNerve.squareNerveMap S ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    have key : ∀ (i j l m : Fin 2) (h₁ : i ≤ l) (h₂ : j ≤ m),
        (simplicialModuleFamilyProj k).app _ (L.app _
            ((CoherentNerve.squareNerveMap T).app _ (unitSquareEdge i j l m h₁ h₂).edge)) =
          (nerveBase k).app (op ⦋1⦌) (nerve.edgeMk.{u, u + 1}
            (C := SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1})
            (pushBase (S.map (homOfLE (show (i, j) ≤ (l, m) from ⟨h₁, h₂⟩))))).edge →
        ((CoherentNerve.squareNerveMap T ≫ L) ≫ simplicialModuleFamilyProj k).app _
            (unitSquareEdge i j l m h₁ h₂).edge =
          (CoherentNerve.squareNerveMap S ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))).app _
            (unitSquareEdge i j l m h₁ h₂).edge := by
      intro i j l m h₁ h₂ h
      refine h.trans (Eq.trans ?_ (congrArg ((lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))).app _)
        (CoherentNerve.squareNerveMap_edge S i j l m h₁ h₂)).symm)
      exact Prod.ext (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
        (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
    have hside₁ := key 0 0 1 0 (by decide) (by decide)
      ((congrArg (fun a => (simplicialModuleFamilyProj k).app _ (L.app _ a)) e₁).trans
        (unit_app_mk₁_proj (f := χ) (pushLift χ X)))
    have hside₂ := key 1 0 1 1 (by decide) (by decide)
      ((congrArg (fun a => (simplicialModuleFamilyProj k).app _ (L.app _ a)) e₂).trans
        (unit_app_mk₁_proj (f := φ') (exchangeHom hsq Y)))
    have hside₃ := key 0 0 0 1 (by decide) (by decide)
      ((congrArg (fun a => (simplicialModuleFamilyProj k).app _ (L.app _ a)) e₃).trans
        (unit_app_mk₁_proj (f := φ) (restrictCounit φ Y)))
    have hside₄ := key 0 1 1 1 (by decide) (by decide)
      ((congrArg (fun a => (simplicialModuleFamilyProj k).app _ (L.app _ a)) e₄).trans
        (unit_app_mk₁_proj (f := ψ) (pushLift ψ Y)))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact nerve_square_ext (congrArg ((fst _ NFin.{u + 1}).app (op ⦋1⦌)) hside₁)
        (congrArg ((fst _ NFin.{u + 1}).app (op ⦋1⦌)) hside₂)
        (congrArg ((fst _ NFin.{u + 1}).app (op ⦋1⦌)) hside₃)
        (congrArg ((fst _ NFin.{u + 1}).app (op ⦋1⦌)) hside₄)
    · exact nerve_square_ext (congrArg ((snd _ NFin.{u + 1}).app (op ⦋1⦌)) hside₁)
        (congrArg ((snd _ NFin.{u + 1}).app (op ⦋1⦌)) hside₂)
        (congrArg ((snd _ NFin.{u + 1}).app (op ⦋1⦌)) hside₃)
        (congrArg ((snd _ NFin.{u + 1}).app (op ⦋1⦌)) hside₄)
  let z' := sq.lift (CoherentNerve.squareNerveMap T ≫ L) (CoherentNerve.squareNerveMap S) hTS
  have hz't : ∀ a : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌,
      t.app _ (z'.app _ a) = L.app _ ((CoherentNerve.squareNerveMap T).app _ a) := fun a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hTS) (op ⦋1⦌)) a
  have hv : t.app _ (z'.app _ (unitSquareVertex 0 1)) = L.app (op ⦋0⦌) (nerveEquiv.symm Y.1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hTS) (op ⦋0⦌)) _).trans
      (congrArg (L.app _) (CoherentNerve.squareNerveMap_vertex T 0 1))
  -- the equivalence of the corners
  obtain ⟨n, hn, hnq⟩ := exists_app_of_isPullback sq e.edge
    (SimplicialObject.σ (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) 0
      (nerveEquiv.symm (S.obj (0, 1))))
    (hep.trans (σ_naturality_apply (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) 0 _).symm)
  have hcorner : ∀ w, (w ≫ familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1) =
      CoherentNerve.squareNerveMap S) →
      (familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1)).app _
        (w.app _ (unitSquareVertex 0 1)) = nerveEquiv.symm (S.obj (0, 1)) := fun w hw' =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hw' (op ⦋0⦌)) _).trans
      (CoherentNerve.squareNerveMap_vertex S 0 1)
  let ν : Edge x (z'.app _ (unitSquareVertex 0 1)) := Edge.mk n
    (app_ext_of_isPullback sq
      ((δ_naturality_apply t 1 n).trans ((congrArg _ hn).trans e.src_eq))
      ((δ_naturality_apply _ 1 n).trans ((congrArg _ hnq).trans
        ((δ_comp_σ_succ_apply 0 _).trans (hcorner z hz).symm))))
    (app_ext_of_isPullback sq
      ((δ_naturality_apply t 0 n).trans ((congrArg _ hn).trans (e.tgt_eq.trans hv.symm)))
      ((δ_naturality_apply _ 0 n).trans ((congrArg _ hnq).trans
        ((δ_comp_σ_self_apply 0 _).trans (hcorner z' (sq.lift_snd _ _ hTS)).symm))))
  refine hq.isCartesianEdge_of_square_of_corner (z := z) (z' := z')
    ((sq.lift_snd _ _ hTS).trans hz.symm) ν ?_ ?_ ?_ hc ?_ h₀ h₁ ?_ ?_ ?_
  · exact IsCoCartesianEdge.of_isPullback sq
      (hn.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp.1 e he)
  · exact IsCartesianEdge.of_isPullback sq
      (hn.symm ▸ isCartesianEdge_of_isInvertibleEdge hp.1 e ((isInvertibleEdge_iff_edge e).2 he))
  · exact hnq.trans (congrArg _ (hcorner z hz).symm)
  · exact IsCartesianEdge.of_isPullback sq (by
      rw [hz't, e₃]
      exact isCartesianEdge_restrictCounit φ Y)
  · exact IsCoCartesianEdge.of_isPullback sq (by
      rw [hz't, e₁]
      exact isCoCartesianEdge_unit_app_mk₁ _ hχ)
  · exact IsCoCartesianEdge.of_isPullback sq (by
      rw [hz't, e₄]
      exact isCoCartesianEdge_unit_app_mk₁ _ hψ)
  · exact IsCartesianEdge.of_isPullback sq (by
      rw [hz't, e₂]
      exact isCartesianEdge_of_isTotalQuasiIso (φ := φ') (exchangeHom hsq Y)
        (isTotalQuasiIso_exchangeHom hsq hflat (isPushout_algebraRingMap k hS) Y))

end DerivedGeometry
