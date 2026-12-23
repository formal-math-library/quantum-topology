/-
Good caps over the circle of a constant colour come from the fibre over that colour.
-/
import Canon.CobordismGeneral.Values.Proofs.Base.DimensionTwo
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.RegularCurves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.RotationFixedPoint
import Canon.FusionFieldTheory.Proofs.Caps.PairsFibre
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathHom
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# The selection of a cap

Theories of the plane are pairs of a theory of bordisms without critical points of the last time
and a universal cap, and the former are theories of coloured curves. So a universal cap whose
boundary is, up to a path, the one prescribed by a theory of constant colour is the cap of a
point of the fibre over that colour, and all points of the fibre have such caps.

* `FusionFieldTheory.TwoDim.exists_regular_constantColour`: the regular theory of a constant
  colour.
* `FusionFieldTheory.TwoDim.exists_regularFibre_planeCap`: caps with their paths lift to the
  fibre of restriction to bordisms without critical points.
* `FusionFieldTheory.TwoDim.exists_vertex_constantFibre_of_cap`: **the selection**.
* `FusionFieldTheory.TwoDim.π₀_mk_cap_constantFibre`: the caps of the fibre.
* `FusionFieldTheory.TwoDim.exists_vertex_fieldsFibre_of_cap`: the selection in the fibre over
  coloured curves with continuous parameters.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow.Slices (directionSimplices regularSub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (Sub part part_mono cornerBoundary cornerBoundary_le)
open CobordismGeneral.Values (planeCap planeCapBoundary planeCapBoundary_ι)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **A regular theory of a constant colour**: a theory of bordisms without critical points of the
last time which gives on coloured curves a theory in the component of that of constant colour. -/
theorem exists_regular_constantColour (hC : IsSymmetricMonoidalComplete C)
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) :
    ∃ b : (mapSpace (regularSub (fieldStructure (frameType 2 2))).toDiagram
        (CobordismLow.Local.model C)) _⦋0⦌,
      SSet.π₀.mk ((mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C) ≫
          (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv).app (op ⦋0⦌) b) =
        SSet.π₀.mk ((constantColour C).app (op ⦋0⦌) z) := by
  obtain ⟨b₀, hb⟩ := ((Bridge.isWeakEquivalence_iff _).1
    ((isWeakEquivalence_precomp_regularCurveProduct hC).comp
      (Canon.IsWeakEquivalence.of_isIso
        (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv))).bijective_mapπ₀.2
    (SSet.π₀.mk ((constantColour C).app (op ⦋0⦌) z))
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b₀
  exact ⟨b, hb⟩

/-- **Caps with their paths lift to the fibre of restriction to regular bordisms.** -/
theorem exists_regularFibre_planeCap (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    (b : (mapSpace (regularSub (fieldStructure (frameType 2 2))).toDiagram
      (CobordismLow.Local.model C)) _⦋0⦌)
    (κ : (hoPullback (mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le))
        (CobordismLow.Local.model C))
      (SSet.const ((mapSpace.precomp (planeCapBoundary s) (CobordismLow.Local.model C)).app
        (op ⦋0⦌) b) : Δ[0] ⟶ _)) _⦋0⦌)
    (hκ : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) κ) ∈ CobordismLow.Local.capClasses hC) :
    ∃ η : (hoPullback (mapSpace.precomp (regularSub (fieldStructure (frameType 2 2))).ι
          (CobordismLow.Local.model C)) (SSet.const b : Δ[0] ⟶ _)) _⦋0⦌,
      SSet.π₀.mk ((hoPullback.map (g' := (SSet.const
          ((mapSpace.precomp (planeCapBoundary s) (CobordismLow.Local.model C)).app (op ⦋0⦌) b) :
            Δ[0] ⟶ _)) (mapSpace.precomp (planeCap s) (CobordismLow.Local.model C)) (𝟙 _)
          (mapSpace.precomp (planeCapBoundary s) (CobordismLow.Local.model C))
          (CobordismGeneral.Values.precomp_comp_precomp (planeCapBoundary_ι s))
          (by simp [SSet.const_comp])).app (op ⦋0⦌) η) =
        SSet.π₀.mk κ :=
  (CobordismGeneral.Values.isPairsForm_planeCap hC hD s).exists_fibre_vertex
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)) b κ
    (by rwa [CobordismGeneral.Values.capClasses_zero])

/-- **The selection.** Over a theory of constant colour with regular theory `b`, a universal cap
whose boundary shares a component with the one that `b` prescribes shares a component with the
cap of some point of the fibre over the constant colour. -/
theorem exists_vertex_constantFibre_of_cap (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌)
    (b : (mapSpace (regularSub (fieldStructure (frameType 2 2))).toDiagram
      (CobordismLow.Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk ((mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C) ≫
        (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv).app (op ⦋0⦌) b) =
      SSet.π₀.mk ((constantColour C).app (op ⦋0⦌) z))
    (y : (mapSpace (part CobordismLow.Local.pairCorner).toDiagram
      (CobordismLow.Local.model C)) _⦋0⦌)
    (hy : SSet.π₀.mk y ∈ CobordismLow.Local.capClasses hC)
    (hyb : SSet.π₀.mk ((mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le))
        (CobordismLow.Local.model C)).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((mapSpace.precomp (planeCapBoundary s) (CobordismLow.Local.model C)).app
        (op ⦋0⦌) b)) :
    ∃ w : (constantFibre C z) _⦋0⦌,
      SSet.π₀.mk (((Bridge.coherentNatIso (fieldBord (frameType 2 2))
          (Functor.uncurry.obj C)).hom ≫
        mapSpace.precomp (planeCap s) (CobordismLow.Local.model C)).app (op ⦋0⦌)
          ((hoPullback.fst (restrictCurves C) (SSet.const _)).app (op ⦋0⦌) w)) =
        SSet.π₀.mk y := by
  have hZ := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have : ∀ X, SSet.KanComplex (mapSpace X (CobordismLow.Local.model C)) :=
    fun X ↦ Canon.mapSpace.kanComplex hZ
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := HigherCat.Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have := HigherCat.Bridge.kanComplex_coherentNat curveSource hK
  -- the cap with a path, and its lift over `b`
  obtain ⟨p⟩ := (nonempty_hoPullback_const_const_iff _ _).2
    (nonempty_edge_of_π₀_mk_eq _ hyb)
  let bd := (mapSpace.precomp (planeCapBoundary s) (CobordismLow.Local.model C)).app (op ⦋0⦌) b
  let ι := hoPullback.map
    (f := (SSet.const ((mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le))
      (CobordismLow.Local.model C)).app (op ⦋0⦌) y) : Δ[0] ⟶ _))
    (g := (SSet.const bd : Δ[0] ⟶ _))
    (f' := mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le))
      (CobordismLow.Local.model C))
    (g' := (SSet.const bd : Δ[0] ⟶ _))
    (SSet.const y) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, SSet.const_comp]) (by simp)
  have hfst : (hoPullback.fst _ _).app (op ⦋0⦌) (ι.app (op ⦋0⦌) p) = y := by
    rw [hoPullback.map_fst_app]
    exact const_app_vertex _ _
  obtain ⟨η, hη⟩ := exists_regularFibre_planeCap hC hD s b (ι.app (op ⦋0⦌) p)
    (by rwa [hfst])
  -- its underlying theory restricts to the constant colour up to a path
  let t := (hoPullback.fst _ _).app (op ⦋0⦌) η
  have hcap : SSet.π₀.mk ((mapSpace.precomp (planeCap s)
      (CobordismLow.Local.model C)).app (op ⦋0⦌) t) = SSet.π₀.mk y := by
    have h := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hη
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hfst, hoPullback.map_fst_app] at h
    exact h
  let ψ := hoPullback.map (f := mapSpace.precomp (regularSub (fieldStructure (frameType 2 2))).ι
        (CobordismLow.Local.model C)) (g := (SSet.const b : Δ[0] ⟶ _))
      (f' := restrictCurves C)
      (g' := (SSet.const ((mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C) ≫
        (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv).app (op ⦋0⦌) b) :
          Δ[0] ⟶ _))
      (Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).inv (𝟙 _)
      (mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C) ≫
        (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv)
      (by
        rw [restrictCurves, ← Category.assoc, ← Canon.mapSpace.precomp_comp,
          regularCurveProduct_ι, Iso.comp_inv_eq, Category.assoc, Bridge.precomp_coherentNatIso,
          Iso.inv_hom_id_assoc])
      (by rw [Category.id_comp, SSet.const_comp])
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hb
  let γ := SSet.yonedaEquiv.symm e.edge
  have h₀ : (SSet.const ((mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C) ≫
      (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv).app (op ⦋0⦌) b) :
        Δ[0] ⟶ _) ≫ 𝟙 _ = intervalVertex 0 ≫ γ := by
    rw [Category.comp_id, intervalVertex_zero_comp_edge]
  have h₁ : (SSet.const ((constantColour C).app (op ⦋0⦌) z) : Δ[0] ⟶ _) ≫ 𝟙 _ =
      intervalVertex 1 ≫ γ := by
    rw [Category.comp_id, intervalVertex_one_comp_edge]
  obtain ⟨w, hw⟩ := SSet.π₀.mk_surjective
    (hoPullback.pathEquiv (restrictCurves C) γ h₀ h₁ (SSet.π₀.mk (ψ.app (op ⦋0⦌) η)))
  refine ⟨w, ?_⟩
  have h := congrArg (SSet.mapπ₀ (hoPullback.fst (restrictCurves C) γ))
    ((hoPullback.pathEquiv_eq_iff (restrictCurves C) γ h₀ h₁ _ _).1 hw.symm)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hoPullback.map_fst, hoPullback.map_fst,
    Category.comp_id, Category.comp_id, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    hoPullback.map_fst_app] at h
  rw [← SSet.mapπ₀_mk, ← h, SSet.mapπ₀_mk, NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv,
    Iso.inv_hom_id, NatTrans.id_app, id_apply]
  exact hcap

/-- **The caps of the fibre** are universal and their boundaries share a component with the one
prescribed by any regular theory of the constant colour. -/
theorem π₀_mk_cap_constantFibre (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌)
    (b : (mapSpace (regularSub (fieldStructure (frameType 2 2))).toDiagram
      (CobordismLow.Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk ((mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C) ≫
        (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv).app (op ⦋0⦌) b) =
      SSet.π₀.mk ((constantColour C).app (op ⦋0⦌) z))
    (w : (constantFibre C z) _⦋0⦌) :
    let y := ((Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).hom ≫
        mapSpace.precomp (planeCap s) (CobordismLow.Local.model C)).app (op ⦋0⦌)
          ((hoPullback.fst (restrictCurves C) (SSet.const _)).app (op ⦋0⦌) w)
    SSet.π₀.mk y ∈ CobordismLow.Local.capClasses hC ∧
      SSet.π₀.mk ((mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le))
          (CobordismLow.Local.model C)).app (op ⦋0⦌) y) =
        SSet.π₀.mk ((mapSpace.precomp (planeCapBoundary s) (CobordismLow.Local.model C)).app
          (op ⦋0⦌) b) := by
  intro y
  let t := (Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).hom.app
    (op ⦋0⦌) ((hoPullback.fst (restrictCurves C) (SSet.const _)).app (op ⦋0⦌) w)
  refine ⟨?_, ?_⟩
  · rw [← CobordismGeneral.Values.capClasses_zero]
    exact CobordismGeneral.Values.π₀_mk_planeCap_mem_capClasses hC hD s t
  have hw : SSet.π₀.mk ((restrictCurves C).app (op ⦋0⦌)
      ((hoPullback.fst (restrictCurves C) (SSet.const _)).app (op ⦋0⦌) w)) =
      SSet.π₀.mk ((constantColour C).app (op ⦋0⦌) z) :=
    (hoPullback.π₀_mk_app_fst_eq (restrictCurves C) _ w).trans
        (congrArg SSet.π₀.mk (const_app_vertex _ _))
  have ht : SSet.π₀.mk ((mapSpace.precomp (regularSub (fieldStructure (frameType 2 2))).ι
      (CobordismLow.Local.model C)).app (op ⦋0⦌) t) = SSet.π₀.mk b := by
    refine ((Bridge.isWeakEquivalence_iff _).1
      ((isWeakEquivalence_precomp_regularCurveProduct hC).comp
        (Canon.IsWeakEquivalence.of_isIso
          (Bridge.coherentNatIso curveSource
            (Functor.uncurry.obj C)).inv))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hb, ← hw, ← NatTrans.comp_app_apply, ← Category.assoc,
      ← Canon.mapSpace.precomp_comp, regularCurveProduct_ι, ← NatTrans.comp_app_apply,
      ← Category.assoc, ← Bridge.precomp_coherentNatIso, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  have h := congrArg (SSet.mapπ₀ (mapSpace.precomp (planeCapBoundary s)
    (CobordismLow.Local.model C))) ht
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    CobordismGeneral.Values.precomp_comp_precomp (planeCapBoundary_ι s)] at h
  exact h

open RotationSphere (fieldsFibre fibreComparison smoothTheory restrictFields) in
/-- **The selection in the fibre over coloured curves with continuous parameters**: the cap is
that of a point of the fibre over a theory without colours. -/
theorem exists_vertex_fieldsFibre_of_cap (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    (u : (coherentNat (CobordismLow.Slices.forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌)
    (b : (mapSpace (regularSub (fieldStructure (frameType 2 2))).toDiagram
      (CobordismLow.Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk ((mapSpace.precomp regularCurveProduct (CobordismLow.Local.model C) ≫
        (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).inv).app (op ⦋0⦌) b) =
      SSet.π₀.mk ((constantColour C).app (op ⦋0⦌) ((smoothTheory C).app (op ⦋0⦌) u)))
    (y : (mapSpace (part CobordismLow.Local.pairCorner).toDiagram
      (CobordismLow.Local.model C)) _⦋0⦌)
    (hy : SSet.π₀.mk y ∈ CobordismLow.Local.capClasses hC)
    (hyb : SSet.π₀.mk ((mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le))
        (CobordismLow.Local.model C)).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((mapSpace.precomp (planeCapBoundary s) (CobordismLow.Local.model C)).app
        (op ⦋0⦌) b)) :
    ∃ v : (fieldsFibre C u) _⦋0⦌,
      SSet.π₀.mk (((Bridge.coherentNatIso (fieldBord (frameType 2 2))
          (Functor.uncurry.obj C)).hom ≫
        mapSpace.precomp (planeCap s) (CobordismLow.Local.model C)).app (op ⦋0⦌)
          ((hoPullback.fst (restrictFields C) (SSet.const _)).app (op ⦋0⦌) v)) =
        SSet.π₀.mk y := by
  obtain ⟨w, hw⟩ := exists_vertex_constantFibre_of_cap hC hD s _ b hb y hy hyb
  obtain ⟨v₀, hv⟩ :=
    (RotationSphere.isWeakEquivalence_fibreComparison C hC u).bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v₀
  refine ⟨v, Eq.trans ?_ hw⟩
  have h := congrArg (SSet.mapπ₀ (hoPullback.fst (restrictCurves C) (SSet.const _) ≫
    (Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).hom ≫
      mapSpace.precomp (planeCap s) (CobordismLow.Local.model C))) hv
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply, fibreComparison, hoPullback.map_fst_app] at h
  exact h

end FusionFieldTheory.TwoDim
