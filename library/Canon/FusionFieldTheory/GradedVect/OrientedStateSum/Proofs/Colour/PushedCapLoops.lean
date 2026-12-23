/-
Loops of caps at a strict cap pushed along a map of models.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FixedCapTarget

/-!
# Loops of caps at a pushed strict cap

A strict cap of a target pushed along a map of models is the strict cap of the pushed theories,
and a family of theories of curves over the pushed one which is a point on the empty curves has
as point a lift of the pushed point. So the loops of caps along such a family are given by squares
over the pushed cap.

## Main results

* `FusionFieldTheory.Colour.strictCapPush_ofHom`: **the pushed strict cap is strict.**
* `FusionFieldTheory.Colour.exists_pushedCapLoops`: **the loops of caps over it.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (model toPoint)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

/-- There is a map of indices from the index of the disc to any index. -/
theorem nonempty_hom_discIndex (d : CobordismLow.Local.Index 2) :
    Nonempty (RotationSphere.discIndex ⟶ d) :=
  ⟨(InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl },
    Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)⟩

variable {C C' D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C') {T : SSet.{0}}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj D)) _⦋0⦌}
  {t : fieldBord (frameType 2 2) ⟶ model D}
  (ht : (restrictFields D).app (op ⦋0⦌) ((Bridge.coherentNatIso _
      (Functor.uncurry.obj D)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
    (forgetColourTheory D).app (op ⦋0⦌) u)
  (a : model D ⟶ model C')

variable (u) in
/-- The curves of a pushed strict cap. -/
abbrev pushedCurves :
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C')) _⦋0⦌ :=
  (Bridge.coherentNatIso _ _).inv.app (op ⦋0⦌) (mapSpace.ofHom (strictHom u ≫ a))

/-- Their natural map. -/
theorem strictHom_pushedCurves : strictHom (pushedCurves u a) = strictHom u ≫ a :=
  mapSpace.ofHom_injective ((ofHom_strictHom _).trans
    (Iso.inv_hom_id_app_apply (Bridge.coherentNatIso _ _) _ _))

include ht in
/-- The pushed theory of the plane restricts to them. -/
theorem restrictFields_pushed :
    (restrictFields C').app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj C')).inv.app (op ⦋0⦌) (mapSpace.ofHom (t ≫ a))) =
      (forgetColourTheory C').app (op ⦋0⦌) (pushedCurves u a) := by
  rw [restrictFields, forgetColourTheory, Bridge.precomp_eq, Bridge.precomp_eq]
  simp only [NatTrans.comp_app_apply, pushedCurves, Iso.inv_hom_id_app_apply]
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
    ← Category.assoc, ← Category.assoc, fieldProduct_comp_eq u ht]

/-- **The pushed strict cap is strict.** -/
theorem strictCapPush_ofHom :
    (fibreInclusion C' (pushedCurves u a)).app (op ⦋0⦌)
        (strictVertex (restrictFields C') _ (restrictFields_pushed ht a)) =
      (strictCapPush C' u ht).app (op ⦋0⦌) (mapSpace.ofHom a) := by
  have hy : (Bridge.coherentNatIso _ (Functor.uncurry.obj C')).inv.app (op ⦋0⦌)
      ((mapSpace.precomp t (model C')).app (op ⦋0⦌) (mapSpace.ofHom a)) =
        (Bridge.coherentNatIso _ _).inv.app (op ⦋0⦌) (mapSpace.ofHom (t ≫ a)) :=
    congrArg _ (mapSpace.precomp_ofHom t a)
  have hr : (Bridge.coherentNatIso _ (Functor.uncurry.obj C')).inv.app (op ⦋0⦌)
      ((mapSpace.precomp (strictHom u) (model C')).app (op ⦋0⦌) (mapSpace.ofHom a)) =
        pushedCurves u a :=
    congrArg _ (mapSpace.precomp_ofHom (strictHom u) a)
  unfold strictCapPush
  rw [lift_app_eq_map_strictVertex (f := restrictFields C') (g := forgetColourTheory C')
    (α := 𝟙 _) (β := 𝟙 _) (γ := 𝟙 _) (f' := restrictFields C') (g' := forgetColourTheory C')
    (by simp) (by simp) _ (mapSpace.ofHom a) _ (pushedCurves u a) (restrictFields_pushed ht a)
    hy hr (by simp) (by rw [Category.comp_id, SSet.const_comp])]
  have e : hoPullback.map (f := restrictFields C') (g := forgetColourTheory C') (𝟙 _) (𝟙 _) (𝟙 _)
      (f' := restrictFields C') (g' := forgetColourTheory C') (by simp) (by simp) = 𝟙 _ :=
    hoPullback.hom_ext (by simp) (by simp) (by simp)
  rw [e]
  rfl

variable {w : T ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)}
  {π : pointDiagram ⟶ model C} {pt : pointDiagram ⟶ model D}

/-- The point of a family over the pushed curves is a lift of the pushed point. -/
theorem point_comp_eq
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ strictHom (familyTheory w) =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ pt)
    (hw : w ≫ curveTheoriesMap Ψ = SSet.const (pushedCurves u a)) (t₀ : T _⦋0⦌) :
    π ≫ Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ) = pt ≫ a := by
  have e : Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π ≫
      Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ) =
        Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ pt ≫ a := by
    rw [← reassoc_of% hW, ← strictHom_familyTheory_postcomp, hw, strictHom_familyTheory_const,
      strictHom_pushedCurves, ← reassoc_of% hu]
    rfl
  refine NatTrans.ext (funext fun d => SSet.yonedaEquiv.injective ?_)
  obtain ⟨f⟩ := nonempty_hom_discIndex d
  let y : (emptyCurves.toDiagram.obj d ⊗ T : SSet.{0}) _⦋0⦌ :=
    (⟨emptyCurve f, mem_emptyCurves_emptyCurve f⟩, t₀)
  have key : ∀ ψ : TwoDim.pointDiagram ⟶ model C', SSet.yonedaEquiv (ψ.app d) =
      ((Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ ψ).app d).app (op ⦋0⦌) y :=
    fun ψ => congrArg ((ψ.app d).app (op ⦋0⦌))
      ((SSet.stdSimplex.obj₀Equiv (n := 0)).injective (Subsingleton.elim (α := Fin 1) _ _))
  exact (key _).trans ((congrArg (fun φ => (φ.app d).app (op ⦋0⦌) y) e).trans (key _).symm)

include ht in
/-- **The loops of caps over a pushed strict cap.** -/
theorem exists_pushedCapLoops (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ strictHom (familyTheory w) =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ pt)
    {g : planeRegular.toDiagram ⟶ model D} (htg : planeRegular.ι ≫ t = g)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ pt)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hw : w ≫ curveTheoriesMap Ψ = SSet.const (pushedCurves u a))
    (s : directionSimplices _⦋0⦌) (σ : T ⟶ ((diagramCells (model C)) _⦋1⦌) _⦋1⦌)
    (hc : σ ≫ squareColumns (diagramCells (model C)) (op ⦋1⦌) =
      lift (SSet.const (pointCell π 0 1)) (SSet.const (pointCell π 0 1)))
    (hr : σ ≫ squareRows (diagramCells (model C)) =
      lift (SSet.const (pointCell π 1 0))
        (lift (SSet.const ((topCut.app (op ⦋0⦌) (cornerSquare s)).1)) (𝟙 T) ≫
          (strictHom (familyTheory w)).app (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))))
    {s₀ : (((diagramCells (model C')) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hσ : σ ≫ squaresMap Ψ = SSet.const s₀)
    (P₁ : SSet.Edge s₀ ((idleValue (t ≫ a)).app (op ⦋0⦌) (cornerSquare s)))
    (hP₁ : (squareRim (model C')).app (op ⦋1⦌) P₁.edge =
      (Rims (model C')).σ 0 ((squareRim (model C')).app (op ⦋0⦌) s₀))
    (t₀ : T _⦋0⦌)
    {g₂ : planeRegular.toDiagram ⟶ model C} {t₂ : fieldBord (frameType 2 2) ⟶ model C}
    (htg₂ : planeRegular.ι ≫ t₂ = g₂)
    (he₂ : emptyPlane.ι ≫ g₂ = toPoint emptyPlane.toDiagram ≫ π)
    (hcut₂ : planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom (w.app (op ⦋0⦌) t₀))
    (ht₂ : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) =
      (forgetColourTheory C).app (op ⦋0⦌) (w.app (op ⦋0⦌) t₀))
    (P₂ : SSet.Edge (σ.app (op ⦋0⦌) t₀) ((idleValue t₂).app (op ⦋0⦌) (cornerSquare s)))
    (hP₂ : (squareRim (model C)).app (op ⦋1⦌) P₂.edge =
      (Rims (model C)).σ 0 ((squareRim (model C)).app (op ⦋0⦌) (σ.app (op ⦋0⦌) t₀))) :
    ∃ hw' : w ≫ curveTheoriesMap Ψ = SSet.const
        ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌)
          ((strictCapPush C' u ht).app (op ⦋0⦌) (mapSpace.ofHom a))),
      let x₁ := (strictCapPush C' u ht).app (op ⦋0⦌) (mapSpace.ofHom a)
      let φ : T ⟶ hoPullback (curveTheoriesMap Ψ) (SSet.const
          ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
            Δ[0] ⟶ _) :=
        hoPullback.lift (a := w) (b := SSet.stdSimplex.isTerminalObj₀.from T)
          (hw'.trans (SSet.comp_const _ _).symm)
      ∃ z : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌,
        (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) z = φ.app (op ⦋0⦌) t₀ ∧
          SSet.π₀.mk ((hoPullback.fst (restrictFields C) _).app (op ⦋0⦌)
              ((hoPullback.fst (capFamiliesMap Ψ) _).app (op ⦋0⦌) z)) =
            SSet.π₀.mk ((Bridge.coherentNatIso _
              (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) ∧
          ∀ e : T _⦋1⦌, (∀ i, T.δ i e = t₀) →
            ∃ b : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
              (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i b = z) ∧
                (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋1⦌) b = φ.app (op ⦋1⦌) e := by
  have hu₁ : (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌)
      ((strictCapPush C' u ht).app (op ⦋0⦌) (mapSpace.ofHom a)) = pushedCurves u a := by
    rw [← NatTrans.comp_app_apply, strictCapPush, hoPullback.lift_snd, NatTrans.comp_app_apply,
      mapSpace.precomp_ofHom]
  have hw' := hw.trans (congrArg SSet.const hu₁.symm)
  refine ⟨hw', exists_capLoops Ψ hC hD hC' hD' hW
    (g₁ := g ≫ a) (t₁ := t ≫ a) (by rw [reassoc_of% htg]) ?_ ?_ (restrictFields_pushed ht a) _
    (strictCapPush_ofHom ht a) hw' s σ hc hr hσ P₁ hP₁ t₀ htg₂ he₂ hcut₂ ht₂ P₂ hP₂⟩
  · rw [reassoc_of% he, point_comp_eq Ψ a hW hu hw t₀]
  · rw [reassoc_of% hcut, strictHom_pushedCurves]

end FusionFieldTheory.Colour
