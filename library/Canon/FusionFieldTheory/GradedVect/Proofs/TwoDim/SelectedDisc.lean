/-
The value on the standard disc of a theory of the plane over a theory constant on empty bordisms.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscNullTurn
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SliceEmpty
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex

/-!
# The selected theory read on the standard disc

Let a theory of the plane restrict to a theory of bordisms without critical points which is a point
on the bordisms without points and lies over a theory of curves without colours. Along
the rim of the standard disc only empty families move, so the path of boundaries is constant: the
value on the disc of the strict vertex of the fibre is the square of the theory at the disc.

* `FusionFieldTheory.RotationSphere.boundaryFamily_regularRim_eq`: the rim does not move.
* `FusionFieldTheory.TwoDim.exists_strictDiscValue_eq`: **the square.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism CobordismLow
open CobordismLow.Local (unitIndex Index Sub part boundary corep model insertParam)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFields forgetLast regularSub)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

namespace RotationSphere

open TwoDim

/-- A theory constant on bordisms without points takes one value on those over a simplex. -/
theorem strictValue_eq_of_mem_emptyPlane
    (φ : (coherentNat planeRegular.toDiagram (Functor.uncurry.obj C)) _⦋0⦌)
    {p : (mapSpace pointDiagram (model C)) _⦋0⦌}
    (hp : (mapSpace.precomp emptyPlane.ι (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) φ) =
      (mapSpace.precomp (toPoint emptyPlane.toDiagram) (model C)).app (op ⦋0⦌) p)
    (d : Local.Index 2) {L : SimplexCategoryᵒᵖ} (x y : (planeRegular.toDiagram.obj d).obj L)
    (hx : emptyPlane.Mem x) (hy : emptyPlane.Mem y) :
    (strictValue φ d).app L x = (strictValue φ d).app L y := by
  have h : ∀ z : (emptyPlane.toDiagram.obj d).obj L, (strictValue φ d).app L z.1 =
      (p.app d).app L (((toPoint emptyPlane.toDiagram).app d).app L z,
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : _ ⟶ (Δ[0] : SSet.{0})).app L z) :=
    fun z ↦ congrArg (fun q ↦ (q.app d).app L (z,
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : _ ⟶ (Δ[0] : SSet.{0})).app L z)) hp
  refine (h ⟨x, hx⟩).trans (Eq.trans ?_ (h ⟨y, hy⟩).symm)
  refine congrArg ((p.app d).app L) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

variable {S : SSet.{0}} (R : RimData S) (s₀ : S _⦋0⦌)

/-- Over a theory constant on bordisms without points the values along the rim do not move. -/
theorem boundaryFamily_regularRim_eq
    (φ : (coherentNat planeRegular.toDiagram (Functor.uncurry.obj C)) _⦋0⦌)
    {p : (mapSpace pointDiagram (model C)) _⦋0⦌}
    (hp : (mapSpace.precomp emptyPlane.ι (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) φ) =
      (mapSpace.precomp (toPoint emptyPlane.toDiagram) (model C)).app (op ⦋0⦌) p)
    (l : SimplexCategoryᵒᵖ) (t t' : (Δ[1] : SSet.{0}).obj l) :
    (lift (SSet.const s₀) (𝟙 _) ≫ boundaryFamily φ (coherentNat.pair (regularRim R).app
        (fun _ _ f ↦ (regularRim R).naturality f) (Functor.uncurry.obj C))).app l t =
      (lift (SSet.const s₀) (𝟙 _) ≫ boundaryFamily φ (coherentNat.pair (regularRim R).app
        (fun _ _ f ↦ (regularRim R).naturality f) (Functor.uncurry.obj C))).app l t' := by
  refine ((HigherCat.Bridge.coherentNatIso _ _).app l).toEquiv.injective
    (NatTrans.ext (funext fun d ↦ ?_))
  have h := fun σ ↦ pairing_strictValue (G := Functor.uncurry.obj C) (regularRim R).app
    (fun _ _ f ↦ (regularRim R).naturality f) φ l σ d
  refine (h _).trans (Eq.trans ?_ (h _).symm)
  refine SSet.hom_ext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let k := (SSet.stdSimplex.objEquiv x.2).op
  have key : ∀ (s : S.obj c) (τ τ' : (Δ[1] : SSet.{0}).obj c),
      (strictValue φ d).app c (((regularRim R).app d).app c (x.1, (s, τ))) =
        (strictValue φ d).app c (((regularRim R).app d).app c (x.1, (s, τ'))) := by
    intro s τ τ'
    by_cases hf : IsTopFace x.1.1
    · exact congrArg ((strictValue φ d).app c) (Subtype.ext
        ((R.rimValue_top hf s τ).trans (R.rimValue_top hf s τ').symm))
    · refine strictValue_eq_of_mem_emptyPlane φ hp d _ _ ?_ ?_ <;>
      · change (R.rimValue x.1.1 s _).family.total = ∅
        rw [R.rimValue_not_top hf]
        exact Rotation.total_emptyFamily _
  exact key (S.map k (S.map (l.unop.const ⦋0⦌ 0).op s₀)) ((Δ[1] : SSet.{0}).map k t)
    ((Δ[1] : SSet.{0}).map k t')

/-- So the path of boundaries is constant. -/
theorem const_regularRimPath
    (φ : (coherentNat planeRegular.toDiagram (Functor.uncurry.obj C)) _⦋0⦌)
    {p : (mapSpace pointDiagram (model C)) _⦋0⦌}
    (hp : (mapSpace.precomp emptyPlane.ι (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) φ) =
      (mapSpace.precomp (toPoint emptyPlane.toDiagram) (model C)).app (op ⦋0⦌) p) :
    (SSet.const φ : (Δ[0] : SSet.{0}) ⟶ _) ≫ regularRimPath R s₀ =
      (SSet.const φ : (Δ[0] : SSet.{0}) ⟶ _) ≫ regularRimPath R s₀ ≫ pathSpace.ev _ 0 ≫
        pathSpace.const _ := by
  let F := MonoidalClosed.uncurry
    ((SSet.const φ : (Δ[0] : SSet.{0}) ⟶ _) ≫ regularRimPath R s₀)
  apply MonoidalClosed.uncurry_injective
  rw [← Category.assoc, ← Category.assoc, pathSpace.comp_ev, pathSpace.const,
    ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]
  change F = snd _ _ ≫ pathSpace.incl _ 0 ≫ F
  have hF : F = fst _ _ ≫ lift (SSet.const s₀) (𝟙 _) ≫
      boundaryFamily φ (coherentNat.pair (regularRim R).app
        (fun _ _ f ↦ (regularRim R).naturality f) (Functor.uncurry.obj C)) := by
    simp only [F, regularRimPath, MonoidalClosed.uncurry_natural_left, rimPath,
      MonoidalClosed.uncurry_curry]
    rfl
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [hF]
  exact boundaryFamily_regularRim_eq R s₀ φ hp l _ _

end RotationSphere

namespace TwoDim

open RotationSphere

/-- **The value on the standard disc of a theory over one constant on bordisms without points** is
its square at the disc, with constant paths: the strict vertex of the fibre over the theory of
curves has this strict square as value. -/
theorem exists_strictDiscValue_eq
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    {t : fieldBord (frameType 2 2) ⟶ model C} (htg : planeRegular.ι ≫ t = g)
    (hy : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory C).app (op ⦋0⦌) u) :
    ∃ z : (pullback (squareBoundary (model C))
        (SSet.const ((circleBoundaries C u).app (op ⦋0⦌) standardCircle) : Δ[0] ⟶ _)) _⦋0⦌,
      (pullback.fst (squareBoundary (model C)) _).app (op ⦋0⦌) z =
          (unitValue (model C)).hom.app (op ⦋0⦌) (mapSpace.ofHom (discCell ≫ t)) ∧
        (discFibreEvaluation C u).app (op ⦋0⦌) (strictVertex (restrictFields C) _ hy) =
          (strictDiscValue C u).app (op ⦋0⦌) z := by
  let r : (mapSpace planeRegular.toDiagram (model C)) _⦋0⦌ := mapSpace.ofHom g
  have hempty : (mapSpace.precomp emptyPlane.ι (model C)).app (op ⦋0⦌) r =
      (mapSpace.precomp (toPoint emptyPlane.toDiagram) (model C)).app (op ⦋0⦌)
        (mapSpace.ofHom π) := by
    rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, he]
  have ht : (mapSpace.precomp planeRegular.ι (model C)).app (op ⦋0⦌) (mapSpace.ofHom t) = r := by
    rw [mapSpace.precomp_ofHom, htg]
  let t' := (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)
  have htt : (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) t' =
      mapSpace.ofHom t :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) (mapSpace.ofHom t))
      (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv_hom_id
  let φ := (coherentNat.precomp planeRegular.ι (Functor.uncurry.obj C)).app (op ⦋0⦌) t'
  have hφ : (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) φ = r :=
    (congrArg (fun f ↦ f.app (op ⦋0⦌) t')
      (Bridge.precomp_coherentNatIso planeRegular.ι (Functor.uncurry.obj C))).trans
      ((congrArg ((mapSpace.precomp planeRegular.ι (model C)).app (op ⦋0⦌)) htt).trans ht)
  let β := (boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
    (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural
      (Functor.uncurry.obj C))).app (op ⦋0⦌) standardDiscVertex
  let γ := (part (boundary 1 unitIndex)).ι
  let P := regularRimPath (C := C) discRim standardDiscVertex
  let b := baseBoundary (C := C) discRim standardDiscVertex
  let T : (Δ[0] : SSet.{0}) ⟶ _ := SSet.const t'
  let Q := T ≫ coherentNat.precomp discCell (Functor.uncurry.obj C)
  have hconst := const_regularRimPath discRim standardDiscVertex φ (hφ.symm ▸ hempty)
  have hT : T ≫ restrictFields C ≫ b = SSet.const β := by
    rw [SSet.const_comp, ← const_lift_const, SSet.const_comp]
    exact congrArg SSet.const (congrArg (b.app (op ⦋0⦌)) hy)
  have hTφ : T ≫ coherentNat.precomp planeRegular.ι (Functor.uncurry.obj C) =
      SSet.const φ := SSet.const_comp _ _
  have h₁ : (SSet.const φ : (Δ[0] : SSet.{0}) ⟶ _) ≫ P ≫ pathSpace.ev _ 0 = SSet.const β := by
    have h := congrArg (fun f ↦ f ≫ pathSpace.ev _ 1) hconst
    simp only [Category.assoc, pathSpace.const_ev, Category.comp_id] at h
    refine h.symm.trans ?_
    rw [regularRimPath_ev_one, ← hTφ, Category.assoc,
      reassoc_of% (precomp_regular_regularFields C)]
    exact hT
  have hQ : Q ≫ coherentNat.precomp γ (Functor.uncurry.obj C) = SSet.const β := by
    refine Eq.trans ?_ h₁
    rw [← hTφ, Category.assoc, regularRimPath_ev_zero discRim standardDiscVertex rfl]
    exact (Category.assoc _ _ _).trans ((congrArg (T ≫ ·) precomp_regular_discBoundary.symm).trans
      (Category.assoc _ _ _).symm)
  have hz : (Q ≫ (discSquareIso C).hom) ≫ squareBoundary (model C) =
      𝟙 _ ≫ SSet.const ((circleBoundaries C u).app (op ⦋0⦌) standardCircle) := by
    rw [Category.assoc, discSquareIso_squareBoundary, reassoc_of% hQ, SSet.const_comp,
      Category.id_comp, coherentNatIso_standardBoundary]
  let Z := pullback.lift (Q ≫ (discSquareIso C).hom) (𝟙 _) hz
  refine ⟨SSet.yonedaEquiv Z, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
    refine (congrArg SSet.yonedaEquiv (show Q ≫ (discSquareIso C).hom = SSet.const
      ((discSquareIso C).hom.app (op ⦋0⦌)
        ((coherentNat.precomp discCell (Functor.uncurry.obj C)).app (op ⦋0⦌) t')) by
      simp only [Q, T, SSet.const_comp])).trans ((SSet.yonedaEquiv_const _).trans ?_)
    rw [discSquareIso, Iso.trans_hom, NatTrans.comp_app_apply]
    refine congrArg ((unitValue (model C)).hom.app (op ⦋0⦌)) ?_
    exact (congrArg (fun f ↦ f.app (op ⦋0⦌) t')
      (Bridge.precomp_coherentNatIso discCell (Functor.uncurry.obj C))).trans
        ((congrArg ((mapSpace.precomp discCell (model C)).app (op ⦋0⦌)) htt).trans
          (mapSpace.precomp_ofHom _ _))
  rw [strictVertex, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  dsimp only [discFibreEvaluation, baseEvaluation]
  rw [fixedEndEvaluation_eq_map, hoPullback.lift_map,
    strictDiscValue, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans (congrArg (_ ≫ ·) (lift_const_rimEvaluation discRim standardDiscVertex rfl)) ?_
  rw [discValue, movedEnd, pullback.lift_fst_assoc, Category.assoc, Iso.hom_inv_id_assoc]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullback.mk_fst, Category.assoc, hoPullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, hoPullback.mk_snd, Category.assoc, hoPullback.lift_snd, hQ,
      reassoc_of% (precomp_regular_regularFields C)]
    exact hT
  · rw [Category.assoc, hoPullback.mk_path, Category.assoc, hoPullback.lift_path,
      Category.id_comp, ← Category.assoc T, hTφ, hconst, ← Category.assoc Q, hQ]
    simp only [← Category.assoc]
    exact congrArg (· ≫ pathSpace.const _) ((Category.assoc _ _ _).trans h₁)

end TwoDim

end FusionFieldTheory
