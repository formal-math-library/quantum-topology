/-
The discs of an oriented theory are not dead on surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DeadArrows

/-!
# Dead discs on surfaces

Let a property of surfaces of length one at one circle depend only on components, pass to long
edges and to folds of pairs starting in one component, and hold of a degenerate surface only at a
zero circle.  Over the lines of the two discs of an oriented theory at a circle that is not zero
no surface has the property.

## Main results

* `FusionFieldTheory.Handles.not_dead_of_rules`: the discs are not dead, for any parameters of
  lines of length one.
* `FusionFieldTheory.Handles.deadRule_fold`, `FusionFieldTheory.Handles.deadRule_degenerate`: the
  rules of surfaces as rules of their lines.
* `FusionFieldTheory.Handles.not_dead_of_disc`: **the discs are not dead on surfaces.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open Canon.Bordism CobordismGeneral.Values
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.CosliceTwo

noncomputable section

namespace FusionFieldTheory.Handles

section Rules

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {e : (C.obj (0 : ℕ)).Obj} {S : Type}
  (l : S → ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) _⦋0⦌) (D : S → Prop)
  (hsurj : ∀ ℓ, ∃ φ, SSet.π₀.mk (l φ) = SSet.π₀.mk ℓ)
  (hcongr : ∀ φ φ', SSet.π₀.mk (l φ) = SSet.π₀.mk (l φ') → (D φ ↔ D φ'))
  (htri : ∀ (T : ((unitRelHom C 1).obj (op (lineLevel ⦋2⦌))) _⦋0⦌) (φ : Fin 3 → S),
    (∀ i : Fin 3, SSet.π₀.mk (l (φ i)) = SSet.π₀.mk (((unitRelHom C 1).map
      (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ i)).op).app (op ⦋0⦌) T)) →
    D (φ 2) ∨ D (φ 0) → D (φ 1))
  (hfold : ∀ (ℓ : ((unitRelHom C 2).obj (op (lineLevel ⦋1⦌))) _⦋0⦌) (φ φ' : S),
    SSet.π₀.mk (lineStart (linePart (SegalGamma.segalMorphism 2 (0 : Fin 2)) ℓ)) =
      SSet.π₀.mk (lineStart (linePart (SegalGamma.segalMorphism 2 (1 : Fin 2)) ℓ)) →
    SSet.π₀.mk (l φ) = SSet.π₀.mk (linePart (SegalGamma.segalMorphism 2 (0 : Fin 2)) ℓ) →
    SSet.π₀.mk (l φ') = SSet.π₀.mk (linePart SegalGamma.fold ℓ) → D φ → D φ')
  (hS : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
  {x y x' : (labelHub e 1).Obj} (f : ((labelHub e 1).homSpace x y).Obj)
  (f' : ((labelHub e 1).homSpace x' x).Obj)

include hsurj hcongr htri hfold hS hd in
/-- **The discs are not dead.** With the rules of dead parameters of lines, when no parameter
over the degenerate line at the circle of the two discs is dead, none over a disc is. -/
theorem not_dead_of_rules
    (i : (hoCat.mk y : hoCat (labelHub e 1)) ≅
      hoCat.mk (unitHubLabel e))
    (i' : (hoCat.mk (unitHubLabel e) :
      hoCat (labelHub e 1)) ≅ hoCat.mk x')
    (h : SSet.π₀.mk (lineSquare (arrowLine e f)) = SSet.π₀.mk (discValue W reversedDisc))
    (h' : SSet.π₀.mk (lineSquare (arrowLine e f')) = SSet.π₀.mk (discValue W orientedDisc))
    (hnz : ∀ φ, SSet.π₀.mk (l φ) = SSet.π₀.mk (((unitRelHom C 1).map
      (lineHom (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))).op).app (op ⦋0⦌) (objLine e x)) → ¬ D φ)
    {φ : S} (hφ : SSet.π₀.mk (l φ) = SSet.π₀.mk (arrowLine e f) ∨
      SSet.π₀.mk (l φ) = SSet.π₀.mk (arrowLine e f')) : ¬ D φ := by
  intro hD
  let P : SSet.π₀ ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) → Prop :=
    fun c ↦ ∃ ψ, SSet.π₀.mk (l ψ) = c ∧ D ψ
  have hP : ∀ {ψ : S}, P (SSet.π₀.mk (l ψ)) → D ψ := fun ⟨ψ', he, h⟩ ↦
    (hcongr _ _ he).1 h
  have ht : DeadTriangles P := fun T hT ↦ by
    choose ψ hψ using fun i : Fin 3 ↦ hsurj (((unitRelHom C 1).map
      (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ i)).op).app (op ⦋0⦌) T)
    exact ⟨ψ 1, hψ 1, htri T ψ hψ (hT.imp (fun h ↦ hP ((congrArg P (hψ 2)).mpr h))
      (fun h ↦ hP ((congrArg P (hψ 0)).mpr h)))⟩
  have hf : DeadFolds P := fun ℓ hs ⟨ψ, hψ, h⟩ ↦ by
    obtain ⟨ψ', hψ'⟩ := hsurj (linePart SegalGamma.fold ℓ)
    exact ⟨ψ', hψ', hfold ℓ ψ ψ' hs hψ hψ' h⟩
  obtain ⟨ψ, hψ, hψD⟩ := dead_degenerate_of_disc (P := P) hS hd W f f' i i' h h' ht hf
    (hφ.imp (fun e' ↦ ⟨φ, e', hD⟩) (fun e' ↦ ⟨φ, e', hD⟩))
  exact hnz ψ hψ hψD

end Rules

/-- Components follow a commutative square. -/
theorem π₀_mk_app_eq_of_square {A B A' B' : SSet.{0}} {u : A ⟶ B} {v : A ⟶ A'} {u' : A' ⟶ B'}
    {w : B ⟶ B'} (sq : v ≫ u' = u ≫ w) {x : A _⦋0⦌} {y : B _⦋0⦌}
    (h : SSet.π₀.mk (u.app (op ⦋0⦌) x) = SSet.π₀.mk y) :
    SSet.π₀.mk (u'.app (op ⦋0⦌) (v.app (op ⦋0⦌) x)) = SSet.π₀.mk (w.app (op ⦋0⦌) y) :=
  (congrArg (fun φ ↦ SSet.π₀.mk (φ.app (op ⦋0⦌) x)) sq).trans (Bridge.π₀_mk_app_eq w h)

section Surfaces

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}

/-- The lines of surfaces follow changes of label. -/
theorem lineOfSurfaceAt_label {m m' : ℕ} (p : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    (a : SimplexCategory) :
    (surfacesLabel p (familyTotalLabel_unit (levels Z) p ⦋0⦌ z₀)).app (op a) ≫
        lineOfSurfaceAt z₀ m' a =
      lineOfSurfaceAt z₀ m a ≫ (relHomMap (𝟙 _) ((familyObj (levels Z)).map p)
        (familyLineUnit_comp (levels Z) p)).app (op (lineLevel a)) := by
  unfold surfacesLabel
  dsimp only [hoPullbackFunctor.map]
  exact map_lineOfPairAt p (constantSimplex_unitPointAt z₀) a _ _

/-- The line of the image of a surface is in the component of the image of its line. -/
theorem π₀_mk_line_label {m m' : ℕ} (p : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    {Φ : ((surfaces Z m (unitPointAt z₀ m)).obj (op ⦋1⦌)) _⦋0⦌}
    {ℓ : ((relHom (familyLineUnit (levels Z) m)).obj (op (lineLevel ⦋1⦌))) _⦋0⦌}
    (h : SSet.π₀.mk ((lineOfSurfaceAt z₀ m ⦋1⦌).app (op ⦋0⦌) Φ) = SSet.π₀.mk ℓ) :
    SSet.π₀.mk ((lineOfSurfaceAt z₀ m' ⦋1⦌).app (op ⦋0⦌) (SquareValues.labelSurface p Φ)) =
      SSet.π₀.mk (((relHomMap (𝟙 _) ((familyObj (levels Z)).map p)
        (familyLineUnit_comp (levels Z) p)).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ℓ) := by
  exact π₀_mk_app_eq_of_square (lineOfSurfaceAt_label (z₀ := z₀) p ⦋1⦌) h

variable {D : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌ → Prop}
  (hT : ∀ n, IsTarget ((levels Z).obj n))
  (hcongr : ∀ φ φ', SSet.π₀.mk φ = SSet.π₀.mk φ' → (D φ ↔ D φ'))

include hT hcongr in
/-- **The rule of folds as one of lines.** -/
theorem deadRule_fold
    (hfold : ∀ φ : ((surfaces Z 2 (unitPointAt z₀ 2)).obj (op ⦋1⦌)) _⦋0⦌,
      SSet.π₀.mk (surfaceStart (SquareValues.labelSurface
          (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) =
        SSet.π₀.mk (surfaceStart (SquareValues.labelSurface
          (SegalGamma.segalMorphism 2 (1 : Fin 2)) φ)) →
      D (SquareValues.labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ) →
        D (SquareValues.labelSurface SegalGamma.fold φ))
    (ℓ : ((relHom (familyLineUnit (levels Z) 2)).obj (op (lineLevel ⦋1⦌))) _⦋0⦌)
    (φ φ' : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌)
    (hs : SSet.π₀.mk (((relHom (familyLineUnit (levels Z) 1)).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌)
          (((relHomMap (𝟙 _) ((familyObj (levels Z)).map (SegalGamma.segalMorphism 2 (0 : Fin 2)))
            (familyLineUnit_comp (levels Z) _)).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ℓ)) =
      SSet.π₀.mk (((relHom (familyLineUnit (levels Z) 1)).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌)
          (((relHomMap (𝟙 _) ((familyObj (levels Z)).map (SegalGamma.segalMorphism 2 (1 : Fin 2)))
            (familyLineUnit_comp (levels Z) _)).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ℓ)))
    (hφ : SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ) =
      SSet.π₀.mk (((relHomMap (𝟙 _) ((familyObj (levels Z)).map
        (SegalGamma.segalMorphism 2 (0 : Fin 2))) (familyLineUnit_comp (levels Z) _)).app
          (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ℓ))
    (hφ' : SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ') =
      SSet.π₀.mk (((relHomMap (𝟙 _) ((familyObj (levels Z)).map SegalGamma.fold)
        (familyLineUnit_comp (levels Z) _)).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ℓ))
    (h : D φ) : D φ' := by
  obtain ⟨Φ, hΦ⟩ := SquareValues.exists_π₀_mk_line (z₀ := z₀) ⦋1⦌ hT ℓ
  have hp : ∀ p : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) (SquareValues.labelSurface p Φ)) =
        SSet.π₀.mk (((relHomMap (𝟙 _) ((familyObj (levels Z)).map p)
          (familyLineUnit_comp (levels Z) p)).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ℓ) :=
    fun p ↦ π₀_mk_line_label p hΦ
  have h₀ := SquareValues.π₀_mk_eq_of_line ⦋1⦌ hT (hφ.trans (hp _).symm)
  refine (hcongr _ _ (SquareValues.π₀_mk_eq_of_line ⦋1⦌ hT (hφ'.trans (hp _).symm))).2
    (hfold Φ ?_ ((hcongr _ _ h₀).1 h))
  exact SquareValues.π₀_mk_eq_of_line ⦋0⦌ hT
    ((SquareValues.π₀_mk_line_face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (hp _)).symm.trans
      (hs.trans (SquareValues.π₀_mk_line_face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (hp _))))

include hT hcongr in
/-- **The rule of degenerate surfaces as one of lines.** -/
theorem deadRule_degenerate
    {Zero : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌ → Prop}
    (hdeg : ∀ p, D (((surfaces Z 1 (unitPointAt z₀ 1)).map
      (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) p) → Zero p)
    {p : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌} (hnz : ¬ Zero p)
    {o : ((relHom (familyLineUnit (levels Z) 1)).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hp : SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋0⦌).app (op ⦋0⦌) p) = SSet.π₀.mk o)
    (φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌)
    (hφ : SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ) =
      SSet.π₀.mk (((relHom (familyLineUnit (levels Z) 1)).map
        (lineHom (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))).op).app (op ⦋0⦌) o)) : ¬ D φ :=
  fun h ↦ by
  have hf := π₀_mk_app_eq_of_square
    (surfaces_map_lineOfSurfaceAt z₀ 1 (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))) hp
  have he := SquareValues.π₀_mk_eq_of_line (φ := φ) ⦋1⦌ hT (hφ.trans hf.symm)
  exact hnz (hdeg p ((hcongr _ _ he).1 h))

end Surfaces

section NotDead

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {D : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌ → Prop}
  {Zero : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌ → Prop}
  (hT : ∀ n, IsTarget ((levels Z).obj n))
  (hcongr : ∀ x x', SSet.π₀.mk x = SSet.π₀.mk x' → (D x ↔ D x'))
  (htri : ∀ (ℓ : ((relHom (familyLineUnit (levels Z) 1)).obj (op (lineLevel ⦋2⦌))) _⦋0⦌)
      (φ : Fin 3 → ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌),
      (∀ i : Fin 3, SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) (φ i)) =
        SSet.π₀.mk (((relHom (familyLineUnit (levels Z) 1)).map
          (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ i)).op).app (op ⦋0⦌) ℓ)) →
      D (φ 2) ∨ D (φ 0) → D (φ 1))
  (hdeg : ∀ p, D (((surfaces Z 1 (unitPointAt z₀ 1)).map
      (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) p) → Zero p)
  (hfold : ∀ φ : ((surfaces Z 2 (unitPointAt z₀ 2)).obj (op ⦋1⦌)) _⦋0⦌,
      SSet.π₀.mk (surfaceStart (SquareValues.labelSurface
          (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) =
        SSet.π₀.mk (surfaceStart (SquareValues.labelSurface
          (SegalGamma.segalMorphism 2 (1 : Fin 2)) φ)) →
      D (SquareValues.labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ) →
        D (SquareValues.labelSurface SegalGamma.fold φ))
  (hS : IsSymmetricMonoidalComplete (familyObj (levels Z)))
  (hd : HasDuals (familyObj (levels Z)))

include hT hcongr htri hdeg hfold hS hd in
/-- **The discs are not dead on surfaces**: with the rules of dead surfaces, over the lines of
the two discs at a circle which is not zero no surface is dead. -/
theorem not_dead_of_disc (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
    {e : ((familyObj (levels Z)).obj (0 : ℕ)).Obj}
    {x y x' : (labelHub (C := familyObj (levels Z)) e 1).Obj}
    (f : ((labelHub (C := familyObj (levels Z)) e 1).homSpace x y).Obj)
    (f' : ((labelHub (C := familyObj (levels Z)) e 1).homSpace x' x).Obj)
    (i : (hoCat.mk y : hoCat (labelHub (C := familyObj (levels Z)) e 1)) ≅
      hoCat.mk (unitHubLabel (C := familyObj (levels Z)) e))
    (i' : (hoCat.mk (unitHubLabel (C := familyObj (levels Z)) e) :
          hoCat (labelHub (C := familyObj (levels Z)) e 1)) ≅ hoCat.mk x')
    (h : SSet.π₀.mk (lineSquare (C := familyObj (levels Z)) (arrowLine e f)) =
      SSet.π₀.mk (discValue W reversedDisc))
    (h' : SSet.π₀.mk (lineSquare (C := familyObj (levels Z)) (arrowLine e f')) =
      SSet.π₀.mk (discValue W orientedDisc))
    {p : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌}
    (hp : SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋0⦌).app (op ⦋0⦌) p) =
      SSet.π₀.mk (objLine (C := familyObj (levels Z)) e x))
    (hnz : ¬ Zero p)
    {φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌}
    (hφ : SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ) =
        SSet.π₀.mk (arrowLine (C := familyObj (levels Z)) e f) ∨
      SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ) =
        SSet.π₀.mk (arrowLine (C := familyObj (levels Z)) e f')) : ¬ D φ :=
  not_dead_of_rules (C := familyObj (levels Z)) (e := e)
    (l := fun φ ↦ (lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ) (D := D)
    (fun ℓ ↦ SquareValues.exists_π₀_mk_line (z₀ := z₀) ⦋1⦌ hT ℓ)
    (fun φ φ' h ↦ hcongr φ φ' (SquareValues.π₀_mk_eq_of_line ⦋1⦌ hT h)) htri
    (deadRule_fold hT hcongr hfold) hS hd W f f' i i' h h'
    (fun ψ hψ ↦ deadRule_degenerate hT hcongr hdeg hnz hp ψ hψ) hφ

end NotDead

end FusionFieldTheory.Handles
