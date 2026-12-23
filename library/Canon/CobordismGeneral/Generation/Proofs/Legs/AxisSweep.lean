import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisBirth
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChain

/-!
# Deformations of the star part by models with data along the axis

Models over each simplex times the interval, which agree on faces up to a change of coordinates,
deform the star part into the bordisms.  When their data along the axis lie in the condition and
have the slope of a birth at births, and their folds have no critical point where the given one has
none and descend where it does, the deformation keeps the classes of the star part.

## Main definitions

* `CobordismGeneral.Generation.AxisModel.comap`: models along a map of parameters.
* `CobordismGeneral.Generation.axisModelSweep`: the deformation.

## Main results

* `CobordismGeneral.Generation.IsAxisModel.family_comap`: the families of a pullback.
* `CobordismGeneral.Generation.keepsStarClasses_axisModelSweep`: it keeps the classes.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open CobordismGeneral.Sites (familyOf)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- A model along a map of parameters. -/
def AxisModel.comap (A : AxisModel P k m) (φ : C(P', P)) : AxisModel P' k m where
  grid := A.grid.comap φ
  centre := A.centre.comp φ
  left := A.left.comp φ
  right := A.right.comp φ
  coords := A.coords.comp φ
  shift z := A.shift (z.1, φ z.2)
  profile z := A.profile (z.1, φ z.2)
  form z := A.form (z.1, φ z.2)
  size := A.size
  place q := A.place (q.1, φ q.2)
  frame z := A.frame (z.1, φ z.2)
  tilt q := A.tilt (q.1, φ q.2)
  label z := A.label (z.1, φ z.2)
  colour := A.colour

/-- The conditions on a model pass to its pullbacks. -/
theorem IsAxisModel.comap {A : AxisModel P k m} (h : IsAxisModel p A) (φ : C(P', P)) :
    IsAxisModel p (A.comap φ) where
  smooth_shift := (h.smooth_shift.pullback φ.continuous).mono fun _ _ ↦ trivial
  smooth_form := (h.smooth_form.pullback φ.continuous).mono fun _ _ ↦ trivial
  continuous_frame :=
    h.continuous_frame.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  continuous_label :=
    h.continuous_label.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  frame_indep _ := h.frame_indep _
  continuous_tilt :=
    h.continuous_tilt.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  tilt_cross q := h.tilt_cross (q.1, φ q.2)
  tilt_axis q := h.tilt_axis (q.1, φ q.2)
  smooth_place := (h.smooth_place.pullback φ.continuous).mono fun _ _ ↦ trivial
  inj_place s := h.inj_place (φ s)
  imm_place q := h.imm_place (q.1, φ q.2)
  bijective s := h.bijective (φ s)
  symm z := h.symm (z.1, φ z.2)
  kernel z := h.kernel (z.1, φ z.2)
  neg z := h.neg (z.1, φ z.2)
  pos z := h.pos (z.1, φ z.2)
  fold := h.fold.comap φ
  shift_mem r hr s := h.shift_mem r hr (φ s)
  untimed r hr i s := h.untimed r hr i (φ s)
  row r hr hr' i s := h.row r hr hr' i (φ s)

/-- A change pulls back. -/
theorem IsAxisChange.comap {A A' : AxisModel P k m} {Ψ : Coord (j + 2) × P → Coord (j + 2)}
    (hΨ : IsAxisChange p A A' Ψ) (φ : C(P', P)) :
    IsAxisChange p (A.comap φ) (A'.comap φ) fun q ↦ Ψ (q.1, φ q.2) where
  smooth := (hΨ.smooth.pullback φ.continuous).mono fun _ _ ↦ trivial
  surjective s := hΨ.surjective (φ s)
  grid_eq := congrArg (fun D : MovingGrid P k ↦ D.comap φ) hΨ.grid_eq
  colour_eq := hΨ.colour_eq
  profile_eq := funext fun z ↦ congrFun hΨ.profile_eq (z.1, φ z.2)
  shift_eq := funext fun z ↦ congrFun hΨ.shift_eq (z.1, φ z.2)
  label_eq := funext fun z ↦ congrFun hΨ.label_eq (z.1, φ z.2)
  time_eq q := hΨ.time_eq (q.1, φ q.2)
  row_eq q := hΨ.row_eq (q.1, φ q.2)
  form_eq q := hΨ.form_eq (q.1, φ q.2)
  place_eq q := hΨ.place_eq (q.1, φ q.2)
  frame_eq q := hΨ.frame_eq (q.1, φ q.2)

variable [CompactSpace P] [T2Space P] [CompactSpace P'] [T2Space P'] {a : SimplexCategory}

/-- **The families of a pullback** are families of the model. -/
theorem IsAxisModel.family_comap {A : AxisModel P k m} (h : IsAxisModel p A) (φ : C(P', P))
    (g : C(Canon.TopologicalSimplex a.len, P')) :
    (h.comap φ).family g = h.family (φ.comp g) :=
  Sites.labelled_congr (h.comap φ).isPlaced _ g h.isPlaced _ (φ.comp g) (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    fun _ _ _ _ ↦ rfl

variable {Q : CriticalData (j + 2) → Prop} {d : Local.Index (j + 2)} {K : SSet.{0}}
  {A : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × unitInterval) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card}

/-- **The deformation by models which agree on faces up to a change of coordinates.** -/
def axisModelSweep (hA : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsAxisModel p (A x))
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      ∃ Ψ, IsAxisChange p ((A x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap
        (ContinuousMap.id unitInterval))) (A (K.map f x)) Ψ) :
    Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := (hA x).family (a := ⦋b⦌) w
  map_value _ x b c α w := ((hA x).family_comp_map (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map _ _ f x b w := by
    obtain ⟨Ψ, hΨ⟩ := hface f x
    exact (hΨ.family_eq ((hA x).comap _) (hA (K.map f x)) (a := ⦋b⦌) w).trans
      ((hA x).family_comap _ w)

/-- **It keeps the classes of the star part** when the data lie in the condition, with the slope
at births, and the folds keep the sign of the slope. -/
theorem keepsStarClasses_axisModelSweep (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    {A : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
      (Canon.TopologicalSimplex L.unop.len × unitInterval) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card}
    (hA : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L), IsAxisBirth p Q (A x))
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart p Q d : SSet.{0}).obj L),
      ∃ Ψ, IsAxisChange p ((A x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap
        (ContinuousMap.id unitInterval))) (A ((starPart p Q d : SSet.{0}).map f x)) Ψ)
    (hbirth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) (s),
      ∀ X ∈ spanFold (lastTwoGrid (A x).grid) (A x).profile s,
        deriv (fun Y ↦ (A x).profile (Y, s)) X = 0 → (A x).profileSecond (X, s) = 0 →
          (ofJet ((A x).axisDataAt p (X, s) 0)).IsBirthSlope (p : ℕ))
    (hrise : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) (q),
      (∀ X ∈ (starChart x).foldSet q.1, deriv (fun Y ↦ (starChart x).profile (Y, q.1)) X ≠ 0) →
        ∀ X ∈ spanFold (lastTwoGrid (A x).grid) (A x).profile q,
          deriv (fun Y ↦ (A x).profile (Y, q)) X ≠ 0)
    (hfall : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) (q),
      (∃ X ∈ (starChart x).foldSet q.1, deriv (fun Y ↦ (starChart x).profile (Y, q.1)) X < 0) →
        ∃ X ∈ spanFold (lastTwoGrid (A x).grid) (A x).profile q,
          deriv (fun Y ↦ (A x).profile (Y, q)) X < 0) :
    KeepsStarClasses (axisModelSweep (fun _ x ↦ (hA x).toIsAxisModel) hface) :=
  keepsStarClasses_of_charts hQ fun L x C b w ↦
    ⟨(hA x).hasCriticalPointsIn (a := ⦋b⦌) w hQ
        (isOpenCondition_isAllowed _).isKernelDetermined (hbirth x),
      (hA x).birthChart (a := ⦋b⦌) w, fun s ↦ by
        have eprof : (fun Y ↦ ((hA x).birthChart (a := ⦋b⦌) w).profile (Y, s)) =
            fun Y ↦ (A x).profile (Y, w s) :=
          funext fun Y ↦ (hA x).profile_birthChart (a := ⦋b⦌) w (Y, s)
        rw [eprof]
        refine ⟨fun hno X hX ↦ hrise x (w s) (fun Y hY ↦
          ((C.deriv_profile_eq (starChart x) ((starChart x).fold_congr C hY).1).trans_ne
            (hno Y ((starChart x).fold_congr C hY).1) :)) X
            (((hA x).foldSet_birthChart (a := ⦋b⦌) w s).le hX), fun ⟨Y, hY, hd⟩ ↦ ?_⟩
        obtain ⟨X, hX, hd'⟩ := hfall x (w s) ⟨Y, (C.fold_congr (starChart x) hY).1,
          (C.deriv_profile_eq (starChart x) hY).trans_lt hd⟩
        exact ⟨X, ((hA x).foldSet_birthChart (a := ⦋b⦌) w s).ge hX, hd'⟩⟩

end CobordismGeneral.Generation
