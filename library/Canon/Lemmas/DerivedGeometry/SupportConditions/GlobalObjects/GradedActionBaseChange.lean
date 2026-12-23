/-
Base changes of graded modules with operators.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBaseChange

/-!
# Base changes of graded modules with operators

Along a map of scalars with a base change of the operators every graded module with operators has
a base change, piece by piece.

## Main results

* `DerivedGeometry.SupportConditions.GradedAction.exists_baseChange`.
* `DerivedGeometry.SupportConditions.GradedAction.Hom.comp`, the composite of two maps.
-/

open CategoryTheory

universe u

noncomputable section

namespace DerivedGeometry.SupportConditions.GradedAction

variable {C C' C'' E E' E'' : Type u} [CommRing C] [CommRing C'] [CommRing C'']
  [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C' E'] [AddCommGroup E'']
  [Module C'' E''] {F : GradedAction C E} {F' : GradedAction C' E'} {F'' : GradedAction C'' E''}
  {g : C →+* C'} {g' : C' →+* C''} {e : E →ₛₗ[g] E'} {e' : E' →ₛₗ[g'] E''}

/-- The composite of two maps of graded modules with operators. -/
def Hom.comp (f : Hom F F' g e) (f' : Hom F' F'' g' e') {h : C →+* C''} [RingHomCompTriple g g' h]
    {d : E →ₛₗ[h] E''} (hd : ∀ x, d x = e' (e x)) : Hom F F'' h d where
  app m := (f'.app m).comp (f.app m)
  app_act m x v := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, f.app_act, f'.app_act, hd]

theorem Hom.comp_app (f : Hom F F' g e) (f' : Hom F' F'' g' e') {h : C →+* C''}
    [RingHomCompTriple g g' h] {d : E →ₛₗ[h] E''} (hd : ∀ x, d x = e' (e x)) (m : ℤ)
    (v : F.obj m) : (f.comp f' hd).app m v = f'.app m (f.app m v) :=
  rfl

variable (F) in
/-- **Every graded module with operators has a base change.** -/
theorem exists_baseChange (he : g.IsBaseChangeMap e.toAddMonoidHom) :
    ∃ (F' : GradedAction C' E') (f : Hom F F' g e),
      ∀ m, g.IsBaseChangeMap (f.app m).toAddMonoidHom := by
  let obj : ℤ → ModuleCat.{u} C' := fun m => (ModuleCat.extendScalars g).obj (F.obj m)
  let u : ∀ m, F.obj m →ₛₗ[g] obj m := fun m =>
    { toFun := ((ModuleCat.extendRestrictScalarsAdj g).unit.app (F.obj m)).hom
      map_add' := map_add _
      map_smul' := fun r x =>
        ((ModuleCat.extendRestrictScalarsAdj g).unit.app (F.obj m)).hom.map_smul r x }
  have hu : ∀ m, g.IsBaseChangeMap (u m).toAddMonoidHom := fun m =>
    ModuleCat.isBaseChangeMap_tmul g (F.obj m)
  have hop : ∀ m x, ∃ a : obj m →ₗ[C'] obj (m - 2), ∀ v, a (u m v) = u (m - 2) (F.act m x v) :=
    fun m x => ((hu m).existsUnique _ ((u (m - 2)).comp (F.act m x)).toAddMonoidHom fun r v =>
      ((u (m - 2)).comp (F.act m x)).map_smulₛₗ r v).exists
  choose op hop using hop
  have hact : ∀ m, ∃ a : E' →ₗ[C'] obj m →ₗ[C'] obj (m - 2), ∀ x, a (e x) = op m x := fun m => by
    let o : E →+ (obj m →ₗ[C'] obj (m - 2)) :=
      AddMonoidHom.mk' (op m) fun x y => (hu m).hom_ext fun v => by
        change op m (x + y) (u m v) = op m x (u m v) + op m y (u m v)
        rw [hop, hop, hop, map_add, LinearMap.add_apply, map_add]
    exact (he.existsUnique _ o fun r x => (hu m).hom_ext fun v => by
      change op m (r • x) (u m v) = g r • op m x (u m v)
      rw [hop, hop, map_smul, LinearMap.smul_apply, map_smulₛₗ]).exists
  choose act hact using hact
  have hval : ∀ m x v, act m (e x) (u m v) = u (m - 2) (F.act m x v) := fun m x v => by
    rw [hact, hop]
  have hcomm : ∀ m x y,
      act (m - 2) x ∘ₗ act m y = act (m - 2) y ∘ₗ act m x := fun m => by
    have h₁ : ∀ x y, act (m - 2) (e x) ∘ₗ act m (e y) = act (m - 2) (e y) ∘ₗ act m (e x) :=
      fun x y => (hu m).hom_ext fun v => by
        change act (m - 2) (e x) (act m (e y) (u m v)) = act (m - 2) (e y) (act m (e x) (u m v))
        rw [hval, hval, hval, hval, F.act_comm]
    have h₂ : ∀ x y', act (m - 2) (e x) ∘ₗ act m y' = act (m - 2) y' ∘ₗ act m (e x) :=
      fun x y' => LinearMap.congr_fun (he.hom_ext
        (w₁ := (LinearMap.llcomp C' _ _ _ (act (m - 2) (e x))) ∘ₗ act m)
        (w₂ := (LinearMap.lcomp C' _ (act m (e x))) ∘ₗ act (m - 2)) fun y => h₁ x y) y'
    exact fun x' y' => LinearMap.congr_fun (he.hom_ext
      (w₁ := (LinearMap.lcomp C' _ (act m y')) ∘ₗ act (m - 2))
      (w₂ := (LinearMap.llcomp C' _ _ _ (act (m - 2) y')) ∘ₗ act m) fun x => h₂ x y') x'
  exact ⟨{ obj := obj, act := act, act_comm := fun m x y v => LinearMap.congr_fun (hcomm m x y) v },
    ⟨u, fun m x v => (hval m x v).symm⟩, hu⟩

end DerivedGeometry.SupportConditions.GradedAction
