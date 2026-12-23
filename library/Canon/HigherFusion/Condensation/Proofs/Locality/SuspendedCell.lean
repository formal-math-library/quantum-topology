import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherFusion.Condensation.CellShapeLocal

/-!
# The cell suspends the representable

The suspension of the representable of `l` is the representable of `(1, l)` with its two faces
collapsed to points. So into a diagram whose levels `(0, l)` are those of the objects the maps
out of the suspension are the simplices of the level `(1, l)`.

## Main results

* `HigherFusion.Condensation.isPushout_suspendedCell`
* `HigherFusion.Condensation.isWeakEquivalence_precomp_suspendedCell`
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} (l : Fin n → SimplexCategory)

/-- The multi-index `(1, l)`. -/
abbrev arrowIndex : Fin (n + 1) → SimplexCategory :=
  (consFunctor n).obj (⦋1⦌, l)

/-- The representable of `(1, l)` onto the suspension of the representable of `l`. -/
def suspendedCell :
    representable.{u} (arrowIndex l) ⟶ suspension.obj (representable.{u} l) :=
  representable.desc (((suspensionEdge (representable.{u} l)).app (op l)).app (op ⦋0⦌)
    (representableGenerator l))

/-- The first entry of a simplex of the representable of `(1, l)`. -/
abbrev firstEntry {m : Fin (n + 1) → SimplexCategory} (g : m ⟶ arrowIndex l) : m 0 ⟶ ⦋1⦌ :=
  g 0

/-- The value of the map at a simplex. -/
theorem suspendedCell_app {m : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {j : SimplexCategoryᵒᵖ}
    (f : ULift.{u} (m.unop ⟶ arrowIndex l)) :
    (((suspendedCell l).app m).app j f).1.1.down = f.down 0 ∧
      (((suspendedCell l).app m).app j f).1.2 =
        if IsConstantMap (firstEntry l f.down) then none
        else some (⟨restHom f.down⟩ : ULift.{u} (restIndex m.unop ⟶ l)) := by
  have h₁ : firstEntry l f.down ≫ 𝟙 ⦋1⦌ = firstEntry l f.down := Category.comp_id _
  have h₂ : restHom f.down ≫ 𝟙 l = restHom f.down := Category.comp_id _
  refine ⟨h₁, ?_⟩
  change (if IsConstantMap (firstEntry l f.down ≫ 𝟙 ⦋1⦌) then none
    else some (ULift.up (restHom f.down ≫ 𝟙 l))).map _ = _
  rcases em (IsConstantMap (firstEntry l f.down)) with h | h
  · exact (congrArg (Option.map _) (if_pos (by rwa [h₁]))).trans (if_pos h).symm
  · refine ((congrArg (Option.map _) (if_neg fun h' => h (by rwa [h₁] at h'))).trans ?_).trans
      (if_neg h).symm
    rw [h₂]
    rfl

/-- The two objects of the suspension, as a map out of the two points. -/
def suspendedEnds :
    (vertexPoints.{u} n).obj (arrowIndex l) ⟶ suspension.obj (representable.{u} l) where
  app m :=
    { app := fun _ => ↾fun v =>
        ⟨(⟨SimplexCategory.const (m.unop 0) ⦋1⦌
          (ULift.down (α := Fin 2) v)⟩, none), iff_of_true rfl rfl⟩
      naturality := fun _ _ _ => by
        ext v
        exact SuspensionSimplex.ext_of_isConstantMap rfl rfl }
  naturality _ _ _ := by
    ext j v
    exact SuspensionSimplex.ext_of_isConstantMap rfl rfl

/-- A map with constant first entry is constant in the sense of the suspension, and conversely. -/
theorem mem_firstConstant_iff {m : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (f : ULift.{u} (m.unop ⟶ arrowIndex l)) :
    f ∈ (firstConstantPresheaf.{u} (arrowIndex l)).obj m ↔ IsConstantMap (f.down 0) := by
  refine ⟨fun h => (h (Fin.last _)).symm, fun h i => ?_⟩
  exact le_antisymm (h.symm ▸ (f.down 0).toOrderHom.monotone (Fin.le_last i))
    ((f.down 0).toOrderHom.monotone (Fin.zero_le i))

/-- **The suspension of a representable.** It is the representable of `(1, l)` with the two faces
collapsed to points. -/
theorem isPushout_suspendedCell :
    IsPushout ((vertexFacesι.{u} n).app (arrowIndex l))
      ((vertexFacesCollapse.{u} n).app (arrowIndex l)) (suspendedCell l) (suspendedEnds l) := by
  have hw : ∀ {m : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {j : SimplexCategoryᵒᵖ}
      (f : ULift.{u} (m.unop ⟶ arrowIndex l)), IsConstantMap (f.down 0) →
      ((suspendedCell l).app m).app j f = ((suspendedEnds l).app m).app j
        (⟨(f.down 0).toOrderHom 0⟩ : ULift.{u} (Fin 2)) := fun {m j} f hf => by
    refine SuspensionSimplex.ext ((suspendedCell_app l f).1.trans ?_)
      ((suspendedCell_app l f).2.trans (if_pos hf))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    exact ((mem_firstConstant_iff l f).2 hf) i
  refine .of_forall_isPushout_app fun m => .of_forall_isPushout_app fun j => ?_
  have : Mono (((suspendedEnds l).app m).app j) := (mono_iff_injective _).2 fun v w h =>
    ULift.ext _ _ (congrArg (fun t : SuspensionSimplex (representable.{u} l) m.unop j =>
      t.1.1.down.toOrderHom 0) h)
  refine (Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_).flip
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y h => Subtype.ext h.2, fun x y h => ?_⟩
    · ext f
      exact (hw f.1 ((mem_firstConstant_iff l f.1).1 f.2)).symm
    · have hy : IsConstantMap (ULift.down (α := m.unop ⟶ arrowIndex l) y 0) := by
        by_contra hy
        exact Option.some_ne_none _ ((if_neg hy).symm.trans ((suspendedCell_app l y).2.symm.trans
          (congrArg (fun t => t.1.2) h).symm))
      refine ⟨⟨y, (mem_firstConstant_iff l y).2 hy⟩, ULift.ext _ _ ?_, rfl⟩
      have h' := (suspendedCell_app l y).1.symm.trans (congrArg (fun t => t.1.1.down) h).symm
      exact congrArg (fun c => SimplexCategory.Hom.toOrderHom c 0) h'
  · refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := p
    cases z with
    | none =>
      refine .inl ⟨⟨c.toOrderHom 0⟩, SuspensionSimplex.ext ?_ rfl⟩
      have hc : IsConstantMap c := hz.1 rfl
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      exact (le_antisymm (hc.symm ▸ c.toOrderHom.monotone (Fin.le_last i))
        (c.toOrderHom.monotone (Fin.zero_le i))).symm
    | some z =>
      obtain ⟨g⟩ := z
      let f : m.unop ⟶ arrowIndex l :=
        Fin.cases (motive := fun i => m.unop i ⟶ arrowIndex l i) c g
      refine .inr ⟨⟨f⟩, SuspensionSimplex.ext (suspendedCell_app l ⟨f⟩).1 ?_⟩
      exact (suspendedCell_app l ⟨f⟩).2.trans (if_neg fun h => Option.some_ne_none _ (hz.2 h))
  · intro f f' hf hf' h
    have hc : ∀ (f : ULift.{u} (m.unop ⟶ arrowIndex l)),
        f ∉ Set.range (((vertexFacesι.{u} n).app (arrowIndex l)).app m |>.app j) →
          ¬ IsConstantMap (f.down 0) :=
      fun f hf hc => hf ⟨⟨f, (mem_firstConstant_iff l f).2 hc⟩, rfl⟩
    refine ULift.ext _ _ (funext fun i => ?_)
    induction i using Fin.cases with
    | zero =>
      exact (suspendedCell_app l f).1.symm.trans
        ((congrArg (fun t => t.1.1.down) h).trans (suspendedCell_app l f').1)
    | succ i =>
      have e := ((if_neg (hc f hf)).symm.trans ((suspendedCell_app l f).2.symm.trans
        ((congrArg (fun t => t.1.2) h).trans ((suspendedCell_app l f').2.trans
          (if_neg (hc f' hf'))))))
      exact congrFun (congrArg ULift.down (Option.some.inj e)) i

/-- **The cell.** Into an injectively fibrant diagram whose level `(0, l)` is that of the objects,
restriction from the suspension of the representable of `l` to the representable of `(1, l)` is a
weak equivalence. -/
theorem isWeakEquivalence_precomp_suspendedCell {R : NUpleSimplicialSpace.{u} (n + 1)}
    (hR : Canon.IsInjectivelyFibrant R)
    (h0 : IsWeakEquivalence
      (R.map ((freezeFunctor 0 (arrowIndex l)).map (toZero (arrowIndex l))).op)) :
    IsWeakEquivalence (Canon.mapSpace.precomp (suspendedCell.{u} l) R) :=
  (isWeakEquivalence_coherentNat_precomp_iff _ hR).1
    (isWeakEquivalence_precomp_of_isPushout_collapse _ hR.kanComplex_obj h0
      (isPushout_suspendedCell l))

end HigherFusion.Condensation
