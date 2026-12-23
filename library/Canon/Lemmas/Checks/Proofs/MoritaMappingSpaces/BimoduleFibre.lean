import Canon.InfinityCat.BimoduleCategory
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.AlgebraEnds

/-!
# Bimodules as a strict fibre of restriction to the ends

The bimodules between two algebras are the composite algebras of the shape of an interval whose
restrictions to its two ends are constant at these algebras.

## Main results

* `Checks.MoritaMapping.bimodules`: the infinity-category of bimodules.
* `Checks.MoritaMapping.isPullback_bimodules`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  Limits
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Checks.MoritaMapping

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- The morphism of shapes from a point to one end of the interval. -/
abbrev endMap (v : Fin 2) : zeroIndex 1 ⟶ (fun _ : Fin 1 => ⦋1⦌) :=
  fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ v

/-- The inclusion of an end of the interval is the map of nerves given by a point of it. -/
theorem overProj_endpoint (v : Fin 2) :
    NDelta.overProj.{u} (zeroIndex 1) ≫ NDelta.endpoint.{u} v = overMap.{u} (endMap v) := by
  have := NDelta.isIso_overProj_zero.{u} 1
  have e : inv (NDelta.overProj.{u} (zeroIndex 1)) = nerveMap (DeltaN.toOverZero.{u} 1).op :=
    IsIso.inv_eq_of_inv_hom_id rfl
  rw [← IsIso.eq_inv_comp, e]
  rfl

/-- A family of maps from the interval is constant on an end exactly when its restriction along the
point of the end is constant. -/
theorem comp_pre_endpoint_eq_iff {T : SSet.{u}} (v : Fin 2) (A : NDelta.{u} 1 ⟶ C)
    (g : T ⟶ (ihom (NDelta.over.{u} fun _ : Fin 1 => ⦋1⦌)).obj C) :
    g ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} v)).app C = SSet.const (homVertexEquiv _ _ A) ↔
      g ≫ (MonoidalClosed.pre (overMap.{u} (endMap v))).app C =
        SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)) := by
  have := NDelta.isIso_overProj_zero.{u} 1
  have e : SSet.const (X := T) (homVertexEquiv _ _ A) ≫
      (MonoidalClosed.pre (NDelta.overProj.{u} (zeroIndex 1))).app C =
        SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const ((homVertexEquiv _ _).symm.injective (by
      rw [InfinityCat.homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply])))
  have : IsIso ((MonoidalClosed.pre (NDelta.overProj.{u} (zeroIndex 1))).app C) :=
    ⟨(MonoidalClosed.pre (inv (NDelta.overProj.{u} (zeroIndex 1)))).app C, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id,
        NatTrans.id_app], by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id,
        NatTrans.id_app]⟩
  rw [← overProj_endpoint, MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, ← e,
    cancel_mono]

/-- The infinity-category of bimodules between two algebras of a monoidal infinity-category: the
strict fibre of restriction to the two ends of the interval. -/
abbrev bimodules (p : C ⟶ NDelta.{u} 1) (A B : NDelta.{u} 1 ⟶ C) :
    ((ihom (NDelta.over.{u} fun _ : Fin 1 => ⦋1⦌)).obj C).Subcomplex :=
  DeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) p ⊓
    fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app C) (homVertexEquiv _ _ A) ⊓
    fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app C) (homVertexEquiv _ _ B)

variable (h : PredStable p (DeltaAlg.IsComposite p)) {A B : NDelta.{u} 1 ⟶ C}
  (hc : ∀ M : NDelta.over.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ C,
    DeltaAlg.IsComposite p _ M ↔ IsDeltaAlg (NDelta.overProj.{u} _) p M)

include hc in
/-- Bimodules are composite algebras. -/
theorem bimodules_le : bimodules p A B ≤ predAlg p (DeltaAlg.IsComposite p) (fun _ => ⦋1⦌) :=
  fun _ _ hx => ⟨hx.1.1.1, fun v => (hc _).2 (hx.1.1.2 v)⟩

/-- The bimodules are the strict fibre of restriction of composite algebras to the two ends. -/
theorem isPullback_bimodules
    {a b : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (zeroIndex 1) : SSet.{u})}
    (ha : a ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)))
    (hb : b ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ B))) :
    IsPullback (Subcomplex.homOfLE (bimodules_le (A := A) (B := B) hc))
      (stdSimplex.isTerminalObj₀.from _)
      (lift (restrAlg h (endMap 0)) (restrAlg h (endMap 1))) (lift a b) := by
  let W := bimodules p A B
  let Q := predAlg p (DeltaAlg.IsComposite p) fun _ => ⦋1⦌
  let i : (W : SSet.{u}) ⟶ (Q : SSet.{u}) := Subcomplex.homOfLE (bimodules_le hc)
  have hr : ∀ {T : SSet.{u}} (g : T ⟶ (Q : SSet.{u})) (v : Fin 2) {A : NDelta.{u} 1 ⟶ C}
      {a : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (zeroIndex 1) : SSet.{u})} (t : T ⟶ Δ[0]),
      a ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)) →
      (g ≫ restrAlg h (endMap v) = t ≫ a ↔ (g ≫ Q.ι) ≫
        (MonoidalClosed.pre (NDelta.endpoint.{u} v)).app C = SSet.const (homVertexEquiv _ _ A)) :=
    fun g v A a t ha => by
      rw [comp_pre_endpoint_eq_iff,
        ← cancel_mono (predAlg p (DeltaAlg.IsComposite p) (zeroIndex 1)).ι, Category.assoc t, ha,
        SSet.comp_const, Category.assoc, Category.assoc]
      exact Iff.of_eq (congrArg (· = _) (congrArg (g ≫ ·) (Subcomplex.lift_ι _ _)))
  have hW : ∀ (v : Fin 2) (A : NDelta.{u} 1 ⟶ C),
      W ≤ fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} v)).app C) (homVertexEquiv _ _ A) →
      W.ι ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} v)).app C =
        SSet.const (homVertexEquiv _ _ A) := fun v A hv => by
    rw [← Subcomplex.homOfLE_ι hv, Category.assoc, fibre_ι_comp, SSet.comp_const]
  refine IsPullback.mk' ?_ (fun T u v h _ => (cancel_mono i).1 h) fun T u v h' => ?_
  · rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift]
    congr 1
    · refine (hr i 0 _ ha).2 ?_
      rw [Subcomplex.homOfLE_ι]
      exact hW 0 A (inf_le_left.trans inf_le_right)
    · refine (hr i 1 _ hb).2 ?_
      rw [Subcomplex.homOfLE_ι]
      exact hW 1 B inf_le_right
  · have h₀ := (hr u 0 v ha).1 (by simpa using h' =≫ fst _ _)
    have h₁ := (hr u 1 v hb).1 (by simpa using h' =≫ snd _ _)
    have hW : Subcomplex.range (u ≫ Q.ι) ≤ W := by
      refine le_inf (le_inf ?_ (range_le_fibre _ _ _ h₀)) (range_le_fibre _ _ _ h₁)
      rintro m _ ⟨x, rfl⟩
      exact ⟨(u.app m x).2.1, fun v => ((u.app m x).2.2 v).2.2.1⟩
    exact ⟨Subcomplex.lift (u ≫ Q.ι) hW, (cancel_mono Q.ι).1 (Subcomplex.lift_ι _ hW),
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩

end Checks.MoritaMapping

end
