/-
Triangles of an injectively fibrant diagram lift homotopies of their two short sides.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.Lemmas.HigherCat.EckmannHilton
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# The spine of a triangle

In an injectively fibrant diagram in two directions whose objects of one label form a Segal
space, restriction of triangles to their two short sides is a trivial fibration onto the pairs of
edges with a common middle vertex. So homotopies of the short sides lift with given ends.

## Main definitions

* `FusionFieldTheory.spineRestrict`: the restriction.

## Main results

* `FusionFieldTheory.rlp_spineRestrict`: it is a trivial fibration.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra HigherCat
open CobordismLow
open CobordismLow.Local (Index vertexIndex corep corepMap)
open CobordismLow.DimensionTwo.DualPart (labelCells cellIndex valueAt precomp_valueAt)
open Canon (mapSpace)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable (Z : Local.Diagram 2) (m : ℕ)

/-- A map of rows in the first direction. -/
abbrev firstIndex {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    Index.mk m (cellIndex a 0) ⟶ Index.mk m (cellIndex a' 0) :=
  vertexIndex m ((cellIndexFunctor 1 2).map
    ((θ, 𝟙 ⦋0⦌) : ((⦋a'⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋0⦌)))

/-- Maps of rows compose as their maps of simplices. -/
theorem firstIndex_comp {a a' a'' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋a''⦌ ⟶ ⦋a'⦌) :
    firstIndex m θ ≫ firstIndex m θ' = firstIndex m (θ' ≫ θ) :=
  (Local.vertexIndex_comp m _ _).trans
    (congrArg (vertexIndex m) (funext fun i ↦ by fin_cases i <;> rfl))

/-- The identity of simplices gives that of rows. -/
theorem firstIndex_id (a : ℕ) : firstIndex m (𝟙 ⦋a⦌) = 𝟙 _ := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj ?_)
  funext i
  fin_cases i <;> rfl

/-- Restriction of an edge to an end. -/
abbrev endMap (i : Fin 2) : (labelCells Z m _⦋1⦌) _⦋0⦌ ⟶ (labelCells Z m _⦋0⦌) _⦋0⦌ :=
  ((labelCells Z m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)

/-- A short side or the long side of a triangle. -/
abbrev sideFace (j : Fin 3) : (labelCells Z m _⦋2⦌) _⦋0⦌ ⟶ (labelCells Z m _⦋1⦌) _⦋0⦌ :=
  ((labelCells Z m).map (SimplexCategory.δ j).op).app (op ⦋0⦌)

/-- The two short sides share the middle vertex. -/
theorem sideFace_endMap : sideFace Z m 2 ≫ endMap Z m 1 = sideFace Z m 0 ≫ endMap Z m 0 := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (0 : Fin 3) by decide]

/-- **Restriction of a triangle to its short sides.** -/
def spineRestrict :
    (labelCells Z m _⦋2⦌) _⦋0⦌ ⟶ pullback (endMap Z m 1) (endMap Z m 0) :=
  pullback.lift (sideFace Z m 2) (sideFace Z m 0) (sideFace_endMap Z m)

/-- The union of the short sides of the corepresentable triangle. -/
abbrev spineDesc :
    pushout (corepMap (firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
        (corepMap (firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) ⟶
      corep (Index.mk m (cellIndex 2 0)) :=
  pushout.desc (corepMap (firstIndex m (SimplexCategory.δ (2 : Fin 3))))
    (corepMap (firstIndex m (SimplexCategory.δ (0 : Fin 3)))) (by
      rw [Local.corepMap_comp, Local.corepMap_comp, firstIndex_comp, firstIndex_comp,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (0 : Fin 3) by decide])

/-- The short sides meet at the middle vertex alone. -/
theorem exists_middle {d : Index 2} {g g' : Index.mk m (cellIndex 1 0) ⟶ d}
    (h : firstIndex m (SimplexCategory.δ (2 : Fin 3)) ≫ g =
      firstIndex m (SimplexCategory.δ (0 : Fin 3)) ≫ g') :
    ∃ k, firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ k = g ∧
      firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ k = g' := by
  let c (i : Fin 2) := firstIndex m (SimplexCategory.const ⦋1⦌ ⦋1⦌ i)
  have e₂ : g = c 1 ≫ g' := by
    have := congrArg (firstIndex m (SimplexCategory.σ (1 : Fin 2)) ≫ ·) h
    rw [← Category.assoc, ← Category.assoc, firstIndex_comp, firstIndex_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by decide,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 by decide, firstIndex_id, Category.id_comp] at this
    exact this
  have e₀ : g' = c 0 ≫ g := by
    have := congrArg (firstIndex m (SimplexCategory.σ (0 : Fin 2)) ≫ ·) h
    rw [← Category.assoc, ← Category.assoc, firstIndex_comp, firstIndex_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 by decide,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by decide,
      firstIndex_id, Category.id_comp] at this
    exact this.symm
  have e₀' : c 0 ≫ g' = g' := by
    conv_rhs => rw [e₀]
    conv_lhs => rw [e₀, ← Category.assoc]
    rw [show c 0 ≫ c 0 = c 0 from (firstIndex_comp m _ _).trans (congrArg _ (by decide))]
  refine ⟨firstIndex m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ g', ?_, ?_⟩
  · rw [← Category.assoc, firstIndex_comp, e₂]
    exact congrArg (· ≫ g') (congrArg (firstIndex m) (by decide))
  · rw [← Category.assoc, firstIndex_comp]
    exact (congrArg (· ≫ g') (congrArg (firstIndex m) (by decide))).trans e₀'

/-- The spine embeds into the triangle. -/
instance mono_spineDesc : Mono (spineDesc m) := by
  have : ∀ d, Mono ((spineDesc m).app d) := fun d ↦ by
    have : ∀ l, Mono (((spineDesc m).app d).app l) := fun l ↦ by
      have hp := ((IsPushout.of_hasPushout
        (corepMap (firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
        (corepMap (firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))).map
          ((evaluation (Index 2) SSet.{0}).obj d)).map
            ((evaluation SimplexCategoryᵒᵖ Type).obj l)
      have hinj : ∀ (j : Fin 3) (r : ⦋2⦌ ⟶ ⦋1⦌), SimplexCategory.δ j ≫ r = 𝟙 ⦋1⦌ →
          ∀ g g' : Index.mk m (cellIndex 1 0) ⟶ d,
            firstIndex m (SimplexCategory.δ j) ≫ g = firstIndex m (SimplexCategory.δ j) ≫ g' →
              g = g' := fun j r hr g g' e ↦ by
        have := congrArg (firstIndex m r ≫ ·) e
        rw [← Category.assoc, ← Category.assoc, firstIndex_comp, hr, firstIndex_id,
          Category.id_comp, Category.id_comp] at this
        exact this
      have hcond : ∀ k : Index.mk m (cellIndex 0 0) ⟶ d,
          firstIndex m (SimplexCategory.δ (2 : Fin 3)) ≫
              firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ k =
            firstIndex m (SimplexCategory.δ (0 : Fin 3)) ≫
              firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ k := fun k ↦ by
        rw [← Category.assoc, ← Category.assoc, firstIndex_comp, firstIndex_comp]
        exact congrArg (fun θ ↦ firstIndex m θ ≫ k) (by decide)
      have hone : ∀ k k' : Index.mk m (cellIndex 0 0) ⟶ d,
          firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ k =
            firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ k' → k = k' := fun k k' e ↦ by
        have := congrArg (firstIndex m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ ·) e
        rw [← Category.assoc, ← Category.assoc, firstIndex_comp,
          show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌
            by decide, firstIndex_id, Category.id_comp, Category.id_comp] at this
        exact this
      have h₂ := hinj 2 (SimplexCategory.σ (1 : Fin 2)) (by decide)
      have h₀ := hinj 0 (SimplexCategory.σ (0 : Fin 2)) (by decide)
      have : Mono (((corepMap (firstIndex m (SimplexCategory.δ (2 : Fin 3)))).app d).app l) :=
        (mono_iff_injective _).2 fun x y h ↦ h₂ x y h
      refine Types.mono_of_isPushout_of_isPullback hp
        (r' := ((corepMap (firstIndex m (SimplexCategory.δ (2 : Fin 3)))).app d).app l)
        (b' := ((corepMap (firstIndex m (SimplexCategory.δ (0 : Fin 3)))).app d).app l) ?_ ?_ ?_ ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · exact ConcreteCategory.hom_ext _ _ hcond
        · exact fun k k' h ↦ hone k k' h.1
        · intro g g' h
          obtain ⟨k, hk, hk'⟩ := exists_middle m (d := d) (g := g) (g' := g') h
          exact ⟨k, hk, hk'⟩
      · change ((pushout.inl _ _ ≫ spineDesc m).app d).app l = _
        rw [spineDesc, pushout.inl_desc]
      · change ((pushout.inr _ _ ≫ spineDesc m).app d).app l = _
        rw [spineDesc, pushout.inr_desc]
      · exact fun x y _ _ h ↦ h₀ x y h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

variable {Z}

/-- Restriction of edges to an end is a Kan fibration. -/
theorem fibration_endMap (hF : Canon.IsInjectivelyFibrant Z) (i : Fin 2) :
    Fibration (endMap Z m i) := by
  let f := firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  let s := firstIndex m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  have : IsSplitMono (corepMap f) := ⟨⟨⟨corepMap s, by
    rw [Local.corepMap_comp, firstIndex_comp,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
        Subsingleton.elim _ _, firstIndex_id]
    exact CobordismLow.DimensionTwo.DualPart.corepMap_id _⟩⟩⟩
  have := Canon.mapSpace.fibration_precomp (corepMap f) hF
  have h : Fibration ((valueAt Z (Index.mk m (cellIndex 1 0))).inv ≫
      mapSpace.precomp (corepMap f) Z ≫ (valueAt Z (Index.mk m (cellIndex 0 0))).hom) :=
    inferInstance
  have e : endMap Z m i =
      (valueAt Z _).inv ≫ mapSpace.precomp (corepMap f) Z ≫ (valueAt Z _).hom := by
    rw [precomp_valueAt, Iso.inv_hom_id_assoc]
    rfl
  rw [e]
  exact h

/-- **Triangles lift homotopies of their short sides.** -/
theorem rlp_spineRestrict (hF : Canon.IsInjectivelyFibrant Z)
    (hS : IsSegalSpace (labelCells Z m ⋙ (evaluation _ _).obj (op ⦋0⦌))) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (spineRestrict Z m) := by
  let a := corepMap (firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  let b := corepMap (firstIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  let V (n : ℕ) := valueAt Z (Index.mk m (cellIndex n 0))
  have hsq : IsPullback (mapSpace.precomp (pushout.inl a b) Z ≫ (V 1).hom)
      (mapSpace.precomp (pushout.inr a b) Z ≫ (V 1).hom) (endMap Z m 1) (endMap Z m 0) :=
    (Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout a b) Z).of_iso (Iso.refl _) (V 1)
      (V 1) (V 0) (Category.id_comp _).symm (Category.id_comp _).symm
      (precomp_valueAt Z _) (precomp_valueAt Z _)
  have hq : spineRestrict Z m =
      (V 2).inv ≫ mapSpace.precomp (spineDesc m) Z ≫ hsq.isoPullback.hom := by
    have key : ∀ (j : Fin 3) (ι : corep (Index.mk m (cellIndex 1 0)) ⟶ pushout a b),
        ι ≫ spineDesc m = corepMap (firstIndex m (SimplexCategory.δ j)) →
        (V 2).inv ≫ mapSpace.precomp (spineDesc m) Z ≫ mapSpace.precomp ι Z ≫ (V 1).hom =
          sideFace Z m j := fun j ι e ↦ by
      rw [← Category.assoc (mapSpace.precomp (spineDesc m) Z), ← Canon.mapSpace.precomp_comp, e,
        precomp_valueAt, Iso.inv_hom_id_assoc]
      rfl
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg ((V 2).inv ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (mapSpace.precomp (spineDesc m) Z ≫ ·)
          hsq.isoPullback_hom_fst))).trans ?_)
      exact key 2 (pushout.inl a b) (pushout.inl_desc _ _ _)
    · refine (pullback.lift_snd _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg ((V 2).inv ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (mapSpace.precomp (spineDesc m) Z ≫ ·)
          hsq.isoPullback_hom_snd))).trans ?_)
      exact key 0 (pushout.inr a b) (pushout.inr_desc _ _ _)
  have := Canon.mapSpace.fibration_precomp (spineDesc m) hF
  have : IsIso hsq.isoPullback.hom := hsq.isoPullback.isIso_hom
  have : IsIso (V 2).inv := (V 2).isIso_inv
  have h₁ : Fibration (mapSpace.precomp (spineDesc m) Z ≫ hsq.isoPullback.hom) := inferInstance
  have h₂ : Fibration ((V 2).inv ≫ mapSpace.precomp (spineDesc m) Z ≫ hsq.isoPullback.hom) :=
    inferInstance
  have : Fibration (spineRestrict Z m) := hq ▸ h₂
  have := fibration_endMap m hF
  have : ∀ n, SSet.KanComplex ((labelCells Z m _⦋n⦌) _⦋0⦌) := fun n ↦ hS.1 n
  have hseg : IsHomotopyPullback (sideFace Z m 2) (sideFace Z m 0) (endMap Z m 1)
      (endMap Z m 0) := by
    have := hS.2 1 1
    rw [subinterval_zero_one_eq_δ_two, subinterval_one_one_eq_δ_zero] at this
    exact this
  have hc := isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback (endMap Z m 1) (endMap Z m 0))
  have : SSet.KanComplex (pullback (endMap Z m 1) (endMap Z m 0)) :=
    have := fibration_of_isPullback (IsPullback.of_hasPullback (endMap Z m 1) (endMap Z m 0))
    isFibrant_of_fibration (pullback.snd (endMap Z m 1) (endMap Z m 0))
  refine ((Bridge.isWeakEquivalence_iff _).2 (IsWeakEquivalence.of_comp_right hc
      ?_)).rlp_of_fibration
  convert hseg.isWeakEquivalence_lift using 1
  exact (hoPullback.comp_lift _ _).trans
    (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))

end FusionFieldTheory
