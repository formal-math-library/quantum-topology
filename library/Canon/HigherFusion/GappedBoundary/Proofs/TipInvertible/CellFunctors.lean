/-
Functors on 3-morphisms inducing given operations on classes of 2-morphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionReflects

/-!
# Functors with given effect on classes

Conjugating by two classes and whiskering on either side, between arbitrary 2-morphisms, are
operations on classes of arrows between arrows; each is induced by a functor on the categories
of arrows between those.

* `HigherFusion.exists_conjFunctor`: conjugation, an equivalence at invertible classes.
* `HigherFusion.exists_whiskerLeftFunctor`: whiskering before, faithful for an arrow with a
  section.
* `HigherFusion.exists_whiskerRightFunctor`: whiskering after.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- Conjugation by two classes is induced by a functor, an equivalence when both are invertible. -/
theorem exists_conjFunctor {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {a a' b b' : Y.Obj} (i : hoCat.mk a' ⟶ hoCat.mk a)
    (j : hoCat.mk b ⟶ hoCat.mk b') :
    ∃ Φ : hoCat (Y.homSpace a b) ⥤ hoCat (Y.homSpace a' b'),
      (IsIso i → IsIso j → Φ.IsEquivalence) ∧
        ∀ e, hoCat.homMk (Φ.obj e).as = i ≫ hoCat.homMk e.as ≫ j := by
  obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice i
  obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice j
  refine ⟨compLeft hY b (hoCat.mk p) ⋙ compRight hY a' (hoCat.mk q), fun _ _ => ?_, fun e => ?_⟩
  · have : (compLeft hY b (hoCat.mk p)).IsEquivalence := isEquivalence_compLeft hY p
    have : (compRight hY a' (hoCat.mk q)).IsEquivalence := isEquivalence_compRight hY q
    infer_instance
  · simp only [Functor.comp_obj, Prod.sectR_obj, Prod.sectL_obj, homMk_compFunctor_obj,
      Category.assoc]
    rfl

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u x z : X.Obj}

/-- Whiskering before by an arrow, between given 2-morphisms, is induced by a functor; it is
faithful when the arrow has a section and the 2-morphisms are invertible. -/
theorem exists_whiskerLeftFunctor (a : (X.homSpace u x).Obj) {b b' : (X.homSpace x z).Obj}
    {d d' : (X.homSpace u z).Obj}
    (J : (arrowHom hX u z).obj (hoCat.mk d) ⟶
      (arrowHom hX u x).obj (hoCat.mk a) ≫ (arrowHom hX x z).obj (hoCat.mk b))
    (J' : (arrowHom hX u x).obj (hoCat.mk a) ≫ (arrowHom hX x z).obj (hoCat.mk b') ⟶
      (arrowHom hX u z).obj (hoCat.mk d')) :
    ∃ Φ : hoCat ((X.homSpace x z).homSpace b b') ⥤ hoCat ((X.homSpace u z).homSpace d d'),
      (∀ g, HasSection hX a g → IsIso J → IsIso J' → Φ.Faithful) ∧
        ∀ e, (arrowHom hX u z).map (hoCat.homMk (Φ.obj e).as) =
          J ≫ _ ◁ (arrowHom hX x z).map (hoCat.homMk e.as) ≫ J' := by
  have hA := isCompleteNFoldSegal_homSpace hX u x
  have hB := isCompleteNFoldSegal_homSpace hX x z
  have hD := isCompleteNFoldSegal_homSpace hX u z
  obtain ⟨a₁, b₁, d₁, τ, ⟨ia⟩, ⟨ib⟩⟩ := (arrowSpan hX u x z).exists_point a b
  obtain ⟨a₂, b₂, d₂, τ', ⟨ia'⟩, ⟨ib'⟩⟩ := (arrowSpan hX u x z).exists_point a b'
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (ia ≪≫ ia'.symm).hom
  have hk₀ : IsIso (hoCat.homMk (hoCat.mk k).as) := hk.symm ▸ Iso.isIso_hom _
  let A := (arrowHom hX u x).mapIso ia
  let B := (arrowHom hX x z).mapIso ib
  let A' := (arrowHom hX u x).mapIso ia'
  let B' := (arrowHom hX x z).mapIso ib'
  let ι := J ≫ A.inv ▷ _ ≫ _ ◁ B.inv ≫ ((arrowFrame hX u x z).iso τ).inv
  let o := ((arrowFrame hX u x z).iso τ').hom ≫ _ ◁ B'.hom ≫ A'.hom ▷ _ ≫ J'
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_conjFunctor hB ib.hom ib'.inv
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_conjFunctor hD ((arrowHom hX u z).preimage ι)
    ((arrowHom hX u z).preimage o)
  refine ⟨Ψ ⋙ (arrowSpan hX u x z).whiskerFst τ τ' (hoCat.mk k) ⋙ Θ, fun g hg _ _ => ?_,
    fun e => ?_⟩
  · have := hΨ inferInstance inferInstance
    have : IsIso ((arrowHom hX u z).map ((arrowHom hX u z).preimage ι)) := by
      rw [Functor.map_preimage]; infer_instance
    have : IsIso ((arrowHom hX u z).map ((arrowHom hX u z).preimage o)) := by
      rw [Functor.map_preimage]; infer_instance
    have := hΘ (isIso_of_reflects_iso _ (arrowHom hX u z))
      (isIso_of_reflects_iso _ (arrowHom hX u z))
    have := (hg.hasUnitSection (y := z)).faithful ia hB hD (tripleAssoc hX x u x z) τ τ'
      (l := hoCat.mk k) hk₀
    infer_instance
  · have h := (arrowFrame hX u x z).map_comp τ τ' (hoCat.mk k) (Ψ.obj e)
    change _ = _ ≫ ((arrowHom hX u x).map (hoCat.homMk k) ▷ _ ≫
      _ ◁ (arrowHom hX x z).map (hoCat.homMk (Ψ.obj e).as)) ≫ _ at h
    rw [hk, hΨ'] at h
    change (arrowHom hX u z).map (hoCat.homMk (Θ.obj
      (((arrowSpan hX u x z).comp τ τ').obj (hoCat.mk k, Ψ.obj e))).as) = _
    rw [hΘ', Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage, h]
    simp [ι, o, A, A', B, B', ← Bicategory.whisker_exchange_assoc]

/-- Whiskering after by an arrow, between given 2-morphisms, is induced by a functor. -/
theorem exists_whiskerRightFunctor {a a' : (X.homSpace u x).Obj} (b : (X.homSpace x z).Obj)
    {d d' : (X.homSpace u z).Obj}
    (J : (arrowHom hX u z).obj (hoCat.mk d) ⟶
      (arrowHom hX u x).obj (hoCat.mk a) ≫ (arrowHom hX x z).obj (hoCat.mk b))
    (J' : (arrowHom hX u x).obj (hoCat.mk a') ≫ (arrowHom hX x z).obj (hoCat.mk b) ⟶
      (arrowHom hX u z).obj (hoCat.mk d')) :
    ∃ Φ : hoCat ((X.homSpace u x).homSpace a a') ⥤ hoCat ((X.homSpace u z).homSpace d d'),
      ∀ e, (arrowHom hX u z).map (hoCat.homMk (Φ.obj e).as) =
        J ≫ (arrowHom hX u x).map (hoCat.homMk e.as) ▷ _ ≫ J' := by
  have hA := isCompleteNFoldSegal_homSpace hX u x
  have hB := isCompleteNFoldSegal_homSpace hX x z
  have hD := isCompleteNFoldSegal_homSpace hX u z
  obtain ⟨a₁, b₁, d₁, τ, ⟨ia⟩, ⟨ib⟩⟩ := (arrowSpan hX u x z).exists_point a b
  obtain ⟨a₂, b₂, d₂, τ', ⟨ia'⟩, ⟨ib'⟩⟩ := (arrowSpan hX u x z).exists_point a' b
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice (ib ≪≫ ib'.symm).hom
  let A := (arrowHom hX u x).mapIso ia
  let B := (arrowHom hX x z).mapIso ib
  let A' := (arrowHom hX u x).mapIso ia'
  let B' := (arrowHom hX x z).mapIso ib'
  let ι := J ≫ A.inv ▷ _ ≫ _ ◁ B.inv ≫ ((arrowFrame hX u x z).iso τ).inv
  let o := ((arrowFrame hX u x z).iso τ').hom ≫ _ ◁ B'.hom ≫ A'.hom ▷ _ ≫ J'
  obtain ⟨Ψ, -, hΨ⟩ := exists_conjFunctor hA ia.hom ia'.inv
  obtain ⟨Θ, -, hΘ⟩ := exists_conjFunctor hD ((arrowHom hX u z).preimage ι)
    ((arrowHom hX u z).preimage o)
  refine ⟨Ψ ⋙ Prod.sectL _ (hoCat.mk l) ⋙ (arrowSpan hX u x z).comp τ τ' ⋙ Θ, fun e => ?_⟩
  have h := (arrowFrame hX u x z).map_comp τ τ' (Ψ.obj e) (hoCat.mk l)
  change _ = _ ≫ ((arrowHom hX u x).map (hoCat.homMk (Ψ.obj e).as) ▷ _ ≫
    _ ◁ (arrowHom hX x z).map (hoCat.homMk l)) ≫ _ at h
  rw [hl, hΨ] at h
  change (arrowHom hX u z).map (hoCat.homMk (Θ.obj
    (((arrowSpan hX u x z).comp τ τ').obj (Ψ.obj e, hoCat.mk l))).as) = _
  rw [hΘ, Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage, h]
  simp [ι, o, A, A', B, B', Bicategory.whisker_exchange_assoc]

end HigherFusion

end
