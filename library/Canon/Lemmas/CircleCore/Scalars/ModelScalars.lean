/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.LoopModel
import Canon.Lemmas.FurtherTheory.FusionLoops.Families.HoPullback
import Canon.Lemmas.FurtherNotions.LoopBraiding.Grids

/-!
# Numbers in a model of the fully dualizable part

A levelwise weak equivalence `j` from the fully dualizable part to a diagram `R` with Kan levels, as
a strict model of a field theory has it, gives `R` the numbers among the endomorphisms of its unit.
So 3-morphisms of `R` have multiples, and the double loops of an object of the part are, linearly,
those of its image in `R`.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsModelMultiple E j z η θ`: the 3-morphism `θ` of `R` is `z` times `η`.
* `AdditionalLemmas.CircleCore.exists_linear_loopComparisons_model`: double loops in the model.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion
open FurtherTheory.FusionLoops

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {C R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) (j : E.part ⟶ R)

/-- The map of the endomorphisms of the unit. -/
abbrev unitMap : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ)))) ⥤
    hoCat (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ)))) :=
  hoCat.map (closedTwoMap (j.app (0 : ℕ)) (j.app (1 : ℕ)) (j.naturality _))

/-- The endomorphism `φ` of the unit of the model is the number `z`, up to conjugation. -/
def IsModelScalar (z : ℂ) {a : hoCat (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ))))}
    (φ : a ⟶ a) : Prop :=
  ∃ (b : _) (ψ : b ⟶ b) (i : (unitMap E j).obj b ≅ a),
    E.IsUnitScalar z ψ ∧ φ = i.inv ≫ (unitMap E j).map ψ ≫ i.hom

/-- The 3-morphism `θ` of the model is `z` times `η`. -/
def IsModelMultiple (z : ℂ) {x y : (R.obj (1 : ℕ)).Obj} {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((R.obj (1 : ℕ)).homSpace x y).homSpace f f')} (η θ : g ⟶ h) : Prop :=
  IsMultipleBy (fun {_} φ => IsModelScalar E j z φ) η θ

variable {E j} in
/-- Multiples are products with images of numbers. -/
theorem isModelMultiple_iff {z : ℂ} {x y : (R.obj (1 : ℕ)).Obj}
    {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((R.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h} :
    IsModelMultiple E j z η θ ↔
      ∃ (b : _) (ψ : b ⟶ b), E.IsUnitScalar z ψ ∧ IsUnitMultiple ((unitMap E j).map ψ) η θ := by
  refine ⟨?_, fun ⟨b, ψ, hψ, h⟩ => ⟨_, _, ⟨b, ψ, .refl _, hψ, by simp⟩, h⟩⟩
  rintro ⟨a, _, ⟨b, ψ, i, hψ, rfl⟩, h⟩
  refine ⟨b, ψ, hψ, ?_⟩
  have h' := h.conj i
  simpa using h'

/-- A functor that carries a conjugate of one morphism to a multiple of that of another does so with
the morphisms. -/
theorem map_eq_smul_of_conj {A : Type*} [Category A] {B : Type w} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] (G : A ⥤ B) {p q p' q' : A} (i : p' ≅ p) (k : q' ≅ q) {η θ : p ⟶ q} {z : ℂ}
    (h : G.map (i.hom ≫ θ ≫ k.inv) = z • G.map (i.hom ≫ η ≫ k.inv)) :
    G.map θ = z • G.map η := by
  rw [G.map_comp, G.map_comp, G.map_comp, G.map_comp, ← Linear.comp_smul, ← Linear.smul_comp] at h
  exact (cancel_mono (G.map k.inv)).1 ((cancel_epi (G.map i.hom)).1 h)

variable (kR : ∀ m K, SSet.KanComplex ((R.obj m).obj K))
  (hj : ∀ m K, HigherCat.IsWeakEquivalence ((j.app m).app K))

include kR hj

/-- A model of the part is symmetric monoidal and complete. -/
theorem isSymmetricMonoidalComplete_model : IsSymmetricMonoidalComplete R :=
  CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise j E.isPart.2.1.2.1 kR hj

/-- The model of the part has the arrows of the part. -/
theorem isDwyerKanEquivalence_homSpaceMap (x y : (E.part.obj (1 : ℕ)).Obj) :
    IsDwyerKanEquivalence (homSpaceMap (j.app (1 : ℕ)) x y) :=
  (HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (fun K => (E.isPart.2.1.2.1.2 (1 : ℕ)).2.1 K.unop) (kR (1 : ℕ)) (hj (1 : ℕ))).2 x y

variable {x y : (E.part.obj (1 : ℕ)).Obj} {B : Type w} [Category.{v} B] [Preadditive B]
  [Linear ℂ B]

/-- A functor on 3-morphisms of the model is linear if it is so on those of the part. -/
theorem isLinearFor_of_twoHomMap {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
    {x' y' : (R.obj (1 : ℕ)).Obj} {k k' : ((R.obj (1 : ℕ)).homSpace x' y').Obj}
    (hx : objMap (j.app (1 : ℕ)) x = x') (hy : objMap (j.app (1 : ℕ)) y = y')
    (hk : objMap (homSpaceMapOfEq (j.app (1 : ℕ)) hx hy) f = k)
    (hk' : objMap (homSpaceMapOfEq (j.app (1 : ℕ)) hx hy) f' = k')
    (G : hoCat (((R.obj (1 : ℕ)).homSpace x' y').homSpace k k') ⥤ B)
    (hG : E.PreservesScalarMultiples (hoCat.map (twoHomMap (j.app (1 : ℕ)) hx hy hk hk') ⋙ G)) :
    IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z η θ) G := by
  subst hx hy hk hk'
  intro z p q η θ H
  have hP := E.isPart.2.1.2.1
  have hR := isSymmetricMonoidalComplete_model E j kR hj
  have hI := isDwyerKanEquivalence_homSpaceMap E j kR hj
  let I := hoCat.map (twoHomImage (j.app (1 : ℕ)) f f')
  have : I.IsEquivalence := HigherFusion.isEquivalence_map_twoHomMap _ (hP.2 (1 : ℕ)).1
    (hR.2 (1 : ℕ)).1 (hI x y) rfl rfl rfl rfl
  let ip := I.objObjPreimageIso p
  let iq := I.objObjPreimageIso q
  obtain ⟨η₀, hη₀⟩ := I.map_surjective (ip.hom ≫ η ≫ iq.inv)
  obtain ⟨b, ψ, hψ, hm⟩ := isModelMultiple_iff.1 H
  replace hm : IsUnitMultiple ((unitMap E j).map ψ) (I.map η₀) (ip.hom ≫ θ ≫ iq.inv) := by
    rw [hη₀]
    exact hm.comp hR ip.hom iq.inv
  obtain ⟨θ₀, h₀, h₁⟩ := hm.exists_of_map hP hR j hI
  have key : G.map (I.map θ₀) = z • G.map (I.map η₀) := hG z _ _ ⟨b, ψ, hψ, h₀⟩
  rw [← h₁, hη₀] at key
  exact map_eq_smul_of_conj G ip iq key

variable [MonoidalCategory B] [BraidedCategory B]

/-- **The double loops of an object are those of its image in a model of the part**, and of every
object equivalent to it. -/
theorem exists_linear_loopComparisons_model (h : E.IsLoopCategory B x) {x' : (R.obj (1 : ℕ)).Obj}
    (e : IsEquivalentObj (R.obj (1 : ℕ)) (objMap (j.app (1 : ℕ)) x) x') :
    ∃ l : LoopComparisons (R.obj (1 : ℕ)) x' B,
      IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z η θ) l.realize := by
  have hP := E.isPart.2.1.2.1
  have hR := isSymmetricMonoidalComplete_model E j kR hj
  have := HigherFusion.isEquivalence_loopMap_of_isWeakEquivalence (hP.2 (1 : ℕ)) (hR.2 (1 : ℕ))
    (j.app (1 : ℕ)) (hj (1 : ℕ)) (rfl : objMap (j.app (1 : ℕ)) x = _)
  have e₀ := objMap_homSpaceMapOfEq_idHom (j.app (1 : ℕ)) (rfl : objMap (j.app (1 : ℕ)) x = _)
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', ⟨i⟩⟩ := HigherFusion.exists_loopComparisons_map (hP.2 (1 : ℕ)) (hR.2 (1 : ℕ))
    (j.app (1 : ℕ)) (rfl : objMap (j.app (1 : ℕ)) x = _) (Supplements.toGridComparisons c)
  obtain ⟨d, hd⟩ := HigherFusion.exists_linear_loopComparisons hR
    (fun z {_} φ => IsModelScalar E j z φ) e c' (isLinearFor_of_twoHomMap E j kR hj rfl rfl e₀ e₀ _
      (HigherFusion.IsLinearFor.of_iso_comp (F := 𝟭 _) hc (i ≪≫ (Functor.leftUnitor _).symm)
        fun _ _ _ _ _ H => H))
  exact ⟨d.toLoopComparisons (hR.2 _), hd⟩

end AdditionalLemmas.CircleCore

end
