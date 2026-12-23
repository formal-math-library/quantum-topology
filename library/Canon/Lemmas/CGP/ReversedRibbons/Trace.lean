/-
Partial traces under braided functors, and the modified trace under the functor to the opposite
colours.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Evaluation
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.QuantumGroup.Unrolled.CartanTwist

/-!
# The modified trace of the image of an endomorphism

A braided functor that respects the twists respects partial traces.  So the modified trace of the
projective weight modules of the unrolled quantum group of `sl(2)` does not change when an
endomorphism is twisted by the Cartan involution.

## Main results

* `CGP.ReversedRibbons.map_rightPartialTrace`: partial traces under a braided functor.
* `CGP.ReversedRibbons.trace_cartan_map`: the modified trace under the Cartan involution.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal (ε μ)
open CategoryTheory.Functor.OplaxMonoidal (η δ)

noncomputable section

namespace CGP.ReversedRibbons

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] {θ : 𝟭 C ≅ 𝟭 C} {θD : 𝟭 D ≅ 𝟭 D} (F : C ⥤ D) [F.Braided]

/-- A braided functor that respects the twists carries right partial traces to right partial
traces. -/
theorem map_rightPartialTrace (hθ : ∀ V, F.map (θ.hom.app V) = θD.hom.app (F.obj V)) {V V' : C}
    (W : C) (f : V ⊗ W ⟶ V' ⊗ W) :
    F.map (ModifiedTrace.rightPartialTrace θ W f) =
      ModifiedTrace.rightPartialTrace θD (F.obj W) (μ F V W ≫ F.map f ≫ δ F V' W) := by
  obtain ⟨d, hd⟩ : ∃ d : F.obj Wᘁ ≅ (F.obj W)ᘁ,
      d = dualIso (Y := (F.obj W)ᘁ) F (Iso.refl (F.obj W)) := ⟨_, rfl⟩
  have h1 : η_ (F.obj W) (F.obj W)ᘁ =
      ε F ≫ F.map (η_ W Wᘁ) ≫ δ F W Wᘁ ≫ F.obj W ◁ d.hom := by
    have h := map_coevaluation_comp (Y := (F.obj W)ᘁ) F (Iso.refl (F.obj W))
    rw [Iso.refl_hom, id_tensorHom, ← hd] at h
    rw [h, Functor.Monoidal.ε_η_assoc]
  have h2 : F.obj W ◁ d.hom ≫ ModifiedTrace.twistedEvaluation θD (F.obj W) =
      μ F W Wᘁ ≫ F.map (ModifiedTrace.twistedEvaluation θ W) ≫ η F := by
    have h := map_evaluation_comp (Y := (F.obj W)ᘁ) F (Iso.refl (F.obj W))
    rw [Iso.refl_hom, tensorHom_id, ← hd] at h
    obtain ⟨t, e⟩ : ∃ t : W ⟶ W, t ▷ Wᘁ ≫ (β_ W Wᘁ).hom ≫ ε_ W Wᘁ =
        ModifiedTrace.twistedEvaluation θ W ∧ F.map t ▷ (F.obj W)ᘁ ≫ (β_ (F.obj W) (F.obj W)ᘁ).hom ≫
          ε_ (F.obj W) (F.obj W)ᘁ = ModifiedTrace.twistedEvaluation θD (F.obj W) :=
      ⟨θ.hom.app W, rfl, by rw [hθ]; rfl⟩
    rw [← e.1, ← e.2, whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc]
    simp only [Functor.map_comp, Category.assoc, h, Functor.map_braiding,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.μ_δ_assoc]
  rw [ModifiedTrace.rightPartialTrace, ModifiedTrace.rightPartialTrace, h1]
  have h3 : ∀ g : F.obj V ⊗ F.obj W ⟶ F.obj V' ⊗ F.obj W,
      F.obj V ◁ F.obj W ◁ d.hom ≫ (α_ (F.obj V) (F.obj W) (F.obj W)ᘁ).inv ≫ g ▷ (F.obj W)ᘁ ≫
        (α_ (F.obj V') (F.obj W) (F.obj W)ᘁ).hom ≫
          F.obj V' ◁ ModifiedTrace.twistedEvaluation θD (F.obj W) =
      (α_ (F.obj V) (F.obj W) (F.obj Wᘁ)).inv ≫ g ▷ F.obj Wᘁ ≫
        (α_ (F.obj V') (F.obj W) (F.obj Wᘁ)).hom ≫
          F.obj V' ◁ (μ F W Wᘁ ≫ F.map (ModifiedTrace.twistedEvaluation θ W) ≫ η F) := by
    intro g
    rw [← h2, MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h3]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

end Functor

open QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- The twist by the Cartan involution carries projective modules to projective modules. -/
theorem projective_cartan {P : WeightModuleB r} (hP : isProjective (WeightModuleB r) P) :
    isProjective (WeightModuleB r) ((cartan r).obj P) :=
  (cartan r).asEquivalence.map_projective_iff P |>.2 hP

/-- The modified traces of isomorphic objects. -/
theorem trace_conj {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ} (ht : IsModifiedTrace r t) {P Q : WeightModuleB r}
    (hP : isProjective (WeightModuleB r) P) (hQ : isProjective (WeightModuleB r) Q) (e : P ≅ Q)
    {f : P ⟶ P} {g : Q ⟶ Q} (h : f ≫ e.hom = e.hom ≫ g) : t ⟨Q, hQ⟩ g = t ⟨P, hP⟩ f := by
  have h1 := ht.1.2.2.1 ⟨Q, hQ⟩ ⟨P, hP⟩ e.inv (e.hom ≫ g)
  rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id, h, e.inv_hom_id_assoc] at h1
  exact h1

/-- **The modified trace does not change under the twist by the Cartan involution.** -/
theorem trace_cartan_map {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ} (ht : IsModifiedTrace r t) {P : WeightModuleB r}
    (hP : isProjective (WeightModuleB r) P) (f : P ⟶ P) :
    t ⟨(cartan r).obj P, projective_cartan hP⟩ ((cartan r).map f) = t ⟨P, hP⟩ f := by
  let t' : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ :=
    fun P => t ⟨(cartan r).obj P.obj, projective_cartan P.property⟩ ∘ₗ
      { toFun := fun f => (cartan r).map f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have ht' : IsModifiedTrace r t' := by
    refine ⟨⟨ht.1.1, ht.1.2.1, fun V W f g => ?_, fun V W h f => ?_⟩, fun α hP hα => ?_⟩
    · change t ⟨(cartan r).obj V.obj, projective_cartan V.property⟩ ((cartan r).map (f ≫ g)) =
        t ⟨(cartan r).obj W.obj, projective_cartan W.property⟩ ((cartan r).map (g ≫ f))
      rw [Functor.map_comp, Functor.map_comp]
      exact ht.1.2.2.1 ⟨_, projective_cartan V.property⟩ ⟨_, projective_cartan W.property⟩ _ _
    · change t ⟨(cartan r).obj (V.obj ⊗ W), projective_cartan h⟩ ((cartan r).map f) =
        t ⟨(cartan r).obj V.obj, projective_cartan V.property⟩ ((cartan r).map
          (ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W f))
      rw [map_rightPartialTrace (cartan r) cartan_map_twist]
      have h' := (ht.1.2.1.2 _ ((cartan r).obj W) (projective_cartan V.property)).1
      rw [← ht.1.2.2.2 ⟨_, projective_cartan V.property⟩ _ h']
      refine trace_conj ht h' _ (Functor.Monoidal.μIso (cartan r) V.obj W) ?_
      simp
    · change t ⟨(cartan r).obj (typicalModule r α), projective_cartan hP⟩
        ((cartan r).map (𝟙 (typicalModule r α))) = _
      obtain ⟨e⟩ := nonempty_cartan_typicalModule_iso hα
      have hα' : (∀ n : ℤ, -α ≠ n) ∨ ∃ n : ℤ, -α = n * r := by
        obtain h | ⟨n, h⟩ := hα
        · exact Or.inl fun n hn => h (-n) (by rw [Int.cast_neg, ← hn, neg_neg])
        · exact Or.inr ⟨-n, by rw [h, Int.cast_neg, neg_mul]⟩
      rw [CategoryTheory.Functor.map_id, ← trace_conj ht _ (projective_typicalModule hα') e
        (by rw [Category.id_comp, Category.comp_id]), ht.2 (-α) _ hα']
      exact ModifiedDim.neg r α
  exact LinearMap.congr_fun (congrFun (IsModifiedTrace.eq ht' ht) ⟨P, hP⟩) f

end CGP.ReversedRibbons
