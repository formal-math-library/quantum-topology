import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.FurtherNotions.SheafLimits.StrictMaps
import Canon.Lemmas.FurtherNotions.WeaklyAffine.DGCategory

/-!
# Quasi-coherent sheaves as a module over the complexes of vector spaces

The sheaves on the point are the complexes: evaluation at the ground ring is a symmetric monoidal
equivalence, over pointed finite sets.  So the sheaves on a prestack, as a module over the sheaves
on the point, are a module over complexes.  It is the one of the source: a complex acts on a sheaf
through the tensor product with its pullback, whose value at a point of the prestack is the base
change of the complex to the algebra of the point.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.0.6.11 and
I.3.1.1.

## Main results

* `DerivedGeometry.Prestack.isEquivalenceOver_evaluation_groundPoint`: sheaves on the point.
* `DerivedGeometry.Prestack.exists_isEquivalenceOver_sheafModule`: the action on every prestack.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X S K V : SSet.{u}} {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}}

/-- Let a map `p` to the coCartesian sections be inverse to the value at `v`.  Its values at the end
`w` of an edge from `v` are transport along the image of that edge. -/
theorem IsCoCartesianFibration.isAssociatedFunctor_section_eval [Quasicategory S]
    (hq : IsCoCartesianFibration (lift q₁ q₂)) {a : K ⟶ S} {v w : K _⦋0⦌} (ε : SSet.Edge v w)
    {s t : S _⦋0⦌} {f : SSet.Edge s t} (hf : a.app _ ε.edge = f.edge)
    {p : (fibre q₁ s : SSet.{u}) ⟶ coCartesianSections (lift q₁ q₂) (a ▷ NFin.{u})}
    (hp : p ≫ coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) v = (fibre q₁ s).ι)
    {F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t}
    (hF : F ≫ (fibre q₁ t).ι = p ≫ coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) w) :
    IsAssociatedFunctor q₁ f F ∧
      IsSymMonFunctor ((fibre q₁ s).ι ≫ q₂) ((fibre q₁ t).ι ≫ q₂) F := by
  let j := (coCartesianSections (lift q₁ q₂) (a ▷ NFin.{u})).ι ≫ fst _ _
  let h := lift (snd _ _ ≫ yonedaEquiv.symm ε.edge) (fst _ _) ≫ MonoidalClosed.uncurry j
  have hj : h ≫ lift q₁ q₂ = lift (snd _ _ ≫ yonedaEquiv.symm f.edge)
      (fst _ _ ≫ coCartesianSectionsProj (lift q₁ q₂) (a ▷ NFin.{u})) := by
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      show j ≫ (ihom K).map (lift q₁ q₂) = _ from
        (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp _ _),
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, lift_whiskerLeft_assoc,
      lift_whiskerRight, Category.assoc, SSet.yonedaEquiv_symm_comp, hf]
  have hι₀ : ι₀ ≫ h = coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) v := by
    rw [comp_lift_assoc, ι₀_snd_yonedaEquiv_symm, ι₀_fst, ε.src_eq]
    rfl
  have hι₁ : ι₁ ≫ h = coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) w := by
    rw [comp_lift_assoc, ι₁_snd_yonedaEquiv_symm, ι₁_fst, ε.tgt_eq]
    rfl
  have h₁ {T : SSet.{u}} (g : T ⟶ X) : g ≫ q₁ = (g ≫ lift q₁ q₂) ≫ fst _ _ :=
    ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (lift_fst q₁ q₂))).symm
  have h₂ {T : SSet.{u}} (g : T ⟶ X) : g ≫ q₂ = (g ≫ lift q₁ q₂) ≫ snd _ _ :=
    ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (lift_snd q₁ q₂))).symm
  have hv : coCartesianSectionsProj (lift q₁ q₂) (a ▷ NFin.{u}) =
      coCartesianSectionsEval (lift q₁ q₂) (a ▷ NFin.{u}) v ≫ q₂ := by
    rw [h₂, coCartesianSectionsEval_comp]
    simp
  refine hq.isAssociatedFunctor_isSymMonFunctor_of_transport (G := p ▷ Δ[1] ≫ h) ?_ ?_
    (by rw [ι₀_comp_assoc, hι₀, hp]) (by rw [ι₁_comp_assoc, hι₁, hF]) fun x => ?_
  · rw [Category.assoc, h₁, hj, lift_fst, whiskerRight_snd_assoc]
  · rw [Category.assoc, h₂, hj, lift_snd, whiskerRight_fst_assoc, hv, reassoc_of% hp]
  · have hx := (p.app _ x).2.2 (𝟙 _) ε.edge
    rw [op_id, CategoryTheory.Functor.map_id] at hx
    have hh : h = j ▷ Δ[1] ≫ evalAtEdge X ε := by
      rw [evalAtEdge, comp_lift_assoc, whiskerRight_snd_assoc, whiskerRight_fst]
      change _ ≫ MonoidalClosed.uncurry j = _
      rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc]
    rw [hh, lift_whiskerRight_assoc, const_comp, lift_whiskerRight_assoc, const_comp,
      component_evalAtEdge]
    exact hx

end InfinityCat

open InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

attribute [local instance] quasicategory_dgAlgebra

variable (k) in
/-- **The sheaves on the point are the complexes**, with their tensor product: evaluation at the
ground ring is a symmetric monoidal equivalence over pointed finite sets. -/
theorem isEquivalenceOver_evaluation_groundPoint :
    IsSymMonFunctor (qcohProj (point k)) (vectProj k) (evaluation (point k) (groundPoint k)) ∧
      IsEquivalenceOver (qcohProj (point k)) (vectProj k)
        (evaluation (point k) (groundPoint k)) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have h := LinearSheaves.isSymMonFunctor_evaluation_point (k := k)
  have h₁ := (isSymmetricMonoidal_qcohProj hq (point k)).isCoCartesianFibration
  have h₂ := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration
  have := h₁.1
  have := h₂.1
  have : Quasicategory (Vect k : SSet.{u + 1}) := quasicategory_of_innerFibration (vectProj k)
  have : Quasicategory
      (Mod ((dgPoints.algebra (point k)).app _ (groundPoint k)) : SSet.{u + 1}) := this
  exact ⟨h, (FurtherNotions.isEquivalence_of_rlp
    (LinearSheaves.rlp_evaluation_point (k := k))).isEquivalenceOver_of_isIsofibration
    (isIsofibration_of_isCoCartesianFibration h₁) (isIsofibration_of_isCoCartesianFibration h₂) h.1⟩

/-- **The sheaves on a prestack as a module over complexes.**  Evaluation at the ground ring is a
symmetric monoidal equivalence from the sheaves on the point to the complexes.  A symmetric monoidal
functor `p` from the complexes to the sheaves on `Z` becomes pullback along the map to the point
through it; the values of `p` at a point of `Z` are the base changes to the algebra of that point.
The sheaves as a module over the sheaves on the point are equivalent to the module over complexes
that `p` gives, over the marked finite sets and the complexes. -/
theorem exists_isEquivalenceOver_sheafModule (Z : Prestack k) :
    (IsSymMonFunctor (qcohProj (point k)) (vectProj k) (evaluation (point k) (groundPoint k)) ∧
      IsEquivalenceOver (qcohProj (point k)) (vectProj k)
        (evaluation (point k) (groundPoint k))) ∧
    ∃ p : (Vect k : SSet.{u + 1}) ⟶ QCohTensor Z,
      IsSymMonFunctor (vectProj k) (qcohProj Z) p ∧
      AreNaturallyEquivalentOver (qcohProj Z) (evaluation (point k) (groundPoint k) ≫ p)
        (pullback (toPoint Z)) ∧
      (∀ (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge (algebraVertex (groundSemifree k)) ((dgPoints.algebra Z).app _ y)),
          IsAssociatedFunctor (moduleFamilyToAlgebra k) e (p ≫ evaluation Z y)) ∧
      ∃ G : sheafModule Z ⟶ functorModule (qcohProj Z) p,
        IsEquivalenceOver
          (lift (functorModule.toBase (qcohProj Z) (pullback (toPoint Z)))
            (functorModule.toAlgebra (qcohProj Z) (pullback (toPoint Z)) ≫
              evaluation (point k) (groundPoint k)))
          (lift (functorModule.toBase (qcohProj Z) p) (functorModule.toAlgebra (qcohProj Z) p))
          G := by
  refine ⟨isEquivalenceOver_evaluation_groundPoint k, ?_⟩
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  let E : (QCohTensor (point k) : SSet.{u + 1}) ⟶ (Vect k : SSet.{u + 1}) :=
    evaluation (point k) (groundPoint k)
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E :=
    LinearSheaves.rlp_evaluation_point
  have hE : IsSymMonFunctor (qcohProj (point k)) (vectProj k) E :=
    LinearSheaves.isSymMonFunctor_evaluation_point
  have hf : IsSymMonFunctor (qcohProj (point k)) (qcohProj Z) (pullback (toPoint Z)) :=
    isSymMonFunctor_pullback hq (toPoint Z)
  obtain ⟨s, hs⟩ := FurtherNotions.SheafLimits.exists_section_of_rlp hr
  have hsE : IsSymMonFunctor (vectProj k) (qcohProj (point k)) s := by
    refine ⟨by rw [← hE.1, reassoc_of% hs], fun x hx => ?_⟩
    rw [← hE.1, isCoCartesianEdge_comp_iff_of_rlp hr, ← NatTrans.comp_app_apply, hs]
    exact hx
  have hp : IsSymMonFunctor (vectProj k) (qcohProj Z) (s ≫ pullback (toPoint Z)) :=
    ⟨by rw [Category.assoc, hf.1, hsE.1], fun x hx => hf.2 _ (hsE.2 _ hx)⟩
  have := (isSymmetricMonoidal_qcohProj hq Z).isCoCartesianFibration.1
  have := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have : Quasicategory (Vect k : SSet.{u + 1}) := quasicategory_of_innerFibration (vectProj k)
  have : Quasicategory (QCohTensor Z : SSet.{u + 1}) := quasicategory_of_innerFibration (qcohProj Z)
  have hN : AreNaturallyEquivalentOver (qcohProj Z) (E ≫ s ≫ pullback (toPoint Z))
      (pullback (toPoint Z)) := by
    have h : AreNaturallyEquivalentOver E (E ≫ s) (𝟙 _) :=
      areNaturallyEquivalentOver_of_rlp hr (by rw [Category.assoc, hs, Category.comp_id,
        Category.id_comp])
    simpa using h.comp_of_comm (q := qcohProj Z) (pullback (toPoint Z)) (vectProj k)
      (hf.1.trans hE.1.symm)
  refine ⟨s ≫ pullback (toPoint Z), hp, hN, fun y e => ?_, ?_⟩
  · obtain ⟨ε, hε⟩ := exists_edge_lift_of_rlp (p := dgPoints.algebra (point k))
      (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
        (isPullback_dgPoints (point k)) trivialFibrations_point)
      (a := groundPoint k) (b := (dgPointsMap (toPoint Z)).app _ y) e
    have h (v : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌) :
        evaluation (point k) v ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
          (dgPoints.algebra (point k) ▷ NFin.{u + 1}) v :=
      Subcomplex.lift_ι _ _
    refine (hM.isAssociatedFunctor_section_eval ε hε (p := s) ?_ ?_).1
    · refine (congrArg (s ≫ ·) (h (groundPoint k))).symm.trans ?_
      exact (reassoc_of% hs) _
    · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
        (congrArg (s ≫ ·) ((pullback_evaluation_ι (toPoint Z) y).trans (h _)))
  · exact FurtherNotions.exists_isEquivalenceOver_of_square (isSymmetricMonoidal_qcohProj hq (point k))
      (isSymmetricMonoidal_modProj (groundSemifree k)) (isSymmetricMonoidal_qcohProj hq Z)
      (isSymmetricMonoidal_qcohProj hq Z) hf hp (h := 𝟙 _) ⟨Category.id_comp _, fun x hx => hx⟩
      (MorphismProperty.rlp_of_isIso _ (𝟙 _)) hE hr
      ((Category.comp_id (pullback (toPoint Z))).symm ▸ hN.areNaturallyEquivalent.symm)

end DerivedGeometry.Prestack
