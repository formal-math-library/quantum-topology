import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Condensation.Proofs.Locality.CollapsedProduct
import Canon.HigherFusion.Condensation.Proofs.Locality.Interface
import Canon.HigherFusion.Condensation.Proofs.Locality.SplitTransport
import Canon.HigherFusion.Condensation.Proofs.Locality.Suspension
import Canon.HigherFusion.Condensation.Proofs.Locality.VertexConstantLines

/-!
# The suspension step

If restriction along `f`, multiplied by any higher category, is an equivalence into condensation
complete targets, so is restriction along the suspension of `f`. The maps out of a product with
a suspension are maps into the exponential constant over the vertices, on which restriction along
`f` is tested against the suspensions of higher categories.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_postcomp_splitSuspension`
* `HigherFusion.Condensation.isWeakEquivalence_precomp_whiskerLeft_suspension_map`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits HigherCat HigherCat.NUpleSimplicialSpace

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The suspension of the empty diagram has the two objects of every suspension as vertices. -/
instance isIso_vertexRestriction_fromEmpty (C : NUpleSimplicialSpace.{u} n) :
    IsIso ((vertexRestriction n).map ((splitSuspension n).map (fromEmpty C))) := by
  have : ∀ k, IsIso (((vertexRestriction n).map ((splitSuspension n).map (fromEmpty C))).app k) :=
    fun k => by
      have : ∀ j, IsIso ((((vertexRestriction n).map
          ((splitSuspension n).map (fromEmpty C))).app k).app j) := fun j =>
        (isIso_iff_bijective _).2 ⟨fun x y h => SuspensionSimplex.ext
            (congrArg (fun t => t.1.1.down) h)
            ((eq_none_of_empty x).trans (eq_none_of_empty y).symm),
          fun y => by
            obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := y
            obtain rfl : z = none := hz.2 (congrArg c.toOrderHom
              (Subsingleton.elim (α := Fin 1) _ _))
            exact ⟨⟨(⟨c⟩, none), iff_of_true rfl (hz.1 rfl)⟩, rfl⟩⟩
      exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The two objects are degenerate everywhere. -/
instance isIso_constFirstCounit_empty :
    IsIso (constFirstCounit ((splitSuspension.{u} n).obj (emptyDiagram n))) := by
  have : ∀ p, IsIso ((constFirstCounit ((splitSuspension.{u} n).obj (emptyDiagram n))).app p) :=
    fun p => by
      have : ∀ j, IsIso (((constFirstCounit
          ((splitSuspension.{u} n).obj (emptyDiagram n))).app p).app j) := fun j =>
        (isIso_iff_bijective _).2 ⟨fun x y h => by
            obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := x
            obtain ⟨⟨⟨d⟩, w⟩, hw⟩ := y
            refine SuspensionSimplex.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
              (funext fun i => ?_))) ((eq_none_of_empty _).trans (eq_none_of_empty _).symm)
            obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
            exact congrArg (fun t => t.1.1.down.toOrderHom (0 : Fin _)) h,
          fun y => by
            obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := y
            obtain rfl : z = none := eq_none_of_empty ⟨(⟨c⟩, z), hz⟩
            refine ⟨⟨(⟨SimplexCategory.const _ _ (c.toOrderHom 0)⟩, none), iff_of_true rfl rfl⟩,
              SuspensionSimplex.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
                (funext fun i => ?_))) ((eq_none_of_empty _).trans (eq_none_of_empty _).symm)⟩
            exact le_antisymm (c.toOrderHom.monotone (Fin.zero_le i))
              ((hz.1 rfl).symm ▸ c.toOrderHom.monotone (Fin.le_last i))⟩
      exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The suspension of a product collapses the second factor over the two objects. -/
theorem isCollapse_suspension (C A : NUpleSimplicialSpace.{u} n) :
    IsCollapse A ((splitSuspension n).map (fromEmpty C))
      ((β_ _ _).hom ≫ suspensionTensorCollapse C A)
      ((splitSuspension n).map (fromEmpty (C ⊗ A))) where
  sameVertices := inferInstance
  isPushout := (isPushout_suspensionTensorCollapse C A).of_iso (β_ _ _) (β_ _ _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

variable {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B)

/-- The collapses are natural in the second factor. -/
theorem suspensionCollapse_naturality (C : NUpleSimplicialSpace.{u} n) :
    (constFirst n).map f ▷ (splitSuspension n).obj C ≫ (β_ _ _).hom ≫
        suspensionTensorCollapse C B =
      ((β_ _ _).hom ≫ suspensionTensorCollapse C A) ≫ (splitSuspension n).map (C ◁ f) := by
  rw [BraidedCategory.braiding_naturality_left_assoc, suspensionTensorCollapse_naturality,
    Category.assoc]

/-- The maps out of the empty diagram are natural. -/
theorem map_fromEmpty_comp (C : NUpleSimplicialSpace.{u} n) :
    (splitSuspension n).map (fromEmpty (C ⊗ A)) ≫ (splitSuspension n).map (C ◁ f) =
      (splitSuspension n).map (fromEmpty (C ⊗ B)) := by
  rw [← Functor.map_comp]
  congr 1
  exact NatTrans.ext (funext fun K => NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun x => PEmpty.elim x))

/-- Restriction along a map over the split index is the restriction over the usual index. -/
theorem isWeakEquivalence_precomp_split_iff {X Y G : NUpleSimplicialSpace.{u} (n + 1)} (g : X ⟶ Y)
    (kG : ∀ K, SSet.KanComplex (G.obj K)) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp ((splitFirstIndex n).map g)
        (split (Canon.InjectiveReplacement.obj G))) ↔
      IsWeakEquivalence (coherentNat.precomp g G) := by
  rw [isWeakEquivalence_precomp_iff_of_levelwise g (Canon.InjectiveReplacement.unit G) kG
      (Canon.InjectiveReplacement.isInjectivelyFibrant kG).kanComplex_obj
      (isWeakEquivalence_cobar_unit G),
    isWeakEquivalence_coherentNat_precomp_iff _
      (Canon.InjectiveReplacement.isInjectivelyFibrant kG),
    ← Bridge.isWeakEquivalence_iff]
  exact isWeakEquivalence_precomp_whiskerLeft_iff (splitEquivalence n) g _

variable {f} {G : NUpleSimplicialSpace.{u} (n + 1)}

/-- **Restriction tested on suspensions.** If restriction along `f` is inverted, the restriction
of exponentials constant over the vertices of a condensation complete space is a weak equivalence
on maps out of the suspension of every complete n-fold Segal space. -/
theorem isWeakEquivalence_postcomp_splitSuspension (hf : IsInvertedByComplete f)
    (hG : IsCompleteNFoldSegal G) (cG : IsCondensationComplete G)
    {C : NUpleSimplicialSpace.{u} n} (hC : IsCompleteNFoldSegal C) :
    Canon.IsWeakEquivalence (Canon.mapSpace.postcomp ((splitSuspension n).obj C)
      (vertexConstantMap (split (Canon.InjectiveReplacement.obj G)) f)) := by
  have h : IsWeakEquivalence (coherentNat.precomp (suspension.map (C ◁ f)) G) :=
    isWeakEquivalence_precomp_suspension_map _ (fun K => hG.2.1 K.unop) fun x y =>
      hf C _ hC (isCompleteNFoldSegal_homSpace hG x y) (cG.1 x y)
  exact (isCollapse_suspension C A).isWeakEquivalence_postcomp (isCollapse_suspension C B)
    (suspensionCollapse_naturality f C) (map_fromEmpty_comp f C)
    ((isWeakEquivalence_precomp_split_iff _ fun K => hG.2.1 K.unop).2 h)

/-- At the vertex the restriction of exponentials constant over the vertices is an isomorphism. -/
theorem isIso_vertexRestriction_vertexConstantMap (D : SplitIndex n ⥤ SSet.{u}) (f : A ⟶ B) :
    IsIso ((vertexRestriction n).map (vertexConstantMap D f)) := by
  have h : (vertexRestriction n).map (vertexConstantMap D f) ≫ (vertexConstantVertexIso A D).hom =
      (vertexConstantVertexIso B D).hom := by
    simp only [vertexConstantVertexIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
    rw [← Category.assoc, ← Functor.map_comp, vertexConstantMap_snd]
  exact IsIso.of_isIso_fac_right h

section Product

variable (A) (P X : SplitIndex n ⥤ SSet.{u})

/-- Moving a factor past the diagram constant in the first index. -/
noncomputable def swapFactor :
    (constFirst n).obj A ⊗ (P ⊗ X) ≅ P ⊗ ((constFirst n).obj A ⊗ X) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) X ≪≫ α_ _ _ _

/-- Moving a factor is natural in the last one. -/
theorem swapFactor_natural {Y : SplitIndex n ⥤ SSet.{u}} (ι : Y ⟶ X) :
    (constFirst n).obj A ◁ (P ◁ ι) ≫ (swapFactor A P X).hom =
      (swapFactor A P Y).hom ≫ P ◁ ((constFirst n).obj A ◁ ι) := by
  simp only [swapFactor, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- Moving a factor is natural in the constant one. -/
theorem swapFactor_natural_left {A' : NUpleSimplicialSpace.{u} n} (f : A ⟶ A') :
    (constFirst n).map f ▷ (P ⊗ X) ≫ (swapFactor A' P X).hom =
      (swapFactor A P X).hom ≫ P ◁ ((constFirst n).map f ▷ X) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [swapFactor]) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [swapFactor]) (by simp [swapFactor])

/-- Moved past, the factor is forgotten by the projection. -/
theorem swapFactor_snd :
    (swapFactor A P X).hom ≫ P ◁ snd ((constFirst n).obj A) X = snd _ _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [swapFactor]) (by simp [swapFactor])

variable {A P X}

/-- Multiplying a collapse gives a collapse. -/
theorem IsCollapse.whiskerLeft {Y Q : SplitIndex n ⥤ SSet.{u}} {ι : Y ⟶ X}
    {q : (constFirst n).obj A ⊗ X ⟶ Q} {s : Y ⟶ Q} (h : IsCollapse A ι q s) :
    IsCollapse A (P ◁ ι) ((swapFactor A P X).hom ≫ P ◁ q) (P ◁ s) where
  sameVertices :=
    haveI := h.sameVertices
    inferInstanceAs (IsIso ((vertexRestriction n).obj P ◁ (vertexRestriction n).map ι))
  isPushout := by
    have := (ihom.adjunction P).leftAdjoint_preservesColimits.{0, 0}
    exact (h.isPushout.map (tensorLeft P)).of_iso (swapFactor A P Y).symm (swapFactor A P X).symm
      (Iso.refl _) (Iso.refl _)
      (by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
          swapFactor_natural]
        rfl)
      (by
        change P ◁ snd ((constFirst n).obj A) Y ≫ 𝟙 _ =
          (swapFactor A P Y).inv ≫ snd ((constFirst n).obj A) (P ⊗ Y)
        rw [Category.comp_id, Iso.eq_inv_comp, swapFactor_snd])
      (by simp) (by simp)

end Product

/-- Up to isomorphism the unit is omitted. -/
theorem isWeakEquivalence_precomp_unit_whiskerLeft_iff (P Z : SplitIndex n ⥤ SSet.{u}) (f : A ⟶ B) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp
        (P ◁ (splitSuspension n).map (𝟙_ (NUpleSimplicialSpace.{u} n) ◁ f)) Z) ↔
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp (P ◁ (splitSuspension n).map f) Z) := by
  let e : ∀ C : NUpleSimplicialSpace.{u} n, P ⊗ (splitSuspension n).obj (𝟙_ _ ⊗ C) ≅
      P ⊗ (splitSuspension n).obj C := fun C => whiskerLeftIso P ((splitSuspension n).mapIso (λ_ C))
  have h : P ◁ (splitSuspension n).map (𝟙_ (NUpleSimplicialSpace.{u} n) ◁ f) ≫ (e B).hom =
      (e A).hom ≫ P ◁ (splitSuspension n).map f := by
    simp only [e, whiskerLeftIso_hom, Functor.mapIso_hom, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.map_comp, leftUnitor_naturality]
  have hA := isIso_precomp (e A).hom Z
  have hB := isIso_precomp (e B).hom Z
  rw [← Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
      (Canon.mapSpace.precomp (e B).hom Z)), ← Canon.mapSpace.precomp_comp, h,
    Canon.mapSpace.precomp_comp]
  exact Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)

/-- **Products with suspensions.** If composition with the restriction of exponentials is a weak
equivalence out of the products with the suspensions of the unit and of the empty diagram, then
restriction along the product with the suspended map is one. -/
theorem isWeakEquivalence_precomp_whiskerLeft_suspension_map {Z : SplitIndex n ⥤ SSet.{u}}
    (hZ : Canon.IsInjectivelyFibrant Z) (P : SplitIndex n ⥤ SSet.{u}) (f : A ⟶ B)
    (h : ∀ C : NUpleSimplicialSpace.{u} n, C = 𝟙_ _ ∨ C = emptyDiagram n →
      Canon.IsWeakEquivalence
        (Canon.mapSpace.postcomp (P ⊗ (splitSuspension n).obj C) (vertexConstantMap Z f))) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (P ◁ (splitSuspension n).map f) Z) := by
  have : Mono (P ◁ (splitSuspension n).map (fromEmpty (𝟙_ (NUpleSimplicialSpace.{u} n)))) :=
    ⟨fun u v huv => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using congrArg (· ≫ fst _ _) huv)
      ((cancel_mono ((splitSuspension n).map (fromEmpty (𝟙_ (NUpleSimplicialSpace.{u} n))))).1
        (by simpa using congrArg (· ≫ snd _ _) huv))⟩
  refine (isWeakEquivalence_precomp_unit_whiskerLeft_iff P Z f).1 ?_
  refine (isCollapse_suspension (𝟙_ _) A).whiskerLeft.isWeakEquivalence_precomp
    (isCollapse_suspension (𝟙_ _) B).whiskerLeft ?_ ?_ hZ (h _ (.inl rfl)) (h _ (.inr rfl))
  · rw [← Category.assoc, swapFactor_natural_left, Category.assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      suspensionCollapse_naturality]
  · rw [← MonoidalCategory.whiskerLeft_comp, map_fromEmpty_comp]

end HigherFusion.Condensation
