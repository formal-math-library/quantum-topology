import Canon.Lemmas.ComplementaryLemmas.CompactProjective.ModuleWeight
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Weighted colimits in a cocomplete linear category

A linear category is enriched in modules by its linear hom-functors. If it is cocomplete, a weighted
colimit in it is a cokernel of a map between coproducts. So a linear hom-functor that preserves
small colimits preserves small weighted colimits.
-/

universe u v

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct

namespace ComplementaryLemmas.CompactProjective

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {k : Type u} [CommRing k]

section Enrichment

variable (k) (C : Type v) [Category.{u} C] [Preadditive C] [Linear k C]

/-- A linear category is enriched in modules. -/
@[implicit_reducible]
def linearEnrichment : EnrichedCategory (ModuleCat.{u} k) C where
  Hom X Y := ModuleCat.of k (X ⟶ Y)
  id X := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (𝟙 X))
  comp X Y Z := ModuleCat.ofHom (TensorProduct.lift (Linear.comp X Y Z))
  id_comp X Y := by
    ext f
    exact (congrArg (· ≫ f) (one_smul k (𝟙 X))).trans (Category.id_comp f)
  comp_id X Y := by
    ext f
    exact (congrArg (f ≫ ·) (one_smul k (𝟙 Y))).trans (Category.comp_id f)
  assoc W X Y Z := ModuleCat.MonoidalCategory.tensor_ext₃ fun f g h => Category.assoc f g h

end Enrichment

attribute [local instance 10] linearEnrichment

section Colimit

variable {D : Type u} [EnrichedCategory (ModuleCat.{u} k) D] {C : Type v} [Category.{u} C]
  [Preadditive C] [Linear k C] {W : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)}
  {F : EnrichedFunctor (ModuleCat.{u} k) D C}

variable (F) in
/-- The map of a linear category that a functor gives. -/
def onMap {d d' : D} (f : d ⟶[ModuleCat.{u} k] d') : F.obj d ⟶ F.obj d' := (F.map d d').hom f

/-- The map of a linear category that an element of a weight gives. -/
def leg (c : Enriched.WeightedCocone W F) (d : D) (w : W.obj (op d)) : F.obj d ⟶ c.pt :=
  (c.ι d).hom w

/-- A family of maps that satisfies one relation is linear and natural in the elements of the
weight. -/
theorem exists_isNatural {n : C} (ψ : ∀ d : D, W.obj (op d) → (F.obj d ⟶ n))
    (h : ∀ (d d' : D) (w : W.obj (op d)) (f : d ⟶[ModuleCat.{u} k] d') (w' : W.obj (op d')),
      ψ d (w + act W f w') = ψ d w + onMap F f ≫ ψ d' w') :
    ∃ φ : ∀ d : D, W.obj (op d) →ₗ[k] (F.obj d ⟶ n),
      IsNatural (W := W) (F := F) (n := n) φ ∧ ∀ d w, φ d w = ψ d w := by
  have h₁ (d : D) (w w' : W.obj (op d)) (r : k) : ψ d (w + r • w') = ψ d w + r • ψ d w' := by
    let e : d ⟶[ModuleCat.{u} k] d := (eId (ModuleCat.{u} k) d).hom (1 : k)
    have hW : act W (r • e) w' = r • w' := by
      have h₁ : act W e w' = (1 : k) • w' :=
        congrArg (fun g => (g.hom (1 : k) : W.obj (op d) ⟶ W.obj (op d)).hom w') (W.map_id (op d))
      rw [act_smul, h₁, one_smul]
    have hF : onMap F (r • e) = r • 𝟙 (F.obj d) :=
      (map_smul (F.map d d).hom r e).trans (congrArg (r • ·)
        ((ConcreteCategory.congr_hom (F.map_id d) (1 : k)).trans (one_smul k (𝟙 (F.obj d)))))
    have := h d d w (r • e) w'
    rw [hW, hF] at this
    simpa using this
  have h₀ (d : D) : ψ d 0 = 0 := by
    have := h₁ d 0 0 1
    simpa using this
  refine ⟨fun d => { toFun := ψ d, map_add' := fun w w' => ?_, map_smul' := fun r w => ?_ },
    ⟨fun d d' f w => ?_⟩, fun _ _ => rfl⟩
  · simpa using h₁ d w w' 1
  · simpa [h₀] using h₁ d 0 w r
  · have := h d d' 0 f w
    rw [h₀, zero_add, zero_add] at this
    exact this

variable (W) in
/-- A relation between the elements of a weight. -/
structure Relation where
  /-- The source. -/
  src : D
  /-- The target. -/
  tgt : D
  /-- A map. -/
  map : src ⟶[ModuleCat.{u} k] tgt
  /-- An element at the source. -/
  fst : W.obj (op src)
  /-- An element at the target. -/
  snd : W.obj (op tgt)

section Presentation

variable [HasColimitsOfSize.{u, u} C]

variable (W F) in
/-- The coproduct of the diagram over the elements of a weight. -/
noncomputable abbrev elementSum : C := ∐ fun g : Σ d : D, W.obj (op d) => F.obj g.1

variable (F) in
/-- The inclusion of the term of an element. -/
noncomputable def incl (d : D) (w : W.obj (op d)) : F.obj d ⟶ elementSum W F :=
  Sigma.ι (fun g : Σ d : D, W.obj (op d) => F.obj g.1) ⟨d, w⟩

variable (F) in
/-- The map that a relation kills. -/
noncomputable def Relation.map' (r : Relation W) : F.obj r.src ⟶ elementSum W F :=
  incl F r.src (r.fst + act W r.map r.snd) -
    (incl F r.src r.fst + onMap F r.map ≫ incl F r.tgt r.snd)

variable (W F) in
/-- All relations at once. -/
noncomputable def relations : (∐ fun r : Relation W => F.obj r.src) ⟶ elementSum W F :=
  Sigma.desc fun r => r.map' F

/-- The map from the coproduct to the point of a cocone. -/
noncomputable def fromSum (c : Enriched.WeightedCocone W F) : elementSum W F ⟶ c.pt :=
  Sigma.desc fun g => leg c g.1 g.2

theorem incl_fromSum (c : Enriched.WeightedCocone W F) (d : D) (w : W.obj (op d)) :
    incl F d w ≫ fromSum c = leg c d w :=
  Sigma.ι_desc _ _

/-- A map out of the coproduct kills the relations exactly if its family satisfies them. -/
theorem relations_comp_eq_zero_iff {n : C} (m : elementSum W F ⟶ n) :
    relations W F ≫ m = 0 ↔ ∀ r : Relation W, incl F r.src (r.fst + act W r.map r.snd) ≫ m =
      incl F r.src r.fst ≫ m + onMap F r.map ≫ incl F r.tgt r.snd ≫ m := by
  have h (r : Relation W) : Sigma.ι (fun r : Relation W => F.obj r.src) r ≫ relations W F ≫ m =
      incl F r.src (r.fst + act W r.map r.snd) ≫ m -
        (incl F r.src r.fst ≫ m + onMap F r.map ≫ incl F r.tgt r.snd ≫ m) := by
    rw [relations, Sigma.ι_desc_assoc, Relation.map', Preadditive.sub_comp, Preadditive.add_comp,
      Category.assoc]
  refine ⟨fun h₀ r => ?_, fun h₀ => Sigma.hom_ext _ _ fun r => ?_⟩
  · rw [← sub_eq_zero, ← h, h₀, comp_zero]
  · rw [h, h₀, sub_self, comp_zero]

theorem relations_fromSum (c : Enriched.WeightedCocone W F) :
    relations W F ≫ fromSum c = 0 := by
  rw [relations_comp_eq_zero_iff]
  intro r
  rw [incl_fromSum, incl_fromSum, incl_fromSum]
  exact (map_add (c.ι r.src).hom _ _).trans
    (congrArg (leg c r.src r.fst + ·) ((isNatural_ι c).act r.src r.tgt r.map r.snd))

/-- A weighted colimit in a linear category is a cokernel of a map between coproducts. -/
noncomputable def isColimitFromSum {c : Enriched.WeightedCocone W F} (hc : c.IsColimit) :
    IsColimit (CokernelCofork.ofπ (fromSum c) (relations_fromSum c)) := by
  have key {n : C} (m : elementSum W F ⟶ n) (hm : relations W F ≫ m = 0) :
      ∃! g : c.pt ⟶ n, fromSum c ≫ g = m := by
    obtain ⟨φ, hφ, h⟩ := exists_isNatural (F := F) (fun d w => incl F d w ≫ m)
      fun d d' w f w' => (relations_comp_eq_zero_iff m).1 hm ⟨d, d', f, w, w'⟩
    obtain ⟨g, hg, hu⟩ := (isColimit_iff c).1 hc n φ hφ
    refine ⟨g, Sigma.hom_ext _ _ fun a => ?_, fun g' hg' => hu g' fun d w => ?_⟩
    · exact (Sigma.ι_desc_assoc _ _ _).trans ((hg a.1 a.2).trans (h a.1 a.2))
    · exact ((incl_fromSum c d w =≫ g').symm.trans ((Category.assoc _ _ _).trans
        (incl F d w ≫= hg'))).trans (h d w).symm
  exact CokernelCofork.IsColimit.ofπ _ _ (fun m hm => (key m hm).choose)
    (fun m hm => (key m hm).choose_spec.1) fun m hm g hg => (key m hm).choose_spec.2 g hg

/-- If the linear hom-functor out of an object of a cocomplete linear category preserves small
colimits, the enriched hom-functor preserves small weighted colimits. -/
theorem isColimit_map_of_preservesColimits {c : Enriched.WeightedCocone W F} (hc : c.IsColimit)
    (x : C) [PreservesColimitsOfSize.{u, u} ((linearCoyoneda k C).obj (op x))] :
    (c.map (closedEnrichedCoyoneda (ModuleCat.{u} k) x)).IsColimit := by
  let H := (linearCoyoneda k C).obj (op x)
  have : PreservesFiniteColimits H := PreservesColimitsOfSize.preservesFiniteColimits.{u, u} H
  have h₁ := isColimitCofanMkObjOfIsColimit H _ _
    (coproductIsCoproduct fun g : Σ d : D, W.obj (op d) => F.obj g.1)
  have h₂ := isColimitCofanMkObjOfIsColimit H _ _
    (coproductIsCoproduct fun r : Relation W => F.obj r.src)
  have h₃ := isColimitCoforkMapOfIsColimit' H _ (isColimitFromSum hc)
  rw [isColimit_iff]
  intro n φ hφ
  let ψ (d : D) (w : W.obj (op d)) : H.obj (F.obj d) ⟶ n := φ d w
  have hψ (r : Relation W) : ψ r.src (r.fst + act W r.map r.snd) =
      ψ r.src r.fst + H.map (onMap F r.map) ≫ ψ r.tgt r.snd :=
    (map_add (φ r.src) _ _).trans
      (congrArg (ψ r.src r.fst + ·) (hφ.act r.src r.tgt r.map r.snd))
  let m : H.obj (elementSum W F) ⟶ n := Cofan.IsColimit.desc h₁ fun g => ψ g.1 g.2
  have hm (d : D) (w : W.obj (op d)) : H.map (incl F d w) ≫ m = ψ d w :=
    Cofan.IsColimit.fac h₁ (fun g => ψ g.1 g.2) ⟨d, w⟩
  have hr : H.map (relations W F) ≫ m = 0 := by
    refine Cofan.IsColimit.hom_ext h₂ _ _ fun r => ?_
    have : H.map (Sigma.ι (fun r : Relation W => F.obj r.src) r) ≫ H.map (relations W F) ≫ m =
        0 := by
      rw [← H.map_comp_assoc, relations, Sigma.ι_desc, Relation.map', H.map_sub, H.map_add,
        H.map_comp, Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, hm, hm, hm, hψ,
        sub_self]
    exact this.trans comp_zero.symm
  have hl (d : D) (w : W.obj (op d)) (g : H.obj c.pt ⟶ n) :
      H.map (leg c d w) ≫ g = H.map (incl F d w) ≫ H.map (fromSum c) ≫ g := by
    rw [← H.map_comp_assoc, incl_fromSum]
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' h₃ m hr
  refine ⟨g, fun d w => (hl d w g).trans ((H.map (incl F d w) ≫= hg).trans (hm d w)),
    fun g' hg' => ?_⟩
  refine Cofork.IsColimit.hom_ext h₃ (Eq.trans ?_ hg.symm)
  exact Cofan.IsColimit.hom_ext h₁ _ _ fun a =>
    ((hl a.1 a.2 g').symm.trans (hg' a.1 a.2)).trans (hm a.1 a.2).symm

end Presentation

end Colimit

end ComplementaryLemmas.CompactProjective
