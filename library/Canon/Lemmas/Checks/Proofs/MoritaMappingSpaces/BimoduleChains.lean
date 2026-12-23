import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ArrowLevels
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.BimoduleFibre
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ShortShapes
import Canon.Lemmas.InfinityCat.Proofs.MapsOverEquivalence

/-!
# Chains of bimodules between two algebras as a strict fibre

In the uple space of composite algebras for one tensor product the chains of maps of bimodules
between two fixed algebras are the strict fibre of source and target over these algebras.

## Main results

* `Checks.MoritaMapping.bimoduleChains`: chains of maps of bimodules among those of all algebras.
* `Checks.MoritaMapping.isPullback_bimoduleChains`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat.NUpleSimplicialSpace hiding core
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Checks.MoritaMapping

/-- The degenerate images of the object given by an algebra are the constant chains of it. -/
theorem exists_objPoint_eq {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)}
    {A : NDelta.{u} (m + 1) ⟶ C} (h : PredStable p (DeltaAlg.IsComposite p)) {x : (predUple h).Obj}
    (hx : objMap (predUpleIncl h) x = algObj A) (k : (Fin (m + 1) → SimplexCategory)ᵒᵖ)
    (c : Δ[0] ⟶ (core ((ihom (stdSimplex.{u}.obj (k.unop (Fin.last m)))).obj
      (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k.unop) : SSet.{u})) : SSet.{u}))
    (hc : c = ((predUple h).objPoint x).app k) :
    ∃ a : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k.unop) : SSet.{u}),
      a ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)) ∧
        MonoidalClosed.uncurry (c ≫ (core _).ι) = snd _ _ ≫ a := by
  let K := (consFunctor (m + 1)).obj (⦋0⦌, k.unop)
  let Q := predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k.unop)
  let z := homVertexEquiv _ _ (NDelta.overProj.{u} (levelShape ⦋0⦌ k.unop) ≫ A)
  have e : MonoidalClosed.uncurry (c ≫ (core _).ι) ≫ Q.ι = SSet.const z := by
    have e₀ : c ≫ predIncl p _ K =
        SSet.const ((((algAmbient (m + 1)).obj C).map (toZero K).op).app _ (algObj A)) := by
      subst hc
      have e₀ := congrArg (fun t => t.app k) (objPoint_comp_curryMap (predUpleIncl h) x)
      rw [hx] at e₀
      exact e₀
    have e₁ : (c ≫ (core _).ι) ≫ (ihom (stdSimplex.{u}.obj (k.unop (Fin.last m)))).map Q.ι =
        SSet.const (homVertexEquiv _ _ (SSet.const z)) :=
      (Category.assoc _ _ _).trans (e₀.trans (congrArg SSet.const (algAmbient_map_const _ _)))
    rw [← MonoidalClosed.uncurry_natural_right, e₁, uncurry_const_eq_fst_comp,
      Equiv.symm_apply_apply, SSet.comp_const]
  let v : Δ[0] ⟶ stdSimplex.{u}.obj (k.unop (Fin.last m)) :=
    SSet.const (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
  refine ⟨lift v (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ (core _).ι), ?_, (cancel_mono Q.ι).1 ?_⟩
  · rw [Category.assoc, e, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, e, SSet.comp_const, SSet.comp_const]

/-- A morphism of shapes of one place. -/
def single {I J : Fin 1 → SimplexCategory} (f : I 0 ⟶ J 0) : I ⟶ J :=
  Fin.cases f fun j => j.elim0

/-- Morphisms of shapes of one place agree when they agree there. -/
theorem single_ext {I J : Fin 1 → SimplexCategory} {f g : I ⟶ J} (h : f 0 = g 0) : f = g :=
  funext fun i => by rwa [Subsingleton.elim i 0]

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1} (h : PredStable p (DeltaAlg.IsComposite p))
  (hp : IsDeltaMonoidal 1 p)
  (hg : ∀ (k : Fin 1) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) (A B : NDelta.{u} 1 ⟶ C)

/-- Bimodules as composite algebras of the shape of a level. -/
def toLevel (k : Fin 1 → SimplexCategory) : (bimodules p A B : SSet.{u}) ⟶
    (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋1⦌ k) : SSet.{u}) :=
  Subcomplex.homOfLE (bimodules_le fun _ => isComposite_iff_of_le_one hp hg fun _ => le_rfl) ≫
    restrAlg h (single (𝟙 ⦋1⦌))

/-- Chains of maps of bimodules as chains of maps of composite algebras. -/
def bimoduleChains : ofSimplicial.obj (classifyingDiagram (bimodules p A B : SSet.{u})) ⟶
    (predUple h).curry _⦋1⦌ where
  app k := coreMap ((ihom (stdSimplex.{u}.obj (k.unop 0))).map (toLevel h hp hg A B k.unop))
  naturality k k' φ := by
    let g : levelShape ⦋1⦌ k'.unop ⟶ levelShape ⦋1⦌ k.unop := levelMap (𝟙 ⦋1⦌) φ.unop
    have e : toLevel h hp hg A B k.unop ≫ restrAlg h g = toLevel h hp hg A B k'.unop := by
      rw [toLevel, toLevel, Category.assoc, ← FurtherTheory.restrAlg_comp]
      exact congrArg (fun t => _ ≫ restrAlg h t) (single_ext rfl)
    change coreMap ((MonoidalClosed.pre (stdSimplex.{u}.map (φ.unop 0))).app _) ≫
        coreMap ((ihom (stdSimplex.{u}.obj (k'.unop 0))).map (toLevel h hp hg A B k'.unop)) =
      coreMap ((ihom (stdSimplex.{u}.obj (k.unop 0))).map (toLevel h hp hg A B k.unop)) ≫
        coreMap ((ihom (stdSimplex.{u}.obj (k.unop 0))).map (restrAlg h g) ≫
          (MonoidalClosed.pre (stdSimplex.{u}.map (φ.unop 0))).app _)
    rw [← coreMap_comp, ← coreMap_comp]
    refine congrArg coreMap (Eq.trans ?_ (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (· ≫ _) (((congrArg (ihom _).map e).symm.trans
      (CategoryTheory.Functor.map_comp _ _ _))))
    exact ((MonoidalClosed.pre (stdSimplex.{u}.map (φ.unop 0))).naturality _).symm

variable {A B}

/-- Restriction of composite algebras between two shapes of one place with the same length. -/
def restrIso {I J : Fin 1 → SimplexCategory} (f : I 0 ≅ J 0) :
    (predAlg p (DeltaAlg.IsComposite p) J : SSet.{u}) ≅
      (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) where
  hom := restrAlg h (single f.hom)
  inv := restrAlg h (single f.inv)
  hom_inv_id := by
    rw [← FurtherTheory.restrAlg_comp, ← FurtherTheory.restrAlg_id h]
    exact congrArg (restrAlg h) (single_ext f.inv_hom_id)
  inv_hom_id := by
    rw [← FurtherTheory.restrAlg_comp, ← FurtherTheory.restrAlg_id h]
    exact congrArg (restrAlg h) (single_ext f.hom_inv_id)

/-- The bimodules are the strict fibre of restriction to the two ends, in the shapes of a level. -/
theorem isPullback_toLevel (k : Fin 1 → SimplexCategory)
    {a b : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k) : SSet.{u})}
    (ha : a ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)))
    (hb : b ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ B))) :
    IsPullback (toLevel h hp hg A B k) (stdSimplex.isTerminalObj₀.from _)
      (lift (restrAlg h (levelEnd k 0)) (restrAlg h (levelEnd k 1))) (lift a b) := by
  let e₁ := restrIso h (I := levelShape ⦋1⦌ k) (J := fun _ => ⦋1⦌) (Iso.refl _)
  let e₀ := restrIso h (I := levelShape ⦋0⦌ k) (J := zeroIndex 1) (Iso.refl _)
  have e : ∀ {D : NDelta.{u} 1 ⟶ C}
      {d : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k) : SSet.{u})},
      d ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ D)) →
      (d ≫ e₀.inv) ≫ (predAlg p _ _).ι =
        SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ D)) := fun {D d} hd => by
    have h₁ : e₀.inv ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι =
        (predAlg p (DeltaAlg.IsComposite p) _).ι ≫
          (MonoidalClosed.pre (overMap.{u} (single (𝟙 ⦋0⦌)))).app C :=
      Subcomplex.lift_ι _ (range_restrAlg_le h _)
    rw [Category.assoc, h₁, ← Category.assoc, hd, SSet.const_comp]
    refine congrArg SSet.const ((homVertexEquiv _ _).symm.injective ?_)
    rw [InfinityCat.homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  refine (isPullback_bimodules h (fun _ => isComposite_iff_of_le_one hp hg fun _ => le_rfl) (e ha)
    (e hb)).of_iso (Iso.refl _) e₁ (Iso.refl _) (MonoidalCategory.tensorIso e₀ e₀) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · have e : ∀ v : Fin 2, restrAlg h (endMap v) ≫ e₀.hom = e₁.hom ≫ restrAlg h (levelEnd k v) :=
      fun v => (FurtherTheory.restrAlg_comp h _ _).symm.trans ((congrArg (restrAlg h)
        (show single (𝟙 ⦋0⦌) ≫ endMap v = levelEnd k v ≫ single (𝟙 ⦋1⦌) from single_ext rfl)).trans
          (FurtherTheory.restrAlg_comp h _ _))
    rw [MonoidalCategory.tensorIso_hom, CartesianMonoidalCategory.lift_map,
      CartesianMonoidalCategory.comp_lift, e, e]
  · rw [MonoidalCategory.tensorIso_hom, CartesianMonoidalCategory.lift_map, Category.assoc,
      Category.assoc, e₀.inv_hom_id, Category.comp_id, Category.comp_id]
    exact (Category.id_comp _).symm

include hp hg in
/-- An algebra is an object of the infinity-category of composite algebras of the shape of a
point. -/
theorem exists_point_predAlg (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A) :
    ∃ a : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (zeroIndex 1) : SSet.{u}),
      a ≫ (predAlg p _ _).ι = SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)) := by
  have h := (isComposite_iff_of_le_one hp hg fun _ => Nat.zero_le 1).2
    ((isDeltaAlg_overProj_zero_comp_iff p A).2 hA)
  have hm : homVertexEquiv _ _ (NDelta.overProj.{u} (zeroIndex 1) ≫ A) ∈
      (predAlg p (DeltaAlg.IsComposite p) (zeroIndex 1)).obj (op ⦋0⦌) := by
    rw [predAlg_isComposite]
    exact (homVertexEquiv_mem_compositeAlg_iff p _ _).2 h
  exact ⟨SSet.const ⟨_, hm⟩, SSet.const_comp _ _⟩

include h hp hg in
/-- Bimodules between two algebras form an infinity-category. -/
theorem quasicategory_bimodules (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p B) : Quasicategory (bimodules p A B : SSet.{u}) := by
  obtain ⟨a, ha⟩ := exists_point_predAlg hp hg hA
  obtain ⟨b, hb⟩ := exists_point_predAlg hp hg hB
  have : InnerFibration (lift (restrAlg h (endMap 0)) (restrAlg h (endMap 1))) :=
    innerFibration_lift_restrAlg h hp.isCoCartesianFibration.1
      (fun _ => ⟨fun _ _ _ => SimplexCategory.isTerminalZero.hom_ext _ _⟩)
      (fun _ => ⟨fun _ _ _ => SimplexCategory.isTerminalZero.hom_ext _ _⟩) (i := 0)
      fun _ _ => (zero_ne_one : (0 : Fin 2) ≠ 1)
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (bimodules p A B : SSet.{u})) :=
    ⟨MorphismProperty.of_isPullback (isPullback_bimodules h
      (fun _ => isComposite_iff_of_le_one hp hg fun _ => le_rfl) ha hb) InnerFibration.mem⟩
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  exact quasicategory_of_innerFibration (stdSimplex.isTerminalObj₀.from _)

/-- The chains of maps of bimodules between two algebras are the chains of maps of composite
algebras whose ends are constant at them. -/
theorem isPullback_bimoduleChains {x y : (predUple h).Obj}
    (hx : objMap (predUpleIncl h) x = algObj A) (hy : objMap (predUpleIncl h) y = algObj B)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsPullback ((bimoduleChains h hp hg A B).app k) ((toTerminal _).app k)
      (endsAt (predUple h).curry k)
      (lift (((predUple h).objPoint x).app k) (((predUple h).objPoint y).app k)) := by
  obtain ⟨a, ha, ha'⟩ := exists_objPoint_eq h hx k _ rfl
  obtain ⟨b, hb, hb'⟩ := exists_objPoint_eq h hy k _ rfl
  have : InnerFibration p := hp.isCoCartesianFibration.1
  have := innerFibration_ends h k.unop
  have hQ : ∀ I : Fin 1 → SimplexCategory,
      Quasicategory (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) := fun I =>
    quasicategory_inf_fullSubcomplex _ _
  have := hQ (levelShape ⦋0⦌ k.unop)
  have := hQ (levelShape ⦋1⦌ k.unop)
  rw [endsAt, vertexAt_predUple, vertexAt_predUple]
  exact isPullback_coreMap_ihom_map (liftsEquivalences_ends h k.unop)
    (isPullback_toLevel h hp hg k.unop ha hb) _ ha' hb' _

end Checks.MoritaMapping

end
