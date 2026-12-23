import Canon.HigherCat.EssentiallyConstant
import Canon.HigherCat.PicardCompletion
import Canon.CobordismProgram.InvertibleTheories.Proofs.Picard.Constant
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# The maximal Picard subgroupoid is a higher Picard groupoid

For a symmetric monoidal `(∞, n)`-category `C`, the maximal Picard subgroupoid is again one: its
levels are unions of components of those of `C`, compatible with the Segal maps, and its values
are weakly equivalent to constant diagrams, hence complete. In it every object and every morphism
is invertible.

## Main statements

* `CobordismProgram.isSymmetricMonoidalComplete_picardSubgroupoid`
* `CobordismProgram.isHigherPicardGroupoid_picardSubgroupoid`
* `CobordismProgram.isEssentiallyConstantDiagram_picardSubgroupoid`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace TensorCat

universe u

namespace CobordismProgram

/-- A component inclusion is injective on path components. -/
theorem π₀_mk_eq_of_componentInclusion {A X : SSet.{u}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) {x y : A _⦋0⦌}
    (h : SSet.π₀.mk (i.app (op ⦋0⦌) x) = SSet.π₀.mk (i.app (op ⦋0⦌) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  suffices key : ∀ a b : X _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk b → ∀ x y : A _⦋0⦌,
      i.app (op ⦋0⦌) x = a → i.app (op ⦋0⦌) y = b → SSet.π₀.mk x = SSet.π₀.mk y from
    key _ _ h x y rfl rfl
  intro a b hab
  rw [SSet.π₀.mk_eq_mk_iff] at hab
  induction hab with
  | rel a b h =>
    intro x y hx hy
    obtain ⟨e⟩ := h
    obtain ⟨a', ha'⟩ := hi.mem_range e.edge (SimplexCategory.δ 1) ⟨x, hx.trans e.src_eq.symm⟩
    have hδ : ∀ j : Fin 2, i.app (op ⦋0⦌) (A.map (SimplexCategory.δ j).op a') =
        X.map (SimplexCategory.δ j).op e.edge := fun j => by
      rw [NatTrans.naturality_apply, ha']
    exact SSet.π₀.sound (SSet.Edge.mk a'
      (hi.injective _ ((hδ 1).trans (e.src_eq.trans hx.symm)))
      (hi.injective _ ((hδ 0).trans (e.tgt_eq.trans hy.symm))))
  | refl a => intro x y hx hy; rw [hi.injective _ (hx.trans hy.symm)]
  | symm a b _ ih => intro x y hx hy; exact (ih y x hy hx).symm
  | trans a b c hab _ ih ih' =>
    intro x y hx hy
    obtain ⟨z, hz⟩ := (hi.mem_range_of_π₀_eq ((SSet.π₀.mk_eq_mk_iff _ _).2 hab)).1 ⟨x, hx⟩
    exact (ih x z hx hz).trans (ih' z y hz hy)

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The inverse of an invertible object is invertible. -/
theorem isInvertibleObj_of_inverse {x y : (C.obj (1 : ℕ)).Obj} {p : (C.obj (2 : ℕ)).Obj}
    {e : (C.obj (0 : ℕ)).Obj}
    (h₀ : IsEquivalentObj (C.obj (1 : ℕ)) (objMap (C.map (SegalGamma.segalMorphism 2 0)) p) x)
    (h₁ : IsEquivalentObj (C.obj (1 : ℕ)) (objMap (C.map (SegalGamma.segalMorphism 2 1)) p) y)
    (h₂ : IsEquivalentObj (C.obj (1 : ℕ)) (objMap (C.map foldMorphism) p)
      (objMap (C.map unitMorphism) e)) : IsInvertibleObj C y := by
  let swap : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![2, 1]
  have hswap : ∀ (g g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)),
      swap ≫ g = g' → objMap (C.map g) (objMap (C.map swap) p) = objMap (C.map g') p :=
    fun g g' h => (app_map_comp _ _ _ _).trans (by subst h; rfl)
  refine ⟨x, objMap (C.map swap) p, e, ?_, ?_, ?_⟩
  · rw [hswap _ (SegalGamma.segalMorphism 2 1) (SegalGamma.hom_ext fun j => by fin_cases j <;> rfl)]
    exact h₁
  · rw [hswap _ (SegalGamma.segalMorphism 2 0) (SegalGamma.hom_ext fun j => by fin_cases j <;> rfl)]
    exact h₀
  · rw [hswap _ foldMorphism (SegalGamma.hom_ext fun j => by fin_cases j <;> rfl)]
    exact h₂

variable (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- Equivalence of objects over `⟨1⟩` is being joined by a path. -/
theorem isEquivalentObj_iff_π₀ (x y : (C.obj (1 : ℕ)).Obj) :
    IsEquivalentObj (C.obj (1 : ℕ)) x y ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) x y

include hC in
/-- An object over `⟨k⟩` is kept when its components are invertible. -/
theorem mem_range_inclusion_obj {k : ℕ} (t : (C.obj k).Obj)
    (ht : ∀ β, IsInvertibleObj C (objMap (C.map (SegalGamma.segalMorphism k β)) t)) :
    t ∈ Set.range ((((picardSubgroupoid.inclusion C).app k).app
      (op (zeroIndex n))).app (op ⦋0⦌)) := by
  refine mem_range_inclusion_of_segalMorphism hC _ t (fun β g => ?_) (fun β j hj hjn g => ?_)
  · obtain rfl : g = 𝟙 _ := funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [op_id, CategoryTheory.Functor.map_id]
    exact ht β
  · obtain rfl : g = (cellIndexFunctor j n).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) ≫
        toZero ((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌)) :=
      funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [op_comp, Functor.map_comp]
    refine (congrArg (IsInvertible _) ?_).mpr (HigherCat.isInvertible_degenerate _
      (((C.map (SegalGamma.segalMorphism k β)).app _).app (op ⦋0⦌)
        (((C.obj k).map (toZero ((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) t)))
    exact congrArg (fun q : (C.obj k).obj (op ((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌))) ⟶
        (C.obj (1 : ℕ)).obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))) =>
      q.app (op ⦋0⦌) (((C.obj k).map (toZero _).op).app (op ⦋0⦌) t))
      ((C.map (SegalGamma.segalMorphism k β)).naturality _)

include hC in
/-- The levels of the maximal Picard subgroupoid are Kan complexes. -/
theorem kanComplex_picardSubgroupoid (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((picardSubgroupoid C).obj k).obj m) :=
  haveI := kanComplex_obj hC k m
  (isComponentInclusion_picard hC k m).kanComplex

include hC in
/-- **The values of the maximal Picard subgroupoid are essentially constant diagrams.** -/
theorem isEssentiallyConstantDiagram_picardSubgroupoid (k : SegalGamma) :
    IsEssentiallyConstantDiagram ((picardSubgroupoid C).obj k) :=
  fun m => isEssentiallyConstant_picardSubgroupoid hC k m.unop

include hC in
/-- The maximal Picard subgroupoid of a symmetric monoidal `(∞, n)`-category is a symmetric
monoidal `(∞, n)`-category. -/
theorem isSymmetricMonoidalComplete_picardSubgroupoid :
    IsSymmetricMonoidalComplete (picardSubgroupoid C) := by
  have hcomplete : ∀ k, IsCompleteNFoldSegal ((picardSubgroupoid C).obj k) := fun k => by
    have : SSet.KanComplex ((picardSubgroupoid C).obj k).core :=
      kanComplex_picardSubgroupoid hC k _
    exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence _
      (isEssentiallyConstantDiagram_picardSubgroupoid hC k)
      (fun _ => this) (kanComplex_picardSubgroupoid hC k)).1
      (isCompleteNFoldSegal_const_of_kanComplex n _)
  refine ⟨⟨fun k => (hcomplete k).1, fun k m => ?_⟩, hcomplete⟩
  have := kanComplex_obj hC k m
  have : ∀ _ : Fin k, SSet.KanComplex ((C.obj (1 : ℕ)).obj m) := fun _ =>
    kanComplex_obj hC _ m
  refine @CobordismLow.DualLink.IsComponentInclusion.isWeakEquivalence_pi_lift _ _ _
    (fun _ : Fin k => (C.obj (1 : ℕ)).obj m) _ _ this _ _ _ _
    (isComponentInclusion_picard hC k m) (fun _ => isComponentInclusion_picard hC (1 : ℕ) m)
    (fun β => congrArg (fun q => q.app m)
      ((picardSubgroupoid.inclusion C).naturality (SegalGamma.segalMorphism k β)))
    (fun z hz => mem_range_inclusion_of_segalMorphism hC m z (fun β g => ?_)
      fun β j hj hjn g => ?_) (hC.1.2 k m)
  all_goals
    have h := (mem_range_inclusion_iff_part _ _ _).1 (hz β) (𝟙 _)
    rw [C.map_id] at h
  · refine (congrArg (IsInvertibleObj C) ?_).mpr (h.1 g)
    exact congrArg (fun q : (C.obj k).obj m ⟶ (C.obj (1 : ℕ)).obj _ => q.app (op ⦋0⦌) z)
      ((C.map (SegalGamma.segalMorphism k β)).naturality g.op)
  · refine (congrArg (IsInvertible _) ?_).mpr (h.2 j hj hjn g)
    exact congrArg (fun q : (C.obj k).obj m ⟶ (C.obj (1 : ℕ)).obj _ => q.app (op ⦋0⦌) z)
      ((C.map (SegalGamma.segalMorphism k β)).naturality g.op)

include hC in
/-- **The maximal Picard subgroupoid of a symmetric monoidal `(∞, n)`-category is a higher Picard
groupoid.** -/
theorem isHigherPicardGroupoid_picardSubgroupoid :
    IsHigherPicardGroupoid (picardSubgroupoid C) := by
  have hS := isSymmetricMonoidalComplete_picardSubgroupoid hC
  let ι := picardSubgroupoid.inclusion C
  refine ⟨hS, fun x => ?_, fun j hj hjn f => ?_⟩
  · obtain ⟨y, p, e, h₀, h₁, h₂⟩ :=
      Picard.isInvertibleObj_objMap_inclusion C x
    have hy := isInvertibleObj_of_inverse h₀ h₁ h₂
    have hx := Picard.isInvertibleObj_objMap_inclusion C x
    obtain ⟨p', hp'⟩ := mem_range_inclusion_obj hC p fun β => by
      fin_cases β
      · exact (isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _)
          ((isEquivalentObj_iff_π₀ hC _ _).1 h₀)).2 hx
      · exact (isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _)
          ((isEquivalentObj_iff_π₀ hC _ _).1 h₁)).2 hy
    obtain ⟨e', he'⟩ := mem_range_inclusion_obj hC e fun β => β.elim0
    obtain ⟨y', hy'⟩ := mem_range_inclusion_obj hC (k := 1) y fun β => by
      obtain rfl : β = 0 := Subsingleton.elim _ _
      rw [show SegalGamma.segalMorphism 1 0 = 𝟙 _ from
        SegalGamma.hom_ext fun j => by fin_cases j <;> rfl, C.map_id]
      exact hy
    have key : ∀ {k : ℕ} (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ))
        (q : ((picardSubgroupoid C).obj k).Obj) (z : ((picardSubgroupoid C).obj (1 : ℕ)).Obj),
        IsEquivalentObj (C.obj (1 : ℕ)) (objMap (C.map φ) (objMap (ι.app k) q))
          (objMap (ι.app (1 : ℕ)) z) →
        IsEquivalentObj ((picardSubgroupoid C).obj (1 : ℕ))
          (objMap ((picardSubgroupoid C).map φ) q) z := fun φ q z h => by
      refine (isEquivalentObj_iff_π₀ hS _ _).2
        (π₀_mk_eq_of_componentInclusion (isComponentInclusion_picard hC _ _) ?_)
      refine (congrArg SSet.π₀.mk ?_).trans ((isEquivalentObj_iff_π₀ hC _ _).1 h)
      exact congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) q) (ι.naturality φ)
    refine ⟨y', p', e', key _ p' x ?_, key _ p' y' ?_, key _ p' _ ?_⟩
    · rwa [show objMap (ι.app (2 : ℕ)) p' = p from hp']
    · rwa [show objMap (ι.app (2 : ℕ)) p' = p from hp',
        show objMap (ι.app (1 : ℕ)) y' = y from hy']
    · rw [show objMap (ι.app (2 : ℕ)) p' = p from hp']
      refine (congrArg (IsEquivalentObj _ _) ?_).mpr h₂
      refine (congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) e')
        (ι.naturality unitMorphism)).trans ?_
      exact congrArg (objMap (C.map unitMorphism)) he'
  · obtain ⟨c, hc⟩ := (isEssentiallyConstantDiagram_picardSubgroupoid hC (1 : ℕ)
      (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))).bijective_mapπ₀.2 (SSet.π₀.mk f)
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    refine (isInvertible_congr_of_π₀_mk_eq (fun _ => kanComplex_picardSubgroupoid hC _ _)
      ((SSet.mapπ₀_mk _ _).symm.trans hc)).1 ?_
    exact (HigherCat.isInvertible_degenerate
      ((NUpleSimplicialSpace.const n ((picardSubgroupoid C).obj (1 : ℕ)).core).cellLine j) z).map
      (Picard.cellLineMap j ((picardSubgroupoid C).obj (1 : ℕ)).constCoreMap)

end CobordismProgram
