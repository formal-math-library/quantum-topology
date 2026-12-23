import Canon.AlgebraicTopology.Quasicategory.Presentable.TensorProduct
import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.BiCocontinuousTruthValues
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.Lemmas.InfinityCat.CocontinuousFunctors

/-!
# Tests of functors of two variables that preserve colimits in each of them

Conjunction of truth values is an object, though it does not preserve the colimits of the
product, and neither projection is one.  The transformation from the constant functor at falsity
to conjunction is a morphism between two objects.  The notion is symmetric in the variables,
restricts to colimit-preserving functors when one variable is fixed, and agrees with the
functors preserving colimits separately of the tensor product of presentable infinity-categories.
-/

namespace InfinityCat.BiCocontinuousFunctorsSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite TruthPair

variable {C D E E' : SSet.{u}}

/-- A functor of two variables is an object exactly when it preserves colimits in each. -/
theorem mem_iff (G : C ⊗ D ⟶ E) :
    homVertexEquiv _ _ G ∈ (biCocontinuousFunctors.{w} C D E).obj (op ⦋0⦌) ↔
      PreservesColimitsInEachVariable.{w} G := by
  rw [biCocontinuousFunctors, vertex_mem_fullSubcomplex_iff, Set.mem_ofPred_eq,
    Equiv.symm_apply_apply]

/-- **Conjunction.**  It is an object, and it does not preserve the colimits of the product. -/
theorem andMap_mem :
    homVertexEquiv _ _ andMap ∈
        (biCocontinuousFunctors.{w} (nerve Prop) (nerve Prop) (nerve Prop)).obj (op ⦋0⦌) ∧
      ¬ SSet.PreservesSmallColimits.{w} andMap :=
  ⟨(mem_iff _).2 preservesColimitsInEachVariable_andMap, not_preservesSmallColimits_andMap⟩

/-- **The first projection is no object**: with the first variable fixed at truth it is
constant. -/
theorem fst_not_mem :
    homVertexEquiv _ _ (fst (nerve Prop) (nerve Prop)) ∉
      (biCocontinuousFunctors.{w} (nerve Prop) (nerve Prop) (nerve Prop)).obj (op ⦋0⦌) :=
  fun h => not_preservesSmallColimits_const_true (by
    simpa [lift_fst] using ((mem_iff _).1 h).2 (nerveEquiv.symm True))

/-- **The second projection is no object.** -/
theorem snd_not_mem :
    homVertexEquiv _ _ (snd (nerve Prop) (nerve Prop)) ∉
      (biCocontinuousFunctors.{w} (nerve Prop) (nerve Prop) (nerve Prop)).obj (op ⦋0⦌) :=
  fun h => not_preservesSmallColimits_const_true (by
    simpa [lift_snd] using ((mem_iff _).1 h).1 (nerveEquiv.symm True))

/-- **The subcategory is full.**  The transformation from the constant functor at falsity to
conjunction is a morphism between two different objects of it. -/
theorem exists_edge_mem :
    ∃ e : ((ihom (nerve Prop ⊗ nerve Prop)).obj (nerve Prop)) _⦋1⦌,
      ((ihom (nerve Prop ⊗ nerve Prop)).obj (nerve Prop)).δ 1 e ≠
          ((ihom (nerve Prop ⊗ nerve Prop)).obj (nerve Prop)).δ 0 e ∧
        e ∈ (biCocontinuousFunctors.{w} (nerve Prop) (nerve Prop) (nerve Prop)).obj (op ⦋1⦌) := by
  let ε : Δ[1] ⟶ nerve Prop :=
    yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (bot_le : (False : Prop) ≤ True)))
  let H : (nerve Prop ⊗ nerve Prop) ⊗ Δ[1] ⟶ nerve Prop := (andMap ⊗ₘ ε) ≫ andMap
  let g : Δ[1] ⟶ (ihom (nerve Prop ⊗ nerve Prop)).obj (nerve Prop) := MonoidalClosed.curry H
  let Z : nerve Prop ⊗ nerve Prop ⟶ nerve Prop :=
    pairNerve (f := fun _ _ : Prop => False) fun _ _ _ => le_rfl
  have hZ : PreservesColimitsInEachVariable.{w} Z :=
    preservesColimitsInEachVariable_pairNerve _
      (fun _ _ _ _ => ⟨fun _ ⟨_, _, h⟩ => h.symm.le, fun _ _ => False.elim⟩)
      fun _ _ _ _ => ⟨fun _ ⟨_, _, h⟩ => h.symm.le, fun _ _ => False.elim⟩
  have hend : ∀ (i : Fin 2), (homVertexEquiv _ _).symm
      (((ihom (nerve Prop ⊗ nerve Prop)).obj (nerve Prop)).δ i (yonedaEquiv g)) =
        lift (𝟙 _) (SSet.const ((Δ[1] : SSet.{0}).δ i (yonedaEquiv (𝟙 Δ[1])))) ≫ H := fun i => by
    rw [← MonoidalClosed.uncurry_curry H, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      δ_naturality_apply]
    rfl
  have h₁ : (homVertexEquiv _ _).symm
      (((ihom (nerve Prop ⊗ nerve Prop)).obj (nerve Prop)).δ 1 (yonedaEquiv g)) = Z := by
    rw [hend]
    refine nerve_hom_ext_of_vertices fun ⟨x, y⟩ => nerveEquiv.injective ?_
    change ((nerveEquiv x ⊓ nerveEquiv y) ⊓ False : Prop) = False
    exact inf_bot_eq _
  have h₀ : (homVertexEquiv _ _).symm
      (((ihom (nerve Prop ⊗ nerve Prop)).obj (nerve Prop)).δ 0 (yonedaEquiv g)) = andMap := by
    rw [hend]
    refine nerve_hom_ext_of_vertices fun ⟨x, y⟩ => nerveEquiv.injective ?_
    change ((nerveEquiv x ⊓ nerveEquiv y) ⊓ True : Prop) = (nerveEquiv x ⊓ nerveEquiv y)
    exact inf_top_eq _
  refine ⟨yonedaEquiv g, fun h => ?_, fun v => ?_⟩
  · have := congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌)
      (nerveEquiv.symm (True : Prop), nerveEquiv.symm (True : Prop))))
      (h₁.symm.trans ((congrArg _ h).trans h₀))
    exact (show False = (True ⊓ True : Prop) from this).symm ▸ ⟨trivial, trivial⟩
  · obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
      ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
    rw [Set.mem_ofPred_eq]
    fin_cases i
    · erw [← SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))]
      exact h₁.symm ▸ hZ
    · erw [← SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))]
      exact h₀.symm ▸ preservesColimitsInEachVariable_andMap

/-- **Exchanging the variables** carries objects to objects. -/
theorem swap_mem_iff (G : C ⊗ D ⟶ E) :
    homVertexEquiv _ _ (lift (snd D C) (fst D C) ≫ G) ∈
        (biCocontinuousFunctors.{w} D C E).obj (op ⦋0⦌) ↔
      homVertexEquiv _ _ G ∈ (biCocontinuousFunctors.{w} C D E).obj (op ⦋0⦌) := by
  simp only [mem_iff, PreservesColimitsInEachVariable, comp_lift_assoc, lift_fst, lift_snd]
  exact and_comm

/-- **With one variable fixed** an object gives a colimit-preserving functor. -/
theorem fixed_mem_cocontinuousFunctors {G : C ⊗ D ⟶ E}
    (h : homVertexEquiv _ _ G ∈ (biCocontinuousFunctors.{w} C D E).obj (op ⦋0⦌)) (c : C _⦋0⦌)
    (d : D _⦋0⦌) :
    homVertexEquiv _ _ (lift (𝟙 C) (SSet.const d) ≫ G) ∈
        (cocontinuousFunctors.{w} C E).obj (op ⦋0⦌) ∧
      homVertexEquiv _ _ (lift (SSet.const c) (𝟙 D) ≫ G) ∈
        (cocontinuousFunctors.{w} D E).obj (op ⦋0⦌) := by
  rw [mem_cocontinuousFunctors_iff, mem_cocontinuousFunctors_iff, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact ⟨((mem_iff G).1 h).1 d, ((mem_iff G).1 h).2 c⟩

/-- **Composing** an object with a colimit-preserving functor gives an object. -/
theorem comp_mem {G : C ⊗ D ⟶ E} {F : E ⟶ E'}
    (h : homVertexEquiv _ _ G ∈ (biCocontinuousFunctors.{w} C D E).obj (op ⦋0⦌))
    (hF : SSet.PreservesSmallColimits.{w} F) :
    homVertexEquiv _ _ (G ≫ F) ∈ (biCocontinuousFunctors.{w} C D E').obj (op ⦋0⦌) := by
  rw [mem_iff]
  refine ⟨fun d => ?_, fun c => ?_⟩ <;> rw [← Category.assoc]
  · exact SSet.FoundationsSanity.PreservesSmallColimits.comp (((mem_iff G).1 h).1 d) hF
  · exact SSet.FoundationsSanity.PreservesSmallColimits.comp (((mem_iff G).1 h).2 c) hF

/-- The functors preserving colimits separately of the tensor product of presentable
infinity-categories are the same. -/
theorem eq_funPreservingColimitsSeparately (C D E : SSet.{u}) :
    biCocontinuousFunctors.{w} C D E = SSet.funPreservingColimitsSeparately.{w} C D E := by
  ext n σ
  refine forall_congr' fun v => ?_
  have e : ∀ x : ((ihom (C ⊗ D)).obj E) _⦋0⦌,
      SSet.homOfVertex x = (homVertexEquiv _ _).symm x := fun x => by
    rw [homVertexEquiv_symm_eq_lift_ev, SSet.homOfVertex, MonoidalClosed.uncurry_eq,
      ← Category.assoc]
    congr 1
  change PreservesColimitsInEachVariable.{w} _ ↔ SSet.PreservesSmallColimitsSeparately.{w} _
  rw [e]
  rfl

end InfinityCat.BiCocontinuousFunctorsSanity
