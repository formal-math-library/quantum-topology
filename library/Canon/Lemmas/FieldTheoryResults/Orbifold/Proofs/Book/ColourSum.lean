/-
The Kirby colour of `C_A` at several components at once.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.KirbyColour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Monodromy

/-!
# Sums of colours at several components

A functional on families of endomorphisms in `C_A`, linear and cyclic in every place, takes on
the endomorphisms of the weight of representing objects, summed with the dimensions of `C` over
all colourings of the places, the sum over the colourings by simple objects of `C_A` of its
values at them, weighted by their traces with the weight.  For a simple datum these weights are
`tr ψ⁴` times the dimensions in `C_A`.

## Main results

* `FieldTheoryResults.Orbifold.sum_prod_dim_smul_eq_sum_prod_weight_smul`: the identity.
* `FieldTheoryResults.Orbifold.sum_prod_dim_smul_eq_psi_pow_smul`: for a simple datum.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- **The sum over colourings of several places**: for objects `R a` representing
`X ↦ (X.X ⟶ a)` and a functional of objects with endomorphisms at several places, linear and
cyclic in every place, the values at the endomorphisms of the weight, weighted by the dimensions
in `C`, sum to the values at the simple objects of `C_A`, weighted by their traces with the
weight. -/
theorem sum_prod_dim_smul_eq_sum_prod_weight_smul (hC : IsPremodular k θ)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D.CrossingObject)]
    (R : SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ R a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ R a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {V : Type*} [AddCommGroup V] [Module k V] :
    ∀ (m : ℕ) (T : (Fin m → Σ A : D.CrossingObject, A ⟶ A) → V),
      (∀ p i A (a b : A ⟶ A), T (Function.update p i ⟨A, a + b⟩) =
        T (Function.update p i ⟨A, a⟩) + T (Function.update p i ⟨A, b⟩)) →
      (∀ p i A (c : k) (a : A ⟶ A), T (Function.update p i ⟨A, c • a⟩) =
        c • T (Function.update p i ⟨A, a⟩)) →
      (∀ p i A B (u : A ⟶ B) (v : B ⟶ A), T (Function.update p i ⟨A, u ≫ v⟩) =
        T (Function.update p i ⟨B, v ≫ u⟩)) →
      ∑ col : Fin m → SimpleClass C, (∏ i, ribbonScalarDim k θ (col i).out) •
          T (fun i => ⟨R (col i), weightEndo (φ (col i))⟩) =
        ∑ x : Fin m → SimpleClass D.CrossingObject,
          (∏ i, endScalar k (ribbonTrace θ (x i).out.weightSq)) •
            T fun i => ⟨(x i).out, 𝟙 (x i).out⟩ := by
  intro m
  induction m with
  | zero =>
    intro T _ _ _
    simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    exact congrArg T (funext fun i => i.elim0)
  | succ m ih =>
    intro T hadd hsmul hcyc
    let P := Σ A : D.CrossingObject, A ⟶ A
    let ec : SimpleClass C → P := fun a => ⟨R a, weightEndo (φ a)⟩
    let ex : SimpleClass D.CrossingObject → P := fun x => ⟨x.out, 𝟙 x.out⟩
    let T₀ (q : Fin m → P) (A : D.CrossingObject) : (A ⟶ A) →ₗ[k] V :=
      { toFun := fun g => T (Fin.cons ⟨A, g⟩ q)
        map_add' := fun a b => by
          simpa only [Fin.update_cons_zero] using hadd (Fin.cons ⟨A, a⟩ q) 0 A a b
        map_smul' := fun c a => by
          simpa only [Fin.update_cons_zero, RingHom.id_apply] using
            hsmul (Fin.cons ⟨A, a⟩ q) 0 A c a }
    have hT₀ : ∀ q A B (g : A ⟶ B) (g' : B ⟶ A), T₀ q A (g ≫ g') = T₀ q B (g' ≫ g) :=
      fun q A B g g' => by
      change T (Fin.cons ⟨A, g ≫ g'⟩ q) = T (Fin.cons ⟨B, g' ≫ g⟩ q)
      simpa only [Fin.update_cons_zero] using hcyc (Fin.cons ⟨A, g ≫ g'⟩ q) 0 A B g g'
    have hrest : ∀ y, ∑ col : Fin m → SimpleClass C, (∏ i, ribbonScalarDim k θ (col i).out) •
          T (Fin.cons (ex y) (ec ∘ col)) =
        ∑ x : Fin m → SimpleClass D.CrossingObject,
          (∏ i, endScalar k (ribbonTrace θ (x i).out.weightSq)) •
            T (Fin.cons (ex y) (ex ∘ x)) := fun y =>
      ih (fun q => T (Fin.cons (ex y) q))
        (fun q i A a b => by
          simpa only [Fin.cons_update] using hadd (Fin.cons (ex y) q) i.succ A a b)
        (fun q i A c a => by
          simpa only [Fin.cons_update] using hsmul (Fin.cons (ex y) q) i.succ A c a)
        fun q i A B u v => by
          simpa only [Fin.cons_update] using hcyc (Fin.cons (ex y) q) i.succ A B u v
    have hc : ∀ a (col : Fin m → SimpleClass C),
        (fun i => ec (Fin.cons (α := fun _ => SimpleClass C) a col i)) =
          Fin.cons (ec a) (ec ∘ col) := fun a col => Fin.comp_cons ec a col
    have hx : ∀ a (x : Fin m → SimpleClass D.CrossingObject),
        (fun i => ex (Fin.cons (α := fun _ => SimpleClass D.CrossingObject) a x i)) =
          Fin.cons (ex a) (ex ∘ x) := fun a x => Fin.comp_cons ex a x
    rw [← (Fin.consEquiv fun _ => SimpleClass C).sum_comp,
      ← (Fin.consEquiv fun _ => SimpleClass D.CrossingObject).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul]
    calc
      _ = ∑ col : Fin m → SimpleClass C, (∏ i, ribbonScalarDim k θ (col i).out) •
            ∑ y, endScalar k (ribbonTrace θ y.out.weightSq) •
              T (Fin.cons (ex y) (ec ∘ col)) := by
        refine Finset.sum_congr rfl fun col _ => ?_
        have h := sum_dim_smul_eq_sum_weight_smul hC R φ hφ (T₀ (ec ∘ col)) (hT₀ _)
        refine Eq.trans ?_ (congrArg _ h)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_comm]
        exact congrArg (fun q => _ • _ • T q) (hc a col)
      _ = _ := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [smul_comm _ (endScalar k (ribbonTrace θ y.out.weightSq))]
        rw [← Finset.smul_sum, hrest y, Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ => congrArg (fun q => _ • _ • T q) (hx y x).symm

/-- **For a simple datum** the weights are `tr ψ⁴` times the dimensions in `C_A`. -/
theorem sum_prod_dim_smul_eq_psi_pow_smul [IsIdempotentComplete C] [TensorCat.IsFusion k C]
    (hC : IsPremodular k θ) (hD : D.IsSimple) [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D.CrossingObject)] (R : SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ R a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ R a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {V : Type*} [AddCommGroup V] [Module k V] {m : ℕ}
    (T : (Fin m → Σ A : D.CrossingObject, A ⟶ A) → V)
    (hadd : ∀ p i A (a b : A ⟶ A), T (Function.update p i ⟨A, a + b⟩) =
      T (Function.update p i ⟨A, a⟩) + T (Function.update p i ⟨A, b⟩))
    (hsmul : ∀ p i A (c : k) (a : A ⟶ A), T (Function.update p i ⟨A, c • a⟩) =
      c • T (Function.update p i ⟨A, a⟩))
    (hcyc : ∀ p i A B (u : A ⟶ B) (v : B ⟶ A), T (Function.update p i ⟨A, u ≫ v⟩) =
      T (Function.update p i ⟨B, v ≫ u⟩)) :
    ∑ col : Fin m → SimpleClass C, (∏ i, ribbonScalarDim k θ (col i).out) •
        T (fun i => ⟨R (col i), weightEndo (φ (col i))⟩) =
      endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ^ m •
        ∑ x : Fin m → SimpleClass D.CrossingObject,
          (∏ i, ribbonScalarDim k (orbifoldTwist D) (x i).out) •
            T fun i => ⟨(x i).out, 𝟙 (x i).out⟩ := by
  have h : ∀ x : D.CrossingObject, endScalar k (ribbonTrace θ x.weightSq) =
      endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
        ribbonScalarDim k (orbifoldTwist D) x := fun x => by
    rw [← Category.id_comp x.weightSq, ← CrossingObject.id_fst, ← smul_ribbonTrace_psi_eq hD,
      endScalar_smul IsTensor.unit_end, mul_comm]
    rfl
  rw [sum_prod_dim_smul_eq_sum_prod_weight_smul hC R φ hφ m T hadd hsmul hcyc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_smul]

end FieldTheoryResults.Orbifold

end
