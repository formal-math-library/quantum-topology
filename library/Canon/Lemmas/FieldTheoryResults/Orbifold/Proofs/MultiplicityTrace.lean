/-
Traces of natural endomorphisms on multiplicity spaces and on representing objects.
-/
import Canon.Lemmas.TensorCat.HomTrace

/-!
# Traces through representing objects

For a finite direct sum `Z` of a Hom-orthogonal family `X` with scalar endomorphisms an
endomorphism of `Z` has one trace on `Z ⟶ X i` and on `X i ⟶ Z`.  If objects `R i` of a second
category represent `j ↦ (M j ⟶ X i)` on a Hom-orthogonal family `S j` and their endomorphisms
`e i` correspond to composition with endomorphisms `w j` of `M j`, then a cyclic family of
linear maps takes on the sum of the `e i`, weighted by the traces of the `X i`, the sum over `j`
of the trace of `w j` times its value at the identity of `S j`.

## Main results

* `FieldTheoryResults.Orbifold.trace_leftComp_eq_trace_rightComp`: the two traces on multiplicity spaces.
* `FieldTheoryResults.Orbifold.trace_eq_sum_trace_leftComp`: an endomorphism through them.
* `FieldTheoryResults.Orbifold.sum_smul_trace_representing`: the sum over representing objects.
-/

open CategoryTheory CategoryTheory.Semisimple

universe w v u v' u'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {I : Type w} {X : I → C} {Z : C}

/-- An endomorphism of a finite direct sum of a Hom-orthogonal family with scalar endomorphisms
has the same trace on the morphisms to a member as on those from it. -/
theorem trace_leftComp_eq_trace_rightComp [Fintype I] [DecidableEq I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) (h : Z ⟶ Z) :
    LinearMap.trace k (Z ⟶ X i) (Linear.leftComp k (X i) h) =
      LinearMap.trace k (X i ⟶ Z) (Linear.rightComp k (X i) h) := by
  let E : (Z ⟶ X i) ≃ₗ[k] ({j : Fin D.n // D.idx j = i} → k) :=
    { toFun := fun f t => scalar hs i (D.incl i t ≫ f)
      map_add' := fun f g => funext fun t => by
        simp only [Pi.add_apply, Preadditive.comp_add, scalar_add hs (h0 i)]
      map_smul' := fun c f => funext fun t => by
        simp only [Pi.smul_apply, Linear.comp_smul, scalar_smul hs (h0 i), RingHom.id_apply,
          smul_eq_mul]
      invFun := fun c => ∑ t, c t • D.proj i t
      left_inv := fun f => by
        dsimp only
        conv_rhs => rw [← Category.id_comp f, ← D.sum_proj_incl, Preadditive.sum_comp]
        rw [Finset.sum_eq_single i]
        · rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun t _ => ?_
          conv_rhs => rw [Category.assoc, ← scalar_smul_id hs i (D.incl i t ≫ f)]
          rw [Linear.comp_smul, Category.comp_id]
        · intro j _ hj
          rw [Preadditive.sum_comp]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [Category.assoc, o.eq_zero hj (D.incl j t ≫ f), Limits.comp_zero]
        · exact fun hi => absurd (Finset.mem_univ _) hi
      right_inv := fun c => funext fun t => by
        refine scalar_eq hs (h0 i) ?_
        rw [Preadditive.comp_sum, Finset.sum_eq_single t]
        · rw [Linear.comp_smul, D.incl_proj, if_pos rfl]
        · intro s _ hst
          rw [Linear.comp_smul, D.incl_proj, if_neg hst.symm, smul_zero]
        · exact fun ht => absurd (Finset.mem_univ _) ht }
  have hE : ∀ t, E.symm (Pi.single t 1) = D.proj i t := fun t => by
    change ∑ s, (Pi.single t (1 : k) : _ → k) s • D.proj i s = D.proj i t
    rw [Finset.sum_eq_single t]
    · rw [Pi.single_eq_same, one_smul]
    · intro s _ hst
      rw [Pi.single_eq_of_ne hst, zero_smul]
    · exact fun ht => absurd (Finset.mem_univ _) ht
  rw [D.trace_rightComp o hs h0 i h,
    LinearMap.trace_eq_matrix_trace k (Module.Basis.ofEquivFun E), Matrix.trace]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  beta_reduce
  rw [hE t]
  rfl

/-- The trace of an endomorphism of a finite direct sum is the sum over the members of their
traces times the traces on the morphisms to them. -/
theorem trace_eq_sum_trace_leftComp [Fintype I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f)) (h : Z ⟶ Z) :
    tr Z h =
      ∑ i, tr (X i) (𝟙 (X i)) * LinearMap.trace k (Z ⟶ X i) (Linear.leftComp k (X i) h) := by
  classical
  rw [D.trace_eq_sum_trace_rightComp o hs h0 tr hcyc h]
  simp_rw [trace_leftComp_eq_trace_rightComp D o hs h0]

/-- **Cyclic maps on representing objects.** Let `R i` represent `j ↦ (M j ⟶ X i)` on the family
`S`, its endomorphism `e i` corresponding to composition with `w j`. Then the sum of the values
at the `e i`, weighted by the traces of the `X i`, is the sum of the values at the `S j`,
weighted by the traces of the `w j`. -/
theorem sum_smul_trace_representing [Fintype I] (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
    {J : Type*} [Fintype J] {S : J → E} (oS : HomOrthogonal S)
    (hsS : ∀ j (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j)) (h0S : ∀ j, 𝟙 (S j) ≠ 0)
    {M : J → C} (DM : ∀ j, Decomposition X (M j)) (w : ∀ j, M j ⟶ M j)
    {R : I → E} (DR : ∀ i, Decomposition S (R i)) (e : ∀ i, R i ⟶ R i)
    (φ : ∀ i j, (S j ⟶ R i) ≃ₗ[k] (M j ⟶ X i))
    (hφ : ∀ i j (f : S j ⟶ R i), φ i j (f ≫ e i) = w j ≫ φ i j f)
    {V : Type*} [AddCommGroup V] [Module k V] (T : ∀ A : E, (A ⟶ A) →ₗ[k] V)
    (hT : ∀ (A B : E) (f : A ⟶ B) (g : B ⟶ A), T A (f ≫ g) = T B (g ≫ f)) :
    ∑ i, tr (X i) (𝟙 (X i)) • T (R i) (e i) =
      ∑ j, tr (M j) (w j) • T (S j) (𝟙 (S j)) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro l
  rw [map_sub, map_sum, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  have hR : ∀ i, l (T (R i) (e i)) = ∑ j, l (T (S j) (𝟙 (S j))) *
      LinearMap.trace k (M j ⟶ X i) (Linear.leftComp k (X i) (w j)) := fun i => by
    refine ((DR i).trace_eq_sum_trace_rightComp oS hsS h0S (fun A => l ∘ₗ T A)
      (fun A B f g => congrArg l (hT A B f g)) (e i)).trans
        (Finset.sum_congr rfl fun j _ => ?_)
    rw [← LinearMap.trace_conj' (Linear.rightComp k (S j) (e i)) (φ i j)]
    congr 2
    refine LinearMap.ext fun g => ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Linear.rightComp_apply, Linear.leftComp_apply]
    rw [hφ, LinearEquiv.apply_symm_apply]
  simp_rw [hR, trace_eq_sum_trace_leftComp (DM _) o hs h0 tr hcyc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end FieldTheoryResults.Orbifold

end
