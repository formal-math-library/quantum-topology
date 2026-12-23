/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.InducedAbsorption
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralTrace
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate

/-!
# The slit colours beside a fixed strand absorbed

Next to a strand with a fixed colour `A` of the centre a slit carries two simple colours `x i`
and `y j`, whose quotient has the degree of `A`.  Summed with their dimensions, the traces of
postcomposition on the morphisms from the induction of `x i ⊗ (y j)ᘁ` to `A` are the trace times
the dimension of the neutral component; for dual families of morphisms this is a resolution of
that multiple of the identity of `A`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.sum_trace_rightComp_tensor_rightDual`: the sum below the centre.
* `FieldTheoryResults.SurgeryHQFT.sum_trace_rightComp_induced`: the sum in the centre.
* `FieldTheoryResults.SurgeryHQFT.sum_smul_comp_eq_smul_id`: the resolution of the identity.
* `FieldTheoryResults.SurgeryHQFT.exists_sum_retract_induced`: the splitting through inductions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Module DefectTQFT DefectTQFT.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarDim scalarTrace)

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C}

variable (k) in
/-- The trace of postcomposition as a linear function of the morphism. -/
def postcompTrace (W X : C) : (X ⟶ X) →ₗ[k] k :=
  (LinearMap.trace k (W ⟶ X)).comp
    ({ toFun := fun p => Linear.rightComp k W p
       map_add' := fun p q => LinearMap.ext fun a => by simp
       map_smul' := fun c p => LinearMap.ext fun a => by simp } :
      (X ⟶ X) →ₗ[k] ((W ⟶ X) →ₗ[k] (W ⟶ X)))

/-- The trace of a morphism of the centre is that of the morphism below it. -/
theorem scalarTrace_gCentre_eq [IsSpherical C] (hγ : γ.IsGFusion k) {A : γ.GCentre} (T : A ⟶ A) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    scalarTrace k T = scalarTrace k T.f := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  refine hγ.unit_end.1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (smul_scalarTrace_gCentre hγ T).trans
    (endScalar_smul_id_eq hγ.unit_end (PivotalCategoryB.leftTrace T.f)).symm

/-- The traces of postcomposition on the morphisms from the simple objects of a degree, weighted
by their dimensions, add up to the trace. -/
theorem sum_trace_rightComp_simples (hγ : γ.IsGFusion k) {g : G} {N : ℕ} {x : Fin N → C}
    (hx : γ.IsRepresentativeSimples k g x) {Y : C} (hY : γ.component g Y) (f : Y ⟶ Y) :
    ∑ i, scalarDim k (x i) * LinearMap.trace k _ (Linear.rightComp k (x i) f) =
      scalarTrace k f := by
  classical
  have hfin := hγ.finite_hom
  let τ : ∀ X : C, (X ⟶ X) →ₗ[k] k := fun X => ∑ i, scalarDim k (x i) • postcompTrace k (x i) X
  let σ : ∀ X : C, (X ⟶ X) →ₗ[k] k := fun X =>
    { toFun := scalarTrace k
      map_add' := PivotalCategoryB.scalarTrace_add k hγ.unit_end
      map_smul' := PivotalCategoryB.scalarTrace_smul k hγ.unit_end }
  have happ : ∀ (X : C) (p : X ⟶ X),
      τ X p = ∑ i, scalarDim k (x i) * LinearMap.trace k _ (Linear.rightComp k (x i) p) :=
    fun X p => by simp [τ, postcompTrace]
  rw [← happ]
  refine cyclic_ext hx τ σ (fun {X Z} p q => ?_)
    (fun p q => PivotalCategoryB.scalarTrace_comp_comm k p q) (fun i => ?_) hY f
  · have h : ∀ {W X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z), Linear.rightComp k W (p ≫ q) =
        Linear.rightComp k W q ∘ₗ Linear.rightComp k W p :=
      fun p q => LinearMap.ext fun a => (Category.assoc a p q).symm
    simp only [happ, h]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (LinearMap.trace_comp_comm' _ _)
  · rw [happ]
    refine Eq.trans ?_ (PivotalCategoryB.scalarDim_eq_scalarTrace_id k (x i))
    have hid : ∀ j, LinearMap.trace k _ (Linear.rightComp k (x j) (𝟙 (x i))) =
        if j = i then 1 else 0 := fun j => by
      rw [show Linear.rightComp k (x j) (𝟙 (x i)) = LinearMap.id from
        LinearMap.ext fun a => Category.comp_id a, LinearMap.trace_id,
        KirbyColour.finrank_hom_member hx]
      split <;> simp
    simp [hid]

/-- **The slit colours beside a strand, below the centre**: for an endomorphism `q` of an object of
degree `a * b⁻¹` the traces of postcomposition on the morphisms from `x i ⊗ (y j)ᘁ`, weighted by
the dimensions of both colours, add up to the dimension of the neutral component times the trace
of `q`. -/
theorem sum_trace_rightComp_tensor_rightDual [IsSpherical C] (hγ : γ.IsGFusion k) {m : ℕ}
    {S₁ : Fin m → C}
    (h₁ : γ.IsRepresentativeSimples k 1 S₁) {a b : G} {na nb : ℕ} {x : Fin na → C}
    {y : Fin nb → C} (hx : γ.IsRepresentativeSimples k a x)
    (hy : γ.IsRepresentativeSimples k b y) {Y : C} (hY : γ.component (a * b⁻¹) Y) (q : Y ⟶ Y) :
    ∑ i, ∑ j, scalarDim k (x i) * scalarDim k (y j) *
        LinearMap.trace k _ (Linear.rightComp k (x i ⊗ ((y j)ᘁ : C)) q) =
      (∑ l, scalarDim k (S₁ l) ^ 2) * scalarTrace k q := by
  have hconj : ∀ i j, LinearMap.trace k _ (Linear.rightComp k (x i ⊗ ((y j)ᘁ : C)) q) =
      LinearMap.trace k _ (Linear.rightComp k (x i) (q ▷ y j)) := fun i j => by
    refine Eq.trans (LinearMap.trace_conj' _
      (tensorRightHomLinearEquiv (k := k) (x i) ((y j)ᘁ : C) (y j) Y)).symm ?_
    refine congrArg _ (LinearMap.ext fun g => ?_)
    obtain ⟨g, rfl⟩ := (tensorRightHomLinearEquiv (k := k) (x i) ((y j)ᘁ : C) (y j) Y).surjective g
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    simp [tensorRightHomLinearEquiv, tensorRightHomEquiv]
  rw [Finset.sum_comm, ← KirbyColour.sum_scalarDim_sq_eq hγ hy h₁, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hW : γ.component a (Y ⊗ y j) := by
    simpa only [inv_mul_cancel_right] using γ.tensor_mem hY (hy.mem j)
  calc ∑ i, scalarDim k (x i) * scalarDim k (y j) *
        LinearMap.trace k _ (Linear.rightComp k (x i ⊗ ((y j)ᘁ : C)) q)
      = scalarDim k (y j) * ∑ i, scalarDim k (x i) *
          LinearMap.trace k _ (Linear.rightComp k (x i) (q ▷ y j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hconj]; ring
    _ = _ := by
        rw [sum_trace_rightComp_simples hγ hx hW, ← tensorHom_id,
          GModular.scalarTrace_tensorHom hγ.unit_end,
          ← PivotalCategoryB.scalarDim_eq_scalarTrace_id]
        ring

/-- **The slit colours beside a strand**: for an endomorphism `p` in the centre of an object of
degree `a * b⁻¹` the traces of postcomposition on the morphisms from the inductions of
`x i ⊗ (y j)ᘁ`, weighted by the dimensions of both colours, add up to the dimension of the
neutral component times the trace of `p`. -/
theorem sum_trace_rightComp_induced [IsSpherical C] (hγ : γ.IsGFusion k) {m : ℕ} {S₁ : Fin m → C}
    (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)] {a b : G} {na nb : ℕ}
    {x : Fin na → C} {y : Fin nb → C} (hx : γ.IsRepresentativeSimples k a x)
    (hy : γ.IsRepresentativeSimples k b y) {A : γ.GCentre} (hA : γ.component (a * b⁻¹) A.1)
    (p : A ⟶ A) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∑ i, ∑ j, scalarDim k (x i) * scalarDim k (y j) *
        LinearMap.trace k _
          (Linear.rightComp k (Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C))) p) =
      (∑ l, scalarDim k (S₁ l) ^ 2) * scalarTrace k p := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  rw [scalarTrace_gCentre_eq hγ, ← sum_trace_rightComp_tensor_rightDual hγ h₁ hx hy hA p.f]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (scalarDim k (x i) * scalarDim k (y j) * ·) ?_
  let e := Grading.GCentre.inducedHomEquiv h₁ (x i ⊗ ((y j)ᘁ : C)) A
  refine Eq.trans (LinearMap.trace_conj' _ e).symm ?_
  refine congrArg _ (LinearMap.ext fun g => ?_)
  obtain ⟨g, rfl⟩ := e.surjective g
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (Category.assoc _ _ _).symm

/-- **The resolution of the identity of a strand**: if for every pair of slit colours the
morphisms `π` from the induction to `A` are completed by the morphisms `ι` for the trace pairing,
the composites, weighted by the dimensions of both colours, add up to the dimension of the neutral
component times the identity of `A`. -/
theorem sum_smul_comp_eq_smul_id [IsSpherical C] (hγ : γ.IsGFusion k)
    (Z : BraidedGCrossed k G γ.GCentre) {m : ℕ}
    {S₁ : Fin m → C} (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)] :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    Z.IsGModular → ∀ {a b : G} {na nb : ℕ} {x : Fin na → C} {y : Fin nb → C}
      (_ : γ.IsRepresentativeSimples k a x) (_ : γ.IsRepresentativeSimples k b y) {A : γ.GCentre}
      (_ : γ.component (a * b⁻¹) A.1) {r : Fin na → Fin nb → ℕ}
      (ι : ∀ i j, Fin (r i j) → (A ⟶ Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C))))
      (π : ∀ i j, Fin (r i j) → (Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)) ⟶ A))
      (_ : ∀ i j (f : Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)) ⟶ A),
        ∑ l, scalarTrace k (ι i j l ≫ f) • π i j l = f),
    ∑ i, ∑ j, (scalarDim k (x i) * scalarDim k (y j)) • ∑ l, ι i j l ≫ π i j l =
      (∑ l, scalarDim k (S₁ l) ^ 2) • 𝟙 A := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro hmod a b na nb x y hx hy A hA r ι π hπ
  have := hmod.2.1
  have hunit := Grading.GCentre.algebraMap_end_unit_bijective (γ := γ) hγ.unit_end
  have hfin : ∀ i j, Module.Finite k (Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)) ⟶ A) :=
    fun i j => by
      have := hγ.finite_hom
      exact Module.Finite.equiv
        (Grading.GCentre.inducedHomEquiv h₁ (x i ⊗ ((y j)ᘁ : C)) A).symm
  let σ : (A ⟶ A) →ₗ[k] k :=
    { toFun := scalarTrace k
      map_add' := PivotalCategoryB.scalarTrace_add k hunit
      map_smul' := PivotalCategoryB.scalarTrace_smul k hunit }
  set M := ∑ i, ∑ j, (scalarDim k (x i) * scalarDim k (y j)) • ∑ l, ι i j l ≫ π i j l
  set d := ∑ l, scalarDim k (S₁ l) ^ 2
  have key : ∀ p : A ⟶ A, σ (M ≫ p) = σ ((d • 𝟙 A) ≫ p) := fun p => by
    have htr : ∀ i j, ∑ l, σ (ι i j l ≫ π i j l ≫ p) = LinearMap.trace k _
        (Linear.rightComp k (Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C))) p) := fun i j => by
      let L := Linear.rightComp k (Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C))) p
      have hL : L = ∑ l, (σ.comp (Linear.leftComp k A (ι i j l))).smulRight (L (π i j l)) :=
        LinearMap.ext fun f => by
          conv_lhs => rw [← hπ i j f, map_sum]
          simp only [map_smul, LinearMap.sum_apply]
          rfl
      change _ = LinearMap.trace k _ L
      rw [hL, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [LinearMap.trace_smulRight]
      rfl
    rw [Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul]
    refine Eq.trans ?_ (sum_trace_rightComp_induced hγ h₁ hx hy hA p)
    simp only [M, Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul,
      Category.assoc, ← htr]
  by_contra hne
  refine hne (sub_eq_zero.1 ((hmod.1.isNonDegenerate A A).1 _ fun p => ?_))
  refine (TensorCat.endScalar_eq_zero_iff hunit _).1 ?_
  change σ ((M - d • 𝟙 A) ≫ p) = 0
  rw [Preadditive.sub_comp, map_sub, key, sub_self]

/-- **A strand as a sum of retracts of slit colours**: every object of the centre of degree
`a * b⁻¹` is split by idempotents through inductions of products `x i ⊗ (y j)ᘁ`. -/
theorem exists_sum_retract_induced [IsSpherical C] (hγ : γ.IsGFusion k)
    (Z : BraidedGCrossed k G γ.GCentre)
    (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1) {m : ℕ}
    {S₁ : Fin m → C} (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)] :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    Z.IsGModular → ∀ {a b : G} {na nb : ℕ} {x : Fin na → C} {y : Fin nb → C}
      (_ : γ.IsRepresentativeSimples k a x) (_ : γ.IsRepresentativeSimples k b y) (A : γ.GCentre)
      (_ : γ.component (a * b⁻¹) A.1),
    ∃ (r : ℕ) (i : Fin r → Fin na) (j : Fin r → Fin nb)
      (p : ∀ l, A ⟶ Grading.GCentre.induced h₁ (x (i l) ⊗ ((y (j l))ᘁ : C)))
      (q : ∀ l, Grading.GCentre.induced h₁ (x (i l) ⊗ ((y (j l))ᘁ : C)) ⟶ A),
      ∑ l, p l ≫ q l = 𝟙 A ∧
        ∀ l, p l ≫ q l ≫ p l = p l ∧ q l ≫ p l ≫ q l = q l := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro hmod a b na nb x y hx hy A hA
  have := hmod.2.1
  obtain ⟨N, T, hT⟩ := hmod.1.exists_simples (a * b⁻¹)
  -- each simple object of the centre is a retract of one induction
  have hone : ∀ t, ∃ (i : Fin na) (j : Fin nb)
      (u : T t ⟶ Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)))
      (v : Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)) ⟶ T t), u ≫ v = 𝟙 _ := fun t => by
    have hend : ∀ f : T t ⟶ T t, ∃ c : k, f = c • 𝟙 (T t) := fun f => by
      obtain ⟨c, hc⟩ := (hT.end_scalar t).2 f
      exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
    have hdim : scalarDim k (T t).1 ≠ 0 := by
      rw [← scalarDim_gCentre_eq hγ]
      exact hmod.1.scalarDim_ne_zero
        (Grading.id_ne_zero_of_end_bijective (hT.end_scalar t)) hend
    have hdimy : ∀ j, scalarDim k (y j) ≠ 0 := fun j =>
      hγ.scalarDim_ne_zero (Grading.id_ne_zero_of_end_bijective (hy.end_scalar j)) fun f => by
        obtain ⟨c, hc⟩ := (hy.end_scalar j).2 f
        exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
    let j : Fin nb := ⟨0, hy.nonempty⟩
    obtain ⟨i, v, hv⟩ : ∃ i, ∃ v : Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)) ⟶ T t,
        v ≠ 0 := by
      by_contra! hall
      have hW : γ.component a ((T t).1 ⊗ y j) := by
        simpa only [inv_mul_cancel_right] using γ.tensor_mem ((hZ _ _).1 (hT.mem t)) (hy.mem j)
      refine mul_ne_zero hdim (hdimy j) ?_
      rw [← PivotalCategoryB.scalarDim_tensor k hγ.unit_end,
        PivotalCategoryB.scalarDim_eq_scalarTrace_id, ← sum_trace_rightComp_simples hγ hx hW]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton (x i ⟶ (T t).1 ⊗ y j) := by
        have : Subsingleton (Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)) ⟶ T t) :=
          ⟨fun f g => (hall i f).trans (hall i g).symm⟩
        exact ((Grading.GCentre.inducedHomEquiv h₁ (x i ⊗ ((y j)ᘁ : C)) (T t)).trans
          (tensorRightHomLinearEquiv (k := k) (x i) ((y j)ᘁ : C) (y j) (T t).1)).symm.subsingleton
      rw [Subsingleton.elim (Linear.rightComp k (x i) (𝟙 ((T t).1 ⊗ y j))) 0, map_zero, mul_zero]
    obtain ⟨u, hu⟩ : ∃ u, u ≫ v ≠ 0 := by
      by_contra! hall
      refine hv ((hmod.1.isNonDegenerate _ _).1 v fun g => ?_)
      rw [PivotalCategoryB.leftTrace_comp_comm, hall g, PivotalCategoryB.leftTrace_zero]
    obtain ⟨c, hc⟩ := hend (u ≫ v)
    refine ⟨i, j, c⁻¹ • u, v, ?_⟩
    have hc0 : c ≠ 0 := fun h => hu (by rw [hc, h, zero_smul])
    rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  choose i j u v huv using hone
  obtain ⟨r, t, p, q, hsum, hqp, -⟩ := KirbyColour.exists_splitting hT ((hZ _ _).2 hA)
  refine ⟨r, fun l => i (t l), fun l => j (t l), fun l => p l ≫ u (t l), fun l => v (t l) ≫ q l,
    by simpa [reassoc_of% huv] using hsum, fun l => ⟨?_, ?_⟩⟩
  · simp [reassoc_of% huv, reassoc_of% hqp]
  · simp [reassoc_of% huv, reassoc_of% hqp]

end FieldTheoryResults.SurgeryHQFT

end
