/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.InducedColours
import Canon.Lemmas.Autonomous.ListTensor

/-!
# The slit colours and the rim absorbed

The state sum on the book system of a presentation carries on every component two colours, whose
degrees differ by the degree of the component, and a rim of colours whose degrees multiply to the
inverse of the degree of a row of slots.  Summed with their dimensions, the former give the Kirby
colours of the centre times the dimension of the neutral component for every component, and the
latter turn the linear trace of a morphism of the row on invariant vectors into its categorical
trace times powers of that dimension.

## Main results

* `DefectTQFT.SurgeryHQFT.sum_colouredBraidTrace_induced_tensor_rightDual`: the slit colours.
* `DefectTQFT.SurgeryHQFT.sum_trace_rightComp_listObj`: the rim.
* `DefectTQFT.SurgeryHQFT.trace_rightComp_whiskerLeft_congr`: the trace on invariant vectors
  depends on the rim only up to isomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Module
open CategoryTheory.PivotalCategoryB (scalarDim scalarTrace)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {γ : Grading G C}

section Slits

/-- The multiplicities of an object `Y` of degree `a * b⁻¹` of the centre in the inductions of
`u i ⊗ (v j)ᘁ`, weighted by the dimensions of the simple objects `u i` and `v j` of degrees `a`
and `b`, add up to the dimension of the neutral component times that of `Y`. -/
theorem sum_scalarDim_mul_finrank_induced_tensor_rightDual (hγ : γ.IsGFusion k) {m : ℕ}
    {S₁ : Fin m → C} (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)] {a b : G} {na nb : ℕ}
    {x : Fin na → C} {y : Fin nb → C} (hx : γ.IsRepresentativeSimples k a x)
    (hy : γ.IsRepresentativeSimples k b y) (Y : γ.GCentre) (hY : γ.component (a * b⁻¹) Y.1) :
    ∑ i, ∑ j, scalarDim k (x i) * scalarDim k (y j) *
        (finrank k (Grading.GCentre.induced h₁ (x i ⊗ ((y j)ᘁ : C)) ⟶ Y) : k) =
      (∑ i, scalarDim k (S₁ i) ^ 2) * scalarDim k Y.1 := by
  rw [Finset.sum_comm, ← KirbyColour.sum_scalarDim_sq_eq hγ hy h₁, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hW : γ.component a (Y.1 ⊗ y j) := by
    simpa only [inv_mul_cancel_right] using γ.tensor_mem hY (hy.mem j)
  rw [pow_two, mul_assoc, mul_comm (scalarDim k (y j)) (scalarDim k Y.1),
    ← PivotalCategoryB.scalarDim_tensor k hγ.unit_end, KirbyColour.scalarDim_eq_sum hγ hx hW,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Grading.GCentre.finrank_induced_hom,
    (tensorRightHomLinearEquiv (k := k) (x i) ((y j)ᘁ : C) (y j) Y.1).finrank_eq]
  ring

omit [IsSpherical C] in
/-- The induction of `x ⊗ yᘁ` has the degree of `x` times the inverse of that of `y`. -/
theorem component_induced_tensor_rightDual {m : ℕ} {S₁ : Fin m → C}
    (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)] {a b g : G} {x y : C}
    (hx : γ.component a x) (hy : γ.component b y) (hg : g = a * b⁻¹) :
    γ.component g (Grading.GCentre.induced h₁ (x ⊗ (yᘁ : C))).1 :=
  Grading.GCentre.component_induced h₁
    (hg ▸ γ.tensor_mem hx (γ.of_exactPairing_right y (yᘁ : C) hy))

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} (ht : wordRow d w (slotRow w t) = slotRow w t)

/-- **The slit colours absorbed**: colouring every component `c` by the inductions of
`x ⊗ yᘁ`, for simple objects `x` and `y` of degrees `e c` and `e' c` with their dimensions as
weights, gives for each component the dimension of the neutral component times the sum over the
simple objects of the centre of the degree of the component. -/
theorem sum_colouredBraidTrace_induced_tensor_rightDual (hγ : γ.IsGFusion k)
    (Z : BraidedGCrossed k G γ.GCentre)
    (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1) {m : ℕ} {S₁ : Fin m → C}
    (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)] :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    Z.IsGModular → ∀ {N : G → ℕ} {R : ∀ a, Fin (N a) → γ.GCentre}
      (hR : ∀ a, Z.grading.IsRepresentativeSimples k a (R a)) {M : G → ℕ}
      {y : ∀ a, Fin (M a) → C} (hy : ∀ a, γ.IsRepresentativeSimples k a (y a))
      {e e' : ReshetikhinTuraev.Component w → G} (he : ∀ c, d c = e c * (e' c)⁻¹),
    ∑ i : ∀ c, Fin (M (e c)), ∑ j : ∀ c, Fin (M (e' c)),
        (∏ c, scalarDim k (y (e c) (i c))) * (∏ c, scalarDim k (y (e' c) (j c))) *
          colouredBraidTrace Z w t d
            (fun c => Grading.GCentre.induced h₁ (y (e c) (i c) ⊗ ((y (e' c) (j c))ᘁ : C)))
            (fun c => (hZ _ _).2 (component_induced_tensor_rightDual h₁ ((hy _).mem (i c))
              ((hy _).mem (j c)) (he c))) ht =
      (∑ i, scalarDim k (S₁ i) ^ 2) ^ Fintype.card (ReshetikhinTuraev.Component w) *
        ∑ l : ∀ c, Fin (N (d c)), (∏ c, scalarDim k (R (d c) (l c))) *
          colouredBraidTrace Z w t d (fun c => R (d c) (l c)) (fun c => (hR _).mem (l c)) ht := by
  classical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro hmod N R hR M y hy e e' he
  have hfin := hmod.1.finite_hom
  have hdeg : ∀ c i j, Z.grading.component (d c)
      (Grading.GCentre.induced h₁ (y (e c) i ⊗ ((y (e' c) j)ᘁ : C))) := fun c i j =>
    (hZ _ _).2 (component_induced_tensor_rightDual h₁ ((hy _).mem i) ((hy _).mem j) (he c))
  set D := ∑ i, scalarDim k (S₁ i) ^ 2
  refine Eq.trans ?_ ((sum_prod_exchange
    (α := fun c => Fin (M (e c)) × Fin (M (e' c)))
    (fun c q => scalarDim k (y (e c) q.1) * scalarDim k (y (e' c) q.2))
    (fun c l => D * scalarDim k (R (d c) l))
    (O := fun c => {Y : γ.GCentre // Z.grading.component (d c) Y})
    (fun c q => ⟨_, hdeg c q.1 q.2⟩) (fun _ l => ⟨R _ l, (hR _).mem l⟩)
    (traceAt Z ht) fun c X => ?_).trans ?_)
  · rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow _ _ _).sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.prod_mul_distrib]
    rfl
  · calc _ = ∑ q : Fin (M (e c)) × Fin (M (e' c)),
          scalarDim k (y (e c) q.1) * scalarDim k (y (e' c) q.2) * ∑ l,
            (finrank k (R (d c) l ⟶
              Grading.GCentre.induced h₁ (y (e c) q.1 ⊗ ((y (e' c) q.2)ᘁ : C))) : k) *
              traceAt Z ht (Function.update X c ⟨R (d c) l, (hR _).mem l⟩) :=
        Finset.sum_congr rfl fun q _ => by
          rw [colouredBraidTrace_eq_sum Z ht hmod.1 (hR (d c))
            (Function.update X c ⟨_, hdeg c q.1 q.2⟩)]
          simp only [Function.update_idem]
          rw [Function.update_self]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul]
        rw [scalarDim_gCentre_eq hγ, Fintype.sum_prod_type,
          ← sum_scalarDim_mul_finrank_induced_tensor_rightDual hγ h₁ (hy _) (hy _) (R (d c) l)
            (by rw [← he c]; exact (hZ _ _).1 ((hR (d c)).mem l))]
        refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
        rw [KirbyColour.finrank_hom_comm (hR (d c)) (hdeg c i j) l]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]

end Slits

section Rim

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
variable (k) in
/-- The trace of postcomposition by `g ⊗ₘ f` on invariant vectors is cyclic in `g`. -/
theorem trace_rightComp_tensorHom_comp_comm [∀ X Y : C, Module.Finite k (X ⟶ Y)] {W W' Q : C}
    (g : W ⟶ W') (g' : W' ⟶ W) (f : Q ⟶ Q) :
    LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) ((g ≫ g') ⊗ₘ f)) =
      LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) ((g' ≫ g) ⊗ₘ f)) := by
  have h : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z), Linear.rightComp k (𝟙_ C) (p ≫ q) =
      Linear.rightComp k (𝟙_ C) q ∘ₗ Linear.rightComp k (𝟙_ C) p :=
    fun p q => LinearMap.ext fun a => (Category.assoc a p q).symm
  have e₁ : (g ≫ g') ⊗ₘ f = (g ⊗ₘ f) ≫ (g' ⊗ₘ 𝟙 Q) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  have e₂ : (g' ≫ g) ⊗ₘ f = (g' ⊗ₘ 𝟙 Q) ≫ (g ⊗ₘ f) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [e₁, e₂, h, h, LinearMap.trace_comp_comm']

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
variable (k) in
/-- The trace on invariant vectors beside isomorphic rims. -/
theorem trace_rightComp_whiskerLeft_congr [∀ X Y : C, Module.Finite k (X ⟶ Y)] {W W' Q : C}
    (i : W ≅ W') (f : Q ⟶ Q) :
    LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (W ◁ f)) =
      LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (W' ◁ f)) := by
  rw [← id_tensorHom, ← id_tensorHom, ← i.hom_inv_id, ← i.inv_hom_id]
  exact trace_rightComp_tensorHom_comp_comm k i.hom i.inv f

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- Additive, homogeneous and cyclic functions of endomorphisms that agree on the simple objects
of a degree agree on the endomorphisms of every object of that degree. -/
theorem cyclic_ext {g : G} {N : ℕ} {S : Fin N → C} (hS : γ.IsRepresentativeSimples k g S)
    (τ τ' : ∀ X : C, (X ⟶ X) →ₗ[k] k)
    (hτ : ∀ {X Y : C} (p : X ⟶ Y) (q : Y ⟶ X), τ X (p ≫ q) = τ Y (q ≫ p))
    (hτ' : ∀ {X Y : C} (p : X ⟶ Y) (q : Y ⟶ X), τ' X (p ≫ q) = τ' Y (q ≫ p))
    (h : ∀ i, τ (S i) (𝟙 _) = τ' (S i) (𝟙 _)) {X : C} (hX : γ.component g X) (f : X ⟶ X) :
    τ X f = τ' X f := by
  obtain ⟨m, s, p, q, htot, -, -⟩ := KirbyColour.exists_splitting hS hX
  have hf : f = ∑ a, p a ≫ q a ≫ f := by
    simp_rw [← Category.assoc, ← Preadditive.sum_comp, htot, Category.id_comp]
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨c, hc⟩ := TensorCat.exists_smul_id_eq (hS.end_scalar (s a)) ((q a ≫ f) ≫ p a)
  rw [hτ, hτ', ← hc, map_smul, map_smul, h]

omit [IsSpherical C] in
/-- The dimension of a product of objects of a list. -/
theorem scalarDim_listObj (hγ : γ.IsGFusion k) {L : Type*} (o : L → C) : ∀ l : List L,
    scalarDim k (Autonomous.listObj o l) = (l.map fun a => scalarDim k (o a)).prod
  | [] => PivotalCategoryB.scalarDim_unit k hγ.unit_end
  | a :: l => by
    rw [List.map_cons, List.prod_cons, ← scalarDim_listObj hγ o l]
    exact PivotalCategoryB.scalarDim_tensor k hγ.unit_end _ _

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- The product of objects of degrees `e i` has the product of these degrees. -/
theorem component_listObj_ofFn {M : G → ℕ} {y : ∀ a, Fin (M a) → C}
    (hy : ∀ a i, γ.component a (y a i)) : ∀ {n : ℕ} (e : Fin n → G) (r : ∀ i, Fin (M (e i))),
    γ.component (List.ofFn e).prod
      (Autonomous.listObj (fun j : Σ a, Fin (M a) => y j.1 j.2) (List.ofFn fun i => ⟨e i, r i⟩))
  | 0, e, r => by
    simp only [List.ofFn_zero, List.prod_nil]
    exact γ.unit_mem
  | n + 1, e, r => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons]
    exact γ.tensor_mem (hy _ (r 0)) (component_listObj_ofFn hy _ fun i => r i.succ)

/-- **The rim absorbed**: the traces on invariant vectors of an endomorphism beside `n + 1` simple
objects of the degrees `e i`, weighted by their dimensions, add up to the `n`-th power of the
dimension of the neutral component times the categorical trace, when the degree of the
endomorphism is inverse to the product of the `e i`. -/
theorem sum_trace_rightComp_listObj (hγ : γ.IsGFusion k) {N : ℕ} {I : Fin N → C}
    (hI : γ.IsRepresentativeSimples k 1 I) {M : G → ℕ} {y : ∀ a, Fin (M a) → C}
    (hy : ∀ a, γ.IsRepresentativeSimples k a (y a)) {n : ℕ} (e : Fin (n + 1) → G) {Q : C}
    (hQ : γ.component ((List.ofFn e).prod)⁻¹ Q) (f : Q ⟶ Q) :
    ∑ r : ∀ i, Fin (M (e i)), (∏ i, scalarDim k (y (e i) (r i))) *
        LinearMap.trace k _ (Linear.rightComp k (𝟙_ C)
          (Autonomous.listObj (fun j : Σ a, Fin (M a) => y j.1 j.2)
            (List.ofFn fun i => ⟨e i, r i⟩) ◁ f)) =
      (∑ i, scalarDim k (I i) ^ 2) ^ n * scalarTrace k f := by
  classical
  have hfin := hγ.finite_hom
  set P := (List.ofFn e).prod with hP
  set o := fun j : Σ a, Fin (M a) => y j.1 j.2
  -- the trace on invariant vectors, as a function of the endomorphism of the rim
  let t : ∀ W : C, (W ⟶ W) → k := fun W g =>
    LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (g ⊗ₘ f))
  have htadd : ∀ (W : C) (g g' : W ⟶ W), t W (g + g') = t W g + t W g' := fun W g g' => by
    simp only [t]
    rw [← map_add]
    exact congrArg _ (LinearMap.ext fun a => by simp [MonoidalPreadditive.add_tensor])
  have htzero : ∀ W : C, t W 0 = 0 := fun W => by simpa using htadd W 0 0
  have hid : ∀ W : C, LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (W ◁ f)) = t W (𝟙 W) :=
    fun W => by simp only [t, id_tensorHom]
  have hcongr : ∀ {X Y : C}, X = Y → t X (𝟙 X) = t Y (𝟙 Y) := fun {X Y} h => h ▸ rfl
  -- one simple object beside an endomorphism
  have hone : ∑ j, scalarDim k (y P j) * t (y P j) (𝟙 _) = scalarTrace k f := by
    simp only [← hid]
    let τ : ∀ X : C, (X ⟶ X) →ₗ[k] k := fun X =>
      { toFun := fun p => ∑ j, scalarDim k (y P j) *
          LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (y P j ◁ p))
        map_add' := fun p p' => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_add, ← map_add]
          exact congrArg _ (congrArg _ (LinearMap.ext fun a => by simp))
        map_smul' := fun c p => by
          rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_left_comm, ← smul_eq_mul c, ← map_smul]
          exact congrArg _ (congrArg _ (LinearMap.ext fun a => by simp)) }
    let σ : ∀ X : C, (X ⟶ X) →ₗ[k] k := fun X =>
      { toFun := scalarTrace k
        map_add' := PivotalCategoryB.scalarTrace_add k hγ.unit_end
        map_smul' := PivotalCategoryB.scalarTrace_smul k hγ.unit_end }
    have happ : ∀ (X : C) (p : X ⟶ X), τ X p = ∑ j, scalarDim k (y P j) *
        LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (y P j ◁ p)) := fun _ _ => rfl
    refine cyclic_ext (hy P⁻¹) τ σ (fun {X Y} p q => ?_)
      (fun p q => PivotalCategoryB.scalarTrace_comp_comm k p q) (fun i => ?_) hQ f
    · rw [happ, happ]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      have hc : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
          Linear.rightComp k (𝟙_ C) (y P j ◁ (p ≫ q)) =
            Linear.rightComp k (𝟙_ C) (y P j ◁ q) ∘ₗ Linear.rightComp k (𝟙_ C) (y P j ◁ p) :=
        fun p q => LinearMap.ext fun a => by simp
      rw [hc, hc, LinearMap.trace_comp_comm']
    · refine Eq.trans ?_ (PivotalCategoryB.scalarDim_eq_scalarTrace_id k (y P⁻¹ i))
      refine Eq.trans ?_ ((KirbyColour.sum_scalarDim_mul_finrank_tensor_right hγ (hy P)
        ((hy P⁻¹).mem i) (Z := 𝟙_ C) ((mul_inv_cancel P).symm ▸ γ.unit_mem)).trans
          (by rw [PivotalCategoryB.scalarDim_unit k hγ.unit_end, one_mul]))
      rw [happ]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      rw [← LinearMap.trace_id k (𝟙_ C ⟶ y P j ⊗ y P⁻¹ i)]
      exact congrArg _ (LinearMap.ext fun a => by simp)
  -- the sum over the first simple object absorbs the others
  have hD : (∑ i, scalarDim k (I i) ^ 2) ^ n =
      ∏ i : Fin n, ∑ j, scalarDim k (y (e i.succ) j) ^ 2 := by
    simp only [fun a => KirbyColour.sum_scalarDim_sq_eq hγ (hy a) hI, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [← (Fin.consEquiv fun i => Fin (M (e i))).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    ← hone, hD, Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmem := component_listObj_ofFn (fun a i => (hy a).mem i) (fun i => e i.succ) r
  have hP' : P = e 0 * (List.ofFn fun i => e i.succ).prod := by
    rw [hP, List.ofFn_succ, List.prod_cons]
  have habs := KirbyColour.sum_scalarDim_smul_tensor_right hγ (hy (e 0)) hmem
    (hy _) t (fun W _ => htadd W) (fun W _ => htzero W)
    (fun W W' _ _ g g' => trace_rightComp_tensorHom_comp_comm k g g' f)
  rw [← hP'] at habs
  simp only [smul_eq_mul] at habs
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hid, pow_two,
    Finset.prod_mul_distrib]
  rw [mul_assoc, show (∏ i, scalarDim k (y (e i.succ) (r i))) =
      scalarDim k (Autonomous.listObj o (List.ofFn fun i => ⟨e i.succ, r i⟩))
    by rw [scalarDim_listObj hγ, List.map_ofFn, List.prod_ofFn]; rfl, ← habs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  refine congrArg (_ * ·) (hcongr ?_)
  simp [List.ofFn_succ, o]

end Rim

end DefectTQFT.SurgeryHQFT

end
