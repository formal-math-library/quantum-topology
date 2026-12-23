/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.FamilyInvariance
import Canon.Lemmas.StateSum.Graded.PositionalFlip
import Canon.Lemmas.StateSum.PivotalSwap

/-!
# The category model in the standard bases as a label model

For finitely many simple objects of a finite semisimple spherical category one label model has
the standard bases of the state spaces, padded with zeros, and their duals.  Its weights are the
coefficients of the category model, they vanish beyond the dimensions, and they satisfy the
identities of the moves when the edges that a move creates or deletes have the dimensions as
weights.

## Main results

* `DefectTQFT.ComplementaryBalls.exists_finBasisModel`: the model.
* `DefectTQFT.ComplementaryBalls.hasMoveIdentities`: the identities of the moves.
* `DefectTQFT.ComplementaryBalls.positionalSum_eq_sum_colouring`: a positional sum of the model
  as a sum over colourings.
-/

open CategoryTheory MonoidalCategory TensorNetwork PreAbstractSimplicialComplex StateSum
open scoped TensorProduct

universe u v₁ u₁

noncomputable section

namespace DefectTQFT.ComplementaryBalls

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}

/-- The objects of a family as simple objects. -/
abbrev simples (hS : ∀ i, IsSimpleObject k (S i)) (i : Fin n) :
    {X : C // IsSimpleObject k X} :=
  ⟨S i, hS i⟩

/-- What is asked of a label model to compute the colourings by the family `S`. -/
structure IsFinBasisModel (hS : ∀ i, IsSimpleObject k (S i)) {N : ℕ}
    (M : LabelModel.{u, 0, 0, v₁} k (Fin n) (Fin N)) : Prop where
  d_eq : ∀ i, M.d i = sphericalTrace k (S i) (𝟙 _)
  rank_le : ∀ a b c, Module.finrank k (S b ⟶ S a ⊗ S c) ≤ N
  weight_eq : ∀ {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → Fin n)
    (s : ∀ t : K.OrdTriangle, Fin (Module.finrank k
      ((categoryModel k C).H (simples hS (ℓ t.edge0)) (simples hS (ℓ t.edge1))
        (simples hS (ℓ t.edge2))))) (s' : K.OrdTriangle → Fin N),
    (∀ t, (s' t : ℕ) = s t) → ∀ σ : K.OrdTetrahedron,
      (categoryModel k C).tetrahedronWeight
          (fun a b c => Module.finBasis k ((categoryModel k C).H a b c)) P
          (fun e => simples hS (ℓ e)) s σ = tetScalar M.gp M.gn P ℓ s' σ
  weight_eq_zero : ∀ {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → Fin n) (s' : K.OrdTriangle → Fin N)
    {t : K.OrdTriangle} {σ : K.OrdTetrahedron}, IsFaceOf t σ →
    Module.finrank k (S (ℓ t.edge1) ⟶ S (ℓ t.edge0) ⊗ S (ℓ t.edge2)) ≤ (s' t : ℕ) →
      tetScalar M.gp M.gn P ℓ s' σ = 0

variable (hC : IsFiniteSemisimpleSpherical k C) (hS : ∀ i, IsSimpleObject k (S i))

include hC in
/-- **The model.** -/
theorem exists_finBasisModel (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i)) :
    ∃ (N : ℕ) (M : LabelModel.{u, 0, 0, v₁} k (Fin n) (Fin N)) (D : M.SwapData),
      IsFinBasisModel hS M ∧ (∀ j, D.star (D.star j) = j) ∧ IsTwoThree M.d M.gp ∧
        IsOneFour M.d M.gp M.gn ∧
        ∑ j, M.d j ^ 2 = IsAdditiveSpherical.categoryDim k C := by
  classical
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  have : IsSpherical C := hC.1.1.toIsSpherical
  have hnd : IsNonDegenerate C := hC.1.2.1
  have hsplit : IsSplittingFamily k S := hC.1.isSplittingFamily hS hS_ne hS_all
  choose b b' hb using fun a c e : Fin n =>
    exists_isDualPair_tracePairing k hunit hnd (S c) (S a ⊗ S e)
  choose D hD hD' using fun a c e : Fin n =>
    (hb a c e).exists_dual_of_basis (Module.finBasis k (S c ⟶ S a ⊗ S e))
  obtain ⟨N, hN⟩ : ∃ N, ∀ a c e, Module.finrank k (S c ⟶ S a ⊗ S e) ≤ N :=
    ⟨Finset.univ.sup fun q : Fin n × Fin n × Fin n =>
      Module.finrank k (S q.2.1 ⟶ S q.1 ⊗ S q.2.2),
      fun a c e => Finset.le_sup (f := fun q : Fin n × Fin n × Fin n =>
        Module.finrank k (S q.2.1 ⟶ S q.1 ⊗ S q.2.2)) (Finset.mem_univ (a, c, e))⟩
  let B : ∀ a c e : Fin n, Fin N → (S c ⟶ S a ⊗ S e) := fun a c e =>
    Function.extend (Fin.castLE (hN a c e)) (Module.finBasis k (S c ⟶ S a ⊗ S e)) 0
  let B' : ∀ a c e : Fin n, Fin N → (S a ⊗ S e ⟶ S c) := fun a c e =>
    Function.extend (Fin.castLE (hN a c e)) (D a c e) 0
  have hB : ∀ a c e, IsDualPair (tracePairing (scalarTraceForm k) (S c) (S a ⊗ S e))
      (B a c e) (B' a c e) := fun a c e => (hD a c e).extend (Fin.castLE_injective _)
  have hBi : ∀ a c e (i : Fin N) (j : Fin (Module.finrank k (S c ⟶ S a ⊗ S e))),
      (i : ℕ) = j → B a c e i = Module.finBasis k (S c ⟶ S a ⊗ S e) j ∧
        B' a c e i = D a c e j := fun a c e i j h => by
    obtain rfl : Fin.castLE (hN a c e) j = i := Fin.ext h.symm
    exact ⟨(Fin.castLE_injective _).extend_apply _ _ _, (Fin.castLE_injective _).extend_apply _ _ _⟩
  have hBz : ∀ a c e (i : Fin N), Module.finrank k (S c ⟶ S a ⊗ S e) ≤ (i : ℕ) →
      B a c e i = 0 ∧ B' a c e i = 0 := fun a c e i h => by
    have hi : ¬∃ j, Fin.castLE (hN a c e) j = i := fun ⟨j, hj⟩ =>
      absurd (congrArg Fin.val hj) (ne_of_lt (lt_of_lt_of_le j.2 h))
    exact ⟨Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi⟩
  obtain ⟨star, hstar⟩ := exists_equiv_rightDual hS hS_ne hS_all
  have hinv : ∀ j, star (star j) = j := fun j => by
    obtain ⟨e⟩ := hstar j
    obtain ⟨e'⟩ := hstar (star j)
    let p : ExactPairing (S (star j)) (((S j)ᘁ : C)ᘁ : C) := exactPairingCongrLeft e
    exact hS_ne _ _
      ⟨e' ≪≫ rightDualIso inferInstance p ≪≫ (PivotalCategoryB.pivotalIso (S j)).symm⟩
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) :=
    fun _ _ f g => scalarTraceForm_comp_comm k f g
  refine ⟨N, categoryLabelModel (scalarTraceForm k) S B B' hB,
    categoryLabelModel_swapData hcyc S star (fun j => traceDualOfIso k (hstar j).some) B B' hB,
    ⟨fun i => ?_, hN, ?_, ?_⟩, hinv, categoryLabelModel_isTwoThree _ hsplit B B' hB, ?_, ?_⟩
  · change scalarTraceForm k (S i) (𝟙 _) = _
    rw [sphericalTrace_eq_scalarTraceForm]
  · intro V _ K P ℓ s s' hs σ
    unfold Model.tetrahedronWeight tetScalar
    have ht := sphericalTrace_eq_scalarTraceForm k (C := C)
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos h]
      refine ((repr_inverseOrZero_tracePairing₂ (sphericalTrace k) _ _ _ _
        (ht ▸ hD _ _ _) (ht ▸ hD _ _ _) (ht ▸ hD' _ _ _) (ht ▸ hD' _ _ _) _ _ _).trans
        (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
      rw [ht]
      change _ = posWeight (scalarTraceForm k) _ _ _ _ _ _ (B _ _ _ _) (B _ _ _ _) (B' _ _ _ _)
        (B' _ _ _ _)
      rw [(hBi (ℓ σ.face0.edge0) (ℓ σ.face1.edge1) (ℓ σ.face3.edge1)
          (s' σ.face1) (s σ.face1) (hs _)).1,
        (hBi (ℓ σ.face3.edge0) (ℓ σ.face3.edge1) (ℓ σ.face3.edge2)
          (s' σ.face3) (s σ.face3) (hs _)).1,
        (hBi (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face3.edge0)
          (s' σ.face0) (s σ.face0) (hs _)).2,
        (hBi (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge2)
          (s' σ.face2) (s σ.face2) (hs _)).2]
      rfl
    · rw [if_neg h, if_neg h]
      refine ((repr_inverseOrZero_tracePairing₂ (sphericalTrace k) _ _ _ _
        (ht ▸ hD _ _ _) (ht ▸ hD _ _ _) (ht ▸ hD' _ _ _) (ht ▸ hD' _ _ _) _ _ _).trans
        (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
      rw [ht]
      change _ = negWeight (scalarTraceForm k) _ _ _ _ _ _ (B _ _ _ _) (B _ _ _ _) (B' _ _ _ _)
        (B' _ _ _ _)
      rw [(hBi (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face3.edge0)
          (s' σ.face0) (s σ.face0) (hs _)).1,
        (hBi (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge2)
          (s' σ.face2) (s σ.face2) (hs _)).1,
        (hBi (ℓ σ.face0.edge0) (ℓ σ.face1.edge1) (ℓ σ.face3.edge1)
          (s' σ.face1) (s σ.face1) (hs _)).2,
        (hBi (ℓ σ.face3.edge0) (ℓ σ.face3.edge1) (ℓ σ.face3.edge2)
          (s' σ.face3) (s σ.face3) (hs _)).2]
      rfl
  · intro V _ K P ℓ s' t σ hσ hle
    obtain ⟨h1, h2⟩ := hBz _ _ _ _ hle
    unfold tetScalar
    rcases hσ with rfl | rfl | rfl | rfl
    · have e1 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B
          (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face3.edge0) (s' σ.face0) = 0 := h1
      have e2 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B'
          (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face3.edge0) (s' σ.face0) = 0 := h2
      split_ifs <;> simp [LabelModel.gp, LabelModel.gn, e1, e2]
    · have e1 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B
          (ℓ σ.face0.edge0) (ℓ σ.face1.edge1) (ℓ σ.face3.edge1) (s' σ.face1) = 0 := h1
      have e2 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B'
          (ℓ σ.face0.edge0) (ℓ σ.face1.edge1) (ℓ σ.face3.edge1) (s' σ.face1) = 0 := h2
      split_ifs <;> simp [LabelModel.gp, LabelModel.gn, e1, e2]
    · have e1 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B
          (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge2) (s' σ.face2) = 0 := h1
      have e2 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B'
          (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge2) (s' σ.face2) = 0 := h2
      split_ifs <;> simp [LabelModel.gp, LabelModel.gn, e1, e2]
    · have e1 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B
          (ℓ σ.face3.edge0) (ℓ σ.face3.edge1) (ℓ σ.face3.edge2) (s' σ.face3) = 0 := h1
      have e2 : (categoryLabelModel (scalarTraceForm k) S B B' hB).B'
          (ℓ σ.face3.edge0) (ℓ σ.face3.edge1) (ℓ σ.face3.edge2) (s' σ.face3) = 0 := h2
      split_ifs <;> simp [LabelModel.gp, LabelModel.gn, e1, e2]
  · exact categoryLabelModel_isOneFour _ S B B' hsplit.exists_smul_id_eq hB
      (fun j => by
        rw [scalarTraceForm_id k hunit]
        exact scalarDim_ne_zero_of_isSimpleObject k hunit hnd (hS j))
      (sum_scalarTraceForm_id_mul_finrank k hunit hsplit)
      (fun p r => sum_tr_id_smul_sum_comp _ hsplit (S p ⊗ S r) (fun q => B p q r)
        (fun q => B' p q r) (fun q => hB p q r))
  · rw [IsAdditiveSpherical.categoryDim_eq_of_complete hS hS_ne hS_all]
    unfold PivotalCategoryB.categoryDim
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (scalarTraceForm_id k hunit (S j))

variable {N : ℕ} {M : LabelModel.{u, 0, 0, v₁} k (Fin n) (Fin N)}

/-- The identities of the moves hold on five vertices when the edges through one of the two
simplices have the weights of the labels. -/
theorem hasMoveIdentities {D : M.SwapData} (h23 : IsTwoThree M.d M.gp)
    (h14 : IsOneFour M.d M.gp M.gn) {de : ℕ → ℕ → Fin n → k} {s t : Finset ℕ}
    (hnew : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, a ≠ b → s ⊆ {a, b} ∨ t ⊆ {a, b} → de a b = M.d) :
    M.HasMoveIdentities D.star de (∑ j, M.d j ^ 2) s t := by
  intro w hw him
  have hm : ∀ i, w i ∈ s ∪ t := fun i => him ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)
  have hne : ∀ i j : Fin 5, i < j → w i ≠ w j := fun i j h e => h.ne (hw e)
  have hd : ∀ j, M.d (D.star.symm j) = M.d j := fun j => by
    rw [← D.d_star, Equiv.apply_symm_apply]
  have hsymm : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, a ≠ b → s ⊆ {a, b} ∨ t ⊆ {a, b} →
      symmEdgeWeights D.star de a b = M.d := by
    intro a ha b hb hab hst
    funext j
    unfold symmEdgeWeights
    split_ifs
    · rw [hnew a ha b hb hab hst]
    · rw [hnew b hb a ha hab.symm (by rwa [Finset.pair_comm]), hd]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · intro e01 e02 e03 e04 e12 e14 e23 e24 e34 s012 s014 s023 s034 s124 s234 _ _ _ _ _ _ _ _ _
    simp only [hsymm _ (hm 1) _ (hm 3) (hne 1 3 (by decide))
      (h.imp (fun e => e.le) fun e => e.le)]
    clear hsymm
    exact h23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro e02 e03 e04 e23 e24 e34 s023 s024 s034 s234 _ _ _ _ _ _
    have hsub : ∀ i j : Fin 5, i < j → i = 1 ∨ j = 1 →
        symmEdgeWeights D.star de (w i) (w j) = M.d := fun i j hij hi => by
      refine hsymm _ (hm i) _ (hm j) (hne i j hij) ?_
      rcases h with rfl | rfl <;> rcases hi with rfl | rfl <;> simp
    simp only [hsub 0 1 (by decide) (Or.inr rfl), hsub 1 2 (by decide) (Or.inl rfl),
      hsub 1 3 (by decide) (Or.inl rfl), hsub 1 4 (by decide) (Or.inl rfl)]
    exact h14 _ _ _ _ _ _ _ _ _ _

open Classical in
/-- **A positional sum of the model is a sum over colourings.** -/
theorem positionalSum_eq_sum_colouring (hM : IsFinBasisModel hS M) {V : Type} [LinearOrder V]
    [Fintype V] {K : PreAbstractSimplicialComplex V}
    (hK : ∀ t : K.OrdTriangle, ∃ σ : K.OrdTetrahedron, IsFaceOf t σ) (P : Set (Fin 4 → V))
    (de : V → V → Fin n → k) (wt : V → V → V → Fin N → k) :
    positionalSum M.gp M.gn ∅ de wt K P =
      ∑ c : Colouring k (simples hS) K (fun _ => Finset.univ),
        (∏ᶠ σ : K.OrdTetrahedron, (categoryModel k C).tetrahedronWeight
          (fun a b d => Module.finBasis k ((categoryModel k C).H a b d)) P
          (fun e => simples hS (c.1 e).1) c.2 σ) *
        (∏ᶠ t : K.OrdTriangle, wt t.1.1 t.1.2.1 t.1.2.2
          (Fin.castLE (hM.rank_le (c.1 t.edge0).1 (c.1 t.edge1).1 (c.1 t.edge2).1) (c.2 t))) *
        ∏ᶠ e : K.OrdEdge, de e.1.1 e.1.2 (c.1 e).1 := by
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite K.OrdTetrahedron := Subtype.finite
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K.OrdTriangle
  let := Fintype.ofFinite K.OrdTetrahedron
  let i : Colouring k (simples hS) K (fun _ => Finset.univ) →
      (K.OrdEdge → Fin n) × (K.OrdTriangle → Fin N) :=
    fun c => (fun e => (c.1 e).1,
      fun t => Fin.castLE (hM.rank_le (c.1 t.edge0).1 (c.1 t.edge1).1 (c.1 t.edge2).1) (c.2 t))
  have hi : Function.Injective i := by
    rintro ⟨ℓ, s⟩ ⟨ℓ', s'⟩ h
    obtain rfl : ℓ = ℓ' := funext fun e => Subtype.ext (congrFun (congrArg Prod.fst h) e)
    refine Sigma.ext rfl (heq_of_eq (funext fun t => ?_))
    exact Fin.ext (congrArg (fun x : Fin N => (x : ℕ)) (congrFun (congrArg Prod.snd h) t))
  unfold positionalSum
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul, finprod_eq_prod_of_fintype]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective i hi _ _ (fun p hp => ?_) fun c => ?_).symm
  · obtain ⟨t, ht⟩ : ∃ t : K.OrdTriangle, Module.finrank k
        (S (p.1 t.edge1) ⟶ S (p.1 t.edge0) ⊗ S (p.1 t.edge2)) ≤ (p.2 t : ℕ) := by
      by_contra! hlt
      exact hp ⟨⟨fun e => ⟨p.1 e, Finset.mem_univ _⟩, fun t => ⟨p.2 t, hlt t⟩⟩,
        Prod.ext rfl (funext fun t => Fin.ext rfl)⟩
    obtain ⟨σ, hσ⟩ := hK t
    rw [Finset.prod_eq_zero (Finset.mem_univ σ) ?_, zero_mul, zero_mul]
    simpa using hM.weight_eq_zero P p.1 p.2 hσ ht
  · refine congrArg₂ (· * ·) (congrArg (· * _) (Finset.prod_congr rfl fun σ _ => ?_)) rfl
    simp only [Set.mem_empty_iff_false, exists_false, if_false]
    exact hM.weight_eq P (fun e => (c.1 e).1) c.2
      (fun t => Fin.castLE (hM.rank_le (c.1 t.edge0).1 (c.1 t.edge1).1 (c.1 t.edge2).1) (c.2 t))
      (fun t => rfl) σ

end DefectTQFT.ComplementaryBalls

end
