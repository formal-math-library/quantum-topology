/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Closed.Sum
import Canon.Lemmas.HQFT.StateSum.PatternIdentities
import Canon.Lemmas.StateSum.Recoupling

/-!
# Identities of weights that open a cylinder over a sphere

For the representatives of a graded category: the dual families pair to the identity matrix, two
opposite tetrahedra with two common faces are the identity on the other two over the dimension of
their common edge, and the ranks of the triangles on a pair of edges sum to the product of the
dimensions.

## Main results

* `FieldTheoryResults.SurgeryHQFT.sum_signWeight_mul_signWeight`: two opposite tetrahedra.
* `FieldTheoryResults.SurgeryHQFT.sum_weight_mul_rank`: the bubble.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork HQFT.StateSum
open _root_.StateSum (tracePairing)

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) (hγ : γ.IsGFusion k)

/-- The weight of a tetrahedron of the given sign. -/
def signWeight (σ : Bool) : _root_.StateSum.TetWeights k R.Label ℕ :=
  if σ then R.gp else R.gn

include hγ in
/-- The weight of a label is not zero. -/
theorem weight_ne_zero (j : R.Label) : R.weight j ≠ 0 := by
  rw [R.weight_eq_scalarTraceForm, _root_.StateSum.scalarTraceForm_id k hγ.unit_end]
  exact _root_.StateSum.scalarDim_ne_zero_of_isSimpleObject k hγ.unit_end hγ.isNonDegenerate
    (R.isLabelFamily.isSimpleObject j)

/-- The dual families of a triangle pair to the identity matrix. -/
theorem tr_comp_eq_ite (a b c : R.Label) (i i' : Fin (R.rank a b c)) :
    _root_.StateSum.sphericalTrace k (R.obj b) (R.B a b c i ≫ R.B' a b c i') =
      if i = i' then 1 else 0 := by
  classical
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have h := R.isDualPair_fin a b c le_rfl
  let v : Fin (R.rank a b c) → (R.obj b ⟶ R.obj a ⊗ R.obj c) := fun l => R.B a b c l
  have hs : (⊤ : Submodule k (R.obj b ⟶ R.obj a ⊗ R.obj c)) ≤ Submodule.span k (Set.range v) := by
    intro x _
    rw [← h.1 x]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hli : LinearIndependent k v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hs (Fintype.card_fin _)
  have e : ∑ l : Fin (R.rank a b c),
      (_root_.StateSum.sphericalTrace k (R.obj b) (R.B a b c i ≫ R.B' a b c l) -
      if i = l then 1 else 0) • v l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (h.1 (v i))
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ e i')

/-- The labels of a degree resolve an object of this degree. -/
theorem sum_smul_sum_comp {g : G} {X : C} (hX : γ.component g X) {ι : R.Label → Type*}
    [∀ j, Fintype (ι j)] (b : ∀ j, ι j → (R.obj j ⟶ X)) (b' : ∀ j, ι j → (X ⟶ R.obj j))
    (hb : ∀ j ∈ R.labelsOfDegree g,
      IsDualPair (tracePairing (_root_.StateSum.sphericalTrace k) (R.obj j) X) (b j) (b' j)) :
    ∑ j ∈ R.labelsOfDegree g, R.weight j • ∑ i, b' j i ≫ b j i = 𝟙 X := by
  obtain ⟨n, a, ha⟩ := R.covers g X hX
  exact _root_.StateSum.sum_tr_id_smul_sum_comp_of_cover (_root_.StateSum.sphericalTrace k)
    (R.labelsOfDegree g) (fun j _ => R.isLabelFamily.exists_smul_id_eq j)
    (fun i _ j _ hij => R.isLabelFamily.eq_zero i j hij) X
    ⟨n, fun m => ⟨⟨(a m).1.1, R.mem_labelsOfDegree.2 (a m).1.2⟩, (a m).2⟩, ha⟩ b b' hb

include hγ in
/-- A vector and a covector of one triangle compose to a multiple of the identity. -/
theorem comp_eq_smul (a b c : R.Label) (i i' : Fin (R.rank a b c)) :
    R.B a b c i ≫ R.B' a b c i' =
      (if i = i' then (R.weight b)⁻¹ else 0) • 𝟙 (R.obj b) := by
  obtain ⟨r, hr⟩ := R.isLabelFamily.exists_smul_id_eq b (R.B a b c i ≫ R.B' a b c i')
  have e := congrArg (_root_.StateSum.sphericalTrace k (R.obj b)) hr
  rw [map_smul, smul_eq_mul, tr_comp_eq_ite] at e
  have hr' : r = if i = i' then (R.weight b)⁻¹ else 0 := by
    have hw : _root_.StateSum.sphericalTrace k (R.obj b) (𝟙 (R.obj b)) ≠ 0 :=
      weight_ne_zero R hγ b
    split_ifs at e ⊢
    · exact eq_inv_of_mul_eq_one_left e
    · exact (mul_eq_zero.1 e).resolve_right hw
  exact hr.symm.trans (congrArg (· • 𝟙 (R.obj b)) hr')

include hγ in
/-- **Two opposite tetrahedra with two common faces**, positive first. -/
theorem sum_gp_mul_gn {g : G} (a b c d f : R.Label) (hg : g = d.1 * c.1)
    (i₁ i₁' : Fin (R.rank d f b)) (i₃ i₃' : Fin (R.rank c b a)) :
    ∑ e ∈ R.labelsOfDegree g, R.weight e * ∑ i₀ ∈ Finset.range (R.rank d e c),
        ∑ i₂ ∈ Finset.range (R.rank e f a),
          R.gp a b c d e f i₀ i₁ i₂ i₃ * R.gn a b c d e f i₀ i₁' i₂ i₃' =
      if i₁ = i₁' ∧ i₃ = i₃' then (R.weight b)⁻¹ else 0 := by
  have key := _root_.StateSum.sum_posWeight_mul_negWeight_eq_tr
    (_root_.StateSum.sphericalTrace k) (R.labelsOfDegree g) (e := R.obj) (a := R.obj a)
    (b := R.obj b) (c := R.obj c) (d := R.obj d) (f := R.obj f) (b' := R.obj b)
    (κ := fun j => Fin (R.rank d j c)) (μ := fun j => Fin (R.rank j f a))
    (fun j i => R.B d j c i) (fun j i => R.B' d j c i)
    (fun j i => R.B j f a i) (fun j i => R.B' j f a i)
    (sum_smul_sum_comp R (hg ▸ γ.tensor_mem (R.isLabelFamily.mem d) (R.isLabelFamily.mem c))
      _ _ fun j _ => R.isDualPair d j c)
    (fun j _ => R.isDualPair j f a) (R.B d f b i₁) (R.B c b a i₃) (R.B' d f b i₁')
    (R.B' c b a i₃')
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) key).trans ?_
  · refine congrArg₂ (· * ·) rfl ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [Finset.sum_range]
    rfl
  · have e := comp_eq_smul R hγ c b a i₃ i₃'
    erw [e, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, map_smul, smul_eq_mul,
      tr_comp_eq_ite]
    split_ifs <;> simp_all

include hγ in
/-- **Two opposite tetrahedra with two common faces** are the identity on the other two faces
over the dimension of the common edge. -/
theorem sum_signWeight_mul_signWeight (σ : Bool) {g : G} (a b c d f : R.Label)
    (hg : g = d.1 * c.1) {i₁ i₁' i₃ i₃' : ℕ} (h₁ : i₁ < R.rank d f b) (h₁' : i₁' < R.rank d f b)
    (h₃ : i₃ < R.rank c b a) (h₃' : i₃' < R.rank c b a) :
    ∑ e ∈ R.labelsOfDegree g, R.weight e * ∑ i₀ ∈ Finset.range (R.rank d e c),
        ∑ i₂ ∈ Finset.range (R.rank e f a),
          signWeight R σ a b c d e f i₀ i₁ i₂ i₃ * signWeight R (!σ) a b c d e f i₀ i₁' i₂ i₃' =
      if i₁ = i₁' ∧ i₃ = i₃' then (R.weight b)⁻¹ else 0 := by
  cases σ
  · refine (Eq.trans ?_ (sum_gp_mul_gn R hγ a b c d f hg ⟨i₁', h₁'⟩ ⟨i₁, h₁⟩ ⟨i₃', h₃'⟩
      ⟨i₃, h₃⟩)).trans (if_congr (by simp [eq_comm]) rfl rfl)
    simp [signWeight, mul_comm (R.gn _ _ _ _ _ _ _ _ _ _)]
  · refine (Eq.trans ?_ (sum_gp_mul_gn R hγ a b c d f hg ⟨i₁, h₁⟩ ⟨i₁', h₁'⟩ ⟨i₃, h₃⟩
      ⟨i₃', h₃'⟩)).trans (if_congr (by simp) rfl rfl)
    simp [signWeight]

include hγ in
/-- **The bubble**: over the labels of the degree of the third edge, the dimensions times the
ranks sum to the product of the dimensions of the other two. -/
theorem sum_weight_mul_rank (b c : R.Label) {g : G} (hg : g = b.1 * c.1⁻¹) :
    ∑ a ∈ R.labelsOfDegree g, R.weight a * (R.rank a b c : k) = R.weight c * R.weight b := by
  classical
  obtain ⟨F, hgF, hbF, hcF⟩ : ∃ F : Finset G, g ∈ F ∧ b.1 ∈ F ∧ c.1 ∈ F :=
    ⟨{g, b.1, c.1}, by simp⟩
  obtain ⟨b', rfl⟩ := R.exists_incl_eq F (j := b) hbF
  obtain ⟨c', rfl⟩ := R.exists_incl_eq F (j := c) hcF
  have hg' : g = _root_.StateSum.Graded.labelDeg F b' *
      (_root_.StateSum.Graded.labelDeg F c')⁻¹ := hg
  have key := _root_.StateSum.Graded.sum_fibre_bubble'
    (hS := _root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F) hγ (a := c') (b := b')
    hg' (_root_.StateSum.Graded.covers_label R.isRepresentative F hgF)
  simp only [R.weight_eq_scalarTraceForm]
  refine Eq.trans (Eq.symm ?_) key
  refine Finset.sum_bij (fun j _ => R.incl F j) (fun j hj => ?_)
    (fun j _ j' _ h => R.incl_injective F h) (fun j hj => ?_) fun j _ => rfl
  · rw [R.mem_labelsOfDegree]
    exact (_root_.StateSum.Graded.mem_fibre (deg := _root_.StateSum.Graded.labelDeg F)).1 hj
  · obtain ⟨j', hj'⟩ := R.exists_incl_eq F (j := j) (by
      rwa [R.mem_labelsOfDegree.1 hj])
    exact ⟨j', _root_.StateSum.Graded.mem_fibre.2 ((congrArg Sigma.fst hj').trans
      (R.mem_labelsOfDegree.1 hj)), hj'⟩

end FieldTheoryResults.SurgeryHQFT

end
