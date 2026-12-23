/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.StateSum.ComplementaryBalls.Complex
import Canon.Lemmas.DefectTQFT.StateSum.ComplementaryBalls.Model
import Canon.Lemmas.StateSum.Graded.GhostCone
import Canon.Lemmas.DefectTQFT.RelativeStateSum

/-!
# Complementary balls in the boundary of the 4-simplex have one relative state sum

The two sides of an oriented Pachner move of the triangulations of 3-manifolds, the balls of the
facets of the 4-simplex omitting a member of `T` and of those omitting a member of the
complement, have the same state sum relative to their common boundary, each with its own power
of the dimension of the category for the vertices.

## Main results

* `DefectTQFT.ComplementaryBalls.relativeStateSum_eq`: the two sums agree.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex StateSum

universe u v₁ u₁

noncomputable section

namespace DefectTQFT.ComplementaryBalls

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {N : ℕ} {M : LabelModel.{u, 0, 0, v₁} k (Fin n) (Fin N)}
  {L : PreAbstractSimplicialComplex (Fin 5)}

/-- The weights of the edges that freeze a colouring of the boundary `L`. -/
def edgeWeights (d : Fin n → k) (c₀ : Colouring k (simples hS) L fun _ => Finset.univ)
    (x y : Fin 5) (j : Fin n) : k :=
  Function.extend (fun e : L.OrdEdge => e.1)
    (fun e => if j = (c₀.1 e).1 then d j else 0) (fun _ => d j) (x, y)

/-- The weights of the triangles that freeze a colouring of the boundary `L`. -/
def triangleWeights (c₀ : Colouring k (simples hS) L fun _ => Finset.univ)
    (x y z : Fin 5) (i : Fin N) : k :=
  Function.extend (fun t : L.OrdTriangle => t.1)
    (fun t => if (i : ℕ) = c₀.2 t then 1 else 0) (fun _ => 1) (x, y, z)

/-- Weights of edges of the five vertices on pairs of natural numbers, `d` elsewhere. -/
def natEdgeWeights (d : Fin n → k) (w : Fin 5 → Fin 5 → Fin n → k) (a b : ℕ) : Fin n → k :=
  if h : a < 5 ∧ b < 5 then w ⟨a, h.1⟩ ⟨b, h.2⟩ else d

/-- Weights of triangles of the five vertices on triples of natural numbers, one elsewhere. -/
def natTriangleWeights (w : Fin 5 → Fin 5 → Fin 5 → Fin N → k) (a b c : ℕ) : Fin N → k :=
  if h : a < 5 ∧ b < 5 ∧ c < 5 then w ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2⟩ else fun _ => 1

/-- Every triangle of a ball lies on one of its tetrahedra. -/
theorem exists_isFaceOf (T : Finset (Fin 5)) (t : (simplexBoundaryBall 3 T).OrdTriangle) :
    ∃ σ : (simplexBoundaryBall 3 T).OrdTetrahedron, IsFaceOf t σ := by
  obtain ⟨-, i, hi, hit⟩ := t.2.2.2
  obtain ⟨w, hwi, hwt⟩ : ∃ w, w ≠ i ∧ w ∉ t.verts := by
    by_contra! h
    have hsub : Finset.univ.erase i ⊆ t.verts := fun w hw => h w (Finset.mem_erase.1 hw).1
    have := Finset.card_le_card hsub
    rw [t.card_verts, Finset.card_erase_of_mem (Finset.mem_univ i)] at this
    simp at this
  obtain ⟨σ, -, hσ⟩ := exists_tetrahedron_of_insert t hwt
    ⟨Finset.insert_nonempty _ _, i, hi, by
      simp only [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hwi, hit⟩⟩
  exact ⟨σ, hσ⟩

open Classical in
/-- The relative state sum of a ball is a positional sum of the model. -/
theorem relativeStateSum_eq_positionalSum (hM : IsFinBasisModel hS M) (T : Finset (Fin 5))
    (J₁ : Finset (Fin n)) (P : Set (Fin 4 → Fin 5))
    (A₁ : (⊥ : PreAbstractSimplicialComplex (Fin 0)).OrdEdge → Finset (Fin n))
    (c₁ : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁)
    (c₀ : Colouring k (simples hS) L fun _ => Finset.univ) :
    relativeStateSum k (simples hS) J₁ (simplexBoundaryBall 3 T) (fun _ => Finset.univ) P L
        (fun _ => Finset.univ) id ⊥ A₁ Fin.elim0 c₁ c₀ =
      (colourDim k (simples hS) J₁)⁻¹ ^ 5 * positionalSum M.gp M.gn ∅ (edgeWeights M.d c₀) (triangleWeights c₀)
        (simplexBoundaryBall 3 T) P := by
  have : Finite (simplexBoundaryBall 3 T).OrdEdge := Subtype.finite
  have : Finite (simplexBoundaryBall 3 T).OrdTriangle := Subtype.finite
  let := Fintype.ofFinite (simplexBoundaryBall 3 T).OrdEdge
  let := Fintype.ofFinite (simplexBoundaryBall 3 T).OrdTriangle
  unfold relativeStateSum
  rw [positionalSum_eq_sum_colouring hS hM (exists_isFaceOf T) P, Fintype.card_fin,
    Fintype.card_fin, Nat.sub_zero]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  have h₀ : Restricts Fin.elim0 c c₁ := ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩
  simp only [h₀, and_true]
  have hte : ∀ (t : L.OrdTriangle) (t' : (simplexBoundaryBall 3 T).OrdTriangle), t'.1 =
      (id t.1.1, id t.1.2.1, id t.1.2.2) →
      triangleWeights (N := N) c₀ t'.1.1 t'.1.2.1 t'.1.2.2
          (Fin.castLE (hM.rank_le (c.1 t'.edge0).1 (c.1 t'.edge1).1 (c.1 t'.edge2).1) (c.2 t' :)) =
        if (c.2 t' : ℕ) = c₀.2 t then (1 : k) else 0 := fun t t' h => by
    have hinj : Function.Injective (fun t : L.OrdTriangle => t.1) := fun _ _ e => Subtype.ext e
    unfold triangleWeights
    rw [show (t'.1.1, t'.1.2.1, t'.1.2.2) = (fun t : L.OrdTriangle => t.1) t from h,
      hinj.extend_apply]
    rfl
  have hee : ∀ (e : L.OrdEdge) (e' : (simplexBoundaryBall 3 T).OrdEdge), e'.1 =
      (id e.1.1, id e.1.2) →
      edgeWeights M.d c₀ e'.1.1 e'.1.2 (c.1 e').1 =
        if (c.1 e').1 = (c₀.1 e).1 then M.d (c.1 e').1 else 0 := fun e e' h => by
    have hinj : Function.Injective (fun e : L.OrdEdge => e.1) := fun _ _ e => Subtype.ext e
    unfold edgeWeights
    rw [show (e'.1.1, e'.1.2) = (fun e : L.OrdEdge => e.1) e from h, hinj.extend_apply]
  split_ifs with hR
  · rw [mul_assoc]
    refine congrArg₂ (· * ·) rfl ?_
    rw [finprod_eq_one_of_forall_eq_one (f := fun t : (simplexBoundaryBall 3 T).OrdTriangle =>
      triangleWeights (N := N) c₀ t.1.1 t.1.2.1 t.1.2.2
        (Fin.castLE (hM.rank_le (c.1 t.edge0).1 (c.1 t.edge1).1 (c.1 t.edge2).1) (c.2 t :)))
      fun t => ?_, one_mul]
    · refine finprod_congr fun e => ?_
      rw [if_neg fun ⟨e₀, _⟩ => e₀.1.1.elim0]
      by_cases h : ∃ e₁ : L.OrdEdge, e₁.1 = e.1
      · obtain ⟨e₁, h⟩ := h
        rw [hee e₁ e h.symm, if_pos (hR.1 e₁ e h.symm), hM.d_eq]
      · unfold edgeWeights
        rw [Function.extend_apply' _ _ _ h, hM.d_eq]
    · by_cases h : ∃ t₁ : L.OrdTriangle, t₁.1 = t.1
      · obtain ⟨t₁, h⟩ := h
        rw [hte t₁ t h.symm, if_pos (hR.2 t₁ t h.symm)]
      · unfold triangleWeights
        rw [Function.extend_apply' _ _ _ h]
  · simp only [Restricts, not_and_or, not_forall] at hR
    rcases hR with ⟨e, e', he, hne⟩ | ⟨t, t', ht, hne⟩
    · exact (mul_eq_zero_of_right _ (finprod_eq_zero
        (fun e : (simplexBoundaryBall 3 T).OrdEdge => edgeWeights M.d c₀ e.1.1 e.1.2 (c.1 e).1) e'
        ((hee e e' he).trans (if_neg hne)) (Set.toFinite _))).symm
    · exact (mul_eq_zero_of_left (mul_eq_zero_of_right _ (finprod_eq_zero
        (fun t : (simplexBoundaryBall 3 T).OrdTriangle => triangleWeights (N := N) c₀ t.1.1 t.1.2.1
          t.1.2.2 (Fin.castLE (hM.rank_le (c.1 t.edge0).1 (c.1 t.edge1).1 (c.1 t.edge2).1)
            (c.2 t :))) t'
        ((hte t t' ht).trans (if_neg hne)) (Set.toFinite _))) _).symm

/-- The vertices of the completion are `5` and those of the ball. -/
theorem ncard_vertices_completedBall {T : Finset (Fin 5)} (hT : T.Nonempty)
    (hT' : T ≠ Finset.univ) :
    (completedBall T).vertices.ncard = (simplexBoundaryBall 3 T).vertices.ncard + 1 ∧
      ((completedBall T).flip (natSet Tᶜ) (natSet T)).vertices.ncard =
        (simplexBoundaryBall 3 Tᶜ).vertices.ncard + 1 := by
  have h5 : ({5} : Finset ℕ) ∈ (completedBall T).faces := by
    refine Or.inr ⟨Finset.mem_singleton_self _, ?_, ?_⟩
    · rw [Finset.erase_singleton, Finset.subset_empty, Finset.image_eq_empty]
      exact hT.ne_empty
    · rw [Finset.erase_singleton, Finset.empty_union]
      exact natSet_mem hT hT'
  have key : ∀ (K : PreAbstractSimplicialComplex ℕ) (B : PreAbstractSimplicialComplex (Fin 5)),
      {5} ∈ K.faces → (∀ s, s.image Fin.val ∈ K.faces ↔ s ∈ B.faces) →
      (∀ f ∈ K.faces, 5 ∉ f → ∃ s ∈ B.faces, s.image Fin.val = f) →
      K.vertices.ncard = B.vertices.ncard + 1 := by
    intro K B h5 him hex
    have he : K.vertices = insert 5 (Fin.val '' B.vertices) := by
      ext x
      constructor
      · intro hx
        by_cases hx5 : x = 5
        · exact Or.inl hx5
        obtain ⟨s, hs, e⟩ := hex {x} hx (by simpa using Ne.symm hx5)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_singleton_self x :
          x ∈ s.image Fin.val)
        exact Or.inr ⟨y, subset_vertices_of_mem hs hy, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact h5
        · have := (him {y}).2 hy
          rwa [Finset.image_singleton] at this
    rw [he, Set.ncard_insert_of_notMem (by rintro ⟨y, -, h⟩; exact y.isLt.ne h) (Set.toFinite _),
      Set.ncard_image_of_injective _ Fin.val_injective]
  have h5' : ¬natSet Tᶜ ⊆ ({5} : Finset ℕ) := fun h => ?_
  · have h5'' : ({5} : Finset ℕ) ∈ ((completedBall T).flip (natSet Tᶜ) (natSet T)).faces :=
      show _ ∧ _ from ⟨h5', Or.inl h5⟩
    exact ⟨key _ _ h5 (fun s => image_mem_completedBall) fun f hf h => exists_image_eq hf h,
      key ((completedBall T).flip (natSet Tᶜ) (natSet T)) _ h5''
        (fun s => image_mem_flip) fun f hf h => exists_image_eq_flip hf h⟩
  obtain ⟨i, hi⟩ : (Tᶜ : Finset (Fin 5)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hT'
  exact i.isLt.ne (Finset.mem_singleton.1 (h (Finset.mem_image_of_mem _ hi)))

open Classical in
/-- The two sums, for a set of at least two facets. -/
theorem relativeStateSum_eq_of_two_le (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ i, IsSimpleObject k (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {T : Finset (Fin 5)} (h2 : 2 ≤ T.card) (hT' : T ≠ Finset.univ) (ε : ℤˣ)
    (hL : L.faces = (simplexBoundaryBall 3 T).faces ∩ (simplexBoundaryBall 3 Tᶜ).faces)
    {P P' : Set (Fin 4 → Fin 5)}
    (hP : ∀ σ : (simplexBoundaryBall 3 T).OrdTetrahedron, σ.toFun ∈ P ↔
      DefectTQFT.simplexBoundaryOrientation 3 ε (List.ofFn σ.toFun) = -1)
    (hP' : ∀ σ : (simplexBoundaryBall 3 Tᶜ).OrdTetrahedron, σ.toFun ∈ P' ↔
      DefectTQFT.simplexBoundaryOrientation 3 (-ε) (List.ofFn σ.toFun) = -1)
    {A₁ A₁' : (⊥ : PreAbstractSimplicialComplex (Fin 0)).OrdEdge → Finset (Fin n)}
    (c₁ : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁)
    (c₁' : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁')
    (c₀ : Colouring k (simples hS) L fun _ => Finset.univ) :
    let D := IsAdditiveSpherical.categoryDim k C
    D ^ (5 - (simplexBoundaryBall 3 T).vertices.ncard) *
        relativeStateSum k (simples hS) Finset.univ (simplexBoundaryBall 3 T) (fun _ => Finset.univ) P L
          (fun _ => Finset.univ) id ⊥ A₁ Fin.elim0 c₁ c₀ =
      D ^ (5 - (simplexBoundaryBall 3 Tᶜ).vertices.ncard) *
        relativeStateSum k (simples hS) Finset.univ (simplexBoundaryBall 3 Tᶜ) (fun _ => Finset.univ) P' L
          (fun _ => Finset.univ) id ⊥ A₁' Fin.elim0 c₁' c₀ := by
  intro D
  have hT : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨N, M, Sw, hM, hstar, h23, h14, hdimM⟩ := exists_finBasisModel hC hS hS_ne hS_all
  rw [relativeStateSum_eq_positionalSum hM, relativeStateSum_eq_positionalSum hM,
    colourDim_univ, show PivotalCategoryB.categoryDim k (fun j => (simples hS j : C)) = D from
      (IsAdditiveSpherical.categoryDim_eq_of_complete hS hS_ne hS_all).symm]
  set de := edgeWeights M.d c₀
  set wt := triangleWeights (N := N) c₀
  have hval : ∀ {K : PreAbstractSimplicialComplex ℕ} {B : PreAbstractSimplicialComplex (Fin 5)}
      {Q : Set (Fin 4 → ℕ)} {P : Set (Fin 4 → Fin 5)},
      (∀ s, s.image Fin.val ∈ K.faces ↔ s ∈ B.faces) →
      (∀ f ∈ K.faces, 5 ∉ f → ∃ s ∈ B.faces, s.image Fin.val = f) →
      (∀ σ : B.OrdTetrahedron, Fin.val ∘ σ.toFun ∈ Q ↔ σ.toFun ∈ P) →
      positionalSum M.gp M.gn ∅ (natEdgeWeights M.d de) (natTriangleWeights wt) (K.deletion 5) Q =
        positionalSum M.gp M.gn ∅ de wt B P := by
    intro K B Q P him hex hQ
    refine positionalSum_eq_of_forall_exists_image (K := B) (M := K.deletion 5)
      ⟨Fin.val_injective, fun x y h _ => h, fun s hs =>
        ⟨(him s).2 hs, five_notMem_image s⟩⟩ (fun f hf => hex f hf.1 hf.2) hQ (fun e => ?_)
      fun t => ?_
    · simp [natEdgeWeights]
    · simp [natTriangleWeights]
  have hwt : ∀ x y z, x < y → y < z → insert 5 ({x, y, z} : Finset ℕ) ∉ (completedBall T).faces →
      natTriangleWeights wt x y z = fun _ => (1 : k) := by
    intro x y z hxy hyz h
    unfold natTriangleWeights
    split_ifs with hlt
    · funext i
      refine Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => h ?_
      have hm : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin 5)) ∈ L.faces := t.2.2.2
      replace hm := hL.subset hm
      rw [ht] at hm
      have := (insert_mem_completedBall (Finset.insert_nonempty _ _)).2 hm
      simpa [Finset.image_insert] using this
    · rfl
  have hnew : ∀ a ∈ natSet Tᶜ ∪ natSet T, ∀ b ∈ natSet Tᶜ ∪ natSet T, a ≠ b →
      natSet Tᶜ ⊆ {a, b} ∨ natSet T ⊆ {a, b} → natEdgeWeights M.d de a b = M.d := by
    intro a ha b hb hab hsub
    unfold natEdgeWeights
    split_ifs with hlt
    · funext j
      refine Function.extend_apply' _ _ _ fun ⟨e, he⟩ => ?_
      have hm : ({e.1.1, e.1.2} : Finset (Fin 5)) ∈ L.faces := e.2.2
      replace hm := hL.subset hm
      rw [he] at hm
      have himg : ({a, b} : Finset ℕ) =
          ({⟨a, hlt.1⟩, ⟨b, hlt.2⟩} : Finset (Fin 5)).image Fin.val := by
        simp [Finset.image_insert]
      obtain ⟨⟨-, i, hi, hi'⟩, -, j', hj, hj'⟩ := hm
      rw [himg] at hsub
      rcases hsub with h | h
      · exact hj' (natSet_subset.1 h hj)
      · exact hi' (natSet_subset.1 h hi)
    · rfl
  have hcard : (natSet Tᶜ).card + (natSet T).card = 5 := by
    rw [natSet, natSet, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_image_of_injective _ Fin.val_injective, add_comm, Finset.card_add_card_compl,
      Fintype.card_fin]
  have key := LabelModel.normalized_positionalSum_flip (q := 5) (wt := natTriangleWeights wt)
    Sw hstar (isSingularManifold_completedBall h2 hT')
    (isOrientation_completedOrientation h2 hT' ε) (flippable_completedBall hT hT') hcard
    (by rw [union_natSet]; simp) hwt (c := ∑ j, M.d j ^ 2) (hdimM ▸ hdim)
    (hasMoveIdentities h23 h14 hnew)
  rw [hval (B := simplexBoundaryBall 3 T) (P := P) (fun s => image_mem_completedBall)
      (fun f hf h => exists_image_eq hf h) fun σ => ?_,
    hval (B := simplexBoundaryBall 3 Tᶜ) (P := P') (fun s => image_mem_flip)
      (fun f hf h => exists_image_eq_flip hf h) fun σ => ?_,
    (ncard_vertices_completedBall hT hT').1, (ncard_vertices_completedBall hT hT').2, hdimM,
    pow_succ, pow_succ] at key
  · have hv : ∀ B : PreAbstractSimplicialComplex (Fin 5), B.vertices.ncard ≤ 5 := fun B =>
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])
    have hD : ∀ m ≤ 5, D ^ (5 - m) * D⁻¹ ^ 5 = D⁻¹ ^ m := fun m hm => by
      rw [← Nat.sub_add_cancel hm, Nat.add_sub_cancel, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hdim, one_pow, one_mul]
    rw [← mul_assoc, hD _ (hv _), ← mul_assoc, hD _ (hv _)]
    refine mul_left_cancel₀ (inv_ne_zero hdim) ?_
    linear_combination -key
  · rw [hP' σ, comp_mem_flipOrientation hT σ.toFun_injective
      (σ.image_toFun ▸ σ.verts_mem)]
    exact mem_negativeOrderings_iff (-ε) σ.toFun_injective
  · rw [hP σ, comp_mem_completedOrientation]
    have : ¬T ⊆ Finset.univ.image σ.toFun := fun h => by
      obtain ⟨-, i, hi, hi'⟩ := σ.verts_mem
      exact hi' (σ.image_toFun ▸ h hi)
    rw [and_iff_left this]
    exact mem_negativeOrderings_iff ε σ.toFun_injective

open Classical in
/-- **Complementary balls have one relative state sum.**  For a nonempty proper set `T` of facets
of the 4-simplex with the sign `ε`, the balls of `T` and of its complement, with orderings
positive in the model when they are negative in the orientations induced with `ε` and `-ε`,
have the same state sum relative to their common boundary `L`, the powers of the dimension that
`relativeStateSum` puts on numbers that are no vertices taken away. -/
theorem relativeStateSum_eq (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ i, IsSimpleObject k (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {T : Finset (Fin 5)} (hT : T.Nonempty) (hT' : T ≠ Finset.univ) (ε : ℤˣ)
    (hL : L.faces = (simplexBoundaryBall 3 T).faces ∩ (simplexBoundaryBall 3 Tᶜ).faces)
    {P P' : Set (Fin 4 → Fin 5)}
    (hP : ∀ σ : (simplexBoundaryBall 3 T).OrdTetrahedron, σ.toFun ∈ P ↔
      DefectTQFT.simplexBoundaryOrientation 3 ε (List.ofFn σ.toFun) = -1)
    (hP' : ∀ σ : (simplexBoundaryBall 3 Tᶜ).OrdTetrahedron, σ.toFun ∈ P' ↔
      DefectTQFT.simplexBoundaryOrientation 3 (-ε) (List.ofFn σ.toFun) = -1)
    {A₁ A₁' : (⊥ : PreAbstractSimplicialComplex (Fin 0)).OrdEdge → Finset (Fin n)}
    (c₁ : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁)
    (c₁' : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁')
    (c₀ : Colouring k (simples hS) L fun _ => Finset.univ) :
    let D := IsAdditiveSpherical.categoryDim k C
    D ^ (5 - (simplexBoundaryBall 3 T).vertices.ncard) *
        relativeStateSum k (simples hS) Finset.univ (simplexBoundaryBall 3 T) (fun _ => Finset.univ) P L
          (fun _ => Finset.univ) id ⊥ A₁ Fin.elim0 c₁ c₀ =
      D ^ (5 - (simplexBoundaryBall 3 Tᶜ).vertices.ncard) *
        relativeStateSum k (simples hS) Finset.univ (simplexBoundaryBall 3 Tᶜ) (fun _ => Finset.univ) P' L
          (fun _ => Finset.univ) id ⊥ A₁' Fin.elim0 c₁' c₀ := by
  intro D
  rcases Nat.lt_or_ge T.card 2 with h | h
  · have h2 : 2 ≤ (Tᶜ).card := by
      have := Finset.card_add_card_compl T
      rw [Fintype.card_fin] at this
      omega
    have hne : Tᶜ ≠ Finset.univ := by simpa [Finset.compl_eq_univ_iff] using hT.ne_empty
    obtain ⟨U, rfl⟩ : ∃ U, T = Uᶜ := ⟨Tᶜ, (compl_compl T).symm⟩
    revert hL hP hP' hne h2
    rw [compl_compl]
    intro hL hP hP' h2 hne
    exact (relativeStateSum_eq_of_two_le hC hS hS_ne hS_all hdim h2 hne (-ε)
      (hL.trans (Set.inter_comm _ _)) hP' (by rwa [neg_neg]) c₁' c₁ c₀).symm
  · exact relativeStateSum_eq_of_two_le hC hS hS_ne hS_all hdim h hT' ε hL hP hP' c₁ c₁' c₀

end DefectTQFT.ComplementaryBalls

end
