import Canon.DefectTQFT.RelativeStateSum
import Canon.StateSum.Invariant
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The relative state sum without ends

## Main statements

* `DefectTQFT.colourDim_map`, `DefectTQFT.colourDim_univ`: the dimension of the colours in the
  image of an embedding and of all of them.
* `DefectTQFT.relativeStateSum_closed_allowed`, `DefectTQFT.relativeStateSum_closed`: without ends
  it is the closed state sum.
* `DefectTQFT.relativeStateSum_exchange`: exchanging the ends conjugates by the weights of the
  vertices and edges of the ends.
* `DefectTQFT.relativeStateSum_reindex`: the sum does not depend on the numbering of the family.
* `DefectTQFT.relativeStateSum_eq_invariant`: with one object of each isomorphism class it is the
  invariant of Barrett and Westbury.
-/

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe u v u₁ w'

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w'} (S : J → {X : C // IsSimpleObject k X}) [Fintype J] {m : ℕ}
  {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}

section Dimension

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] [Fintype J] in
/-- The dimension of the colours in the image of an embedding is that of the family it picks. -/
theorem colourDim_map {I : Type*} [Fintype I] (e : I ↪ J) :
    colourDim k S (Finset.univ.map e) =
      PivotalCategoryB.categoryDim k fun i => (S (e i) : C) := by
  let f : I ≃ {j // j ∈ Finset.univ.map e} :=
    Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩)
      ⟨fun a b h => e.injective (congrArg Subtype.val h), fun j => by
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 j.2
        exact ⟨i, Subtype.ext hi⟩⟩
  unfold colourDim PivotalCategoryB.categoryDim
  rw [← finsum_comp_equiv f]
  exact finsum_congr fun i => rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] in
/-- The dimension of all the colours is that of the family. -/
theorem colourDim_univ :
    colourDim k S Finset.univ = PivotalCategoryB.categoryDim k fun j => (S j : C) := by
  simpa using colourDim_map S (Function.Embedding.refl J)

end Dimension

omit [Fintype J] in
/-- Without ends it is the closed state sum over the allowed labellings: the sum over them of the
simplicial invariant times the dimensions, times the inverse of the dimension of `J₁` for every vertex. -/
theorem relativeStateSum_closed_allowed (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (J₁ : Finset J) (A : K.OrdEdge → Finset J) (K₀ K₁ : PreAbstractSimplicialComplex (Fin 0))
    (A₀ : K₀.OrdEdge → Finset J) (A₁ : K₁.OrdEdge → Finset J) (ι₀ ι₁ : Fin 0 → Fin m)
    (c₀ : Colouring k S K₀ A₀) (c₁ : Colouring k S K₁ A₁) :
    relativeStateSum k S J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (colourDim k S J₁)⁻¹ ^ m * ∑ᶠ ℓ : ∀ e, {j // j ∈ A e},
        StateSum.simplicialInvariant (StateSum.categoryModel k C) K P (fun e => S (ℓ e).1) *
          ∏ᶠ e, StateSum.sphericalTrace k (S (ℓ e).1 : C) (𝟙 _) := by
  classical
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K.OrdTriangle
  unfold relativeStateSum
  rw [Fintype.card_fin, Fintype.card_fin, Nat.sub_zero]
  refine congrArg _ ?_
  rw [finsum_eq_sum_of_fintype, show (Finset.univ : Finset (Colouring k S K A)) =
    Finset.univ.sigma fun _ => Finset.univ from Finset.ext fun _ => by simp, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [StateSum.simplicialInvariant, dif_pos ⟨IsOrdered.isVertexOrder, hK, hP⟩,
    StateSum.Model.contraction, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [if_pos ⟨⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩,
    ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩⟩]
  congr 1
  refine finprod_congr fun e => ?_
  rw [if_neg fun ⟨e₀, _⟩ => e₀.1.1.elim0]

/-- Without ends it is the closed state sum: the sum over the labellings of the
simplicial invariant times the dimensions, times the inverse of the dimension of `J₁` for every vertex. -/
theorem relativeStateSum_closed (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (J₁ : Finset J)
    (A₀ A₁ : ((⊥ : PreAbstractSimplicialComplex (Fin 0))).OrdEdge → Finset J)
    (c₀ : Colouring k S (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₀)
    (c₁ : Colouring k S (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁) :
    relativeStateSum k S J₁ K (fun _ => Finset.univ) P (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₀
        Fin.elim0 (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁ Fin.elim0 c₁ c₀ =
      (colourDim k S J₁)⁻¹ ^ m * ∑ᶠ ℓ : K.OrdEdge → J,
        StateSum.simplicialInvariant (StateSum.categoryModel k C) K P (fun e => S (ℓ e)) *
          ∏ᶠ e, StateSum.sphericalTrace k (S (ℓ e) : C) (𝟙 _) := by
  rw [relativeStateSum_closed_allowed S hK hP, ← finsum_comp_equiv
    (Equiv.piCongrRight fun _ : K.OrdEdge => (Equiv.subtypeUnivEquiv Finset.mem_univ).symm)]
  rfl

/-- With one object of each isomorphism class it is the invariant of Barrett
and Westbury. -/
theorem relativeStateSum_eq_invariant (hS : Function.Injective S)
    (hJ : ∀ Y : C, IsSimpleObject k Y → ∃! a : {Y : C // IsSimpleObject k Y},
      a ∈ Set.range S ∧ Nonempty (Y ≅ (a : C)))
    (hK : K.IsSingularManifold) (hv : ∀ v, {v} ∈ K.faces) (hP : K.IsOrientation P)
    (A₀ A₁ : ((⊥ : PreAbstractSimplicialComplex (Fin 0))).OrdEdge → Finset J)
    (c₀ : Colouring k S (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₀)
    (c₁ : Colouring k S (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁) :
    relativeStateSum k S Finset.univ K (fun _ => Finset.univ) P
        (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₀ Fin.elim0
        (⊥ : PreAbstractSimplicialComplex (Fin 0)) A₁ Fin.elim0 c₁ c₀ =
      StateSum.invariant k (Set.range S) K P := by
  have hdim : colourDim k S Finset.univ = IsAdditiveSpherical.categoryDim k C := by
    rw [colourDim_univ, IsAdditiveSpherical.categoryDim_eq_of_existsUnique _ hJ,
      ← finsum_comp_equiv (Equiv.ofInjective S hS)]
    rfl
  rw [relativeStateSum_closed S hK hP, hdim, StateSum.invariant, if_pos ⟨hK, hP, hJ⟩]
  congr 1
  · rw [show K.vertices = Set.univ from Set.eq_univ_of_forall hv, Set.ncard_univ, Nat.card_fin]
  · rw [← finsum_comp_equiv (Equiv.piCongrRight fun _ : K.OrdEdge => Equiv.ofInjective S hS)]
    rfl

section Exchange

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀]
  [LinearOrder U₁] [Fintype U₁] {L : PreAbstractSimplicialComplex V}
  {K₀ : PreAbstractSimplicialComplex U₀} {K₁ : PreAbstractSimplicialComplex U₁}

omit [Fintype J] [Fintype U₀] in
open Classical in
/-- With the weights of the outgoing end every vertex and every edge has its whole weight. -/
theorem relativeStateSum_mul_outgoing (J₁ : Finset J) (A : L.OrdEdge → Finset J) (P : Set (Fin 4 → V))
    (A₀ : K₀.OrdEdge → Finset J) (ι₀ : U₀ → V) (A₁ : K₁.OrdEdge → Finset J) (ι₁ : U₁ → V)
    (f₁ : K₁.OrdEdge ↪ L.OrdEdge) (hf₁ : ∀ e, (f₁ e).1 = (ι₁ e.1.1, ι₁ e.1.2))
    (hU : Fintype.card U₁ ≤ Fintype.card V)
    (c₁ : Colouring k S K₁ A₁) (c₀ : Colouring k S K₀ A₀) :
    relativeStateSum k S J₁ L A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ *
        ((colourDim k S J₁)⁻¹ ^ Fintype.card U₁ * ∏ᶠ e, StateSum.sphericalTrace k (S (c₁.1 e).1 : C) (𝟙 _)) =
      (colourDim k S J₁)⁻¹ ^ Fintype.card V * ∑ c : Colouring k S L A,
        if Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁ then
          (∏ᶠ σ : L.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
            (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
            (fun e => S (c.1 e).1) c.2 σ) *
            ∏ᶠ e : L.OrdEdge, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
        else 0 := by
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite K₁.OrdEdge := Subtype.finite
  let := Fintype.ofFinite L.OrdEdge
  let := Fintype.ofFinite K₁.OrdEdge
  have ex : ∀ d : L.OrdEdge, (∃ e : K₁.OrdEdge, d.1 = (ι₁ e.1.1, ι₁ e.1.2)) ↔
      d ∈ Set.range f₁ := fun d =>
    ⟨fun ⟨e, he⟩ => ⟨e, Subtype.ext ((hf₁ e).trans he.symm)⟩, fun ⟨e, he⟩ => ⟨e, he ▸ hf₁ e⟩⟩
  conv_rhs => rw [← Nat.sub_add_cancel hU, pow_add, mul_assoc]
  unfold relativeStateSum
  rw [mul_assoc]
  simp only [ex, finprod_eq_prod_of_fintype, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  swap
  · simp
  rw [show ∏ e, StateSum.sphericalTrace k (S (c₁.1 e).1 : C) (𝟙 _) =
      ∏ e ∈ Finset.univ.map f₁, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _) by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun e _ => by rw [h.2.1 e (f₁ e) (hf₁ e)],
    show Finset.univ.map f₁ = Finset.univ.filter fun d => d ∈ Set.range f₁ by ext; simp,
    Finset.prod_filter,
    show ∏ e, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _) =
      (∏ e, if e ∈ Set.range f₁ then 1 else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)) *
        ∏ e, if e ∈ Set.range f₁ then StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _) else 1 by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun d _ => by split_ifs <;> simp]
  ring

omit [Fintype J] in
/-- The sum out of `K₁` into `K₀` is the transpose of that out of `K₀` into `K₁`, conjugated by
the weights of the vertices and edges of the two ends. -/
theorem relativeStateSum_exchange (J₁ : Finset J) (A : L.OrdEdge → Finset J) (P : Set (Fin 4 → V))
    (A₀ : K₀.OrdEdge → Finset J) (ι₀ : U₀ → V) (A₁ : K₁.OrdEdge → Finset J) (ι₁ : U₁ → V)
    (f₀ : K₀.OrdEdge ↪ L.OrdEdge) (hf₀ : ∀ e, (f₀ e).1 = (ι₀ e.1.1, ι₀ e.1.2))
    (f₁ : K₁.OrdEdge ↪ L.OrdEdge) (hf₁ : ∀ e, (f₁ e).1 = (ι₁ e.1.1, ι₁ e.1.2))
    (hU₀ : Fintype.card U₀ ≤ Fintype.card V) (hU₁ : Fintype.card U₁ ≤ Fintype.card V)
    (c₁ : Colouring k S K₁ A₁) (c₀ : Colouring k S K₀ A₀) :
    relativeStateSum k S J₁ L A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ *
        ((colourDim k S J₁)⁻¹ ^ Fintype.card U₁ * ∏ᶠ e, StateSum.sphericalTrace k (S (c₁.1 e).1 : C) (𝟙 _)) =
      relativeStateSum k S J₁ L A P K₁ A₁ ι₁ K₀ A₀ ι₀ c₀ c₁ *
        ((colourDim k S J₁)⁻¹ ^ Fintype.card U₀ * ∏ᶠ e, StateSum.sphericalTrace k (S (c₀.1 e).1 : C) (𝟙 _)) := by
  classical
  rw [relativeStateSum_mul_outgoing S J₁ A P A₀ ι₀ A₁ ι₁ f₁ hf₁ hU₁,
    relativeStateSum_mul_outgoing S J₁ A P A₁ ι₁ A₀ ι₀ f₀ hf₀ hU₀]
  exact congrArg _ (Finset.sum_congr rfl fun c _ => if_congr and_comm rfl rfl)

end Exchange

section Reindex

variable {J' : Type*} (S' : J' → {X : C // IsSimpleObject k X}) (ε : J ≃ J')

/-- The colourings by a family are those by the renumbered family. -/
def Colouring.reindex {V : Type} [LinearOrder V] [Fintype V] {K : PreAbstractSimplicialComplex V}
    {A : K.OrdEdge → Finset J} {A' : K.OrdEdge → Finset J'}
    (hA : ∀ e j, j ∈ A e ↔ ε j ∈ A' e) : Colouring k (fun j => S' (ε j)) K A ≃
      Colouring k S' K A' :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun e => ε.subtypeEquiv fun j => hA e j) fun _ =>
    Equiv.refl _

omit [Fintype J] in
theorem Colouring.restricts_reindex {V U : Type} [LinearOrder V] [Fintype V] [LinearOrder U]
    [Fintype U] {K : PreAbstractSimplicialComplex V} {A : K.OrdEdge → Finset J}
    {A' : K.OrdEdge → Finset J'} {K₀ : PreAbstractSimplicialComplex U}
    {A₀ : K₀.OrdEdge → Finset J} {A₀' : K₀.OrdEdge → Finset J'}
    (hA : ∀ e j, j ∈ A e ↔ ε j ∈ A' e) (hA₀ : ∀ e j, j ∈ A₀ e ↔ ε j ∈ A₀' e) (ι : U → V)
    (c : Colouring k (fun j => S' (ε j)) K A) (c₀ : Colouring k (fun j => S' (ε j)) K₀ A₀) :
    Restricts ι (Colouring.reindex S' ε hA c) (Colouring.reindex S' ε hA₀ c₀) ↔
      Restricts ι c c₀ :=
  and_congr (forall₃_congr fun _ _ _ => ε.injective.eq_iff) Iff.rfl

omit [Fintype J] in
/-- Renumbering the family renames the colourings and keeps the sum. -/
theorem relativeStateSum_reindex {V U₀ U₁ : Type} [LinearOrder V] [Fintype V]
    [LinearOrder U₀] [Fintype U₀] [LinearOrder U₁] [Fintype U₁]
    {K : PreAbstractSimplicialComplex V} {A : K.OrdEdge → Finset J} {A' : K.OrdEdge → Finset J'}
    {K₀ : PreAbstractSimplicialComplex U₀} {A₀ : K₀.OrdEdge → Finset J}
    {A₀' : K₀.OrdEdge → Finset J'} {K₁ : PreAbstractSimplicialComplex U₁}
    {A₁ : K₁.OrdEdge → Finset J} {A₁' : K₁.OrdEdge → Finset J'}
    (hA : ∀ e j, j ∈ A e ↔ ε j ∈ A' e) (hA₀ : ∀ e j, j ∈ A₀ e ↔ ε j ∈ A₀' e)
    (hA₁ : ∀ e j, j ∈ A₁ e ↔ ε j ∈ A₁' e) {N : Finset J} {N' : Finset J'}
    (hN : ∀ j, j ∈ N ↔ ε j ∈ N') (P : Set (Fin 4 → V)) (ι₀ : U₀ → V)
    (ι₁ : U₁ → V) (c₁ : Colouring k (fun j => S' (ε j)) K₁ A₁)
    (c₀ : Colouring k (fun j => S' (ε j)) K₀ A₀) :
    relativeStateSum k S' N' K A' P K₀ A₀' ι₀ K₁ A₁' ι₁ (Colouring.reindex S' ε hA₁ c₁)
        (Colouring.reindex S' ε hA₀ c₀) =
      relativeStateSum k (fun j => S' (ε j)) N K A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ := by
  classical
  have hdim : colourDim k S' N' = colourDim k (fun j => S' (ε j)) N := by
    unfold colourDim PivotalCategoryB.categoryDim
    rw [← finsum_comp_equiv (ε.subtypeEquiv hN)]
    rfl
  unfold relativeStateSum
  rw [hdim]
  refine congrArg _ ((Fintype.sum_equiv (Colouring.reindex S' ε hA) _ _ fun c => ?_).symm)
  rw [Colouring.restricts_reindex, Colouring.restricts_reindex]
  rfl

end Reindex

end DefectTQFT

end
