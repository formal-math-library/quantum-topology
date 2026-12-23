import Canon.AlgebraicTopology.HQFT.GradedStateSum.Sanity
import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.DefectTQFT.StateSum.VecGEnds

/-!
# Tests for the relative state sum

* A vertex outside the outgoing end weighs `D⁻¹`; one inside weighs `1`.
* `D` counts the colours of the neutral component alone, each with the square of its dimension:
  colours of dimension `d` give `|J₁| d²`, whatever the colours outside.
* An edge of the incoming end keeps the dimension of its object and one of the outgoing end does
  not; ends that disagree on a common edge give zero.
* It is the vector of the manifold with `D⁻¹` at every vertex and the dimension at every edge,
  times `D` to the number of the vertices of the outgoing end divided by the dimensions of its
  edges, whatever colours are allowed.
* Where the square roots exist it is the operator with half weights on both ends, conjugated by
  the weights of the colourings of the ends.
* Two tetrahedra glued along their boundaries give `1 / |G|` for graded vector spaces: gluing is
  the product of matrices, the common vertices weighing once.
* With one object of each isomorphism class of simples `D` is the dimension of the category.
* Without ends it is the closed state sum: the graded one over the trivial group, so that on the
  lens space `L(3, 1)` with a cocycle it is `-i / √3`, which is not real.
-/

noncomputable section

namespace DefectTQFT.RelativeStateSumSanity

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe u v u₁ w'

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w'} (S : J → {X : C // IsSimpleObject k X})

/-- No vertices. -/
abbrev none₀ : PreAbstractSimplicialComplex (Fin 0) :=
  ⊥

section Points

variable {m m₁ : ℕ} (J₁ : Finset J) (K : PreAbstractSimplicialComplex (Fin m))
  (K₁ : PreAbstractSimplicialComplex (Fin m₁)) [IsEmpty K.OrdEdge] [IsEmpty K.OrdTriangle]
  [IsEmpty K.OrdTetrahedron] [IsEmpty K₁.OrdEdge] [IsEmpty K₁.OrdTriangle]

/-- **Vertices.**  Points weigh `D⁻¹` each, except those of the outgoing end. -/
theorem relativeStateSum_points (A : K.OrdEdge → Finset J) (A₀ : (none₀).OrdEdge → Finset J)
    (A₁ : K₁.OrdEdge → Finset J) (P : Set (Fin 4 → Fin m)) (ι₀ : Fin 0 → Fin m)
    (ι₁ : Fin m₁ → Fin m) (c₁ : Colouring k S K₁ A₁) (c₀ : Colouring k S none₀ A₀) :
    relativeStateSum k S J₁ K A P none₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ = (colourDim k S J₁)⁻¹ ^ (m - m₁) := by
  classical
  unfold relativeStateSum
  have hone : Nonempty (Unique (Colouring k S K A)) :=
    ⟨⟨⟨⟨fun e => isEmptyElim e, fun t => isEmptyElim t⟩⟩, fun c =>
      Sigma.ext (funext fun e => isEmptyElim e)
        (Function.hfunext rfl fun t => isEmptyElim t)⟩⟩
  obtain ⟨_⟩ := hone
  rw [Fintype.sum_unique, if_pos ⟨⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩,
    ⟨fun e => isEmptyElim e, fun t => isEmptyElim t⟩⟩,
    finprod_eq_one_of_forall_eq_one fun σ => isEmptyElim σ, one_mul,
    finprod_eq_one_of_forall_eq_one fun e => isEmptyElim e, mul_one, Fintype.card_fin,
    Fintype.card_fin]

/-- **The dimension.**  If all colours have the dimension `d`, a point outside the outgoing end
weighs the inverse of `d ^ 2` times the number of colours of the neutral component. -/
theorem relativeStateSum_points_of_scalarDim (d : k)
    (hd : ∀ j, PivotalCategoryB.scalarDim k (S j : C) = d) (A : K.OrdEdge → Finset J)
    (A₀ : (none₀).OrdEdge → Finset J) (A₁ : K₁.OrdEdge → Finset J) (P : Set (Fin 4 → Fin m))
    (ι₀ : Fin 0 → Fin m) (ι₁ : Fin m₁ → Fin m) (c₁ : Colouring k S K₁ A₁)
    (c₀ : Colouring k S none₀ A₀) :
    relativeStateSum k S J₁ K A P none₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      ((J₁.card : k) * d ^ 2)⁻¹ ^ (m - m₁) := by
  rw [relativeStateSum_points, colourDim, PivotalCategoryB.categoryDim,
    finsum_eq_sum_of_fintype]
  simp [hd]

end Points

section Edge

/-- The complex of one edge. -/
abbrev edge₁ : PreAbstractSimplicialComplex (Fin 2) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

/-- The edge. -/
def theEdge : edge₁.OrdEdge :=
  ⟨(0, 1), by decide, Finset.insert_nonempty _ _⟩

instance : Unique edge₁.OrdEdge where
  default := theEdge
  uniq e := by
    obtain ⟨⟨a, b⟩, hlt, h⟩ := e
    refine Subtype.ext ?_
    have h2 : a < b := hlt
    obtain ⟨ha, hb⟩ : a = 0 ∧ b = 1 := by omega
    subst ha hb
    rfl

instance : IsEmpty edge₁.OrdTriangle :=
  ⟨fun t => by
    have h1 : t.1.1 < t.1.2.1 := t.2.1
    have h2 : t.1.2.1 < t.1.2.2 := t.2.2.1
    omega⟩

instance : IsEmpty edge₁.OrdTetrahedron :=
  ⟨fun σ => by
    have h1 : σ.1.1 < σ.1.2.1 := σ.2.1
    have h2 : σ.1.2.1 < σ.1.2.2.1 := σ.2.2.1
    omega⟩

variable [Fintype J] (J₁ : Finset J) (P : Set (Fin 4 → Fin 2))

/-- The colouring of the edge by `j`. -/
def colourEdge (j : J) : Colouring k S edge₁ fun _ => (Finset.univ : Finset J) :=
  ⟨fun _ => ⟨j, Finset.mem_univ j⟩, fun t => isEmptyElim t⟩

theorem eq_colourEdge (c : Colouring k S edge₁ fun _ => (Finset.univ : Finset J)) :
    c = colourEdge S (c.1 theEdge).1 :=
  Sigma.ext (funext fun e => by rw [Subsingleton.elim e theEdge]; rfl)
    (Function.hfunext rfl fun t => isEmptyElim t)

theorem colourEdge_injective :
    Function.Injective (colourEdge S (J := J) (k := k) (C := C)) := fun a b h => by
  simpa [colourEdge] using congrArg (fun c => (c.1 theEdge).1) h

/-- **The incoming end.**  An edge of the incoming end keeps the dimension of its object, and its
two vertices weigh `D⁻¹` each. -/
theorem relativeStateSum_incomingEdge (A₁ : (none₀).OrdEdge → Finset J) (j : J)
    (c₁ : Colouring k S none₀ A₁) :
    relativeStateSum k S J₁ edge₁ (fun _ => Finset.univ) P edge₁ (fun _ => Finset.univ) id none₀
        A₁ Fin.elim0 c₁ (colourEdge S j) =
      (colourDim k S J₁)⁻¹ ^ 2 * StateSum.sphericalTrace k (S j : C) (𝟙 _) := by
  classical
  unfold relativeStateSum
  rw [Finset.sum_eq_single (colourEdge S j)]
  · rw [if_pos ⟨⟨fun e e' _ => by rw [Subsingleton.elim e' e], fun t => isEmptyElim t⟩,
      ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩⟩,
      finprod_eq_one_of_forall_eq_one fun σ => isEmptyElim σ, one_mul, finprod_unique,
      if_neg fun ⟨e, _⟩ => e.1.1.elim0]
    rfl
  · intro c _ hc
    refine if_neg fun h => hc ?_
    rw [eq_colourEdge S c]
    exact congrArg _ (h.1.1 theEdge theEdge rfl)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The outgoing end.**  An edge of the outgoing end and its vertices weigh nothing. -/
theorem relativeStateSum_outgoingEdge (A₀ : (none₀).OrdEdge → Finset J) (j : J)
    (c₀ : Colouring k S none₀ A₀) :
    relativeStateSum k S J₁ edge₁ (fun _ => Finset.univ) P none₀ A₀ Fin.elim0 edge₁
        (fun _ => Finset.univ) id (colourEdge S j) c₀ = 1 := by
  classical
  unfold relativeStateSum
  rw [Finset.sum_eq_single (colourEdge S j)]
  · rw [if_pos ⟨⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩,
      ⟨fun e e' _ => by rw [Subsingleton.elim e' e], fun t => isEmptyElim t⟩⟩,
      finprod_eq_one_of_forall_eq_one fun σ => isEmptyElim σ, one_mul, finprod_unique,
      if_pos ⟨theEdge, rfl⟩]
    simp
  · intro c _ hc
    refine if_neg fun h => hc ?_
    rw [eq_colourEdge S c]
    exact congrArg _ (h.2.1 theEdge theEdge rfl)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Different colours.**  An edge common to the two ends must have one colour. -/
theorem relativeStateSum_eq_zero {i j : J} (hij : i ≠ j) :
    relativeStateSum k S J₁ edge₁ (fun _ => Finset.univ) P edge₁ (fun _ => Finset.univ) id edge₁
        (fun _ => Finset.univ) id (colourEdge S j) (colourEdge S i) = 0 := by
  classical
  unfold relativeStateSum
  rw [Finset.sum_eq_zero fun c _ => if_neg fun h => hij ?_, mul_zero]
  exact (h.1.1 theEdge theEdge rfl).symm.trans (h.2.1 theEdge theEdge rfl)

end Edge

/-- **The global dimension.**  With one object of each isomorphism class of simple objects as
colours, the weight of a vertex is the inverse of the dimension of the category. -/
theorem colourDim_eq_categoryDim [Fintype J] (hS : Function.Injective S)
    (hJ : ∀ Y : C, IsSimpleObject k Y → ∃! a : {Y : C // IsSimpleObject k Y},
      a ∈ Set.range S ∧ Nonempty (Y ≅ (a : C))) :
    colourDim k S Finset.univ = IsAdditiveSpherical.categoryDim k C := by
  rw [colourDim_univ, IsAdditiveSpherical.categoryDim_eq_of_existsUnique _ hJ,
    ← finsum_comp_equiv (Equiv.ofInjective S hS)]
  rfl

section Vector

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [LinearOrder U₁]
  [Fintype U₁] {K : PreAbstractSimplicialComplex V}
  {K₀ : PreAbstractSimplicialComplex U₀} {K₁ : PreAbstractSimplicialComplex U₁}

open Classical in
/-- **The vector and the linear map.**  If `D` and the dimensions are not zero and the outgoing
end is embedded, an entry is `D ^ |U₁| / ∏ d` over that end times the entry of the vector of the
manifold: `D⁻¹` at every vertex, the dimension at every edge, the sum over the allowed colourings
extending the colourings of both ends. -/
theorem relativeStateSum_eq_vector (J₁ : Finset J) (hD : colourDim k S J₁ ≠ 0)
    (hd : ∀ j, StateSum.sphericalTrace k (S j : C) (𝟙 _) ≠ 0)
    (A : K.OrdEdge → Finset J) (P : Set (Fin 4 → V))
    (A₀ : K₀.OrdEdge → Finset J) (ι₀ : U₀ → V) (A₁ : K₁.OrdEdge → Finset J) (ι₁ : U₁ → V)
    (hι₁ : Function.Injective ι₁) (f₁ : K₁.OrdEdge ↪ K.OrdEdge)
    (hf₁ : ∀ e, (f₁ e).1 = (ι₁ e.1.1, ι₁ e.1.2))
    (c₁ : Colouring k S K₁ A₁) (c₀ : Colouring k S K₀ A₀) :
    relativeStateSum k S J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      colourDim k S J₁ ^ Fintype.card U₁ / (∏ᶠ e, StateSum.sphericalTrace k (S (c₁.1 e).1 : C) (𝟙 _)) *
        ((colourDim k S J₁)⁻¹ ^ Fintype.card V * ∑ c : Colouring k S K A,
          if Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁ then
            (∏ᶠ σ : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
              (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
              (fun e => S (c.1 e).1) c.2 σ) *
              ∏ᶠ e : K.OrdEdge, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
          else 0) := by
  have : Finite K₁.OrdEdge := Subtype.finite
  let := Fintype.ofFinite K₁.OrdEdge
  have hne : ∏ᶠ e, StateSum.sphericalTrace k (S (c₁.1 e).1 : C) (𝟙 _) ≠ 0 := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.2 fun e _ => hd _
  rw [← DefectTQFT.relativeStateSum_mul_outgoing S J₁ A P A₀ ι₀ A₁ ι₁ f₁ hf₁
    (Fintype.card_le_of_injective _ hι₁) c₁ c₀, inv_pow]
  field_simp

end Vector

section HalfWeights

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀]
  [LinearOrder U₁] [Fintype U₁] {K : PreAbstractSimplicialComplex V}
  {K₀ : PreAbstractSimplicialComplex U₀} {K₁ : PreAbstractSimplicialComplex U₁}

open Classical in
/-- The operator with the weight `r` on a vertex of either end and `r²` inside, and with `δ j` on
an edge of either end coloured `j` and the dimension inside. -/
def halfWeightSum (r : k) (δ : J → k) (A : K.OrdEdge → Finset J) (P : Set (Fin 4 → V))
    (A₀ : K₀.OrdEdge → Finset J) (ι₀ : U₀ → V) (A₁ : K₁.OrdEdge → Finset J) (ι₁ : U₁ → V)
    (c₁ : Colouring k S K₁ A₁) (c₀ : Colouring k S K₀ A₀) : k :=
  r ^ (2 * Fintype.card V - Fintype.card U₀ - Fintype.card U₁) *
    ∑ c : Colouring k S K A,
      if Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁ then
        (∏ᶠ σ : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
          (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
          (fun e => S (c.1 e).1) c.2 σ) *
          ∏ᶠ e : K.OrdEdge, if (∃ e₀ : K₀.OrdEdge, e.1 = (ι₀ e₀.1.1, ι₀ e₀.1.2)) ∨
              ∃ e₁ : K₁.OrdEdge, e.1 = (ι₁ e₁.1.1, ι₁ e₁.1.2) then δ (c.1 e).1
            else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
      else 0

/-- **Half weights at both ends.**  If `r² = D⁻¹` and `(δ j)²` is the dimension of `S j`, the
state sum is the operator with half weights on both ends conjugated by the diagonal matrices of
the half weights of the colourings of the ends. -/
theorem relativeStateSum_mul_halfWeight (J₁ : Finset J) (r : k)
    (hr : r ^ 2 = (colourDim k S J₁)⁻¹) (δ : J → k)
    (hδ : ∀ j, δ j * δ j = StateSum.sphericalTrace k (S j : C) (𝟙 _))
    (A : K.OrdEdge → Finset J) (P : Set (Fin 4 → V)) (A₀ : K₀.OrdEdge → Finset J) (ι₀ : U₀ → V)
    (A₁ : K₁.OrdEdge → Finset J) (ι₁ : U₁ → V) (f₀ : K₀.OrdEdge ↪ K.OrdEdge)
    (hf₀ : ∀ e, (f₀ e).1 = (ι₀ e.1.1, ι₀ e.1.2)) (f₁ : K₁.OrdEdge ↪ K.OrdEdge)
    (hf₁ : ∀ e, (f₁ e).1 = (ι₁ e.1.1, ι₁ e.1.2)) (hf : ∀ a b, f₀ a ≠ f₁ b)
    (hV : Fintype.card U₀ + Fintype.card U₁ ≤ Fintype.card V)
    (c₁ : Colouring k S K₁ A₁) (c₀ : Colouring k S K₀ A₀) :
    relativeStateSum k S J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ *
        (r ^ Fintype.card U₁ * ∏ᶠ e, δ (c₁.1 e).1) =
      halfWeightSum S r δ A P A₀ ι₀ A₁ ι₁ c₁ c₀ *
        (r ^ Fintype.card U₀ * ∏ᶠ e, δ (c₀.1 e).1) := by
  classical
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K₀.OrdEdge := Subtype.finite
  have : Finite K₁.OrdEdge := Subtype.finite
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K₀.OrdEdge
  let := Fintype.ofFinite K₁.OrdEdge
  have ex : ∀ {U : Type} [LinearOrder U] {L : PreAbstractSimplicialComplex U}
      (ι : U → V) (f : L.OrdEdge ↪ K.OrdEdge), (∀ e, (f e).1 = (ι e.1.1, ι e.1.2)) →
      ∀ d : K.OrdEdge, (∃ e : L.OrdEdge, d.1 = (ι e.1.1, ι e.1.2)) ↔ d ∈ Set.range f :=
    fun ι f h d => ⟨fun ⟨e, he⟩ => ⟨e, Subtype.ext ((h e).trans he.symm)⟩,
      fun ⟨e, he⟩ => ⟨e, he ▸ h e⟩⟩
  unfold relativeStateSum halfWeightSum
  simp only [ex ι₀ f₀ hf₀, ex ι₁ f₁ hf₁, finprod_eq_prod_of_fintype, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  swap
  · simp
  obtain ⟨h₀, h₁⟩ := h
  have hend : ∀ {U : Type} [LinearOrder U] {L : PreAbstractSimplicialComplex U}
      [Fintype L.OrdEdge] (f : L.OrdEdge ↪ K.OrdEdge) (c' : L.OrdEdge → J),
      (∀ e, (c.1 (f e)).1 = c' e) →
      ∏ e, δ (c' e) = ∏ d : K.OrdEdge, if d ∈ Set.range f then δ (c.1 d).1 else 1 := by
    intro U _ L _ f c' hc'
    rw [← Finset.prod_filter, show Finset.univ.filter (fun d => d ∈ Set.range f) =
      Finset.univ.map f by ext; simp, Finset.prod_map]
    exact Finset.prod_congr rfl fun e _ => by rw [hc']
  rw [hend f₀ (fun e => (c₀.1 e).1) fun e => h₀.1 e (f₀ e) (hf₀ e),
    hend f₁ (fun e => (c₁.1 e).1) fun e => h₁.1 e (f₁ e) (hf₁ e), ← hr, ← pow_mul]
  generalize (∏ᶠ σ : K.OrdTetrahedron, _ : k) = W
  calc _ = W * (r ^ (2 * (Fintype.card V - Fintype.card U₁) + Fintype.card U₁) *
          ((∏ d, if d ∈ Set.range f₁ then (1 : k) else
            StateSum.sphericalTrace k (S (c.1 d).1 : C) (𝟙 _)) *
          ∏ d, if d ∈ Set.range f₁ then δ (c.1 d).1 else 1)) := by rw [pow_add]; ring
    _ = W * (r ^ (2 * Fintype.card V - Fintype.card U₀ - Fintype.card U₁ + Fintype.card U₀) *
          ((∏ d, if d ∈ Set.range f₀ ∨ d ∈ Set.range f₁ then δ (c.1 d).1 else
            StateSum.sphericalTrace k (S (c.1 d).1 : C) (𝟙 _)) *
          ∏ d, if d ∈ Set.range f₀ then δ (c.1 d).1 else 1)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        congr 2
        · congr 1
          omega
        · refine Finset.prod_congr rfl fun d _ => ?_
          by_cases hd₀ : d ∈ Set.range f₀
          · have hd₁ : d ∉ Set.range f₁ := fun ⟨b, hb⟩ => by
              obtain ⟨a, ha⟩ := hd₀
              exact hf a b (ha.trans hb.symm)
            simp [hd₀, hd₁, hδ]
          · by_cases hd₁ : d ∈ Set.range f₁ <;> simp [hd₀, hd₁]
    _ = _ := by rw [pow_add]; ring

end HalfWeights

section Closed

variable [Fintype J] {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}

/-- **No ends.**  Without ends it is the closed state sum: the sum over the labellings of the
simplicial invariant times the dimensions, times `D⁻¹` for every vertex. -/
theorem relativeStateSum_closed (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (J₁ : Finset J)
    (A₀ A₁ : (none₀).OrdEdge → Finset J) (c₀ : Colouring k S none₀ A₀)
    (c₁ : Colouring k S none₀ A₁) :
    relativeStateSum k S J₁ K (fun _ => Finset.univ) P none₀ A₀ Fin.elim0 none₀ A₁ Fin.elim0
        c₁ c₀ =
      (colourDim k S J₁)⁻¹ ^ m * ∑ᶠ ℓ : K.OrdEdge → J,
        StateSum.simplicialInvariant (StateSum.categoryModel k C) K P (fun e => S (ℓ e)) *
          ∏ᶠ e, StateSum.sphericalTrace k (S (ℓ e) : C) (𝟙 _) :=
  DefectTQFT.relativeStateSum_closed S hK hP J₁ A₀ A₁ c₀ c₁

/-- **The invariant.**  With one object of each isomorphism class it is the invariant of Barrett
and Westbury. -/
theorem relativeStateSum_eq_invariant (hS : Function.Injective S)
    (hJ : ∀ Y : C, IsSimpleObject k Y → ∃! a : {Y : C // IsSimpleObject k Y},
      a ∈ Set.range S ∧ Nonempty (Y ≅ (a : C)))
    (hK : K.IsSingularManifold) (hv : ∀ v, {v} ∈ K.faces) (hP : K.IsOrientation P)
    (A₀ A₁ : (none₀).OrdEdge → Finset J) (c₀ : Colouring k S none₀ A₀)
    (c₁ : Colouring k S none₀ A₁) :
    relativeStateSum k S Finset.univ K (fun _ => Finset.univ) P none₀
        A₀ Fin.elim0 none₀ A₁ Fin.elim0 c₁ c₀ = StateSum.invariant k (Set.range S) K P :=
  DefectTQFT.relativeStateSum_eq_invariant S hS hJ hK hv hP A₀ A₁ c₀ c₁

end Closed

open groupCohomology in
/-- **The orientation.**  On the lens space `L(3, 1)`, with the graded vector spaces of a cocycle
and the signs opposite to the orientation, the value is `-i / √3`. -/
theorem relativeStateSum_lens
    (A₀ A₁ : (none₀).OrdEdge → Finset (Multiplicative (ZMod 3)))
    (c₀ : Colouring ℂ (fun g => (⟨VecG.single ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
        LensThreeOne.isMulCocycle₃_cocycle) g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ _ // IsSimpleObject ℂ Y})) none₀ A₀)
    (c₁ : Colouring ℂ (fun g => (⟨VecG.single ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
        LensThreeOne.isMulCocycle₃_cocycle) g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ _ // IsSimpleObject ℂ Y})) none₀ A₁) :
    relativeStateSum ℂ _ Finset.univ
        LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        LensThreeOne.orientation.negSigns.positiveOrderings none₀ A₀ Fin.elim0 none₀ A₁
        Fin.elim0 c₁ c₀ = -Complex.I / (Real.sqrt 3 : ℝ) := by
  have hinj : Function.Injective (fun g : Multiplicative (ZMod 3) =>
      (⟨VecG.single ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
        LensThreeOne.isMulCocycle₃_cocycle) g, VecG.isSimpleObject_single g⟩ :
        {Y : VecG ℂ _ // IsSimpleObject ℂ Y})) := fun g g' h =>
    VecG.single_iso_iff.1 ⟨eqToIso (congrArg Subtype.val h)⟩
  rw [relativeStateSum_eq_invariant _ hinj (fun Y hY => ?_) LensThreeOne.isSingularManifold
      LensThreeOne.triangulation.singleton_mem
      (LensThreeOne.orientation.negSigns.isOrientation_positiveOrderings
        LensThreeOne.isSingularManifold),
    StateSum.InvariantSanity.invariant_vecG_eq_dijkgraafWitten LensThreeOne.cocycle
      LensThreeOne.isMulCocycle₃_cocycle LensThreeOne.isSingularManifold,
    TriangulationB.dijkgraafWitten_negSigns, LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt,
    map_div₀, Complex.conj_I, Complex.conj_ofReal]
  obtain ⟨g, hg, hu⟩ := VecG.existsUnique_iso_single hY
  refine ⟨⟨_, VecG.isSimpleObject_single g⟩, ⟨⟨g, rfl⟩, hg⟩, ?_⟩
  rintro _ ⟨⟨g', rfl⟩, hg'⟩
  rw [hu g' hg']

section Gluing

open Lines

/-- The tetrahedron with all its faces. -/
abbrev tetrahedron₁ : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

/-- The boundary of the tetrahedron. -/
abbrev tetrahedronBoundary : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s.card ≤ 3}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hle ht =>
    ⟨ht, (Finset.card_le_card hle).trans hs.2⟩⟩

variable {k : Type w'} [Field k] {G : Type v} [Group G] [Finite G] {n : ℕ} (f : Fin n ≃ G)

omit [Finite G] in
theorem isConeVertex_tetrahedronBoundary : IsConeVertex tetrahedronBoundary (0 : Fin 4) :=
  fun _ he => ⟨Fin.pos_iff_ne_zero.2 he, Finset.insert_nonempty _ _,
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)⟩

omit [Finite G] in
/-- For the lines of graded vector spaces a set of colours has its number as dimension. -/
theorem colourDim_family (J₁ : Finset (Fin n)) :
    colourDim k (family k f) J₁ = (J₁.card : k) := by
  rw [colourDim, PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  simp [VecG.scalarDim_eq]

/-- The flat colourings of the boundary of the tetrahedron are three degrees. -/
theorem card_colouring_tetrahedronBoundary :
    Fintype.card (Colouring k (family k f) tetrahedronBoundary fun _ => Finset.univ) = n ^ 3 := by
  classical
  let φ : (Fin 3 → Fin n) → Colouring k (family k f) tetrahedronBoundary fun _ => Finset.univ :=
    fun h => gauge f (Fin.cases 1 fun i => f (h i)) (trivialColouring f)
  have hφ : Function.Bijective φ := by
    refine ⟨fun h h' e => funext fun i => f.injective ?_, fun c => ?_⟩
    · have d : ∃ d : tetrahedronBoundary.OrdEdge, d.1 = (0, i.succ) :=
        ⟨⟨(0, i.succ), Fin.succ_pos i, Finset.insert_nonempty _ _,
          Finset.card_le_two.trans (by decide)⟩, rfl⟩
      obtain ⟨d, hd⟩ := d
      have := congrArg (fun c : Colouring k (family k f) tetrahedronBoundary fun _ => Finset.univ =>
        deg f c d) e
      simp only [φ] at this
      rw [deg_gauge, deg_gauge, show deg f (trivialColouring (k := k) f) _ = 1 from
        f.apply_symm_apply 1] at this
      simpa [hd] using this
    · obtain ⟨g, rfl⟩ := exists_gauge_eq f isConeVertex_tetrahedronBoundary c
      refine ⟨fun i => f.symm (g i.succ * (g 0)⁻¹), colouring_ext f fun e => ?_⟩
      have hg : ∀ v : Fin 4, (Fin.cases 1 (fun i => f (f.symm (g i.succ * (g 0)⁻¹))) v : G) =
          g v * (g 0)⁻¹ := fun v => by
        refine Fin.cases ?_ (fun i => ?_) v
        · simp
        · simp
      simp only [φ, deg_gauge, hg]
      rw [show deg f (trivialColouring (k := k) f) e = 1 from f.apply_symm_apply 1]
      simp [mul_assoc]
  rw [← Fintype.card_of_bijective hφ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Gluing, and the weights of the ends.**  For the lines of graded vector spaces the
tetrahedron into its boundary times the opposite one out of it, summed over the colourings of
the sphere between them, is `|J₁|⁻⁴ |G| ^ 3`: the four vertices of the common sphere weigh once
and the three free degrees are summed. -/
theorem sum_relativeStateSum_tetrahedron (J₁ : Finset (Fin n)) (P : Set (Fin 4 → Fin 4)) :
    ∑ c, relativeStateSum k (family k f) J₁ tetrahedron₁ (fun _ => Finset.univ) P none₀
        (fun _ => Finset.univ) Fin.elim0 tetrahedronBoundary (fun _ => Finset.univ) id c
          (trivialColouring f) *
      relativeStateSum k (family k f) J₁ tetrahedron₁ (fun _ => Finset.univ) Pᶜ tetrahedronBoundary
        (fun _ => Finset.univ) id none₀ (fun _ => Finset.univ) Fin.elim0 (trivialColouring f) c =
      (colourDim k (family k f) J₁)⁻¹ ^ 4 * (n : k) ^ 3 := by
  classical
  have : Finite tetrahedron₁.OrdTetrahedron := Subtype.finite
  have : Finite tetrahedron₁.OrdTriangle := Subtype.finite
  have : Finite tetrahedronBoundary.OrdTriangle := Subtype.finite
  have := Fintype.ofFinite tetrahedron₁.OrdTetrahedron
  have := Fintype.ofFinite tetrahedron₁.OrdTriangle
  have := Fintype.ofFinite tetrahedronBoundary.OrdTriangle
  have : IsEmpty (none₀).OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  have := Fintype.ofFinite (none₀).OrdTriangle
  have h₀ : IsEnd (Fin.elim0 : Fin 0 → Fin 4) tetrahedron₁ none₀ :=
    ⟨fun a => a.elim0, fun a => a.elim0, fun s hs => absurd hs (Set.notMem_empty s)⟩
  have h₁ : IsEnd (id : Fin 4 → Fin 4) tetrahedron₁ tetrahedronBoundary :=
    ⟨Function.injective_id, fun _ _ h _ => h, fun s hs => Finset.Nonempty.image hs.1 id⟩
  have hcover : ∀ t : tetrahedron₁.OrdTriangle, ∃ t₁, t = h₁.triangle t₁ := fun t =>
    ⟨⟨t.1, t.2.1, t.2.2.1, t.2.2.2,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)⟩, rfl⟩
  let lift : (Colouring k (family k f) tetrahedronBoundary fun _ => Finset.univ) →
      Colouring k (family k f) tetrahedron₁ fun _ => Finset.univ := fun c =>
    ⟨fun e => c.1 ⟨e.1, e.2.1, e.2.2, Finset.card_le_two.trans (by decide)⟩,
      fun t => c.2 ⟨t.1, t.2.1, t.2.2.1, t.2.2.2,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)⟩⟩
  have huniq : ∀ (c' : Colouring k (family k f) tetrahedron₁ fun _ => Finset.univ) c,
      Restricts id c' c → c' = lift c := fun c' c h => colouring_ext f fun e =>
    (restricts_iff f id c' c).1 h ⟨e.1, e.2.1, e.2.2, Finset.card_le_two.trans (by decide)⟩ e rfl
  have hlift : ∀ c, Restricts id (lift c) c := fun c => (restricts_iff f id (lift c) c).2
    fun e d h => congrArg (fun e => f (c.1 e).1) (Subtype.ext h)
  have hvac : ∀ c : Colouring k (family k f) tetrahedron₁ fun _ => Finset.univ,
      Restricts (Fin.elim0 : Fin 0 → Fin 4) c
        (trivialColouring f : Colouring k (family k f) none₀ fun _ => Finset.univ) :=
    fun c => ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩
  have hext₁ : ∀ c, extensions (K := tetrahedron₁) (k := k) f Fin.elim0 id c
      (trivialColouring f : Colouring k (family k f) none₀ fun _ => Finset.univ) = 1 := fun c =>
    Finset.card_eq_one.2 ⟨lift c, Finset.ext fun c' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq c' c h.2, fun h => h ▸ ⟨hvac _, hlift c⟩⟩⟩
  have hext₀ : ∀ c, extensions (K := tetrahedron₁) (k := k) f id Fin.elim0
      (trivialColouring f : Colouring k (family k f) none₀ fun _ => Finset.univ) c = 1 := fun c =>
    Finset.card_eq_one.2 ⟨lift c, Finset.ext fun c' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq c' c h.1, fun h => h ▸ ⟨hlift c, hvac _⟩⟩⟩
  have hexp : ∀ t, coefficient (K := tetrahedron₁) Pᶜ t = -coefficient P t := fun t => by
    rw [coefficient, coefficient, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1.toFun ∈ P <;> split_ifs <;> simp [exponent, hp]
  have hw : ∀ c : Colouring k (family k f) tetrahedronBoundary fun _ => Finset.univ,
      endWeight f h₁ P c * endWeight f h₁ Pᶜ c = 1 := fun c => by
    simp only [endWeight, hexp, zpow_neg, Finset.prod_inv_distrib, mul_inv_cancel]
  have hw₀ : ∀ (Q : Set (Fin 4 → Fin 4)), endWeight f h₀ Q
      (trivialColouring f : Colouring k (family k f) none₀ fun _ => Finset.univ) = 1 := fun Q => by
    simp [endWeight]
  have hterm : ∀ c, relativeStateSum k (family k f) J₁ tetrahedron₁ (fun _ => Finset.univ) P none₀
        (fun _ => Finset.univ) Fin.elim0 tetrahedronBoundary (fun _ => Finset.univ) id c
          (trivialColouring f) *
      relativeStateSum k (family k f) J₁ tetrahedron₁ (fun _ => Finset.univ) Pᶜ tetrahedronBoundary
        (fun _ => Finset.univ) id none₀ (fun _ => Finset.univ) Fin.elim0 (trivialColouring f) c =
      (colourDim k (family k f) J₁)⁻¹ ^ 4 := fun c => by
    rw [relativeStateSum_apply f J₁ P h₀ h₁ (fun a => a.elim0)
        (fun t _ h => let ⟨t₁, ht⟩ := hcover t; absurd ht (h t₁)),
      relativeStateSum_apply f J₁ Pᶜ h₁ h₀ (fun _ b => b.elim0)
        (fun t h _ => let ⟨t₁, ht⟩ := hcover t; absurd ht (h t₁)), hext₀, hext₁, hw₀, hw₀]
    simp only [Fintype.card_fin, Nat.cast_one, Units.val_one, mul_one, Nat.sub_self, pow_zero,
      one_mul, Nat.sub_zero]
    rw [mul_left_comm, ← Units.val_mul, hw, Units.val_one, mul_one]
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, card_colouring_tetrahedronBoundary, Nat.cast_pow, mul_comm]

/-- **The 3-sphere.**  Two tetrahedra glued along their boundaries give `1 / |G|`. -/
theorem sum_relativeStateSum_tetrahedron_eq_inv [CharZero k] (P : Set (Fin 4 → Fin 4)) :
    ∑ c, relativeStateSum k (family k f) Finset.univ tetrahedron₁ (fun _ => Finset.univ) P none₀
        (fun _ => Finset.univ) Fin.elim0 tetrahedronBoundary (fun _ => Finset.univ) id c
          (trivialColouring f) *
      relativeStateSum k (family k f) Finset.univ tetrahedron₁ (fun _ => Finset.univ) Pᶜ
        tetrahedronBoundary (fun _ => Finset.univ) id none₀ (fun _ => Finset.univ) Fin.elim0
        (trivialColouring f) c =
      (n : k)⁻¹ := by
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.2 fun h => by subst h; exact (f.symm 1).elim0
  rw [sum_relativeStateSum_tetrahedron, colourDim_family, Finset.card_univ, Fintype.card_fin]
  field_simp

end Gluing

end DefectTQFT.RelativeStateSumSanity

end
