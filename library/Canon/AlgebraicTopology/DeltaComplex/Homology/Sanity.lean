import Canon.AlgebraicTopology.DeltaComplex.Homology

universe u

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.SemiSimplicialObject

/-- The vertex `k` of `Δ[1]`: the map `{0} → {0, 1}` with value `k`. -/
def vtx (k : Fin 2) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ ↦ k)
    fun a b h ↦ absurd h (by have hb : (b : ℕ) < 1 := b.2; rw [Fin.lt_def]; omega))

/-- The edge `[a, b]` (`a < b`) of `Δ[2]`: the map `{0, 1} → {0, 1, 2}`, `0 ↦ a`, `1 ↦ b`. -/
def edge (a b : Fin 3) (h : a < b) : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono ![a, b]
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; simpa using h))

/-- The circle as a Δ-complex: one vertex and one edge, both ends of the edge at the vertex. -/
def circle : SemiSimplicialObject Type where
  obj n := PLift (n.unop.len ≤ 1)
  map {n m} f := TypeCat.ofHom fun h ↦ ⟨le_trans (by
    have hf := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f.unop).injective
    simp only [Fintype.card_fin] at hf
    omega) h.down⟩

/-- The empty semi-simplicial set. -/
abbrev emptySSet : SemiSimplicialObject Type := (Functor.const _).obj PEmpty

private lemma vertex_zero_pos : ∀ i : Fin (0 + 1), 0 < (stdSimplex.vertex (S := ℝ) 0) i := by
  rintro ⟨_ | k, hk⟩
  · simp
  · omega

/-- In the realization of `Δ[1]`, the vertex `v₀` is glued to the initial point `e₀` of the edge
(the face opposite vertex `1`), not to its final point.
Catalogue: ht-con-complex-as-a-quotient-of-disjoint-simplices-combinatorial-de. -/
theorem realization_deltaOne_vertex_zero :
    (Quot.mk _ ⟨⟨0, vtx 0⟩, stdSimplex.vertex 0⟩ : realization (yoneda.obj ⦋1⦌ₛ)) =
      Quot.mk _ ⟨⟨1, 𝟙 ⦋1⦌ₛ⟩, stdSimplex.vertex 0⟩ := by
  have hv : δ (yoneda.obj ⦋1⦌ₛ) 1 (𝟙 ⦋1⦌ₛ) = vtx 0 :=
    SemiSimplexCategory.hom_ext (by ext k; fin_cases k; rfl)
  refine Quot.sound ⟨0, 𝟙 _, 1, stdSimplex.vertex 0, ?_, ?_⟩
  · rw [hv]
  · simp

/-- In the realization of `Δ[1]` the vertex `v₀` is not the final point `e₁` of the edge: the
quotient does not collapse the two ends of an edge with distinct vertices.
Catalogue: ht-con-complex-as-a-quotient-of-disjoint-simplices-combinatorial-de. -/
theorem realization_deltaOne_vertex_ne :
    (Quot.mk _ ⟨⟨0, vtx 0⟩, stdSimplex.vertex 0⟩ : realization (yoneda.obj ⦋1⦌ₛ)) ≠
      Quot.mk _ ⟨⟨1, 𝟙 ⦋1⦌ₛ⟩, stdSimplex.vertex 1⟩ := by
  intro h
  have key := congrArg (Quot.lift
    (fun p : (Σ q : Σ n : ℕ, (yoneda.obj ⦋1⦌ₛ).obj (op ⦋n⦌ₛ), stdSimplex ℝ (Fin (q.1 + 1))) ↦
      stdSimplex.map (SemiSimplexCategory.homEquiv p.1.2) p.2) ?_) h
  · have := congrArg (fun x : stdSimplex ℝ (Fin 2) ↦ (x : Fin 2 → ℝ) 0) key
    simp [vtx] at this
    change (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 at this
    simp at this
  · rintro _ _ ⟨n, α, i, t, rfl, rfl⟩
    rw [stdSimplex.map_comp_apply]
    rfl

/-- The realization of the empty semi-simplicial set is empty.
Catalogue: ht-con-complex-as-a-quotient-of-disjoint-simplices-combinatorial-de. -/
theorem isEmpty_realization_empty : IsEmpty (realization emptySSet) :=
  ⟨fun x ↦ Quot.inductionOn x fun p ↦ (p.1.2 : PEmpty).elim⟩

/-- The characteristic map `Δ¹ → |Δ[1]|`, `t ↦ [𝟙, t]`, is continuous (quotient topology).
Catalogue: ht-con-complex-as-a-quotient-of-disjoint-simplices-combinatorial-de. -/
theorem continuous_realization_deltaOne_edge :
    @Continuous (stdSimplex ℝ (Fin 2)) (realization (yoneda.obj ⦋1⦌ₛ)) _ _
      fun t ↦ Quot.mk _ ⟨⟨1, 𝟙 ⦋1⦌ₛ⟩, t⟩ :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- The dunce hat has a `2`-simplex and no `3`-simplex.
Catalogue: ht-con-dunce-hat. -/
theorem dunceHat_simplices :
    Nonempty (dunceHat.obj (op ⦋2⦌ₛ)) ∧ IsEmpty (dunceHat.obj (op ⦋3⦌ₛ)) :=
  ⟨⟨⟨le_rfl⟩⟩, ⟨fun h ↦ absurd h.down (by decide)⟩⟩

/-- In the simplicial chains of the dunce hat, `∂τ = e - e + e = e` for the `2`-simplex `τ` and
the edge `e`.
Catalogue: ht-con-dunce-hat. -/
theorem boundaryMap_dunceHat :
    (boundaryMap ℤ dunceHat 1).hom
        (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : ℤ)) =
      Finsupp.single (⟨by decide⟩ : dunceHat.obj (op ⦋1⦌ₛ)) 1 := by
  have hs : (boundaryMap ℤ dunceHat 1).hom
        (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : ℤ)) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single (δ dunceHat i (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ))) (1 : ℤ) := by
    simp only [boundaryMap, chainComplex, alternatingFaceMapComplex, ChainComplex.of_d,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      (Finsupp.mapDomain_single (f := ConcreteCategory.hom (δ dunceHat i))
        (a := (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ))) (b := (1 : ℤ)))
  rw [hs, Fin.sum_univ_three]
  have hd : ∀ i : Fin 3, δ dunceHat i (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) = ⟨by decide⟩ :=
    fun _ ↦ rfl
  simp only [hd]
  simp
  rfl

/-- In the dunce hat the three vertices of the `2`-simplex are one point.
Catalogue: ht-con-dunce-hat. -/
theorem dunceHat_vertex_eq :
    (Quot.mk _ ⟨⟨2, ⟨le_rfl⟩⟩, stdSimplex.vertex 0⟩ : DunceHat) =
      Quot.mk _ ⟨⟨2, ⟨le_rfl⟩⟩, stdSimplex.vertex 2⟩ := by
  have hv : ∀ (n : ℕ) (h : n + 1 ≤ 2) (i : Fin (n + 2)) (k : Fin (n + 1)),
      (Quot.mk _ ⟨⟨n, ⟨(Nat.le_succ n).trans h⟩⟩, stdSimplex.vertex k⟩ : DunceHat) =
        Quot.mk _ ⟨⟨n + 1, ⟨h⟩⟩, stdSimplex.vertex (i.succAbove k)⟩ := fun n h i k ↦ by
    rw [← stdSimplex.map_vertex]
    exact Quot.sound ⟨n, ⟨h⟩, i, _, rfl, rfl⟩
  exact ((hv 1 le_rfl 2 0).symm.trans (hv 0 (by decide) 1 0).symm).trans
    ((hv 0 (by decide) 0 0).trans (hv 1 le_rfl 0 1))

/-- The characteristic map `Δ² → DunceHat` of the `2`-simplex is continuous.
Catalogue: ht-con-dunce-hat. -/
theorem continuous_dunceHat_charMap :
    @Continuous (stdSimplex ℝ (Fin 3)) DunceHat _ _ fun t ↦ Quot.mk _ ⟨⟨2, ⟨le_rfl⟩⟩, t⟩ :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- For the Δ-complex structure `circle` on `S¹`, which has a single simplex in each of
dimensions `0` and `1`, the chain groups `Δ₀(S¹)` and `Δ₁(S¹)` are infinite cyclic.
Catalogue: ht-def-simplicial-chain-group. -/
theorem chainGroup_circle :
    Nonempty (chainGroup ℤ circle 0 ≃ₗ[ℤ] ℤ) ∧ Nonempty (chainGroup ℤ circle 1 ≃ₗ[ℤ] ℤ) := by
  have : ∀ n, Subsingleton (circle.obj (op ⦋n⦌ₛ)) := fun n ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩
  exact ⟨⟨Finsupp.uniqueLinearEquiv ℤ ℤ (⟨Nat.zero_le 1⟩ : circle.obj (op ⦋0⦌ₛ))⟩,
    ⟨Finsupp.uniqueLinearEquiv ℤ ℤ (⟨le_rfl⟩ : circle.obj (op ⦋1⦌ₛ))⟩⟩

/-- The chain groups of the empty semi-simplicial set are zero.
Catalogue: ht-def-simplicial-chain-group. -/
theorem subsingleton_chainGroup_empty (n : ℕ) : Subsingleton (chainGroup ℤ emptySSet n) :=
  show Subsingleton (PEmpty →₀ ℤ) from inferInstance

/-- `∂[v₀, v₁] = [v₁] - [v₀]` for the edge of `Δ[1]`.
Catalogue: ht-def-boundary-map-simplicial-chains. -/
theorem boundaryMap_deltaOne :
    (boundaryMap ℤ (yoneda.obj ⦋1⦌ₛ) 0).hom
        (Finsupp.single (𝟙 ⦋1⦌ₛ : (yoneda.obj ⦋1⦌ₛ).obj (op ⦋1⦌ₛ)) (1 : ℤ)) =
      Finsupp.single (vtx 1) 1 - Finsupp.single (vtx 0) 1 := by
  have h0 : δ (yoneda.obj ⦋1⦌ₛ) (0 : Fin 2) (𝟙 ⦋1⦌ₛ) = vtx 1 :=
    SemiSimplexCategory.hom_ext (by ext k; fin_cases k; rfl)
  have h1 : δ (yoneda.obj ⦋1⦌ₛ) (1 : Fin 2) (𝟙 ⦋1⦌ₛ) = vtx 0 :=
    SemiSimplexCategory.hom_ext (by ext k; fin_cases k; rfl)
  have hs : (boundaryMap ℤ (yoneda.obj ⦋1⦌ₛ) 0).hom
        (Finsupp.single (𝟙 ⦋1⦌ₛ : (yoneda.obj ⦋1⦌ₛ).obj (op ⦋1⦌ₛ)) (1 : ℤ)) =
      ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single (δ (yoneda.obj ⦋1⦌ₛ) i (𝟙 ⦋1⦌ₛ)) (1 : ℤ) := by
    simp only [boundaryMap, chainComplex, alternatingFaceMapComplex, ChainComplex.of_d,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      (Finsupp.mapDomain_single (f := ConcreteCategory.hom (δ (yoneda.obj ⦋1⦌ₛ) i))
        (a := 𝟙 ⦋1⦌ₛ) (b := (1 : ℤ)))
  rw [hs, Fin.sum_univ_two]
  rw [h0, h1]
  simp
  exact (sub_eq_add_neg _ _).symm

/-- `∂[v₀, v₁, v₂] = [v₁, v₂] - [v₀, v₂] + [v₀, v₁]` for the `2`-simplex of `Δ[2]`.
Catalogue: ht-def-boundary-map-simplicial-chains. -/
theorem boundaryMap_deltaTwo :
    (boundaryMap ℤ (yoneda.obj ⦋2⦌ₛ) 1).hom
        (Finsupp.single (𝟙 ⦋2⦌ₛ : (yoneda.obj ⦋2⦌ₛ).obj (op ⦋2⦌ₛ)) (1 : ℤ)) =
      Finsupp.single (edge 1 2 (by decide)) 1 - Finsupp.single (edge 0 2 (by decide)) 1 +
        Finsupp.single (edge 0 1 (by decide)) 1 := by
  have h0 : δ (yoneda.obj ⦋2⦌ₛ) (0 : Fin 3) (𝟙 ⦋2⦌ₛ) = edge 1 2 (by decide) :=
    SemiSimplexCategory.hom_ext (by ext k; fin_cases k <;> rfl)
  have h1 : δ (yoneda.obj ⦋2⦌ₛ) (1 : Fin 3) (𝟙 ⦋2⦌ₛ) = edge 0 2 (by decide) :=
    SemiSimplexCategory.hom_ext (by ext k; fin_cases k <;> rfl)
  have h2 : δ (yoneda.obj ⦋2⦌ₛ) (2 : Fin 3) (𝟙 ⦋2⦌ₛ) = edge 0 1 (by decide) :=
    SemiSimplexCategory.hom_ext (by ext k; fin_cases k <;> rfl)
  have hs : (boundaryMap ℤ (yoneda.obj ⦋2⦌ₛ) 1).hom
        (Finsupp.single (𝟙 ⦋2⦌ₛ : (yoneda.obj ⦋2⦌ₛ).obj (op ⦋2⦌ₛ)) (1 : ℤ)) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single (δ (yoneda.obj ⦋2⦌ₛ) i (𝟙 ⦋2⦌ₛ)) (1 : ℤ) := by
    simp only [boundaryMap, chainComplex, alternatingFaceMapComplex, ChainComplex.of_d,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      (Finsupp.mapDomain_single (f := ConcreteCategory.hom (δ (yoneda.obj ⦋2⦌ₛ) i))
        (a := 𝟙 ⦋2⦌ₛ) (b := (1 : ℤ)))
  rw [hs, Fin.sum_univ_three]
  rw [h0, h1, h2]
  simp
  exact (congrArg (· + Finsupp.single (edge 0 1 (by decide)) (1 : ℤ))
    (sub_eq_add_neg _ _)).symm

end CategoryTheory.SemiSimplicialObject

namespace Topology.DeltaComplexStructure

open SemiSimplicialObject in
/-- In any Δ-complex, the boundary of a `1`-simplex `σ_α` is `[σ_α(e₁)] - [σ_α(e₀)]`: its final
vertex minus its initial vertex, the vertices being the `0`-simplices through those points.
Catalogue: ht-def-boundary-map-simplicial-chains. -/
theorem chainComplex_d_one_zero {X : Type u} [TopologicalSpace X] (K : DeltaComplexStructure X)
    (α : K.simplex 1) (β₀ β₁ : K.simplex 0)
    (h₀ : K.charMap 0 β₀ (stdSimplex.vertex 0) = K.charMap 1 α (stdSimplex.vertex 0))
    (h₁ : K.charMap 0 β₁ (stdSimplex.vertex 0) = K.charMap 1 α (stdSimplex.vertex 1)) :
    ((K.chainComplex ℤ).d 1 0).hom (Finsupp.single α (1 : ℤ)) =
      Finsupp.single β₁ 1 - Finsupp.single β₀ 1 := by
  have hface : ∀ (i : Fin 2) t, K.charMap 1 α (stdSimplex.map (Fin.succAbove i) t) =
      K.charMap 0 (δ K.toSemiSSet i α) t := fun i t ↦ by
    dsimp only [SemiSimplicialObject.δ, DeltaComplexStructure.toSemiSSet]
    exact (Exists.choose_spec (p := fun β : K.simplex 0 ↦ ∀ t, K.charMap (0 + 1) α
      (stdSimplex.map (Fin.succAbove i) t) = K.charMap 0 β t) _) t
  have huniq : ∀ β γ : K.simplex 0, K.charMap 0 β (stdSimplex.vertex 0) =
      K.charMap 0 γ (stdSimplex.vertex 0) → β = γ := fun β γ h ↦ by
    obtain ⟨p, -, hp⟩ := K.existsUnique_mem (K.charMap 0 β (stdSimplex.vertex 0))
    have := (hp ⟨0, β⟩ ⟨_, vertex_zero_pos, rfl⟩).trans
      (hp ⟨0, γ⟩ ⟨_, vertex_zero_pos, h.symm⟩).symm
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  have e0 : δ K.toSemiSSet (0 : Fin 2) α = β₁ :=
    huniq _ _ ((hface 0 (stdSimplex.vertex 0)).symm.trans
      (by rw [stdSimplex.map_vertex]; exact h₁.symm))
  have e1 : δ K.toSemiSSet (1 : Fin 2) α = β₀ :=
    huniq _ _ ((hface 1 (stdSimplex.vertex 0)).symm.trans
      (by rw [stdSimplex.map_vertex]; exact h₀.symm))
  have hs : ((K.chainComplex ℤ).d 1 0).hom (Finsupp.single α (1 : ℤ)) =
      ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (δ K.toSemiSSet i α) (1 : ℤ) := by
    simp only [DeltaComplexStructure.chainComplex, SemiSimplicialObject.chainComplex,
      alternatingFaceMapComplex]
    erw [ChainComplex.of_d]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      (Finsupp.mapDomain_single (f := ConcreteCategory.hom (δ K.toSemiSSet i))
        (a := α) (b := (1 : ℤ)))
  rw [hs, Fin.sum_univ_two]
  rw [e0, e1]
  simp
  exact (sub_eq_add_neg _ _).symm

/-- The simplicial chain group `Δₙ(X)` of a Δ-complex without `n`-simplices is zero.
Catalogue: ht-def-boundary-map-simplicial-chains. -/
theorem subsingleton_chainComplex_X {X : Type u} [TopologicalSpace X]
    (K : DeltaComplexStructure X) (n : ℕ) (h : IsEmpty (K.simplex n)) :
    Subsingleton ((K.chainComplex ℤ).X n) :=
  show Subsingleton (K.simplex n →₀ ℤ) from inferInstance

end Topology.DeltaComplexStructure
