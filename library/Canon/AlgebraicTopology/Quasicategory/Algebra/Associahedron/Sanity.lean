import Canon.AlgebraicTopology.Quasicategory.Algebra.Associahedron

open CategoryTheory MonoidalCategory Simplicial Opposite
open SemiSimplexCategory (truncNerve truncNerveCirc IsLongEdge chainImage IsDecomposable
  IsSatellite DecomposableSimplex SameWidth Narrower homEquiv)

noncomputable section

namespace AssociahedronSanity

/-- Degenerate case: `∂(2⁰) = ∅`, the single vertex `∅ = {1,…,0}` being initial and final.
Catalogue: ht-not-simplicial-cube-and-its-boundary. -/
theorem cubeBoundary_zero : SSet.cubeBoundary 0 = ⊥ := by
  ext U σ
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
  intro h
  exact h ⟨0, Finset.ext fun a => a.elim0⟩ 0 (Finset.ext fun a => a.elim0)

/-- The vertex `∅` of `2¹` lies in `∂(2¹)`.
Catalogue: ht-not-simplicial-cube-and-its-boundary. -/
theorem empty_mem_cubeBoundary_one :
    (ComposableArrows.mk₀ (∅ : Finset (Fin 1)) : (SSet.simplicialCube 1) _⦋0⦌) ∈
      (SSet.cubeBoundary 1).obj (op ⦋0⦌) := by
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  exact fun _ _ hi => hne hi

/-- The edge `∅ ⊆ {1}` of `2¹` is not in `∂(2¹)`.
Catalogue: ht-not-simplicial-cube-and-its-boundary. -/
theorem edge_not_mem_cubeBoundary_one :
    (ComposableArrows.mk₁ (homOfLE (Finset.empty_subset _) :
        (∅ : Finset (Fin 1)) ⟶ Finset.univ) : (SSet.simplicialCube 1) _⦋1⦌) ∉
      (SSet.cubeBoundary 1).obj (op ⦋1⦌) :=
  fun h => h ⟨0, rfl⟩ 1 rfl

/-- The final vertex `{1}` of `2¹` lies in `∂(2¹)`.
Catalogue: ht-not-simplicial-cube-and-its-boundary. -/
theorem univ_mem_cubeBoundary_one :
    (ComposableArrows.mk₀ (Finset.univ : Finset (Fin 1)) : (SSet.simplicialCube 1) _⦋0⦌) ∈
      (SSet.cubeBoundary 1).obj (op ⦋0⦌) :=
  fun ⟨i, h⟩ _ _ => by
    have hne : (Finset.univ : Finset (Fin 1)) ≠ ∅ := by decide
    exact hne h

/-- The first element of a finset of `[m]` containing `0` is `0`. -/
theorem orderEmbOfFin_zero_eq {m k : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = k + 1)
    (hs : 0 ∈ s) : s.orderEmbOfFin h 0 = 0 := by
  obtain ⟨j, hj⟩ : (0 : Fin (m + 1)) ∈ Set.range (s.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hs
  exact le_antisymm (by rw [← hj]; exact (s.orderEmbOfFin h).monotone (Fin.zero_le j))
    (Fin.zero_le _)

/-- The last element of a finset of `[m]` containing `m` is `m`. -/
theorem orderEmbOfFin_last_eq {m k : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = k + 1)
    (hs : Fin.last m ∈ s) : s.orderEmbOfFin h (Fin.last k) = Fin.last m := by
  obtain ⟨j, hj⟩ : Fin.last m ∈ Set.range (s.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hs
  exact le_antisymm (Fin.le_last _)
    (by rw [← hj]; exact (s.orderEmbOfFin h).monotone (Fin.le_last j))

/-- `finCardEmbOfSubset` preserves the underlying elements. -/
theorem finCardEmbOfSubset_spec {α : Type*} [LinearOrder α] {A B : Finset α} (h : A ⊆ B)
    {a b : ℕ} (ha : A.card = a) (hb : B.card = b) (i : Fin a) :
    B.orderEmbOfFin hb (Finset.finCardEmbOfSubset h ha hb i) = A.orderEmbOfFin ha i :=
  congrArg Subtype.val ((B.orderIsoOfFin hb).apply_symm_apply
    ⟨A.orderEmbOfFin ha i, h (A.orderEmbOfFin_mem ha i)⟩)

/-- Characterisation: every `F(I ⊆ J) : [#I + 1] → [#J + 1]` fixes `0` and sends the last vertex
to the last vertex.
Catalogue: ht-con-fundamental-n-cube-map. -/
theorem fundamentalCubeFunctor_map_endpoints {n : ℕ} {I J : Finset (Fin n)} (f : I ⟶ J) :
    homEquiv ((SSet.fundamentalCubeFunctor n).map f) 0 = 0 ∧
      homEquiv ((SSet.fundamentalCubeFunctor n).map f) (Fin.last _) = Fin.last _ := by
  have hIJ : (SSet.cubeVertexChain I).1 ⊆ (SSet.cubeVertexChain J).1 :=
    Finset.insert_subset_insert _
      (Finset.insert_subset_insert _ (Finset.image_subset_image (leOfHom f)))
  have hm : ∀ K : Finset (Fin n), 0 ∈ (SSet.cubeVertexChain K).1 ∧
      Fin.last (n + 1) ∈ (SSet.cubeVertexChain K).1 := fun K => by simp [SSet.cubeVertexChain]
  refine ⟨((SSet.cubeVertexChain J).1.orderEmbOfFin (SSet.cubeVertexChain J).2).injective ?_,
    ((SSet.cubeVertexChain J).1.orderEmbOfFin (SSet.cubeVertexChain J).2).injective ?_⟩
  · exact (finCardEmbOfSubset_spec hIJ (SSet.cubeVertexChain I).2 (SSet.cubeVertexChain J).2
      0).trans ((orderEmbOfFin_zero_eq _ (SSet.cubeVertexChain I).2 (hm I).1).trans
      (orderEmbOfFin_zero_eq _ (SSet.cubeVertexChain J).2 (hm J).1).symm)
  · exact (finCardEmbOfSubset_spec hIJ (SSet.cubeVertexChain I).2 (SSet.cubeVertexChain J).2
      (Fin.last _)).trans ((orderEmbOfFin_last_eq _ (SSet.cubeVertexChain I).2 (hm I).2).trans
      (orderEmbOfFin_last_eq _ (SSet.cubeVertexChain J).2 (hm J).2).symm)

/-- `F` sends the initial vertex `∅` to `[1]` and the final vertex to `[n + 1]`.
Catalogue: ht-con-fundamental-n-cube-map. -/
theorem fundamentalCubeFunctor_obj_ends (n : ℕ) :
    (SSet.fundamentalCubeFunctor n).obj ∅ = ⦋1⦌ₛ ∧
      (SSet.fundamentalCubeFunctor n).obj Finset.univ = ⦋n + 1⦌ₛ := by
  refine ⟨rfl, ?_⟩
  show ⦋(Finset.univ : Finset (Fin n)).card + 1⦌ₛ = ⦋n + 1⦌ₛ
  rw [Finset.card_univ, Fintype.card_fin]

/-- If `B` is all of `Fin m`, the inverse of its enumeration is the identity on values. -/
theorem val_symm_orderIsoOfFin_of_card_eq {m k : ℕ} (B : Finset (Fin m)) (hB : B.card = k)
    (hk : k = m) (y : ↥B) : ((B.orderIsoOfFin hB).symm y : ℕ) = (y : Fin m) := by
  subst hk
  have hu : ∀ x, x ∈ B := by
    intro x
    rw [Finset.eq_univ_of_card B (by simpa using hB)]
    exact Finset.mem_univ x
  have huniq := Finset.orderEmbOfFin_unique hB (f := fun x => x) hu strictMono_id
  set j := (B.orderIsoOfFin hB).symm y
  have h1 : B.orderIsoOfFin hB j = y := by simp [j]
  have h2 := congrArg Subtype.val h1
  rw [Finset.coe_orderIsoOfFin_apply] at h2
  rw [← h2, ← congrFun huniq j]

/-- For `n = 2`, `F({2} ⊆ {1,2}) : [2] → [3]` sends the interior vertex `1` to `2`
(the rule `m ↦ m''` with `i_1 = 2 = j_2`).
Catalogue: ht-con-fundamental-n-cube-map. -/
theorem fundamentalCubeFunctor_map_test :
    ((SemiSimplexCategory.homEquiv ((SSet.fundamentalCubeFunctor 2).map
      (homOfLE (show ({1} : Finset (Fin 2)) ≤ {0, 1} by decide)))) 1 : ℕ) = 2 := by
  simp only [SSet.fundamentalCubeFunctor, Finset.finCardEmbOfSubset]
  erw [Equiv.apply_symm_apply]
  refine (val_symm_orderIsoOfFin_of_card_eq (SSet.cubeVertexChain ({0, 1} : Finset (Fin 2))).1
    (SSet.cubeVertexChain ({0, 1} : Finset (Fin 2))).2 (by decide) _).trans ?_
  have hA : (SSet.cubeVertexChain ({1} : Finset (Fin 2))).1 = {0, 2, 3} := by decide
  have := Finset.orderEmbOfFin_unique (SSet.cubeVertexChain ({1} : Finset (Fin 2))).2
    (f := fun i => (![0, 2, 3] : Fin 3 → Fin 4) i) (by
      intro x; rw [hA]
      exact (by decide : ∀ y : Fin 3, (![0, 2, 3] : Fin 3 → Fin 4) y ∈
        ({0, 2, 3} : Finset (Fin 4))) x) (by decide)
  exact (congrArg Fin.val (congrFun this 1)).symm

/-- Non-instance: `∅` is not convex (convex sets are `{i,…,j}`, `i ≤ j`).
Catalogue: ht-def-convex-subset-of-n. -/
theorem not_isConvexSubset_empty (n : ℕ) : ¬ SimplexCategory.IsConvexSubset n ∅ := by
  rintro ⟨i, j, hij, h⟩
  have : i ∈ Finset.Icc i j := Finset.mem_Icc.2 ⟨le_rfl, hij⟩
  rw [← h] at this
  simp at this

/-- `{0, 1} ⊆ [2]` is convex and `{0, 2} ⊆ [2]` is not.
Catalogue: ht-def-convex-subset-of-n. -/
theorem isConvexSubset_zero_one_and_not_zero_two :
    SimplexCategory.IsConvexSubset 2 {0, 1} ∧ ¬ SimplexCategory.IsConvexSubset 2 {0, 2} := by
  unfold SimplexCategory.IsConvexSubset
  decide

/-- `{0, 2}ʰ = [2]`.
Catalogue: ht-con-convex-hull. -/
theorem convexSubsetHull_zero_two :
    SimplexCategory.convexSubsetHull ({0, 2} : Finset (Fin 3)) = Finset.univ := by
  decide

/-- `{1}ʰ = {1}` in `[2]`.
Catalogue: ht-con-convex-hull. -/
theorem convexSubsetHull_one : SimplexCategory.convexSubsetHull ({1} : Finset (Fin 3)) = {1} := by
  decide

/-- Degenerate case (decided here, undefined in the source): `∅ʰ = ∅`.
Catalogue: ht-con-convex-hull. -/
theorem convexSubsetHull_empty (n : ℕ) :
    SimplexCategory.convexSubsetHull (∅ : Finset (Fin (n + 1))) = ∅ := by
  simp [SimplexCategory.convexSubsetHull]

/-- Degenerate case: `T₀ = ∅`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem truncNerve_zero : truncNerve 0 = ⊥ := by
  ext U σ
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
  intro h
  have := h 0
  omega

/-- Non-instance: `[0]` is never a vertex of `T_n`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem zero_not_mem_truncNerve (n : ℕ) :
    (ComposableArrows.mk₀ ⦋0⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) ∉ (truncNerve n).obj (op ⦋0⦌) :=
  fun h => Nat.not_succ_le_zero 0 (h 0).1

/-- `[n]` is a vertex of `T_n` for `n ≥ 1`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem top_mem_truncNerve (n : ℕ) (hn : 1 ≤ n) :
    (ComposableArrows.mk₀ ⦋n⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) ∈ (truncNerve n).obj (op ⦋0⦌) :=
  fun _ => ⟨hn, le_rfl⟩

/-- At a finite `n : ℕ`, `T_n` for `n : ℕ∞` is `truncNerve n`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem truncNerveENat_coe (n : ℕ) :
    SemiSimplexCategory.truncNerveENat (n : ℕ∞) = truncNerve n := by
  ext U σ
  exact forall_congr' fun _ => and_congr_right' Nat.cast_le

/-- `T_∞ = ⋃ T_n`: `T_∞` is the union of the finite `T_n`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem truncNerveENat_top_eq_iSup :
    SemiSimplexCategory.truncNerveENat ⊤ = ⨆ n : ℕ, truncNerve n := by
  ext U σ
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨Finset.univ.sup fun i => (σ.obj i).len,
      fun i => ⟨(h i).1, Finset.le_sup (f := fun i => (σ.obj i).len) (Finset.mem_univ i)⟩⟩
  · rintro ⟨n, hn⟩ i
    exact ⟨(hn i).1, le_top⟩

/-- For every `m : ℕ` the vertex `[m + 1]` lies in `T_∞` and not in `T_m`: no finite `T_m` is
`T_∞`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem truncNerveENat_top_ne_truncNerve :
    ∀ m : ℕ, (ComposableArrows.mk₀ ⦋m + 1⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) ∈
        (SemiSimplexCategory.truncNerveENat ⊤).obj (op ⦋0⦌) ∧
      (ComposableArrows.mk₀ ⦋m + 1⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) ∉
        (truncNerve m).obj (op ⦋0⦌) :=
  fun m => ⟨fun _ => ⟨Nat.le_add_left 1 m, le_top⟩, fun h => Nat.not_succ_le_self m (h 0).2⟩

/-- Non-instance at the edge `n = ∞`: `[0]` is not a vertex of `T_n`, `T_∞` included.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem zero_not_mem_truncNerveENat (n : ℕ∞) :
    (ComposableArrows.mk₀ ⦋0⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) ∉
      (SemiSimplexCategory.truncNerveENat n).obj (op ⦋0⦌) :=
  fun h => Nat.not_succ_le_zero 0 (h 0).1

/-- Degenerate case at `n : ℕ∞`: `T₀ = ∅`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem truncNerveENat_zero : SemiSimplexCategory.truncNerveENat 0 = ⊥ := by
  ext U σ
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨h1, h2⟩ := h 0
  have h3 : (σ.obj 0).len ≤ 0 := by exact_mod_cast h2
  omega

/-- Degenerate case: `T°₁ = ∅`, since `e : [1] → [1]` is the identity, a degenerate edge of
every simplex of `T₁`.
Catalogue: ht-con-the-simplicial-subset-t-circ-n. -/
theorem truncNerveCirc_one : truncNerveCirc 1 = ⊥ := by
  ext U σ
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  obtain ⟨ha, hb⟩ := h1 0
  refine h2 0 0 (𝟙 0) ⟨by omega, by omega, fun x => ?_⟩
  exact (congrArg (fun g => (homEquiv g x).val) (σ.map_id 0)).trans (Nat.mul_one _).symm

/-- The edge `[1] → [2]`, `0 ↦ 0`, `1 ↦ 1`. -/
def d01 : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ := SemiSimplexCategory.homEquiv.symm Fin.castSuccOrderEmb

/-- The edge `e : [1] → [2]`, `0 ↦ 0`, `1 ↦ 2`. -/
def e02 : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 2] : Fin 2 → Fin 3) (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- The edge `[1] → [3]`, `0 ↦ 0`, `1 ↦ 2`. -/
def e02' : ⦋1⦌ₛ ⟶ ⦋3⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 2] : Fin 2 → Fin 4) (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- An edge `a → b` of `T_n` (`n ≥ 2`) other than `e` lies in `T°ₙ`. -/
theorem mk₁_mem_truncNerveCirc {n : ℕ} (hn : 2 ≤ n) {a b : SemiSimplexCategory} (g : a ⟶ b)
    (ha : 1 ≤ a.len) (ha' : a.len ≤ n) (hb : 1 ≤ b.len) (hb' : b.len ≤ n)
    (hg : ¬ IsLongEdge n g) :
    (ComposableArrows.mk₁ g : (nerve SemiSimplexCategory) _⦋1⦌) ∈
      (truncNerveCirc n).obj (op ⦋1⦌) := by
  refine ⟨fun i => ?_, fun i j f h => ?_⟩
  · obtain ⟨_ | _ | i, hi⟩ := i
    · exact ⟨ha, ha'⟩
    · exact ⟨hb, hb'⟩
    · change _ < 2 at hi
      omega
  · obtain ⟨_ | _ | i, hi⟩ := i <;> obtain ⟨_ | _ | j, hj⟩ := j <;> change _ < 2 at hi <;>
      change _ < 2 at hj
    all_goals first
      | (exact hg h)
      | (exact absurd (h.1.symm.trans h.2.1) (by omega))
      | (exact Nat.not_succ_le_zero 0 (Fin.le_def.1 (leOfHom f)))
      | (have := Fin.le_def.1 (leOfHom f); simp only at this; omega)

/-- Non-instance: the edge `e : [1] → [2]` of `T₂` is not in `T°₂`.
Catalogue: ht-con-the-simplicial-subset-t-circ-n. -/
theorem e02_not_mem_truncNerveCirc_two :
    (ComposableArrows.mk₁ e02 : (nerve SemiSimplexCategory) _⦋1⦌) ∉
      (truncNerveCirc 2).obj (op ⦋1⦌) := by
  rintro ⟨-, h⟩
  exact h 0 1 (homOfLE (by decide)) ⟨rfl, rfl, by decide⟩

/-- The edge `[1] → [2]`, `0 ↦ 0`, `1 ↦ 1` (also from `[1]` to `[2]`) is in `T°₂`.
Catalogue: ht-con-the-simplicial-subset-t-circ-n. -/
theorem d01_mem_truncNerveCirc_two :
    (ComposableArrows.mk₁ d01 : (nerve SemiSimplexCategory) _⦋1⦌) ∈
      (truncNerveCirc 2).obj (op ⦋1⦌) :=
  mk₁_mem_truncNerveCirc le_rfl d01 (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd (h.2.2 1) (by decide))

/-- The edge `[1] → [2]`, `0 ↦ 1`, `1 ↦ 2`. -/
def e12 : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![1, 2] : Fin 2 → Fin 3) (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- The edge `[1] → [2]`, `0 ↦ 1`, `1 ↦ 2`, which ends at `2` but does not start at `0`, is in
`T°₂`.
Catalogue: ht-con-the-simplicial-subset-t-circ-n. -/
theorem e12_mem_truncNerveCirc_two :
    (ComposableArrows.mk₁ e12 : (nerve SemiSimplexCategory) _⦋1⦌) ∈
      (truncNerveCirc 2).obj (op ⦋1⦌) :=
  mk₁_mem_truncNerveCirc le_rfl e12 (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd (h.2.2 0) (by decide))

/-- A vertex `[n]`, `n ≥ 2`, lies in `T°ₙ`. -/
theorem vertex_mem_truncNerveCirc {n : ℕ} (hn : 2 ≤ n) :
    (ComposableArrows.mk₀ ⦋n⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) ∈
      (truncNerveCirc n).obj (op ⦋0⦌) :=
  ⟨fun _ => ⟨(by omega : 1 ≤ n), le_rfl⟩, fun _ _ _ h => by have : n = 1 := h.1; omega⟩

/-- An edge between objects of different lengths is nondegenerate. -/
theorem mk₁_mem_nonDegenerate {a b : SemiSimplexCategory} (g : a ⟶ b) (hab : a.len ≠ b.len) :
    (ComposableArrows.mk₁ g : (nerve SemiSimplexCategory) _⦋1⦌) ∈
      (nerve SemiSimplexCategory).nonDegenerate 1 := by
  rintro ⟨m, hm, f, y, hy⟩
  obtain rfl : m = 0 := by omega
  have e : ∀ i : Fin 2, ((ComposableArrows.mk₁ g).obj i).len = (y.obj 0).len := fun i => by
    rw [← hy]
    exact congrArg (fun j => (y.obj j).len) (Subsingleton.elim (α := Fin 1) _ _)
  exact hab ((e 0).trans (e 1).symm)

/-- The vertex `[2]` of `T°₂` is decomposable (case (a): `S₀ = [2]` has three elements).
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem isDecomposable_vertex_two :
    IsDecomposable 2 (ComposableArrows.mk₀ ⦋2⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) :=
  ⟨vertex_mem_truncNerveCirc le_rfl, by rw [SSet.nondegenerate_zero]; trivial,
    fun h => absurd (h 0).2 (by decide), Or.inl (by decide)⟩

/-- Non-instance: the edge `[1] → [2]`, `0 ↦ 0`, `1 ↦ 1` is not decomposable (`#S₀ = 2` and
`S₀ = S₀ʰ ∩ S₁`, so no index exists).
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem not_isDecomposable_d01 :
    ¬ IsDecomposable 2 (ComposableArrows.mk₁ d01 : (nerve SemiSimplexCategory) _⦋1⦌) := by
  rintro ⟨-, -, -, h | ⟨-, d, -, -, h⟩⟩
  · exact absurd h (by decide)
  · obtain rfl : d = 0 := Subsingleton.elim _ _
    exact absurd h (by decide)

/-- Non-instance: the vertex `[2]` of `T°₃` lies in `T₂`, hence is not decomposable.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem not_isDecomposable_vertex_two_three :
    ¬ IsDecomposable 3 (ComposableArrows.mk₀ ⦋2⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌) := by
  rintro ⟨-, -, h, -⟩
  exact h fun _ => ⟨(by decide : 1 ≤ 2), (by decide : (2 : ℕ) ≤ 3 - 1)⟩

/-- The edge `[1] → [2]`, `0 ↦ 0`, `1 ↦ 1` is a satellite (case (a′), `j = 1`) of the vertex `[2]`.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem isSatellite_d01 :
    IsSatellite 2 (ComposableArrows.mk₀ ⦋2⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌)
      (ComposableArrows.mk₁ d01 : (nerve SemiSimplexCategory) _⦋1⦌) :=
  ⟨isDecomposable_vertex_two, d01_mem_truncNerveCirc_two, Or.inl (by decide)⟩

/-- Non-instance: the edge `[1] → [3]` with image `{0, 2}` is not a satellite of the vertex `[3]`
(`0, 2` are not consecutive in `S₀ = [3]`).
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem not_isSatellite_e02' :
    ¬ IsSatellite 3 (ComposableArrows.mk₀ ⦋3⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌)
      (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌) := by
  rintro ⟨-, -, ⟨-, h, -⟩ | ⟨h, -⟩⟩ <;> exact absurd h (by decide)

/-- An edge `[2] → [3]` with `#S₀ > 2` is decomposable in `T°₃`. -/
theorem isDecomposable_edge {g : ⦋2⦌ₛ ⟶ ⦋3⦌ₛ}
    (hg : 2 < (chainImage 3 (ComposableArrows.mk₁ g : (nerve SemiSimplexCategory) _⦋1⦌) 0).card) :
    IsDecomposable 3 (ComposableArrows.mk₁ g : (nerve SemiSimplexCategory) _⦋1⦌) :=
  ⟨mk₁_mem_truncNerveCirc (by decide) g (by decide) (by decide) (by decide) (by decide)
      (fun h => absurd h.1 (by decide)),
    mk₁_mem_nonDegenerate g (by decide),
    fun h => absurd (h 1).2 (show ¬ ((3 : ℕ) ≤ 3 - 1) by decide), Or.inl hg⟩

/-- The edges `[2] → [3]` with images `{0,1,2}`, `{0,1,3}`, `{0,2,3}`. -/
def f012 : ⦋2⦌ₛ ⟶ ⦋3⦌ₛ := SemiSimplexCategory.homEquiv.symm Fin.castSuccOrderEmb

/-- The edge `[2] → [3]` with image `{0, 1, 3}`. -/
def f013 : ⦋2⦌ₛ ⟶ ⦋3⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 1, 3] : Fin 3 → Fin 4)
    (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- The edge `[2] → [3]` with image `{0, 2, 3}`. -/
def f023 : ⦋2⦌ₛ ⟶ ⦋3⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 2, 3] : Fin 3 → Fin 4)
    (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- `f012` as a decomposable simplex. -/
def s012 : DecomposableSimplex 3 1 := ⟨_, isDecomposable_edge (g := f012) (by decide)⟩

/-- `f013` as a decomposable simplex. -/
def s013 : DecomposableSimplex 3 1 := ⟨_, isDecomposable_edge (g := f013) (by decide)⟩

/-- `f023` as a decomposable simplex. -/
def s023 : DecomposableSimplex 3 1 := ⟨_, isDecomposable_edge (g := f023) (by decide)⟩

/-- The edge `e02' : [1] → [3]` (image `{0, 2}`) lies in `T°₃`. -/
theorem mk₁_e02'_mem :
    (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌) ∈
      (truncNerveCirc 3).obj (op ⦋1⦌) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> decide
  · intro i j g hg
    fin_cases i <;> fin_cases j
    · exact absurd hg.2.1 (by decide)
    · obtain rfl : g = homOfLE (by decide) := Subsingleton.elim _ _
      have := hg.2.2 1
      revert this
      decide
    · exact absurd (leOfHom g) (by decide)
    · exact absurd hg.1 (by decide)

/-- The edge `[1] → [3]`, `0 ↦ 0`, `1 ↦ 2` is decomposable (case (b)) of index `d = 1`
(`S₀ = {0,2}`, `S₀ʰ = {0,1,2} ≠ [3]`, `{0,2} ⊊ {0,1,2} ∩ [3]`).
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem isDecomposable_e02 :
    IsDecomposable 3 (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌) ∧
      SemiSimplexCategory.IsDecomposableIndex 3
        (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌) 0 := by
  have hidx : SemiSimplexCategory.IsDecomposableIndex 3
      (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌) 0 := by
    unfold SemiSimplexCategory.IsDecomposableIndex
    decide
  refine ⟨⟨mk₁_e02'_mem, mk₁_mem_nonDegenerate e02' (by decide), ?_, ?_⟩, hidx⟩
  · intro h
    exact absurd (h 1).2 (by decide)
  · unfold SemiSimplexCategory.IsDecomposableIndex at hidx
    exact Or.inr ⟨by decide, 0, hidx⟩

/-- For `σ = ([1] → [3], {0,2})` of index `1`, the 2-simplex `[1] → [2] → [3]` (`e02`, then
`f012`) with `S = ({0,2}, {0,1,2}, [3])` is a satellite (case (b′)).
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem isSatellite_e02 :
    IsSatellite 3 (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌)
      (ComposableArrows.mk₂ e02 f012 : (nerve SemiSimplexCategory) _⦋2⦌) := by
  refine ⟨isDecomposable_e02.1, ⟨fun i => ?_, ?_⟩,
    Or.inr ⟨by decide, 0, isDecomposable_e02.2, ?_⟩⟩
  · fin_cases i <;> decide
  · intro i j g hg
    fin_cases i <;> fin_cases j
    · exact absurd hg.2.1 (by decide)
    · exact absurd hg.2.1 (by decide)
    · obtain rfl : g = homOfLE (by decide) := Subsingleton.elim _ _
      have := hg.2.2 1
      revert this
      decide
    · exact absurd (leOfHom g) (by decide)
    · exact absurd hg.1 (by decide)
    · exact absurd hg.1 (by decide)
    · exact absurd (leOfHom g) (by decide)
    · exact absurd (leOfHom g) (by decide)
    · exact absurd hg.1 (by decide)
  · decide

/-- Non-instance (case (b′)): for the same `σ`, the 2-simplex `[1] → [2] → [3]` (`d01`, then
`f023`) with `S = ({0,2}, {0,2,3}, [3])` is not a satellite. It agrees with `σ` below and above
the index, but `S₁(τ) = {0,2,3} ≠ S₀(σ)ʰ ∩ S₁(σ) = {0,1,2}`.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem not_isSatellite_d01_f023 :
    ¬ IsSatellite 3 (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌)
      (ComposableArrows.mk₂ d01 f023 : (nerve SemiSimplexCategory) _⦋2⦌) := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨-, d, -, -, h, -⟩⟩
  · exact absurd h (by decide)
  · obtain rfl : d = 0 := Subsingleton.elim _ _
    exact absurd h (by decide)

/-- Non-instance (case (a′)): the edge `[1] → [2]` (`d01`) is not a satellite of the vertex `[3]`
of `T°₃`: `S₀ = {0,1}` is a consecutive pair of `[3]`, but `S₁(τ) = {0,1,2} ≠ S₀(σ) = [3]`.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem not_isSatellite_vertex_three_d01 :
    ¬ IsSatellite 3 (ComposableArrows.mk₀ ⦋3⦌ₛ : (nerve SemiSimplexCategory) _⦋0⦌)
      (ComposableArrows.mk₁ d01 : (nerve SemiSimplexCategory) _⦋1⦌) := by
  rintro ⟨-, -, ⟨-, -, h⟩ | ⟨h, -⟩⟩
  · exact absurd (h 0) (by decide)
  · exact absurd h (by decide)

/-- Non-instance (case (b′), below the index): for `σ = ([1] → [3], {0,2})` of index `1`, the
2-simplex `d01`, then `f012`, with `S = ({0,1}, {0,1,2}, [3])` is not a satellite:
`S₀(τ) = {0,1} ≠ S₀(σ) = {0,2}`.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem not_isSatellite_d01_f012 :
    ¬ IsSatellite 3 (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌)
      (ComposableArrows.mk₂ d01 f012 : (nerve SemiSimplexCategory) _⦋2⦌) := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨-, d, -, h, -⟩⟩
  · exact absurd h (by decide)
  · obtain rfl : d = 0 := Subsingleton.elim _ _
    exact absurd (h 0 le_rfl) (by decide)

/-- Non-instance (case (b′), above the index): for the same `σ`, the 2-simplex `e02`, then
`𝟙 [2]`, with `S = ({0,2}, {0,1,2}, {0,1,2})` is not a satellite: `S₂(τ) ≠ S₁(σ) = [3]`.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem not_isSatellite_e02_id :
    ¬ IsSatellite 3 (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌)
      (ComposableArrows.mk₂ e02 (𝟙 _) : (nerve SemiSimplexCategory) _⦋2⦌) := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨-, d, -, -, -, h⟩⟩
  · exact absurd h (by decide)
  · obtain rfl : d = 0 := Subsingleton.elim _ _
    exact absurd (h 1 (by decide)) (by decide)

/-- Non-instance (case (a′) needs `#S₀(σ) > 2`): for `σ = e02'` (`S₀ = {0,2}`), the degenerate
2-simplex `𝟙 [1]`, then `e02'` (`S = ({0,2}, {0,2}, [3])`) is not a satellite.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem not_isSatellite_e02'_id :
    ¬ IsSatellite 3 (ComposableArrows.mk₁ e02' : (nerve SemiSimplexCategory) _⦋1⦌)
      (ComposableArrows.mk₂ (𝟙 _) e02' : (nerve SemiSimplexCategory) _⦋2⦌) := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨-, d, -, -, h, -⟩⟩
  · exact absurd h (by decide)
  · obtain rfl : d = 0 := Subsingleton.elim _ _
    exact absurd h (by decide)

/-- The edge `[2] → [4]` with image `{0, 2, 3}`. -/
def g023 : ⦋2⦌ₛ ⟶ ⦋4⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 2, 3] : Fin 3 → Fin 5)
    (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- Non-instance: the satellite `e02`, then `f012` (`S = ({0,2}, {0,1,2}, [3])`) is not itself
decomposable: at `d = 1` the hulls `S₀ʰ = S₁ʰ = {0,1,2}` agree, and at `d = 2`
`S₁ = S₁ʰ ∩ S₂`.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem not_isDecomposable_e02_f012 :
    ¬ IsDecomposable 3 (ComposableArrows.mk₂ e02 f012 : (nerve SemiSimplexCategory) _⦋2⦌) := by
  rintro ⟨-, -, -, h | ⟨-, d, hd⟩⟩
  · exact absurd h (by decide)
  · fin_cases d <;> exact absurd hd (by unfold SemiSimplexCategory.IsDecomposableIndex; decide)

/-- Non-instance: `d01`, then `g023` (`S = ({0,2}, {0,2,3}, [4])`) is not decomposable in `T°₄`:
at `d = 1`, `S₀ = S₀ʰ ∩ S₁`; at `d = 2`, `S₀ʰ = {0,1,2} ≠ S₁ʰ = {0,1,2,3}`.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem not_isDecomposable_d01_g023 :
    ¬ IsDecomposable 4 (ComposableArrows.mk₂ d01 g023 : (nerve SemiSimplexCategory) _⦋2⦌) := by
  rintro ⟨-, -, -, h | ⟨-, d, hd⟩⟩
  · exact absurd h (by decide)
  · fin_cases d <;> exact absurd hd (by unfold SemiSimplexCategory.IsDecomposableIndex; decide)

/-- `{0,1,2} → [3]` is narrower than `{0,1,3} → [3]` (hulls `{0,1,2} ⊊ [3]`, then `[3] = [3]`).
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
theorem narrower_s012_s013 : Narrower s012 s013 :=
  ⟨fun h => absurd (h 0) (by decide), by decide⟩

/-- Non-instance: `{0,1,3} → [3]` is not narrower than `{0,1,2} → [3]`.
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
theorem not_narrower_s013_s012 : ¬ Narrower s013 s012 :=
  fun h => absurd h.2 (by decide)

/-- Non-instance: no decomposable simplex is narrower than itself.
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
theorem not_narrower_self {n k : ℕ} (σ : DecomposableSimplex n k) : ¬ Narrower σ σ :=
  fun h => h.1 fun _ => rfl

/-- `{0,1,3} → [3]` and `{0,2,3} → [3]` have the same width (all hulls are `[3]`) though their
`S₀` differ.
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
theorem sameWidth_s013_s023 : SameWidth s013 s023 := by
  unfold SemiSimplexCategory.SameWidth
  decide

/-- The map `[3] → [4]` with image `{0,1,2,3}`. -/
def h0123 : ⦋3⦌ₛ ⟶ ⦋4⦌ₛ := SemiSimplexCategory.homEquiv.symm Fin.castSuccOrderEmb

/-- The map `[3] → [4]` with image `{0,1,2,4}`. -/
def h0124 : ⦋3⦌ₛ ⟶ ⦋4⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 1, 2, 4] : Fin 4 → Fin 5)
    (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- A 2-simplex `[2] → [3] → [4]` starting with `f012` is decomposable in `T°₄` when
`#S₀ > 2`. -/
theorem isDecomposable_mk₂ (g : ⦋3⦌ₛ ⟶ ⦋4⦌ₛ)
    (hg : 2 < (chainImage 4 (ComposableArrows.mk₂ f012 g : (nerve SemiSimplexCategory) _⦋2⦌)
      0).card) :
    IsDecomposable 4 (ComposableArrows.mk₂ f012 g : (nerve SemiSimplexCategory) _⦋2⦌) := by
  refine ⟨⟨fun i => ?_, fun i j f h => ?_⟩, ?_,
    fun h => absurd (h 2).2 (show ¬ (4 ≤ 4 - 1) by decide), Or.inl hg⟩
  · fin_cases i
    exacts [show 1 ≤ 2 ∧ 2 ≤ 4 by decide, show 1 ≤ 3 ∧ 3 ≤ 4 by decide,
      show 1 ≤ 4 ∧ 4 ≤ 4 by decide]
  · have h1 := h.1
    fin_cases i
    exacts [absurd h1 (show 2 ≠ 1 by decide), absurd h1 (show 3 ≠ 1 by decide),
      absurd h1 (show 4 ≠ 1 by decide)]
  · rintro ⟨m, hm, f, y, hy⟩
    have e : ∀ i : Fin 3,
        ((ComposableArrows.mk₂ f012 g : (nerve SemiSimplexCategory) _⦋2⦌).obj i).len =
          (y.obj (f.toOrderHom i)).len := fun i => by rw [← hy]; rfl
    have e0 : 2 = (y.obj (f.toOrderHom 0)).len := e 0
    have e1 : 3 = (y.obj (f.toOrderHom 1)).len := e 1
    have e2 : 4 = (y.obj (f.toOrderHom 2)).len := e 2
    have hm' : m ≤ 1 := by omega
    have h01 : f.toOrderHom 0 ≠ f.toOrderHom 1 := fun h => by rw [h] at e0; omega
    have h12 : f.toOrderHom 1 ≠ f.toOrderHom 2 := fun h => by rw [h] at e1; omega
    have h02 : f.toOrderHom 0 ≠ f.toOrderHom 2 := fun h => by rw [h] at e0; omega
    have := Fin.val_lt_of_le (f.toOrderHom 0) (by omega : m + 1 ≤ 2)
    have := Fin.val_lt_of_le (f.toOrderHom 1) (by omega : m + 1 ≤ 2)
    have := Fin.val_lt_of_le (f.toOrderHom 2) (by omega : m + 1 ≤ 2)
    rw [Ne, Fin.ext_iff] at h01 h12 h02
    omega

/-- `[2] → [3] → [4]` with `S = ({0,1,2}, {0,1,2,3}, [4])`, decomposable. -/
def w0123 : DecomposableSimplex 4 2 := ⟨_, isDecomposable_mk₂ h0123 (by decide)⟩

/-- `[2] → [3] → [4]` with `S = ({0,1,2}, {0,1,2,4}, [4])`, decomposable. -/
def w0124 : DecomposableSimplex 4 2 := ⟨_, isDecomposable_mk₂ h0124 (by decide)⟩

/-- Non-instance at `k = 2`: `w0123`, `w0124` have equal `S₀ʰ` and `S₂ʰ` but not the same
width (`S₁ʰ = {0,1,2,3} ≠ [4]`); `w0123` is narrower than `w0124`.
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
theorem not_sameWidth_w0123_w0124 : ¬ SameWidth w0123 w0124 ∧ Narrower w0123 w0124 := by
  refine ⟨fun h => absurd (h 1) (by decide), fun h => absurd (h 1) (by decide), by decide⟩

/-- The map `[2] → [4]` with image `{0, 2, 3}`. -/
def p023 : ⦋2⦌ₛ ⟶ ⦋4⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 2, 3] : Fin 3 → Fin 5)
    (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- The map `[4] → [5]` with image `{0, 1, 2, 3, 5}`. -/
def p01235 : ⦋4⦌ₛ ⟶ ⦋5⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (![0, 1, 2, 3, 5] : Fin 5 → Fin 6)
    (Fin.strictMono_iff_lt_succ.2 (by decide)))

/-- Non-instance (case (b′) needs `#S₀(σ) = 2`): `σ` with `S = ({0,2,3}, {0,1,2,3,5}, [5])` meets
the hull conditions of the index at `1`, but `#S₀(σ) = 3`, so `τ` with
`S = ({0,2,3}, {0,1,2,3}, {0,1,2,3,5}, [5])` is not its satellite.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
theorem not_isSatellite_p023_card :
    ¬ IsSatellite 5 (ComposableArrows.mk₂ p023 p01235 : (nerve SemiSimplexCategory) _⦋2⦌)
      (ComposableArrows.mk₃ f023 h0123 p01235 : (nerve SemiSimplexCategory) _⦋3⦌) := by
  rintro ⟨-, -, ⟨-, ⟨a, -, b, -, -, -, h⟩, -⟩ | ⟨h, -⟩⟩
  · have hc := Finset.card_le_two (a := a) (b := b)
    rw [← h] at hc
    exact absurd hc (by decide)
  · exact absurd h (by decide)

/-- Non-instance (only case (b) has an index): there is a decomposable 1-simplex `σ` of `T°₄` with
`S₀ = {0,1,3}` and `S₁ = [4]`; it meets the hull conditions at the printed index `1`
(`S₀ʰ = {0,1,2,3} ≠ [4]`, `{0,1,3} ⊊ {0,1,2,3}`), but `#S₀ = 3`, so `1` is not its index.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem not_isDecomposableIndex_card_three :
    ∃ σ : (nerve SemiSimplexCategory) _⦋1⦌, IsDecomposable 4 σ ∧
      chainImage 4 σ 0 = {0, 1, 3} ∧ chainImage 4 σ 1 = Finset.univ ∧
      ¬ SemiSimplexCategory.IsDecomposableIndex 4 σ 0 := by
  refine ⟨ComposableArrows.mk₁ (SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (![0, 1, 3] : Fin 3 → Fin 5)
      (Fin.strictMono_iff_lt_succ.2 (by decide))) : ⦋2⦌ₛ ⟶ ⦋4⦌ₛ), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact mk₁_mem_truncNerveCirc (by decide) _ (by decide) (by decide) (by decide) (by decide)
      (fun h => absurd h.1 (by decide))
  · exact mk₁_mem_nonDegenerate _ (by decide)
  · exact fun h => absurd (h 1).2 (show ¬ ((4 : ℕ) ≤ 4 - 1) by decide)
  · exact Or.inl (by decide)
  · decide
  · decide
  · exact fun h => absurd h.1 (by decide)

/-- The index of `σ` is unique when it exists.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
theorem isDecomposableIndex_unique {n k : ℕ} (σ : (nerve SemiSimplexCategory) _⦋k⦌)
    (d d' : Fin k) (h : SemiSimplexCategory.IsDecomposableIndex n σ d)
    (h' : SemiSimplexCategory.IsDecomposableIndex n σ d') : d = d' := by
  have key : ∀ e, SemiSimplexCategory.IsDecomposableIndex n σ e →
      (∀ i : Fin (k + 1), i ≤ e.castSucc → SimplexCategory.convexSubsetHull (chainImage n σ i) =
        SimplexCategory.convexSubsetHull (chainImage n σ 0)) ∧
      SimplexCategory.convexSubsetHull (chainImage n σ e.castSucc) ≠
        SimplexCategory.convexSubsetHull (chainImage n σ e.succ) := fun e he => by
    unfold SemiSimplexCategory.IsDecomposableIndex at he
    exact ⟨by tauto, by tauto⟩
  replace h := key d h
  replace h' := key d' h'
  by_contra hne
  wlog hlt : d < d' generalizing d d'
  · exact this d' d h' h (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hv := Fin.lt_def.1 hlt
  apply h.2
  rw [h'.1 d.castSucc (Fin.le_def.2 (by rw [Fin.val_castSucc, Fin.val_castSucc]; omega)),
    h'.1 d.succ (Fin.le_def.2 (by rw [Fin.val_succ, Fin.val_castSucc]; omega))]

/-- The chain `I` from `∅` to `[m]`. -/
def mkChain (m : ℕ) (I : Set (Finset (Fin m))) (h0 : ∅ ∈ I) (h1 : Finset.univ ∈ I)
    (hc : IsChain (· ≤ ·) I) : PosetThickening.Path (∅ : Finset (Fin m)) Finset.univ :=
  ⟨I, h0, h1, fun z _ => Finset.empty_subset z, fun z _ => Finset.subset_univ z, Set.toFinite I, hc⟩

/-- `P({1})` has two elements. -/
theorem finset_fin_one (S : Finset (Fin 1)) : S = ∅ ∨ S = Finset.univ := by
  revert S
  decide

/-- `K₂` is a point (exactly one vertex).
Catalogue: ht-def-stasheff-associahedron. -/
theorem stasheffAssociahedron_two :
    Nonempty ((SSet.stasheffAssociahedron 2) _⦋0⦌) ∧
      ∀ p q : (SSet.stasheffAssociahedron 2) _⦋0⦌, p = q := by
  have hI : ∀ P : PosetThickening.Path (∅ : Finset (Fin 1)) Finset.univ,
      P.I = {∅, Finset.univ} := fun P => Set.ext fun S =>
    ⟨fun _ => finset_fin_one S, fun h => by rcases h with rfl | rfl; exacts [P.left, P.right]⟩
  refine ⟨⟨ComposableArrows.mk₀ (mkChain 1 {∅, Finset.univ} (Or.inl rfl) (Or.inr rfl) ?_)⟩,
    fun p q => ComposableArrows.ext₀ (PosetThickening.Path.ext ((hI _).trans (hI _).symm))⟩
  intro a ha b hb _
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Degenerate case: `K₁ = Map_{ℭ[2⁰]}(∅, ∅)` is a point (exactly one vertex).
Catalogue: ht-def-stasheff-associahedron. -/
theorem stasheffAssociahedron_one :
    Nonempty ((SSet.stasheffAssociahedron 1) _⦋0⦌) ∧
      ∀ p q : (SSet.stasheffAssociahedron 1) _⦋0⦌, p = q := by
  have hS : ∀ S : Finset (Fin 0), S = ∅ := fun S => Finset.ext fun a => a.elim0
  refine ⟨⟨ComposableArrows.mk₀ (mkChain 0 {∅} rfl (hS _ ▸ rfl) ?_)⟩, fun p q =>
    ComposableArrows.ext₀ (PosetThickening.Path.ext (Set.ext fun S => ?_))⟩
  · exact Set.pairwise_singleton _ _
  · rw [hS S]
    exact iff_of_true (p.obj 0).left (q.obj 0).left

/-- Degenerate case: `Map_{ℭ[2ᵐ]}(x, y)` is empty when `x ⊄ y` (no chain from `x` to `y`).
Catalogue: ht-def-stasheff-associahedron. -/
theorem cubeMappingSpace_isEmpty_of_not_le {m : ℕ} {x y : Finset (Fin m)} (h : ¬ x ≤ y) (k : ℕ) :
    IsEmpty ((SSet.cubeMappingSpace m x y) _⦋k⦌) :=
  ⟨fun σ => h ((σ.obj 0).left_le y (σ.obj 0).right)⟩

/-- `∂K₂ = ∅`.
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
theorem stasheffAssociahedronBoundary_two : SSet.stasheffAssociahedronBoundary 2 = ⊥ := by
  ext U σ
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
  exact fun h => h rfl rfl fun S _ => finset_fin_one S

/-- The chain `{∅, {1,2}}` of `P({1,2})`. -/
def pathA : PosetThickening.Path (∅ : Finset (Fin 2)) Finset.univ :=
  mkChain 2 {∅, Finset.univ} (Or.inl rfl) (Or.inr rfl) (by
    intro a ha b hb _
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide)

/-- The chain `{∅, {1}, {1,2}}` of `P({1,2})`, a vertex of
`K₃ = Map_{ℭ[2²]}(∅, {1,2})` (Lurie, Higher Algebra, Definition 4.1.6.1, pdf p. 480). -/
def pathB : PosetThickening.Path (∅ : Finset (Fin 2)) Finset.univ :=
  mkChain 2 {∅, {0}, Finset.univ} (Or.inl rfl) (Or.inr (Or.inr rfl)) (by
    intro a ha b hb _
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide)

/-- `pathA ⊆ pathB`. -/
theorem pathA_le_pathB : pathA ≤ pathB := fun S hS => by
  rcases hS with rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inr rfl)]

/-- Non-instance: `K₃` is not a point; `{∅, {1,2}}` and `{∅, {1}, {1,2}}` are distinct vertices.
Catalogue: ht-def-stasheff-associahedron. -/
theorem stasheffAssociahedron_three_two_vertices :
    (ComposableArrows.mk₀ pathA : (SSet.stasheffAssociahedron 3) _⦋0⦌) ≠
      ComposableArrows.mk₀ pathB := by
  intro h
  have hI := congrArg (fun s : (SSet.stasheffAssociahedron 3) _⦋0⦌ => (s.obj 0).I) h
  have h0 : ({0} : Finset (Fin 2)) ∈ pathA.I :=
    hI ▸ (show ({0} : Finset (Fin 2)) ∈ pathB.I from Or.inr (Or.inl rfl))
  rcases h0 with h0 | h0 <;> exact absurd h0 (by decide)

/-- The vertex `{∅, {1}, {1,2}}` of `K₃` lies in `∂K₃` (an endpoint of the interval `K₃`).
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
theorem pathB_mem_boundary_three :
    (ComposableArrows.mk₀ pathB : (SSet.stasheffAssociahedron 3) _⦋0⦌) ∈
      (SSet.stasheffAssociahedronBoundary 3).obj (op ⦋0⦌) := by
  intro _ _ h
  rcases h (show ({0} : Finset (Fin 2)) ∈ pathB.I from Or.inr (Or.inl rfl)) with h | h <;>
    exact absurd h (by decide)

/-- Non-instance: the vertex `{∅, {1,2}}` (the midpoint of `K₃`) is not in `∂K₃`.
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
theorem pathA_not_mem_boundary_three :
    (ComposableArrows.mk₀ pathA : (SSet.stasheffAssociahedron 3) _⦋0⦌) ∉
      (SSet.stasheffAssociahedronBoundary 3).obj (op ⦋0⦌) :=
  fun h => h rfl rfl fun _ hS => hS

/-- Non-instance: the edge `{∅, {1,2}} ⊆ {∅, {1}, {1,2}}` of `K₃` is not in `∂K₃`.
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
theorem edge_not_mem_boundary_three :
    (ComposableArrows.mk₁ (homOfLE pathA_le_pathB) : (SSet.stasheffAssociahedron 3) _⦋1⦌) ∉
      (SSet.stasheffAssociahedronBoundary 3).obj (op ⦋1⦌) :=
  fun h => h rfl rfl fun _ hS => hS

/-- Characterisation: away from `(∅, [m])`, `ρ_{x,y}` is an isomorphism; e.g. `Map(univ, univ)`.
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
theorem cubeBoundaryMappingSpace_univ_univ :
    SSet.cubeBoundaryMappingSpace 1 Finset.univ Finset.univ = ⊤ := by
  ext U σ
  exact iff_of_true (fun hx => absurd hx (by decide)) trivial

/-- Characterisation: away from `(∅, [m])`, `ρ_{x,y}` is an isomorphism; e.g. `Map(∅, ∅)`.
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
theorem cubeBoundaryMappingSpace_empty_empty :
    SSet.cubeBoundaryMappingSpace 1 ∅ ∅ = ⊤ := by
  ext U σ
  exact iff_of_true (fun _ hy => absurd hy (by decide)) trivial

/-- Non-instance: `Map_{E_X}(y, x)` has no vertices.
Catalogue: ht-con-the-simplicially-enriched-category-e-x-associated-to-a-simpl. -/
theorem enrichedArrow_hom_true_false_isEmpty (X : SSet.{0}) :
    IsEmpty ((EnrichedCategory.Hom (V := SSet.{0}) (C := SSet.EnrichedArrow X) true false).obj
      (op ⦋0⦌)) :=
  ⟨fun ⟨_, h⟩ => by simp at h⟩

/-- `Map_{E_X}(x, y)` is `X`: for `X = ∅` it has no vertices.
Catalogue: ht-con-the-simplicially-enriched-category-e-x-associated-to-a-simpl. -/
theorem enrichedArrow_empty_hom_false_true_isEmpty :
    IsEmpty ((EnrichedCategory.Hom (V := SSet.{0})
      (C := SSet.EnrichedArrow ((⊥ : (𝟙_ SSet.{0}).Subcomplex) : SSet.{0})) false true).obj
      (op ⦋0⦌)) :=
  ⟨fun ⟨_, h⟩ => by simp at h⟩

/-- For `X = Δ⁰`, `Map_{E_X}(a, b)` has a vertex iff `a ≤ b`, as in `[1]`.
Catalogue: ht-con-the-simplicially-enriched-category-e-x-associated-to-a-simpl. -/
theorem enrichedArrow_point_nonempty_iff (a b : Bool) :
    Nonempty ((EnrichedCategory.Hom (V := SSet.{0}) (C := SSet.EnrichedArrow (𝟙_ SSet.{0})) a b).obj
      (op ⦋0⦌)) ↔ a ≤ b := by
  cases a <;> cases b
  · exact iff_of_true ⟨PUnit.unit⟩ (by decide)
  · exact iff_of_true ⟨PUnit.unit⟩ (by decide)
  · exact iff_of_false (fun ⟨⟨_, h⟩⟩ => by simp at h) (by decide)
  · exact iff_of_true ⟨PUnit.unit⟩ (by decide)

end AssociahedronSanity
