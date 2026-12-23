/-
An `A_k`-move is an `A_l`-move for smaller `l`: a far component is added to the clasper.
-/
import Canon.Clasper.AEquivalence
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.HeightSqueeze
import Canon.Lemmas.Clasper.Caterpillar
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.SphereEdge

/-!
# From `A_k`-moves to `A_l`-moves of lower degree

The `A`-degree of a graph clasper is the least number of disk-leaves and nodes of its
components.  Adding to an admissible graph clasper `G` for a link a connected component with
fewer disk-leaves and nodes, away from `G` and from the link and such that surgery on it moves
nothing outside a small box, lowers the `A`-degree and does not change the result of the surgery
on the link.  The component is the image of a model clasper in `ℝ × ℂ` under an embedding of
`ℝ × ℂ` onto a box in a star chart of `G`, at heights which an atlas with squeezed charts leaves
free (`Clasper.GraphClasper.IsSurgeryTube.exists_squeeze`).  The caterpillars are tame models of
every `A`-degree `l ≥ 1` (`Clasper.exists_isSurgeryMap_caterpillar`), so every `A_k`-move is an
`A_l`-move for `1 ≤ l ≤ k`, and `A_k`-equivalent links are `A_l`-equivalent.

## Main results

* `Clasper.GraphClasper.aDegree_sum_of_isConnected`, `isAdmissible_sum_of_isConnected`: the
  `A`-degree of the union of a connected graph clasper and a graph clasper of larger `A`-degree,
  and its admissibility.
* `Clasper.GraphClasper.IsSurgeryTube.exists_sum_map`: a component is added in a free box.
* `Clasper.GraphClasper.IsSurgeryMap.exists_lower_aDegree`: a far component is added.
* `Clasper.Link.IsAMove.of_model`: an `A_k`-move is an `A_l`-move, for the `A`-degree `l ≤ k` of
  a connected tame model clasper with a disk-leaf.
* `Clasper.Link.IsAMove.of_le`, `Clasper.Link.AEquivalent.of_le`: an `A_k`-move is an `A_l`-move
  and `A_k`-equivalence implies `A_l`-equivalence, for `1 ≤ l ≤ k`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Components and counts of a union of two separated families -/

section Count

/-- The number of the sets of two families, the first followed by the second, which lie in a
given set. -/
theorem ncard_setOf_append_subset {X : Type*} {m n : ℕ} (u : Fin m → Set X) (v : Fin n → Set X)
    (C : Set X) :
    {i | Fin.append u v i ⊆ C}.ncard = {i | u i ⊆ C}.ncard + {j | v j ⊆ C}.ncard := by
  have e : {i | Fin.append u v i ⊆ C} =
      Fin.castAdd n '' {i | u i ⊆ C} ∪ Fin.natAdd m '' {j | v j ⊆ C} := by
    ext i
    induction i using Fin.addCases with
    | left i =>
      constructor
      · intro h
        have h' : Fin.append u v (Fin.castAdd n i) ⊆ C := h
        rw [Fin.append_left] at h'
        exact Or.inl ⟨i, h', rfl⟩
      · rintro (⟨i', hi', e⟩ | ⟨j, -, e⟩)
        · rw [Fin.castAdd_injective _ _ e] at hi'
          show Fin.append u v (Fin.castAdd n i) ⊆ C
          rw [Fin.append_left]
          exact hi'
        · exact absurd e.symm (castAdd_ne_natAdd _ _)
    | right j =>
      constructor
      · intro h
        have h' : Fin.append u v (Fin.natAdd m j) ⊆ C := h
        rw [Fin.append_right] at h'
        exact Or.inr ⟨j, h', rfl⟩
      · rintro (⟨i, -, e⟩ | ⟨j', hj', e⟩)
        · exact absurd e (castAdd_ne_natAdd _ _)
        · rw [Fin.natAdd_injective _ _ e] at hj'
          show Fin.append u v (Fin.natAdd m j) ⊆ C
          rw [Fin.append_right]
          exact hj'
  have hdisj : Disjoint (Fin.castAdd n '' {i | u i ⊆ C}) (Fin.natAdd m '' {j | v j ⊆ C}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, -, rfl⟩ ⟨j, -, e⟩
    exact castAdd_ne_natAdd _ _ e.symm
  rw [e, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Fin.castAdd_injective _ _),
    Set.ncard_image_of_injective _ (Fin.natAdd_injective _ _)]

/-- No set of a family of nonempty subsets of `D` lies in a set disjoint from `D`. -/
theorem setOf_subset_eq_empty {X ι : Type*} (s : ι → Set X) {C D : Set X}
    (hs : ∀ i, (s i).Nonempty ∧ s i ⊆ D) (hCD : Disjoint C D) : {i | s i ⊆ C} = ∅ := by
  ext i
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hsub
  obtain ⟨y, hy⟩ := (hs i).1
  exact disjoint_left.1 hCD (hsub hy) ((hs i).2 hy)

variable {X : Type*} [TopologicalSpace X] {A B U V : Set X}

/-- The connected component of a point of `B` in the union of two sets `A` and `B` that are
separated by disjoint open sets is its connected component in `B`. -/
theorem connectedComponentIn_union_eq_right (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hAU : A ⊆ U) (hBV : B ⊆ V) {x : X} (hx : x ∈ B) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn B x := by
  apply Subset.antisymm
  · have hC : IsPreconnected (connectedComponentIn (A ∪ B) x) :=
      isPreconnected_connectedComponentIn
    have hsub : connectedComponentIn (A ∪ B) x ⊆ A ∪ B := connectedComponentIn_subset _ _
    have hxC : x ∈ connectedComponentIn (A ∪ B) x := mem_connectedComponentIn (Or.inr hx)
    have hCV : connectedComponentIn (A ∪ B) x ⊆ V :=
      hC.subset_right_of_subset_union hU hV hUV
        (hsub.trans (union_subset_union hAU hBV)) ⟨x, hxC, hBV hx⟩
    refine hC.subset_connectedComponentIn hxC fun y hy => ?_
    rcases hsub hy with h | h
    · exact absurd (hCV hy) (disjoint_left.1 hUV (hAU h))
    · exact h
  · exact connectedComponentIn_mono x subset_union_right

/-- In the union of a connected set `A` and a set `B`, separated by disjoint open sets, the
component of a point of `A` contains all the pieces in `A` and none of the pieces in `B`. -/
theorem componentADegree_append_left (hA : IsPreconnected A) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hAU : A ⊆ U) (hBV : B ⊆ V) {m₁ n₁ m₂ n₂ : ℕ}
    {dl₁ : Fin m₁ → Set X} {nd₁ : Fin n₁ → Set X} {dl₂ : Fin m₂ → Set X} {nd₂ : Fin n₂ → Set X}
    (h1 : ∀ d, dl₁ d ⊆ A) (h2 : ∀ v, nd₁ v ⊆ A) (h3 : ∀ d, (dl₂ d).Nonempty ∧ dl₂ d ⊆ B)
    (h4 : ∀ v, (nd₂ v).Nonempty ∧ nd₂ v ⊆ B) {x : X} (hx : x ∈ A) :
    componentADegree (A ∪ B) (Fin.append dl₁ dl₂) (Fin.append nd₁ nd₂) x = m₁ + n₁ := by
  have hAB : Disjoint A B := hUV.mono hAU hBV
  have e1 : {i | dl₁ i ⊆ A} = univ := eq_univ_of_forall h1
  have e2 : {i | nd₁ i ⊆ A} = univ := eq_univ_of_forall h2
  unfold componentADegree
  rw [connectedComponentIn_union_left hA hU hV hUV hAU hBV hx, ncard_setOf_append_subset,
    ncard_setOf_append_subset, setOf_subset_eq_empty dl₂ h3 hAB,
    setOf_subset_eq_empty nd₂ h4 hAB, e1, e2, ncard_empty, ncard_empty, ncard_univ, ncard_univ,
    Nat.card_fin, Nat.card_fin, add_zero, add_zero]

/-- In the union of two sets `A` and `B`, separated by disjoint open sets, the component of a
point of `B` contains the pieces which its component in `B` contains, and none of the pieces
in `A`. -/
theorem componentADegree_append_right (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hAU : A ⊆ U) (hBV : B ⊆ V) {m₁ n₁ m₂ n₂ : ℕ}
    {dl₁ : Fin m₁ → Set X} {nd₁ : Fin n₁ → Set X} (dl₂ : Fin m₂ → Set X) (nd₂ : Fin n₂ → Set X)
    (h1 : ∀ d, (dl₁ d).Nonempty ∧ dl₁ d ⊆ A) (h2 : ∀ v, (nd₁ v).Nonempty ∧ nd₁ v ⊆ A) {x : X}
    (hx : x ∈ B) :
    componentADegree (A ∪ B) (Fin.append dl₁ dl₂) (Fin.append nd₁ nd₂) x =
      componentADegree B dl₂ nd₂ x := by
  have hCA : Disjoint (connectedComponentIn B x) A :=
    (hUV.mono hAU hBV).symm.mono_left (connectedComponentIn_subset _ _)
  unfold componentADegree
  rw [connectedComponentIn_union_eq_right hU hV hUV hAU hBV hx, ncard_setOf_append_subset,
    ncard_setOf_append_subset, setOf_subset_eq_empty dl₁ h1 hCA,
    setOf_subset_eq_empty nd₁ h2 hCA, ncard_empty, ncard_empty, zero_add, zero_add]

end Count

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

variable {G₁ G₂ : GraphClasper o γ}
  (h : ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
    (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
    G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂)

/-- The union of a connected graph clasper with a disk-leaf and an admissible graph clasper is
admissible. -/
theorem isAdmissible_sum_of_isConnected (hconn : IsConnected G₁.carrier)
    (hdl : 0 < G₁.numDiskLeaves) (hadm : G₂.IsAdmissible) : (G₁.sum G₂ h).IsAdmissible := by
  obtain ⟨N₁, κ₁, N₂, κ₂, hκ₁, hκ₂, hd⟩ := id h
  intro x hx
  rw [carrier_sum] at hx ⊢
  show ∃ d : Fin (G₁.numDiskLeaves + G₂.numDiskLeaves),
    Fin.append G₁.diskLeaf G₂.diskLeaf d ⊆ connectedComponentIn (G₁.carrier ∪ G₂.carrier) x
  rcases hx with hx | hx
  · refine ⟨Fin.castAdd _ ⟨0, hdl⟩, ?_⟩
    rw [Fin.append_left, connectedComponentIn_union_left hconn.isPreconnected hκ₁.isOpen
      hκ₂.isOpen hd hκ₁.carrier_subset_tube hκ₂.carrier_subset_tube hx]
    exact G₁.diskLeaf_subset_carrier _
  · obtain ⟨d, hdsub⟩ := hadm x hx
    refine ⟨Fin.natAdd _ d, ?_⟩
    rw [Fin.append_right, connectedComponentIn_union_eq_right hκ₁.isOpen hκ₂.isOpen hd
      hκ₁.carrier_subset_tube hκ₂.carrier_subset_tube hx]
    exact hdsub

/-- The `A`-degree of the union of a connected graph clasper and a graph clasper of at least its
`A`-degree is the number of disk-leaves and nodes of the connected one. -/
theorem aDegree_sum_of_isConnected (hconn : IsConnected G₁.carrier)
    (hle : G₁.numDiskLeaves + G₁.numNodes ≤ G₂.aDegree) :
    (G₁.sum G₂ h).aDegree = G₁.numDiskLeaves + G₁.numNodes := by
  obtain ⟨N₁, κ₁, N₂, κ₂, hκ₁, hκ₂, hd⟩ := id h
  show sInf (componentADegree (G₁.sum G₂ h).carrier (Fin.append G₁.diskLeaf G₂.diskLeaf)
    (Fin.append G₁.node G₂.node) '' (G₁.sum G₂ h).carrier) = _
  rw [carrier_sum]
  have hl : ∀ x ∈ G₁.carrier, componentADegree (G₁.carrier ∪ G₂.carrier)
      (Fin.append G₁.diskLeaf G₂.diskLeaf) (Fin.append G₁.node G₂.node) x =
      G₁.numDiskLeaves + G₁.numNodes := fun x hx =>
    componentADegree_append_left hconn.isPreconnected hκ₁.isOpen hκ₂.isOpen hd
      hκ₁.carrier_subset_tube hκ₂.carrier_subset_tube G₁.diskLeaf_subset_carrier
      G₁.node_subset_carrier
      (fun d => ⟨G₂.diskLeaf_nonempty d, G₂.diskLeaf_subset_carrier d⟩)
      (fun v => ⟨G₂.node_nonempty v, G₂.node_subset_carrier v⟩) hx
  have hr : ∀ x ∈ G₂.carrier, componentADegree (G₁.carrier ∪ G₂.carrier)
      (Fin.append G₁.diskLeaf G₂.diskLeaf) (Fin.append G₁.node G₂.node) x =
      componentADegree G₂.carrier G₂.diskLeaf G₂.node x := fun x hx =>
    componentADegree_append_right hκ₁.isOpen hκ₂.isOpen hd hκ₁.carrier_subset_tube
      hκ₂.carrier_subset_tube G₂.diskLeaf G₂.node
      (fun d => ⟨G₁.diskLeaf_nonempty d, G₁.diskLeaf_subset_carrier d⟩)
      (fun v => ⟨G₁.node_nonempty v, G₁.node_subset_carrier v⟩) hx
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hmem : G₁.numDiskLeaves + G₁.numNodes ∈ componentADegree (G₁.carrier ∪ G₂.carrier)
      (Fin.append G₁.diskLeaf G₂.diskLeaf) (Fin.append G₁.node G₂.node) ''
      (G₁.carrier ∪ G₂.carrier) := ⟨x₀, Or.inl hx₀, hl x₀ hx₀⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro _ ⟨x, hx | hx, rfl⟩
  · rw [hl x hx]
  · rw [hr x hx]
    exact hle.trans (Nat.sInf_le (mem_image_of_mem _ hx))

/-- The union of two simple graph claspers is simple. -/
theorem isSimple_sum (h₁ : G₁.IsSimple) (h₂ : G₂.IsSimple) : (G₁.sum G₂ h).IsSimple := fun d => by
  show ∃ x, Fin.append G₁.diskLeaf G₂.diskLeaf d ∩ γ = {x}
  refine Fin.addCases (fun d => ?_) (fun d => ?_) d
  · rw [Fin.append_left]
    exact h₁ d
  · rw [Fin.append_right]
    exact h₂ d

/-- **A component in a free box.**  Let the map `f` realise surgery on the admissible graph clasper
`G` for `γ` along solid tori in the neighbourhood `N`, and let `j` embed the model space `ℝ × ℂ`
away from `N`.  Let `T` be a connected graph clasper in the model space, for the part of `γ` there,
with at least one disk-leaf, with no more disk-leaves and nodes than the `A`-degree of `G`, and with
a map which realises surgery on it.  Then `G` and the image of `T` are an admissible graph clasper
for `γ` whose `A`-degree is the number of disk-leaves and nodes of `T`, simple if both are, and the
two maps together realise surgery on it. -/
theorem IsSurgeryTube.exists_sum_map [T2Space M] {G : GraphClasper o γ} {N : Set M}
    {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube N κ) {f : M → M} {K : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p) (hex : IsTubeExchange o κ ν f)
    (hadm : G.IsAdmissible) {A : Set (ℝ × ℂ)}
    {T : GraphClasper
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) A}
    {fT : ℝ × ℂ → ℝ × ℂ} (hT : T.IsSurgeryMap fT) (hconn : IsConnected T.carrier)
    (hdl : 0 < T.numDiskLeaves) (hle : T.numDiskLeaves + T.numNodes ≤ G.aDegree)
    {j : ℝ × ℂ → M} (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ j) (hjinj : Injective j)
    (hjor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o j)
    (hjint : ∀ x, j x ∈ I.interior M) (hjN : ∀ x, j x ∉ N) (hjγ : ∀ x, j x ∈ γ ↔ x ∈ A) :
    ∃ G' : GraphClasper o γ, G'.IsSurgeryMap (f ∘ extend j (j ∘ fT) id) ∧ G'.IsAdmissible ∧
      G'.aDegree = T.numDiskLeaves + T.numNodes ∧ (T.IsSimple → G.IsSimple → G'.IsSimple) := by
  have hfin : Module.finrank ℝ E = 3 :=
    (T.map o γ j hj hjinj hjor hjint hjγ).finrank_eq_three_of_constituent
      (Sum.inr (Sum.inl ⟨0, hdl⟩))
  have hfd : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨NT, κT, νT, hκT, ⟨KT, hKT, hKTN, hfKT⟩, hexT⟩ :=
    isSurgeryMap_iff_exists_isTubeExchange.1 hT
  have hκT' := hκT.map (o' := o) (γ' := γ) hj hjinj hjor hjint hjγ
  have hexT' := hexT.map hκT.isCompact_tubeCores.isClosed hKT hfKT hj hjinj hjor
  have hd : Disjoint (j '' NT) N := by
    rw [disjoint_left]
    rintro _ ⟨x, -, rfl⟩ hx
    exact hjN x hx
  have hfT' : ∀ p, p ∉ j '' KT → extend j (j ∘ fT) id p = p := by
    intro y hy
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      have hq : q ∉ KT := fun hq => hy ⟨q, hq, rfl⟩
      rw [hjinj.extend_apply, Function.comp_apply, hfKT q hq]
    · exact extend_apply' _ _ _ hyr
  have hconn' : IsConnected (T.map o γ j hj hjinj hjor hjint hjγ).carrier := by
    rw [carrier_map]
    exact hconn.image _ hj.continuous.continuousOn
  exact ⟨(T.map o γ j hj hjinj hjor hjint hjγ).sum G ⟨_, _, _, _, hκT', hκ, hd⟩,
    isSurgeryMap_sum _ hκT' hκ hd (hKT.image hj.continuous) (image_mono hKTN) hfT' hK hKN hfK
      hexT' hex,
    isAdmissible_sum_of_isConnected _ hconn' hdl hadm,
    aDegree_sum_of_isConnected _ hconn' hle, fun h₁ h₂ =>
      isSimple_sum _ (h₁.map hj hjinj hjor hjint hjγ) h₂⟩

/-- **A far component of lower `A`-degree.**  Let the map `f` realise surgery on the admissible
graph clasper `G` for `γ` in a Hausdorff manifold, and let `T` be a connected graph clasper in
the model space `ℝ × ℂ`, for the empty set, with at least one disk-leaf, with no more disk-leaves
and nodes than the `A`-degree of `G`, and with a map which realises surgery on it.  Then there
are an admissible graph clasper `G'` for `γ` whose `A`-degree is the number of disk-leaves and
nodes of `T`, and a map which realises surgery on `G'` and agrees with `f` on `γ`. -/
theorem IsSurgeryMap.exists_lower_aDegree [T2Space M] {G : GraphClasper o γ} {f : M → M}
    (hf : G.IsSurgeryMap f) (hadm : G.IsAdmissible)
    {T : GraphClasper
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))} {fT : ℝ × ℂ → ℝ × ℂ} (hT : T.IsSurgeryMap fT)
    (hconn : IsConnected T.carrier) (hdl : 0 < T.numDiskLeaves)
    (hle : T.numDiskLeaves + T.numNodes ≤ G.aDegree) :
    ∃ (G' : GraphClasper o γ) (f' : M → M), G'.IsSurgeryMap f' ∧ G'.IsAdmissible ∧
      G'.aDegree = T.numDiskLeaves + T.numNodes ∧ ∀ p ∈ γ, f' p = f p := by
  -- a disk-leaf of `G`
  have hne : G.carrier.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have h0 : G.aDegree = 0 := by
      unfold aDegree minComponentADegree
      rw [hempty, image_empty, Nat.sInf_empty]
    omega
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨d₀, -⟩ := hadm x₀ hx₀
  obtain ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hfK⟩, hex⟩ := isSurgeryMap_iff_exists_isTubeExchange.1 hf
  obtain ⟨N', j, hκ', hKN', hj, hjinj, hjor, hjint, hjN', hjγ⟩ :=
    hκ.exists_squeeze hK hKN (Sum.inr (Sum.inl d₀))
  -- the model in the free box
  obtain ⟨G', hf', hadm', hdeg', -⟩ := hκ'.exists_sum_map hK hKN' hfK hex hadm hT hconn hdl hle hj
    hjinj hjor hjint hjN' fun x => iff_of_false (hjγ x) (notMem_empty x)
  refine ⟨G', _, hf', hadm', hdeg', fun p hp => ?_⟩
  show f (extend j (j ∘ fT) id p) = f p
  rw [extend_apply' _ _ _ fun ⟨q, hq⟩ => hjγ q (hq ▸ hp)]
  rfl

end GraphClasper

/-! ### Moves -/

namespace Link

variable {a c : ℕ} {P : Fin a × Bool → M}

/-- **An `A_k`-move is an `A_l`-move for the `A`-degree `l ≤ k` of a model.**  Let `T` be a
connected graph clasper in the model space `ℝ × ℂ`, for the empty set, with at least one
disk-leaf and with a map which realises surgery on it, and let `l` be the number of its
disk-leaves and nodes.  In a Hausdorff manifold two links related by an `A_k`-move with `l ≤ k`
are related by an `A_l`-move: a copy of `T` is added to the clasper of the move, far from it and
from the link. -/
theorem IsAMove.of_model [T2Space M] {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsAMove o k γ')
    {T : GraphClasper
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))} {fT : ℝ × ℂ → ℝ × ℂ} (hT : T.IsSurgeryMap fT)
    (hconn : IsConnected T.carrier) (hdl : 0 < T.numDiskLeaves)
    (hle : T.numDiskLeaves + T.numNodes ≤ k) :
    γ.IsAMove o (T.numDiskLeaves + T.numNodes) γ' := by
  obtain ⟨G, γ₁, hadm, rfl, ⟨f, hf, harc, hcirc⟩, heq⟩ := h
  obtain ⟨G', f', hf', hadm', hdeg', hγ⟩ := hf.exists_lower_aDegree hadm hT hconn hdl hle
  exact ⟨G', γ₁, hadm', hdeg', ⟨f', hf',
    fun i t => (harc i t).trans (hγ _ (γ.arc_mem_carrier i t)).symm,
    fun j s => (hcirc j s).trans (hγ _ (γ.circle_mem_carrier j s)).symm⟩, heq⟩

/-- **An `A_k`-move is an `A_l`-move for `1 ≤ l ≤ k`.**  In a Hausdorff manifold two links
related by an `A_k`-move are related by an `A_l`-move for every `l` with `1 ≤ l ≤ k`: a
caterpillar whose disk-leaves and nodes are `l` in all is added to the clasper of the move, far
from it and from the link. -/
theorem IsAMove.of_le [T2Space M] {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) {γ γ' : Link I M P c}
    (h : γ.IsAMove o k γ') : γ.IsAMove o l γ' := by
  obtain ⟨T, fT, hT, hconn, hdl, rfl⟩ := exists_isSurgeryMap_caterpillar l hl
  exact h.of_model hT hconn hdl hlk

/-- In a Hausdorff manifold `A_k`-equivalent links are `A_l`-equivalent for `1 ≤ l ≤ k`. -/
theorem AEquivalent.of_le [T2Space M] {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    {γ γ' : Link I M P c} (h : γ.AEquivalent o k γ') : γ.AEquivalent o l γ' :=
  Relation.EqvGen.mono (fun _ _ hr => Or.imp (fun hm => hm.of_le hl hlk) id hr) _ _ h

end Link

end Clasper
