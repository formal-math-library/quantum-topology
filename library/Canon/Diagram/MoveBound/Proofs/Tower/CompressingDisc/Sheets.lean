/-
Discs in the tetrahedra of a double cover of a triangulation, seen below.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Simplicial
import Canon.Bridge.Proofs.SmithConjecture.Core.EquivariantFilling
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.VertexVector

/-!
# Two sheets of a triangulation

The vertices of a double cover of a triangulation lie over those of the triangulation in two
sheets, and two vertices of one tetrahedron lie in sheets that differ by a value of their images.
Adding the weights over each vertex carries each tetrahedron of the cover onto the one below and
elementary discs to elementary discs.  So a set on which it is one to one that meets the
tetrahedra upstairs in elementary discs has an image that meets those below in elementary discs,
at most twice as many of each type.

## Main definitions

* `LowDimensionalTopology.Tower.IsSheeted`: the two sheets.
* `LowDimensionalTopology.Tower.sheetSum`: adding the weights over each vertex.

## Main results

* `LowDimensionalTopology.Tower.exists_discs_sheetSum`: the discs below.
-/

open Set
open Canon Canon.TetraComplex SmithConjecture.Engine

noncomputable section

namespace LowDimensionalTopology.Tower

section Complex

variable {V' V : Type*} [LinearOrder V'] [LinearOrder V] {K' : TetraComplex V'}
  {K : TetraComplex V} {σ : Equiv.Perm V'} {b : V' → V} {sheet : V' → ZMod 2}
  {c : V → V → ZMod 2} {s s' : Finset V'}

/-- The complex `K'` lies over `K` in two sheets, which `σ` exchanges. -/
structure IsSheeted (K' : TetraComplex V') (K : TetraComplex V) (σ : Equiv.Perm V') (b : V' → V)
    (sheet : V' → ZMod 2) (c : V → V → ZMod 2) : Prop where
  ext : ∀ i j, b i = b j → sheet i = sheet j → i = j
  base_apply : ∀ i, b (σ i) = b i
  sheet_apply : ∀ i, sheet (σ i) = sheet i + 1
  sheet_add : ∀ s ∈ K'.tets, ∀ i ∈ s, ∀ j ∈ s, sheet i + sheet j = c (b i) (b j)
  image_mem : ∀ s ∈ K'.tets, s.image b ∈ K.tets
  exists_lift : ∀ t ∈ K.tets, ∃ s ∈ K'.tets, s.image b = t
  strictMonoOn : ∀ s ∈ K'.tets, StrictMonoOn b s
  simplicial : IsSimplicial K' σ

namespace IsSheeted

variable (h : IsSheeted K' K σ b sheet c)
include h

/-- The exchange of the sheets is an involution. -/
theorem apply_apply (i : V') : σ (σ i) = i :=
  h.ext _ _ (by rw [h.base_apply, h.base_apply])
    (by rw [h.sheet_apply, h.sheet_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero])

/-- The exchange of the sheets has square one. -/
theorem mul_self : σ * σ = 1 := Equiv.ext h.apply_apply

/-- No vertex is its own partner. -/
theorem apply_ne (i : V') : σ i ≠ i := fun e => by
  have := h.sheet_apply i
  rw [e] at this
  exact one_ne_zero (add_eq_left.1 this.symm)

/-- A vertex over the image of another is that vertex or its partner. -/
theorem eq_or_eq_apply {i j : V'} (e : b i = b j) : j = i ∨ j = σ i := by
  rcases (by decide : ∀ p q : ZMod 2, q = p ∨ q = p + 1) (sheet i) (sheet j) with e' | e'
  · exact Or.inl (h.ext _ _ e.symm e')
  · exact Or.inr (h.ext _ _ (by rw [h.base_apply, e]) (by rw [h.sheet_apply, e']))

/-- Over one tetrahedron the sheets of vertices follow from those of one. -/
theorem eq_or_eq_image {A A' : Finset V'} (hs : s ∈ K'.tets) (hA : A ⊆ s) (hs' : s' ∈ K'.tets)
    (hA' : A' ⊆ s') (e : A.image b = A'.image b) : A' = A ∨ A' = A.image σ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact Or.inl (Finset.image_eq_empty.1 (e.symm.trans (Finset.image_empty b)))
  have key : ∀ {t : Finset V'} {B : Finset V'}, t ∈ K'.tets → B ⊆ t → u ∈ B →
      A.image b = B.image b → B = A := fun {t B} ht hB huB e => by
    have step : ∀ {t₁ t₂ : Finset V'} {A₁ A₂ : Finset V'}, t₁ ∈ K'.tets → A₁ ⊆ t₁ → u ∈ A₁ →
        t₂ ∈ K'.tets → A₂ ⊆ t₂ → u ∈ A₂ → A₁.image b ⊆ A₂.image b → A₁ ⊆ A₂ :=
      fun {t₁ t₂ A₁ A₂} h₁ hA₁ hu₁ h₂ hA₂ hu₂ hsub i hi => by
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem b hi))
        have ei := h.sheet_add _ h₁ u (hA₁ hu₁) i (hA₁ hi)
        have ej := h.sheet_add _ h₂ u (hA₂ hu₂) j (hA₂ hj)
        rw [hji, ← ei] at ej
        rwa [← h.ext j i hji (add_left_cancel ej)]
    exact Finset.Subset.antisymm (step ht hB huB hs hA hu e.ge) (step hs hA hu ht hB huB e.le)
  obtain ⟨u', hu', e'⟩ := Finset.mem_image.1 (e.le (Finset.mem_image_of_mem b hu))
  rcases h.eq_or_eq_apply e'.symm with rfl | rfl
  · exact Or.inl (key hs' hA' hu' e)
  · refine Or.inr ?_
    have := key (h.simplicial.map_mem s' hs') (Finset.image_subset_image hA')
      (Finset.mem_image.2 ⟨_, hu', h.apply_apply u⟩)
      (e.trans (by simp [Finset.image_image, Function.comp_def, h.base_apply]))
    rw [← this, Finset.image_image]
    simp [Function.comp_def, h.apply_apply]

/-- The two lifts of a tetrahedron have no common vertex. -/
theorem disjoint_image (hs : s ∈ K'.tets) : Disjoint s (s.image σ) :=
  Finset.disjoint_left.2 fun i hi hi' => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi'
    exact h.apply_ne j ((h.strictMonoOn s hs).injOn hi hj (h.base_apply j))

/-- The cover has at most twice as many tetrahedra. -/
theorem card_tets_le : K'.tets.card ≤ 2 * K.tets.card :=
  Finset.card_le_mul_card_image_of_maps_to (f := fun s => s.image b) (fun s hs => h.image_mem s hs)
    2 fun t _ => by
      rcases ({s ∈ K'.tets | s.image b = t} : Finset _).eq_empty_or_nonempty with e | ⟨s, hs⟩
      · simp [e]
      obtain ⟨hs, hst⟩ := Finset.mem_filter.1 hs
      refine (Finset.card_le_card (t := {s, s.image σ}) fun s' hs' => ?_).trans Finset.card_le_two
      obtain ⟨hs', hst'⟩ := Finset.mem_filter.1 hs'
      simpa using h.eq_or_eq_image hs subset_rfl hs' subset_rfl (hst.trans hst'.symm)

end IsSheeted

variable [Fintype V'] [Fintype V]

/-- The weights added over each vertex below. -/
def sheetSum (b : V' → V) (x : V' → ℝ) (j : V) : ℝ := ∑ i with b i = j, x i

omit [LinearOrder V'] [Fintype V] in
/-- Adding the weights over the vertices below is continuous. -/
theorem continuous_sheetSum : Continuous (sheetSum b) :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ => continuous_apply i

omit [LinearOrder V'] in
/-- The sums at a point of a tetrahedron lie in the tetrahedron below. -/
theorem sheetSum_mem {x : V' → ℝ} (hx : x ∈ closedSimplex s) :
    sheetSum b x ∈ closedSimplex (s.image b) := by
  refine ⟨⟨fun j => Finset.sum_nonneg fun i _ => hx.1.1 i, ?_⟩, fun j hj =>
    Finset.sum_eq_zero fun i hi => hx.2 i fun his =>
      hj (Finset.mem_image.2 ⟨i, his, (Finset.mem_filter.1 hi).2⟩)⟩
  rw [← hx.1.2]
  exact Finset.sum_fiberwise Finset.univ b x

namespace IsSheeted

variable (h : IsSheeted K' K σ b sheet c) {x x' : V' → ℝ}
include h

omit [Fintype V] in
/-- Exchanging the sheets keeps the sums. -/
theorem sheetSum_permCoord (x : V' → ℝ) : sheetSum b (permCoord σ x) = sheetSum b x := by
  funext j
  refine Finset.sum_equiv σ.symm (fun i => ?_) fun i _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs => rw [← σ.apply_symm_apply i, h.base_apply]

omit [Fintype V] in
/-- Over a vertex of a tetrahedron only its weight is added. -/
theorem sheetSum_apply (hs : s ∈ K'.tets) (hx : x ∈ closedSimplex s) {i : V'} (hi : i ∈ s) :
    sheetSum b x (b i) = x i :=
  Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩) fun j hj hji => by
    by_contra hne
    exact hji ((h.strictMonoOn s hs).injOn (by_contra fun hjs => hne (hx.2 j hjs)) hi
      (Finset.mem_filter.1 hj).2)

/-- On a tetrahedron, a part of the boundary is seen below. -/
theorem sheetSum_mem_iff (hs : s ∈ K'.tets) (hx : x ∈ closedSimplex s) {t : Finset V} :
    sheetSum b x ∈ closedSimplex t ↔ x ∈ closedSimplex {i ∈ s | b i ∈ t} := by
  constructor
  · refine fun ht => ⟨hx.1, fun i hi => ?_⟩
    by_cases his : i ∈ s
    · rw [← h.sheetSum_apply hs hx his]
      exact ht.2 _ fun hit => hi (Finset.mem_filter.2 ⟨his, hit⟩)
    · exact hx.2 i his
  · exact fun hx' => closedSimplex_mono (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact (Finset.mem_filter.1 hi).2) (sheetSum_mem hx')

/-- A point below is the sum of one in each tetrahedron over its own. -/
theorem exists_sheetSum_eq (hs : s ∈ K'.tets) {y : V → ℝ} (hy : y ∈ closedSimplex (s.image b)) :
    ∃ x ∈ closedSimplex s, sheetSum b x = y := by
  have hx : (fun i => if i ∈ s then y (b i) else 0) ∈ closedSimplex s := by
    refine ⟨⟨fun i => by dsimp only; split_ifs <;> [exact hy.1.1 _; exact le_rfl], ?_⟩,
      fun i hi => if_neg hi⟩
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_image (h.strictMonoOn s hs).injOn,
      ← hy.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hy.2 j hj
  refine ⟨_, hx, funext fun j => ?_⟩
  by_cases hj : j ∈ s.image b
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact (h.sheetSum_apply hs hx hi).trans (if_pos hi)
  · rw [hy.2 j hj]
    exact (sheetSum_mem hx).2 j hj

omit [Fintype V] in
/-- Points with equal sums differ by an exchange of the sheets. -/
theorem eq_or_eq_permCoord (hs : s ∈ K'.tets) (hx : x ∈ closedSimplex s) (hs' : s' ∈ K'.tets)
    (hx' : x' ∈ closedSimplex s') (e : sheetSum b x = sheetSum b x') :
    x' = x ∨ x' = permCoord σ x := by
  classical
  have hmem : ∀ {s : Finset V'} {x : V' → ℝ}, x ∈ closedSimplex s → ∀ i, x i ≠ 0 → i ∈ s :=
    fun hx i hi => by_contra fun h => hi (hx.2 i h)
  have himg : ∀ {s : Finset V'} {x : V' → ℝ}, s ∈ K'.tets → x ∈ closedSimplex s →
      ∀ j, j ∈ ({i ∈ s | x i ≠ 0} : Finset V').image b ↔ sheetSum b x j ≠ 0 := by
    intro s x hs hx j
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      rw [h.sheetSum_apply hs hx (Finset.mem_filter.1 hi).1]
      exact (Finset.mem_filter.1 hi).2
    · obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hmem hx i hi0, hi0⟩,
        (Finset.mem_filter.1 hi).2⟩
  have hA : ({i ∈ s | x i ≠ 0} : Finset V').image b = ({i ∈ s' | x' i ≠ 0} : Finset V').image b :=
    Finset.ext fun j => by rw [himg hs hx, himg hs' hx', e]
  have hval : ∀ {y : V' → ℝ} {t : Finset V'}, t ∈ K'.tets → y ∈ closedSimplex t →
      sheetSum b x = sheetSum b y → ({i ∈ t | y i ≠ 0} : Finset V') = {i ∈ s | x i ≠ 0} →
        y = x := by
    intro y t ht hy e' eA
    funext i
    by_cases hi : i ∈ ({i ∈ s | x i ≠ 0} : Finset V')
    · rw [← h.sheetSum_apply hs hx (Finset.mem_filter.1 hi).1,
        ← h.sheetSum_apply ht hy (Finset.mem_filter.1 (eA.ge hi)).1, e']
    · have hy0 : y i = 0 := by_contra fun h0 =>
        hi (eA.le (Finset.mem_filter.2 ⟨hmem hy i h0, h0⟩))
      rw [hy0, eq_comm]
      exact by_contra fun h0 => hi (Finset.mem_filter.2 ⟨hmem hx i h0, h0⟩)
  rcases h.eq_or_eq_image hs (Finset.filter_subset _ _) hs' (Finset.filter_subset _ _) hA with
    eA | eA
  · exact Or.inl (hval hs' hx' e eA)
  · refine Or.inr ?_
    have hy : permCoord σ x' ∈ closedSimplex (s'.image σ) := by
      refine ⟨⟨fun v => hx'.1.1 _, (Equiv.sum_comp σ.symm x').trans hx'.1.2⟩, fun v hv => ?_⟩
      exact hx'.2 _ fun hm => hv (Finset.mem_image.2 ⟨_, hm, σ.apply_symm_apply v⟩)
    have := hval (h.simplicial.map_mem s' hs') hy (by rw [h.sheetSum_permCoord, e]) (by
      refine Finset.ext fun i => ?_
      have hsy : σ.symm i = σ i := σ.symm_apply_eq.2 (h.apply_apply i).symm
      have hpc : permCoord σ x' i = x' (σ i) := congrArg x' hsy
      have h1 : σ i ∈ ({i ∈ s' | x' i ≠ 0} : Finset V') ↔
          σ i ∈ ({i ∈ s | x i ≠ 0} : Finset V').image σ := by rw [eA]
      rw [σ.injective.mem_finset_image] at h1
      rw [← h1, Finset.mem_filter, Finset.mem_filter, hpc,
        show i ∈ s'.image σ ↔ σ i ∈ s' from ⟨fun hi => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
          rwa [h.apply_apply], fun hi => Finset.mem_image.2 ⟨_, hi, h.apply_apply i⟩⟩])
    rw [← this]
    funext i
    show x' i = x' (σ.symm (σ.symm i))
    rw [show σ.symm (σ.symm i) = i from
      σ.symm_apply_eq.2 (σ.symm_apply_eq.2 (h.apply_apply i).symm)]

end IsSheeted

end Complex

section Triangulation

variable {M' M : Type*} [TopologicalSpace M'] [TopologicalSpace M] {T' : Canon.Triangulation M'}
  {T : Canon.Triangulation M} {σ : Equiv.Perm (Fin T'.numVertices)}
  {b : Fin T'.numVertices → Fin T.numVertices} {sheet : Fin T'.numVertices → ZMod 2}
  {c : Fin T.numVertices → Fin T.numVertices → ZMod 2}

namespace IsSheeted

variable (h : IsSheeted T'.tetraComplex T.tetraComplex σ b sheet c)
include h

/-- The type of disc below a type of disc. -/
def pushType (τ : T'.NormalDiscType) : T.NormalDiscType :=
  ⟨(τ.tetrahedron.image b, τ.part.image b), h.image_mem _ τ.2.1,
    Finset.image_subset_image τ.2.2.1, by
      have hinj := (h.strictMonoOn _ τ.2.1).injOn
      show (τ.part.image b).card = 1 ∨ ((τ.part.image b).card = 2 ∧
        ∃ a ∈ τ.part.image b, ∀ j ∈ τ.tetrahedron.image b, a ≤ j)
      have hsub : τ.part ⊆ τ.tetrahedron := τ.2.2.1
      rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 hsub))]
      refine τ.2.2.2.imp id (And.imp id ?_)
      rintro ⟨a, ha, hle⟩
      refine ⟨b a, Finset.mem_image_of_mem b ha, fun j hj => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact (h.strictMonoOn _ τ.2.1).monotoneOn (τ.2.2.1 ha) hi (hle i hi)⟩

/-- Elementary discs go to elementary discs. -/
theorem isElementaryDisc_image {τ : T'.NormalDiscType} {E : Set (Fin T'.numVertices → ℝ)}
    (hE : T'.IsElementaryDisc τ E) : T.IsElementaryDisc (h.pushType τ) (sheetSum b '' E) := by
  classical
  obtain ⟨g, hg, rfl⟩ := hE
  let s := τ.tetrahedron
  have hs : s ∈ T'.tetraComplex.tets := τ.2.1
  let f : closedSimplex s → closedSimplex (s.image b) :=
    fun x => ⟨sheetSum b x.1, sheetSum_mem x.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y e => Subtype.ext (funext fun i => ?_), fun y => ?_⟩
    · by_cases hi : i ∈ s
      · rw [← h.sheetSum_apply hs x.2 hi, ← h.sheetSum_apply hs y.2 hi]
        exact congrFun (congrArg Subtype.val e) _
      · rw [x.2.2 i hi, y.2.2 i hi]
    · obtain ⟨x, hx, e⟩ := h.exists_sheetSum_eq hs y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have : CompactSpace (closedSimplex s) := isCompact_iff_compactSpace.1
    ((isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s) fun _ hx => hx.1)
  let e : closedSimplex s ≃ₜ closedSimplex (s.image b) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
      ((continuous_sheetSum.comp continuous_subtype_val).subtype_mk _)
  have he : ∀ x, (e x).1 = sheetSum b x.1 := fun x => rfl
  refine ⟨e.symm.trans (g.trans e), fun t ht y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    show (e (g (e.symm (e x)))).1 ∈ closedSimplex t ↔ (e x).1 ∈ closedSimplex t
    rw [e.symm_apply_apply, he, he, h.sheetSum_mem_iff hs (g x).2, h.sheetSum_mem_iff hs x.2]
    exact hg _ (Finset.filter_subset (fun i => b i ∈ t) _) x
  · have hsum : ∀ x : closedSimplex s, ∑ v ∈ τ.part.image b, (e x).1 v = ∑ v ∈ τ.part, x.1 v :=
      fun x => (Finset.sum_image ((h.strictMonoOn _ hs).injOn.mono τ.2.2.1)).trans
        (Finset.sum_congr rfl fun i hi => h.sheetSum_apply hs x.2 (τ.2.2.1 hi))
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, (hsum x).trans hx,
        congrArg (fun z => (e (g z)).1) (e.symm_apply_apply x)⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨_, ⟨x, (hsum x).symm.trans hy, rfl⟩,
        (congrArg (fun z => (e (g z)).1) (e.symm_apply_apply x)).symm⟩

end IsSheeted

/-- **The discs below.**  A set that meets the tetrahedra upstairs in elementary discs, at most
`N` of each type, and on which adding the sheets is one to one, has an image that meets the
tetrahedra below in elementary discs, at most `2 * N` of each type. -/
theorem exists_discs_sheetSum (h : IsSheeted T'.tetraComplex T.tetraComplex σ b sheet c)
    {v : T'.NormalDiscType → ℕ} {N : ℕ} (hN : ∀ τ, v τ ≤ N) {A : Set (Fin T'.numVertices → ℝ)}
    (hA : ∀ x ∈ A, ∃ s ∈ T'.tetraComplex.tets, x ∈ closedSimplex s) (hinj : InjOn (sheetSum b) A)
    (hdiscs : ∀ s ∈ T'.simplicesOfDim 3,
      ∃ E : (Σ d : {d : T'.NormalDiscType // d.tetrahedron = s}, Fin (v d.1)) →
          Set (Fin T'.numVertices → ℝ),
        (∀ i, T'.IsElementaryDisc i.1.1 (E i)) ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
        ⋃ i, E i = A ∩ closedSimplex s) :
    ∃ w : T.NormalDiscType → ℕ, (∀ τ, w τ ≤ 2 * N) ∧ ∀ t ∈ T.simplicesOfDim 3,
      ∃ E : (Σ d : {d : T.NormalDiscType // d.tetrahedron = t}, Fin (w d.1)) →
          Set (Fin T.numVertices → ℝ),
        (∀ i, T.IsElementaryDisc i.1.1 (E i)) ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
        ⋃ i, E i = sheetSum b '' A ∩ closedSimplex t := by
  classical
  choose E hEd hEp hEU using hdiscs
  let w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℕ := fun t U =>
    ∑ τ : T'.NormalDiscType with τ.tetrahedron.image b = t ∧ τ.part.image b = U, v τ
  refine ⟨Canon.Triangulation.onDiscTypes w, fun d => ?_, fun t ht => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ N fun τ _ => hN τ).trans (Nat.mul_le_mul ?_ le_rfl)
    set S : Finset T'.NormalDiscType :=
      {τ | τ.tetrahedron.image b = d.tetrahedron ∧ τ.part.image b = d.part}
    rcases S.eq_empty_or_nonempty with e | ⟨τ₀, hτ₀⟩
    · simp [e]
    refine (Finset.card_le_card_of_injOn (t := {τ₀.tetrahedron, τ₀.tetrahedron.image σ})
      (fun τ => τ.tetrahedron) (fun τ hτ => ?_) fun τ₁ h₁ τ₂ h₂ e₁₂ => ?_).trans Finset.card_le_two
    · exact Finset.mem_insert.2 ((h.eq_or_eq_image τ₀.2.1 subset_rfl τ.2.1 subset_rfl
        ((Finset.mem_filter.1 hτ₀).2.1.trans (Finset.mem_filter.1 hτ).2.1.symm)).imp id
          Finset.mem_singleton.2)
    · have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).2.2.trans
        (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).2.2.symm
      have hsub : τ₂.part ⊆ τ₁.tetrahedron := τ₂.2.2.1.trans e₁₂.ge
      refine Subtype.ext (Prod.ext e₁₂ (Finset.ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩))
      · obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (e'.le (Finset.mem_image_of_mem b hi))
        exact (h.strictMonoOn _ τ₁.2.1).injOn (hsub hj) (τ₁.2.2.1 hi) hji ▸ hj
      · obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (e'.ge (Finset.mem_image_of_mem b hi))
        exact (h.strictMonoOn _ τ₁.2.1).injOn (τ₁.2.2.1 hj) (hsub hi) hji ▸ hj
  -- the discs upstairs over the tetrahedron
  let up : (Σ τ : T'.NormalDiscType, Fin (v τ)) → Set (Fin T'.numVertices → ℝ) := fun j =>
    E j.1.tetrahedron j.1.2.1 ⟨⟨j.1, rfl⟩, j.2⟩
  have hup : ∀ j, up j ⊆ A ∩ closedSimplex j.1.tetrahedron := fun j =>
    (subset_iUnion (E _ j.1.2.1) ⟨⟨j.1, rfl⟩, j.2⟩).trans (hEU _ j.1.2.1).subset
  let C : Finset (Σ τ : T'.NormalDiscType, Fin (v τ)) :=
    ({τ | τ.tetrahedron.image b = t} : Finset T'.NormalDiscType).sigma fun _ => Finset.univ
  have hC : ∀ {j}, j ∈ C ↔ j.1.tetrahedron.image b = t := fun {j} => by simp [C]
  obtain ⟨E', hd', hp', hU'⟩ := Canon.Triangulation.exists_discs_of_finset (v := w) C
    (fun j => j.1.part.image b) (fun j => sheetSum b '' up j)
    (fun j hj => hC.1 hj ▸ (h.pushType j.1).part_mem_discParts)
    (fun U _ => by
      have e : ({j ∈ C | j.1.part.image b = U} : Finset _) =
          ({τ | τ.tetrahedron.image b = t ∧ τ.part.image b = U} :
            Finset T'.NormalDiscType).sigma fun _ => Finset.univ := by
        ext j
        simp [C]
      rw [e, Finset.card_sigma]
      simp [w])
    (fun j hj d hd hdU => by
      rw [show d = h.pushType j.1 from Subtype.ext (Prod.ext (hd.trans (hC.1 hj).symm) hdU)]
      exact h.isElementaryDisc_image (hEd _ j.1.2.1 ⟨⟨j.1, rfl⟩, j.2⟩))
    (fun j hj j' hj' hne => by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
      obtain ⟨hxA, hxs⟩ := hup j hx
      obtain ⟨hxA', hxs'⟩ := hup j' hx'
      obtain rfl := hinj hxA' hxA e
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (hxs.1.2.symm ▸ one_ne_zero : ∑ i, x' i ≠ 0)
      obtain ⟨τ, k⟩ := j
      obtain ⟨τ', k'⟩ := j'
      have hi : i₀ ∈ τ.tetrahedron := by_contra fun hn => hi₀ (hxs.2 _ hn)
      have hi' : i₀ ∈ τ'.tetrahedron := by_contra fun hn => hi₀ (hxs'.2 _ hn)
      have htet : τ'.tetrahedron = τ.tetrahedron :=
        (h.eq_or_eq_image τ.2.1 subset_rfl τ'.2.1 subset_rfl
          ((hC.1 hj).trans (hC.1 hj').symm)).resolve_right fun e' =>
            Finset.disjoint_left.1 (h.disjoint_image τ.2.1) hi (e' ▸ hi')
      have key : ∀ s (hs : s ∈ T'.simplicesOfDim 3) (hτ' : τ'.tetrahedron = s),
          E _ τ'.2.1 ⟨⟨τ', rfl⟩, k'⟩ = E s hs ⟨⟨τ', hτ'⟩, k'⟩ := by
        rintro _ hs rfl
        rfl
      change x' ∈ E _ τ'.2.1 ⟨⟨τ', rfl⟩, k'⟩ at hx'
      rw [key _ τ.2.1 htet] at hx'
      refine Set.disjoint_left.1 (hEp _ τ.2.1 fun e' => hne ?_) hx hx'
      obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e'
      obtain rfl : τ = τ' := congrArg Subtype.val e₁
      exact congrArg (Sigma.mk τ) (eq_of_heq e₂)) ht
  refine ⟨E', hd', hp', hU'.trans (Subset.antisymm (iUnion₂_subset fun j hj => ?_) ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxA, hxs⟩ := hup j hx
    exact ⟨mem_image_of_mem _ hxA, hC.1 hj ▸ sheetSum_mem hxs⟩
  · rintro _ ⟨⟨x, hxA, rfl⟩, hxt⟩
    obtain ⟨s₀, hs₀, rfl⟩ := h.exists_lift t ht
    obtain ⟨s₁, hs₁, hxs₁⟩ := hA x hxA
    obtain ⟨y, hy, hyx⟩ := h.exists_sheetSum_eq hs₀ hxt
    obtain ⟨s, hs, hst, hxs⟩ : ∃ s ∈ T'.tetraComplex.tets, s.image b = s₀.image b ∧
        x ∈ closedSimplex s := by
      rcases h.eq_or_eq_permCoord hs₀ hy hs₁ hxs₁ hyx with rfl | rfl
      · exact ⟨s₀, hs₀, rfl, hy⟩
      · exact ⟨_, h.simplicial.map_mem _ hs₀,
          by simp [Finset.image_image, Function.comp_def, h.base_apply],
          ⟨⟨fun v => hy.1.1 _, (Equiv.sum_comp σ.symm y).trans hy.1.2⟩, fun v hv =>
            hy.2 _ fun hm => hv (Finset.mem_image.2 ⟨_, hm, σ.apply_symm_apply v⟩)⟩⟩
    obtain ⟨⟨⟨τ, hτ⟩, k⟩, hk⟩ := mem_iUnion.1 ((hEU s hs).ge ⟨hxA, hxs⟩)
    subst hτ
    exact mem_iUnion₂.2 ⟨⟨τ, k⟩, hC.2 hst, x, hk, rfl⟩

end Triangulation

end LowDimensionalTopology.Tower
