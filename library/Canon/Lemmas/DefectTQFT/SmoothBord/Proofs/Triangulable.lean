/-
Decorated bordisms of dimension at most three and their ends have triangulations.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.DecoratedBook
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Books
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.PointStrata
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenSimplex
import Canon.Lemmas.DefectTQFT.SmoothBord.Triangulation
import Canon.Lemmas.OrientedStratified.PointStrata

/-!
# Triangulations of decorated manifolds and bordisms

A decorated manifold of dimension at most two, and a decorated bordism of dimension at most three,
has a triangulation with constant labels on the open simplices.  At the ends of a bordism it refines
given complexes that triangulate them, and near the point strata it is a cone.

## Main definition

* `TriangulationB.IsLinearOn T j a`: the triangulation `T` refines a complex that triangulates a
  part of the space.

## Main results

* `DefectTQFT.DecoratedClosed.exists_triangulation`
* `DefectTQFT.DecoratedBord.exists_triangulation`
-/

open Set Function Topology Filter Metric OrientedStratified OrientedStratified.Stratification
open AbstractSimplicialComplex SignedModel

noncomputable section

universe u v

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type v} {K : StratifiedComplex L c}

/-- A space that is triangulated by a labelled complex has a triangulation with the same coordinates
and constant labels on the open simplices. -/
theorem exists_triangulationB {X : Type*} [TopologicalSpace X] [CompactSpace X] {h : K.Space ≃ₜ X}
    {k : X → Σ i, L i} (hk : ∀ x, K.labelAt x = some (k (h x))) :
    ∃ (T : TriangulationB X) (e : Fin T.numVertices ↪ ℕ), (∀ v, v ∈ range e ↔ v ∈ K.vertexFinset) ∧
      (∀ x i, (T.toHomeomorph.symm x).1 i = (h.symm x).1 (e i)) ∧
        T.InStrata fun l => {x | k x = l} := by
  let e := K.vertexFinset.orderEmbOfFin rfl
  have hr (v) : v ∈ range e ↔ v ∈ K.vertexFinset := by
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
  have hsum (f : ℕ → ℝ) : ∑ i, f (e i) = ∑ v ∈ K.vertexFinset, f v :=
    Finset.sum_orderEmbOfFin rfl f
  let φ (x : X) (i) : ℝ := (h.symm x).1 (e i)
  have hφ : Continuous φ := continuous_pi fun i => (continuous_apply (e i)).comp
    (continuous_subtype_val.comp h.symm.continuous)
  have hout {x : K.Space} {v : ℕ} (hv : v ∉ range e) : x.1 v = 0 :=
    x.2.2.1 v fun h => hv ((hr v).2 h)
  have hinj : Injective φ := fun x y hxy => h.symm.injective (Subtype.ext (funext fun v => by
    by_cases hv : v ∈ range e
    · obtain ⟨i, rfl⟩ := hv
      exact congrFun hxy i
    · rw [hout hv, hout hv]))
  have hmem (x) : φ x ∈ stdSimplex ℝ _ :=
    ⟨fun i => (h.symm x).2.1 _, (hsum _).trans (h.symm x).2.2.2.2⟩
  have hface (x : X) (y) (hy : y ∈ stdSimplex ℝ _) (hxy : ∀ i, φ x i = 0 → y i = 0) :
      y ∈ range φ := by
    have hw (i) : extend e y 0 (e i) = y i := e.injective.extend_apply _ _ _
    have hw0 {v} (hv : v ∉ range e) : extend e y 0 v = 0 := extend_apply' _ _ _ hv
    have hsup : K.support (extend e y 0) ⊆ K.support (h.symm x).1 := fun v hv => by
      obtain ⟨hv, hv0⟩ := Finset.mem_filter.1 hv
      obtain ⟨i, rfl⟩ := (hr v).2 hv
      exact Finset.mem_filter.2 ⟨hv, fun h0 => hv0 ((hw i).trans (hxy i h0))⟩
    have hne : (K.support (extend e y 0)).Nonempty := by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.2.trans_ne one_ne_zero)
      exact ⟨e i, Finset.mem_filter.2 ⟨(hr _).1 ⟨i, rfl⟩, fun h0 => hi ((hw i).symm.trans h0)⟩⟩
    refine ⟨h ⟨extend e y 0, fun v => ?_, fun v hv => hw0 fun hv' => hv ((hr v).1 hv'),
      K.isSome_of_subset (h.symm x).2.2.2.1 hsup hne, ?_⟩, funext fun i => ?_⟩
    · by_cases hv : v ∈ range e
      · obtain ⟨i, rfl⟩ := hv
        exact (hy.1 i).trans_eq (hw i).symm
      · exact (hw0 hv).ge
    · rw [← hsum, Finset.sum_congr rfl fun i _ => hw i, hy.2]
    · exact (congrArg (fun x : K.Space => x.1 (e i)) (h.symm_apply_apply _)).trans (hw i)
  have hvertex (i) : ∃ x, φ x i ≠ 0 := by
    refine ⟨h ⟨_, single_mem_points (K.finite_vertices.mem_toFinset.1 ((hr (e i)).1 ⟨i, rfl⟩))⟩, ?_⟩
    simp [φ]
  obtain ⟨K', g, hg⟩ := TriangulationB.exists_of_coordinates hφ hinj hmem hface hvertex
  let T := TriangulationB.ofHomeomorph K' g
  refine ⟨T, e.toEmbedding, hr, fun x i => congrFun (hg x) i, fun s hs => ?_⟩
  obtain ⟨z, hz⟩ := T.exists_mem_openSimplex hs
  refine ⟨k z, fun x hx => Option.some_injective _ ?_⟩
  have hl (x) : K.label (K.support (h.symm x).1) = some (k x) :=
    (hk _).trans (congrArg (some ∘ k) (h.apply_symm_apply x))
  refine (hl x).symm.trans ((congrArg K.label (Finset.filter_congr fun v hv => ?_)).trans (hl z))
  obtain ⟨i, rfl⟩ := (hr v).2 hv
  exact (iff_of_eq (congrArg (· ≠ 0) (congrFun (hg x) i).symm)).trans
    ((T.mem_openSimplex_iff.1 hx i).symm.trans ((T.mem_openSimplex_iff.1 hz i).trans
      (iff_of_eq (congrArg (· ≠ 0) (congrFun (hg z) i)))))

/-- The part of `X` that `j` embeds is a union of open simplices of the triangulation `T`, and the
coordinates of its triangulation `a` by the complex `K` are linear in those of `T`. -/
def _root_.TriangulationB.IsLinearOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : TriangulationB X) (j : Y → X) (a : K.Space ≃ₜ Y) : Prop :=
  (T.InStrata fun p => {x | (x ∈ range j) = p}) ∧ ∃ w : Fin T.numVertices → ℕ → ℝ,
    ∀ y, (a.symm y).1 = Fintype.linearCombination ℝ w (T.toHomeomorph.symm (j y)).1

/-- A triangulation is linear on the parts whose triangulations it refines. -/
theorem _root_.TriangulationB.Refines.isLinearOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : TriangulationB X} {T' : TriangulationB Y} {j : Y → X}
    {a : K.Space ≃ₜ Y} (h : TriangulationB.Refines j T T')
    (hj : Injective j) {e : Fin T'.numVertices ↪ ℕ} (he : ∀ v, v ∈ range e ↔ v ∈ K.vertexFinset)
    (ha : ∀ y i, (T'.toHomeomorph.symm y).1 i = (a.symm y).1 (e i)) : T.IsLinearOn j a := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun s hs => ?_, fun v => extend e (w v) 0, fun y => funext fun v => ?_⟩
  · rcases hw s hs with h | ⟨s', -, h⟩
    · exact ⟨False, fun x hx => eq_false (h x hx)⟩
    · exact ⟨True, fun x hx => eq_true ((h x hx).imp fun y hy => hy.1)⟩
  · obtain ⟨s, hs, hys⟩ := Canon.exists_mem_openSimplex (K := T.complex)
      (T.toHomeomorph.symm (j y)).2
    rcases hw s hs with h | ⟨s', -, h⟩
    · exact (h _ hys ⟨y, rfl⟩).elim
    obtain ⟨y', hy, -, hyw⟩ := h _ hys
    obtain rfl := hj hy
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    by_cases hv : v ∈ range e
    · obtain ⟨i, rfl⟩ := hv
      rw [← ha, hyw, Fintype.linearCombination_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun u _ => congrArg _ (e.injective.extend_apply _ _ _).symm
    · rw [(a.symm y').2.2.1 v fun h => hv ((he v).2 h)]
      exact (Finset.sum_eq_zero fun u _ => by
        rw [Pi.smul_apply, extend_apply' _ _ _ hv, Pi.zero_apply, smul_zero]).symm

end StratifiedComplex

end DefectTQFT

namespace OrientedStratified.LabelledBord

variable {Λ : Type v} {n : ℕ} {X Y : LabelledClosed.{u} Λ n}

/-- Triangulations of the two ends of a labelled bordism give one of its boundary. -/
theorem exists_triangulation_boundary (B : LabelledBord X Y) {TX : TriangulationB X.carrier}
    {TY : TriangulationB Y.carrier} (hX : TX.InStrata fun l => {x | X.label x = l})
    (hY : TY.InStrata fun l => {y | Y.label y = l}) :
    ∃ (TE : TriangulationB ↥B.strat.interiorᶜ) (i : X.carrier → ↥B.strat.interiorᶜ)
      (j : Y.carrier → ↥B.strat.interiorᶜ), (TE.InStrata fun l => {x | B.label x = l}) ∧
        (∀ x, (i x).1 = B.inCollar.toFun (x, halfLineZero)) ∧
        (∀ y, (j y).1 = B.outCollar.toFun (y, halfLineZero)) ∧
        TriangulationB.Refines i TE TX ∧ TriangulationB.Refines j TE TY := by
  have := B.strat.t2Space
  let Φ : X.carrier ⊕ Y.carrier → ↥B.strat.interiorᶜ :=
    Sum.elim (fun x => ⟨_, B.boundary_eq.superset (Or.inl ⟨x, rfl⟩)⟩)
      fun y => ⟨_, B.boundary_eq.superset (Or.inr ⟨y, rfl⟩)⟩
  have hΦ : Continuous Φ := by
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact (B.inCollar.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
    · exact (B.outCollar.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
  have hΦb : Bijective Φ := by
    constructor
    · rintro (x | y) (x' | y') h
      · exact congrArg Sum.inl (congrArg Prod.fst (B.inCollar.injective (congrArg Subtype.val h)))
      · exact (disjoint_left.1 B.disjoint_range ⟨_, rfl⟩ ⟨_, (congrArg Subtype.val h).symm⟩).elim
      · exact (disjoint_left.1 B.disjoint_range ⟨_, rfl⟩ ⟨_, congrArg Subtype.val h⟩).elim
      · exact congrArg Sum.inr (congrArg Prod.fst (B.outCollar.injective (congrArg Subtype.val h)))
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := B.boundary_eq.subset hx
      exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]
  let e : X.carrier ⊕ Y.carrier ≃ₜ ↥B.strat.interiorᶜ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb) hΦ
  refine ⟨_, fun x => Φ (.inl x), fun y => Φ (.inr y), .trans_homeomorph e (.sum ?_ ?_),
    fun x => rfl, fun y => rfl,
    (TriangulationB.refines_inl (T₂ := TY)).trans_homeomorph (e' := .refl _) e,
    (TriangulationB.refines_inr (T₁ := TX)).trans_homeomorph (e' := .refl _) e⟩
  · exact fun s hs => (hX s hs).imp fun l hl x hx => (B.label_in (x, halfLineZero)).trans (hl x hx)
  · exact fun s hs => (hY s hs).imp fun l hl y hy => (B.label_out (y, halfLineZero)).trans (hl y hy)

end OrientedStratified.LabelledBord

namespace DefectTQFT

variable {n : ℕ} {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}

/-- A filtration is closed if near each point the lower steps are closed. -/
theorem isClosed_of_eventually {X : Type*} [TopologicalSpace X] {F : ℕ → Set X} (hF : Monotone F)
    {n : ℕ} (hn : F n = univ) (h : ∀ x j, x ∈ stratumOf F j → ∀ᶠ y in 𝓝 x, ∀ i < j, y ∉ F i)
    (i : ℕ) : IsClosed (F i) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  classical
  have hex : ∃ j, x ∈ F j := ⟨n, hn ▸ trivial⟩
  have hi : i < Nat.find hex := not_le.1 fun hle => hx (hF hle (Nat.find_spec hex))
  exact (h x _ ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩).mono fun y hy => hy i hi

/-- A decorated closed manifold is filtered by closed sets. -/
theorem DecoratedClosed.isClosed_skeleton (M : DecoratedClosed F) (i : ℕ) :
    IsClosed (M.strat.skeleton i) :=
  isClosed_of_eventually M.strat.monotone M.strat.skeleton_top
    (fun x j hj => (M.isProductAt x j hj).2.1) i

/-- A decorated bordism is filtered by closed sets. -/
theorem DecoratedBord.isClosed_skeleton {M N : DecoratedClosed F} (B : DecoratedBord M N) (i : ℕ) :
    IsClosed (B.strat.skeleton i) := by
  refine isClosed_of_eventually B.strat.monotone B.strat.skeleton_top (fun x j hj => ?_) i
  have hend (M : DecoratedClosed F) (y : M.carrier) (t : (Ici 0 : Set ℝ)) :
      IsProductFiltrationAt M.strat.prodHalf.skeleton (y, t) :=
    IsProductFiltrationAt.prod (fun j hj => (M.isProductAt y j hj).2) t
  by_cases hi : x ∈ B.strat.interior
  · exact (B.isProductAt hi j hj).2.1
  · rcases B.boundary_eq.subset hi with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ((hend M y _).map B.inCollar.isOpenEmbedding
        (fun j p => (B.inCollar.isOrientedIsoAt p).2.1.self_of_nhds j) j hj).1
    · exact ((hend N y _).map B.outCollar.isOpenEmbedding
        (fun j p => (B.outCollar.isOrientedIsoAt p).2.1.self_of_nhds j) j hj).1

/-- A point stratum of a decorated bordism is the cone point of a neighbourhood that the adjacency
maps allow. -/
theorem DecoratedBord.exists_cone {M N : DecoratedClosed F} (B : DecoratedBord M N) {x : B.carrier}
    (hx : x ∈ B.strat.skeleton 0) : ∃ (a : L 0) (ε : ℤˣ)
      (S : modelledSpheres ((adjacencyLevel n).models F.1)) (f : Euc (n + 1) → B.carrier),
        Quot.mk _ S = F.2.1 a ε ∧ IsOpenEmbedding f ∧ f 0 = x ∧
          ∀ y, (S.1.cone a ε).toHalf.IsOrientedIsoAt B.strat f y ∧
            B.label (f y) = (S.1.cone a ε).label y := by
  have hi : x ∈ B.strat.interior := by
    by_contra hi
    rcases B.boundary_eq.subset hi with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ((B.inCollar.isOrientedIsoAt _).2.1.self_of_nhds 0).1 hx
    · exact ((B.outCollar.isOrientedIsoAt _).2.1.self_of_nhds 0).1 hx
  obtain ⟨_, ⟨T, ⟨T', -, rfl⟩ | ⟨a, ε, S, hS, rfl⟩, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := B.isLabelledAt x hi
  · exact (((h y).1.2.1.self_of_nhds 0).1 hx).elim
  · obtain rfl : y = 0 := ((h y).1.2.1.self_of_nhds 0).1 hx
    exact ⟨a, ε, S, f, hS, hf, rfl, h⟩

/-- A decorated bordism has finitely many point strata. -/
theorem DecoratedBord.finite_skeleton_zero {M N : DecoratedClosed F} (B : DecoratedBord M N) :
    (B.strat.skeleton 0).Finite := by
  refine (B.isClosed_skeleton 0).isCompact.finite ⟨discreteTopology_subtype_iff'.2 fun x hx => ?_⟩
  obtain ⟨a, ε, S, f, -, hf, rfl, h⟩ := B.exists_cone hx
  refine ⟨range f, hf.isOpen_range, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, rfl⟩, hx⟩)⟩
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  exact congrArg f (((h y).1.2.1.self_of_nhds 0).1 hy)

/-- Labels that are constant along the strata are constant on the open simplices of a triangulation
if these lie in strata. -/
theorem _root_.TriangulationB.InStrata.label {X : Type} {Λ : Type*} [TopologicalSpace X]
    {F : ℕ → Set X} {k : X → Λ} {T : TriangulationB X} (hT : T.InStrata (disjointed F))
    (hk : ∀ j, ∀ x ∈ stratumOf F j, ∀ᶠ y in 𝓝[stratumOf F j] x, k y = k x) :
    T.InStrata fun l => {x | k x = l} := fun s hs => by
  obtain ⟨j, hj⟩ := hT s hs
  obtain ⟨z, hz⟩ := T.exists_mem_openSimplex hs
  refine ⟨k z, fun x hx => ?_⟩
  let _ : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  have hcont : ContinuousOn k (disjointed F j) := fun x hx => by
    rw [Canon.disjointed_eq_stratumOf] at hx ⊢
    exact continuousWithinAt_const.congr_of_eventuallyEq (hk j x hx) rfl
  exact (T.isPreconnected_openSimplex hs).constant (hcont.mono fun x hx => hj x hx) hx hz

/-- **Triangulating decorated manifolds.**  A decorated manifold of dimension at most two has a
triangulation with constant labels on the open simplices. -/
theorem DecoratedClosed.exists_triangulation (hn : n ≤ 2) (X : DecoratedClosed F) :
    ∃ T : TriangulationB X.carrier, T.InStrata fun l => {x | X.label x = l} := by
  have := X.strat.t2Space
  obtain ⟨T, hT⟩ := CutOpen.exists_triangulation_of_books_without_ends (by omega)
    X.strat.monotone X.isClosed_skeleton fun x => X.isBookAt fun i _ => by omega
  exact ⟨T, hT.label fun j x => X.eventually_label_eq⟩

/-- **Triangulating decorated bordisms.**  A decorated bordism of dimension at most three, the ends
of which are triangulated by labelled complexes, has a triangulation with constant labels on the
open simplices that refines them at the ends and is a cone near the point strata. -/
theorem DecoratedBord.exists_triangulation (hn : n ≤ 2) {X Y : DecoratedClosed F}
    (B : DecoratedBord X Y) {c : ℕ} {K K' : StratifiedComplex L c}
    {a : K.Space ≃ₜ X.carrier} (ha : ∀ x, K.labelAt x = some (X.label (a x)))
    {b : K'.Space ≃ₜ Y.carrier} (hb : ∀ y, K'.labelAt y = some (Y.label (b y))) :
    ∃ T : TriangulationB B.carrier, (T.InStrata fun l => {x | B.label x = l}) ∧
      T.IsLinearOn (fun x => B.inCollar.toFun (x, halfLineZero)) a ∧
      T.IsLinearOn (fun y => B.outCollar.toFun (y, halfLineZero)) b ∧
      ∀ x ∈ B.strat.skeleton 0, ∃ (a : L 0) (ε : ℤˣ)
        (S : modelledSpheres ((adjacencyLevel n).models F.1)) (f : Euc (n + 1) → B.carrier),
        Quot.mk _ S = F.2.1 a ε ∧ IsOpenEmbedding f ∧ f 0 = x ∧
          (∀ y, (S.1.cone a ε).toHalf.IsOrientedIsoAt B.strat f y ∧
            B.label (f y) = (S.1.cone a ε).label y) ∧
          ∃ r : ℝ, 0 < r ∧ T.IsRadial fun v => f (r • v) := by
  obtain ⟨TX, i, hi, hai, hX⟩ := StratifiedComplex.exists_triangulationB ha
  obtain ⟨TY, j, hj, hbj, hY⟩ := StratifiedComplex.exists_triangulationB hb
  obtain ⟨TE, iX, iY, hTE, hiX, hiY, hTX, hTY⟩ := B.exists_triangulation_boundary hX hY
  have := B.finite_skeleton_zero.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (B.strat.skeleton 0)
  choose l ε S f hS hf hf0 hfi using fun x : B.strat.skeleton 0 => B.exists_cone x.2
  have := B.strat.t2Space
  have hmodel (x y j) : f x y ∈ B.strat.skeleton j ↔ y ∈ coneSkeleton (S x).1.skeleton j :=
    (hfi x y).1.2.1.self_of_nhds j
  have hsphere (x θ) : CutOpen.IsBookAt ∅ (S x).1.skeleton n θ := by
    obtain ⟨T, hT, g, hg, ⟨y, rfl⟩, h⟩ := (S x).2.2.2.2 θ
    exact (isBookAt_of_mem_models hT fun i _ => by omega).map hg (fun _ => Iff.rfl) fun j z =>
      (h z).1.2.1.self_of_nhds j
  have hbook (x) (hx : ∀ i, x ≠ f (e.symm i) 0) :
      CutOpen.IsBookAt B.strat.interiorᶜ B.strat.skeleton (n + 1) x := by
    refine B.isBookAt fun i hi => ?_
    rcases i.eq_zero_or_pos with rfl | h
    · refine (hx (e ⟨x, hi⟩) ?_).elim
      rw [hf0, e.symm_apply_apply]
    · omega
  have hTE' : TE.InStrata fun j => (↑) ⁻¹' disjointed B.strat.skeleton j := fun s hs => by
    obtain ⟨l, hl⟩ := hTE s hs
    refine ⟨l.1, fun x hx => (Canon.disjointed_eq_stratumOf _).ge ?_⟩
    exact (show B.label x = l from hl x hx) ▸ B.mem_stratum x
  obtain ⟨T, hT, hTS, hTr⟩ := CutOpen.exists_triangulation_of_cones hn
    (f := fun i => f (e.symm i))
    B.strat.isOpen_interior.isClosed_compl B.strat.monotone B.isClosed_skeleton (fun i => hf _)
    (fun i y => not_not.2 ((mem_interior_iff_of_isOrientedIsoAt (hfi _ y).1).2
      (mem_interior_toHalf _ y)))
    (fun i j h => e.symm.injective (Subtype.ext (by simpa only [hf0] using h)))
    (fun i j y => hmodel _ y j) (fun i => hsphere _) hbook TE hTE'
  have hX := hT.trans hTX Subtype.val_injective
  have hY := hT.trans hTY Subtype.val_injective
  rw [show Subtype.val ∘ iX = _ from funext hiX] at hX
  rw [show Subtype.val ∘ iY = _ from funext hiY] at hY
  refine ⟨T, hTS.label fun j x => B.eventually_label_eq,
    hX.isLinearOn (fun x y h => congrArg Prod.fst (B.inCollar.injective h)) hi hai,
    hY.isLinearOn (fun x y h => congrArg Prod.fst (B.outCollar.injective h)) hj hbj, fun x hx => ?_⟩
  have := hTr (e ⟨x, hx⟩)
  rw [e.symm_apply_apply] at this
  exact ⟨_, _, _, _, hS _, hf _, hf0 _, hfi ⟨x, hx⟩, this⟩

end DefectTQFT
