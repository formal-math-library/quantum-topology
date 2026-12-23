/-
Filtered spaces are triangulated from one dimension to the next.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Completion
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Extension
import Canon.Lemmas.Triangulation.CurveExtension
import Canon.Lemmas.Triangulation.Proofs.SurfaceExtension

/-!
# Triangulating a filtered space

Let a compact space `X` be filtered by closed subsets `F 0 ⊆ F 1 ⊆ …` and let `E` be a triangulated
closed part of it.  If each `F (k + 1) ∪ E` is a manifold of dimension `k + 1` off `F k ∪ E`, with
half spaces as the sides of `F k ∪ E`, then `X` has a triangulation that refines the one of `E`,
with each open simplex in one stratum.

## Main definition

* `Canon.HasStrataSides F E k`: half spaces of dimension `k + 1` are the sides of `F k ∪ E`.

## Main results

* `Canon.extendsOverManifolds`: triangulations extend from the boundary up to dimension three.
* `Canon.exists_triangulation_of_filtration`: the triangulation of a filtered space.
-/

open Set Filter Topology AbstractSimplicialComplex

namespace Canon

/-- Triangulations extend from the boundary over compact manifolds of dimension at most three. -/
theorem extendsOverManifolds {d : ℕ} [NeZero d] (hd : d ≤ 3) : ExtendsOverManifolds d := by
  intro X Y _ _ _ hX TY j hj hjb
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by
    have := NeZero.ne d
    lia
  · obtain ⟨T, e, -, h⟩ := TriangulationB.exists_curve_extension hX TY hj hjb
    exact ⟨T, e, h⟩
  · obtain ⟨T, e, -, h⟩ := TriangulationB.exists_surface_extension hX TY hj hjb
    exact ⟨T, e, h⟩
  · obtain ⟨-, -, T, e, -, -, h⟩ :=
      ShortProofs.TuraevViroExtended.exists_triangulation_extending hX TY hj hjb
    exact ⟨T, e, h⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Finitely many more points, isolated from `A`, are further vertices. -/
theorem exists_refines_of_finite {A : Set X} (hA : IsClosed A) (hAc : Aᶜ.Finite)
    (TA : TriangulationB A) : ∃ T : TriangulationB X, TriangulationB.Refines Subtype.val T TA := by
  classical
  have := hAc.to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat ↥Aᶜ
  let c (a : A) : Fin TA.numVertices → ℝ := (TA.toHomeomorph.symm a).1
  let φ (x : X) : (Fin 1 → ℝ) × (Fin TA.numVertices → ℝ) :=
    if hx : x ∈ A then (0, c ⟨x, hx⟩) else (fun _ => g ⟨x, hx⟩ + 1, 0)
  have hφA (a : A) : φ a = (0, c a) := dif_pos a.2
  have hφAc (x : ↥Aᶜ) : φ x = (fun _ => (g x : ℝ) + 1, 0) := dif_neg x.2
  have hne (x : ↥Aᶜ) : (φ x).1 ≠ 0 := fun h => by
    have := congrFun ((congrArg Prod.fst (hφAc x)).symm.trans h) 0
    exact (Nat.cast_add_one_pos (g x)).ne' this
  have hφ0 (x : X) (hx : (φ x).1 = 0) : x ∈ A := by_contra fun h => hne ⟨x, h⟩ hx
  have hcont : Continuous φ := by
    have hAo : IsOpen A := isClosed_compl_iff.1 hAc.isClosed
    have h1 : ContinuousOn φ A := continuousOn_iff_continuous_domRestrict.2 <|
      (continuous_const.prodMk (continuous_subtype_val.comp TA.toHomeomorph.symm.continuous)).congr
        fun a => (hφA a).symm
    have h2 : ContinuousOn φ Aᶜ :=
      continuousOn_iff_continuous_domRestrict.2 continuous_of_discreteTopology
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ A
    · exact h1.continuousAt (hAo.mem_nhds hx)
    · exact h2.continuousAt (hA.isOpen_compl.mem_nhds hx)
  have hinj : Function.Injective φ := by
    intro x y hxy
    by_cases hx : (φ x).1 = 0
    · have h := (hφA ⟨x, hφ0 x hx⟩).symm.trans (hxy.trans (hφA ⟨y, hφ0 y (hxy ▸ hx)⟩))
      exact congrArg Subtype.val
        (TA.toHomeomorph.symm.injective (Subtype.ext (congrArg Prod.snd h)))
    · have hA' (a : A) : (φ a).1 = 0 := congrArg Prod.fst (hφA a)
      have h := (hφAc ⟨x, fun h => hx (hA' ⟨x, h⟩)⟩).symm.trans
        (hxy.trans (hφAc ⟨y, fun h => hx (hxy ▸ hA' ⟨y, h⟩)⟩))
      have h' := add_right_cancel (congrFun (congrArg Prod.fst h) 0)
      exact congrArg Subtype.val (hg (Nat.cast_injective h'))
  refine exists_refines_of_embedding (hcont.isClosedEmbedding hinj).isEmbedding ?_ hφA hφ0
  have hr : range φ = (⋃ s : TA.faces, (fun y => (0, y)) '' closedFace s.1) ∪ ⋃ x : ↥Aᶜ, {φ x} := by
    refine Subset.antisymm ?_ (union_subset (iUnion_subset ?_) (iUnion_subset fun x => ?_))
    · rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ A
      · obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (TA.toHomeomorph.symm ⟨x, hx⟩).2
        exact Or.inl (mem_iUnion.2 ⟨⟨s, hs⟩, _, h, (hφA ⟨x, hx⟩).symm⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨x, hx⟩, rfl⟩)
    · rintro s _ ⟨y, hy, rfl⟩
      refine ⟨TA.toHomeomorph ⟨y, mem_iUnion₂.2 ⟨s, s.2, hy⟩⟩, (hφA _).trans ?_⟩
      exact congrArg (Prod.mk 0) (congrArg Subtype.val (TA.toHomeomorph.symm_apply_apply _))
    · exact singleton_subset_iff.2 (mem_range_self _)
  rw [hr]
  refine FurtherTheory.SmoothTriangulation.isCompactPolyhedron_union
    (GluingSpines.isCompactPolyhedron_iUnion fun s => ?_)
    (GluingSpines.isCompactPolyhedron_iUnion fun x => ?_)
  · exact FurtherTheory.SmoothTriangulation.isCompactPolyhedron_image
      (isCompactPolyhedron_closedFace s.1) (by fun_prop) (PiecewiseLinear.isAffineSelectionOn_affine
        (LinearMap.inr ℝ (Fin 1 → ℝ) (Fin TA.numVertices → ℝ)).toAffineMap _)
      fun y _ y' _ h => congrArg Prod.snd h
  · exact convexHull_singleton (𝕜 := ℝ) (φ x) ▸
      GluingSpines.isCompactPolyhedron_convexHull (finite_singleton _)

omit [CompactSpace X] [T2Space X] in
/-- A triangulation of `C` that refines one of its part `B` has its open simplices in strata when
the part does and the complement is a part of one stratum. -/
theorem exists_refines_inclusion {B C : Set X} (hBC : B ⊆ C) {σ σ' : Type*} {S : σ → Set X}
    {S' : σ' → Set X} (hC : ∃ i, C \ B ⊆ S' i) (hS : ∀ i, ∃ i', S i ⊆ S' i') {TB : TriangulationB B}
    (hTB : TB.InStrata fun i => (↑) ⁻¹' S i)
    (h : ∀ TA : TriangulationB {x : C | (x : X) ∈ B}, (TA.InStrata fun i => {x | (x.1 : X) ∈ S i}) →
      ∃ T : TriangulationB C, TriangulationB.Refines Subtype.val T TA) :
    ∃ T : TriangulationB C, TriangulationB.Refines (inclusion hBC) T TB ∧
      T.InStrata fun i => (↑) ⁻¹' S' i := by
  let e := (IsEmbedding.inclusion hBC).toHomeomorph.trans (.setCongr (range_inclusion hBC))
  have he (y) : ((e.symm y : B) : X) = y.1 :=
    congrArg (fun y : {x : C | (x : X) ∈ B} => (y.1 : X)) (e.apply_symm_apply y)
  obtain ⟨T, hT⟩ := h (.ofHomeomorph TB.complex (TB.toHomeomorph.trans e)) fun s hs =>
    (hTB s hs).imp fun i hi x hx => mem_of_eq_of_mem (s := S i) (he x).symm (hi _ hx)
  have hT' : TriangulationB.Refines (inclusion hBC) T TB := hT.trans_homeomorph (.refl _)
  refine ⟨T, hT', fun s hs => ?_⟩
  obtain ⟨w, hw⟩ := hT'
  rcases hw s hs with h | ⟨s', hs', h⟩
  · exact hC.imp fun i hi x hx => hi ⟨x.2, fun hB => h x hx ⟨⟨x, hB⟩, rfl⟩⟩
  · obtain ⟨i, hi⟩ := hTB s' hs'
    refine (hS i).imp fun i' hi' x hx => hi' ?_
    obtain ⟨y, rfl, hy, -⟩ := h x hx
    exact hi y hy

/-- The strata of a space filtered by `F` that make up `F k ∪ E`: those of `E`, and those of
dimension at most `k` off `E`. -/
def sideStratum (F : ℕ → Set X) (E : Set X) (k : ℕ) : ℕ ⊕ Fin (k + 1) → Set X
  | .inl j => disjointed F j ∩ E
  | .inr j => disjointed F j \ E

/-- The part `F (k + 1) ∪ E` of a filtered space is a manifold of dimension `k + 1` off `F k ∪ E`,
which has half spaces as its sides. -/
def HasStrataSides (F : ℕ → Set X) (E : Set X) (k : ℕ) : Prop :=
  CutOpen.HasSides {x : ↥(F (k + 1) ∪ E) | (x : X) ∈ F k ∪ E} (fun i => (↑) ⁻¹' sideStratum F E k i)
      {h : EuclideanHalfSpace (k + 1) | h.1 0 = 0} ∧
    ∀ x : ↥(F (k + 1) ∪ E), (x : X) ∉ F k ∪ E →
      ∃ Φ : OpenPartialHomeomorph ↥(F (k + 1) ∪ E) (EuclideanSpace ℝ (Fin (k + 1))), x ∈ Φ.source

/-- **Triangulating a filtered space.** Let `F 0 ⊆ F 1 ⊆ …` be closed subsets of a compact space `X`
that is the union of `F n`, where `n ≤ 3`, and a closed part `E`.  If `F 0` has finitely many points
off `E` and each `F (k + 1) ∪ E` is a manifold off `F k ∪ E` with half spaces as sides, then each
triangulation of `E` with its open simplices in strata is refined by one of `X`. -/
theorem exists_triangulation_of_filtration {F : ℕ → Set X} (hF : Monotone F)
    (hFc : ∀ k, IsClosed (F k)) {E : Set X} (hE : IsClosed E) (h0 : (F 0 \ E).Finite) {n : ℕ}
    (hn : n ≤ 3) (hFn : F n ∪ E = univ) (hs : ∀ k < n, HasStrataSides F E k) (TE : TriangulationB E)
    (hTE : TE.InStrata fun j => (↑) ⁻¹' disjointed F j) :
    ∃ T : TriangulationB X,
      TriangulationB.Refines Subtype.val T TE ∧ T.InStrata (disjointed F) := by
  have hcompact (k) : CompactSpace ↥(F k ∪ E) :=
    isCompact_iff_compactSpace.1 ((hFc k).union hE).isCompact
  have key (k : ℕ) (hk : k ≤ n) : ∃ T : TriangulationB ↥(F k ∪ E),
      TriangulationB.Refines (inclusion subset_union_right) T TE ∧
        T.InStrata fun i => (↑) ⁻¹' sideStratum F E k i := by
    induction k with
    | zero =>
      refine exists_refines_inclusion subset_union_right (S := fun j => disjointed F j ∩ E)
        (S' := sideStratum F E 0) ⟨.inr 0, fun x hx => ⟨?_, hx.2⟩⟩ (fun j => ⟨.inl j, Subset.rfl⟩)
        (fun s hs => (hTE s hs).imp fun j hj x hx => ⟨hj x hx, x.2⟩)
        fun TA _ => exists_refines_of_finite (hE.preimage continuous_subtype_val) ?_ TA
      · rw [Fin.val_zero, disjointed_zero]
        exact hx.1.resolve_right hx.2
      · refine (h0.preimage Subtype.val_injective.injOn).subset fun x hx => ?_
        exact ⟨x.2.resolve_right hx, hx⟩
    | succ k ih =>
      obtain ⟨T, hT, hTs⟩ := ih (Nat.le_of_succ_le hk)
      refine (exists_refines_inclusion (union_subset_union_left E (hF k.le_succ))
        (S' := sideStratum F E (k + 1)) ⟨.inr (.last _), fun x hx => ⟨?_, fun h => hx.2 (.inr h)⟩⟩
        (fun i => ?_) hTs fun TA hTA => exists_refining_triangulation
          (extendsOverManifolds (hk.trans hn)) (hs k hk).1
          (((hFc k).union hE).preimage continuous_subtype_val) (fun i x hx => ?_) (hs k hk).2 TA
          hTA).imp fun T' h => ⟨h.1.trans hT (inclusion_injective _), h.2⟩
      · exact (hF.disjointed_succ (not_isMax k)).ge
          ⟨hx.1.resolve_right fun h => hx.2 (.inr h), fun h => hx.2 (.inl h)⟩
      · rcases i with j | j
        exacts [⟨.inl j, Subset.rfl⟩, ⟨.inr j.castSucc, Subset.rfl⟩]
      · rcases i with j | j
        exacts [.inr hx.2, .inl (hF j.is_le (disjointed_subset F j hx.1))]
  obtain ⟨T, hT, hTs⟩ := key n le_rfl
  let e : ↥(F n ∪ E) ≃ₜ X := (Homeomorph.setCongr hFn).trans (Homeomorph.Set.univ X)
  have hT' : TriangulationB.Refines Subtype.val _ TE := hT.trans_homeomorph (e' := .refl _) e
  refine ⟨_, hT', fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := hTs s hs
  rcases i with j | j
  exacts [⟨j, fun x hx => (hi _ hx).1⟩, ⟨j, fun x hx => (hi _ hx).1⟩]

end Canon
