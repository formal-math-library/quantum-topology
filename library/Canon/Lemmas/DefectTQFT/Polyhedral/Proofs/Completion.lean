/-
Spaces that are manifolds off a polyhedron, with half spaces as its sides, are polyhedra.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Attach
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Subcomplex
import Canon.Lemmas.DefectTQFT.Polyhedral.Refinement
import Canon.Lemmas.DefectTQFT.Polyhedral.Side
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Completing a polyhedron by the cells of the next dimension

Let `A` be a closed part of a compact space `X` with a triangulation, let `X` be a manifold of
dimension `d` off `A`, and let `A` have half spaces of dimension `d` as its sides.  Then `X` is a
polyhedron with the given triangulated polyhedron `A` as a part.

Route: cut open along `A`, the closure of the complement of `A` becomes a compact manifold with a
finite-to-one map of its boundary to `A`.  The triangulation of `A` is pulled back to the boundary
and extended over the manifold; the result is attached to `A`.

## Main results

* `Canon.exists_polyhedral_completion`: the polyhedron.
* `Canon.exists_refining_triangulation`: a triangulation of it that refines the one of `A`.
-/

open Set Filter Topology AbstractSimplicialComplex Geometry.SimplicialComplex

namespace Canon

/-- Each triangulation of the boundary of a compact manifold of dimension `d` extends to one of the
manifold, the boundary being a full subcomplex. -/
def ExtendsOverManifolds (d : ℕ) [NeZero d] : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    (_ : TopManifold.IsTopologicalManifold d X) (TY : TriangulationB Y) {j : Y → X}
    (_ : IsEmbedding j) (_ : range j = TopManifold.boundary d X),
    ∃ (T : TriangulationB X) (e : Fin TY.numVertices ↪ Fin T.numVertices),
      (∀ t, t.map e ∈ T.faces ↔ t ∈ TY.faces) ∧
        ∀ (y : TY.complex.stdRealization) (y' : T.complex.stdRealization),
          (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin TY.numVertices → ℝ) v) →
            T.toHomeomorph y' = j (TY.toHomeomorph y)

/-- The base change of a local homeomorphism is one. -/
theorem isLocalHomeomorph_of_pullback {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace B] [TopologicalSpace B'] {g : E → B} (hg : IsLocalHomeomorph g) {u : E' → E}
    {k : B' → B} {f : E' → B'} (hu : IsEmbedding u) (hk : Continuous k) (hf : Continuous f)
    (h : ∀ z, k (f z) = g (u z)) (hp : ∀ x y, g x = k y → ∃ z, u z = x ∧ f z = y) :
    IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  obtain ⟨e, hze, rfl⟩ := hg (u z)
  have hU := e.open_source.preimage hu.continuous
  have hopen : IsOpenMap f := by
    intro W hW
    obtain ⟨W, hW', rfl⟩ := hu.isInducing.isOpen_iff.1 hW
    have : f '' (u ⁻¹' W) = k ⁻¹' (e '' W) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨u z, hz, (h z).symm⟩
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨z, rfl, rfl⟩ := hp x y hxy
        exact ⟨z, hx, rfl⟩
    rw [this]
    exact (hg.isOpenMap W hW').preimage hk
  refine ⟨_, hU.mem_nhds hze, .of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val)
    (fun z z' hzz => Subtype.ext (hu.injective (e.injOn z.2 z'.2 ?_))) (hopen.domRestrict hU)⟩
  rw [← h, ← h]
  exact congrArg k hzz

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {σ : Type*} {d : ℕ} [NeZero d]

/-- **Completing a polyhedron.** A compact space that is a manifold off a triangulated part `A` with
half spaces as its sides embeds as a polyhedron, so that the embedding of `A` is the one of its
triangulation. -/
theorem exists_polyhedral_completion (hd : ExtendsOverManifolds d) {A : Set X} {S : σ → Set X}
    (hS : CutOpen.HasSides A S {h : EuclideanHalfSpace d | h.1 0 = 0}) (hA : IsClosed A)
    (hSA : ∀ i, S i ⊆ A)
    (hX : ∀ x ∉ A, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)), x ∈ Φ.source)
    (TA : TriangulationB A) (hTA : TA.InStrata fun i => (↑) ⁻¹' S i) :
    ∃ (n : ℕ) (φ : X → (Fin n → ℝ) × (Fin TA.numVertices → ℝ)), Continuous φ ∧
      Function.Injective φ ∧ IsCompactPolyhedron (range φ) ∧
      (∀ a : A, φ a = (0, (TA.toHomeomorph.symm a).1)) ∧ ∀ x, (φ x).1 = 0 → x ∈ A := by
  classical
  obtain ⟨R, _, π, _, hR, hRA, hπ, hrange, hoff, hfib, hloc⟩ := hS.exists_manifold hA hSA hX
  have := hR.2.1
  -- the boundary over the polyhedron
  let c (a : A) : Fin TA.numVertices → ℝ := (TA.toHomeomorph.symm a).1
  let p (b : π ⁻¹' A) : Fin TA.numVertices → ℝ := c ⟨π b, b.2⟩
  have hp : Continuous p := continuous_subtype_val.comp (TA.toHomeomorph.symm.continuous.comp
    ((hπ.comp continuous_subtype_val).subtype_mk _))
  have hcov : IsPiecewiseCovering TA.complex p := by
    refine ⟨hp, fun b => (TA.toHomeomorph.symm _).2, fun y => ?_, fun s hs => ?_⟩
    · rcases (p ⁻¹' {y}).eq_empty_or_nonempty with hy | ⟨b₀, hb₀⟩
      · exact hy ▸ finite_empty
      refine ((hfib (π b₀)).preimage Subtype.val_injective.injOn).subset fun b hb => ?_
      exact congrArg Subtype.val (TA.toHomeomorph.symm.injective (Subtype.ext (hb.trans hb₀.symm)))
    · obtain ⟨i, hi⟩ := hTA s hs
      have hmem (y : openSimplex s) : y.1 ∈ TA.complex.stdRealization :=
        mem_iUnion₂.2 ⟨s, hs, openSimplex_subset_closedFace s y.2⟩
      have hcy (y : openSimplex s) : c (TA.toHomeomorph ⟨y, hmem y⟩) = y :=
        congrArg Subtype.val (TA.toHomeomorph.symm_apply_apply _)
      let u (b : p ⁻¹' openSimplex s) : π ⁻¹' S i := ⟨b.1.1, hi ⟨π b.1.1, b.1.2⟩ b.2⟩
      let k (y : openSimplex s) : S i :=
        ⟨TA.toHomeomorph ⟨y, hmem y⟩, hi _ (mem_of_eq_of_mem (hcy y) y.2)⟩
      have hu : IsEmbedding u := by
        refine .of_comp (g := Subtype.val)
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
          continuous_subtype_val ?_
        exact (IsEmbedding.subtypeVal (p := (· ∈ π ⁻¹' A))).comp
          (IsEmbedding.subtypeVal (p := (· ∈ p ⁻¹' openSimplex s)))
      have hk : Continuous k := (continuous_subtype_val.comp (TA.toHomeomorph.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      refine isLocalHomeomorph_of_pullback (hloc i) hu hk hp.restrictPreimage (fun b => ?_)
        fun x y hxy => ?_
      · exact Subtype.ext (congrArg (fun a : A => (a : X))
          (TA.toHomeomorph.apply_symm_apply ⟨π b.1.1, b.1.2⟩))
      · have hxy' : π x.1 = (TA.toHomeomorph ⟨y, hmem y⟩ : X) := congrArg Subtype.val hxy
        let b : π ⁻¹' A := ⟨x.1, hSA i x.2⟩
        have hb : p b = y := (congrArg c (Subtype.ext hxy')).trans (hcy y)
        exact ⟨⟨b, mem_preimage.2 (mem_of_eq_of_mem hb y.2)⟩, rfl, Subtype.ext hb⟩
  have : CompactSpace (π ⁻¹' A) := isCompact_iff_compactSpace.1 (hA.preimage hπ).isCompact
  obtain ⟨TB, v, hval, hinj⟩ := hcov.exists_triangulation
  obtain ⟨T, e, he, hext⟩ := hd hR TB IsEmbedding.subtypeVal (Subtype.range_val.trans hRA.symm)
  have hmap {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces) (hte : t ⊆ Finset.univ.map e) :
      ∃ s ∈ TB.faces, t = s.map e := by
    obtain ⟨s, -, rfl⟩ := Finset.subset_map_iff.1 hte
    exact ⟨s, (he s).1 ht, rfl⟩
  have hface {s : Finset (Fin TB.numVertices)} {z : Fin T.numVertices → ℝ}
      (hz : z ∈ closedFace (s.map e)) : z ∘ e ∈ closedFace s ∧ Function.extend e (z ∘ e) 0 = z :=
    TriangulationB.comp_mem_closedFace_image e.injective (by rwa [← Finset.map_eq_image])
  let w := Function.extend e v 0
  have hw (z : Fin T.numVertices → ℝ) : Fintype.linearCombination ℝ w z =
      Fintype.linearCombination ℝ v (z ∘ e) := by
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun b => ?_).symm
    · rw [show w i = 0 from Function.extend_apply' _ _ _ hi, smul_zero]
    · rw [show w (e b) = v b from e.injective.extend_apply _ _ _, Function.comp_apply]
  -- the points over the polyhedron are those without coordinates at the other vertices
  have hin {z : T.complex.stdRealization} (hz : ∀ i ∉ Finset.univ.map e, z.1 i = 0) :
      ∃ y : TB.complex.stdRealization, y.1 = z.1 ∘ e ∧ T.toHomeomorph z = TB.toHomeomorph y := by
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 z.2
    have hzt' : z.1 ∈ closedFace (t ∩ Finset.univ.map e) := ⟨hzt.1, fun i hi =>
      if hie : i ∈ Finset.univ.map e then hzt.2 i fun hit => hi (Finset.mem_inter.2 ⟨hit, hie⟩)
      else hz i hie⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hzt.1.2.trans_ne one_ne_zero)
    obtain ⟨s, hs, hst⟩ := hmap ((T.complex.isRelLowerSet_faces ht).2 Finset.inter_subset_left
      ⟨i, mem_of_mem_closedFace_of_ne_zero hzt' hi⟩) Finset.inter_subset_right
    let y : TB.complex.stdRealization := ⟨z.1 ∘ e, mem_iUnion₂.2 ⟨s, hs, (hface (hst ▸ hzt')).1⟩⟩
    exact ⟨y, rfl, hext y z fun v => rfl⟩
  have hout {z : T.complex.stdRealization} (hz : π (T.toHomeomorph z) ∈ A) (i)
      (hi : i ∉ Finset.univ.map e) : z.1 i = 0 := by
    let y := TB.toHomeomorph.symm ⟨T.toHomeomorph z, hz⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    let z' : T.complex.stdRealization := ⟨Function.extend e y.1 0, mem_iUnion₂.2 ⟨s.map e,
      (he s).2 hs, Finset.map_eq_image e s ▸
        TriangulationB.extend_mem_closedFace e.injective hys⟩⟩
    have h := hext y z' fun v => e.injective.extend_apply _ _ _
    rw [show (TB.toHomeomorph y : R) = T.toHomeomorph z from
      congrArg Subtype.val (TB.toHomeomorph.apply_symm_apply _)] at h
    rw [← T.toHomeomorph.injective h]
    exact Function.extend_apply' _ _ _ fun ⟨b, hb⟩ =>
      hi (hb ▸ Finset.mem_map_of_mem e (Finset.mem_univ b))
  let a (x : X) : Fin TA.numVertices → ℝ := if hx : x ∈ A then c ⟨x, hx⟩ else 0
  have ha {x : X} (hx : x ∈ A) : a x = c ⟨x, hx⟩ := dif_pos hx
  have hS' (z : T.complex.stdRealization) :
      π (T.toHomeomorph z) ∈ A ↔ ∀ i ∉ Finset.univ.map e, z.1 i = 0 :=
    ⟨hout, fun hz => (hin hz).elim fun y hy => hy.2 ▸ (TB.toHomeomorph y).2⟩
  have hainj : InjOn a A := fun x hx x' hx' h =>
    congrArg Subtype.val (TA.toHomeomorph.symm.injective
      (Subtype.ext ((ha hx).symm.trans (h.trans (ha hx')))))
  have hw0 (i) (hi : i ∉ Finset.univ.map e) : w i = 0 :=
    Function.extend_apply' _ _ _ fun ⟨b, hb⟩ =>
      hi (hb ▸ Finset.mem_map_of_mem e (Finset.mem_univ b))
  have haw (z : T.complex.stdRealization) (hz : π (T.toHomeomorph z) ∈ A) :
      a (π (T.toHomeomorph z)) = Fintype.linearCombination ℝ w z.1 := by
    obtain ⟨y, hy, hyz⟩ := hin (hout hz)
    rw [hw, ← hy, ← hval, ha hz]
    exact congrArg c (Subtype.ext (congrArg π hyz))
  have hinj' (t) (ht : t ∈ T.faces) (hte : t ⊆ Finset.univ.map e) :
      InjOn (Fintype.linearCombination ℝ w) (closedFace t) := fun z hz z' hz' h => by
    obtain ⟨s, hs, rfl⟩ := hmap ht hte
    rw [hw, hw] at h
    rw [← (hface hz).2, ← (hface hz').2, hinj s hs (hface hz).1 (hface hz').1 h]
  have hac : ContinuousOn a A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp TA.toHomeomorph.symm.continuous).congr
      fun x => (ha x.2).symm
  have hap : IsCompactPolyhedron (a '' A) := by
    have : a '' A = ⋃ s : TA.faces, closedFace s.1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (TA.toHomeomorph.symm ⟨x, hx⟩).2
        exact mem_iUnion.2 ⟨⟨s, hs⟩, ha hx ▸ h⟩
      · intro hy
        obtain ⟨s, hs⟩ := mem_iUnion.1 hy
        let x := TA.toHomeomorph ⟨y, mem_iUnion₂.2 ⟨s, s.2, hs⟩⟩
        exact ⟨x, x.2, (ha x.2).trans (congrArg Subtype.val (TA.toHomeomorph.symm_apply_apply _))⟩
    exact this ▸ GluingSpines.isCompactPolyhedron_iUnion fun s => isCompactPolyhedron_closedFace s.1
  obtain ⟨φ, hφ, hφi, hφp, hφA, hφ0⟩ := exists_polyhedral_attaching T hπ
    (fun x hx => hrange ▸ subset_closure hx) hoff hS' hA hac hainj hap hw0 haw hinj'
  exact ⟨_, φ, hφ, hφi, hφp, fun x => (hφA x x.2).trans (Prod.ext rfl (ha x.2)), hφ0⟩

omit [CompactSpace X] [T2Space X] in
/-- An embedding of `X` as a polyhedron that extends the embedding of a triangulated part `A` gives
a triangulation of `X` that refines the one of `A`. -/
theorem exists_refines_of_embedding {A : Set X} {TA : TriangulationB A} {n : ℕ}
    {φ : X → (Fin n → ℝ) × (Fin TA.numVertices → ℝ)} (hφ : IsEmbedding φ)
    (hφp : IsCompactPolyhedron (range φ))
    (hφA : ∀ a : A, φ a = (0, (TA.toHomeomorph.symm a).1)) (hφ0 : ∀ x, (φ x).1 = 0 → x ∈ A) :
    ∃ T : TriangulationB X, TriangulationB.Refines Subtype.val T TA := by
  classical
  let ψ (y : Fin TA.numVertices → ℝ) : (Fin n → ℝ) × (Fin TA.numVertices → ℝ) := (0, y)
  have hB (s : TA.faces) : IsCompactPolyhedron (ψ '' closedFace s.1) :=
    FurtherTheory.SmoothTriangulation.isCompactPolyhedron_image (isCompactPolyhedron_closedFace s.1)
      (by fun_prop) (PiecewiseLinear.isAffineSelectionOn_affine
        (LinearMap.inr ℝ (Fin n → ℝ) (Fin TA.numVertices → ℝ)).toAffineMap _)
      fun y _ y' _ h => congrArg Prod.snd h
  have hBφ (s : TA.faces) : ψ '' closedFace s.1 ⊆ range φ := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨TA.toHomeomorph ⟨y, mem_iUnion₂.2 ⟨s, s.2, hy⟩⟩, ?_⟩
    rw [hφA, TA.toHomeomorph.symm_apply_apply]
  obtain ⟨T, p, hp, hsub⟩ := exists_triangulation_of_polyhedra hφp hB hBφ
    hφ.toHomeomorph
  have hval (x : X) : φ x = Fintype.linearCombination ℝ p (T.toHomeomorph.symm x).1 := by
    rw [← hp, T.toHomeomorph.apply_symm_apply]
    rfl
  refine ⟨T, fun i => (p i).2, fun s hs => ?_⟩
  by_cases h : ∀ x, (T.toHomeomorph.symm x).1 ∈ openSimplex s → x ∉ range ((↑) : A → X)
  · exact Or.inl h
  push Not at h
  obtain ⟨_, hx, a, rfl⟩ := h
  obtain ⟨s', hs', ha⟩ := exists_mem_openSimplex (K := TA.complex) (TA.toHomeomorph.symm a).2
  -- a simplex of `A` that meets the open simplex contains it
  have key {t : Finset (Fin TA.numVertices)} (ht : t ∈ TA.faces) {a b : X}
      (has : (T.toHomeomorph.symm a).1 ∈ openSimplex s)
      (hbs : (T.toHomeomorph.symm b).1 ∈ openSimplex s) (hat : φ a ∈ ψ '' closedFace t) :
      φ b ∈ ψ '' closedFace t :=
    hval b ▸ hsub ⟨t, ht⟩ s hs _ has (hval a ▸ hat) _ (openSimplex_subset_closedFace s hbs)
  have hle {t t' : Finset (Fin TA.numVertices)} {y : Fin TA.numVertices → ℝ}
      (hy : y ∈ openSimplex t) (hy' : y ∈ closedFace t') : t ⊆ t' := fun i hi =>
    mem_of_mem_closedFace_of_ne_zero hy' (hy.2.1 i hi).ne'
  refine Or.inr ⟨s', hs', fun x hxs => ?_⟩
  obtain ⟨y, hy, hyx⟩ := key hs' hx hxs ⟨_, openSimplex_subset_closedFace s' ha, (hφA a).symm⟩
  let b : A := ⟨x, hφ0 x (congrArg Prod.fst hyx).symm⟩
  have hb : (TA.toHomeomorph.symm b).1 = y := congrArg Prod.snd ((hφA b).symm.trans hyx.symm)
  obtain ⟨s'', hs'', hb''⟩ := exists_mem_openSimplex (K := TA.complex) (TA.toHomeomorph.symm b).2
  obtain ⟨y', hy', hya⟩ := key hs'' hxs hx
    ⟨_, openSimplex_subset_closedFace s'' hb'', (hφA b).symm⟩
  have ha' : (TA.toHomeomorph.symm a).1 = y' := congrArg Prod.snd ((hφA a).symm.trans hya.symm)
  refine ⟨b, rfl, ?_, ?_⟩
  · rwa [(hle ha (ha' ▸ hy')).antisymm (hle hb'' (hb ▸ hy))]
  · rw [hb, show y = (φ x).2 from congrArg Prod.snd hyx, hval]
    simp [Fintype.linearCombination_apply, Prod.snd_sum]

/-- **Triangulating the completion.** Under the same conditions the space `X` has a triangulation
that refines the given one of `A`. -/
theorem exists_refining_triangulation (hd : ExtendsOverManifolds d) {A : Set X} {S : σ → Set X}
    (hS : CutOpen.HasSides A S {h : EuclideanHalfSpace d | h.1 0 = 0}) (hA : IsClosed A)
    (hSA : ∀ i, S i ⊆ A)
    (hX : ∀ x ∉ A, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)), x ∈ Φ.source)
    (TA : TriangulationB A) (hTA : TA.InStrata fun i => (↑) ⁻¹' S i) :
    ∃ T : TriangulationB X, TriangulationB.Refines Subtype.val T TA := by
  obtain ⟨n, φ, hφ, hφi, hφp, hφA, hφ0⟩ := exists_polyhedral_completion hd hS hA hSA hX TA hTA
  exact exists_refines_of_embedding (hφ.isClosedEmbedding hφi).isEmbedding hφp hφA hφ0

end Canon
