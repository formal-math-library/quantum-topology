/-
The values depend on the numbering only through the order on the edges.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueCongr
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value

/-!
# Numberings with one order on the edges

Weights and shares of simplices are known from the names of the vertices and the points with
given coordinates.  So two numberings that agree on the order of the two ends of every edge have
the same values.

## Main results

* `FieldTheoryResults.Orbifold.boundaryWeight_congr`, `FieldTheoryResults.Orbifold.edgeShare_congr`: the transport.
* `FieldTheoryResults.Orbifold.isReindex_countEquiv`: the two systems of tetrahedra are one.
* `FieldTheoryResults.Orbifold.stateSet_congr`: the two numberings have the same values.
-/

open Function Set
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open Canon.Stellar (push)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

/-! ### Transport along names -/

section Names

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  {p q : NamedTriangulation W ℕ}

/-- Simplices with the same names in triangulations with the same points have one weight. -/
theorem boundaryWeight_congr (hco : NamedTriangulation.Coincide p q)
    {E : Finset (Fin p.T.numVertices)} {E' : Finset (Fin q.T.numVertices)}
    (hE : E ∈ p.T.faces) (hE' : E' ∈ q.T.faces) (h : E'.image q.name = E.image p.name) :
    boundaryWeight q.T E' = boundaryWeight p.T E := by
  classical
  have key : ∀ {a b : NamedTriangulation W ℕ} {A : Finset (Fin a.T.numVertices)}
      {A' : Finset (Fin b.T.numVertices)}, NamedTriangulation.Coincide a b → A' ∈ b.T.faces →
      A'.image b.name = A.image a.name →
      (∀ z : b.T.complex.stdRealization, (z : Fin b.T.numVertices → ℝ) ∈
          AbstractSimplicialComplex.closedFace A' →
        b.T.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W) →
      ∀ z : a.T.complex.stdRealization, (z : Fin a.T.numVertices → ℝ) ∈
          AbstractSimplicialComplex.closedFace A →
        a.T.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W := by
    intro a b A A' hab hA' h hb z hz
    have hsupp : ∀ v, v ∉ A.image a.name → a.coord z v = 0 := fun v hv => by
      by_cases hx : ∃ i, a.name i = v
      · obtain ⟨i, rfl⟩ := hx
        rw [a.coord_name]
        exact hz.2 i fun hi => hv (Finset.mem_image_of_mem _ hi)
      · exact Function.extend_apply' (f := a.name) _ _ v hx
    have hmem : A.image a.name ∈ b.faces := h ▸ ⟨A', Or.inr hA', rfl⟩
    obtain ⟨z', hz'⟩ := b.exists_coord_eq (x := a.coord z) ⟨A.image a.name, hmem, fun v => by
        by_cases hx : ∃ i, a.name i = v
        · obtain ⟨i, rfl⟩ := hx
          rw [a.coord_name]
          exact hz.1.1 i
        · rw [NamedTriangulation.coord, Function.extend_apply' (f := a.name) _ _ v hx]
          rfl,
      hsupp, by
        rw [Finset.sum_image a.name.injective.injOn]
        simp only [a.coord_name]
        exact (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hz.2 i hi).trans hz.1.2⟩
    rw [hab z z' hz'.symm]
    obtain ⟨_, _, hzs⟩ := Set.mem_iUnion₂.1 z'.2
    refine hb z' ⟨hzs.1, fun i hi => ?_⟩
    rw [← b.coord_name z', hz']
    refine hsupp _ fun hm => hi ?_
    rw [← h] at hm
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hm
    exact b.name.injective e ▸ hj
  unfold boundaryWeight
  exact if_congr ⟨fun hb => key hco hE' h hb, fun ha => key hco.symm hE h.symm ha⟩ rfl rfl

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- Tetrahedra with the same names and exponents give an edge one share. -/
theorem edgeShare_congr {s : p.T.Simplex 3} {s' : q.T.Simplex 3}
    (hn : q.name ∘ s'.vertex = p.name ∘ s.vertex) {w : p.T.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    {w' : q.T.Simplex 3 → Fin 4 → Fin 4 → ℕ} (hw : ∀ a b, a < b → w' s' a b = w s a b)
    {E : Finset (Fin p.T.numVertices)} {E' : Finset (Fin q.T.numVertices)}
    (h : E'.image q.name = E.image p.name) :
    edgeShare q.T w' E' s' = edgeShare p.T w E s := by
  classical
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpair : ({s'.vertex x.1, s'.vertex x.2} : Finset (Fin q.T.numVertices)) = E' ↔
      ({s.vertex x.1, s.vertex x.2} : Finset (Fin p.T.numVertices)) = E := by
    rw [← (Finset.image_injective q.name.injective).eq_iff, h,
      ← (Finset.image_injective p.name.injective).eq_iff (a := {s.vertex x.1, s.vertex x.2})]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [show q.name (s'.vertex x.1) = p.name (s.vertex x.1) from congrFun hn x.1,
      show q.name (s'.vertex x.2) = p.name (s.vertex x.2) from congrFun hn x.2]
  by_cases hx : x.1 < x.2
  · simp only [hx, true_and, hpair, hw _ _ hx]
  · simp only [hx, false_and, if_false]

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- Triangulations with one vertex set have one sum over it. -/
theorem sum_vertices_congr {M : Type*} [AddCommMonoid M] (f : Fin p.T.numVertices → M)
    (f' : Fin q.T.numVertices → M) (hpq : ∀ i, ∃ j, q.name j = p.name i)
    (hqp : ∀ j, ∃ i, q.name j = p.name i)
    (h : ∀ i j, q.name j = p.name i → f' j = f i) : ∑ j, f' j = ∑ i, f i := by
  choose g hg using hpq
  refine (Fintype.sum_bijective g ⟨fun a b e => p.name.injective ?_, fun j => ?_⟩ f f'
    fun i => (h i _ (hg i)).symm).symm
  · rw [← hg a, ← hg b, e]
  · obtain ⟨i, hi⟩ := hqp j
    exact ⟨i, q.name.injective ((hg i).trans hi.symm)⟩

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- **Triangulations with the same faces and points and one order on the edges** have the same
simplices. -/
theorem exists_simplexEquiv (hf : q.faces = p.faces) (hco : NamedTriangulation.Coincide p q)
    (hord : ∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y) :
    ∃ f : ∀ d, p.T.Simplex d ≃ q.T.Simplex d,
      (∀ d s, q.name ∘ (f d s).vertex = p.name ∘ s.vertex) ∧
        ∀ d s, (f d s).toSingular = s.toSingular := by
  have hex : ∀ {d : ℕ} (s : p.T.Simplex d), ∃ s' : q.T.Simplex d,
      q.name ∘ s'.vertex = p.name ∘ s.vertex ∧ s'.toSingular = s.toSingular := fun s => by
    refine hco.exists_simplex_eq' s (hf.symm ▸ p.image_name_mem_faces s)
      fun i j i' j' hi hj ei ej hij => (q.before_iff i' j').1 ?_
    rw [← ei, ← ej]
    exact hord _ _ (p.isFiniteComplex_faces.mem_of_subset (p.image_name_mem_faces s)
      (Finset.insert_subset (Finset.mem_image_of_mem _ hi) (Finset.singleton_subset_iff.2
        (Finset.mem_image_of_mem _ hj)))) ((p.before_iff i j).2 hij)
  choose f hfn hfs using @hex
  have hbij : ∀ d, Bijective (@f d) := fun d => by
    refine ⟨fun s s' e => p.eq_of_name_comp_eq ((hfn s).symm.trans (e ▸ hfn s')), fun s' => ?_⟩
    obtain ⟨u, hu, hue⟩ : s'.1.image q.name ∈ p.faces := hf ▸ q.image_name_mem_faces s'
    have hue' : u.image p.name = s'.1.image q.name := hue
    have hcard : u.card = d + 1 := by
      rw [← Finset.card_image_of_injective u p.name.injective, hue',
        Finset.card_image_of_injective _ q.name.injective, s'.2.2]
    refine ⟨⟨u, hu.resolve_left fun e => by simp [e] at hcard, hcard⟩,
      Subtype.ext (Finset.image_injective q.name.injective ?_)⟩
    rw [← q.image_name_vertex, hfn, p.image_name_vertex]
    exact hue'
  exact ⟨fun d => Equiv.ofBijective _ (hbij d), fun d => hfn, fun d => hfs⟩

/-- The tetrahedra of two triangulations, counted in their orders. -/
def countEquiv (f : p.T.Simplex 3 ≃ q.T.Simplex 3) :
    Fin (Fintype.card (p.T.Simplex 3)) ≃ Fin (Fintype.card (q.T.Simplex 3)) :=
  (Fintype.equivFin _).symm.trans (f.trans (Fintype.equivFin _))

/-- **The systems of two triangulations with the same tetrahedra and signs** are one, counted in two
orders. -/
theorem isReindex_countEquiv [T2Space W] [CompactSpace W] {ε : p.T.Simplex 3 → ℤˣ}
    {η : q.T.Simplex 3 → ℤˣ}
    {hε : AlgebraicTopology.singularChainBoundary W 3 (p.T.signedChain ε) ∈
      AlgebraicTopology.singularChainsIn W ((𝓡∂ 3).boundary W) 2}
    {hη : AlgebraicTopology.singularChainBoundary W 3 (q.T.signedChain η) ∈
      AlgebraicTopology.singularChainsIn W ((𝓡∂ 3).boundary W) 2}
    {f : p.T.Simplex 3 ≃ q.T.Simplex 3} (hfn : ∀ s, q.name ∘ (f s).vertex = p.name ∘ s.vertex)
    (hfs : ∀ s, (f s).toSingular = s.toSingular)
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η)) :
    TetraSystem.IsReindex (TetraSystem.ofTriangulation p.T ε hε)
      (TetraSystem.ofTriangulation q.T η hη) (countEquiv f) := by
  have hσ : ∀ t, (Fintype.equivFin (q.T.Simplex 3)).symm (countEquiv f t) =
      f ((Fintype.equivFin (p.T.Simplex 3)).symm t) := fun t => Equiv.symm_apply_apply _ _
  have hsign : ∀ s : p.T.Simplex 3, η (f s) = ε s := fun s => by
    have h₁ := DFunLike.congr_fun hpush (p.name ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4)))
    rw [push_signedTuples_vertex_comp, show p.name ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4)) =
      q.name ∘ (f s).vertex ∘ (1 : Equiv.Perm (Fin 4)) by simp [← hfn],
      push_signedTuples_vertex_comp] at h₁
    exact Units.ext (by simpa using h₁.symm)
  refine fun t => ⟨(congrArg TriangulationB.Simplex.toSingular (hσ t)).trans (hfs _), ?_⟩
  show (η ((Fintype.equivFin (q.T.Simplex 3)).symm (countEquiv f t)) == -1) = _
  exact congrArg (fun u : ℤˣ => u == -1) ((congrArg η (hσ t)).trans (hsign _))

end Names

/-! ### The values -/

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} {n : ℤ}

/-- A numbering with the same order on the edges has the values of a triangulation. -/
theorem stateSet_subset_of_before {p q : NamedTriangulation V.carrier ℕ}
    {ε : p.T.Simplex 3 → ℤˣ} {η : q.T.Simplex 3 → ℤˣ}
    {h : Fin p.T.numVertices → Fin p.T.numVertices → PUnit.{1}}
    {h' : Fin q.T.numVertices → Fin q.T.numVertices → PUnit.{1}}
    (hf : q.faces = p.faces) (hco : NamedTriangulation.Coincide p q)
    (hord : ∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y)
    (hη : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain η))
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η)) :
    stateSet D Z V n p.T ε h ⊆ stateSet D Z V n q.T η h' := by
  classical
  rintro _ ⟨hε, w, hw, hd, g, hg, rfl⟩
  -- the systems are counted in two orders
  obtain ⟨f, hfn, hfs⟩ := exists_simplexEquiv hf hco hord
  have himage : ∀ {d : ℕ} (s : p.T.Simplex d), (f d s).1.image q.name = s.1.image p.name :=
    fun s => by rw [← q.image_name_vertex, hfn, p.image_name_vertex]
  have hσ : ∀ t, (Fintype.equivFin (q.T.Simplex 3)).symm (countEquiv (f 3) t) =
      f 3 ((Fintype.equivFin (p.T.Simplex 3)).symm t) := fun t => Equiv.symm_apply_apply _ _
  have hre := isReindex_countEquiv (hε := hε.2.1) (hη := hη.2.1) (hfn 3) (hfs 3) hpush
  -- the exponents
  let w' : q.T.Simplex 3 → Fin 4 → Fin 4 → ℕ := fun s => w ((f 3).symm s)
  have hw' : ∀ s, w' (f 3 s) = w s := fun s => congrArg w ((f 3).symm_apply_apply s)
  have hshare : IsWeighting q.T w' := fun e' => by
    obtain ⟨e, rfl⟩ := (f 1).surjective e'
    rw [boundaryWeight_congr hco e.2.1 (f 1 e).2.1 (himage e), ← hw e]
    exact (Fintype.sum_bijective _ (f 3).bijective _ _ fun s =>
      (edgeShare_congr (hfn 3 s) (fun a b _ => congrFun (congrFun (hw' s) a) b)
        (himage e)).symm).symm
  have hc : ∀ t, Arrow.mk ((weightedData D q.T η hη.2.1 w').coupon (countEquiv (f 3) t)) =
      Arrow.mk ((weightedData D p.T ε hε.2.1 w).coupon t) := fun t => by
    exact congrArg Arrow.mk (congrArg₂ (datumCoupon D) (hre t).2
      ((congrArg w' (hσ t)).trans (hw' _)))
  refine ⟨hη, w', hshare, ⟨fun a ha => ?_, hre.marksMatch (fun _ => rfl) hd.marksMatch⟩, g,
    hre.isGraphMap (fun _ => rfl) hc hg, ?_⟩
  · obtain ⟨a, rfl⟩ := TetraSystem.IsReindex.exists_face
      (T := TetraSystem.ofTriangulation p.T ε hε.2.1)
      (T' := TetraSystem.ofTriangulation q.T η hη.2.1) (σ := countEquiv (f 3)) a
    simp only [hre.chart]
    exact hd.free_smooth a ((hre.mate_eq_none a).1 ha)
  · refine congrArg (fun m : ℕ => ((D.phi ^ m : kˣ) : k) • g) ?_
    refine (sum_vertices_congr _ _ (fun i => ?_) (fun j => ?_) fun i j e =>
      boundaryWeight_congr hco (p.T.singleton_mem i) (q.T.singleton_mem j) (by simp [e])).symm
    · exact NamedTriangulation.singleton_mem_faces_iff.1
        (hf.symm ▸ NamedTriangulation.singleton_mem_faces_iff.2 ⟨i, rfl⟩)
    · obtain ⟨i, hi⟩ := NamedTriangulation.singleton_mem_faces_iff.1
        (hf ▸ NamedTriangulation.singleton_mem_faces_iff.2 ⟨j, rfl⟩)
      exact ⟨i, hi.symm⟩

/-- **Numberings with one order on the edges have the same values.** -/
theorem stateSet_congr {p q : NamedTriangulation V.carrier ℕ}
    {ε : p.T.Simplex 3 → ℤˣ} {η : q.T.Simplex 3 → ℤˣ}
    {h : Fin p.T.numVertices → Fin p.T.numVertices → PUnit.{1}}
    {h' : Fin q.T.numVertices → Fin q.T.numVertices → PUnit.{1}}
    (hf : q.faces = p.faces) (hco : NamedTriangulation.Coincide p q)
    (hord : ∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hη : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain η))
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η)) :
    stateSet D Z V n q.T η h' = stateSet D Z V n p.T ε h := by
  refine Subset.antisymm (stateSet_subset_of_before hf.symm hco.symm (fun x y hxy hb => ?_) hε
    hpush.symm) (stateSet_subset_of_before hf hco hord hη hpush)
  have hx := p.isFiniteComplex_faces.mem_of_subset (hf ▸ hxy) (Finset.subset_insert x {y})
  have hy := p.isFiniteComplex_faces.mem_of_subset (hf ▸ hxy)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {y}))
  rcases NamedTriangulation.before_or_before (NamedTriangulation.singleton_mem_faces_iff.1 hy)
    (NamedTriangulation.singleton_mem_faces_iff.1 hx)
    (fun e => (e ▸ hb).not_before (e ▸ hb)) with h | h
  · exact h
  · exact absurd hb (hord y x (by rw [Finset.pair_comm]; exact hf ▸ hxy) h).not_before

end FieldTheoryResults.Orbifold

end
