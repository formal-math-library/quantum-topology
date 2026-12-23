import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Classes

/-!
# The normalising classes of two witnesses of the adjoint torsion

For two triangulations with paths to their points, parallel vectors and normalising cycles on
boundary tori, the change of the paths followed by the comparison is a chain map that carries each
cycle to the same multiple of the other in both degrees, up to sign, and the torsion of its cone
is that of the comparison.

## Main results

* `SpineCalculus.Singular.exists_chainMap_classes`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision Matrix CategoryTheory

variable {X : Type} [TopologicalSpace X]

/-- A change of coefficients at the points carries edges to edges. -/
theorem coeffMap_edgeTerm {V : Type} [AddCommGroup V] [Module ℂ V] (φ : X → V →+ V)
    (T : TriangulationB X) (u : Fin T.numVertices → V) (a b : Fin T.numVertices) :
    coeffMap φ T 1 (edgeTerm T u a b) =
      edgeTerm T (fun i => φ (T.vertex i) (u i)) a b := by
  unfold edgeTerm
  split_ifs with h hab
  · simp [coeffMap, toSingular_vertices_zero, edge_vertex T hab h.1]
  · have hba : b < a := lt_of_le_of_ne (not_lt.1 hab) (Ne.symm h.2)
    have e : (⟨{a, b}, h.1, Finset.card_pair h.2⟩ : T.Simplex 1) =
        ⟨{b, a}, Finset.pair_comm a b ▸ h.1, Finset.card_pair hba.ne⟩ :=
      Subtype.ext (Finset.pair_comm a b)
    rw [e]
    rw [Finsupp.single_neg, map_neg]
    simp [coeffMap, toSingular_vertices_zero,
      edge_vertex T hba (Finset.pair_comm a b ▸ h.1)]
  · simp

/-- A change of coefficients at the points carries signed triangles to signed triangles. -/
theorem coeffMap_signedChain {V : Type} [AddCommGroup V] [Module ℂ V] (g : X → (V →ₗ[ℂ] V))
    (T : TriangulationB X) (ε : T.Simplex 2 → ℤ) (u : Fin T.numVertices → V) :
    coeffMap (fun x => (g x).toAddMonoidHom) T 2 (signedChain (F := ℂ) T ε u) =
      signedChain (F := ℂ) T ε (fun i => g (T.vertex i) (u i)) := by
  refine Finsupp.ext fun s => ?_
  rw [coeffMap_apply]
  simp [signedChain, toSingular_vertices_zero]

/-- The signed triangles with vectors in coordinates. -/
theorem coordEquiv_signedChain (T : TriangulationB X) (ε : T.Simplex 2 → ℤ)
    (u : Fin T.numVertices → Fin 3 → ℂ) :
    coordEquiv ℂ 3 _ (signedChain (F := ℂ) T ε u) =
      fun q => (ε q.1 : ℂ) * u (q.1.vertex 0) q.2 :=
  funext fun q => by simp [coordEquiv_apply, signedChain]

/-- A vector given at the vertices of a subcomplex extends to a parallel vector without zeros on a
path connected set. -/
theorem LocalSystem.exists_parallel_ne_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (ℒ : LocalSystem ℂ V X) {T : TriangulationB X} {A : Set X}
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t) (hpath : IsPathConnected A)
    (u : Fin T.numVertices → V) (hu0 : ∀ a, T.vertex a ∈ A → u a ≠ 0)
    (hu : ∀ a b, ∀ h : {a, b} ∈ T.faces, T.carrier {a, b} ⊆ A →
      ℒ.cornerTransport T ⟨_, h⟩ a b (u a) = u b) :
    ∃ P : X → V, (∀ a, T.vertex a ∈ A → P (T.vertex a) = u a) ∧ (∀ x ∈ A, P x ≠ 0) ∧
      ∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
        ℒ.val σ (P (σ (vertices 1 0))) = P (σ (vertices 1 1)) := by
  obtain ⟨P, hPu, hP⟩ := ℒ.exists_parallel hA u hu
  refine ⟨P, hPu, fun x hx h0 => ?_, hP⟩
  obtain ⟨i, hi⟩ := supportFace_nonempty T x
  have hiA : T.vertex i ∈ A := carrier_supportFace_subset T hA hx
    ((mem_carrier_iff T).2 (coords_vertex T i ▸ AbstractSimplicialComplex.single_mem_closedFace hi))
  obtain ⟨q, hq⟩ := hpath.joinedIn _ hiA x hx
  have h := hP (pathEdge q) (by rintro _ ⟨z, rfl⟩; exact hq _)
  rw [show pathEdge q (vertices 1 0) = T.vertex i by simp [pathEdge_apply, vertices],
    show pathEdge q (vertices 1 1) = x by simp [pathEdge_apply, vertices], h0,
    LinearEquiv.map_eq_zero_iff, hPu i hiA] at h
  exact hu0 i hiA h

variable {x₀ : X} {n : ℕ} (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 3) ℂ)

/-- The change of the paths to the points, at a point. -/
def pathGauge (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x) (x : X) :
    (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  (Matrix.GeneralLinearGroup.toLin
    (ρ (FundamentalGroup.fromPath ((γ x).trans (γ' x).symm)))).toLinearEquiv

/-- The change of the paths intertwines the transports. -/
theorem pathGauge_intertwine (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x) (σ : C(Splx 1, X))
    (w : Fin 3 → ℂ) :
    (pathGauge ρ γ γ' (σ (vertices 1 1))).toLinearMap.toAddMonoidHom
        ((LocalSystem.ofRepresentation γ ρ).val σ w) =
      (LocalSystem.ofRepresentation γ' ρ).val σ
        ((pathGauge ρ γ γ' (σ (vertices 1 0))).toLinearMap.toAddMonoidHom w) := by
  rw [LocalSystem.ofRepresentation_eq_conj γ γ' ρ]
  exact (LocalSystem.ofRepresentation γ ρ).conj_intertwine (pathGauge ρ γ γ') σ w

/-- Parallel vectors stay parallel after a change of the paths. -/
theorem cornerTransport_pathGauge (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x)
    (T : TriangulationB X) {x y : Fin T.numVertices} (hf : {x, y} ∈ T.faces) {p q : Fin 3 → ℂ}
    (h : (ρ (T.edgeLoop γ x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ p = q) :
    (LocalSystem.ofRepresentation γ' ρ).cornerTransport T ⟨_, hf⟩ x y
        (pathGauge ρ γ γ' (T.vertex x) p) = pathGauge ρ γ γ' (T.vertex y) q := by
  have hvertex : ∀ z ∈ ({x, y} : Finset (Fin T.numVertices)),
      faceMap T ⟨_, hf⟩ (corner T ⟨_, hf⟩ z) = T.vertex z := fun z hz => faceMap_corner T hz
  have h1 := (LocalSystem.cornerTransport_ofRepresentation γ ρ T hf p).trans h
  have h2 := pathGauge_intertwine ρ γ γ' ((faceMap T ⟨_, hf⟩).comp (affineIn
    (AbstractSimplicialComplex.convex_closedFace _) ![corner T ⟨_, hf⟩ x, corner T ⟨_, hf⟩ y])) p
  simp only [ContinuousMap.comp_apply, affineIn_vertex, Matrix.cons_val_zero,
    Matrix.cons_val_one, hvertex x (by simp), hvertex y (by simp),
    show ∀ j, vertices 1 j = stdSimplex.vertex j from fun _ => rfl] at h2
  exact h2.symm.trans (congrArg (pathGauge ρ γ γ' (T.vertex y)) h1)

/-- The differential of the twisted complex in degree two. -/
theorem twistedChainComplex_d_two (T : TriangulationB X) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (w : T.Simplex 2 × Fin 3 → ℂ) :
    ((T.twistedChainComplex ρ γ).d 2 1).hom w = T.twistedBoundary ρ γ 1 *ᵥ w := by
  show (ChainComplex.of.d (fun k => ModuleCat.of ℂ (T.Simplex k × Fin 3 → ℂ))
    (fun k => ModuleCat.ofHom (Matrix.mulVecLin (T.twistedBoundary ρ γ k))) (1 + 1) 1).hom w = _
  rw [ChainComplex.of_d]
  rfl

/-- Signs that give a basis vector of the homology in degree two are not zero and give a cycle. -/
theorem ne_zero_and_simplexBdry_eq_zero_of_class {T : TriangulationB X}
    {γ : ∀ x, Path.Homotopic.Quotient x₀ x} {ι : Type}
    (h : Module.Basis ι ℂ ((T.twistedChainComplex ρ γ).homology 2)) (i : ι)
    {ε : T.Simplex 2 → ℤ} {u : Fin T.numVertices → Fin 3 → ℂ}
    {z : (T.twistedChainComplex ρ γ).cycles 2}
    (hz : ((T.twistedChainComplex ρ γ).iCycles 2).hom z =
      (fun q => (ε q.1 : ℂ) * u (q.1.vertex 0) q.2))
    (hh : ((T.twistedChainComplex ρ γ).homologyπ 2).hom z = h i) :
    ε ≠ 0 ∧ (LocalSystem.ofRepresentation γ ρ).simplexBdry T 1 (signedChain (F := ℂ) T ε u)
      = 0 := by
  refine ⟨fun h0 => h.ne_zero i (hh.symm.trans ?_), ?_⟩
  · have hz0 : z = 0 := (ModuleCat.mono_iff_injective _).1 inferInstance
      (hz.trans (by subst h0; exact (funext fun q => by simp).trans (map_zero _).symm))
    rw [hz0, map_zero]
  · have hd := congrArg (fun f => f.hom z) ((T.twistedChainComplex ρ γ).iCycles_d 2 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, hz] at hd
    refine (coordEquiv ℂ 3 _).map_eq_zero_iff.1 ?_
    rw [← LocalSystem.boundaryMatrix_mulVec, LocalSystem.boundaryMatrix_ofRepresentation,
      coordEquiv_signedChain]
    exact (twistedChainComplex_d_two ρ T γ _).symm.trans hd

/-- The comparison after a change of the paths, on the classes of one torus. -/
theorem exists_comparison_classes {T T' : TriangulationB X} {A : Set X}
    {γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x} {N : ℕ}
    (hN : (LocalSystem.ofRepresentation γ' ρ).IsFineFor T T' N)
    (hZ : (LocalSystem.trivial X ℤ ℤ).IsFineFor T T' N) (e : A ≃ₜ Circle × Circle)
    (hline : ∃ (b : X) (l : Path b b), (∀ s, l s ∈ A) ∧ ∀ P Q : Fin 3 → ℂ, P ≠ 0 →
      (LocalSystem.ofRepresentation γ' ρ).val (pathEdge l) P = P →
      (LocalSystem.ofRepresentation γ' ρ).val (pathEdge l) Q = Q → ∃ a : ℂ, Q = a • P)
    (hA : ∀ x ∈ A, ∃ s ∈ T.faces, T.carrier s ⊆ A ∧ x ∈ T.carrier s)
    (hA' : ∀ x ∈ A, ∃ s ∈ T'.faces, T'.carrier s ⊆ A ∧ x ∈ T'.carrier s)
    {u : Fin T.numVertices → Fin 3 → ℂ} {u' : Fin T'.numVertices → Fin 3 → ℂ}
    (hu0 : ∀ x, T.vertex x ∈ A → u x ≠ 0) (hu0' : ∀ x, T'.vertex x ∈ A → u' x ≠ 0)
    (hu : ∀ x y, {x, y} ∈ T.faces → T.carrier {x, y} ⊆ A →
      (ρ (T.edgeLoop γ x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u x = u y)
    (hu' : ∀ x y, {x, y} ∈ T'.faces → T'.carrier {x, y} ⊆ A →
      (ρ (T'.edgeLoop γ' x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u' x = u' y)
    {m m' : ℕ} {v : Fin (m + 1) → Fin T.numVertices} {v' : Fin (m' + 1) → Fin T'.numVertices}
    {c c' : C(Circle, X)} (hv : T.IsEdgeLoop A v c) (hv' : T'.IsEdgeLoop A v' c')
    (hcc : c.HomotopicWith c' fun l => ∀ θ, l θ ∈ A)
    {ε : T.Simplex 2 → ℤ} {ε' : T'.Simplex 2 → ℤ} (hε : T.IsTriangleSigning A ε)
    (hε' : T'.IsTriangleSigning A ε') (hε0 : ε ≠ 0) (hε0' : ε' ≠ 0)
    (hcyc : (LocalSystem.ofRepresentation γ ρ).simplexBdry T 1 (signedChain (F := ℂ) T ε u) = 0)
    (hcyc' : (LocalSystem.ofRepresentation γ' ρ).simplexBdry T' 1
      (signedChain (F := ℂ) T' ε' u') = 0) :
    ∃ (a : ℂˣ) (s : ℤˣ) (d : T'.Simplex 2 →₀ (Fin 3 → ℂ)),
      (LocalSystem.ofRepresentation γ' ρ).comparison T T' N 1
          (coeffMap (fun x => (pathGauge ρ γ γ' x).toLinearMap.toAddMonoidHom) T 1
            (∑ k, edgeTerm T u (v k) (v (k + 1)))) =
        (a : ℂ) • (∑ k, edgeTerm T' u' (v' k) (v' (k + 1))) +
          (LocalSystem.ofRepresentation γ' ρ).simplexBdry T' 1 d ∧
      (LocalSystem.ofRepresentation γ' ρ).comparison T T' N 2
          (coeffMap (fun x => (pathGauge ρ γ γ' x).toLinearMap.toAddMonoidHom) T 2
            (signedChain (F := ℂ) T ε u)) =
        ((s : ℤ) : ℂ) • (a : ℂ) • signedChain (F := ℂ) T' ε' u' := by
  have hpath : IsPathConnected A := by
    rw [isPathConnected_iff_pathConnectedSpace]
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  let u₀ : Fin T.numVertices → Fin 3 → ℂ := fun x => pathGauge ρ γ γ' (T.vertex x) (u x)
  have hpar' : ∀ x y, ∀ hf : {x, y} ∈ T'.faces, T'.carrier {x, y} ⊆ A →
      (LocalSystem.ofRepresentation γ' ρ).cornerTransport T' ⟨_, hf⟩ x y (u' x) = u' y :=
    fun x y hf hs =>
      (LocalSystem.cornerTransport_ofRepresentation γ' ρ T' hf _).trans (hu' x y hf hs)
  have hpar : ∀ x y, ∀ hf : {x, y} ∈ T.faces, T.carrier {x, y} ⊆ A →
      (LocalSystem.ofRepresentation γ' ρ).cornerTransport T ⟨_, hf⟩ x y (u₀ x) = u₀ y :=
    fun x y hf hs => cornerTransport_pathGauge ρ γ γ' T hf (hu x y hf hs)
  obtain ⟨P, hPu, hP0, hP⟩ := (LocalSystem.ofRepresentation γ' ρ).exists_parallel_ne_zero hA
    hpath u₀ (fun x hx h0 => hu0 x hx ((pathGauge ρ γ γ' _).map_eq_zero_iff.1 h0)) hpar
  obtain ⟨Q, hQu, hQ0, hQ⟩ :=
    (LocalSystem.ofRepresentation γ' ρ).exists_parallel_ne_zero hA' hpath u' hu0' hpar'
  obtain ⟨b, l, hlA, hfix⟩ := hline
  have hb : b ∈ A := by simpa using hlA 0
  obtain ⟨a, ha⟩ := (LocalSystem.ofRepresentation γ' ρ).exists_smul_eq_of_parallel hpath hP hQ
    hQ0 hb l hlA hfix
  have ha0 : a ≠ 0 := fun h0 => hP0 b hb (by rw [ha b hb, h0, zero_smul])
  have hu'P : ∀ x, T'.vertex x ∈ A → P (T'.vertex x) = a • u' x := fun x hx => by
    rw [ha _ hx, hQu x hx]
  obtain ⟨d, hd⟩ := LocalSystem.exists_comparison_edgeLoop (LocalSystem.ofRepresentation γ' ρ)
    hN hP hPu hpar hu'P hpar' hv hv' hcc
  have hcyc₀ : (LocalSystem.ofRepresentation γ' ρ).simplexBdry T 1
      (signedChain (F := ℂ) T ε u₀) = 0 := by
    have e1 : coeffMap (fun x => (pathGauge ρ γ γ' x).toLinearMap.toAddMonoidHom) T 2
        (signedChain (F := ℂ) T ε u) = signedChain (F := ℂ) T ε u₀ :=
      coeffMap_signedChain (fun x => (pathGauge ρ γ γ' x).toLinearMap) T ε u
    rw [← e1, ← LocalSystem.simplexBdry_coeffMap _ _ (pathGauge_intertwine ρ γ γ'), hcyc,
      map_zero]
  obtain ⟨s, hs⟩ := (LocalSystem.ofRepresentation γ' ρ).exists_comparison_signing hN hZ hA hA' e
    hP0 hP hPu hu'P hε hε' hε0 hε0' hcyc₀ hcyc'
  refine ⟨Units.mk0 a ha0, s, d, ?_, ?_⟩
  · rw [Units.val_mk0, ← hd, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => coeffMap_edgeTerm _ T u _ _)
  · exact (congrArg _
      (coeffMap_signedChain (fun x => (pathGauge ρ γ γ' x).toLinearMap) T ε u)).trans hs

/-- **The normalising classes of two witnesses.**  When each `A i` is a torus in which some loop
fixes only a line, a chain map of the twisted complexes carries the cycles of one triangulation to
multiples of those of the other, with factors equal in the two degrees up to sign, and the torsion
of its cone is that of the comparison. -/
theorem exists_chainMap_classes {A : Fin n → Set X} {μ : Fin n → C(Circle, X)}
    (hρ : ∀ g, (ρ g : Matrix (Fin 3) (Fin 3) ℂ).det = 1)
    (htorus : ∀ i, Nonempty (A i ≃ₜ Circle × Circle))
    {T T' : TriangulationB X} {γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x}
    (hline : ∀ i, ∃ (b : X) (l : Path b b), (∀ s, l s ∈ A i) ∧ ∀ P Q : Fin 3 → ℂ, P ≠ 0 →
      (LocalSystem.ofRepresentation γ' ρ).val (pathEdge l) P = P →
      (LocalSystem.ofRepresentation γ' ρ).val (pathEdge l) Q = Q → ∃ a : ℂ, Q = a • P)
    (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) ℂ
      ((T.twistedChainComplex ρ γ).homology k))
    (h' : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) ℂ
      ((T'.twistedChainComplex ρ γ').homology k))
    {u : Fin n → Fin T.numVertices → Fin 3 → ℂ} {u' : Fin n → Fin T'.numVertices → Fin 3 → ℂ}
    {m m' : Fin n → ℕ} {v : ∀ i, Fin (m i + 1) → Fin T.numVertices}
    {v' : ∀ i, Fin (m' i + 1) → Fin T'.numVertices} {c c' : Fin n → C(Circle, X)}
    {ε : Fin n → T.Simplex 2 → ℤ} {ε' : Fin n → T'.Simplex 2 → ℤ}
    {z₁ : Fin n → (T.twistedChainComplex ρ γ).cycles 1}
    {z₂ : Fin n → (T.twistedChainComplex ρ γ).cycles 2}
    {z₁' : Fin n → (T'.twistedChainComplex ρ γ').cycles 1}
    {z₂' : Fin n → (T'.twistedChainComplex ρ γ').cycles 2}
    (hA : ∀ i, ∀ x ∈ A i, ∃ s ∈ T.faces, T.carrier s ⊆ A i ∧ x ∈ T.carrier s)
    (hA' : ∀ i, ∀ x ∈ A i, ∃ s ∈ T'.faces, T'.carrier s ⊆ A i ∧ x ∈ T'.carrier s)
    (hu0 : ∀ i x, T.vertex x ∈ A i → u i x ≠ 0) (hu0' : ∀ i x, T'.vertex x ∈ A i → u' i x ≠ 0)
    (hu : ∀ i x y, {x, y} ∈ T.faces → T.carrier {x, y} ⊆ A i →
      (ρ (T.edgeLoop γ x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u i x = u i y)
    (hu' : ∀ i x y, {x, y} ∈ T'.faces → T'.carrier {x, y} ⊆ A i →
      (ρ (T'.edgeLoop γ' x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u' i x = u' i y)
    (hloop : ∀ i, T.IsEdgeLoop (A i) (v i) (c i) ∧
      (c i).HomotopicWith (μ i) (fun l => ∀ θ, l θ ∈ A i) ∧ T.IsTriangleSigning (A i) (ε i))
    (hloop' : ∀ i, T'.IsEdgeLoop (A i) (v' i) (c' i) ∧
      (c' i).HomotopicWith (μ i) (fun l => ∀ θ, l θ ∈ A i) ∧ T'.IsTriangleSigning (A i) (ε' i))
    (hz : ∀ i, ((T.twistedChainComplex ρ γ).iCycles 1).hom (z₁ i) =
          T.edgeLoopChain (v i) (u i) ∧
        ((T.twistedChainComplex ρ γ).homologyπ 1).hom (z₁ i) = h 1 (Fin.cast (by simp) i) ∧
      ((T.twistedChainComplex ρ γ).iCycles 2).hom (z₂ i) =
          (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) ∧
        ((T.twistedChainComplex ρ γ).homologyπ 2).hom (z₂ i) = h 2 (Fin.cast (by simp) i))
    (hz' : ∀ i, ((T'.twistedChainComplex ρ γ').iCycles 1).hom (z₁' i) =
          T'.edgeLoopChain (v' i) (u' i) ∧
        ((T'.twistedChainComplex ρ γ').homologyπ 1).hom (z₁' i) = h' 1 (Fin.cast (by simp) i) ∧
      ((T'.twistedChainComplex ρ γ').iCycles 2).hom (z₂' i) =
          (fun q => (ε' i q.1 : ℂ) * u' i (q.1.vertex 0) q.2) ∧
        ((T'.twistedChainComplex ρ γ').homologyπ 2).hom (z₂' i) = h' 2 (Fin.cast (by simp) i)) :
    ∃ (P : ∀ k, Matrix (T'.Simplex k × Fin 3) (T.Simplex k × Fin 3) ℂ) (a : Fin n → ℂˣ),
      (∀ k, T'.twistedBoundary ρ γ' k * P (k + 1) = P k * T.twistedBoundary ρ γ k) ∧
      Torsion.matTorsion (Torsion.coneMat (T'.twistedBoundary ρ γ') (T.twistedBoundary ρ γ) P) =
        (LocalSystem.ofRepresentation γ' ρ).coneTorsion T T' ∧
      (∀ i, ∃ (y : (T.twistedChainComplex ρ γ).cycles 1)
        (y' : (T'.twistedChainComplex ρ γ').cycles 1) (s : ℤˣ),
          ((T'.twistedChainComplex ρ γ').iCycles 1).hom y' =
            P 1 *ᵥ (((T.twistedChainComplex ρ γ).iCycles 1).hom y :
              T.Simplex 1 × Fin 3 → ℂ) ∧
          ((T.twistedChainComplex ρ γ).homologyπ 1).hom y = h 1 (Fin.cast (by simp) i) ∧
          ((T'.twistedChainComplex ρ γ').homologyπ 1).hom y' =
            ((s : ℤ) : ℂ) • (a i : ℂ) • h' 1 (Fin.cast (by simp) i)) ∧
      ∀ i, ∃ (y : (T.twistedChainComplex ρ γ).cycles 2)
        (y' : (T'.twistedChainComplex ρ γ').cycles 2) (s : ℤˣ),
          ((T'.twistedChainComplex ρ γ').iCycles 2).hom y' =
            P 2 *ᵥ (((T.twistedChainComplex ρ γ).iCycles 2).hom y :
              T.Simplex 2 × Fin 3 → ℂ) ∧
          ((T.twistedChainComplex ρ γ).homologyπ 2).hom y = h 2 (Fin.cast (by simp) i) ∧
          ((T'.twistedChainComplex ρ γ').homologyπ 2).hom y' =
            ((s : ℤ) : ℂ) • (a i : ℂ) • h' 2 (Fin.cast (by simp) i) := by
  classical
  let D : ∀ k, (T.Simplex k →₀ (Fin 3 → ℂ)) →ₗ[ℂ] (T.Simplex k →₀ (Fin 3 → ℂ)) := fun k =>
    gauge T T (fun _ s => s) (fun k s => pathGauge ρ γ γ' (s.toSingular (vertices k 0))) k
  have hD : ∀ k w,
      D k w = coeffMap (fun x => (pathGauge ρ γ γ' x).toLinearMap.toAddMonoidHom) T k w :=
    fun k w => (coeffMap_eq_gauge (pathGauge ρ γ γ') T w).symm
  obtain ⟨N, hN, hZ⟩ := (((LocalSystem.ofRepresentation γ' ρ).eventually_isFineFor T T').and
    ((LocalSystem.trivial X ℤ ℤ).eventually_isFineFor T T')).exists
  let P : ∀ k, Matrix (T'.Simplex k × Fin 3) (T.Simplex k × Fin 3) ℂ := fun k =>
    (LocalSystem.ofRepresentation γ' ρ).comparisonMatrix T T' N k * chainMatrix (D k)
  have hDM : ∀ k, chainMatrix (D k) * (LocalSystem.ofRepresentation γ ρ).boundaryMatrix T k =
      (LocalSystem.ofRepresentation γ' ρ).boundaryMatrix T k * chainMatrix (D (k + 1)) :=
    fun k => by
      simp only [LocalSystem.boundaryMatrix, ← chainMatrix_comp]
      refine congrArg _ (LinearMap.ext fun w => ?_)
      simp only [LinearMap.comp_apply, hD]
      exact LocalSystem.simplexBdry_coeffMap _ _ (pathGauge_intertwine ρ γ γ') T w
  have hPapply : ∀ k (w : T.Simplex k →₀ (Fin 3 → ℂ)), P k *ᵥ coordEquiv ℂ 3 _ w =
      coordEquiv ℂ 3 _ ((LocalSystem.ofRepresentation γ' ρ).comparison T T' N k
        (coeffMap (fun x => (pathGauge ρ γ γ' x).toLinearMap.toAddMonoidHom) T k w)) :=
    fun k w => by
      simp only [P, ← Matrix.mulVec_mulVec, chainMatrix_mulVec,
        LocalSystem.comparisonMatrix_mulVec, hD]
  have key : ∀ i, _ := fun i =>
    exists_comparison_classes ρ hN hZ (htorus i).some (hline i) (hA i) (hA' i) (hu0 i) (hu0' i)
      (hu i) (hu' i) (hloop i).1 (hloop' i).1 ((hloop i).2.1.trans (hloop' i).2.1.symm)
      (hloop i).2.2 (hloop' i).2.2
      (ne_zero_and_simplexBdry_eq_zero_of_class ρ (h 2) _ (hz i).2.2.1 (hz i).2.2.2).1
      (ne_zero_and_simplexBdry_eq_zero_of_class ρ (h' 2) _ (hz' i).2.2.1 (hz' i).2.2.2).1
      (ne_zero_and_simplexBdry_eq_zero_of_class ρ (h 2) _ (hz i).2.2.1 (hz i).2.2.2).2
      (ne_zero_and_simplexBdry_eq_zero_of_class ρ (h' 2) _ (hz' i).2.2.1 (hz' i).2.2.2).2
  choose a s d hd₁ hd₂ using key
  refine ⟨P, a, fun k => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← LocalSystem.boundaryMatrix_ofRepresentation,
      ← LocalSystem.boundaryMatrix_ofRepresentation,
      Matrix.mul_assoc, hDM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (LocalSystem.ofRepresentation γ' ρ).boundaryMatrix_mul_comparisonMatrix hN]
  · have hdet : ∀ k, (chainMatrix (D k)).det = 1 := fun k => by
      rw [det_chainMatrix_gauge
        (fun k T s => pathGauge ρ γ γ' (s.toSingular (vertices k 0))) T]
      refine Finset.prod_eq_one fun q _ => ?_
      rw [← hρ (FundamentalGroup.fromPath ((γ (q.toSingular (vertices k 0))).trans
        (γ' (q.toSingular (vertices k 0))).symm)), ← LinearMap.det_toLin']
      rfl
    rw [← (LocalSystem.ofRepresentation γ' ρ).coneTorsion_eq T T' hN,
      SpineCalculus.Torsion.matTorsion_coneMat_conj
        (D := fun _ => 1) (D' := fun k => chainMatrix (D k))
        (M₂ := T'.twistedBoundary ρ γ') (M'₂ := T.twistedBoundary ρ γ) (f₂ := P)
        (M := (LocalSystem.ofRepresentation γ' ρ).boundaryMatrix T')
        (M' := (LocalSystem.ofRepresentation γ' ρ).boundaryMatrix T)
        (f := (LocalSystem.ofRepresentation γ' ρ).comparisonMatrix T T' N)
        (fun k => by rw [det_one]; exact isUnit_one) (fun k => by rw [hdet]; exact isUnit_one)
        (fun k => by rw [Matrix.one_mul, Matrix.mul_one,
          LocalSystem.boundaryMatrix_ofRepresentation])
        (fun k => by rw [← LocalSystem.boundaryMatrix_ofRepresentation]; exact hDM k)
        (fun k => Matrix.one_mul _)
        (m := T.numVertices + T'.numVertices)
        (fun j hj => isEmpty_simplex_prod T' 3 (by omega))
        (fun j hj => isEmpty_simplex_prod T 3 (by omega))]
    simp [hdet]
  · refine ⟨z₁ i, (a i : ℂ) • z₁' i +
      ((T'.twistedChainComplex ρ γ').toCycles 2 1).hom (coordEquiv ℂ 3 _ (d i)), 1, ?_,
      (hz i).2.1, ?_⟩
    · rw [(hz i).1, map_add, map_smul, (hz' i).1, ← edgeLoopChain_eq T (fun k => ((hloop i).1 k).1),
        ← edgeLoopChain_eq T' (fun k => ((hloop' i).1 k).1), hPapply, hd₁ i, map_add, map_smul,
        ← LocalSystem.boundaryMatrix_mulVec, LocalSystem.boundaryMatrix_ofRepresentation]
      refine congrArg₂ (· + ·) rfl ?_
      exact (congrArg (fun f => f.hom (coordEquiv ℂ 3 _ (d i)))
        ((T'.twistedChainComplex ρ γ').toCycles_i 2 1)).trans
          (twistedChainComplex_d_two ρ T' γ' _)
    · rw [map_add, map_smul, (hz' i).2.1,
        show ((T'.twistedChainComplex ρ γ').homologyπ 1).hom
          (((T'.twistedChainComplex ρ γ').toCycles 2 1).hom (coordEquiv ℂ 3 _ (d i))) = 0 from
          congrArg (fun f => f.hom (coordEquiv ℂ 3 _ (d i)))
            ((T'.twistedChainComplex ρ γ').toCycles_comp_homologyπ 2 1),
        add_zero]
      simp
  · refine ⟨z₂ i, ((s i : ℤ) : ℂ) • (a i : ℂ) • z₂' i, s i, ?_, (hz i).2.2.2, ?_⟩
    · rw [(hz i).2.2.1, map_smul, map_smul, (hz' i).2.2.1, ← coordEquiv_signedChain,
        ← coordEquiv_signedChain, hPapply, hd₂ i, map_smul, map_smul]
      rfl
    · rw [map_smul, map_smul, (hz' i).2.2.2]

end SpineCalculus.Singular

end
