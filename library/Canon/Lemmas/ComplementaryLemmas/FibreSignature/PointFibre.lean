/-
The fibres of dimension zero of a piecewise linear map to a sphere, and their signatures.
-/
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.LocalSign
import Canon.Lemmas.SimplicialComplex.DiscreteManifold

/-!
# Fibres of dimension zero

Let `F` be a map to `Σʳ` from an oriented rational homology manifold of the same dimension `r`, so
that the generic fibres have dimension zero.

* `ComplementaryLemmas.signature_eq_sum_sign`: the signature of an oriented fibre is the sum of the signs
  of its points.
* `ComplementaryLemmas.nonempty_orientedFibre`: a finite fibre at whose points the map has local signs is
  an oriented fibre.
* `ComplementaryLemmas.signature_eq_sum_localSign`: over a point in the interior of an `r`-simplex of `Σʳ`
  the signature is the sum of the local signs of the map.
-/

open AlgebraicTopology Geometry Topology

namespace ComplementaryLemmas

/-- A family followed by the empty family is the family itself. -/
theorem append_empty {α : Type*} {r : ℕ} (w : Fin r → α) (v : Fin 0 → α) :
    (Fin.append w v : Fin (r + 0) → α) = w :=
  funext fun i => Fin.append_left w v i

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E} [LinearOrder K.vertices] {r : ℕ}
  [LinearOrder (simplexSphereComplex r).vertices] {F : FibreSignature K r 0}
  {y : Fin (r + 2) → ℝ}

/-- The map of a fibre signature with values in the ambient space of the sphere. -/
def ambientMap (F : FibreSignature K r 0) (x : K.space) : Fin (r + 2) → ℝ := F.toFun x

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- The sign of the only frame of an oriented point is the orientation of the point. -/
theorem eq_sign_of_hasFrameSign {L : SimplicialComplex ℝ E} [LinearOrder L.vertices]
    {o : L.CycleOrientation 0} {t : L.abstractComplex.Simplex 0} {v : Fin 0 → E} {ε : ℤˣ}
    (h : HasFrameSign o t v ε) : o.sign t = ε := by
  obtain ⟨A, -, hA⟩ := h
  by_contra hne
  rw [Matrix.det_isEmpty, mul_one, Int.units_ne_iff_eq_neg.1 hne, mul_neg, Int.units_mul_self] at hA
  norm_num at hA

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- The only frame of an oriented point has the sign given by the orientation. -/
theorem hasFrameSign_sign {L : SimplicialComplex ℝ E} [LinearOrder L.vertices]
    (o : L.CycleOrientation 0) (t : L.abstractComplex.Simplex 0) (v : Fin 0 → E) :
    HasFrameSign o t v (o.sign t) := by
  refine ⟨1, fun j => j.elim0, ?_⟩
  rw [Matrix.det_isEmpty, mul_one, Int.units_mul_self]
  norm_num

/-- At the points of an oriented fibre of dimension zero the map has the signs of these points as
its local signs. -/
theorem hasLocalSign_of_orientedFibre (L : F.OrientedFibre y)
    (t : L.complex.abstractComplex.Simplex 0) : ∃ x : K.space,
      t.vertices.map (Function.Embedding.subtype _) = {(x : E)} ∧ ambientMap F x = y ∧
      HasLocalSign (n := r) F.orientation F.sphereOrientation (ambientMap F) x
        (letI := L.order; L.orientation.sign t) := by
  let := L.order
  obtain ⟨x, s, u, g, w, v, δ, ε, hx, hnear, hy, hw, hv, hwv⟩ := L.isInduced t
  have hwv' : HasFrameSign (n := r) F.orientation s w (δ * ε) := by
    have := append_empty w v
    exact this ▸ hwv
  obtain ⟨G, hG, hdet⟩ := exists_matrix_of_hasFrameSign (n := r) hwv' hw
  have hε : L.orientation.sign t = ε := eq_sign_of_hasFrameSign hv
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 t.card_eq
  have hxa : (x : E) = a := by
    have := (convexHull_range_vertex t).subset hx
    rw [ha] at this
    simpa using this
  have hfx : ambientMap F x = y := by
    have hmem : (x : E) ∈ L.complex.space :=
      hxa ▸ SimplicialComplex.vertices_subset_space a.2
    rw [L.space_eq] at hmem
    obtain ⟨x', hx', hxx'⟩ := hmem
    exact Subtype.ext hxx' ▸ hx'
  exact ⟨x, by rw [ha, hxa]; rfl, hfx, s, u, g, G, hnear, hfx ▸ hy, hG, by rw [hε]; exact hdet⟩

/-- An oriented fibre of dimension zero has no edges. -/
theorem isEmpty_simplex_one_of_orientedFibre (L : F.OrientedFibre y) :
    IsEmpty (L.complex.abstractComplex.Simplex 1) := by
  classical
  refine ⟨fun e => ?_⟩
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 e.card_eq
  obtain ⟨x, hx, -, hsign⟩ := hasLocalSign_of_orientedFibre L
    ⟨{a}, L.complex.abstractComplex.singleton_mem a, Finset.card_singleton a⟩
  have hxa : (a : E) = x := by simpa using hx
  have hsub : L.complex.space ⊆ K.space := by
    rw [L.space_eq]
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  have hfib : ∀ p : L.complex.space, ambientMap F ⟨p, hsub p.2⟩ = y := fun p => by
    obtain ⟨q, hq, hqp⟩ := L.space_eq.subset p.2
    exact (Subtype.ext hqp : q = ⟨p, hsub p.2⟩) ▸ hq
  let x' : L.complex.space := ⟨a, SimplicialComplex.vertices_subset_space a.2⟩
  have hx' : (⟨x', hsub x'.2⟩ : K.space) = x := Subtype.ext hxa
  have hincl : Continuous fun p : L.complex.space => (⟨p, hsub p.2⟩ : K.space) :=
    continuous_subtype_val.subtype_mk _
  have hev : ∀ᶠ p : L.complex.space in 𝓝 x', (p : E) = a := by
    have := hincl.continuousAt.eventually (hx'.symm ▸ hsign.eventually_eq)
    exact this.mono fun p hp => congrArg Subtype.val (hp ((hfib p).trans (hfib x').symm))
  have hmem : e.vertices.map (Function.Embedding.subtype _) ∈ L.complex.faces := e.mem
  have hva : (a : E) ∈ e.vertices.map (Function.Embedding.subtype _) := by simp [he]
  have hvb : (b : E) ∈ e.vertices.map (Function.Embedding.subtype _) := by simp [he]
  obtain ⟨t, ht, -, hp, hpa⟩ := exists_pos_of_eventually hev hmem
    (subset_convexHull ℝ _ hva) (subset_convexHull ℝ _ hvb)
  have hpa' : (1 - t) • (a : E) + t • (b : E) = a := hpa
  have hzero : t • ((b : E) - a) = 0 := by
    rw [← sub_eq_zero.2 hpa']
    module
  exact hab (Subtype.ext (sub_eq_zero.1 ((smul_eq_zero.1 hzero).resolve_left ht.ne'))).symm

/-- **Fibres of dimension zero.** The signature of an oriented fibre of dimension zero is the sum of
the signs of its points. -/
theorem signature_eq_sum_sign (L : F.OrientedFibre y)
    [Fintype (L.complex.abstractComplex.Simplex 0)] :
    L.signature = ∑ t : L.complex.abstractComplex.Simplex 0,
      ((letI := L.order; L.orientation.sign t : ℤˣ) : ℤ) := by
  let := L.order
  have := isEmpty_simplex_one_of_orientedFibre L
  exact complexSignature_zero (L := L.complex) L.orientation

/-- A finite fibre at whose points the map has local signs is an oriented fibre. -/
theorem nonempty_orientedFibre {S : Set K.space} (hS : S.Finite)
    (hy : ∀ x, ambientMap F x = y ↔ x ∈ S) {ε : K.space → ℤˣ}
    (hε : ∀ x ∈ S, HasLocalSign (n := r) F.orientation F.sphereOrientation (ambientMap F) x (ε x)) :
    Nonempty (F.OrientedFibre y) := by
  classical
  let A : Set E := Subtype.val '' S
  have hA : A.Finite := hS.image _
  let L := SimplicialComplex.ofPoints A
  have := hA.to_subtype
  obtain ⟨lo, -⟩ := exists_wellFoundedLT L.vertices
  let σ : E → ℤˣ := fun p => if h : p ∈ K.space then ε ⟨p, h⟩ else 1
  let oL : L.CycleOrientation 0 :=
    { finite := (SimplicialComplex.finite_faces_ofPoints_iff A).2 hA
      sign := fun t => σ (t.vertex 0)
      d_signedSum := by
        have h : (L.abstractComplex.simplicialChainComplex ℤ).d 0 (0 - 1) = 0 :=
          (L.abstractComplex.simplicialChainComplex ℤ).shape _ _ (by simp)
        rw [h]
        rfl }
  refine ⟨{ complex := L, order := lo, space_eq := ?_, isManifold := ?_, orientation := oL,
            isInduced := fun t => ?_ }⟩
  · have hS' : S = {x | (F.toFun x : Fin (r + 2) → ℝ) = y} := Set.ext fun x => (hy x).symm
    rw [← hS']
    exact SimplicialComplex.space_ofPoints A
  · exact (SimplicialComplex.isRationalHomologyManifold_ofPoints_zero_iff A).2 inferInstance
  · obtain ⟨x, hx, hxt⟩ : ((t.vertex 0 : L.vertices) : E) ∈ A :=
      (SimplicialComplex.space_ofPoints A).subset
        (SimplicialComplex.vertices_subset_space (t.vertex 0).2)
    obtain ⟨s, u, g, G, hnear, hu, hG, hdet⟩ := hε x hx
    obtain ⟨h1, h2⟩ := hasFrameSign_edge hG hdet
    refine ⟨x, s, u, g, edge s, Fin.elim0, _, ε x, ?_, hnear, ?_, h2, ?_, ?_⟩
    · rw [hxt]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · rw [← (hy x).2 hx]
      exact hu
    · have hsign : oL.sign t = ε x := by
        have : σ x = ε x := dif_pos x.2
        rw [← this, hxt]
      exact hsign ▸ hasFrameSign_sign oL t Fin.elim0
    · have := append_empty (edge s) Fin.elim0
      exact this.symm ▸ h1

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- A point of the sphere `Σʳ` all of whose coordinates but one are positive lies in only one
`r`-simplex: the one opposite to the vertex with the coordinate zero. -/
theorem map_vertices_eq_of_mem_facet {k : Fin (r + 2)} (hpos : ∀ j ≠ k, 0 < y j)
    (u : (simplexSphereComplex r).abstractComplex.Simplex r)
    (hu : y ∈ convexHull ℝ (Set.range fun k => (u.vertex k : Fin (r + 2) → ℝ))) :
    u.vertices.map (Function.Embedding.subtype _) =
      ({k}ᶜ : Finset (Fin (r + 2))).image fun j => (Pi.single j 1 : Fin (r + 2) → ℝ) := by
  classical
  symm
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have hjk : j ≠ k := by simpa using hj
    by_contra hnot
    refine (hpos j hjk).ne' ?_
    rw [convexHull_range_vertex] at hu
    refine convexHull_min (fun p hp => ?_)
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j)).convex hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
    have hreal : SimplicialComplex.IsBasisRealization (simplexSphereComplex r)
      (AbstractSimplicialComplex.simplexSphere r).toPreAbstractSimplicialComplex := rfl
    obtain ⟨i, -, hi⟩ := hreal.exists_single_eq_of_mem_vertices q.2
    have hij : i ≠ j := fun h => hnot (h ▸ hi ▸ hp)
    change (q : Fin (r + 2) → ℝ) j = 0
    rw [← hi, Pi.single_eq_of_ne hij.symm]
  · rw [Finset.card_map, u.card_eq, Finset.card_image_of_injective _
      SimplicialComplex.single_one_injective', Finset.card_compl, Fintype.card_fin,
      Finset.card_singleton]
    rfl

/-- The signature of an oriented fibre of dimension zero over a point of `Σʳ`, all of whose
coordinates but one are positive, is the sum of the local signs of the map at the points of the
fibre. -/
theorem signature_eq_sum_localSign {k : Fin (r + 2)} (hpos : ∀ j ≠ k, 0 < y j)
    {S : Finset K.space} (hy : ∀ x, ambientMap F x = y ↔ x ∈ S) {ε : K.space → ℤˣ}
    (hε : ∀ x ∈ S, HasLocalSign (n := r) F.orientation F.sphereOrientation (ambientMap F) x (ε x))
    (L : F.OrientedFibre y) : L.signature = ∑ x ∈ S, (ε x : ℤ) := by
  classical
  have hfin : Finite (L.complex.abstractComplex.Simplex 0) := by
    let := L.order
    have := L.orientation.finite.to_subtype
    exact Finite.of_injective
      (fun t : L.complex.abstractComplex.Simplex 0 =>
        (⟨t.vertices.map (Function.Embedding.subtype _), t.mem⟩ : L.complex.faces))
      fun t t' h => AbstractSimplicialComplex.Simplex.ext
        (Finset.map_injective _ (congrArg Subtype.val h))
  have := Fintype.ofFinite (L.complex.abstractComplex.Simplex 0)
  choose φ hφ hφy hφε using hasLocalSign_of_orientedFibre L
  rw [signature_eq_sum_sign]
  refine Finset.sum_bij (fun t _ => φ t) (fun t _ => (hy _).1 (hφy t)) (fun t _ t' _ h => ?_)
    (fun x hx => ?_) fun t _ => ?_
  · refine AbstractSimplicialComplex.Simplex.ext (Finset.map_injective
      (Function.Embedding.subtype (· ∈ L.complex.vertices)) ?_)
    exact (hφ t).trans ((congrArg (fun x : K.space => {(x : E)}) h).trans (hφ t').symm)
  · have hspace : L.complex.space = Subtype.val '' (S : Set K.space) := by
      rw [L.space_eq]
      exact congrArg _ (Set.ext hy)
    have hface : {(x : E)} ∈ L.complex.faces := by
      rw [SimplicialComplex.faces_eq_image_singleton_of_finite_space
        (hspace ▸ S.finite_toSet.image _), hspace]
      exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    let t : L.complex.abstractComplex.Simplex 0 :=
      ⟨{⟨x, hface⟩}, L.complex.abstractComplex.singleton_mem _, Finset.card_singleton _⟩
    refine ⟨t, Finset.mem_univ _, Subtype.ext (Finset.singleton_injective ?_)⟩
    rw [← hφ t]
    rfl
  · have := (hφε t).unique (hε _ ((hy _).1 (hφy t))) fun u u' hu hu' => by
      rw [hφy] at hu hu'
      exact AbstractSimplicialComplex.Simplex.ext (Finset.map_injective _
        ((map_vertices_eq_of_mem_facet hpos u hu).trans
          (map_vertices_eq_of_mem_facet hpos u' hu').symm))
    rw [this]

end ComplementaryLemmas
