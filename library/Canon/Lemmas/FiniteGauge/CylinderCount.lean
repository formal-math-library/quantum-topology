/-
The Dijkgraaf–Witten state sum of a triangulated cylinder as an average over the points of a
principal bundle over the vertices.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.FiniteGauge.CylinderWeight

/-!
# The state sum of a cylinder averages over the points over the vertices

Let `C` be a triangulated cylinder over a triangulation `T` of `X`.  The flat colourings of `C`
whose restriction to the top end is the colouring of a principal bundle `P` over `X` with points
`t` over the vertices of `T` are the colourings of the product of `P` with the unit interval,
for the points over the vertices of `C` that are `t` at the top vertices: they correspond
bijectively to the choices of points of `P` at the bottom vertices and at the remaining
vertices.  The restriction of such a colouring to the bottom end is the colouring of `P` with
the points chosen at the bottom vertices, and, when `T` has no simplex of dimension greater
than `2`, its weight is the transgression phase from the bottom points to the top points
(`TriangulationB.Cylinder.Orientation.weight_colouring_mul_transgressionPhase`).  Hence the
value of the state sum of the cylinder at the colouring of `(P, t)` is the average over the
points `t'` of `P` over the vertices of `T` of the phase from `t'` to `t` times the value at
the colouring of `(P, t')`.

## Main definitions

* `FiniteGauge.PrincipalBundleB.prodInterval`: the product of a principal bundle with the unit
  interval, a principal bundle over the cylinder.
* `FiniteGauge.PrincipalBundleB.cylinderFraming`: points of the product bundle over the vertices
  of a cylinder, from points of the bundle at the top, bottom and remaining vertices.

## Main results

* `FiniteGauge.PrincipalBundleB.colouring_map_eq`, `restrictTop_colouring`,
  `restrictBottom_colouring`: the colouring of a bundle over a cylinder restricts on the ends
  to the colourings of the bundle over `X` from which it is pulled back.
* `TriangulationB.Cylinder.stateSum_apply_colouring`: the formula for the state sum.
-/

open CategoryTheory Simplicial MulOpposite

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The action of the group on the product of the total space of a principal bundle with the
unit interval: it acts on the first factor. -/
@[reducible]
def prodIntervalMulAction (P : PrincipalBundleB Γ X) :
    MulAction Γᵐᵒᵖ (P.TotalSpace × unitInterval) where
  smul g e := (g • e.1, e.2)
  one_smul e := Prod.ext (one_smul _ e.1) rfl
  mul_smul g h e := Prod.ext (mul_smul g h e.1) rfl

/-- The product of the projection of a principal bundle with the identity of the unit interval
is the quotient by the action on the first factor. -/
theorem isQuotientCoveringMap_prodMap (P : PrincipalBundleB Γ X) :
    @IsQuotientCoveringMap _ _ _ _ (Prod.map P.proj (id : unitInterval → unitInterval)) Γᵐᵒᵖ _
      P.prodIntervalMulAction := by
  let := P.prodIntervalMulAction
  exact
    { toIsQuotientMap := (P.isQuotientCoveringMap.isCoveringMap.isOpenMap.prodMap
        IsOpenMap.id).isQuotientMap
          (P.isQuotientCoveringMap.isCoveringMap.continuous.prodMap continuous_id)
          (P.isQuotientCoveringMap.surjective.prodMap Function.surjective_id)
      continuous_const_smul := fun g =>
        ((P.isQuotientCoveringMap.continuous_const_smul g).comp continuous_fst).prodMk
          continuous_snd
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        constructor
        · intro h
          obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
            (congrArg Prod.fst h)
          exact ⟨g, Prod.ext hg (congrArg Prod.snd h).symm⟩
        · rintro ⟨g, rfl⟩
          exact Prod.ext (P.isQuotientCoveringMap.map_smul g) rfl
      disjoint := fun e => by
        obtain ⟨U, hU, hdisj⟩ := P.isQuotientCoveringMap.disjoint e.1
        refine ⟨U ×ˢ Set.univ, prod_mem_nhds hU Filter.univ_mem, fun g hg => hdisj g ?_⟩
        obtain ⟨_, ⟨a, ha, rfl⟩, ha'⟩ := hg
        exact ⟨g • a.1, ⟨a.1, ha.1, rfl⟩, ha'.1⟩ }

/-- The product of a principal bundle over `X` with the unit interval, a principal bundle over
`X × [0, 1]`: the group acts on the first factor. -/
def prodInterval (P : PrincipalBundleB Γ X) : PrincipalBundleB Γ (X × unitInterval) where
  TotalSpace := P.TotalSpace × unitInterval
  mulAction := P.prodIntervalMulAction
  proj := Prod.map P.proj id
  isQuotientCoveringMap := P.isQuotientCoveringMap_prodMap

end PrincipalBundleB

end FiniteGauge

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X}

/-- The edge of a `1`-simplex from its first to its second vertex is the simplex. -/
theorem Simplex.edge_zero_one (e : T.Simplex 1) (h : (0 : Fin 2) < 1) : e.edge 0 1 h = e := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_)
  · exact Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
      (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))
  · rw [e.2.2]
    exact (Finset.card_pair (e.vertex.strictMono h).ne).ge

namespace Cylinder

/-- The point of the cylinder at the top copy of a vertex of `T` is that vertex at height
`1`. -/
theorem toHomeomorph_vertex_top (C : T.Cylinder) (i : Fin T.numVertices) :
    C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex (C.top i)) =
      (T.toHomeomorph (T.complex.vertex i), 1) := by
  let s : T.Simplex 0 := ⟨{i}, T.singleton_mem i, Finset.card_singleton i⟩
  have hs : s.vertex 0 = i := by
    have h := Finset.orderEmbOfFin_mem s.1 s.2.2 0
    exact Finset.mem_singleton.mp h
  have h := C.toSingular_top s (stdSimplex.vertex 0)
  rwa [show (s.map C.top C.top_mem).toSingular (stdSimplex.vertex 0) = _ from
      FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex _ 0,
    show s.toSingular (stdSimplex.vertex 0) = _ from
      FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex s 0, Simplex.map_vertex, hs] at h

/-- The point of the cylinder at the bottom copy of a vertex of `T` is that vertex at height
`0`. -/
theorem toHomeomorph_vertex_bottom (C : T.Cylinder) (i : Fin T.numVertices) :
    C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex (C.bottom i)) =
      (T.toHomeomorph (T.complex.vertex i), 0) := by
  let s : T.Simplex 0 := ⟨{i}, T.singleton_mem i, Finset.card_singleton i⟩
  have hs : s.vertex 0 = i := by
    have h := Finset.orderEmbOfFin_mem s.1 s.2.2 0
    exact Finset.mem_singleton.mp h
  have h := C.toSingular_bottom s (stdSimplex.vertex 0)
  rwa [show (s.map C.bottom C.bottom_mem).toSingular (stdSimplex.vertex 0) = _ from
      FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex _ 0,
    show s.toSingular (stdSimplex.vertex 0) = _ from
      FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex s 0, Simplex.map_vertex, hs] at h

/-- The top copy of a vertex is not the bottom copy of a vertex. -/
theorem top_ne_bottom (C : T.Cylinder) (i j : Fin T.numVertices) : C.top i ≠ C.bottom j := by
  intro h
  have h1 := C.toHomeomorph_vertex_top i
  rw [h, C.toHomeomorph_vertex_bottom j] at h1
  exact zero_ne_one (congrArg Prod.snd h1)

end Cylinder

end TriangulationB

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The transport along a path depends only on the path as a map. -/
theorem transport_eq_of_forall_eq (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    {x y x' y' : X} (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ t = γ' t) :
    P.transport S γ = P.transport S γ' := by
  have hx : x = x' := by rw [← γ.source, ← γ'.source]; exact h 0
  have hy : y = y' := by rw [← γ.target, ← γ'.target]; exact h 1
  subst hx hy
  rw [show γ = γ' from Path.ext (funext h)]

/-- The colour of an edge of a simplex, for the points over the vertices given by a choice of a
point in every fibre, is the transport along the edge. -/
theorem colouring_edge_eq_transport (P : PrincipalBundleB Γ X) (T : TriangulationB X)
    (S : ∀ x, P.proj ⁻¹' {x}) {d : ℕ} (s : T.Simplex d) (a b : Fin (d + 1)) (hab : a < b) :
    P.colouring T (P.vertexPoints T S) (s.edge a b hab) =
      P.transport S (SingularSimplex.vertexPath s.toSSet a b) := by
  obtain ⟨S₁, hS₁, hval⟩ := P.exists_section_edgeValue_eq_colouring T (P.vertexPoints T S)
  rw [← hval s a b hab]
  change P.transport S₁ (SingularSimplex.vertexPath s.toSSet a b) = _
  refine P.transport_congr _ ?_ ?_
  · rw [toMap_toSSet_vertex]
    exact Subtype.ext (hS₁ _)
  · rw [toMap_toSSet_vertex]
    exact Subtype.ext (hS₁ _)

/-- A map of total spaces of principal bundles that commutes with the group is injective on
every fibre. -/
theorem eq_of_map_eq {Y : Type*} [TopologicalSpace Y] {Q : PrincipalBundleB Γ Y}
    {P : PrincipalBundleB Γ X} {F : Q.TotalSpace → P.TotalSpace}
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e) {e e' : Q.TotalSpace}
    (hproj : Q.proj e = Q.proj e') (h : F e = F e') : e = e' := by
  obtain ⟨g, rfl⟩ := Q.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp hproj
  have hg : g = 1 := by
    refine P.isQuotientCoveringMap.isCancelSMul.right_cancel' g 1 (F e') ?_
    rw [one_smul, ← hFΓ]
    exact h
  rw [hg]
  exact one_smul _ e'

/-- **Colourings of an end of a cylinder.** Let `Q` be a principal bundle over `X × [0, 1]`
with a map `F` to a principal bundle `P` over `X` that covers the projection, and let the
vertices of a triangulation `T` of `X` be embedded in those of a triangulation `W` of the
cylinder so that the copy of every edge of `T` is this edge at a fixed height.  If points of
`Q` over the vertices of `W` are sent by `F` to given points of `P` over the vertices of `T`,
the colour of the copy of an edge in the colouring of `Q` is its colour in the colouring of
`P`. -/
theorem colouring_map_eq {T : TriangulationB X} {W : TriangulationB (X × unitInterval)}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) (a : unitInterval)
    (hsing : ∀ (e : T.Simplex 1) (p : stdSimplex ℝ (Fin 2)),
      (e.map φ hφ).toSingular p = (e.toSingular p, a))
    (Q : PrincipalBundleB Γ (X × unitInterval)) (P : PrincipalBundleB Γ X)
    {F : Q.TotalSpace → P.TotalSpace} (hF : Continuous F)
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = (Q.proj e).1)
    (τ : ∀ w, Q.proj ⁻¹' {W.toHomeomorph (W.complex.vertex w)})
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (h : ∀ i, (t i : P.TotalSpace) = F (τ (φ i))) (e : T.Simplex 1) :
    Q.colouring W τ (e.map φ hφ) = P.colouring T t e := by
  obtain ⟨S', hS'⟩ := exists_section_map P Q ⟨Prod.fst, continuous_fst⟩ hFΓ hFp
    (P.extendPoints T t)
  have key : ∀ {x x' : X}, x = x' →
      (P.extendPoints T t x : P.TotalSpace) = P.extendPoints T t x' := by
    rintro x _ rfl
    rfl
  have hend : ∀ k : Fin 2,
      Q.extendPoints W τ (SingularSimplex.toMap (e.map φ hφ).toSSet (stdSimplex.vertex k)) =
        S' (SingularSimplex.toMap (e.map φ hφ).toSSet (stdSimplex.vertex k)) := by
    intro k
    have hv := hsing e (stdSimplex.vertex k)
    rw [show (e.map φ hφ).toSingular (stdSimplex.vertex k) = _ from toMap_toSSet_vertex _ k,
      show e.toSingular (stdSimplex.vertex k) = _ from toMap_toSSet_vertex e k,
      TriangulationB.Simplex.map_vertex] at hv
    rw [toMap_toSSet_vertex, TriangulationB.Simplex.map_vertex]
    refine Subtype.ext (eq_of_map_eq hFΓ ?_ ?_)
    · exact (Q.extendPoints W τ _).2.trans (S' _).2.symm
    · rw [hS']
      have h1 : (Q.extendPoints W τ (W.toHomeomorph (W.complex.vertex (φ (e.vertex k)))) :
          Q.TotalSpace) = τ (φ (e.vertex k)) :=
        congrArg Subtype.val (congrFun (Q.vertexPoints_extendPoints W τ) (φ (e.vertex k)))
      have h2 : (P.extendPoints T t (T.toHomeomorph (T.complex.vertex (e.vertex k))) :
          P.TotalSpace) = t (e.vertex k) :=
        congrArg Subtype.val (congrFun (P.vertexPoints_extendPoints T t) (e.vertex k))
      rw [h1, ← h, ← h2]
      exact (key (congrArg Prod.fst hv)).symm
  have h3 : Q.colouring W τ (e.map φ hφ) =
      Q.transport (Q.extendPoints W τ)
        (SingularSimplex.vertexPath (e.map φ hφ).toSSet 0 1) := by
    conv_lhs => rw [← Q.vertexPoints_extendPoints W τ,
      ← (e.map φ hφ).edge_zero_one (by decide)]
    exact Q.colouring_edge_eq_transport W _ _ 0 1 _
  have h4 : P.colouring T t e =
      P.transport (P.extendPoints T t) (SingularSimplex.vertexPath e.toSSet 0 1) := by
    conv_lhs => rw [← P.vertexPoints_extendPoints T t, ← e.edge_zero_one (by decide)]
    exact P.colouring_edge_eq_transport T _ _ 0 1 _
  rw [h3, h4, Q.transport_congr _ (hend 0) (hend 1),
    transport_map P Q ⟨Prod.fst, continuous_fst⟩ hF hFΓ hFp (P.extendPoints T t) S' hS']
  refine P.transport_eq_of_forall_eq _ _ _ fun x => ?_
  exact congrArg Prod.fst (hsing e _)

/-- The colouring of a bundle over a cylinder restricts on the top end to the colouring of the
bundle over `X` of which it is the pull-back, with the images of the points over the top
vertices. -/
theorem restrictTop_colouring {T : TriangulationB X} (C : T.Cylinder)
    (Q : PrincipalBundleB Γ (X × unitInterval)) (P : PrincipalBundleB Γ X)
    {F : Q.TotalSpace → P.TotalSpace} (hF : Continuous F)
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = (Q.proj e).1)
    (τ : ∀ w, Q.proj ⁻¹' {C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)})
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (h : ∀ i, (t i : P.TotalSpace) = F (τ (C.top i))) :
    C.restrictTop (Q.colouring C.toTriangulationB τ) = P.colouring T t :=
  TriangulationB.FlatColouring.ext' fun e =>
    colouring_map_eq C.top C.top_mem 1 (fun e p => C.toSingular_top e p) Q P hF hFΓ hFp τ t h e

/-- The colouring of a bundle over a cylinder restricts on the bottom end to the colouring of
the bundle over `X` of which it is the pull-back, with the images of the points over the bottom
vertices. -/
theorem restrictBottom_colouring {T : TriangulationB X} (C : T.Cylinder)
    (Q : PrincipalBundleB Γ (X × unitInterval)) (P : PrincipalBundleB Γ X)
    {F : Q.TotalSpace → P.TotalSpace} (hF : Continuous F)
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = (Q.proj e).1)
    (τ : ∀ w, Q.proj ⁻¹' {C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)})
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (h : ∀ i, (t i : P.TotalSpace) = F (τ (C.bottom i))) :
    C.restrictBottom (Q.colouring C.toTriangulationB τ) = P.colouring T t :=
  TriangulationB.FlatColouring.ext' fun e =>
    colouring_map_eq C.bottom C.bottom_mem 0 (fun e p => C.toSingular_bottom e p) Q P hF hFΓ hFp
      τ t h e

section Framing

variable {T : TriangulationB X} (C : T.Cylinder) (P : PrincipalBundleB Γ X)

open Classical in
/-- Points of a principal bundle `P` over the first coordinates of the vertices of a cylinder
over `T`, from points `t₁`, `t₀` over the vertices of `T`, used at the top and at the bottom
vertices, and points `ρ` at the other vertices. -/
noncomputable def cylinderPoint (t₁ t₀ : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    (ρ : ∀ r : {w // w ∉ Set.range C.top ∧ w ∉ Set.range C.bottom}, P.proj ⁻¹'
      {(C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex r.1)).1})
    (w : Fin C.toTriangulationB.numVertices) : P.TotalSpace :=
  if h : w ∈ Set.range C.top then (t₁ h.choose : P.TotalSpace)
  else if h' : w ∈ Set.range C.bottom then (t₀ h'.choose : P.TotalSpace)
  else (ρ ⟨w, h, h'⟩ : P.TotalSpace)

variable (t₁ t₀ : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
  (ρ : ∀ r : {w // w ∉ Set.range C.top ∧ w ∉ Set.range C.bottom}, P.proj ⁻¹'
    {(C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex r.1)).1})

/-- At the top copy of a vertex the point is the one given there. -/
theorem cylinderPoint_top (i : Fin T.numVertices) :
    P.cylinderPoint C t₁ t₀ ρ (C.top i) = t₁ i := by
  have h : C.top i ∈ Set.range C.top := ⟨i, rfl⟩
  rw [cylinderPoint, dif_pos h]
  exact congrArg (fun k => (t₁ k : P.TotalSpace)) (C.top.injective h.choose_spec)

/-- At the bottom copy of a vertex the point is the one given there. -/
theorem cylinderPoint_bottom (i : Fin T.numVertices) :
    P.cylinderPoint C t₁ t₀ ρ (C.bottom i) = t₀ i := by
  have h : C.bottom i ∉ Set.range C.top := fun ⟨j, hj⟩ => C.top_ne_bottom j i hj
  have h' : C.bottom i ∈ Set.range C.bottom := ⟨i, rfl⟩
  rw [cylinderPoint, dif_neg h, dif_pos h']
  exact congrArg (fun k => (t₀ k : P.TotalSpace)) (C.bottom.injective h'.choose_spec)

/-- At a vertex that is neither a top nor a bottom vertex the point is the one given there. -/
theorem cylinderPoint_rest (r : {w // w ∉ Set.range C.top ∧ w ∉ Set.range C.bottom}) :
    P.cylinderPoint C t₁ t₀ ρ r.1 = ρ r := by
  rw [cylinderPoint, dif_neg r.2.1, dif_neg r.2.2]

/-- The point at a vertex of the cylinder lies over the first coordinate of the vertex. -/
theorem proj_cylinderPoint (w : Fin C.toTriangulationB.numVertices) :
    P.proj (P.cylinderPoint C t₁ t₀ ρ w) =
      (C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)).1 := by
  by_cases h : w ∈ Set.range C.top
  · obtain ⟨i, rfl⟩ := h
    rw [cylinderPoint_top, C.toHomeomorph_vertex_top]
    exact (t₁ i).2
  · by_cases h' : w ∈ Set.range C.bottom
    · obtain ⟨i, rfl⟩ := h'
      rw [cylinderPoint_bottom, C.toHomeomorph_vertex_bottom]
      exact (t₀ i).2
    · rw [P.cylinderPoint_rest C t₁ t₀ ρ ⟨w, h, h'⟩]
      exact (ρ ⟨w, h, h'⟩).2

/-- Points of the product of a principal bundle `P` with the unit interval over the vertices
of a cylinder over `T`, from points `t₁`, `t₀` of `P` over the vertices of `T`, used at the top
and at the bottom vertices, and points `ρ` at the other vertices. -/
noncomputable def cylinderFraming (w : Fin C.toTriangulationB.numVertices) :
    P.prodInterval.proj ⁻¹'
      {C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)} :=
  ⟨(P.cylinderPoint C t₁ t₀ ρ w,
    (C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)).2),
    Prod.ext (P.proj_cylinderPoint C t₁ t₀ ρ w) rfl⟩

end Framing

end PrincipalBundleB

end FiniteGauge

namespace TriangulationB

namespace Cylinder

open FiniteGauge FiniteGauge.PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Every point of a cylinder can be joined to the top copy of a vertex. -/
theorem exists_joined_vertex_top {T : TriangulationB X} (C : T.Cylinder) (y : X × unitInterval) :
    ∃ i, Joined (C.toTriangulationB.toHomeomorph
      (C.toTriangulationB.complex.vertex (C.top i))) y := by
  obtain ⟨i, ⟨γ⟩⟩ := T.exists_joined_vertex y.1
  have hI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨γ'⟩ := hI.joined 1 y.2
  refine ⟨i, ?_⟩
  rw [C.toHomeomorph_vertex_top]
  exact ⟨γ.prod γ'⟩

/-- The number of vertices of a cylinder that are neither top nor bottom vertices. -/
theorem card_rest {T : TriangulationB X} (C : T.Cylinder) :
    Nat.card {w // w ∉ Set.range C.top ∧ w ∉ Set.range C.bottom} +
      (T.numVertices + T.numVertices) = C.toTriangulationB.numVertices := by
  classical
  have h1 : Nat.card {w // w ∉ Set.range C.top ∧ w ∉ Set.range C.bottom} =
      (Finset.univ \ (Finset.univ.image C.top ∪ Finset.univ.image C.bottom)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp
  have h2 : (Finset.univ.image C.top ∪ Finset.univ.image C.bottom).card =
      T.numVertices + T.numVertices := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ C.top.injective,
      Finset.card_image_of_injective _ C.bottom.injective, Finset.card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw'
    exact C.top_ne_bottom i j hj.symm
  rw [h1, ← h2, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- **The state sum of a cylinder averages over the points over the vertices.** Let `T` be a
triangulation without simplices of dimension greater than `2`, oriented by `o`, let `C` be a
triangulated cylinder over `T` with an orientation `ε`, `Γ` a finite group and `ω` a
circle-valued `3`-cocycle of `Γ`.  Then the value of the state sum of `C` on a function `f` at
the colouring of a bundle `P` with points `t` over the vertices of `T` is `|Γ| ^ (-v)` times the
sum, over the points `t'` of `P` over the `v` vertices of `T`, of the transgression phase from
`t'` to `t` times the value of `f` at the colouring of `(P, t')`. -/
theorem stateSum_apply_colouring [Finite Γ] {T : TriangulationB X} {o : T.Orientation 2}
    (hT : ∀ s ∈ T.faces, s.card ≤ 3) (C : T.Cylinder) (ε : C.Orientation o)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    C.stateSum ε ω f (P.colouring T t) = (Nat.card Γ : ℂ)⁻¹ ^ T.numVertices *
      ∑ᶠ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
        (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t') := by
  classical
  set W := C.toTriangulationB with hW
  let Q := P.prodInterval
  let R := {w : Fin W.numVertices // w ∉ Set.range C.top ∧ w ∉ Set.range C.bottom}
  let A := ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}
  let B := ∀ r : R, P.proj ⁻¹' {(W.toHomeomorph (W.complex.vertex r.1)).1}
  let Φ : A × B → W.FlatColouring Γ := fun x =>
    Q.colouring W (P.cylinderFraming C t x.1 x.2)
  have hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), (g • e).1 = g • e.1 := fun g e => rfl
  have hFp : ∀ e : Q.TotalSpace, P.proj e.1 = (Q.proj e).1 := fun e => rfl
  have hΦtop : ∀ x, C.restrictTop (Φ x) = P.colouring T t := fun x =>
    restrictTop_colouring C Q P continuous_fst hFΓ hFp _ t fun i =>
      (P.cylinderPoint_top C t x.1 x.2 i).symm
  have hΦbot : ∀ x, C.restrictBottom (Φ x) = P.colouring T x.1 := fun x =>
    restrictBottom_colouring C Q P continuous_fst hFΓ hFp _ x.1 fun i =>
      (P.cylinderPoint_bottom C t x.1 x.2 i).symm
  have hΦw : ∀ x, ε.weight ω (Φ x) = P.framingPhase ω o x.1 t := by
    intro x
    have h := ε.weight_colouring_mul_transgressionPhase hT hω Q
      (P.cylinderFraming C t x.1 x.2) P Prod.fst continuous_fst hFΓ hFp
      (P.extendPoints T x.1) (P.extendPoints T x.1) (P.extendPoints T t)
      (fun i => (congrArg Subtype.val (congrFun (P.vertexPoints_extendPoints T x.1) i)).trans
        (P.cylinderPoint_bottom C t x.1 x.2 i).symm)
      (fun i => (congrArg Subtype.val (congrFun (P.vertexPoints_extendPoints T t) i)).trans
        (P.cylinderPoint_top C t x.1 x.2 i).symm)
    rw [P.transgressionPhase_self hω, mul_one] at h
    exact h
  have hΦinj : Function.Injective Φ := by
    intro x x' hxx'
    obtain ⟨φ, hφ⟩ := exists_hom_of_colouring_eq W Q Q (P.cylinderFraming C t x.1 x.2)
      (P.cylinderFraming C t x'.1 x'.2) hxx'
    have hφ1 : φ = 𝟙 Q := by
      refine hom_ext_of_framing (fun i => W.toHomeomorph (W.complex.vertex (C.top i)))
        C.exists_joined_vertex_top (fun i => P.cylinderFraming C t x.1 x.2 (C.top i))
        fun i => ?_
      rw [hφ]
      refine Prod.ext ?_ rfl
      exact (P.cylinderPoint_top C t x'.1 x'.2 i).trans
        (P.cylinderPoint_top C t x.1 x.2 i).symm
    have hpt : ∀ w, P.cylinderPoint C t x.1 x.2 w = P.cylinderPoint C t x'.1 x'.2 w := by
      intro w
      have h := hφ w
      rw [hφ1] at h
      exact congrArg Prod.fst h
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun r => Subtype.ext ?_)
    · have h := hpt (C.bottom i)
      rwa [cylinderPoint_bottom, cylinderPoint_bottom] at h
    · have h := hpt r.1
      rwa [cylinderPoint_rest, cylinderPoint_rest] at h
  have hΦsurj : ∀ c, C.restrictTop c = P.colouring T t → ∃ x, Φ x = c := by
    intro c hc
    obtain ⟨Q', τ', rfl⟩ := exists_colouring_eq W c
    obtain ⟨P', F', hF', hF'Γ, hF'p⟩ := Q'.exists_map_fst
    have hvert : ∀ w, P'.proj (F' (τ' w)) = (W.toHomeomorph (W.complex.vertex w)).1 :=
      fun w => (hF'p _).trans (congrArg Prod.fst (τ' w).2)
    let t₁' : ∀ i, P'.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)} := fun i =>
      ⟨F' (τ' (C.top i)), (hvert _).trans (congrArg Prod.fst (C.toHomeomorph_vertex_top i))⟩
    have h1 : C.restrictTop (Q'.colouring W τ') = P'.colouring T t₁' :=
      restrictTop_colouring C Q' P' hF' hF'Γ hF'p τ' t₁' fun i => rfl
    obtain ⟨ψ, hψ⟩ := exists_hom_of_colouring_eq T P' P t₁' t (h1.symm.trans hc)
    let t₀ : A := fun i => ⟨ψ.toFun (F' (τ' (C.bottom i))), (ψ.proj_toFun _).trans
      ((hvert _).trans (congrArg Prod.fst (C.toHomeomorph_vertex_bottom i)))⟩
    let ρ : B := fun r => ⟨ψ.toFun (F' (τ' r.1)), (ψ.proj_toFun _).trans (hvert _)⟩
    let G : Q' ⟶ Q :=
      { toFun := fun e => (ψ.toFun (F' e), (Q'.proj e).2)
        continuous_toFun := (ψ.continuous_toFun.comp hF').prodMk
          (continuous_snd.comp Q'.isQuotientCoveringMap.isCoveringMap.continuous)
        map_smul' := fun g e => by
          have h2 : (Q'.proj (g • e)).2 = (Q'.proj e).2 :=
            congrArg Prod.snd (Q'.isQuotientCoveringMap.map_smul g)
          exact Prod.ext ((congrArg ψ.toFun (hF'Γ g e)).trans (ψ.map_smul' g _)) h2
        proj_toFun := fun e => Prod.ext ((ψ.proj_toFun _).trans (hF'p e)) rfl }
    refine ⟨(t₀, ρ), ?_⟩
    refine colouring_eq_of_hom W G τ' (P.cylinderFraming C t t₀ ρ) fun w => ?_
    have h2 : (Q'.proj (τ' w)).2 = (W.toHomeomorph (W.complex.vertex w)).2 :=
      congrArg Prod.snd (τ' w).2
    refine Prod.ext ?_ h2
    change ψ.toFun (F' (τ' w)) = P.cylinderPoint C t t₀ ρ w
    by_cases h : w ∈ Set.range C.top
    · obtain ⟨i, rfl⟩ := h
      rw [cylinderPoint_top]
      exact hψ i
    · by_cases h' : w ∈ Set.range C.bottom
      · obtain ⟨i, rfl⟩ := h'
        rw [cylinderPoint_bottom]
      · rw [P.cylinderPoint_rest C t t₀ ρ ⟨w, h, h'⟩]
  -- the sum over the colourings of the cylinder as a sum over the points
  have hsum : ∑ᶠ c : W.FlatColouring Γ, (if C.restrictTop c = P.colouring T t then
      (ε.weight ω c : ℂ) * f (C.restrictBottom c) else 0) =
      ∑ᶠ x : A × B, (P.framingPhase ω o x.1 t : ℂ) * f (P.colouring T x.1) := by
    have hbij : Set.BijOn Φ Set.univ {c | C.restrictTop c = P.colouring T t} :=
      ⟨fun x _ => hΦtop x, hΦinj.injOn, fun c hc => by
        obtain ⟨x, hx⟩ := hΦsurj c hc
        exact ⟨x, trivial, hx⟩⟩
    have h1 := finsum_mem_eq_of_bijOn
      (f := fun x : A × B => (P.framingPhase ω o x.1 t : ℂ) * f (P.colouring T x.1))
      (g := fun c => (ε.weight ω c : ℂ) * f (C.restrictBottom c)) Φ hbij
      (fun x _ => by rw [hΦw, hΦbot])
    rw [finsum_mem_univ] at h1
    rw [h1, finsum_mem_def]
    refine finsum_congr fun c => ?_
    by_cases hc : C.restrictTop c = P.colouring T t
    · rw [if_pos hc, Set.indicator_of_mem (show c ∈ {c | C.restrictTop c = P.colouring T t}
        from hc)]
    · rw [if_neg hc, Set.indicator_of_notMem (show c ∉ {c | C.restrictTop c = P.colouring T t}
        from hc)]
  have hfinA : Finite A :=
    haveI := fun i => P.finite_fiber (T.toHomeomorph (T.complex.vertex i))
    inferInstance
  have hfinB : Finite B :=
    haveI := fun r : R => P.finite_fiber (W.toHomeomorph (W.complex.vertex r.1)).1
    inferInstance
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hprod : ∑ᶠ x : A × B, (P.framingPhase ω o x.1 t : ℂ) * f (P.colouring T x.1) =
      (Nat.card Γ : ℂ) ^ Nat.card R *
        ∑ᶠ t' : A, (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t') := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ∑ _y : B, (P.framingPhase ω o a t : ℂ) * f (P.colouring T a) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      show Nat.card B = Nat.card Γ ^ Nat.card R from P.card_framing _, Nat.cast_pow]
  change (Nat.card Γ : ℂ)⁻¹ ^ (W.numVertices - T.numVertices) *
    ∑ᶠ c : W.FlatColouring Γ, (if C.restrictTop c = P.colouring T t then
      (ε.weight ω c : ℂ) * f (C.restrictBottom c) else 0) = _
  rw [hsum, hprod, ← mul_assoc]
  congr 1
  have hR : Nat.card R + (T.numVertices + T.numVertices) = W.numVertices := C.card_rest
  have hV : W.numVertices - T.numVertices = Nat.card R + T.numVertices := by omega
  have hcard : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hV, pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hcard, one_pow, one_mul]

end Cylinder

end TriangulationB
