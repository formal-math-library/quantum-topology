import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Chains
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Near
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# Simplices of a triangulation as singular chains with coefficients

The closed simplices are convex in their coordinates, so formal chains of vertices of one simplex
are realised in it.  The simplices with coefficients form chains with a boundary, embedded in the
singular chains.

## Main definitions

* `SpineCalculus.Singular.faceMap`, `SpineCalculus.Singular.cornerSimplex`
* `SpineCalculus.Singular.LocalSystem.realizeFace`, `SpineCalculus.Singular.ofSimplices`,
  `SpineCalculus.Singular.LocalSystem.simplexBdry`

## Main results

* `SpineCalculus.Singular.LocalSystem.bdry_ofSimplices`
* `SpineCalculus.Singular.ofSimplices_injective`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision TupleComplex AbstractSimplicialComplex SpineCalculus.Tuples

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {k : ℕ}

/-- A closed simplex, parametrised by its coordinates. -/
def faceMap (S : T.faces) : C(closedFace (S : Finset (Fin T.numVertices)), X) where
  toFun y := T.toHomeomorph ⟨y, closedFace_subset_realization T.complex S.2 y.2⟩
  continuous_toFun := T.toHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk _)

/-- A vertex as a point of a closed simplex; a vertex outside it gives the least one in it. -/
def corner (S : T.faces) (i : Fin T.numVertices) : closedFace (S : Finset (Fin T.numVertices)) :=
  if h : i ∈ (S : Finset (Fin T.numVertices)) then ⟨Pi.single i 1, single_mem_closedFace h⟩
  else ⟨Pi.single _ 1, single_mem_closedFace (Finset.min'_mem _ (T.nonempty_of_mem _ S.2))⟩

/-- The coordinates of a vertex of the simplex. -/
theorem coe_corner {S : T.faces} {i : Fin T.numVertices}
    (h : i ∈ (S : Finset (Fin T.numVertices))) :
    (corner T S i : Fin T.numVertices → ℝ) = Pi.single i 1 := by
  rw [corner, dif_pos h]

/-- A vertex of a closed simplex is a vertex of the triangulation. -/
theorem faceMap_corner {S : T.faces} {i : Fin T.numVertices}
    (h : i ∈ (S : Finset (Fin T.numVertices))) : faceMap T S (corner T S i) = T.vertex i :=
  coords_injective T <| by
    rw [coords_vertex, ← coe_corner T h]
    exact coords_toHomeomorph T _

/-- The inclusion of one closed simplex in another. -/
def faceIncl {S S' : T.faces}
    (h : (S' : Finset (Fin T.numVertices)) ⊆ (S : Finset (Fin T.numVertices))) :
    C(closedFace (S' : Finset (Fin T.numVertices)), closedFace (S : Finset (Fin T.numVertices))) :=
  ⟨Set.inclusion (closedFace_mono h), continuous_inclusion _⟩

/-- Inclusions of closed simplices commute with affine simplices. -/
theorem isAffineBetween_faceIncl {S S' : T.faces}
    (h : (S' : Finset (Fin T.numVertices)) ⊆ (S : Finset (Fin T.numVertices))) :
    IsAffineBetween (convex_closedFace _) (convex_closedFace _) (faceIncl T h) :=
  fun _ _ _ => Subtype.ext rfl

/-- An inclusion keeps the vertices. -/
theorem faceIncl_corner {S S' : T.faces}
    (h : (S' : Finset (Fin T.numVertices)) ⊆ (S : Finset (Fin T.numVertices)))
    {i : Fin T.numVertices} (hi : i ∈ (S' : Finset (Fin T.numVertices))) :
    faceIncl T h (corner T S' i) = corner T S i :=
  Subtype.ext <| by
    show (corner T S' i : Fin T.numVertices → ℝ) = _
    rw [coe_corner T hi, coe_corner T (h hi)]

/-- The straight singular simplex on vertices of a closed simplex. -/
def cornerSimplex (S : T.faces) (w : Fin (k + 1) → Fin T.numVertices) : C(Splx k, X) :=
  (faceMap T S).comp (affineIn (convex_closedFace _) (corner T S ∘ w))

/-- The coordinates of a point of the straight simplex. -/
theorem coords_cornerSimplex {S : T.faces} {w : Fin (k + 1) → Fin T.numVertices}
    (hw : ∀ i, w i ∈ (S : Finset (Fin T.numVertices))) (p : Splx k) :
    coords T (cornerSimplex T S w p) = ∑ i, p i • (Pi.single (w i) 1 : Fin T.numVertices → ℝ) := by
  refine (coords_toHomeomorph T _).trans ?_
  show ((affineIn (convex_closedFace _) (corner T S ∘ w) p : closedFace _) :
    Fin T.numVertices → ℝ) = _
  rw [coe_affineIn]
  exact Finset.sum_congr rfl fun i _ => by rw [Function.comp_apply, coe_corner T (hw i)]

/-- The coordinates of a point of a simplex of the triangulation. -/
theorem coords_toSingular (s : T.Simplex k) (p : Splx k) :
    coords T (s.toSingular p) =
      ∑ i, p i • (Pi.single (s.vertex i) 1 : Fin T.numVertices → ℝ) := by
  classical
  refine (coords_toHomeomorph T _).trans ?_
  funext l
  show (stdSimplex.map s.vertex p : Fin T.numVertices → ℝ) l = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.single_apply, eq_comm]

/-- The straight simplex on the increasing vertices of a simplex is that simplex. -/
theorem cornerSimplex_vertex {S : T.faces} {w : Fin (k + 1) → Fin T.numVertices} {s : T.Simplex k}
    (hw : ∀ i, w i ∈ (S : Finset (Fin T.numVertices))) (h : ∀ i, s.vertex i = w i) :
    cornerSimplex T S w = s.toSingular :=
  ContinuousMap.ext fun p => coords_injective T <| by
    simp only [coords_cornerSimplex T hw, coords_toSingular, h]

/-- The chains of simplices that lie in a set. -/
def simplicesIn (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] (A : Set X) (k : ℕ) :
    Submodule R (T.Simplex k →₀ V) :=
  Finsupp.supported V R {s | T.carrier s.1 ⊆ A}

/-- A simplex maps into the closed simplex on its vertices. -/
theorem toSingular_mem_carrier (s : T.Simplex k) (p : Splx k) : s.toSingular p ∈ T.carrier s.1 :=
  ⟨_, map_mem_closedFace s.vertex (fun i => s.vertex_mem i) p, rfl⟩

/-- The simplices with coefficients as singular chains. -/
def ofSimplices (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] (k : ℕ) :
    (T.Simplex k →₀ V) →ₗ[R] Chains X V k :=
  Finsupp.lmapDomain V R fun s : T.Simplex k => (s.toSingular : C(Splx k, X))

/-- A simplex is determined by its singular simplex. -/
theorem toSingular_injective :
    Function.Injective fun s : T.Simplex k => (s.toSingular : C(Splx k, X)) := fun s s' h =>
  TriangulationB.Simplex.eq_of_toSingular_eq (b := bary k (vertices k))
    (y := bary k (vertices k)) (fun i => by
      rw [bary_apply]
      simp [vertices, Pi.single_apply, Nat.cast_add_one_ne_zero])
    (ContinuousMap.congr_fun h _)

variable (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The singular chain of one simplex. -/
theorem ofSimplices_single (s : T.Simplex k) (u : V) :
    ofSimplices T R V k (single s u) = single s.toSingular u :=
  Finsupp.mapDomain_single

/-- The simplices embed in the singular chains. -/
theorem ofSimplices_injective : Function.Injective (ofSimplices T R V k) :=
  Finsupp.mapDomain_injective (toSingular_injective T)

namespace LocalSystem

variable {R} (ℒ : LocalSystem R V X)

/-- The transport along the straight segment between two vertices of a closed simplex. -/
def cornerTransport (S : T.faces) (i j : Fin T.numVertices) : V ≃ₗ[R] V :=
  ℒ.segment (convex_closedFace _) (faceMap T S) (corner T S i) (corner T S j)

/-- A formal chain of vertices, realised in a closed simplex from the vertex `b`. -/
def realizeFace (S : T.faces) (b : Fin T.numVertices) (k : ℕ) :
    Chain (Fin T.numVertices) (k + 1) →ₗ[ℤ] (V →ₗ[R] Chains X V k) :=
  ℒ.realize (convex_closedFace _) (faceMap T S) (corner T S b) k ∘ₗ
    TupleComplex.map (corner T S) (k + 1)

/-- The realisation of one tuple of vertices. -/
theorem realizeFace_single (S : T.faces) (b : Fin T.numVertices)
    (w : Fin (k + 1) → Fin T.numVertices) (u : V) :
    ℒ.realizeFace T S b k (single w 1) u =
      single (cornerSimplex T S w) (ℒ.cornerTransport T S b (w 0) u) := by
  rw [realizeFace, LinearMap.comp_apply, TupleComplex.map_single, realize_single]
  rfl

/-- Realisation in a closed simplex commutes with boundaries. -/
theorem bdry_realizeFace (S : T.faces) (b : Fin T.numVertices)
    (c : Chain (Fin T.numVertices) (k + 2)) (u : V) :
    ℒ.bdry k (ℒ.realizeFace T S b (k + 1) c u) =
      ℒ.realizeFace T S b k (TupleComplex.bdry _ (k + 1) c) u := by
  rw [realizeFace, LinearMap.comp_apply, bdry_realize, ← map_bdry]
  rfl

/-- The simplex in which a chain is realised may be enlarged. -/
theorem realizeFace_mono {S S' : T.faces}
    (h : (S' : Finset (Fin T.numVertices)) ⊆ (S : Finset (Fin T.numVertices)))
    {b b' : Fin T.numVertices} (hb' : b' ∈ (S' : Finset (Fin T.numVertices)))
    {c : Chain (Fin T.numVertices) (k + 1)}
    (hc : EntriesIn c ((S' : Finset (Fin T.numVertices)) : Set (Fin T.numVertices))) (u : V) :
    ℒ.realizeFace T S' b' k c (ℒ.cornerTransport T S b b' u) =
      ℒ.realizeFace T S b k c u := by
  have hmap : TupleComplex.map (faceIncl T h) (k + 1) (TupleComplex.map (corner T S') (k + 1) c) =
      TupleComplex.map (corner T S) (k + 1) c := by
    simp only [TupleComplex.map, Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun w hw => funext fun i => faceIncl_corner T h (hc w hw i)
  rw [realizeFace, realizeFace, LinearMap.comp_apply, LinearMap.comp_apply, ← hmap,
    ← ℒ.realize_comp (convex_closedFace _) (isAffineBetween_faceIncl T h) (faceMap T S)
      (corner T S b) (corner T S' b'), faceIncl_corner T h hb']
  rfl

/-- The boundary of simplices with coefficients. -/
def simplexBdry (k : ℕ) : (T.Simplex (k + 1) →₀ V) →ₗ[R] (T.Simplex k →₀ V) :=
  Finsupp.lsum R fun s => ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (Finsupp.lsingle (s.face i) ∘ₗ
      (ℒ.segment (convex_splx (k + 1)) (s.toSingular : C(Splx (k + 1), X)) (vertices _ 0)
        (vertices _ (i.succAbove 0))).toLinearMap)

/-- The boundary of one simplex with its coefficient. -/
theorem simplexBdry_single (s : T.Simplex (k + 1)) (u : V) :
    ℒ.simplexBdry T k (single s u) = ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      single (s.face i) (ℒ.segment (convex_splx (k + 1)) (s.toSingular : C(Splx (k + 1), X))
        (vertices _ 0) (vertices _ (i.succAbove 0)) u) := by
  simp [simplexBdry]

/-- The embedding in singular chains commutes with boundaries. -/
theorem bdry_ofSimplices (c : T.Simplex (k + 1) →₀ V) :
    ℒ.bdry k (ofSimplices T R V (k + 1) c) =
      ofSimplices T R V k (ℒ.simplexBdry T k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s u =>
    simp only [ofSimplices_single, bdry_single, simplexBdry_single, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact congrArg (fun τ => single τ _)
      (ContinuousMap.ext fun p => TriangulationB.Simplex.toSingular_stdFace s i p)

/-- The boundary of simplices squares to zero. -/
theorem simplexBdry_simplexBdry (c : T.Simplex (k + 2) →₀ V) :
    ℒ.simplexBdry T k (ℒ.simplexBdry T (k + 1) c) = 0 :=
  ofSimplices_injective T R <| by
    rw [← bdry_ofSimplices, ← bdry_ofSimplices, bdry_bdry, map_zero]

end LocalSystem

end SpineCalculus.Singular
