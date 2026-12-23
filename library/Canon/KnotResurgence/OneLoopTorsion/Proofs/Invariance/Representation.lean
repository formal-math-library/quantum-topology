import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Comparison
import Canon.Lemmas.Triangulation.TwistedBoundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The local system of a representation of the fundamental group

With a class of paths from the base point to every point, a singular edge gives a loop class, and
a representation makes it a local system.  Its transports along the edges of a triangulation are
the images of the loop classes in the twisted boundary matrices, so its boundary of simplices has
those matrices.

## Main definitions

* `SpineCalculus.Singular.loopOf`, `SpineCalculus.Singular.LocalSystem.ofRepresentation`

## Main results

* `SpineCalculus.Singular.loopOf_edge`
* `SpineCalculus.Singular.LocalSystem.sum_twistedBoundary`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision Matrix

variable {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The parametrisation of the standard edge by the unit interval. -/
def edgePoint : C(unitInterval, Splx 1) :=
  ⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩

/-- The standard edge starts at the first vertex. -/
theorem edgePoint_zero : edgePoint 0 = vertices 1 0 :=
  (Homeomorph.symm_apply_eq _).2 rfl

/-- The standard edge ends at the second vertex. -/
theorem edgePoint_one : edgePoint 1 = vertices 1 1 :=
  (Homeomorph.symm_apply_eq _).2 rfl

/-- The coordinates of a point of the standard edge. -/
theorem edgePoint_apply (t : unitInterval) :
    edgePoint t 0 = 1 - (t : ℝ) ∧ edgePoint t 1 = (t : ℝ) :=
  ⟨rfl, rfl⟩

/-- The loop class of a parametrised path: from the base point to its start, along it, and
back. -/
def loopOf (c : C(unitInterval, X)) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath
    (((γ (c 0)).trans (Path.Homotopic.Quotient.mk ⟨c, rfl, rfl⟩)).trans (γ (c 1)).symm)

/-- The loop class, with the ends named. -/
theorem loopOf_eq (c : C(unitInterval, X)) {a b : X} (p : Path a b) (hp : ∀ t, p t = c t) :
    loopOf γ c = FundamentalGroup.fromPath
      (((γ a).trans (Path.Homotopic.Quotient.mk p)).trans (γ b).symm) := by
  have ha : c 0 = a := (hp 0).symm.trans p.source
  have hb : c 1 = b := (hp 1).symm.trans p.target
  subst ha hb
  rw [show p = ⟨c, rfl, rfl⟩ from Path.ext (funext hp)]
  rfl

/-- Around a singular triangle the loop classes of the edges compose. -/
theorem loopOf_triangle (σ : C(Splx 2, X)) :
    loopOf γ ((σ.comp (face 1 0)).comp edgePoint) *
        loopOf γ ((σ.comp (face 1 2)).comp edgePoint) =
      loopOf γ ((σ.comp (face 1 1)).comp edgePoint) := by
  have : ContractibleSpace (Splx 2) :=
    (convex_splx 2).contractibleSpace ⟨_, (vertices 2 0).2⟩
  have hv : ∀ i j, face 1 i (vertices 1 j) = vertices 2 (i.succAbove j) := fun i j => by
    rw [face_eq_affine]
    exact affine_vertex _ j
  have hp : ∀ i a b (P : Path (vertices 2 a) (vertices 2 b)),
      (∀ t, P t = face 1 i (edgePoint t)) →
      loopOf γ ((σ.comp (face 1 i)).comp edgePoint) = FundamentalGroup.fromPath
        (((γ (σ (vertices 2 a))).trans (Path.Homotopic.Quotient.mk (P.map σ.continuous))).trans
          (γ (σ (vertices 2 b))).symm) := fun i a b P hP =>
    loopOf_eq γ _ (P.map σ.continuous) fun t => congrArg σ (hP t)
  let P01 : Path (vertices 2 0) (vertices 2 1) := ⟨(face 1 2).comp edgePoint,
    (congrArg (face 1 2) edgePoint_zero).trans (hv 2 0),
    (congrArg (face 1 2) edgePoint_one).trans (hv 2 1)⟩
  let P12 : Path (vertices 2 1) (vertices 2 2) := ⟨(face 1 0).comp edgePoint,
    (congrArg (face 1 0) edgePoint_zero).trans (hv 0 0),
    (congrArg (face 1 0) edgePoint_one).trans (hv 0 1)⟩
  let P02 : Path (vertices 2 0) (vertices 2 2) := ⟨(face 1 1).comp edgePoint,
    (congrArg (face 1 1) edgePoint_zero).trans (hv 1 0),
    (congrArg (face 1 1) edgePoint_one).trans (hv 1 1)⟩
  rw [hp 0 1 2 P12 fun _ => rfl, hp 2 0 1 P01 fun _ => rfl, hp 1 0 2 P02 fun _ => rfl,
    FundamentalGroup.mul_def]
  have h : (Path.Homotopic.Quotient.mk (P01.map σ.continuous)).trans
      (Path.Homotopic.Quotient.mk (P12.map σ.continuous)) =
      Path.Homotopic.Quotient.mk (P02.map σ.continuous) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.mpr ?_
    have h0 := (SimplyConnectedSpace.paths_homotopic (P01.trans P12) P02).map σ
    rwa [Path.map_trans] at h0
  rw [← h]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (γ (σ (vertices 2 1))).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The loop class of the edge between two vertices of a simplex of a triangulation. -/
theorem loopOf_edge (T : TriangulationB X) {k : ℕ} (s : T.Simplex k) (i j : Fin (k + 1)) :
    loopOf γ ((s.toSingular.comp
        (affineIn (convex_splx k) ![vertices k i, vertices k j])).comp edgePoint) =
      T.edgeLoop γ (s.vertex i) (s.vertex j) := by
  have hij := T.pair_mem_faces s.2.1 (s.vertex_mem i) (s.vertex_mem j)
  rw [T.edgeLoop_of_mem γ hij]
  refine loopOf_eq γ _ (T.edgePath hij) fun t => coords_injective T ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, coords_toSingular]
  refine (coords_toHomeomorph T _).trans ?_
  rw [AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.coe_vertex,
    AbstractSimplicialComplex.coe_vertex, affineIn_splx]
  simp only [affine_apply]
  simp [vertices, Pi.single_apply, add_smul, Finset.sum_add_distrib, (edgePoint_apply t).1,
    (edgePoint_apply t).2]

variable {R : Type*} [CommRing R] {r : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) R)

/-- The local system of a representation: an edge acts by the image of its loop class. -/
def LocalSystem.ofRepresentation : LocalSystem R (Fin r → R) X where
  val σ := (Matrix.GeneralLinearGroup.toLin (ρ (loopOf γ (σ.comp edgePoint)))).toLinearEquiv
  val_triangle σ := by
    rw [← loopOf_triangle γ σ, map_mul, map_mul]
    rfl

namespace LocalSystem

variable (T : TriangulationB X) {k : ℕ}

/-- The transport of the representation along an edge of a simplex of a triangulation. -/
theorem ofRepresentation_segment (s : T.Simplex k) (i j : Fin (k + 1)) (u : Fin r → R) :
    (ofRepresentation γ ρ).segment (convex_splx k) (s.toSingular : C(Splx k, X)) (vertices k i)
        (vertices k j) u =
      (ρ (T.edgeLoop γ (s.vertex i) (s.vertex j)) : Matrix (Fin r) (Fin r) R) *ᵥ u := by
  rw [← loopOf_edge γ T s i j]
  rfl

variable {F : Type*} [Field F] (ρF : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- The twisted boundary of one simplex with coefficient `u` is its boundary in the local system
of the representation. -/
theorem sum_twistedBoundary (n : ℕ) (q : T.Simplex (n + 1)) (u : Fin r → F)
    (p : T.Simplex n × Fin r) :
    ∑ j, T.twistedBoundary ρF γ n p (q, j) * u j =
      ((ofRepresentation γ ρF).simplexBdry T n (single q u)) p.1 p.2 := by
  classical
  have hq : q.1 = Finset.univ.map q.vertex.toEmbedding := by
    rw [← Finset.image_orderEmbOfFin_univ q.1 q.2.2, Finset.map_eq_image]
    rfl
  rw [simplexBdry_single, Finsupp.finsetSum_apply, Finset.sum_apply]
  simp only [TriangulationB.twistedBoundary, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => rw [hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ofRepresentation_segment, ← hq]
  simp only [RelEmbedding.coe_toEmbedding, q.card_filter_lt_vertex m]
  by_cases hm : q.face m = p.1
  · have hm' : q.1.erase (q.vertex m) = p.1.1 := congrArg Subtype.val hm
    simp only [hm', if_true, ← hm, q.face_vertex, Finsupp.smul_apply, Finsupp.single_eq_same,
      Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, zsmul_eq_mul, mul_assoc]
    push_cast
    rfl
  · have hm' : ¬ q.1.erase (q.vertex m) = p.1.1 := fun h => hm (Subtype.ext h)
    simp [hm', Finsupp.single_eq_of_ne (Ne.symm hm)]

end LocalSystem

end SpineCalculus.Singular
