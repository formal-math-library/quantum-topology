import Canon.Lemmas.CobordismProgram.Theta.Riemannian
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.LinkValues
import Canon.Lemmas.CobordismSingularities.Structured.PointLink

/-!
# A point as link under the tautological bundle over `BO(n + 1)`

The case `k = 1`, `Y` a point, of Example 4.3.10 of Lurie, with the regular labels the
classifying space: manifolds with boundary whose interior has no structure, as every bundle is
pulled back from the tautological one, and whose boundary is framed.

## Main definitions

* `CobordismSingularities.TautologicalPoint.bundle r`: the tautological bundle over `BO(r)`.
* `CobordismSingularities.TautologicalPoint.datum b`: the datum at a frame of a plane.

## Main results

* `CobordismSingularities.TautologicalPoint.exists_plane_frame`: there is a plane, and every
  plane has an orthonormal frame.
* `CobordismSingularities.TautologicalPoint.datum_spec`: the bundles and the link of the datum.
* `CobordismSingularities.StructuredSingularityDatum.exists_regular_point`: in a datum of length
  one every regular label is the label of a regular point of a bordism.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat CobordismProgram

namespace CobordismSingularities

namespace StructuredSingularityDatum

/-- In a datum of length one over every regular label there is a bordism with a regular point with
that label, away from the singular stratum, which is empty: a box with a frame at the label. -/
theorem exists_regular_point {n : ℕ} (X : StructuredSingularityDatum (n + 1) 1)
    (W : (X.bundle (0 : Fin 1).castSucc).Base) :
    ∃ p : ((X.bord.obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋0⦌,
      (p.1.2.1 (Fin.last 1) (0 : Fin 1) = ∅) ∧
        ∃ z ∈ p.1.2.1 (0 : Fin 1).castSucc (0 : Fin 1),
          z.2.proj = W ∧ z.1.1.1 (radialCoord 1 0) = 1 := by
  obtain ⟨⟨x, b⟩, hx⟩ := StratumBundle.exists_frame (X.bundle (0 : Fin 1).castSucc) W
  obtain rfl : x = W := hx
  let e : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (X.bundle (0 : Fin 1).castSucc).Fiber x :=
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans b.repr.symm.toLinearEquiv
  let I : ∀ d : Fin (n + 1), IntSimplex ((zeroIndex (n + 1)) d).len 0 :=
    fun d => IntSimplex.unitFamily _ 0
  let τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1))) (X.bundle (0 : Fin 1).castSucc).Fiber 0
      (n + 1) (n + 1) (fun d => ((zeroIndex (n + 1)) d).len) 0 :=
    StrSimplex.box I x e
  have hτ : IsBundleStratum (j := 0) 0 I fun _ : Fin 1 => τ.graphInf :=
    (isBundleStratum_zero_iff (j := 0) _ _).2
      ⟨⟨0, fun _ => ⟨τ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩
  let G : ∀ j : Fin 1, Fin 1 → Set (X.below.toStructuredShape.Graph j 0) := fun j => match j with
    | ⟨0, _⟩ => fun _ => τ.graphInf
  let p₀ : X.below.toStructuredShape.Tuple 1 (fun d => ((zeroIndex (n + 1)) d).len) 0 :=
    ⟨(I, G, fun i => i.elim0),
      (StructuredShape.isTuple_zero_iff _ _ _ _).2 hτ⟩
  let t : Fin (n + 1) → ℝ := fun _ => 1 / 2
  let z₀ : X.below.toStructuredShape.Graph 0 0 :=
    ((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), (0 : Fin (n + 1) → ℝ))),
      (⟨x, e 0⟩ : (X.bundle (0 : Fin 1).castSucc).Total))
  have hz : z₀ ∈ τ.graphInf := (StrSimplex.mem_graphInf_box I x e z₀).2
    ⟨rfl, fun d => by norm_num [I, t, IntSimplex.unitFamily], rfl, rfl⟩
  refine ⟨X.toLonger p₀, ?_, GraphInf.shift 1 z₀, ?_, rfl, ?_⟩
  · exact congrFun (Fin.lastCases_last
      (motive := fun j => Fin 1 → Set (X.toStructuredShape.Graph j 0))
      (last := fun _ => ∅) (cast := fun j β => GraphInf.shift 1 '' G j β)) 0
  · show _ ∈ X.toStructuredShape.shiftGraphs G (0 : Fin 1).castSucc 0
    simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
    exact ⟨z₀, hz, rfl⟩
  · rw [show radialCoord 1 0 = 0 from Nat.sub_self 1]
    rfl

end StructuredSingularityDatum

namespace TautologicalPoint

/-- The tautological bundle over `BO(r)`, the infinite Grassmannian of `r`-planes. -/
noncomputable def bundle (r : ℕ) : StratumBundle r where
  Base := TopCat.infiniteGrassmannian r
  Fiber := TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian r))

/-- There is a plane, and every plane has an orthonormal frame. -/
theorem exists_plane_frame (r : ℕ) :
    Nonempty (bundle r).Base ∧ ∀ W : (bundle r).Base,
      Nonempty (OrthonormalBasis (Fin r) ℝ ((bundle r).Fiber W)) := by
  refine ⟨⟨TopCat.infiniteGrassmannianSpan ⟨fun a => EuclideanSpace.single a 1,
    EuclideanSpace.orthonormal_single⟩⟩, fun W => ?_⟩
  obtain ⟨⟨x, b⟩, hx⟩ := StratumBundle.exists_frame (bundle r) W
  obtain rfl : x = W := hx
  exact ⟨b⟩

/-- The datum with the tautological bundle over `BO(n + 1)` as regular labels, one framed singular
label and, as its link, a point at the plane of the frame `b`. -/
noncomputable def datum {n : ℕ} {W : (bundle (n + 1)).Base}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ ((bundle (n + 1)).Fiber W)) :
    StructuredSingularityDatum (n + 1) 1 :=
  PointLink.frameDatum (bundle (n + 1)) b

/-- The regular labels of the datum are the planes with their tautological bundle, the singular
label is one point with a bundle of rank `n`, and over it the link is a point at rest, the radial
component along the first vector of the frame and the vectors at the label along the others. -/
theorem datum_spec {n : ℕ} {W : (bundle (n + 1)).Base}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ ((bundle (n + 1)).Fiber W)) :
    (datum b).bundle 0 = bundle (n + 1) ∧ (datum b).bundle 1 = PointLink.pointBundle n ∧
      Subsingleton ((datum b).bundle 1).Base ∧
      (∀ x q, (x, q) ∈ (datum b).toStructuredShape.linkVectors 0 0 ↔ q = 0) ∧
      ∀ z : (PointVector × (ℝ × (PointLink.pointBundle n).Total)) × (bundle (n + 1)).Total,
        z ∈ (datum b).link 0 0 ↔ z.1.1 = 0 ∧ z.2 = ⟨W, z.1.2.1 • b 0 +
          ∑ a, (show EuclideanSpace ℝ (Fin n) from z.1.2.2.2) a • b a.succ⟩ :=
  ⟨rfl, rfl, inferInstanceAs (Subsingleton PUnit),
    PointLink.linkVectors_shape (bundle (n + 1)) (PointLink.pointBundle n) (fun _ => W)
      fun _ => PointLink.frameValue (bundle (n + 1)) b,
    (PointLink.frameDatum_spec (bundle (n + 1)) b).2.2⟩

end TautologicalPoint

end CobordismSingularities
