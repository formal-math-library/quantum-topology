/-
Families of closed framed manifolds over the plane and their simplices.
-/
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.Lemmas.Bordism.Higher.MappingLoopClass

/-!
# Families of closed framed manifolds over the plane

A smooth family of embeddings of a closed manifold over the plane, with a continuous matrix of
framings in a given framing and smooth intervals around it, gives a simplex of framed bordisms
along every linear map from the barycentric coordinates of a simplex to the plane. Faces are the
simplices along the composites, and two families give one simplex when they differ by a
reparametrisation that carries the framings to each other.

## Main definitions and results

* `BraidedDualizability.FFT.PlanarFamily`: such a family, with its simplices `simplex P`.
* `BraidedDualizability.FFT.PlanarFamily.spatial_simplex`: the faces.
* `BraidedDualizability.FFT.PlanarFamily.simplex_eq_simplex`: families with one simplex.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability.FFT

/-- A smooth family over the plane of embeddings of a closed manifold with framings, given by
matrices in a framing, and intervals strictly between which all images lie. -/
structure PlanarFamily (n R : ℕ) [NeZero n] (k : Fin n → ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] where
  /-- The embeddings. -/
  map : (ℝ × ℝ) × M → (Fin R → ℝ) × (Fin n → ℝ)
  smooth : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞ map
  injective : ∀ q, Injective fun x => map (q, x)
  immersive : ∀ (q : ℝ × ℝ) (x : M),
    Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (fun y => map (q, y)) x)
  bounded : Bornology.IsBounded (range fun q => (map q).1)
  /-- The matrices of the framings. -/
  matrix : C((ℝ × ℝ) × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)
  level : ∀ i, k i = 1
  /-- The left and the right ends of the intervals. -/
  (lo hi : ∀ i, Fin (k i + 1) → ℝ × ℝ → ℝ)
  smooth_lo : ∀ i b, ContDiff ℝ ∞ (lo i b)
  smooth_hi : ∀ i b, ContDiff ℝ ∞ (hi i b)
  lt : ∀ i b q, lo i b q < hi i b q
  lo_mono : ∀ i b b', b ≤ b' → ∀ q, lo i b q ≤ lo i b' q
  hi_mono : ∀ i b b', b ≤ b' → ∀ q, hi i b q ≤ hi i b' q
  between : ∀ (q : ℝ × ℝ) (x : M) (i : Fin n),
    hi i 0 q < (map (q, x)).2 i ∧ (map (q, x)).2 i < lo i (Fin.last _) q

namespace PlanarFamily

variable {n R R' l m : ℕ} [NeZero n] {k : Fin n → ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- The matrix at a point applied to a vector, in the framing. -/
def frame (D : PlanarFamily n R k M) (hF : Manifold.IsTangentFraming F) (q : ℝ × ℝ) (x : M) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x :=
  haveI := hF
  (ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin n))
    (D.matrix (q, x))).toLinearEquiv.trans (F x)

/-- The framed vector at a point. -/
theorem frame_apply (D : PlanarFamily n R k M) (hF : Manifold.IsTangentFraming F) (q : ℝ × ℝ)
    (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    D.frame hF q x v = F x ((D.matrix (q, x)).val v) :=
  rfl

variable [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]

/-- The family along a linear map from barycentric coordinates to the plane. -/
def family (D : PlanarFamily n R k M) (hF : Manifold.IsTangentFraming F)
    (P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ) : EmbeddedFamily n R l k M where
  map q := D.map (P q.1, q.2)
  smooth := D.smooth.comp ((P.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  injective s := D.injective (P s.1)
  immersive s x := D.immersive (P s.1) x
  bounded := D.bounded.subset (range_subset_iff.2 fun q => ⟨(P q.1.1, q.2), rfl⟩)
  frame s x := D.frame hF (P s.1) x
  continuous_frame := hF.1.comp (continuous_snd.fst.prodMk
    ((Units.continuous_val.comp (D.matrix.continuous.comp
      ((P.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd.fst))).clm_apply continuous_snd.snd))
  level := D.level
  I i :=
    { a := fun b s => D.lo i b (P s.1)
      b := fun b s => D.hi i b (P s.1)
      smooth_a := fun b =>
        ⟨fun y => D.lo i b (P y), (D.smooth_lo i b).comp P.contDiff, fun _ => rfl⟩
      smooth_b := fun b =>
        ⟨fun y => D.hi i b (P y), (D.smooth_hi i b).comp P.contDiff, fun _ => rfl⟩
      lt := fun b _ => D.lt i b _
      a_mono := fun b b' h _ => D.lo_mono i b b' h _
      b_mono := fun b b' h _ => D.hi_mono i b b' h _ }
  between _ x i := D.between _ x i

/-- The simplex of framed bordisms along a linear map to the plane. -/
def simplex (D : PlanarFamily n R k M) (hF : Manifold.IsTangentFraming F)
    (P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ) :
    StableStrTuple (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n n 1 k l :=
  (D.family hF P).simplex

/-- The point of the manifold of a simplex over a parameter and a point. -/
def point (D : PlanarFamily n R k M) (P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ)
    (q : ExtSimplex l × M) : TotalInf n l :=
  Total.toInf ((D.map (P q.1.1, q.2)).1, (D.map (P q.1.1, q.2)).2, q.1)

/-- The vector that the framing of a simplex sends to a given one. -/
def vector (D : PlanarFamily n R k M)
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x)
    (P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ) (q : ExtSimplex l × M) (v : EuclideanSpace ℝ (Fin n)) :
    (ℕ → ℝ) × (Fin n → ℝ) :=
  extendZeroProd R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
    (fun y => D.map (P q.1.1, y)) q.2 (F q.2 ((D.matrix (P q.1.1, q.2)).val v)))

variable (D : PlanarFamily n R k M) (hF : Manifold.IsTangentFraming F)
  (P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ)

/-- The manifold of a simplex of the family. -/
theorem support_simplex : GraphInf.support (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) ((D.simplex hF P).1.2 0) =
      range (D.point P) :=
  (D.family hF P).support_simplex

/-- The framing of a simplex of the family. -/
theorem mem_simplex (q : ExtSimplex l × M) (v : EuclideanSpace ℝ (Fin n)) :
    (((D.point P q, D.vector F P q v), ⟨PUnit.unit, v⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈
        (D.simplex hF P).1.2 0 :=
  (D.family hF P).mem_simplex q.1 q.2 v

/-- A face of a simplex of the family is the simplex along the composite. -/
theorem spatial_simplex (f : Fin (m + 1) → Fin (l + 1)) :
    StableStrTuple.spatial f (D.simplex hF P) =
      D.simplex hF (P.comp (ExtSimplex.pushforward f)) := by
  refine StableStrTuple.eq_of_frame rfl (e := D.point (P.comp (ExtSimplex.pushforward f)))
    (w := D.vector F (P.comp (ExtSimplex.pushforward f))) ?_ (D.support_simplex hF _) (fun q v =>
      D.mem_simplex hF P (ExtSimplex.map f q.1, q.2) v) (D.mem_simplex hF _)
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨⟨s, x⟩, h⟩ := (D.support_simplex hF P).subset ⟨_, hw, rfl⟩
    refine ⟨(w.1.1.2.2, x), ?_⟩
    obtain rfl : s = ExtSimplex.map f w.1.1.2.2 := congrArg (fun e : TotalInf n l => e.2.2) h
    exact Prod.ext (congrArg (fun e : TotalInf n l => e.1) h :)
      (Prod.ext (congrArg (fun e : TotalInf n l => e.2.1) h :) rfl)
  · rintro ⟨⟨s, x⟩, rfl⟩
    exact ⟨((D.point (P.comp (ExtSimplex.pushforward f)) (s, x),
      D.vector F P (ExtSimplex.map f s, x) 0), ⟨PUnit.unit, 0⟩),
      D.mem_simplex hF P (ExtSimplex.map f s, x) 0, rfl⟩

variable {D} {P}

/-- Two families give one simplex when they have the same intervals and differ by surjective
smooth reparametrisations that carry the framings to each other. -/
theorem simplex_eq_simplex {D' : PlanarFamily n R' k M} {P' : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ}
    (g : ExtSimplex l → M → M) (hg : ∀ s, Surjective (g s))
    (hgs : ∀ s, MDifferentiable (𝓡∂ n) (𝓡∂ n) (g s))
    (hlo : ∀ (s : ExtSimplex l) i b, D.lo i b (P s.1) = D'.lo i b (P' s.1))
    (hhi : ∀ (s : ExtSimplex l) i b, D.hi i b (P s.1) = D'.hi i b (P' s.1))
    (hpt : ∀ (s : ExtSimplex l) x,
      extendZeroProd R n (D.map (P s.1, x)) = extendZeroProd R' n (D'.map (P' s.1, g s x)))
    (hmat : ∀ (s : ExtSimplex l) x v,
      mfderiv (𝓡∂ n) (𝓡∂ n) (g s) x (F x ((D.matrix (P s.1, x)).val v)) =
        F (g s x) ((D'.matrix (P' s.1, g s x)).val v)) :
    D.simplex hF P = D'.simplex hF P' := by
  have hpoint : ∀ q, D.point P q = D'.point P' (q.1, g q.1 q.2) := fun q =>
    Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.1) (hpt q.1 q.2))
      (Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.2) (hpt q.1 q.2)) rfl)
  have hvec : ∀ q v, D.vector F P q v = D'.vector F P' (q.1, g q.1 q.2) v := by
    rintro ⟨s, x⟩ v
    have hD : MDifferentiable (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
        fun y => D.map (P s.1, y) :=
      (D.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
    have hD' : MDifferentiable (𝓡∂ n) 𝓘(ℝ, (Fin R' → ℝ) × (Fin n → ℝ))
        fun y => D'.map (P' s.1, y) :=
      (D'.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
    refine (extendZeroProd_mfderiv_eq (hD x) ((hD' _).comp x (hgs s x)) (hpt s) _).trans ?_
    refine congrArg (extendZeroProd R' n) ?_
    rw [mfderiv_comp x (hD' _) (hgs s x)]
    exact congrArg (mfderiv (𝓡∂ n) _ (fun y => D'.map (P' s.1, y)) (g s x)) (hmat s x v)
  refine StableStrTuple.eq_of_frame
    (funext fun i => IntSimplex.ext (funext fun b => funext fun s => hlo s i b)
      (funext fun b => funext fun s => hhi s i b))
    (e := D.point P) (w := D.vector F P) (D.support_simplex hF P) ?_ (D.mem_simplex hF P)
    fun q v => ?_
  · rw [D'.support_simplex hF P']
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨s, y⟩, rfl⟩
      obtain ⟨x, rfl⟩ := hg s y
      exact ⟨(s, x), hpoint (s, x)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨_, (hpoint q).symm⟩
  · rw [hpoint q, hvec q v]
    exact D'.mem_simplex hF P' _ v

/-- Families with the same maps, matrices and intervals along two linear maps give one simplex. -/
theorem simplex_congr {D' : PlanarFamily n R' k M} {P' : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ}
    (hlo : ∀ (s : ExtSimplex l) i b, D.lo i b (P s.1) = D'.lo i b (P' s.1))
    (hhi : ∀ (s : ExtSimplex l) i b, D.hi i b (P s.1) = D'.hi i b (P' s.1))
    (hpt : ∀ (s : ExtSimplex l) x,
      extendZeroProd R n (D.map (P s.1, x)) = extendZeroProd R' n (D'.map (P' s.1, x)))
    (hmat : ∀ (s : ExtSimplex l) x, D.matrix (P s.1, x) = D'.matrix (P' s.1, x)) :
    D.simplex hF P = D'.simplex hF P' :=
  simplex_eq_simplex hF (fun _ => id) (fun _ => surjective_id) (fun _ => mdifferentiable_id) hlo
    hhi hpt fun s x v => by
      rw [hmat, mfderiv_id]
      rfl

end PlanarFamily

end BraidedDualizability.FFT
