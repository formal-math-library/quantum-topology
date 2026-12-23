/-
The constant family at a marking of a closed framed manifold.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.PlanarFamilies
import Canon.Lemmas.PrTensor.FramedBordismFaces
import Canon.PrTensor.FramedFieldTheory

/-!
# The constant family at a closed framed manifold

A marking of a vertex by a closed framed manifold gives a constant family over the plane, with
the intervals of the vertex, whose simplices are the vertex and its degenerations. So a corner of
a simplex of a family is that vertex once the family is the marking there, up to a diffeomorphism
that carries the framings to each other.

## Main results

* `BraidedDualizability.FFT.PlanarFamily.corner_eq`: a corner of a simplex that is the vertex.
* `BraidedDualizability.FFT.simplex_markingFamily_eq_spatial`: the constant simplices are the
  degenerations of the vertex.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability.FFT

variable {n r R l : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}

/-- A closed framed manifold lies between the intervals in the image of every marking. -/
theorem IsMarking.between (h : PBordFrGamma.IsMarking p M F j)
    (hp : PBordFrGamma.IsClosedFramedManifold p M F) (x : M)
    (i : Fin n) : (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j x).2 i ∧
      (j x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0) :=
  hp.between (Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))
    (by rw [h.2.2.2.1]; exact ⟨x, rfl⟩) i

/-- The constant family at a marking of a closed framed manifold. -/
def markingFamily (hp : PBordFrGamma.IsClosedFramedManifold p M F)
    (h : PBordFrGamma.IsMarking p M F j) : PlanarFamily n r (fun i => (K i).len) M where
  map q := j q.2
  smooth := h.1.comp contMDiff_snd
  injective _ := h.2.1
  immersive _ := h.2.2.1
  bounded := (isCompact_range h.1.continuous.fst).isBounded.subset
    (range_subset_iff.2 fun q => ⟨q.2, rfl⟩)
  matrix := ContinuousMap.const _ 1
  level := hp.1
  lo i b _ := (p.1.1 i).a b (ExtSimplex.vertex 0)
  hi i b _ := (p.1.1 i).b b (ExtSimplex.vertex 0)
  smooth_lo _ _ := contDiff_const
  smooth_hi _ _ := contDiff_const
  lt i b _ := (p.1.1 i).lt b _
  lo_mono i b b' h _ := (p.1.1 i).a_mono b b' h _
  hi_mono i b b' h _ := (p.1.1 i).b_mono b b' h _
  between _ x i := IsMarking.between h hp x i

variable (hp : PBordFrGamma.IsClosedFramedManifold p M F)
  (h : PBordFrGamma.IsMarking p M F j) (hF : Manifold.IsTangentFraming F)

/-- The constant family along the zero map is the vertex. -/
theorem simplex_markingFamily :
    (markingFamily hp h).simplex hF (0 : (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ) = p := by
  refine StableStrTuple.eq_of_frame
    (funext fun i => IntSimplex.ext (funext fun b => funext fun s => ?_)
      (funext fun b => funext fun s => ?_))
    (e := (markingFamily hp h).point (0 : (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ))
    (w := (markingFamily hp h).vector F (0 : (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ))
    ((markingFamily hp h).support_simplex hF _) ?_ ((markingFamily hp h).mem_simplex hF _) ?_
  · exact congrArg ((p.1.1 i).a b) (Subsingleton.elim (α := ExtSimplex 0) _ _)
  · exact congrArg ((p.1.1 i).b b) (Subsingleton.elim (α := ExtSimplex 0) _ _)
  · refine h.2.2.2.1.trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨x, rfl⟩
      exact ⟨(ExtSimplex.vertex 0, x), rfl⟩
    · rintro ⟨⟨s, x⟩, rfl⟩
      obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
      exact ⟨x, rfl⟩
  · rintro ⟨s, x⟩ v
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    exact h.2.2.2.2 x v

/-- The constant family along the zero map is a degeneration of the vertex. -/
theorem simplex_markingFamily_eq_spatial :
    (markingFamily hp h).simplex hF (0 : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ) =
      StableStrTuple.spatial (fun _ => 0) p := by
  refine Eq.trans ?_ (congrArg (StableStrTuple.spatial fun _ : Fin (l + 1) => (0 : Fin 1))
    (simplex_markingFamily hp h hF))
  rw [PlanarFamily.spatial_simplex, ContinuousLinearMap.zero_comp]

omit [NeZero n] in
/-- The point of the plane at a corner of a simplex. -/
theorem apply_pushforward_corner (P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ) (i : Fin (l + 1))
    (s : ExtSimplex 0) :
    P.comp (ExtSimplex.pushforward fun _ : Fin 1 => i) s.1 = P (Pi.single i 1) := by
  refine congrArg P (funext fun b => ?_)
  have hz : s.1 0 = 1 := by simpa using s.2
  by_cases hb : i = b <;> simp [ExtSimplex.pushforward, hb, hz, eq_comm]

include hp h in
/-- A corner of a simplex of a family is the marked vertex when the intervals there are those of
the vertex and the family there is the marking after a diffeomorphism that carries the framings
to each other. -/
theorem PlanarFamily.corner_eq (D : PlanarFamily n R (fun i => (K i).len) M)
    {P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ} {i : Fin (l + 1)} {q : ℝ × ℝ}
    (hq : P (Pi.single i 1) = q) (g : M → M) (hg : Surjective g)
    (hgs : MDifferentiable (𝓡∂ n) (𝓡∂ n) g)
    (hlo : ∀ a b, D.lo a b q = (p.1.1 a).a b (ExtSimplex.vertex 0))
    (hhi : ∀ a b, D.hi a b q = (p.1.1 a).b b (ExtSimplex.vertex 0))
    (hpt : ∀ x, extendZeroProd R n (D.map (q, x)) = extendZeroProd r n (j (g x)))
    (hmat : ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) g x (F x ((D.matrix (q, x)).val v)) = F (g x) v) :
    StableStrTuple.spatial (fun _ : Fin 1 => i) (D.simplex hF P) = p := by
  rw [D.spatial_simplex hF P]
  refine Eq.trans ?_ (simplex_markingFamily hp h hF)
  refine simplex_eq_simplex hF (fun _ => g) (fun _ => hg) (fun _ => hgs) ?_ ?_ ?_ ?_
  · intro s a b
    rw [apply_pushforward_corner, hq]
    exact hlo a b
  · intro s a b
    rw [apply_pushforward_corner, hq]
    exact hhi a b
  · intro s x
    rw [apply_pushforward_corner, hq]
    exact hpt x
  · intro s x v
    rw [apply_pushforward_corner, hq]
    exact hmat x v

end BraidedDualizability.FFT
