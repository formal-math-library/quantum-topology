import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Bimorphism
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Regular

/-!
# Products of shifts and the maps into shifts

The products of the shifts of orthogonal spectra are compatible with the isomorphisms of spectra
with their shifts by the space zero, and with the diagonals of a regular representation.
-/

namespace ComplementaryLemmas

universe u v

open CategoryTheory Module OrthogonalSpectrum

noncomputable section

variable {V W U : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {X Y Z : OrthogonalSpectrum.{u}} (b : Bimorphism X Y Z) {n m k : ℕ} (h : n + m = k)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem shuffle_zeroBasis : shiftShuffle V W h ∘ sumBasis h (zeroBasis V n) (zeroBasis W m) =
    zeroBasis (WithLp 2 (V × W)) k := by
  subst h
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Function.comp_apply, sumBasis, Function.comp_apply, Fin.cast_eq_self, Fin.append_left]
    exact congrArg (fun v => WithLp.toLp 2 (v, (0 : WithLp 2 (V × W)))) (single_castAdd m i).symm
  · rw [Function.comp_apply, sumBasis, Function.comp_apply, Fin.cast_eq_self, Fin.append_right]
    exact congrArg (fun v => WithLp.toLp 2 (v, (0 : WithLp 2 (V × W)))) (single_natAdd i).symm

theorem shiftedPair_zeroBasis (hn : n = finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (hm : m = finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × W)))
    (hk : k = finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin k) × WithLp 2 (V × W)))) (x : X.X n)
    (y : Y.X m) :
    shiftedPair V W b h (spaceAtBasis X hn (orthonormal_zeroBasis V n) x)
      (spaceAtBasis Y hm (orthonormal_zeroBasis W m) y) =
      spaceAtBasis Z hk (orthonormal_zeroBasis _ k) (b.map n m k h x y) := by
  rw [shiftedPair, spaceAtPair_basis b hn _ hm _ h]
  exact spaceAtMap_basis Z _ _ hk (orthonormal_zeroBasis _ k) (shuffle_zeroBasis h) _

/-- The product of two points of spectra seen as points of the shifts by `V = 0` and `W = 0`. -/
theorem shiftedBimorphism_zeroShift [Subsingleton V] [Subsingleton W] [Subsingleton U]
    (s : WithLp 2 (V × W) →ₗᵢ[ℝ] U) (x : X.X n) (y : Y.X m) :
    (shiftedMap Z s).f k ((shiftedBimorphism V W b).map n m k h ((zeroShift V X).f n x)
      ((zeroShift W Y).f m y)) = (zeroShift U Z).f k (b.map n m k h x y) :=
  have : Subsingleton (WithLp 2 (V × W)) := (WithLp.ofLp_injective 2).subsingleton
  (congrArg ((shiftedMap Z s).f k) (shiftedPair_zeroBasis b h (finrank_sum_zero V n)
    (finrank_sum_zero W m) (finrank_sum_zero _ k) x y)).trans (congrArg
    (fun f => MatrixGroupSpectrum.Hom.f f k (b.map n m k h x y)) (zeroShift_map Z s))

theorem shiftedPair_regularEmbedding (G : Type v) [Group G] [Finite G]
    (h' : n * Nat.card G + m * Nat.card G = k * Nat.card G)
    (x : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (y : Y.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin m) × W))) :
    shiftedPair V W b h' (spaceAtMap X (isometrySum (regularEmbedding G n) .id) 0 x)
      (spaceAtMap Y (isometrySum (regularEmbedding G m) .id) 0 y) =
    spaceAtMap Z (isometrySum (regularEmbedding G k) .id) 0 (shiftedPair V W b h x y) := by
  rw [shiftedPair, spaceAtPair_map_zero, spaceAtMap_zero_comp, shiftedPair, spaceAtMap_zero_comp]
  congr 1
  exact LinearIsometry.ext fun v => congrArg (fun w => WithLp.toLp 2 (w, _))
    (regularEmbedding_pair G h h' _ _).symm

/-- The product of the diagonals of two points. -/
theorem shiftedBimorphism_regularShift (G : Type v) [Group G] [Finite G]
    (h' : n * Nat.card G + m * Nat.card G = k * Nat.card G) (s : WithLp 2 (V × W) →ₗᵢ[ℝ] U)
    (x : (shiftedSpectrum V X).X n) (y : (shiftedSpectrum W Y).X m) :
    (shiftedMap Z s).f (k * Nat.card G) ((shiftedBimorphism V W b).map _ _ _ h'
      (regularShift G V X n x) (regularShift G W Y m y)) =
    regularShift G U Z k ((shiftedMap Z s).f k ((shiftedBimorphism V W b).map n m k h x y)) :=
  (congrArg ((shiftedMap Z s).f _) (shiftedPair_regularEmbedding b h G h' x y)).trans
    (shiftedMap_regularShift G Z ((shiftedBimorphism V W b).map n m k h x y) s)

end

end ComplementaryLemmas
