import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Degree

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.MaximalTorusWidening

/-- The identity of an affine group `G` over a commutative ring `k` is a closed embedding: its
comorphism is the identity of `O(G)`.
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-maximal-torus-2. -/
theorem isClosedEmbedding_id {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ :=
    (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  intro b
  exact ⟨b, by rw [h]; rfl⟩

/-- `𝔾_m^1 ≤ 𝔾_m^1` over `𝔽_2(X)`, the whole group, as a closed subgroup (`ι` the identity).
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-maximal-torus-2. -/
def selfSubgroup : ClosedSubgroup (splitTorus (RatFunc (ZMod 2)) 1) :=
  { group := _, ι := 𝟙 _, isClosedEmbedding := isClosedEmbedding_id _ }

/-- Over the field `𝔽_2(X)`, which is not perfect, `𝔾_m^1` is a maximal torus of itself: it is a
torus (rank `1` in the proof; the statement says only `IsTorus`), and every torus of `(𝔾_m^1)_{K̄}`
that contains it is contained in it.
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-maximal-torus-2. -/
theorem isMaximalTorus_selfSubgroup : selfSubgroup.IsMaximalTorus :=
  ⟨⟨1, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩,
    fun _ _ _ _ x _ => ⟨x, rfl⟩⟩

/-- Of the two assumptions dropped, the one on the field fails at this instance: `𝔽_2(X)` is not a
perfect field. A
perfect field of characteristic `2` has a surjective Frobenius, so `X = y²` for some `y`, and the
degree `1` of `X` would be even.
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-maximal-torus-2. -/
theorem not_perfectField_ratFunc : ¬ PerfectField (RatFunc (ZMod 2)) := by
  intro hK
  have : ExpChar (RatFunc (ZMod 2)) 2 := ExpChar.prime Nat.prime_two
  have : PerfectRing (RatFunc (ZMod 2)) 2 := PerfectField.toPerfectRing 2
  obtain ⟨y, hy⟩ := surjective_frobenius (RatFunc (ZMod 2)) 2 RatFunc.X
  rw [frobenius_def, pow_two] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by rw [← hy, mul_zero])
  have hdeg := congrArg RatFunc.intDegree hy
  rw [RatFunc.intDegree_mul hy0 hy0, RatFunc.intDegree_X] at hdeg
  omega

/-- One instance over a perfect field (no general give-back; that `𝔾_m^1` is reductive is not
proved here): over the perfect field `ℚ`, `𝔾_m^1` is a maximal torus of
itself.
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-maximal-torus-2. -/
theorem isMaximalTorus_self_rat : PerfectField ℚ ∧
    (⟨_, 𝟙 _, isClosedEmbedding_id _⟩ : ClosedSubgroup (splitTorus ℚ 1)).IsMaximalTorus :=
  ⟨inferInstance, ⟨1, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩,
    fun _ _ _ _ x _ => ⟨x, rfl⟩⟩

end AlgebraicGeometry.AffineGroupScheme.MaximalTorusWidening
