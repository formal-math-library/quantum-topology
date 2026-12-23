import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.BaseChange
import Canon.NumberTheory.EllipticCurve.LFunction

/-!
# The number of points of the projective line over a finite field

The projective line over a field `k` has as many points with values in an extension `L` of `k` as
there are elements of `L` and one point at infinity, so over a field with `q` elements there are
`qⁿ + 1` points with values in the extension of degree `n`.
-/

open CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas.ZetaFunction

universe u

/-- The points of the projective line with values in an extension are those of the projective line
over the extension. -/
noncomputable def homProjectiveLineEquiv (k L : Type u) [Field k] [Field L] [Algebra k L] :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ projectiveLine k) ≃
      (Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ projectiveLine L) where
  toFun a := Over.homMk ((SatakeTheory.Transforms.isPullback_lineBaseMap k L).lift a.left (𝟙 _)
    (by simp)) (IsPullback.lift_snd _ _ _ _)
  invFun b := Over.homMk (b.left ≫ SatakeTheory.Transforms.lineBaseMap k L) (by
    rw [Category.assoc, (SatakeTheory.Transforms.isPullback_lineBaseMap k L).w]
    simp)
  left_inv a := Over.OverMorphism.ext (IsPullback.lift_fst _ _ _ _)
  right_inv b := Over.OverMorphism.ext ((SatakeTheory.Transforms.isPullback_lineBaseMap k L).hom_ext
    (by simp) (by simp))

/-- The projective line has one point more than the field of values has elements. -/
theorem card_hom_projectiveLine (k L : Type u) [Field k] [Field L] [Algebra k L] [Finite L] :
    Nat.card (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ projectiveLine k) =
      Nat.card L + 1 := by
  rw [Nat.card_congr (homProjectiveLineEquiv k L),
    ← Nat.card_congr (projectiveLine.sectionsEquivOption L), Finite.card_option]

/-- Over a field with `q` elements the projective line has `qⁿ + 1` points with values in the
extension of degree `n`. -/
theorem finiteFieldPointCount_projectiveLine (k : Type) [Field k] [Finite k] {n : ℕ} (hn : n ≠ 0) :
    finiteFieldPointCount (projectiveLine k) n = Nat.card k ^ n + 1 := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : NeZero n := ⟨hn⟩
  rw [finiteFieldPointCount, dif_neg hn, card_hom_projectiveLine, FiniteField.natCard_extension]

/-- The zeta series of the projective line over a field with `q` elements is that of the numbers
`qⁿ + 1`. -/
theorem zetaSeries_projectiveLine (k : Type) [Field k] [Finite k] :
    zetaSeries (projectiveLine k) = PowerSeries.zetaOfCounts fun n => (Nat.card k : ℚ) ^ n + 1 := by
  rw [zetaSeries, PowerSeries.zetaOfCounts, PowerSeries.zetaOfCounts]
  congr 1
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [finiteFieldPointCount_projectiveLine k hn]
    push_cast
    rfl

end ComplementaryLemmas.ZetaFunction
