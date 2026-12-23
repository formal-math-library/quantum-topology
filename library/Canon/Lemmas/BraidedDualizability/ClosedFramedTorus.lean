/-
The flat torus as a closed framed manifold over the half-space.
-/
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.Manifold.OverHalfSpaceT2
import Canon.Lemmas.Manifold.StandardFramings
import Canon.Manifold.ClosedTangentFramed
import Canon.Manifold.FramedMappingClassGroup

/-!
# Closed framed manifolds with more than one point

The flat torus `ℝⁿ / ℤⁿ`, charted over the half-space and framed by its coordinate vector
fields, is a closed framed manifold.

## Main results

* `BraidedDualizability.FFT.exists_closedTangentFramed_nontrivial`: there is a closed framed
  `n`-manifold with more than one point, for every positive `n`.
* `BraidedDualizability.FFT.exists_framedMCG_ne_one`: there is one with a framed mapping class
  other than the unit, the exchange of two copies of a torus.
* `BraidedDualizability.FFT.exists_framedMCG_inv_ne`: there is one with a framed mapping class
  other than its inverse, of order four on the components of four copies of a torus.
-/

open scoped Manifold ContDiff

namespace BraidedDualizability.FFT

open Manifold

/-- There is a closed framed manifold with two distinct points in every positive dimension. -/
theorem exists_closedTangentFramed_nontrivial (n : ℕ) [NeZero n] :
    ∃ X : ClosedTangentFramed (𝓡∂ n), Nontrivial X.carrier := by
  let Φ : FlatTorus n ≃ₘ^∞⟮𝓡 n, 𝓡∂ n⟯ OverHalfSpace n (FlatTorus n) :=
    OverHalfSpace.diffeomorph n (FlatTorus n) ∞
  refine ⟨{ carrier := OverHalfSpace n (FlatTorus n), framing := _,
            isTangentFraming := isTangentFraming_mapFraming Φ (by simp)
              (isTangentFraming_refl_flatTorus n) }, ?_⟩
  have : Nontrivial (FlatTorus n) := by
    refine ⟨FlatTorus.proj (EuclideanSpace.single 0 (1 / 2 : ℝ)), FlatTorus.proj 0, fun h => ?_⟩
    obtain ⟨m, hm⟩ := FlatTorus.proj_eq_proj_iff.1 h 0
    have h2 : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
      simp at hm
      push_cast
      linarith
    have := Int.cast_injective h2
    omega
  exact Φ.injective.nontrivial

/-- Exchanging the two copies of a closed framed manifold in its double gives a framed mapping
class other than the unit: an isotopy moves no point from one copy to the other. -/
theorem exists_framedMCG_ne_one (n : ℕ) [NeZero n] :
    ∃ (X : ClosedTangentFramed (𝓡∂ n)) (a : FramedMCG X.isTangentFraming),
      Nontrivial X.carrier ∧ a ≠ 1 := by
  obtain ⟨T, hT⟩ := exists_closedTangentFramed_nontrivial n
  have : BoundarylessManifold (𝓡∂ n) (T.carrier ⊕ T.carrier) :=
    ModelWithCorners.boundaryless_disjointUnion
  let F := sumFraming T.framing T.framing
  have hF : IsTangentFraming F :=
    isTangentFraming_sumFraming T.isTangentFraming T.isTangentFraming
  let φ : FramedDiffeo hF :=
    { toHomeomorph := Homeomorph.sumComm T.carrier T.carrier
      homotopy := ContinuousMap.const _ 1
      smooth := ContMDiff.swap
      smooth_symm := ContMDiff.swap
      homotopy_zero := fun x v => by
        change mfderiv (𝓡∂ n) (𝓡∂ n) (Sum.swap : T.carrier ⊕ T.carrier → _) x (F x v) = _
        rw [mfderiv_sumSwap]
        cases x <;> rfl
      homotopy_one := fun _ => rfl }
  refine ⟨{ carrier := T.carrier ⊕ T.carrier, framing := F, isTangentFraming := hF },
    QuotientGroup.mk φ, Function.Injective.nontrivial (Sum.inl_injective (β := T.carrier)),
    fun h => ?_⟩
  obtain ⟨Φ, hs, -, h0, h1⟩ : FramedDiffeo.Isotopic φ 1 :=
    (QuotientGroup.eq_one_iff φ).1 h
  obtain ⟨x, -, -⟩ := hT.exists_pair_ne
  have hc : Continuous fun t : ℝ => ((Φ t).toHomeomorph (Sum.inl x)).isLeft :=
    ((continuous_sum_dom (f := Sum.isLeft)).2
      ⟨continuous_const (y := true), continuous_const (y := false)⟩).comp
      (hs.continuous.comp (continuous_id.prodMk continuous_const))
  have hconst : ((Φ 0).toHomeomorph (Sum.inl x)).isLeft =
      ((Φ 1).toHomeomorph (Sum.inl x)).isLeft :=
    PreconnectedSpace.constant inferInstance hc
  rw [h0, h1] at hconst
  exact Bool.false_ne_true hconst

/-- Four copies of a closed framed manifold have a framed mapping class that is not its own
inverse: exchange the two pairs, turning one of them round. -/
theorem exists_framedMCG_inv_ne (n : ℕ) [NeZero n] :
    ∃ (X : ClosedTangentFramed (𝓡∂ n)) (a : FramedMCG X.isTangentFraming), a⁻¹ ≠ a := by
  obtain ⟨T, hT⟩ := exists_closedTangentFramed_nontrivial n
  let D := T.carrier ⊕ T.carrier
  have : BoundarylessManifold (𝓡∂ n) D := ModelWithCorners.boundaryless_disjointUnion
  have : BoundarylessManifold (𝓡∂ n) (D ⊕ D) := ModelWithCorners.boundaryless_disjointUnion
  have hD : IsTangentFraming (sumFraming T.framing T.framing) :=
    isTangentFraming_sumFraming T.isTangentFraming T.isTangentFraming
  let F := sumFraming (sumFraming T.framing T.framing) (sumFraming T.framing T.framing)
  have hF : IsTangentFraming F := isTangentFraming_sumFraming hD hD
  let f : D ⊕ D → D ⊕ D := Sum.elim (fun q => Sum.inr q.swap) Sum.inl
  let g : D ⊕ D → D ⊕ D := Sum.elim Sum.inr fun q => Sum.inl q.swap
  have hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f :=
    (ContMDiff.inr.comp ContMDiff.swap).sumElim ContMDiff.inl
  have hg : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ g :=
    ContMDiff.inr.sumElim (ContMDiff.inl.comp ContMDiff.swap)
  let φ : FramedDiffeo hF :=
    { toHomeomorph :=
        { toFun := f
          invFun := g
          left_inv := by rintro (q | q) <;> simp [f, g]
          right_inv := by rintro (q | q) <;> simp [f, g]
          continuous_toFun := hf.continuous
          continuous_invFun := hg.continuous }
      homotopy := ContinuousMap.const _ 1
      smooth := hf
      smooth_symm := hg
      homotopy_zero := fun x v => by
        change mfderiv (𝓡∂ n) (𝓡∂ n) f x (F x v) = F (f x) v
        rcases x with q | q
        · have h := mfderiv_comp q (hf.mdifferentiableAt (by simp))
            (ContMDiff.inl.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
          rw [show f ∘ Sum.inl = Sum.inr ∘ Sum.swap from rfl,
            mfderiv_comp q (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
              (ContMDiff.swap.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero),
            mfderiv_sumSwap, mfderiv_sumInr, mfderiv_sumInl (p := (Sum.inl q : D ⊕ D))] at h
          refine (congrArg (fun L => L (F (Sum.inl q) v)) h).symm.trans ?_
          cases q <;> rfl
        · have h := mfderiv_comp q (hf.mdifferentiableAt (by simp))
            (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
          rw [show f ∘ Sum.inr = Sum.inl from rfl, mfderiv_sumInr,
            mfderiv_sumInl (p := (Sum.inl q : D ⊕ D))] at h
          refine (congrArg (fun L => L (F (Sum.inr q) v)) h).symm.trans ?_
          rfl
      homotopy_one := fun _ => rfl }
  refine ⟨{ carrier := D ⊕ D, framing := F, isTangentFraming := hF }, QuotientGroup.mk φ,
    fun h => ?_⟩
  obtain ⟨Φ, hs, -, h0, h1⟩ : FramedDiffeo.Isotopic (φ * φ) 1 :=
    (QuotientGroup.eq_one_iff (φ * φ)).1 (inv_eq_iff_mul_eq_one.1 h)
  obtain ⟨x, -, -⟩ := hT.exists_pair_ne
  let c : D ⊕ D → Bool := Sum.elim Sum.isLeft Sum.isLeft
  have hl : Continuous (Sum.isLeft : D → Bool) :=
    (continuous_sum_dom (f := Sum.isLeft)).2
      ⟨continuous_const (y := true), continuous_const (y := false)⟩
  have hc : Continuous fun t : ℝ =>
      c ((Φ t).toHomeomorph (Sum.inl (Sum.inl x) : D ⊕ D)) :=
    (hl.sumElim hl).comp (hs.continuous.comp (continuous_id.prodMk continuous_const))
  have hconst : c ((Φ 0).toHomeomorph (Sum.inl (Sum.inl x) : D ⊕ D)) =
      c ((Φ 1).toHomeomorph (Sum.inl (Sum.inl x) : D ⊕ D)) :=
    PreconnectedSpace.constant inferInstance hc
  rw [h0, h1] at hconst
  exact Bool.false_ne_true hconst

end BraidedDualizability.FFT
