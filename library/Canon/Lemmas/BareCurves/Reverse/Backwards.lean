/-
The value in the skein of space of a framed link that is turned round.
-/
import Canon.Lemmas.Homfly.InvariantSpecialization
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Map
import Canon.Lemmas.Homfly.PlaneValue.Span
import Canon.Lemmas.Homfly.PolynomialReverse
import Canon.Lemmas.FurtherProofs.SkeinCount.Backwards

/-!
# Links that are turned round

Run the components of a framed link of space backwards, with the opposite fields.  The writhe and
the HOMFLY polynomial stay the same, so the link has the same class in the skein of space.

## Main definition

* `BareCurves.turnRound T`: the closed curves of `T`, run backwards with the opposite fields.

## Main result

* `BareCurves.mk_turnRound`: the class in the skein of space.
-/

open Filter GaussLinking Homfly Set SkeinCount Topology
open scoped Manifold

noncomputable section

namespace BareCurves

/-- The closed curves of `T`, run backwards with the opposite fields. -/
def turnRound (T : FramedCurves) : FramedCurves :=
  ⟨0, T.2.1, Fin.elim0, fun j => (fun t => (T.2.2.2 j).1 (-t), fun t => -(T.2.2.2 j).2 (-t))⟩

variable {F : Set ℂ} {T : FramedCurves}

theorem isSurfaceTangle_turnRound (hT : IsSurfaceTangle F ∅ ∅ T) :
    IsSurfaceTangle univ ∅ ∅ (turnRound T) :=
  isSurfaceTangle_univ _ (isSurfaceTangle_backwards hT).isFramed.neg

/-- The framed points of a link that is turned round. -/
theorem points_turnRound (hT : IsSurfaceTangle F ∅ ∅ T) :
    (turnRound T).points = (fun q => (q.1, -q.2.1, -q.2.2)) '' T.points := by
  have h1 : ∀ j t, deriv (fun t => (T.2.2.2 j).1 (-t)) t = -deriv (T.2.2.2 j).1 (-t) := fun j t =>
    deriv_comp_neg _ _
  ext q
  rw [(isSurfaceTangle_turnRound hT).mem_points_iff, mem_image]
  constructor
  · rintro ⟨(j : Fin T.2.1), t, a, e, b, ha, he, rfl⟩
    refine ⟨_, hT.mem_points_iff.2 ⟨j, -t, a, e, b, ha, he, rfl⟩, ?_⟩
    simp only [turnRound, h1, smul_neg, neg_add]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, t, a, e, b, ha, he, rfl⟩ := hT.mem_points_iff.1 hq
    refine ⟨j, -t, a, e, b, ha, he, ?_⟩
    simp only [turnRound, h1, smul_neg, neg_add, neg_neg]

/-- A link that is turned round has the same writhe. -/
theorem writhe_turnRound (hT : IsSurfaceTangle F ∅ ∅ T) : (turnRound T).writhe = T.writhe := by
  have h := hT.isFramed
  obtain ⟨ε₀, hε₀, hne⟩ := h.exists_pos_sideCurve_ne
  refine Writhe.writhe_eq ?_
  filter_upwards [h.eventually_bandLinking, Ioc_mem_nhdsGT hε₀] with ε hε hmem
  refine Eq.trans ?_ hε
  rw [Writhe.bandLinking, Writhe.bandLinking, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ a k, Writhe.sideCurve (fun j => ((turnRound T).2.2.2 j).1)
      (fun j => ((turnRound T).2.2.2 j).2) a k = fun t =>
        Writhe.sideCurve (fun j => (T.2.2.2 j).1) (fun j => (T.2.2.2 j).2) (-a) k (-t) :=
    fun a k => funext fun t => by simp [Writhe.sideCurve, turnRound]
  have h2 : |(-ε)| ≤ ε₀ ∧ |ε| ≤ ε₀ := by
    rw [abs_neg, abs_of_pos hmem.1]
    exact ⟨hmem.2, hmem.2⟩
  rw [h1, h1, neg_neg, gaussLinking_comp_neg_left _ (h.periodic_sideCurve ε j),
    gaussLinking_comp_neg_right _ (h.periodic_sideCurve (-ε) i), neg_neg,
    gaussLinking_symm zero_le_one ((h.contDiff_sideCurve _ _).of_le (by norm_cast))
      ((h.contDiff_sideCurve _ _).of_le (by norm_cast))
      (hne _ _ h2.2 h2.1 (by linarith [hmem.1]) j i)]

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z)

/-- The reversed link has the same value. -/
theorem linkValue_reverse {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    linkValue v hz K.reverse = linkValue v hz K := by
  cases n with
  | zero => exact congrArg _ (Knot.Link.ext fun i => i.elim0)
  | succ k =>
    obtain ⟨f, h1, h2⟩ : ∃ f : LaurentPolynomial (LaurentPolynomial ℤ) →+* R,
        f (LaurentPolynomial.T 1) = z ∧ Units.map f.toMonoidHom laurentV⁻¹ = v⁻¹ := by
      refine ⟨laurentHom v hz.unit, by rw [laurentHom_T, zpow_one, hz.unit_spec], ?_⟩
      rw [map_inv, inv_inj]
      exact Units.ext ((laurentHom_C_T v hz.unit 1).trans (by rw [zpow_one]))
    have hP := polynomial_isHomflyPolynomial.map f (h1.symm ▸ hz.isRegular.left)
    have hP' : IsHomflyPolynomial v⁻¹ z fun n K => f (polynomial (n := n) K) := h1 ▸ h2 ▸ hP
    rw [linkValue_eq_mul_homfly v hz hP', linkValue_eq_mul_homfly v hz hP',
      Knot.Link.toSphere_reverse, polynomial_reverse]

include hz in
/-- **A link of space that is turned round** has the same class in the skein. -/
theorem mk_turnRound (L : ClosedLink (univ : Set ℂ)) :
    ClosedSkein.mk x v z ⟨turnRound L.1, isSurfaceTangle_turnRound L.2⟩ =
      ClosedSkein.mk x v z L := by
  obtain ⟨z', hz'⟩ := hz.exists_left_inv
  have h1 (L : ClosedLink (univ : Set ℂ)) : ClosedSkein.mk x v z L =
      planeInvariant x v hz L • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
    obtain ⟨c, hc⟩ := exists_mk_eq_smul_empty x v z hz' L
    have h2 := congrArg (planeValue x v hz) hc
    rw [map_smul, planeValue_mk, planeValue_empty, smul_eq_mul, mul_one] at h2
    rw [hc, h2]
  have h2 : (isSurfaceTangle_turnRound L.2).link = L.2.link.reverse :=
    Knot.Link.ext fun i s => congrArg (L.1.2.2.2 i).1 (neg_div _ _).symm
  rw [h1, h1 L, planeInvariant, planeInvariant, h2]
  exact congrArg₂ (fun (n : ℤ) (a : R) => (((x * v⁻¹) ^ n : Rˣ) * a) • _)
    (writhe_turnRound L.2) (linkValue_reverse v hz _)

end BareCurves
