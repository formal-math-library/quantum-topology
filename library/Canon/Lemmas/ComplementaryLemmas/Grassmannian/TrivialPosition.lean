import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.ComplementaryLemmas.Grassmannian.ReducedLoop
import Canon.Lemmas.ComplementaryLemmas.Grassmannian.RelativePosition
import Mathlib.Algebra.DualNumber

/-!
# Trivial relative position, fibrewise and over the base

An isomorphism `β` of two torsors over the punctured disc whose relative position is trivial at
every point of `Spec R` extends to the disc if `R` is reduced
(`ComplementaryLemmas.exists_restrict_eq_restrict`).  Over the dual numbers this fails: the loop
`1 + ε t⁻¹` of the multiplicative group has trivial position at every point of the spectrum and does
not extend (`ComplementaryLemmas.relativePositionAt_dualLoop`, `ComplementaryLemmas.dualLoop_smul_ne_restrict`).
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra WithConv

namespace ComplementaryLemmas

section Reduced

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- **Trivial position over a reduced ring.** If the relative position of `β` is trivial at every
point of the spectrum of a reduced ring `R`, then `β` carries a trivialisation over the disc to a
trivialisation over the disc: it extends over the disc. -/
theorem exists_restrict_eq_restrict [IsReduced R] {E₁ E₂ : DiscTorsor.{u} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv)
    (hβ : ∀ x : PrimeSpectrum R, DiscTorsor.relativePositionAt β x = DoubleCoset.mk _ _ 1)
    (φ₂ : E₂.Triv) : ∃ φ₁ : E₁.Triv, β (E₂.restrict φ₂) = E₁.restrict φ₁ := by
  obtain ⟨φ₁⟩ : Nonempty E₁.Triv := inferInstance
  obtain ⟨g, hgs⟩ : ∃ g : LoopGroup k H R, g • E₁.restrict φ₁ = β (E₂.restrict φ₂) :=
    ⟨_, sdiv_smul _ _⟩
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 (mem_range_toLoopGroup g fun x => by
    have h := (relativePositionAt_of_smul hgs.symm x).symm.trans (hβ x)
    obtain ⟨b, hb, c, hc, hbc⟩ := (DoubleCoset.eq _ _ _ _).1 h.symm
    rw [mul_one] at hbc
    exact hbc ▸ mul_mem hb hc)
  exact ⟨a • φ₁, by rw [E₁.restrict_smul, ha, hgs]⟩

end Reduced

section DualNumbers

open scoped DualNumber

variable (k : Type u) [CommRing k]

/-- The unit `1 + ε t⁻¹` of the Laurent series over the dual numbers. -/
def dualUnit : (LaurentSeries k[ε])ˣ where
  val := 1 + HahnSeries.single (-1) (DualNumber.eps : k[ε])
  inv := 1 - HahnSeries.single (-1) (DualNumber.eps : k[ε])
  val_inv := by
    have h : HahnSeries.single (-1 : ℤ) (DualNumber.eps : k[ε]) *
        HahnSeries.single (-1) (DualNumber.eps : k[ε]) = 0 := by
      rw [HahnSeries.single_mul_single, DualNumber.eps_mul_eps, map_zero]
    linear_combination -h
  inv_val := by
    have h : HahnSeries.single (-1 : ℤ) (DualNumber.eps : k[ε]) *
        HahnSeries.single (-1) (DualNumber.eps : k[ε]) = 0 := by
      rw [HahnSeries.single_mul_single, DualNumber.eps_mul_eps, map_zero]
    linear_combination -h

/-- The loop `1 + ε t⁻¹` of the multiplicative group over the dual numbers. -/
def dualLoop : LoopGroup k (LaurentPolynomial k) k[ε] :=
  gmPointOfUnit k (LaurentSeries k[ε]) (dualUnit k)

/-- The loop `1 + ε t⁻¹` becomes trivial over every ring in which `ε` becomes zero. -/
theorem map_dualLoop {S : Type u} [CommRing S] [Algebra k S] (φ : k[ε] →ₐ[k] S)
    (hφ : φ DualNumber.eps = 0) : LoopGroup.map k (LaurentPolynomial k) φ (dualLoop k) = 1 := by
  refine gmPointValue_injective k _ (Units.ext ?_)
  rw [LoopGroup.map, gmPointValue_pointsMap, dualLoop, gmPointValue_gmPointOfUnit, map_one]
  change (LaurentSeries.mapAlgHom φ) (1 + HahnSeries.single (-1) (DualNumber.eps : k[ε])) = 1
  rw [map_add, map_one]
  refine add_eq_left.2 (HahnSeries.ext (funext fun n => ?_))
  change φ ((HahnSeries.single (-1) (DualNumber.eps : k[ε])).coeff n) = 0
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact hφ
  · exact map_zero φ

/-- The coordinate of a point of the multiplicative group is its value. -/
theorem ofConv_T_eq_gmPointValue {S : Type u} [CommRing S] [Algebra k S]
    (g : Points k (LaurentPolynomial k) S) :
    g.val.ofConv (LaurentPolynomial.T 1) = (gmPointValue k S g : S) :=
  rfl

/-- The loop `1 + ε t⁻¹` over the dual numbers of a non-zero ring is no arc. -/
theorem dualLoop_notMem_range [Nontrivial k] :
    dualLoop k ∉ (ArcGroup.toLoopGroup k (LaurentPolynomial k) k[ε]).range := by
  intro h
  have h1 := (mem_range_toLoopGroup_iff (dualLoop k)).1 h (LaurentPolynomial.T 1) (-1) (by decide)
  rw [ofConv_T_eq_gmPointValue, dualLoop, gmPointValue_gmPointOfUnit] at h1
  have h2 : (dualUnit k : LaurentSeries k[ε]).coeff (-1) = DualNumber.eps := by
    change (1 + HahnSeries.single (-1) (DualNumber.eps : k[ε])).coeff (-1) = _
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same, HahnSeries.coeff_one,
      if_neg (by decide), zero_add]
  rw [h2] at h1
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h1)

variable {E₁ E₂ : DiscTorsor.{u} k (LaurentPolynomial k) k[ε]}
  {β : E₂.GenTriv →[LoopGroup k (LaurentPolynomial k) k[ε]] E₁.GenTriv} {φ₁ : E₁.Triv}
  {φ₂ : E₂.Triv}

/-- **Over the dual numbers the fibrewise position does not see the loop `1 + ε t⁻¹`**: an
isomorphism over the punctured disc that is this loop in some trivialisations has trivial position
at every point of the spectrum. -/
theorem relativePositionAt_dualLoop (h : β (E₂.restrict φ₂) = dualLoop k • E₁.restrict φ₁)
    (x : PrimeSpectrum k[ε]) : DiscTorsor.relativePositionAt β x = DoubleCoset.mk _ _ 1 := by
  rw [relativePositionAt_of_smul h, map_dualLoop, map_one]
  change algebraMap k[ε] x.asIdeal.ResidueField DualNumber.eps = 0
  refine pow_eq_zero_iff two_ne_zero |>.1 ?_
  rw [← map_pow, pow_two, DualNumber.eps_mul_eps, map_zero]

/-- An isomorphism over the punctured disc that is the loop `1 + ε t⁻¹` in some trivialisations does
not extend over the disc. -/
theorem dualLoop_smul_ne_restrict [Nontrivial k]
    (h : β (E₂.restrict φ₂) = dualLoop k • E₁.restrict φ₁) (φ : E₁.Triv) :
    β (E₂.restrict φ₂) ≠ E₁.restrict φ := by
  intro hφ
  refine dualLoop_notMem_range k ⟨φ /ₛ φ₁, smul_right_cancel (E₁.restrict φ₁) ?_⟩
  rw [← h, hφ, ← E₁.restrict_smul, sdiv_smul]

end DualNumbers

end ComplementaryLemmas
