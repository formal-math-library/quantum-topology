/-
The stack charts of `Y_n` as complements of divisors.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Coordinates
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Diagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Regular
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Subfamily
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FlatCover
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The stack charts of `Y_n` are complements of divisors

The minor of a word on the chart of another is a function of pure weight, is not a zero divisor
and cuts out the intersection with the chart of that word.  So every coherent sheaf on `Y_n` is a
quotient of a flat coherent one, and on a product of two such varieties one of a sum of external
products.

## Main results

* `CautisKamnitzer.Chain.frameMinor_mem_piece`
* `CautisKamnitzer.isLocalizationAway_chartMinor`, and the instance of `FurtherTheory.IsDivisorial`
-/

noncomputable section

open CategoryTheory LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram
  FurtherTheory

open scoped nonZeroDivisors

namespace CautisKamnitzer

namespace Chain

variable {R : Type} [CommRing R] [Algebra ℂ R] {N n : ℕ} {e : Fin 2 × Fin N → ℤ} {d : ℤ}
  {U : Chain R N n} {ρ : R →ₐ[ℂ] R[T;T⁻¹]}

/-- **Minors have pure weight**: that at `t` on the chart of `s` has as weight the sum of the
weights of the vectors of `t` minus those of `s`. -/
theorem frameMinor_mem_piece (he : IsWeight e d)
    (hρ : U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R))) {s : Frame N n}
    {χ : ChartRing s →ₐ[ℂ] R} (hχ : (universalChain s).map χ.toRingHom = U) (t : Frame N n) :
    χ (frameMinor s t) ∈ piece ρ (∑ i, ∑ r, (e (t i r) - e (s i r))) := by
  rw [frameMinor, map_prod]
  refine SetLike.prod_mem_graded (piece ρ) (fun i => ∑ r, (e (t i r) - e (s i r))) _ fun i _ => ?_
  have hM : (U.space i).IsFrameMatrix (s i) ((chartMatrix s i).map χ.toRingHom) :=
    hχ ▸ (isFrameMatrix_universalChain s i).coordMap χ.toRingHom
  rw [AlgHom.map_det, Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  rw [show ∑ r, (e (t i r) - e (s i r)) = ∑ r, (e (t i (σ r)) - e (s i r)) by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ fun r => e (t i r)]]
  exact SetLike.prod_mem_graded (piece ρ) _ _ fun r _ =>
    frameMatrix_mem_piece he hρ hM (t i (σ r)) r

end Chain

open Chain

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- An intersection of stack charts is a domain. -/
theorem isDomain_chartOverlap (U : ChartSet n) : IsDomain (chartOverlap hn U) :=
  isDomain_of_isUniversalFor_stack hn (nonempty_chartFrames hn U)
    (fun s hs => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨_, rfl⟩)
    (isUniversalFor_chartChain hn U)

/-- The function cutting the chart of a word out of an intersection: a minor on one of its
charts. -/
def chartMinor (v : Fin n → Fin 2) (U : ChartSet n) : chartOverlap hn U :=
  IsScalarTower.toAlgHom ℂ (ChartRing (wordFrame hn U.2.choose)) (chartOverlap hn U)
    (frameMinor (wordFrame hn U.2.choose) (wordFrame hn v))

/-- It is not zero. -/
theorem chartMinor_ne_zero (v : Fin n → Fin 2) (U : ChartSet n) : chartMinor hn v U ≠ 0 := by
  have : IsDomain (ChartRing (wordFrame hn U.2.choose)) := by
    obtain ⟨e⟩ := Chain.nonempty_chartRing_equiv (N := N)
      (fun k => if h : k < n then U.2.choose ⟨k, h⟩ else 0) hn
    exact MulEquiv.isDomain (MvPolynomial (Fin n) ℂ) e.toMulEquiv
  refine fun h => frameMinor_stackFrame_ne_zero (N := N) hn _ _
    (IsLocalization.injective (chartOverlap hn U)
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        (x := ∏ t ∈ chartFrames hn U, frameMinor (wordFrame hn U.2.choose) t) ?_)
      (h.trans (map_zero _).symm))
  refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
  obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 ht
  exact frameMinor_stackFrame_ne_zero hn _ _

/-- Its restriction differs from that of the smaller intersection by a unit. -/
theorem exists_isUnit_chartRes_chartMinor (v : Fin n → Fin 2) {U V : ChartSet n} (h : U ≤ V) :
    ∃ u : chartOverlap hn V, IsUnit u ∧
      chartRes hn h (chartMinor hn v U) = u * chartMinor hn v V := by
  let χ := IsScalarTower.toAlgHom ℂ (ChartRing (wordFrame hn U.2.choose)) (chartOverlap hn U)
  let χ' := IsScalarTower.toAlgHom ℂ (ChartRing (wordFrame hn V.2.choose)) (chartOverlap hn V)
  have hφ : (universalChain (wordFrame hn U.2.choose)).map
      ((chartRes hn h).comp χ).toRingHom = chartChain hn V :=
    ((universalChain _).map_map χ.toRingHom (chartRes hn h).toRingHom).symm.trans
      (map_chartRes hn h)
  refine ⟨_, (isFramedBy_map_universalChain_iff _ (wordFrame hn V.2.choose)
    ((chartRes hn h).comp χ)).1 ?_,
    map_frameMinor_eq_mul (φ := (chartRes hn h).comp χ) (ψ := χ') hφ _⟩
  rw [hφ]
  exact (isUniversalFor_chartChain hn V).1 _ (Finset.mem_image_of_mem _ V.2.choose_spec)

/-- It cuts out the intersection with that chart. -/
theorem isLocalizationAway_chartMinor (v : Fin n → Fin 2) {U V : ChartSet n} (h : U ≤ V)
    (hV : V.1 = insert v U.1) :
    letI := (chartRes hn h).toRingHom.toAlgebra
    IsLocalization.Away (chartMinor hn v U) (chartOverlap hn V) := by
  classical
  let := (chartRes hn h).toRingHom.toAlgebra
  let χ := IsScalarTower.toAlgHom ℂ (ChartRing (wordFrame hn U.2.choose)) (chartOverlap hn U)
  have h' := (isUniversalFor_chartChain hn U).isLocalizationAway
    (isUniversalFor_chartChain hn V) (Finset.image_subset_image h) (map_chartRes hn h)
    (s := wordFrame hn U.2.choose) (χ := χ) rfl
  have hmem : wordFrame hn v ∈ chartFrames hn V :=
    Finset.mem_image_of_mem _ (hV ▸ Finset.mem_insert_self v U.1)
  have hdvd : χ (∏ t ∈ chartFrames hn V, frameMinor (wordFrame hn U.2.choose) t) ∣
      chartMinor hn v U ^ 1 := by
    rw [← Finset.mul_prod_erase _ _ hmem, map_mul, pow_one]
    refine IsUnit.mul_right_dvd ?_ |>.2 dvd_rfl
    rw [map_prod, IsUnit.prod_iff]
    intro t ht
    obtain ⟨htne, ht⟩ := Finset.mem_erase.1 ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    refine (isFramedBy_map_universalChain_iff _ _ χ).1
      ((isUniversalFor_chartChain hn U).1 _ (Finset.mem_image_of_mem _ ?_))
    exact (Finset.mem_insert.1 (hV ▸ hu)).resolve_left fun huv => htne (huv ▸ rfl)
  exact IsLocalization.Away.of_dvd_pow (S := chartOverlap hn V) (a := 1) (b := 1)
    ((map_dvd χ (Finset.dvd_prod_of_mem _ hmem)).trans (by rw [pow_one])) hdvd

/-- **The stack charts of `Y_n` are complements of divisors.** -/
instance : IsDivisorial (chartDiagram hn d w) where
  exists_divisor U := ⟨⟨{U.2.choose}, Finset.singleton_nonempty _⟩,
    Finset.singleton_subset_iff.2 U.2.choose_spec, ⟨{
      fn := chartMinor hn U.2.choose
      wt := fun V => ∑ i, ∑ r, (-torusWeight d w (wordFrame hn U.2.choose i r) -
        -torusWeight d w (wordFrame hn V.2.choose i r))
      fn_mem := fun V => Chain.frameMinor_mem_piece
        (isWeight_neg_torusWeight d w) (chartCoaction_spec hn d w V).1
        (s := wordFrame hn V.2.choose) rfl (wordFrame hn U.2.choose)
      fn_regular := fun V =>
        have : IsDomain ((chartDiagram hn d w).ring V) := isDomain_chartOverlap hn V
        mem_nonZeroDivisors_of_ne_zero (chartMinor_ne_zero hn U.2.choose V)
      exists_unit := fun h => exists_isUnit_chartRes_chartMinor hn U.2.choose h
      isLocalization := fun {V _} h hW => isLocalizationAway_chartMinor hn U.2.choose h <|
        (congrArg Subtype.val (hW.unique (isLUB_union V _))).trans (Finset.union_comm _ _) }⟩⟩

end CautisKamnitzer

end
