import Canon.Lemmas.ConformalNet.Summand
import Canon.Lemmas.VonNeumann.Centre

/-!
# Conformal nets with finite-dimensional centre

A conformal net one of whose algebras has finite-dimensional centre is a finite direct sum of
irreducible conformal nets.

## Main results

* `ConformalNet.Net.isDirectSum_summand`: orthogonal families of sum one give a direct sum.
* `ConformalNet.Net.IsConformal.exists_centralFamily`: the minimal families.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

/-- A net is the direct sum of its summands at orthogonal families of sum one. -/
theorem isDirectSum_summand {n : ℕ} (P : Fin n → CentralFamily A)
    (ho : ∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0)
    (hone : ∀ I, ∑ i, (P i).proj I = 1) : A.IsDirectSum fun i => (P i).summand := by
  refine ⟨fun i I => (P i).projection I, fun i I J f x => ((P i).summand_map_projection f x).symm,
    fun I => ⟨fun x y h => ?_, fun y => ⟨∑ i, (P i).extend I (y i), funext fun j => ?_⟩⟩⟩
  · have he : ∀ i, x * (P i).proj I = y * (P i).proj I := fun i => by
      rw [← (P i).extend_projection, ← (P i).extend_projection]
      exact congrArg ((P i).extend I) (congrFun h i)
    calc x = ∑ i, x * (P i).proj I := by rw [← Finset.mul_sum, hone, mul_one]
      _ = ∑ i, y * (P i).proj I := Finset.sum_congr rfl fun i _ => he i
      _ = y := by rw [← Finset.mul_sum, hone, mul_one]
  · show (P j).projection I (∑ i, (P i).extend I (y i)) = y j
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_)
      (fun h => absurd (Finset.mem_univ j) h)]
    · exact (P j).projection_extend (y j)
    have h0 : (P j).projection I ((P i).proj I) = 0 := by
      rw [← mul_one ((P j).projection I ((P i).proj I)), ← (P j).projection_proj,
        ← _root_.map_mul, ho i j hij, map_zero]
    rw [← (P i).projection_extend (y i), (P i).extend_projection, _root_.map_mul, h0, mul_zero]

namespace IsConformal

variable (hA : A.IsConformal)

include hA in
/-- A finite-dimensional centre gives finitely many orthogonal families of nonzero central
projections of sum one with irreducible summands. -/
theorem exists_centralFamily (I₀ : Interval)
    [FiniteDimensional ℂ (centreAlgebra (A.alg I₀).alg).toStarSubalgebra] :
    ∃ (n : ℕ) (P : Fin n → CentralFamily A), (∀ i, (P i).summand.IsIrreducible) ∧
      (∀ i I, (P i).proj I ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0) ∧ ∀ I, ∑ i, (P i).proj I = 1 := by
  classical
  obtain ⟨s, hs, ho, hone, -, -⟩ := A.exists_minimal_central_projections I₀
  let e : Fin s.card ≃ s := s.equivFin.symm
  let P : Fin s.card → CentralFamily A := fun i =>
    { proj := fun I => A.map (Interval.affine I₀ I) (e i).1
      commute := fun I => A.commute_map_affine (hs _ (e i).2).2.2.1
      isStarProjection := fun I => A.isStarProjection_map _ (hs _ (e i).2).1
      map_proj := fun f => hA.map_map_affine f (hs _ (e i).2).2.2.1 }
  refine ⟨s.card, P, fun i I => ⟨?_⟩,
    fun i I h => (hs _ (e i).2).2.1 (A.map_injective _ (h.trans (map_zero _).symm)),
    fun i j hij I => ?_, fun I => ?_⟩
  · rw [inter_commutant_eq_range_algebraMap_iff]
    refine isFactorB_centralCorner _ ((P i).isStarProjection_coe I) fun g hg hgp hpg => ?_
    let g₁ : (A.alg I).Elements := ⟨g, ((mem_centreAlgebra _).1 hg).1⟩
    have hgc : ∀ x, Commute g₁ x := fun x => A.commute_of_mem_centreAlgebra hg x
    have hg₁ : IsStarProjection g₁ :=
      ⟨Subtype.ext hgp.isIdempotentElem.eq, Subtype.ext hgp.isSelfAdjoint.star_eq⟩
    have hp : (e i).1 * A.map (Interval.affine I I₀) g₁ = A.map (Interval.affine I I₀) g₁ := by
      have h := congrArg (A.map (Interval.affine I I₀))
        (show (P i).proj I * g₁ = g₁ from Subtype.ext hpg)
      rwa [A.map_mul _ (Interval.isPreserving_affine I I₀), map_affine_map_affine] at h
    rcases (hs _ (e i).2).2.2.2 _ (A.commute_map_affine hgc) (A.isStarProjection_map _ hg₁) hp with
      h | h
    · refine Or.inl (congrArg Subtype.val (A.map_injective (Interval.affine I I₀)
        (h.trans (map_zero _).symm)) : _)
    · refine Or.inr (congrArg Subtype.val (?_ : g₁ = (P i).proj I))
      rw [← A.map_affine_map_affine (J := I₀) g₁, h]
  · rw [← A.map_mul _ (Interval.isPreserving_affine I₀ I),
      ho _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h)), map_zero]
  · show ∑ i, A.map (Interval.affine I₀ I) (e i).1 = 1
    rw [← map_sum, e.sum_comp (fun z : s => z.1), Finset.sum_coe_sort s fun z => z, hone,
      A.map_one]

end IsConformal

end Net

end ConformalNet
