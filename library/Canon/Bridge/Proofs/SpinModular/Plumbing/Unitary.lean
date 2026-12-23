import Canon.Bridge.Proofs.SpinModular.Plumbing.Conjugate
import Canon.Bridge.Proofs.SpinModular.Plumbing.Evaluation
import Canon.ChernSimons.UnitaryPlumbing

/-!
# The surgery sum of `U(N)` as the evaluation of a plumbing link

In a ribbon fusion category whose simple classes are the colours of `U(N)` at level `k`, with their
dimensions, twists and S-matrix, the evaluation of the link of a plumbing tree in the parts of the
Kirby colour of given degrees is the surgery sum `ChernSimons.unitaryKirbySum`.

## Main results

* `Canon.SpinModular.eq_unitaryKirbySum_of_isGradedEvaluation`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.SpinModular

open ChernSimons
open GrothendieckRing (dualClass)

universe v u g

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)] {G : Type g} [CommGroup G] {deg : TensorCat.SimpleClass C → G} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {N k : ℕ} (e : SimpleClass C ≃ ↥(⋃ t, unitaryColours N k t))

include e in
/-- **The surgery sum of `U(N)` is the evaluation of the plumbing link.** -/
theorem eq_unitaryKirbySum_of_isGradedEvaluation (hdeg : IsDegree ℂ (additiveDegree deg))
    (hdim : ∀ s, qdim ℂ s.rep = unitaryDimension N k (e s))
    (htwist : ∀ s, twistScalar ℂ s.rep = unitaryTwist N k (e s))
    (hS : ∀ s t, conj (sMatrix ℂ C s t) =
      unitarySMatrix N k (e s) (e t) / unitarySMatrix N k (weylVector N) (weylVector N))
    {Γ : Plumbing.Graph m} (hL : Plumbing.IsChainedLink Γ.graph L.toLink)
    (hfr : L.framing = Γ.weight) {d : Fin m → G} (hd : ∀ i, d i * d i = 1)
    {T : Fin m → Set (Fin N → ℝ)} (hT : ∀ i, T i ⊆ ⋃ t, unitaryColours N k t)
    (hT' : ∀ i s, deg (TensorCat.otherSimpleClassEquiv s) = d i ↔ (e s : Fin N → ℝ) ∈ T i) {F : ℂ}
    (hF : ReshetikhinTuraev.IsGradedEvaluation ℂ (TensorCat.otherTwist C) deg L d F) :
    F = unitaryKirbySum N k Γ T := by
  classical
  let a : Fin m → SimpleClass C → ℂ := fun i s =>
    (if deg (TensorCat.otherSimpleClassEquiv s) = d i then qdim ℂ s.rep else 0) *
      (qdim ℂ s.rep ^ (1 - (Γ.degree i : ℤ)) * twistScalar ℂ s.rep ^ Γ.weight i)
  have h1 : F = ∑ f : Fin m → SimpleClass C, (∏ i, a i (f i)) *
      ∏ i, ∏ j, if i < j ∧ Γ.graph.Adj i j then sMatrix ℂ C (f i) (f j) else 1 := by
    refine (eq_sum_of_isGradedEvaluation_of_isChainedLink hdeg hL hd hF).trans
      (Finset.sum_congr rfl fun f _ => ?_)
    rw [hfr, ← mul_assoc, ← Finset.prod_mul_distrib]
    rfl
  have ha : ∀ i s, a i (dualClass ℂ s) = a i s := fun i s => by
    have hs : deg (TensorCat.otherSimpleClassEquiv (dualClass ℂ s)) =
        (deg (TensorCat.otherSimpleClassEquiv s))⁻¹ :=
      congrArg Additive.toMul (hdeg.deg_dualClass s)
    simp only [a, hs, qdim_dualClass, twistScalar_dualClass, inv_eq_iff_eq_inv,
      inv_eq_of_mul_eq_one_left (hd i)]
  rw [h1, ← sum_prod_conj_sMatrix hL.1.isAcyclic a ha]
  let ι : (Fin m → SimpleClass C) → Fin m → Fin N → ℝ := fun f i => e (f i)
  have hι : Function.Injective ι := fun f f' h => funext fun i =>
    e.injective (Subtype.val_injective (congrFun h i))
  have himage : Set.univ.pi T = ι '' {f | ∀ i, ι f i ∈ T i} := by
    ext α
    refine ⟨fun h => ⟨fun i => e.symm ⟨α i, hT i (h i trivial)⟩, fun i => ?_,
      funext fun i => ?_⟩, ?_⟩
    · simpa [ι] using h i trivial
    · simp [ι]
    · rintro ⟨f, hf, rfl⟩ i -
      exact hf i
  rw [unitaryKirbySum, himage, finsum_mem_image hι.injOn, finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  have ha' : ∀ i, a i (f i) = (if ι f i ∈ T i then unitaryDimension N k (ι f i) else 0) *
      (unitaryDimension N k (ι f i) ^ (1 - (Γ.degree i : ℤ)) *
        unitaryTwist N k (ι f i) ^ Γ.weight i) := fun i => by
    simp only [a, hT', hdim, htwist, ι]
  simp only [ha', Finset.prod_mul_distrib, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h : ∀ i, ι f i ∈ T i
  · rw [if_pos h, unitaryLinkValue, mul_assoc]
    simp only [h, if_true]
    rw [Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_mul_distrib]
    simp only [hS, ι]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul, zero_mul]

end Canon.SpinModular

end
