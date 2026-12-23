/-
Neutral pieces of gluings of representatives.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.Structural
import Canon.Lemmas.BordismPresentation.Signature.Transport

/-!
# Neutral pieces

When the weights of a gluing are the sums of those of its two halves and one half has signature
zero, the inclusion of the other half transports the weights.  The closed-up 3-manifold of a
representative of the mapping cylinder of the identity of a product 1-morphism retracts onto
either of its cylinders over the bounding surfaces of the ends.

## Main results

* `transports_of_add`, `Transports.hasZeroSignature`.
* `exists_retraction_of_isProductOver`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B A' B' A'' B'' : Obj}

/-- If the weights of `z` are the sums of those of `x` and of `y` on the preimages and `y` has
signature zero, then the inclusion of `x` transports the weights. -/
theorem transports_of_add {f g : Hom A B} {f' g' : Hom A' B'} {f'' g'' : Hom A'' B''}
    {x : TwoHom f g} {y : TwoHom f' g'} {z : TwoHom f'' g''}
    {j : x.bordism.carrier → z.bordism.carrier} {i : x.bounding.carrier → z.bounding.carrier}
    {i' : y.bounding.carrier → z.bounding.carrier} (hi : Continuous i) (hi' : Continuous i')
    (he : ∀ p, z.boundaryIncl (z.inclBordism (j p)) = i (x.boundaryIncl (x.inclBordism p)))
    (hy : y.bounding.HasZeroSignature)
    (hadd : ∀ (U : Opens z.bounding.carrier), IsClosed (U : Set z.bounding.carrier) →
      ∀ (U₁ : Opens x.bounding.carrier) (U₂ : Opens y.bounding.carrier),
        (∀ w, w ∈ U₁ ↔ i w ∈ U) → (∀ w, w ∈ U₂ ↔ i' w ∈ U) → ∀ s t u,
        Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U₁) s →
        Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U₂) t →
        Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) u → u = s + t) :
    Transports x z j i := by
  refine ⟨hi, he, fun U U₁ hU h₁ s => ?_⟩
  let U₂ : Opens y.bounding.carrier := ⟨i' ⁻¹' U, U.2.preimage hi'⟩
  have hU₁ : IsClosed (U₁ : Set x.bounding.carrier) := by
    rw [show (U₁ : Set x.bounding.carrier) = i ⁻¹' U from Set.ext h₁]
    exact hU.preimage hi
  have h0 := hy U₂ (hU.preimage hi')
  obtain ⟨u, hu⟩ := z.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
  obtain ⟨t, ht⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel U₁ hU₁
  obtain rfl : u = t := by
    simpa using hadd U hU U₁ U₂ h₁ (fun _ => Iff.rfl) t 0 u ht h0 hu
  exact ⟨fun hs => z.bounding.isSignature_restrictOpens_unique U hU hu hs ▸ ht,
    fun hs => x.bounding.isSignature_restrictOpens_unique U₁ hU₁ ht hs ▸ hu⟩

/-- Transported weights of a representative of signature zero vanish. -/
theorem Transports.hasZeroSignature {f g : Hom A B} {f' g' : Hom A' B'} {x : TwoHom f g}
    {z : TwoHom f' g'} {j : x.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} (h : Transports x z j i)
    (hx : x.bounding.HasZeroSignature) : z.bounding.HasZeroSignature := fun U hU =>
  (h.2.2 U ⟨i ⁻¹' U, U.2.preimage h.1⟩ hU (fun _ => Iff.rfl) 0).2 (hx _ (hU.preimage h.1))

/-- The closed-up 3-manifold of a representative in the class of the mapping cylinder of the
identity of a product 1-morphism retracts onto the cylinder over the bounding surface of
its source, the cylinder over that of its target being read through the map of the product. -/
theorem exists_retraction_of_isProductOver {f : Hom A A'}
    {Φ : A.bounding.carrier → A'.bounding.carrier} (hf : f.IsProductOver Φ)
    (x : TwoHom f f) (hψ : (TwoBordism.Class.mk x.bordism).IsMappingCylinder id) :
    ∃ ρ : C(x.closed.carrier, Icc (0 : ℝ) 1 × A.bounding.carrier),
      (∀ q, ρ (x.inclIn q) = q) ∧ ∀ u p, ρ (x.inclOut (u, Φ p)) = (u, p) := by
  obtain ⟨-, -, e, -, -, he₀, he₁, -⟩ := hf
  let P : f.bounding.carrier → A.bounding.carrier := fun w => (e.symm w).2
  have hP : Continuous P := continuous_snd.comp e.symm.continuous
  have hP₀ : ∀ p, P (f.boundaryIncl (f.inclIn p)) = p := fun p => by
    simp only [P, ← he₀, e.symm_apply_apply]
  have hP₁ : ∀ p, P (f.boundaryIncl (f.inclOut (Φ p))) = p := fun p =>
    (congrArg P (he₁ p).symm).trans (congrArg Prod.snd (e.symm_apply_apply _))
  obtain ⟨d, -, d0, d1, dI, dO⟩ := exists_homeomorph_of_isMappingCylinder x hψ
  obtain ⟨⟨cS, -, cO⟩, cb⟩ := f.continuous_incl
  obtain ⟨ρ, -, hI, -, hO, -⟩ := x.exists_continuousMap
    (φS := fun w => ((0 : Icc (0 : ℝ) 1), P w))
    (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => q)
    (φX := fun w => ((d.symm w).1, P (f.boundaryIncl (f.inclBordism (d.symm w).2))))
    (φO := fun q : Icc (0 : ℝ) 1 × A'.bounding.carrier =>
      (q.1, P (f.boundaryIncl (f.inclOut q.2))))
    (φT := fun w => ((1 : Icc (0 : ℝ) 1), P w))
    (continuous_const.prodMk hP) continuous_id
    ((continuous_fst.comp d.symm.continuous).prodMk
      (hP.comp (cb.comp (cS.comp (continuous_snd.comp d.symm.continuous)))))
    (continuous_fst.prodMk (hP.comp (cb.comp (cO.comp continuous_snd))))
    (continuous_const.prodMk hP)
    ⟨⟨fun p => Prod.ext rfl (hP₀ p), fun p => by simp only [← d0, d.symm_apply_apply],
        fun _ => rfl⟩,
      ⟨fun p => Prod.ext rfl (hP₀ p),
        fun p => by
          simp only [show x.bordism.targetCollar (Manifold.halfLineMk 0, p) = d (1, p) from
            (d1 p).symm, d.symm_apply_apply],
        fun _ => rfl⟩,
      fun u y => by simp only [← dI, d.symm_apply_apply, ← f.inclIn_outEnd, hP₀],
      fun u y => by
        simp only [← dO, d.symm_apply_apply, ← f.inclOut_outEnd]⟩
  exact ⟨ρ, hI, fun u p => (hO (u, Φ p)).trans (Prod.ext rfl (hP₁ p))⟩

end BordismPresentation.Signature
