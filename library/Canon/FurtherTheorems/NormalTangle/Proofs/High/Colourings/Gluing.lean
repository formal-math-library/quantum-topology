/-
Colourings of framed tangles are given by colourings of pieces.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Basic

/-!
# Colourings of pieces

If the lifts of the bases of a framed tangle are parametrised by a compact space, up to signs, then
a colouring is a locally constant function on this space that respects the identifications.

## Main results

* `FieldTheoryResults.FramedCurves.existsUnique_colouring`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} (M : FramedCurves k a b) {S : Type*} [MulAction ℤˣ S]

attribute [local instance] isTopologicalGroup_spin compactSpace_spin

/-- The spin group is a Hausdorff space. -/
theorem t2Space_spin (n : ℕ) : T2Space (spin (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : rotation n x = rotation n y
  · exact (isCoveringMap_rotation n).isSeparatedMap x y h hxy
  · obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation h
    exact ⟨_, _, hA.preimage (continuous_rotation n), hB.preimage (continuous_rotation n), hxA, hyB,
      hAB.preimage _⟩

attribute [local instance] t2Space_spin

theorem continuousOn_polar_frameAt :
    ContinuousOn (fun x => polar (completion (M.frameAt x))) M.carrier :=
  (continuousOn_polar.comp continuousOn_completion fun _ hV => completion_mem hV).comp
    continuousOn_frameAt fun _ hx => linearIndependent_frameAt hx

theorem isCompact_lifts : IsCompact (lifts M) := by
  have hK := (isCompact_slab M).prod (isCompact_univ (X := spin (EuclideanSpace ℝ (Fin (k + 2)))))
  have h1 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin (k + 2)) × spin _ =>
      (rotation (k + 2) y.2).1 - polar (completion (M.frameAt y.1)))
      ((M.carrier ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1) ×ˢ univ) :=
    (continuous_subtype_val.comp ((continuous_rotation _).comp continuous_snd)).continuousOn.sub
      ((continuousOn_polar_frameAt M).comp continuousOn_fst fun y hy => hy.1.1)
  convert hK.of_isClosed_subset (h1.preimage_isClosed_of_isClosed hK.isClosed
    (isClosed_singleton (x := 0))) inter_subset_left using 1
  ext y
  simp only [lifts, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true,
    mem_singleton_iff, sub_eq_zero, and_assoc]
  rfl

instance : CompactSpace (lifts M) := isCompact_iff_compactSpace.1 (isCompact_lifts M)

theorem continuous_smul_lifts (ε : ℤˣ) : Continuous fun y : lifts M => ε • y :=
  Continuous.subtype_mk (continuous_subtype_val.fst.prodMk
    (continuous_const.mul continuous_subtype_val.snd)) _

variable {M}

/-- Colourings are given by locally constant functions on a space that parametrises the lifts. -/
theorem existsUnique_colouring {X : Type*} [TopologicalSpace X] [CompactSpace X] {Φ : X → lifts M}
    (hΦ : Continuous Φ) (hs : ∀ y, ∃ (ε : ℤˣ) (x : X), ε • Φ x = y) {u : X → S}
    (hu : IsLocallyConstant u) (h : ∀ x x' (ε : ℤˣ), Φ x = ε • Φ x' → u x = ε • u x') :
    ∃! c : Colouring M S, ∀ x, c.colour (Φ x) = u x := by
  choose ε r hr using hs
  have h1 : ∀ (ε' : ℤˣ) x, ε (ε' • Φ x) • u (r (ε' • Φ x)) = ε' • u x := fun ε' x => by
    rw [h _ x ((ε (ε' • Φ x))⁻¹ * ε') (by rw [mul_smul, eq_inv_smul_iff, hr]), ← mul_smul,
      mul_inv_cancel_left]
  let Ψ : ℤˣ × X → lifts M := fun z => z.1 • Φ z.2
  have hΨ : Continuous Ψ := continuous_prod_of_discrete_left.2 fun ε =>
    (continuous_smul_lifts M ε).comp hΦ
  have hq : IsQuotientMap Ψ := hΨ.isClosedMap.isQuotientMap hΨ fun y => ⟨(ε y, r y), hr y⟩
  have h2 : IsLocallyConstant fun z : ℤˣ × X => z.1 • u z.2 :=
    ((IsLocallyConstant.of_discrete id).comp_continuous continuous_fst).comp₂
      (hu.comp_continuous continuous_snd) fun ε x => ε • x
  have h3 : (fun y => ε y • u (r y)) ∘ Ψ = fun z => z.1 • u z.2 := funext fun z => h1 z.1 z.2
  refine ⟨⟨fun y => ε y • u (r y), fun s => ?_, fun ε' y => ?_⟩, fun x => ?_, fun c hc => ?_⟩
  · rw [← hq.isOpen_preimage, ← preimage_comp, h3]
    exact h2 s
  · obtain ⟨ε₁, x, rfl⟩ : ∃ (ε₁ : ℤˣ) (x : X), ε₁ • Φ x = y := ⟨_, _, hr y⟩
    rw [← mul_smul, h1, h1, mul_smul]
  · simpa using h1 1 x
  · ext y
    have h4 := c.colour_smul (ε y) (Φ (r y))
    rwa [hr, hc] at h4

end FieldTheoryResults.FramedCurves
