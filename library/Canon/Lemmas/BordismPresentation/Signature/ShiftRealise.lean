/-
Every shift of the signatures of a representative is realised.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shifted
import Canon.Lemmas.BordismPresentation.Signature.WeightShift

/-!
# Realisation of shifts

For every integer function of the components of the bordism of a representative there is a
representative whose signatures exceed those of the first by that function: a sum with complex
projective planes of either orientation.

## Main results

* `BordismPresentation.Signature.exists_shiftsBy_of`: every shift is realised.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B : Obj} {f g : Hom A B}

/-- The sum of a function supported at one component. -/
theorem componentSum_single {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsClopen D) (q : X)
    (n : ℤ) [Decidable (q ∈ D)] :
    componentSum (Finsupp.single (q : ConnectedComponents X) n) D = if q ∈ D then n else 0 := by
  classical
  rw [componentSum, Finsupp.sum_single_index (by simp)]
  simp [mk_mem_image_iff hD]

/-- A shift by one or minus one at a component is realised. -/
theorem exists_shiftsBy_single (x : TwoHom f g) (q : x.bordism.carrier) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ (y : TwoHom f g) (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
        (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier),
      ShiftsBy (x := x) (y := y) ψ
        (Finsupp.single (q : ConnectedComponents x.bordism.carrier) ε) := by
  classical
  obtain ⟨W, hW, hsig⟩ := x.exists_signature_shift (x.inclBordism q) hε
  let y : TwoHom f g := { x with bounding := W, componentwise := hW }
  refine ⟨y, Diffeomorph.refl _ _ _, RespectsCollars.refl _, fun U U' hU hU' hUU' n => ?_⟩
  obtain ⟨V, hV, hbd, hs⟩ := hsig U hU
  obtain rfl : V = U' := eq_of_inclBordism_mem_iff y hV hU' fun p =>
    (hbd (x.inclBordism p)).trans (hUU' p)
  rw [componentSum_single (isClopen_trace x hU)]
  obtain ⟨m, hm⟩ := (x.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U
    hU).exists
  obtain ⟨m', hm'⟩ :=
    (W.existsUnique_isSignature_restrictOpens finrank_closedModel V hV).exists
  obtain ⟨hin, hout⟩ := hs m m' hm hm'
  have hmm : m' = m + if q ∈ boundingTrace x U then ε else 0 := by
    split_ifs with hq
    exacts [hin hq, (hout hq).trans (add_zero m).symm]
  constructor
  · intro hn
    obtain rfl : n = m := x.bounding.isSignature_restrictOpens_unique U hU hn hm
    rw [← hmm]
    exact hm'
  · intro hn
    have := W.isSignature_restrictOpens_unique V hV hn hm'
    rwa [show n = m by omega]

/-- A sum of two shifts is realised if both summands are, the second at every representative. -/
theorem exists_shiftsBy_add (x : TwoHom f g) {s t : ConnectedComponents x.bordism.carrier →₀ ℤ}
    (hs : ∃ y ψ, ShiftsBy (x := x) (y := y) ψ s)
    (ht : ∀ (y : TwoHom f g) (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
        (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier),
      ∃ z φ, ShiftsBy (x := y) (y := z) φ (pushComponents ψ.continuous t)) :
    ∃ y ψ, ShiftsBy (x := x) (y := y) ψ (s + t) := by
  obtain ⟨y, ψ, hy⟩ := hs
  obtain ⟨z, φ, hz⟩ := ht y ψ
  refine ⟨z, ψ.trans φ, (hy.trans hz).congr fun U hU => ?_⟩
  rw [componentSum_add, componentSum_add,
    componentSum_pushComponents ψ.symm.continuous (isClopen_trace x hU),
    componentSum_pushComponents ψ.continuous
      ((isClopen_trace x hU).preimage ψ.symm.continuous),
    ← preimage_comp, show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply, preimage_id]

/-- **Every shift is realised.** -/
theorem exists_shiftsBy_of (x : TwoHom f g) (s : ConnectedComponents x.bordism.carrier →₀ ℤ) :
    ∃ y ψ, ShiftsBy (x := x) (y := y) ψ s := by
  suffices h : ∀ (n : ℤ) (x : TwoHom f g) (c : ConnectedComponents x.bordism.carrier),
      ∃ y ψ, ShiftsBy (x := x) (y := y) ψ (Finsupp.single c n) by
    suffices key : ∀ (s : ConnectedComponents x.bordism.carrier →₀ ℤ) (y : TwoHom f g)
        (φ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
          (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier),
        ∃ z ψ, ShiftsBy (x := y) (y := z) ψ (pushComponents φ.continuous s) by
      obtain ⟨y, ψ, hy⟩ := key s x (Diffeomorph.refl _ _ _)
      refine ⟨y, ψ, hy.congr fun U hU => ?_⟩
      rw [componentSum_pushComponents _ (isClopen_trace x hU)]
      rfl
    intro s
    induction s using Finsupp.induction_linear with
    | zero => exact fun y φ => ⟨y, _, by simpa [pushComponents] using ShiftsBy.refl y⟩
    | single c n =>
      intro y φ
      rw [pushComponents, Finsupp.mapDomain_single]
      exact h n y _
    | add s t hs ht =>
      intro y φ
      rw [pushComponents, Finsupp.mapDomain_add]
      refine exists_shiftsBy_add y (hs y φ) fun z ψ => ?_
      obtain ⟨w, χ, hw⟩ := ht z (φ.trans ψ)
      refine ⟨w, χ, hw.congr fun U hU => ?_⟩
      rw [componentSum_pushComponents ψ.continuous (isClopen_trace z hU),
        componentSum_pushComponents φ.continuous
          ((isClopen_trace z hU).preimage ψ.continuous),
        componentSum_pushComponents (φ.trans ψ).continuous (isClopen_trace z hU)]
      rfl
  intro n
  have step : ∀ {ε : ℤ}, ε = 1 ∨ ε = -1 → ∀ (n : ℤ),
      (∀ (x : TwoHom f g) (c : ConnectedComponents x.bordism.carrier),
        ∃ y ψ, ShiftsBy (x := x) (y := y) ψ (Finsupp.single c n)) →
      ∀ (x : TwoHom f g) (c : ConnectedComponents x.bordism.carrier),
        ∃ y ψ, ShiftsBy (x := x) (y := y) ψ (Finsupp.single c (n + ε)) := fun hε n hn x c => by
    rw [Finsupp.single_add]
    refine exists_shiftsBy_add x (hn x c) fun y ψ => ?_
    obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe
      (ψ.continuous.connectedComponentsMap c)
    rw [pushComponents, Finsupp.mapDomain_single, ← hq]
    exact exists_shiftsBy_single y q hε
  induction n using Int.induction_on with
  | zero => exact fun x c => ⟨x, _, by simpa using ShiftsBy.refl x⟩
  | succ i hi => exact step (Or.inl rfl) _ hi
  | pred i hi => simpa [sub_eq_add_neg] using step (Or.inr rfl) _ hi

end BordismPresentation.Signature

end
