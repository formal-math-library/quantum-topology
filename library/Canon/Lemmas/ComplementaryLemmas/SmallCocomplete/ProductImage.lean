import Canon.Lemmas.ComplementaryLemmas.SmallCocomplete.Singletons

/-!
# The tensor product of power sets

The image of a product of subsets under a bijection from a finite product of sets is universal among
the maps that preserve unions in each variable: the subsets of a product of sets are the tensor
product of the subsets of the factors.

## Main results

* `ComplementaryLemmas.SmallCocomplete.isUniversalMultilinear_of_bijective`
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet hiding fullSubcomplex
open InfinityCat

noncomputable section

namespace ComplementaryLemmas.SmallCocomplete

variable {ι : Type} {E : SSet.{u}}

/-- Vertices of a product of nerves are given by their elements. -/
theorem valuesAt_nerveEquiv {L : ι → Type u} [∀ i, Preorder (L i)]
    (g : piSSet (fun i => nerve (L i)) ⟶ E) (x : (piSSet fun i => nerve (L i)) _⦋0⦌) :
    valuesAt g (fun i => nerveEquiv (x i)) = Objects.of (g.app _ x) :=
  congrArg (fun v => Objects.of (g.app (op ⦋0⦌) v))
    (funext fun i => nerveEquiv.symm_apply_apply (x i))

variable {A : ι → Type u} {Z : Type u} {m : (∀ i, A i) → Z}
  {r : piSSet (fun i => nerve (Set (A i))) ⟶ nerve (Set Z)}
  (hr : ∀ s : ∀ i, Set (A i), nerveEquiv (r.app (op ⦋0⦌) fun i => nerveEquiv.symm (s i)) =
    m '' {a | ∀ i, a i ∈ s i})

include hr in
/-- The values after taking images of products. -/
theorem valuesAt_image (f : piSSet (fun _ : Unit => nerve (Set Z)) ⟶ E) (s : ∀ i, Set (A i)) :
    valuesAt (piSSetLift (X := fun _ : Unit => nerve (Set Z)) (fun _ => r) ≫ f) s =
      valuesAt f fun _ => m '' {a | ∀ i, a i ∈ s i} :=
  congrArg (fun v => Objects.of (f.app (op ⦋0⦌) v)) (funext fun _ =>
    (nerveEquiv.symm_apply_apply _).symm.trans (congrArg nerveEquiv.symm (hr s)))

include hr in
/-- **The image of a product of sets under a bijection is universal.** -/
theorem isUniversalMultilinear_of_bijective [Finite ι] [DecidableEq ι] (hm : Function.Bijective m)
    (hr' : PreservesColimitsSeparately.{u} r) : IsUniversalMultilinear.{u}
      (piSSetLift (X := fun _ : Unit => nerve (Set Z)) fun _ => r) := by
  have image_singleton (a : ∀ i, A i) : m '' {b | ∀ i, b i ∈ ({a i} : Set (A i))} = {m a} := by
    rw [← Set.image_singleton]
    exact congrArg (m '' ·) (Set.ext fun b => funext_iff.symm)
  refine isUniversalMultilinear_of_order _
    (fun E _ _ f hf => preservesColimitsSeparately_lift_comp (fun _ => r) hf (fun _ => ())
      (fun i x => hr' i x) fun _ _ _ hp => (hp rfl).elim)
    (fun E _ hE f f' hf hf' h y => ?_) (fun E _ hE g hg => ?_)
  · change Objects.of (f.app (op ⦋0⦌) y) ≤ Objects.of (f'.app (op ⦋0⦌) y)
    rw [← valuesAt_nerveEquiv, ← valuesAt_nerveEquiv]
    refine (isLUB_valuesAt_singletons hE hf _).2 ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, ha⟩ := hm.2 (c ())
    have h' : valuesAt (piSSetLift (X := fun _ : Unit => nerve (Set Z)) (fun _ => r) ≫ f)
        (fun i => {a i}) ≤ valuesAt (piSSetLift (fun _ => r) ≫ f') fun i => {a i} := h _
    rw [valuesAt_image hr, valuesAt_image hr, image_singleton, ha] at h'
    exact h'.trans (valuesAt_mono f' fun _ => Set.singleton_subset_iff.2 (hc ()))
  · choose u hu using fun b : Set Z => exists_isLUB hE
      ((fun a : ∀ i, A i => valuesAt g fun i => ({a i} : Set (A i))) '' (m ⁻¹' b))
    have hu' : Monotone u := fun b b' h => (hu b).mono (hu b') (Set.image_mono fun _ ha => h ha)
    let f₁ : nerve (Set Z) ⟶ E :=
      nerveMap hu'.functor ≫ trivialFibrationSection (trivialFibrations_toOrder hE)
    have hf₁ (b : Set Z) : valueAt f₁ b = u b := valueAt_trivialFibrationSection hE (u b)
    have hf₂ : SSet.PreservesSmallColimits.{u} f₁ := by
      refine (preservesSmallColimits_iff_isLUB hE f₁).2 fun S b hb => ?_
      rw [show valueAt f₁ = u from funext hf₁]
      refine ⟨?_, fun z hz => (hu b).2 ?_⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact hu' (hb.1 hc)
      · rintro _ ⟨a, ha, rfl⟩
        obtain rfl := hb.unique (isLUB_sSup S)
        obtain ⟨c, hc, ha⟩ := ha
        exact ((hu c).1 ⟨a, ha, rfl⟩).trans (hz ⟨c, hc, rfl⟩)
    refine ⟨piSSetProj () ≫ f₁, fun i x => ?_, fun x => ?_⟩
    · rw [← Category.assoc, piSSetInsert_proj_self]
      exact hf₂
    · have h₁ := hu (m '' {a | ∀ i, a i ∈ nerveEquiv (x i)})
      rw [Set.preimage_image_eq _ hm.1, ← hf₁] at h₁
      have h₂ := isLUB_valuesAt_singletons hE hg fun i => nerveEquiv (x i)
      have h₃ := valuesAt_image hr (piSSetProj (X := fun _ : Unit => nerve (Set Z)) () ≫ f₁)
        fun i => nerveEquiv (x i)
      rw [valuesAt_nerveEquiv] at h₂ h₃
      change Objects.of (E := E) _ ≤ Objects.of _ ∧ Objects.of (E := E) _ ≤ Objects.of _
      rw [h₃]
      exact ⟨h₁.2 h₂.1, h₂.2 h₁.1⟩

end ComplementaryLemmas.SmallCocomplete
