import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftPropertiesFunctor

/-!
# Componentwise shifts along a refinement

The componentwise shift along a disjoint cover is the one along any finer disjoint cover by the
pulled back numbers.  The common refinement of two disjoint covers is a disjoint cover.

## Main results

* `ClassicalLanglands.componentShiftRefineIso`.
-/

universe w w' u t t'

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {ι : Type t} {W : ι → Opens X} {κ : Type t'} {V : κ → Opens X}

lemma pairwise_disjoint_inf (hW : Pairwise fun i j => W i ⊓ W j = ⊥)
    (hV : Pairwise fun i j => V i ⊓ V j = ⊥) :
    Pairwise fun p q : ι × κ => (W p.1 ⊓ V p.2) ⊓ (W q.1 ⊓ V q.2) = ⊥ := fun p q h =>
  eq_bot_iff.2 fun x ⟨⟨hp, hp'⟩, hq, hq'⟩ => by
    by_cases h₁ : p.1 = q.1
    · exact (hV fun e => h (Prod.ext h₁ e)).le (show x ∈ V p.2 ⊓ V q.2 from ⟨hp', hq'⟩)
    · exact (hW h₁).le (show x ∈ W p.1 ⊓ W q.1 from ⟨hp, hq⟩)

lemma iSup_inf_eq_top (hW : ⨆ i, W i = ⊤) (hV : ⨆ i, V i = ⊤) :
    ⨆ p : ι × κ, W p.1 ⊓ V p.2 = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW.ge (trivial : x ∈ (⊤ : Opens X)))
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hV.ge (trivial : x ∈ (⊤ : Opens X)))
    exact Opens.mem_iSup.2 ⟨(i, j), hi, hj⟩

variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (V i) R))]
  (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
  (hdisj' : Pairwise fun i j => V i ⊓ V j = ⊥) (hcov' : ⨆ i, V i = ⊤)

/-- **The componentwise shift along a cover is the one along a finer cover.** -/
def componentShiftRefineIso (τ : κ → ι) (hτ : ∀ j, V j ≤ W (τ j)) (d : ι → ℤ) :
    componentShift R hdisj hcov d ≅ componentShift R hdisj' hcov' fun j => d (τ j) :=
  haveI := finite_nonempty_of_cover hdisj' hcov'
  (nonemptyPartsSplitFamily (R := R) hdisj' hcov').natIso fun j =>
    componentShiftRestrictIso hdisj hcov d (τ j.1) (hτ j.1) ≪≫
      (componentShiftRestrictIso hdisj' hcov' (fun j => d (τ j)) j.1 le_rfl).symm

end ClassicalLanglands
