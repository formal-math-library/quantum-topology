import Canon.Lemmas.ClassicalLanglands.TopForm.CoordinateFrame

/-!
# Top forms on the parts of a scheme

A top form on an open is a family of top forms on its parts of each dimension.

## Main results

* `ClassicalLanglands.bijective_restrict_parts`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens)

/-- **A top form is a family of top forms on the parts of each dimension.** -/
theorem bijective_restrict_parts :
    Function.Bijective fun (η : TopForm X U) (n : ℕ) =>
      TopForm.restrict (inf_le_left : U ⊓ dimensionLocus X n ≤ U) η := by
  refine ⟨fun η η' h => TopForm.ext fun n W v => ?_, fun ω => ?_⟩
  · exact congrArg (fun θ : TopForm X (U ⊓ dimensionLocus X n) =>
      θ.eval n ⟨W.1, le_inf W.2 (W.2.trans inf_le_right)⟩ v) (congrFun h n)
  · have hn {n : ℕ} {W : X.left.Opens} (hW : W ≤ U ⊓ dimensionLocus X n) :
        W ≤ U ⊓ dimensionLocus X n ⊓ dimensionLocus X n := le_inf hW (hW.trans inf_le_right)
    let η : TopForm X U := ⟨fun i => (ω i.1).1 ⟨i.1, i.2.1, hn i.2.2⟩, fun n W W' h v =>
      (ω n).2 n ⟨W.1, hn W.2⟩ ⟨W'.1, hn W'.2⟩ h v⟩
    refine ⟨η, funext fun n => TopForm.ext fun m W v => ?_⟩
    by_cases hm : n = m
    · subst hm
      have h : (TopForm.restrict (inf_le_left : U ⊓ dimensionLocus X n ≤ U) η).1 ⟨n, W⟩ =
        (ω n).1 ⟨n, W⟩ := rfl
      exact AlternatingMap.congr_fun h v
    · exact sections_ext_nhds X fun x hx => absurd
        (mem_dimensionLocus_unique (W.2 hx).1.2 (W.2 hx).2) hm

end ClassicalLanglands
