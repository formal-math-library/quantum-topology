/-
The small map of a quadruple model from the triangle domains of a small translate.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso

/-!
# The small map of a quadruple

When the last family is a small translate of the second and for paths near the complex structure
some families in every generic set give each generator an odd number of rigid triangles to its
translate, the small map is bijective on the associated graded for all compatible levels.

## Main result

* `FloerAnalysis.HS.exists_bijective_smallMap`: the field `small` of a quadruple model.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.HS

/-- **The small map.**  Odd counts to the translates, for some families of every generic set,
make the map with the top generator bijective on the associated graded. -/
theorem exists_bijective_smallMap {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    {u : Finset Q.Surface} (hu : ∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (Q.curve i c))
    {θ'' : Q.Generator 1 3} {E : Set Q.Surface} (huE : (u : Set Q.Surface) ⊆ E)
    {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    {J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hcount : ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
        (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1)
        (range ∘ Q.curve 3) Q.w K x.1 θ''.1 (e x).1).ncard)
    (P : (ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (hP : HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
      (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P) :
    ∃ K, P K ∧ ∀ z ⊆ u, ∀ A, Q.IsLevelSystem z A →
      Function.Bijective (sameLevel (A 0 1) (fun v => A 0 3 v - A 1 3 θ'')
        (slot (triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w K)
          θ'')) := by
  obtain ⟨K, ⟨hPK, T, hfam⟩, hK⟩ := hcount
    (fun K => P K ∧ ∃ T, IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
      (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K)
    fun T hT => ⟨(hP T hT).1, (hP T hT).2.imp fun G hG =>
      ⟨hG.1, hG.2.1, fun J hJ => ⟨hG.2.2 J hJ, T, J.2⟩⟩⟩
  refine ⟨K, hPK, fun z hz A hA => ?_⟩
  refine bijective_sameLevel_slot_of_translate (K := fun _ _ _ => K) Δ hfam htr (fun x => ?_)
    (fun p hp => hu p (hz hp)) ((Finset.coe_subset.2 hz).trans huE) hA
  rw [slot_single_apply (K := fun _ _ _ => K)]
  exact ZMod.natCast_eq_one_iff_odd.2 (hK x)

end FloerAnalysis.HS
