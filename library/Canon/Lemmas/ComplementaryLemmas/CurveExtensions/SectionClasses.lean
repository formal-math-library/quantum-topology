import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.LocalMaps
import Canon.Lemmas.LanglandsStatement.Whittaker.CechClasses

/-!
# The class of an extension of a line bundle

Sections of an extension of a line bundle `M` by `M ⊗ N` over the two opens of a cover differ on the
overlap by the product with a section of `N`. The class of this section does not depend on the cover
or on the sections.

## Main results

* `ComplementaryLemmas.CurveExtensions.haveSameClass_of_sections`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

namespace ComplementaryLemmas.CurveExtensions

variable {X : Scheme.{u}} {M N E : X.Modules} {ι : tensorObj M N ⟶ E} {π : E ⟶ M} {w : ι ≫ π = 0}

/-- **The class of an extension does not depend on the cover**: the differences of sections over the
opens of two covers have the same class. -/
theorem haveSameClass_of_sections (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hS : (ShortComplex.mk ι π w).ShortExact) {U₀ U₁ V₀ V₁ : X.Opens} {s₀ : localHoms M E U₀}
    {s₁ : localHoms M E U₁} {s₀' : localHoms M E V₀} {s₁' : localHoms M E V₁}
    (h₀ : ∀ W t, π.app W.1 (s₀.1 W t) = t) (h₁ : ∀ W t, π.app W.1 (s₁.1 W t) = t)
    (h₀' : ∀ W t, π.app W.1 (s₀'.1 W t) = t) (h₁' : ∀ W t, π.app W.1 (s₁'.1 W t) = t)
    {c : Γ(N, U₀ ⊓ U₁)} {c' : Γ(N, V₀ ⊓ V₁)}
    (hc : ∀ (W : X.Opens) (hW : W ≤ U₀ ⊓ U₁) (t : Γ(M, W)),
      s₀.1 ⟨W, hW.trans inf_le_left⟩ t - s₁.1 ⟨W, hW.trans inf_le_right⟩ t =
        ι.app W (tmul t (sectionRes N hW c)))
    (hc' : ∀ (W : X.Opens) (hW : W ≤ V₀ ⊓ V₁) (t : Γ(M, W)),
      s₀'.1 ⟨W, hW.trans inf_le_left⟩ t - s₁'.1 ⟨W, hW.trans inf_le_right⟩ t =
        ι.app W (tmul t (sectionRes N hW c'))) : HaveSameClass c c' := by
  have : Mono ι := hS.mono_f
  have key {A B D S : X.Opens} (a : S ≤ A) (b : S ≤ B) (d : S ≤ D) {p : Γ(N, A)} {q : Γ(N, B)}
      {n : Γ(N, D)} (h : ∀ (W : X.Opens) (hW : W ≤ S) (t : Γ(M, W)),
        ι.app W (tmul t (sectionRes N (hW.trans a) p)) -
          ι.app W (tmul t (sectionRes N (hW.trans b) q)) =
            ι.app W (tmul t (sectionRes N (hW.trans d) n))) :
      sectionRes N a p - sectionRes N b q = sectionRes N d n :=
    eq_of_forall_tmul hM fun W hW t ↦ app_injective_of_mono ι W (by
      rw [map_sub, tmul_sub_right, map_sub, sectionRes_sectionRes, sectionRes_sectionRes,
        sectionRes_sectionRes]
      exact h W hW t)
  obtain ⟨p₀, hp₀⟩ := exists_sub_eq_tmul_inf hM hN hS h₀' h₀
  obtain ⟨p₁, hp₁⟩ := exists_sub_eq_tmul_inf hM hN hS h₀' h₁
  obtain ⟨q₀, hq₀⟩ := exists_sub_eq_tmul_inf hM hN hS h₁' h₀
  obtain ⟨q₁, hq₁⟩ := exists_sub_eq_tmul_inf hM hN hS h₁' h₁
  refine ⟨p₀, p₁, q₀, q₁, key _ _ _ fun W hW t ↦ ?_, key _ _ _ fun W hW t ↦ ?_,
    key _ _ _ fun W hW t ↦ ?_, key _ _ _ fun W hW t ↦ ?_⟩
  · rw [← hp₁, ← hp₀, ← hc]
    exact sub_sub_sub_cancel_left _ _ _
  · rw [← hq₁, ← hq₀, ← hc]
    exact sub_sub_sub_cancel_left _ _ _
  · rw [← hp₀, ← hq₀, ← hc']
    exact sub_sub_sub_cancel_right _ _ _
  · rw [← hp₁, ← hq₁, ← hc']
    exact sub_sub_sub_cancel_right _ _ _

end ComplementaryLemmas.CurveExtensions

end
