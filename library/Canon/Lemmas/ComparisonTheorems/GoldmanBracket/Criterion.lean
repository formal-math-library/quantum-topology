/-
When a Poisson structure on the ring of characters of a surface is Goldman's.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Biderivation

/-!
# A criterion for Goldman's Poisson structure

Let a dense set of representations of the fundamental group of a surface be given, and at each of
them a map of two invariant functions that is a derivation in both and has Goldman's sum over the
crossings as its values on trace functions.  A Poisson structure on the invariant ring satisfies
the crossing formula exactly when it takes the values of these maps.

## Main results

* `ComparisonTheorems.GoldmanBracket.isGoldmanBracket_iff_of_dense`: the criterion.
-/

open CharacterVariety FundamentalGroup Goldman
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]

/-- Any two elements of the fundamental group of a connected surface are represented by curves in
general position. -/
theorem exists_meetsInGeneralPosition [T2Space F] [PathConnectedSpace F]
    (o : Manifold.Orientation J F) {x : F} (γα γβ : FundamentalGroup F x) :
    ∃ α β : C^∞⟮𝓡 1, Circle; J, F⟯, MeetsInGeneralPosition α β ∧
      RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ ∧
      RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ := by
  have hloop : ∀ a : FundamentalGroup F x, ∃ c : C(Circle, F), RepresentsLoop a c := by
    intro a
    induction a using Quotient.inductionOn with | h p =>
    exact ⟨circleMapOfLoop p, representsLoop_fromPath p _ (circleMapOfLoop_exp p)⟩
  obtain ⟨ca, hca⟩ := hloop γα
  obtain ⟨cb, hcb⟩ := hloop γβ
  obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass o ![FreeLoopClass.mk ca, FreeLoopClass.mk cb]
  exact ⟨c 0, c 1, hc.meetsInGeneralPosition, hca.of_homotopic (Quotient.exact (hcls 0)).symm,
    hcb.of_homotopic (Quotient.exact (hcls 1)).symm⟩

/-- **The criterion.**  Let `I` be a set of representations at which no invariant function vanishes
but zero, and let `D ρ`, for `ρ` in `I`, be a map of two invariant functions that is a derivation
at `ρ` in both and has Goldman's sum over the crossings as values on trace functions.  A Poisson
structure satisfies the crossing formula exactly when it takes the values `D ρ` at all `ρ` in
`I`. -/
theorem isGoldmanBracket_iff_of_dense [T2Space F] [PathConnectedSpace F]
    (o : Manifold.Orientation J F) {x : F} {c : ℂ}
    {I : Set (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    (hI : ∀ f ∈ invariantRing (FundamentalGroup F x), (∀ ρ ∈ I, f ρ = 0) → f = 0)
    {D : (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) →
      invariantRing (FundamentalGroup F x) →ₗ[ℂ] invariantRing (FundamentalGroup F x) →ₗ[ℂ] ℂ}
    (hl : ∀ ρ ∈ I, ∀ a b d, D ρ (a * b) d = a.1 ρ * D ρ b d + b.1 ρ * D ρ a d)
    (hr : ∀ ρ ∈ I, ∀ a b d, D ρ a (b * d) = b.1 ρ * D ρ a d + d.1 ρ * D ρ a b)
    (hD : ∀ ρ ∈ I, ∀ α β : C^∞⟮𝓡 1, Circle; J, F⟯, MeetsInGeneralPosition α β →
      ∀ γα γβ : FundamentalGroup F x, RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
        RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ →
        ∀ g : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup F x,
          (∀ st, RepresentsLoop (g st) (productLoop α β st.1.1 st.1.2 st.2)) →
          D ρ (invariantTrace γα) (invariantTrace γβ) =
            c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
              ((ρ (g st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γβ).1.trace)))
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x))) :
    IsGoldmanBracket o x c P ↔ ∀ ρ ∈ I, ∀ a b, (P.bracket a b).1 ρ = D ρ a b := by
  let ev : (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) →
      invariantRing (FundamentalGroup F x) →ₗ[ℂ] ℂ := fun ρ =>
    { toFun := fun f => f.1 ρ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  constructor
  · intro hP ρ hρ a b
    have hskew : ∀ a b, P.bracket a b = -P.bracket b a := fun a b => by
      have := P.bracket_self (a + b)
      simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at this
      linear_combination this
    have hr' : ∀ a b d, (P.bracket.compr₂ (ev ρ)) a (b * d) =
        b.1 ρ * (P.bracket.compr₂ (ev ρ)) a d + d.1 ρ * (P.bracket.compr₂ (ev ρ)) a b :=
      fun a b d => by
        show (P.bracket a (b * d)).1 ρ = b.1 ρ * (P.bracket a d).1 ρ + d.1 ρ * (P.bracket a b).1 ρ
        rw [P.leibniz, add_comm, mul_comm (P.bracket a b)]
        rfl
    refine LinearMap.congr_fun₂ (biderivation_ext (ρ := ρ) (D := P.bracket.compr₂ (ev ρ))
      (fun a b d => ?_) hr' (hl ρ hρ) (hr ρ hρ) fun γα γβ => ?_) a b
    · have h := hr' d a b
      simp only [LinearMap.compr₂_apply] at h ⊢
      rw [hskew (a * b), hskew b, hskew a, map_neg, map_neg, map_neg, h]
      ring
    · obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_meetsInGeneralPosition o γα γβ
      choose g hg using fun st : {st : Circle × Circle // α st.1 = β st.2} =>
        exists_representsLoop x (productLoop α β st.1.1 st.1.2 st.2)
      exact (hP α β hαβ γα γβ hα hβ g hg _ _ (fun _ => rfl) (fun _ => rfl) ρ).trans
        (hD ρ hρ α β hαβ γα γβ hα hβ g hg).symm
  · intro h α β hαβ γα γβ hα hβ g hg a b ha hb
    have : Finite {st : Circle × Circle // α st.1 = β st.2} := hαβ.2.2.1.to_subtype
    have := Fintype.ofFinite {st : Circle × Circle // α st.1 = β st.2}
    let Q : invariantRing (FundamentalGroup F x) :=
      c⁻¹ • ∑ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) •
        (invariantTrace (g st) - (1 / 2 : ℂ) • (invariantTrace γα * invariantTrace γβ))
    have hQ : ∀ ρ, Q.1 ρ = c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
        ((ρ (g st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γβ).1.trace)) := fun ρ => by
      rw [finsum_eq_sum_of_fintype]
      show ev ρ Q = _
      simp only [Q, map_smul, map_sum, map_sub, smul_eq_mul]
      rfl
    have h0 : (P.bracket a b - Q).1 = 0 := hI _ (P.bracket a b - Q).2 fun ρ hρ => by
      show (P.bracket a b).1 ρ - Q.1 ρ = 0
      rw [h ρ hρ, eq_invariantTrace ha, eq_invariantTrace hb, hQ,
        hD ρ hρ α β hαβ γα γβ hα hβ g hg, sub_self]
    intro ρ
    exact (sub_eq_zero.1 (congrFun h0 ρ)).trans (hQ ρ)

end ComparisonTheorems.GoldmanBracket

end
