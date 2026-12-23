/-
The differential of sutured Floer homology as a sum over domains.
-/
import Canon.Lemmas.FloerApplications.Sutured.IsolatedGenerator
import Canon.Lemmas.FloerTheory.SuturedTests.OuterMultiplicity
import Canon.Lemmas.FurtherNotions.SuturedPaths.FiniteCounts

/-!
# The differential of sutured Floer homology as a sum over domains

Juhász sums over the domains that connect two generators, where the differential of the library sums
over the homotopy classes of discs.  Classes with the same domain have the same Maslov index, so a
domain has an index, and at generic paths of an admissible diagram both sums are equal: the discs
with a given domain are those of the classes with this domain.

## Main results

* `Sutured.BalancedDiagram.IsClassDomain.index_unique`: the index of a domain.
* `Sutured.SurfaceFloerData.holdsForGenericPath_signedCount_eq_domainCount`: the two sums.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

open Classical in
/-- A sum of finitely many non-zero terms may be taken over the fibres of a map. -/
theorem finsum_ite_eq_finsum_fiber {α β : Type*} (c : α → ℤ) (g : α → β) (P : β → Prop)
    (hc : (Function.support fun a => if P (g a) then c a else 0).Finite) :
    ∑ᶠ a, (if P (g a) then c a else 0) = ∑ᶠ b ∈ {b | P b}, ∑ᶠ a ∈ {a | g a = b}, c a := by
  let F : β × α → ℤ := fun x => if g x.2 = x.1 ∧ P x.1 then c x.2 else 0
  have hF : (Function.support F).Finite := by
    refine (hc.image fun a => (g a, a)).subset fun x hx => ⟨x.2, ?_, ?_⟩
    · have h : g x.2 = x.1 ∧ P x.1 := by
        by_contra h
        exact hx (if_neg h)
      have hx' : F x = c x.2 := if_pos h
      rw [Function.mem_support, if_pos (h.1 ▸ h.2), ← hx']
      exact hx
    · have h : g x.2 = x.1 ∧ P x.1 := by
        by_contra h
        exact hx (if_neg h)
      exact Prod.ext h.1 rfl
  have h₁ : ∑ᶠ x, F x = ∑ᶠ (b) (a), F (b, a) := finsum_curry F hF
  have h₂ : ∑ᶠ x, F x = ∑ᶠ (a) (b), F (b, a) := by
    rw [← finsum_comp_equiv (Equiv.prodComm α β)]
    exact finsum_curry (F ∘ Equiv.prodComm α β) (hF.preimage (Equiv.injective _).injOn)
  have h₃ : ∀ a, ∑ᶠ b, F (b, a) = if P (g a) then c a else 0 := fun a => by
    rw [finsum_eq_single _ (g a) fun b hb => if_neg fun h => hb h.1.symm]
    exact if_congr (and_iff_right rfl) rfl rfl
  have h₄ : ∀ b, ∑ᶠ a, F (b, a) = ∑ᶠ _ : b ∈ {b | P b}, ∑ᶠ a ∈ {a | g a = b}, c a := fun b => by
    rw [finsum_eq_if]
    by_cases hb : P b
    · refine Eq.trans (finsum_congr fun a => ?_) (if_pos hb).symm
      rw [finsum_eq_if]
      exact if_congr (and_iff_left hb) rfl rfl
    · exact (finsum_eq_zero_of_forall_eq_zero fun a => if_neg fun h => hb h.2).trans
        (if_neg hb).symm
  rw [finsum_congr fun a => (h₃ a).symm, ← h₂, h₁]
  exact finsum_congr h₄

/-- **Classes with the same domain have the same Maslov index.** -/
theorem BalancedDiagram.IsClassDomain.index_unique {x y : D.Generator} {f : D.Surface → ℤ}
    {μ ν : ℤ} (h : D.IsClassDomain x y f μ) (h' : D.IsClassDomain x y f ν) : μ = ν := by
  have := FarFloer.Sutured.index_eq_zero_of_domain_eq_zero (h.trans h'.symm) fun p _ => by
    rw [Pi.add_apply, Pi.neg_apply, add_neg_cancel]
  omega

namespace SurfaceFloerData

variable {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The coefficient of `y` in the differential of `x` as the source writes it: the sum, over the
domains `f` of index one that connect `x` to `y`, of the signed number of discs with domain `f`.
A domain is given by its multiplicities off the curves. -/
def domainCount (or : T.Orientations) (J : T.Path) (x y : D.Generator) : ℤ :=
  ∑ᶠ f ∈ {f : offCurves (range ∘ D.lower) (range ∘ D.upper) → ℤ |
      ∃ F, D.IsClassDomain x y F 1 ∧ ∀ p, f p = F p},
    ∑ᶠ φ ∈ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        ∃ F, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F ∧ ∀ p, f p = F p},
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, or.diskSign J.1 φ O

/-- **The differential is the sum over domains.** -/
theorem holdsForGenericPath_signedCount_eq_domainCount (hD : D.IsAdmissible)
    (or : T.Orientations) : T.HoldsForGenericPath fun J => ∀ x y : D.Generator,
      or.signedCount J.1 x y (D.IsCounted x y) = domainCount or J x y := by
  refine (FurtherNotions.SuturedPaths.holdsForGenericPath_finite_and_diskSign hD or).mono
    fun J hJ x y => ?_
  have hfin := (hJ x y).1
  -- the domain of a class, off the curves
  choose F hF using fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1 => exists_isDomain φ
  let g (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (p : offCurves (range ∘ D.lower) (range ∘ D.upper)) : ℤ := F φ p
  have hg : ∀ φ (f : offCurves (range ∘ D.lower) (range ∘ D.upper) → ℤ),
      (∃ G, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ G ∧ ∀ p, f p = G p) ↔ g φ = f :=
    fun φ f => ⟨fun ⟨G, hG, h⟩ => funext fun p => ((hF φ).eqOn hG p.2).trans (h p).symm,
      fun h => ⟨F φ, hF φ, congrFun h.symm⟩⟩
  have hP : ∀ φ, D.IsCounted x y φ ↔ ∃ G, D.IsClassDomain x y G 1 ∧ ∀ p, g φ p = G p := fun φ =>
    ⟨fun h => by
      obtain ⟨G, hG, h1⟩ := h.exists_isClassDomain
      exact ⟨G, h1, fun p => (hF φ).eqOn hG p.2⟩, fun ⟨G, hG, h⟩ => by
      obtain ⟨μ, hμ, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
        D.isCurveFamily_lower D.isCurveFamily_upper D.transverse φ
      obtain ⟨-, -, -, h0⟩ := id hG
      have hφ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ G := fun p hp n => by
        rw [← h ⟨p, hp⟩]
        exact hF φ p hp n
      obtain rfl := hG.index_unique ⟨φ, hφ, hμ, h0⟩
      exact (FarFloer.Sutured.isCounted_iff φ).2 fun ν => ⟨huniq ν, fun e => e ▸ hμ⟩⟩
  have hset : ∀ f : offCurves (range ∘ D.lower) (range ∘ D.upper) → ℤ,
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        ∃ G, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ G ∧ ∀ p, f p = G p} =
      {φ | g φ = f} := fun f => Set.ext fun φ => hg φ f
  classical
  simp only [domainCount, hset]
  rw [← finsum_ite_eq_finsum_fiber]
  · exact finsum_congr fun φ => if_congr (hP φ) rfl rfl
  · refine (Set.finite_range fun s : Σ φ : {φ // D.IsCounted x y φ},
      unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ.1 => s.1.1).subset fun φ hφ => ?_
    by_contra h
    refine hφ ?_
    by_cases hc : ∃ G, D.IsClassDomain x y G 1 ∧ ∀ p, g φ p = G p
    · exact (if_pos hc).trans (finsum_mem_eq_zero_of_forall_eq_zero fun O hO =>
        (h ⟨⟨⟨φ, (hP φ).2 hc⟩, O, hO⟩, rfl⟩).elim)
    · exact if_neg hc

end SurfaceFloerData

end Sutured

end
