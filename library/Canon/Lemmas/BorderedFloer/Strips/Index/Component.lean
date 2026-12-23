/-
Constant linear changes of the values of sections of the strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.BranchPull

/-!
# Constant changes of values

A linear map of the values that takes real vectors to real vectors acts on the sections of class
`W^{1,p}` with real values on the edges, and on `L^p`.  With the map onto the first coordinate and
the map into it, rectangular fields become square ones.

## Main definitions and results

* `BorderedFloer.Strips.Index.pad`, `BorderedFloer.Strips.Index.head`: into and onto the first
  coordinate.
* `BorderedFloer.Strips.Index.exists_postComp`: the action on sections.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Index

/-- Into the first coordinate. -/
def pad (g : ℕ) : (Fin 1 → ℂ) →L[ℝ] (Fin g → ℂ) :=
  ContinuousLinearMap.pi fun j => if (j : ℕ) = 0 then ContinuousLinearMap.proj 0 else 0

/-- Onto the first coordinate. -/
def head {g : ℕ} (hg : 0 < g) : (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj ⟨0, hg⟩

/-- Onto after into is the identity. -/
@[simp]
theorem head_pad {g : ℕ} (hg : 0 < g) (z : Fin 1 → ℂ) : head hg (pad g z) = z := by
  funext j
  simp [head, pad, Subsingleton.elim j 0]

/-- Both keep real vectors real. -/
theorem pad_mem_realSubspace {g : ℕ} {z : Fin 1 → ℂ} (hz : z ∈ CR.realSubspace 1) :
    pad g z ∈ CR.realSubspace g := fun j => by
  by_cases hj : (j : ℕ) = 0
  · simpa [pad, hj] using hz 0
  · simp [pad, hj]

/-- Both keep real vectors real. -/
theorem head_mem_realSubspace {g : ℕ} (hg : 0 < g) {z : Fin g → ℂ} (hz : z ∈ CR.realSubspace g) :
    head hg z ∈ CR.realSubspace 1 := fun _ => by simpa [head] using hz ⟨0, hg⟩

/-- **Constant changes of values.**  A real linear map of the values keeping real vectors real
gives bounded maps of sections, with its action on representatives and jets. -/
theorem exists_postComp {d e : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (L : (Fin d → ℂ) →L[ℝ] (Fin e → ℂ))
    (hL : ∀ z ∈ CR.realSubspace d, L z ∈ CR.realSubspace e) :
    ∃ P : TR.StripSections d p →L[ℝ] TR.StripSections e p,
      (∀ ξ, ∀ x ∈ strip, CR.rep (P ξ) x = L (CR.rep ξ x)) ∧
      ∀ ξ, CR.jet (P ξ) =ᵐ[volume.restrict strip] fun x =>
        (L (CR.jet ξ x).1, L (CR.jet ξ x).2.1, L (CR.jet ξ x).2.2) := by
  let J : TR.Jet d →L[ℝ] TR.Jet e := L.prodMap (L.prodMap L)
  set T : TR.StripSections d p →L[ℝ] Lp (TR.Jet e) p (volume.restrict strip) :=
    (J.compLpL p (volume.restrict strip)).comp
      (stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p).subtypeL
  have hT : ∀ ξ, T ξ =ᵐ[volume.restrict strip] fun x =>
      (L (CR.jet ξ x).1, L (CR.jet ξ x).2.1, L (CR.jet ξ x).2.2) := fun ξ =>
    J.coeFn_compLpL (CR.jet ξ)
  set S : Submodule ℝ (Lp (TR.Jet e) p (volume.restrict strip)) :=
    stripBoundarySpace (fun _ => CR.realSubspace e) (fun _ => CR.realSubspace e) p
  have hclosed : IsClosed (S : Set (Lp (TR.Jet e) p (volume.restrict strip))) :=
    FloerAnalysis.isClosed_stripBoundarySpace hp hp'
      (fun _ => Submodule.closed_of_finiteDimensional _)
      fun _ => Submodule.closed_of_finiteDimensional _
  have hmem : ∀ ξ, T ξ ∈ S := fun ξ => by
    obtain ⟨a, ha, hlim⟩ := CR.exists_jets_tendsto hp' ξ
    choose s hs using fun n => exists_section_of_compactSupport
      ((ha n).1.of_le (by simp)) (ha n).2.1
      (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)
      fun t => ⟨fun k => ((ha n).2.2 t k).1, fun k => ((ha n).2.2 t k).2⟩
    have hs' : Tendsto s atTop (𝓝 ξ) := by
      rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact hlim.congr fun n => eLpNorm_congr_ae ((hs n).symm.sub (EventuallyEq.refl _ _))
    refine hclosed.mem_of_tendsto ((T.continuous.tendsto ξ).comp hs') (.of_forall fun n => ?_)
    obtain ⟨t, ht⟩ := exists_section_of_compactSupport (p := p)
      (F₀ := fun _ => CR.realSubspace e) (F₁ := fun _ => CR.realSubspace e)
      (L.contDiff.comp ((ha n).1.of_le (m := 1) (by simp))) ((ha n).2.1.comp_left (map_zero L))
      fun t => ⟨hL _ fun k => ((ha n).2.2 t k).1, hL _ fun k => ((ha n).2.2 t k).2⟩
    show T (s n) ∈ S
    rw [show T (s n) = CR.jet t from Lp.ext ((hT (s n)).trans ?_)]
    · exact t.2
    · filter_upwards [hs n, ht] with x hx hx'
      have hd : ∀ v, fderiv ℝ (L ∘ a n) x v = L (fderiv ℝ (a n) x v) := fun v => by
        rw [(L.hasFDerivAt.comp x (((ha n).1.differentiable (by simp) x).hasFDerivAt)).fderiv]
        rfl
      simp only [hd] at hx'
      refine Eq.trans ?_ hx'.symm
      rw [hx]
      rfl
  let P : TR.StripSections d p →L[ℝ] TR.StripSections e p := T.codRestrict S hmem
  refine ⟨P, fun ξ x hx => ?_, fun ξ => hT ξ⟩
  refine CR.rep_eqOn (u := fun x => L (CR.rep ξ x)) (P ξ)
    (L.continuous.comp_continuousOn (CR.continuousOn_rep ξ)) ?_ hx
  filter_upwards [hT ξ, CR.rep_ae_eq ξ] with y hy hy'
  exact (congrArg Prod.fst hy).trans (congrArg L hy')

end BorderedFloer.Strips.Index
