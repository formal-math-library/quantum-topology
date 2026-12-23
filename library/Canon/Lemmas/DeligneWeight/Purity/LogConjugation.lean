/-
Conjugation of logarithmic forms is conjugation of their residues.
-/
import Canon.Lemmas.DeligneWeight.Purity.ClosedConjugation
import Canon.Lemmas.DeligneWeight.Purity.ConjugateForms
import Canon.Lemmas.DeligneWeight.Purity.ResiduePairs

/-!
# Conjugation of the residues of logarithmic forms

On the cohomology of a graded piece of the logarithmic forms, the complex conjugation of smooth
forms is that of the residues, up to a sign.

## Main results

* `FurtherNotions.DeligneWeight.isConjugation_logResidues`
-/

open Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M]
  {D : Set M} {m : ℕ} {x : M} [IsManifold (𝓡 (2 * d)) ∞ M]

/-- Near a set where a closed form is `β` up to an exact form, `β` is closed. -/
theorem openForms.deriv_mem_vanishing_of_sub {U : Opens M} {V : Set M}
    {α β u : openForms (𝓡 (2 * d)) U} (hα : deriv U α ∈ vanishing (𝓡 (2 * d)) U V)
    (h : α - (β + deriv U u) ∈ vanishing (𝓡 (2 * d)) U V) :
    deriv U β ∈ vanishing (𝓡 (2 * d)) U V := by
  have h1 := sub_mem hα (deriv_mem_vanishing h)
  rwa [map_sub, map_add, deriv_deriv, add_zero, sub_sub_cancel] at h1

variable {hD : IsNormalCrossings d D}

/-- A form of degree `m` is logarithmic if its part of degree `m` is. -/
theorem mem_logForms_of_ofDegree {V : Set M} {α : openForms (𝓡 (2 * d)) hD.compl} {j : ℤ}
    (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl m)
    (h : ∀ y ∈ V, IsLogFormAt D j (α.1 m) y) : α ∈ (logForms hD).P V m j :=
  ⟨hα, fun y hy k => by
    by_cases hk : k = m
    · exact hk ▸ h y hy
    · rw [hα k (by exact_mod_cast hk)]
      exact zero_mem (logFormsOver hD V j) y hy k⟩

/-- The residue of the form that in a crossing chart has the conjugate coefficients. -/
theorem conj_mem_residuePairs {e : OpenPartialHomeomorph M (Fin d → ℂ)} {T : Finset (Fin d)}
    (he : IsCrossingChart D e T) {f : (Fin d → ℂ) [⋀^Fin m]→L[ℂ] ℂ} {V : Set M}
    {c c' : openForms (𝓡 (2 * d)) hD.compl} {a : (multipleForms d D m).A}
    (hc' : c' ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl m)
    (hV : ∀ y ∈ V, y ∈ e.source ∧ (∀ᶠ z in 𝓝 y, z ∉ D → c.1 m z = ofChart e (constLogForm T f) z) ∧
      ∀ᶠ z in 𝓝 y, z ∉ D → c'.1 m z = ofChart e (constLogForm T (conjCoefficients f)) z)
    (h : (c, a) ∈ (residuePairs hD m).P V m m) :
    ((-1 : ℂ) ^ m • c', (formsOver.conjHom _ _ _ _).f a) ∈ (residuePairs hD m).P V m m := by
  have h1 := Submodule.smul_mem _ ((-1 : ℂ) ^ m) hc'
  have h2 := (formsOver.conjHom _ _ _ _).f_mem h.1.2
  refine ⟨⟨?_, h2⟩, fun p hp k => ?_⟩
  · rw [min_self]
    exact mem_logForms_of_ofDegree h1 fun y hy =>
      (he.isLogFormAt_constLogForm (hV y hy).1 (hV y hy).2.2).smul _
  · cases k with
    | zero =>
      exact (IsResidue.conj_constLogForm he (hV _ hp).1 (hV _ hp).2.1 (hV _ hp).2.2
        (h.2 p hp 0)).smul ((-1) ^ m)
    | succ k =>
      have h3 : ((-1 : ℂ) ^ m • c').1 (m + (k + 1)) = 0 := h1 _ (by push_cast; omega)
      have h4 : ((formsOver.conjHom _ _ _ _).f a).1.1 (k + 1) = 0 := h2.1 _ (by push_cast; omega)
      rw [h3, h4]
      exact .of_isLogFormAt (zero_mem (logFormsOver hD univ (m - 1)) p.point trivial (m + (k + 1)))

variable [T2Space M] [CompactSpace M]

/-- A logarithmic form with a residue over `V` that is closed there. -/
theorem mem_rel_logResidues {V : Set M} {z : (residuePairs hD m).A}
    (hz : z ∈ (residuePairs hD m).P V m m)
    (h : openForms.deriv hD.compl z.1 ∈
      (openForms.localComplex (𝓡 (2 * d)) hD.compl).P V (m + 1) (-1)) :
    z ∈ (logResidues hD m).relation.rel V :=
  have h1 : z.1 ∈ (openForms.localComplex (𝓡 (2 * d)) hD.compl).P V m 0 :=
    LocalComplex.mem_ofVanishing.2 ⟨hz.1.1.1, fun h => absurd h (lt_irrefl 0)⟩
  ⟨z, ⟨hz, h1, h⟩, rfl⟩

variable (hD)

/-- **The conjugates of closed logarithmic forms have the conjugate residues**, up to a sign. -/
theorem isConjugation_logResidues :
    (logResidues hD m).IsConjugation openForms.conjHom (formsOver.conjHom _ _ _ _) := by
  refine .of_exists ((logForms.isLocalQuasiIso_toForms hD).truncate m) fun x N hN w hw hdw => ?_
  obtain ⟨e, T, he, hx⟩ := hD x
  have hw := (LocalComplex.mem_ofVanishing.1 hw).1
  have hdw := (openForms.mem_weight_germComplex_iff.1 ⟨N, hN, hdw⟩).2
  obtain ⟨f, hf, c, hc, hcf, u, hu, h1⟩ := he.exists_constLogForm hx hw hdw
  obtain ⟨c', hc', hcf', u', hu', h2⟩ := he.exists_conj_constLogForm hx hf hc hcf
  have hmc' := Submodule.smul_mem _ ((-1 : ℂ) ^ m) hc'
  have hdu := openForms.deriv_mem_ofDegree hu
  have hdu' := openForms.deriv_mem_ofDegree hu'
  rw [sub_add_cancel] at hdu hdu'
  -- the logarithmic forms are closed
  have h3 := openForms.deriv_mem_vanishing_of_sub hdw h1
  have h4 := openForms.deriv_mem_vanishing_of_sub
    ((openForms.deriv_conj c).symm ▸ openForms.conj_mem_vanishing h3) h2
  obtain ⟨N₁, hN₁, h1⟩ :=
    openForms.mem_weight_germComplex_iff.2 ⟨sub_mem hw (add_mem hc hdu), h1⟩
  obtain ⟨N₂, hN₂, h2⟩ := openForms.mem_weight_germComplex_iff.2
    ⟨sub_mem (openForms.conj_mem_ofDegree hc) (add_mem hmc' hdu'), h2⟩
  obtain ⟨N₃, hN₃, h3⟩ :=
    openForms.mem_weight_germComplex_iff.2 ⟨openForms.deriv_mem_ofDegree hc, h3⟩
  obtain ⟨N₄, hN₄, h4⟩ :=
    openForms.mem_weight_germComplex_iff.2 ⟨openForms.deriv_mem_ofDegree hmc', h4⟩
  -- they have residues
  have h5 : {y | y ∈ e.source ∧ (∀ᶠ z in 𝓝 y, z ∉ D → c.1 m z = ofChart e (constLogForm T f) z) ∧
      ∀ᶠ z in 𝓝 y, z ∉ D → c'.1 m z = ofChart e (constLogForm T (conjCoefficients f)) z} ∈ 𝓝 x :=
    Filter.inter_mem (e.open_source.mem_nhds hx)
      (Filter.inter_mem hcf.eventually_nhds hcf'.eventually_nhds)
  obtain ⟨N₅, hN₅, ⟨c₁, a⟩, ha, hac⟩ := (logResidues hD m).exists_form_eq h5 (w := c)
    (mem_logForms_of_ofDegree hc fun y hy => he.isLogFormAt_constLogForm hy.1 hy.2.1)
  obtain rfl : c₁ = c := hac
  refine ⟨(c₁, a), LocalComplex.ResidueRelation.mem_near (Filter.inter_mem hN₃ hN₅)
      (mem_rel_logResidues ((residuePairs hD m).anti inter_subset_right ha)
        (LocalComplex.anti _ inter_subset_left h3)),
    ⟨_, Filter.inter_mem (Filter.inter_mem hN₂ hN₄) (Filter.inter_mem h5 hN₅),
      ((-1 : ℂ) ^ m • c', (formsOver.conjHom _ _ _ _).f a),
      mem_rel_logResidues (conj_mem_residuePairs he hc' (fun y hy => hy.2.1)
        ((residuePairs hD m).anti (fun y hy => hy.2.2) ha))
          (LocalComplex.anti _ (fun y hy => hy.1.2) h4),
      u', LocalComplex.mem_ofVanishing.2 ⟨hu', by simp⟩, ?_, ?_⟩,
    N₁, hN₁, u, LocalComplex.mem_ofVanishing.2 ⟨hu, by simp⟩, ?_⟩
  · rw [sub_sub]
    exact LocalComplex.anti _ (fun y hy => hy.1.1) h2
  · rw [sub_self]
    exact zero_mem _
  · rw [sub_sub]
    exact h1

end FurtherNotions.DeligneWeight
