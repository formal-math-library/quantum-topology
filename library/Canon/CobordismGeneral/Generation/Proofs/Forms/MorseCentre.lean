import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Generation.Proofs.Steps.CentreSection
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The centre of a family with a Morse form

In the coordinates of a Morse form of a whole family the points which do not submerse onto the
last time are the zeros of the derivative of a function with nondegenerate second derivatives, one
at most in each member, and they persist to the members nearby.  So a family with one centre has
exactly one in each member, continuously in the parameter.

## Main results

* `CobordismGeneral.Generation.isCentre_inclLinear_iff`: centres in coordinates.
* `CobordismGeneral.Generation.IsMorseForm.eq_of_isCentre`, `eventually_exists_isCentre`,
  `exists_centre`.
* `CobordismGeneral.Generation.exists_centre_morseFormPart`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n k m N : ℕ} {D : FieldType (n + 1)} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure D) m k₀ a}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}

/-- In the coordinates of a patch of the whole family in which the last time is a function the
centres are the zeros of its derivative. -/
theorem isCentre_inclLinear_iff (h : IsPatchOf σ.family.total univ dom φ)
    (hF : IsSmoothAlongFibres F univ) (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    IsCentre σ (inclLinear (n + 1) N (φ q)) q.2 ↔ fibreDeriv F q = 0 := by
  have hp : (inclLinear (n + 1) N (φ q), q.2) = inclPoint N (φ q, q.2) :=
    (inclPoint_eq (φ q, q.2)).symm
  rw [IsCentre, hp, h.not_surjects_last_iff hq (fun x hx ↦ ht (x, q.2) hx) (hF.hasFDerivAt trivial)]
  exact and_iff_right (h.mem_inter hq).2

/-- A family with a Morse form has at most one centre in each member. -/
theorem IsMorseForm.eq_of_isCentre (hk : k ≤ n + 1) (hform : IsMorseForm k σ.family.total univ)
    {e e' : Ambient (n + 1)} {s : Canon.TopologicalSimplex a.len} (he : IsCentre σ e s)
    (he' : IsCentre σ e' s) : e = e' := by
  obtain ⟨N, dom, φ, F, h, hF, hB, ht⟩ := hform
  have key : ∀ {e}, IsCentre σ e s →
      ∃ x, (x, s) ∈ dom ∧ e = inclLinear (n + 1) N (φ (x, s)) ∧ fibreDeriv F (x, s) = 0 := by
    intro e he
    obtain ⟨⟨x, t⟩, hq, hqe⟩ := h.image_eq.superset
      (show ((e, s) : Point (n + 1) a.len) ∈ univ ∩ σ.family.total from ⟨trivial, he.1⟩)
    simp only [inclPoint_eq, Prod.mk.injEq] at hqe
    obtain ⟨he₁, rfl⟩ := hqe
    exact ⟨x, hq, he₁.symm,
      (isCentre_inclLinear_iff h hF (fun q hq ↦ (ht q hq).1) hq).1 (he₁.symm ▸ he)⟩
  obtain ⟨x, -, rfl, hx⟩ := key he
  obtain ⟨y, -, rfl, hy⟩ := key he'
  have hs : IsCoordSaddle (fun e ↦ F (e, s)) k := isCoordSaddle_of_morseForms
    (contDiff_iff_contDiffAt.2 fun e ↦ (hF.1 (e, s) trivial).of_le (WithTop.coe_le_coe.2 le_top))
    fun e ↦ hB (e, s)
  rw [hs.eq_of_critical hk (c := y) (x := x) hy hx]

/-- Next to a member with a centre the members have centres. -/
theorem IsMorseForm.eventually_exists_isCentre (hform : IsMorseForm k σ.family.total univ)
    {e : Ambient (n + 1)} {s : Canon.TopologicalSimplex a.len} (he : IsCentre σ e s) :
    ∀ᶠ s' in 𝓝 s, ∃ e', IsCentre σ e' s' := by
  obtain ⟨N, dom, φ, F, h, hF, hB, ht⟩ := hform
  obtain ⟨⟨x, t⟩, hq, hqe⟩ := h.image_eq.superset
    (show ((e, s) : Point (n + 1) a.len) ∈ univ ∩ σ.family.total from ⟨trivial, he.1⟩)
  simp only [inclPoint_eq, Prod.mk.injEq] at hqe
  obtain ⟨rfl, rfl⟩ := hqe
  have hcrit := (isCentre_inclLinear_iff h hF (fun q hq ↦ (ht q hq).1) hq).1 he
  have hinj : Injective (fibreDeriv (fibreDeriv F) (x, t)) :=
    injective_of_mem_morseForms (hB (x, t))
      (ContDiffAt.isSymmSndFDerivAt (hF.1 (x, t) trivial)
        (by simpa using (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)))
  let A : Coord (n + 1) ≃L[ℝ] (Coord (n + 1) →L[ℝ] ℝ) :=
    (LinearMap.linearEquivOfInjective (fibreDeriv (fibreDeriv F) (x, t)).toLinearMap hinj (by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coord (n + 1)) (F' := ℝ)).finrank_eq,
        Module.finrank_linearMap, Module.finrank_self, mul_one])).toContinuousLinearEquiv
  obtain ⟨G, hqG, hGdom, hG, -⟩ :=
    ((hF.fibreDeriv isOpen_univ).mono (subset_univ dom)).exists_openPartialHomeomorph h.isOpen hq A
      (ContinuousLinearMap.ext fun v ↦ rfl)
  have h₀ : ((0 : Coord (n + 1) →L[ℝ] ℝ), t) ∈ G.target := by
    have := G.map_source hqG
    rwa [hG _ hqG, hcrit] at this
  filter_upwards [(G.open_target.preimage (Continuous.prodMk_right _)).mem_nhds h₀] with s' hs'
  have hz := G.map_target hs'
  have he' := (hG _ hz).symm.trans (G.right_inv hs')
  obtain ⟨hz₁, hz₂⟩ := Prod.ext_iff.1 he'
  exact ⟨_, hz₂ ▸ (isCentre_inclLinear_iff h hF (fun q hq ↦ (ht q hq).1) (hGdom hz)).2 hz₁⟩

/-- **A family with a Morse form and one centre has one in each member, continuously.** -/
theorem IsMorseForm.exists_centre (hk : k ≤ n + 1) (hform : IsMorseForm k σ.family.total univ)
    {e : Ambient (n + 1)} {s : Canon.TopologicalSimplex a.len} (he : IsCentre σ e s) :
    ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1), Continuous c ∧
      ∀ q : Point (n + 1) a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2 :=
  exists_centre_section (fun _ _ _ h₁ h₂ ↦ hform.eq_of_isCentre hk h₁ h₂)
    (fun _ _ h ↦ hform.eventually_exists_isCentre h) he

/-- The centres of a Morse form on the whole family form a continuous section. -/
theorem exists_centre_morseFormPart (hk : k ≤ n + 1)
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
    (h : morseFormPart n k σ univ) (e : Ambient (n + 1)) (s : Canon.TopologicalSimplex a.len)
    (he : IsCentre σ e s) :
    ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1), Continuous c ∧
      ∀ q : Point (n + 1) a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2 :=
  IsMorseForm.exists_centre hk h he

end CobordismGeneral.Generation
