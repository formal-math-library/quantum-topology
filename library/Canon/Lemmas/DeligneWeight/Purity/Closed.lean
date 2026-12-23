/-
The complexes of smooth and of holomorphic forms on a closed complex manifold over a space.
-/
import Canon.Lemmas.DeligneWeight.Pair.CechHodge
import Canon.Lemmas.DeligneWeight.Purity.HodgeNear

/-!
# Forms on a complex manifold over a space

Let `π : N → X` be a map from a complex manifold with a holomorphic action of a group over `X`.  The
forms on `N` that change by signs under the group form a complex with local conditions on `X`, and
so do those that are holomorphic near the points over a subset of `X`.  Both are placed in the
degrees and weights of the residues along `m` branches of a divisor: a form of degree `k` has degree
`k + m` and weight `m`.

## Main definitions

* `FurtherNotions.DeligneWeight.formsOver d π χ m`: the complex of smooth forms.
* `FurtherNotions.DeligneWeight.holFormsOver d π χ m`: the complex of holomorphic forms.
* `FurtherNotions.DeligneWeight.hodgeOver`, `FurtherNotions.DeligneWeight.holHodgeOver`: their Hodge
  filtrations.
-/

open Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold
open FurtherNotions.WeightFiltration (complexStructure CommutesWithCharts)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v

variable (d : ℕ) {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [IsManifold (𝓡 (2 * d)) ∞ N]
  {G : Type*} [Group G] [MulAction G N] [IsHolomorphicAction d G N] {X : Type u} (π : N → X)
  (χ : G →* ℤˣ) (m : ℕ)

/-- The **complex of smooth forms** on the manifold `N` over `X`, in weight `m`: in the steps below
`m` the forms vanish near the points over a subset of `X`. -/
abbrev formsOver : LocalComplex.{u, v} X where
  A := signForms (N := N) d χ
  d := ((openForms.deriv ⊤).restrict fun _ => deriv_mem_signForms).toAddMonoidHom
  P V n k :=
    { carrier := {α | α.1 ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (n - m) ∧
        (k < m → α.1 ∈ openForms.vanishing (𝓡 (2 * d)) ⊤ (π ⁻¹' V))}
      zero_mem' := ⟨zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, fun hk => add_mem (h.2 hk) (h'.2 hk)⟩
      neg_mem' := fun h => ⟨neg_mem h.1, fun hk => neg_mem (h.2 hk)⟩ }
  d_d α := Subtype.ext (openForms.deriv_deriv α.1)
  anti h _ _ _ hα := ⟨hα.1, fun hk i p hp => hα.2 hk i p (h hp)⟩
  mono h _ hα := ⟨hα.1, fun hk => hα.2 (h.trans_lt hk)⟩
  d_mem {V n k α} hα := ⟨by
    have h := openForms.deriv_mem_ofDegree hα.1
    rwa [sub_add_eq_add_sub] at h, fun hk => openForms.deriv_mem_vanishing (hα.2 hk)⟩
  mem_empty hα _ := ⟨hα.1, fun _ _ _ hp => hp.elim⟩

/-- The **complex of holomorphic forms** on the manifold `N` over `X`, in weight `m`: smooth forms
that are holomorphic near the points over a subset of `X`. -/
abbrev holFormsOver : LocalComplex.{u, v} X where
  A := signForms (N := N) d χ
  d := (formsOver d π χ m).d
  P V n k := (formsOver d π χ m).P V n k ⊓
    { carrier := {α | α.1 ∈ hodgeNear (π ⁻¹' V) (fun k => k) ∧
        openForms.deriv ⊤ α.1 ∈ hodgeNear (π ⁻¹' V) (fun k => k)}
      zero_mem' := ⟨zero_mem _, by simp [zero_mem]⟩
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by simpa using add_mem h.2 h'.2⟩
      neg_mem' := fun h => ⟨neg_mem h.1, by simpa using neg_mem h.2⟩ }
  d_d := (formsOver d π χ m).d_d
  anti h _ _ _ hα := ⟨(formsOver d π χ m).anti h hα.1,
    hodgeNear_anti (preimage_mono h) hα.2.1, hodgeNear_anti (preimage_mono h) hα.2.2⟩
  mono h _ hα := ⟨(formsOver d π χ m).mono h hα.1, hα.2⟩
  d_mem {_ _ _ α} hα := ⟨(formsOver d π χ m).d_mem hα.1, hα.2.2,
    (openForms.deriv_deriv α.1).symm ▸ zero_mem (hodgeNear _ _)⟩
  mem_empty hα k := ⟨(formsOver d π χ m).mem_empty hα.1 k, hα.2⟩

variable {d π χ m}

/-- A holomorphic form is a smooth form. -/
def holFormsOver.inclusion : (holFormsOver d π χ m).Hom (formsOver d π χ m) where
  f := .id _
  f_d _ := rfl
  f_mem h := h.1

variable (π χ m) (hN : CommutesWithCharts (complexStructure d) N)

/-- The **Hodge filtration of the complex of smooth forms**: the step `a` consists of the forms that
near the points over a subset of `X` belong to the step `a - m`. -/
def hodgeOver : (formsOver d π χ m).LocalFiltration where
  Q a V := ((hodgeNear (π ⁻¹' V) fun _ => a - m).comap (signForms d χ).subtype).toAddSubgroup
  antitone_Q _ _ _ h _ hα := hodgeNear_mono (fun _ => sub_le_sub_right h _) hα
  Q_zero V := top_unique fun α _ k p _ => Eventually.of_forall fun q => by
    rw [holFiltration_eq_top (by simp)]
    exact Submodule.mem_top (M := EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ)
  anti h _ hα := hodgeNear_anti (preimage_mono h) hα
  d_mem hα := deriv_mem_hodgeNear hN (fun _ => le_rfl) hα

/-- The **Hodge filtration of the complex of holomorphic forms**. -/
def holHodgeOver : (holFormsOver d π χ m).LocalFiltration where
  Q := (hodgeOver π χ m hN).Q
  antitone_Q := (hodgeOver π χ m hN).antitone_Q
  Q_zero := (hodgeOver π χ m hN).Q_zero
  anti := (hodgeOver π χ m hN).anti
  d_mem := (hodgeOver π χ m hN).d_mem

end FurtherNotions.DeligneWeight
