import Canon.CobordismLow.Structured.Proofs.Generic.Incidence
import Mathlib.Data.Set.Finite.Monad

/-!
# Generic positions which meet few rational levels

A set of numbers meets fewer than `L` rational levels when no `L` distinct rationals all lie in it.
Such sets are closed under increasing unions, so this form of genericity of a moved submanifold
can be put together from countably many pieces.  The apices of cones of perturbations which move
a submanifold to a position in which some fibre over the times or some critical set on a line
meets `L` rational levels form a small set.

## Main definitions

* `CobordismProgram.Collar.MeetsFewLevels L S`.
* `CobordismProgram.Collar.IsSparseImage L X f`.

## Main results

* `CobordismProgram.Collar.dimH_not_isSparseImage_lt`.
-/

open Set Module CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Collar

variable {L : ℕ} {S S' : Set ℝ}

/-- No `L` distinct rationals all lie in the set. -/
def MeetsFewLevels (L : ℕ) (S : Set ℝ) : Prop :=
  ∀ r : Fin L → ℚ, Function.Injective r → ∃ a, (r a : ℝ) ∉ S

/-- A subset meets no more levels. -/
theorem MeetsFewLevels.mono (h : MeetsFewLevels L S) (hsub : S' ⊆ S) : MeetsFewLevels L S' :=
  fun r hr ↦ (h r hr).imp fun _ ha hS ↦ ha (hsub hS)

/-- An increasing union of sets which meet few levels meets few levels. -/
theorem MeetsFewLevels.iUnion {F : ℕ → Set ℝ} (hF : Monotone F)
    (h : ∀ m, MeetsFewLevels L (F m)) : MeetsFewLevels L (⋃ m, F m) := fun r hr ↦ by
  by_contra hall
  push Not at hall
  choose m hm using fun a ↦ mem_iUnion.1 (hall a)
  obtain ⟨a, ha⟩ := h (Finset.univ.sup m) r hr
  exact ha (hF (Finset.le_sup (Finset.mem_univ a)) (hm a))

/-- A set which meets few levels meets only finitely many. -/
theorem MeetsFewLevels.finite (h : MeetsFewLevels L S) : {q : ℚ | (q : ℝ) ∈ S}.Finite := by
  by_contra hinf
  let e : ℕ ↪ {q : ℚ // q ∈ {q : ℚ | (q : ℝ) ∈ S}} := Set.Infinite.natEmbedding _ hinf
  obtain ⟨a, ha⟩ := h (fun a ↦ (e a).1) fun a b hab ↦
    Fin.ext (e.injective (Subtype.ext hab))
  exact ha (e a).2

/-- A set which meets finitely many rational levels has empty interior. -/
theorem interior_eq_empty_of_finite (h : {q : ℚ | (q : ℝ) ∈ S}.Finite) : interior S = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  obtain ⟨r, hr⟩ := CobordismLow.Incidence.exists_injective_rat_Ioo (h.toFinset.card + 1)
    (show z - ε < z + ε by linarith)
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := h.toFinset) r.1
    (fun a _ ↦ h.mem_toFinset.2 (hball (by rw [Real.ball_eq_Ioo]; exact hr a)))
    r.2.injOn
  simp at this

variable {N n : ℕ}

/-- In no fibre over the times does a coordinate of the moved submanifold meet `L` rational
levels, and on no line do the critical values. -/
structure IsSparseImage (L : ℕ) (X : Set ((Fin N → ℝ) × (Fin n → ℝ)))
    (f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)) : Prop where
  fibre : ∀ (k : Fin N) (y : Fin n → ℝ),
    MeetsFewLevels L ((fun x ↦ (x + f x).1 k) ''
      {x : (Fin N → ℝ) × (Fin n → ℝ) | x ∈ X ∧ (x + f x).2 = y})
  critical : ∀ (i : Fin n) (y : Fin n → ℝ),
    MeetsFewLevels L ((fun x ↦ (x + f x).2 i) ''
      {x : ((Fin N → ℝ) × (Fin n → ℝ)) | x ∈ X ∧ (∀ j, i < j → (x + f x).2 j = y j) ∧
      ∃ w : Fin n → ℝ, ¬ ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ X x),
        ∀ j, i ≤ j → (v + fderiv ℝ f x v).2 j = w j})

variable {K : ℕ} {J : Type} [Fintype J]

/-- **Generic apices.** For perturbations with arbitrary jets at `L ≥ n + l + 2` points, the apices
of cones over `l` parameters some point of which moves the submanifold to a position meeting `L`
levels form a small set. -/
theorem dimH_not_isSparseImage_lt {X : Set ((Fin N → ℝ) × (Fin n → ℝ))}
    (hX : Canon.IsSubmanifold n X)
    {ev : (Fin K → ℝ) →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)}
    (hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev z.1 z.2)
    (hL : n + Fintype.card J + 2 ≤ L) (hK : 0 < K)
    (hjets : ∀ x : Fin L → ((Fin N → ℝ) × (Fin n → ℝ)), Function.Injective x →
      ∀ (v : Fin L → (Fin N → ℝ) × (Fin n → ℝ))
        (T : Fin L → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ))),
        ∃ p, ∀ a, ev p (x a) = v a ∧ HasFDerivAt (ev p) (T a) (x a))
    {g : (J → ℝ) → Fin K → ℝ} (hg : ContDiff ℝ 1 g) :
    dimH {p : Fin K → ℝ | ∃ (w : J → ℝ) (θ : ℝ), θ ≠ 0 ∧
      ¬ IsSparseImage L X (ev (θ • p + (1 - θ) • g w))} < K := by
  choose c hc using hX
  obtain ⟨u, hu, hucover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (c x.1 x.2).source) fun x => (c x.1 x.2).isOpen_source
  have : Countable u := hu.to_subtype
  let C : u → Canon.SubmanifoldChart n X := fun x => c x.1.1 x.1.2
  have hcov : ∀ x ∈ X, ∃ (ι : u) (v : Fin n → ℝ), v ∈ (C ι).domain ∧ (C ι).param v = x := by
    intro x hx
    have : x ∈ ⋃ i ∈ u, (c i.1 i.2).source := hucover ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hc x hx⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 this
    exact ⟨⟨i, hi⟩, _, (C ⟨i, hi⟩).coord_mem x hxi, (C ⟨i, hi⟩).param_coord x ⟨hx, hxi⟩⟩
  have hbad := max_lt (Incidence.dimH_fibre_incidence_lt hev hL hK hjets hg C)
    (Incidence.dimH_critical_incidence_lt hev hL hK hjets hg C)
  rw [← dimH_union] at hbad
  refine lt_of_le_of_lt (dimH_mono fun p ⟨w, θ, hθ, hnot⟩ ↦ ?_) hbad
  by_contra hp
  rw [mem_union, not_or] at hp
  refine hnot ⟨fun k y r hr ↦ ?_, fun i y r hr ↦ ?_⟩
  · by_contra hall
    choose x hx hxr using fun a ↦ of_not_not fun h ↦ hall ⟨a, h⟩
    choose ι v hv hvx using fun a ↦ hcov (x a) (hx a).1
    refine hp.1 ⟨k, ι, ⟨r, hr⟩, y, w, θ, v, hθ, hv, fun a ↦ ?_⟩
    rw [hvx a]
    exact ⟨(hx a).2, hxr a⟩
  · by_contra hall
    choose x hx hxr using fun a ↦ of_not_not fun h ↦ hall ⟨a, h⟩
    choose ι v hv hvx using fun a ↦ hcov (x a) (hx a).1
    choose k lam hlam hd using fun a ↦ Incidence.exists_normalised_functional (hv a)
      (f := ev (θ • p + (1 - θ) • g w)) (i := i) (by rw [hvx a]; exact (hx a).2.2)
    refine hp.2 ⟨i, k, ι, ⟨r, hr⟩, y, w, θ, v, lam, hθ, hv, hlam, fun a ↦ ⟨?_, ?_, hd a⟩⟩
    · rw [hvx a]; exact hxr a
    · rw [hvx a]; exact (hx a).2.1

end CobordismProgram.Collar
