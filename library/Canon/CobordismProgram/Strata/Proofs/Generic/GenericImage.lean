import Canon.CobordismLow.Structured.Proofs.Generic.Incidence

/-!
# Generic images of submanifolds under cones of perturbations

The image of a submanifold `X` of dimension `n` of `ℝ^N × ℝ^n` under `x ↦ x + f x` is generic when
in no fibre over the times does a coordinate take all values of an interval, and on no line in a
direction `i` do the critical values fill one.  Generic images are thin.  The apices of cones all
whose points make a submanifold generic fill everything but a small set, also after a linear
change of coordinates, so finitely many changes of coordinates can be asked at once.

## Main definitions

* `CobordismProgram.Generic.IsGenericImage X f`.

## Main results

* `CobordismProgram.Generic.IsGenericImage.isThinImage`.
* `CobordismProgram.Generic.dimH_not_isGenericImage_lt`.
-/

open Set Module CobordismLow
open scoped ContDiff Topology

namespace CobordismProgram.Generic

variable {N n : ℕ}

/-- On no fibre over the times of the image of `X` under `x ↦ x + f x` does a coordinate fill an
interval, and neither do the critical values on a line. -/
structure IsGenericImage (X : Set ((Fin N → ℝ) × (Fin n → ℝ)))
    (f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)) : Prop where
  interior_fibre : ∀ (k : Fin N) (y : Fin n → ℝ),
    interior ((fun x => (x + f x).1 k) ''
      {x : (Fin N → ℝ) × (Fin n → ℝ) | x ∈ X ∧ (x + f x).2 = y}) = ∅
  interior_critical : ∀ (i : Fin n) (y : Fin n → ℝ),
    interior ((fun x => (x + f x).2 i) ''
      {x : ((Fin N → ℝ) × (Fin n → ℝ)) | x ∈ X ∧ (∀ j, i < j → (x + f x).2 j = y j) ∧
      ∃ w : Fin n → ℝ, ¬ ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ X x),
        ∀ j, i ≤ j → (v + fderiv ℝ f x v).2 j = w j}) = ∅

/-- A generic image is thin. -/
theorem IsGenericImage.isThinImage {X : Set ((Fin N → ℝ) × (Fin n → ℝ))}
    {f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)} (h : IsGenericImage X f) :
    IsThinImage X f := by
  refine ⟨fun y t ht htc a ha b hb => ?_, h.interior_critical⟩
  by_contra hab
  obtain ⟨k, hk⟩ : ∃ k, a.1 k ≠ b.1 k := by
    by_contra hne
    push Not at hne
    exact hab (Prod.ext (funext hne) ((ht ha).2.trans (ht hb).2.symm))
  have him : uIcc (a.1 k) (b.1 k) ⊆ (fun x => (x + f x).1 k) ''
      {x : (Fin N → ℝ) × (Fin n → ℝ) | x ∈ X ∧ (x + f x).2 = y} := fun z hz => by
    obtain ⟨e, het, rfl⟩ := (htc.image (fun e : ((Fin N → ℝ) × (Fin n → ℝ)) => e.1 k)
      (by fun_prop)).ordConnected.uIcc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) hz
    obtain ⟨⟨x, hx, rfl⟩, hy⟩ := ht het
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have := interior_mono him
  rw [h.interior_fibre, uIcc, interior_Icc, subset_empty_iff, Ioo_eq_empty_iff] at this
  exact this (min_lt_max.2 hk)

variable {K : ℕ} {J : Type} [Fintype J] {L : ℕ}

/-- **Generic apices.** For perturbations with arbitrary jets at `L ≥ n + l + 2` points, the apices
of cones over `l` parameters some point of which moves the submanifold to a position which is not
generic form a small set. -/
theorem dimH_not_isGenericImage_lt {X : Set ((Fin N → ℝ) × (Fin n → ℝ))}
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
      ¬ IsGenericImage X (ev (θ • p + (1 - θ) • g w))} < K := by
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
  refine lt_of_le_of_lt (dimH_mono ?_) hbad
  rintro p ⟨w, θ, hθ, hgen⟩
  by_contra hp
  rw [mem_union, not_or] at hp
  obtain ⟨hfib, hcrit⟩ := hp
  set f := ev (θ • p + (1 - θ) • g w) with hf
  refine hgen ⟨fun k y => ?_, fun i y => ?_⟩
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨r, hr⟩ := Incidence.exists_injective_rat_Ioo L (by linarith : z - ε < z + ε)
    have hpts : ∀ a, ∃ ι : u, ∃ v ∈ (C ι).domain,
        ((C ι).param v + f ((C ι).param v)).2 = y ∧
          ((C ι).param v + f ((C ι).param v)).1 k = (r.1 a : ℝ) := fun a => by
      obtain ⟨x, ⟨hx, hxy⟩, hxa⟩ := hball (by
        rw [Real.ball_eq_Ioo]; exact hr a : (r.1 a : ℝ) ∈ Metric.ball z ε)
      obtain ⟨ι, v, hv, rfl⟩ := hcov x hx
      exact ⟨ι, v, hv, hxy, hxa⟩
    choose κ v hv hy he using hpts
    exact hfib ⟨k, κ, r, y, w, θ, v, hθ, hv, fun a => ⟨hy a, he a⟩⟩
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨r, hr⟩ := Incidence.exists_injective_rat_Ioo L (by linarith : z - ε < z + ε)
    have hpts : ∀ a, ∃ (ι : u) (v : Fin n → ℝ), v ∈ (C ι).domain ∧
        ∃ k : {k : Fin n // i ≤ k}, ∃ lam : {j : Fin n // i ≤ j} → ℝ, lam k = 1 ∧
          ((C ι).param v + f ((C ι).param v)).2 i = (r.1 a : ℝ) ∧
          (∀ j, i < j → ((C ι).param v + f ((C ι).param v)).2 j = y j) ∧
          ∀ m : Fin n → ℝ, ∑ j, lam j * (fderiv ℝ (C ι).param v m +
            fderiv ℝ f ((C ι).param v) (fderiv ℝ (C ι).param v m)).2 j.1 = 0 := fun a => by
      obtain ⟨x, ⟨hxX, hxy, w', hw'⟩, hxa⟩ := hball (by
        rw [Real.ball_eq_Ioo]; exact hr a : (r.1 a : ℝ) ∈ Metric.ball z ε)
      obtain ⟨ι, v, hv, rfl⟩ := hcov x hxX
      obtain ⟨k, lam, hk, hd⟩ := Incidence.exists_normalised_functional hv ⟨w', hw'⟩
      exact ⟨ι, v, hv, k, lam, hk, hxa, hxy, hd⟩
    choose κ v hv k lam hlam hi hy hd using hpts
    exact hcrit ⟨i, k, κ, r, y, w, θ, v, lam, hθ, hv, hlam, fun a => ⟨hi a, hy a, hd a⟩⟩

end CobordismProgram.Generic
