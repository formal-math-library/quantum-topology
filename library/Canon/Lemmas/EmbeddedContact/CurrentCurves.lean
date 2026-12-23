/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EmbeddedContact.CurveEnds

/-!
# Holomorphic currents as weighted curves

In the symplectisation of a closed contact manifold a holomorphic current is a finite set of pairs
of a somewhere injective curve, up to reparametrisation, and a positive multiplicity, the curves
being different.  The images of the curves with these multiplicities give the current back.

## Main results

* `EmbeddedContact.isCurrent_iff_exists_curves`
* `EmbeddedContact.exists_equiv_of_sum_single_image_eq`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace EmbeddedContact

universe u

/-- A sum of multiples of different points has these points as support. -/
theorem exists_equiv_support {ι X : Type*} [Fintype ι] {f : ι → X} (hf : Function.Injective f)
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) {c : X →₀ ℕ} (hc : c = ∑ i, Finsupp.single (f i) (d i)) :
    ∃ e : ι ≃ ↥c.support, ∀ i, (e i : X) = f i ∧ c (f i) = d i := by
  subst hc
  have h : ∀ i, (∑ i, Finsupp.single (f i) (d i)) (f i) = d i := fun i => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i (fun j _ hji =>
      Finsupp.single_eq_of_ne fun h => hji (hf h.symm)) (fun h => (h (Finset.mem_univ i)).elim),
      Finsupp.single_eq_same]
  refine ⟨Equiv.ofBijective (fun i => ⟨f i, Finsupp.mem_support_iff.2 ((h i).trans_ne (hd i).ne')⟩)
    ⟨fun i j h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩, fun i => ⟨rfl, h i⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((Finsupp.finsetSum_apply _ _ _).symm.trans_ne (Finsupp.mem_support_iff.1 hx))
  exact ⟨i, Subtype.ext (by_contra fun h => hi (Finsupp.single_eq_of_ne fun h' => h h'.symm))⟩

/-- Reparametrised curves have the same image. -/
theorem IsPuncturedReparametrisation.image_eq {M : Type u} {u v : Parametrisation M}
    {Φ : v.Domain → u.Domain} {Ψ : u.Domain → v.Domain} (h : IsPuncturedReparametrisation u v Φ Ψ) :
    u.image = v.image := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨Ψ a, h.mem' a ha, by rw [← h.map_eq _ (h.mem' a ha), h.right_inv a ha]⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨Φ b, h.mem b hb, h.map_eq b hb⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- **Holomorphic currents are finite sets of weighted curves.**  On a closed contact manifold the
function `𝒞` is a holomorphic current from `p` to `m` exactly when there are somewhere injective
curves `u i`, none a reparametrisation of another one, with multiplicities `d i > 0`, whose images
with these multiplicities are `𝒞` and whose ends with these multiplicities add up to `p` and `m`. -/
theorem isCurrent_iff_exists_curves (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} :
    IsCurrent α J p m 𝒞 ↔ ∃ (n : ℕ) (u : Fin n → Parametrisation M) (d : Fin n → ℕ),
      (∀ i, (u i).IsCurve α J ∧ 0 < d i) ∧
      (∀ i j, (∃ Φ Ψ, IsPuncturedReparametrisation (u i) (u j) Φ Ψ) → i = j) ∧
      𝒞 = ∑ i, Finsupp.single (u i).image (d i) ∧
      ∃ P N : Fin n → Set M →₀ ℕ, (∀ i, (u i).HasEnds α (P i) (N i)) ∧
        p = ∑ i, d i • P i ∧ m = ∑ i, d i • N i := by
  constructor
  · rintro ⟨u, hu, hi, P, N, hPN, rfl, rfl⟩
    let e := (Fintype.equivFin ↥𝒞.support).symm
    refine ⟨_, u ∘ e, fun i => 𝒞 (e i : Set (ℝ × M)), fun i =>
      ⟨hu _, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (e i).2)⟩, fun i j ⟨Φ, Ψ, h⟩ =>
      e.injective (Subtype.ext ((hi _).symm.trans (h.image_eq.trans (hi _)))), ?_,
      P ∘ e, N ∘ e, fun i => hPN _, (Equiv.sum_comp e fun k => 𝒞 (k : Set (ℝ × M)) • P k).symm,
      (Equiv.sum_comp e fun k => 𝒞 (k : Set (ℝ × M)) • N k).symm⟩
    refine Eq.trans ?_ (Equiv.sum_comp e fun k =>
      Finsupp.single (u k).image (𝒞 (k : Set (ℝ × M)))).symm
    simp only [hi]
    exact (Finsupp.sum_single 𝒞).symm.trans
      (Finset.sum_coe_sort 𝒞.support fun k => Finsupp.single k (𝒞 k)).symm
  · rintro ⟨n, u, d, hu, hne, h𝒞, P, N, hPN, rfl, rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_support (fun i j h =>
      hne i j (exists_isPuncturedReparametrisation hα hJ (hu i).1 (hu j).1 h))
      (fun i => (hu i).2) h𝒞
    refine ⟨u ∘ e.symm, fun k => (hu _).1, fun k => ?_, P ∘ e.symm, N ∘ e.symm, fun k => hPN _,
      ?_, ?_⟩
    · exact (he _).1.symm.trans (congrArg Subtype.val (e.apply_symm_apply k))
    · refine Eq.trans ?_ (Equiv.sum_comp e _)
      exact Finset.sum_congr rfl fun i _ => by simp [he]
    · refine Eq.trans ?_ (Equiv.sum_comp e _)
      exact Finset.sum_congr rfl fun i _ => by simp [he]

/-- **The weighted curves of a current are unique** up to their order and reparametrisation. -/
theorem exists_equiv_of_sum_single_image_eq (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {n n' : ℕ} {u : Fin n → Parametrisation M}
    {u' : Fin n' → Parametrisation M} {d : Fin n → ℕ} {d' : Fin n' → ℕ}
    (hu : ∀ i, (u i).IsCurve α J ∧ 0 < d i) (hu' : ∀ i, (u' i).IsCurve α J ∧ 0 < d' i)
    (hne : ∀ i j, (∃ Φ Ψ, IsPuncturedReparametrisation (u i) (u j) Φ Ψ) → i = j)
    (hne' : ∀ i j, (∃ Φ Ψ, IsPuncturedReparametrisation (u' i) (u' j) Φ Ψ) → i = j)
    (h : ∑ i, Finsupp.single (u i).image (d i) = ∑ i, Finsupp.single (u' i).image (d' i)) :
    ∃ e : Fin n ≃ Fin n', ∀ i, d' (e i) = d i ∧
      ∃ Φ Ψ, IsPuncturedReparametrisation (u' (e i)) (u i) Φ Ψ := by
  obtain ⟨e, he⟩ := exists_equiv_support (fun i j h =>
    hne i j (exists_isPuncturedReparametrisation hα hJ (hu i).1 (hu j).1 h)) (fun i => (hu i).2) rfl
  obtain ⟨e', he'⟩ := exists_equiv_support (fun i j h =>
    hne' i j (exists_isPuncturedReparametrisation hα hJ (hu' i).1 (hu' j).1 h))
    (fun i => (hu' i).2) h
  have hi : ∀ i, (u' (e'.symm (e i))).image = (u i).image := fun i =>
    (he' _).1.symm.trans ((congrArg Subtype.val (e'.apply_symm_apply (e i))).trans (he i).1)
  refine ⟨e.trans e'.symm, fun i => ⟨?_, exists_isPuncturedReparametrisation hα hJ (hu' _).1
    (hu i).1 (hi i)⟩⟩
  exact (he' _).2.symm.trans ((congrArg _ (hi i)).trans (he i).2)

end EmbeddedContact
