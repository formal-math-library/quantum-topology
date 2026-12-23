/-
Families of holomorphic curves with multiplicities as currents.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.Diffeomorphism
import Canon.Lemmas.EmbeddedContact.Nearby.TwoForms

/-!
# The current of a family of curves

A finite family of holomorphic curves with different images and positive multiplicities is a
current.  The ends and the index of the family are those of the current.

## Main results

* `EmbeddedContact.HasFamilyEnds.comp_equiv`, `EmbeddedContact.HasFamilyIndex.comp_equiv`: the names
  of the members of a family play no part.
* `EmbeddedContact.HasFamilyIndex.hasTamedIndex`: the index of the current.
* `EmbeddedContact.countsDiscs_of_isIntersectionCount`: the intersections of discs with a family.
* `EmbeddedContact.IsCurrentCount.exists_countsDiscs`: the intersections of discs with a current,
  for another contact form.
-/

open Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X' : M → ℝ × Space →L[ℝ] ℝ × Space} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {p m : Set M →₀ ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {w : κ → Parametrisation M} {d : κ → ℕ} {I : ℤ}

/-- The ends of a family do not depend on the names of its members. -/
theorem HasFamilyEnds.comp_equiv (h : HasFamilyEnds α w d p m) (e : κ' ≃ κ) :
    HasFamilyEnds α (w ∘ e) (d ∘ e) p m := by
  obtain ⟨P, N, hPN, rfl, rfl⟩ := h
  exact ⟨P ∘ e, N ∘ e, fun k => hPN (e k), (e.sum_comp fun k => d k • P k).symm,
    (e.sum_comp fun k => d k • N k).symm⟩

/-- The index of a family does not depend on the names of its members. -/
theorem HasFamilyIndex.comp_equiv (h : HasFamilyIndex α J ψ w d p m I) (e : κ' ≃ κ) :
    HasFamilyIndex α J ψ (w ∘ e) (d ∘ e) p m I := by
  obtain ⟨c, q, n, hc, hq, hn, rfl⟩ := h
  refine ⟨c ∘ e, fun k l => q (e k) (e l), n, fun k => hc (e k), fun k l => hq (e k) (e l), hn, ?_⟩
  simp only [indexValue, Function.comp_apply]
  rw [e.sum_comp fun k => (d k : ℤ) * c k,
    e.sum_comp fun k => ∑ l, (d k : ℤ) * d (e l) * q k (e l)]
  exact congrArg (_ + · + _) (Finset.sum_congr rfl fun k _ =>
    (e.sum_comp fun l => (d k : ℤ) * d l * q k l).symm)

/-- **A family of curves** with different images and positive multiplicities is a current, with the
same index. -/
theorem HasFamilyIndex.hasTamedIndex (h : HasFamilyIndex α J ψ w d p m I)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hw : ∀ k, (w k).IsTamedCurve α' X')
    (hi : Function.Injective fun k => (w k).image) (hd : ∀ k, d k ≠ 0)
    (he : HasFamilyEnds α' w d p m) :
    HasTamedIndex α J α' X' p m (∑ k, Finsupp.single (w k).image (d k)) I := by
  classical
  set 𝒞 : Set (ℝ × M) →₀ ℕ := ∑ k, Finsupp.single (w k).image (d k) with h𝒞
  have h1 (k) : 𝒞 (w k).image = d k := by
    rw [h𝒞, Finsupp.finsetSum_apply, Finset.sum_eq_single k (fun l _ hl =>
      Finsupp.single_eq_of_ne fun h => hl (hi h).symm) fun h => absurd (Finset.mem_univ k) h,
      Finsupp.single_eq_same]
  let e : κ ≃ ↥𝒞.support := Equiv.ofBijective
    (fun k => ⟨(w k).image, Finsupp.mem_support_iff.2 ((h1 k).trans_ne (hd k))⟩)
    ⟨fun k l h => hi (Subtype.ext_iff.1 h), fun S => by
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum S.2)
      exact ⟨k, Subtype.ext (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).symm⟩⟩
  have h2 (S : ↥𝒞.support) : (w (e.symm S)).image = S := congrArg Subtype.val (e.apply_symm_apply S)
  have h3 : (fun S : ↥𝒞.support => 𝒞 (S : Set (ℝ × M))) = d ∘ e.symm :=
    funext fun S => (congrArg 𝒞 (h2 S)).symm.trans (h1 _)
  refine ⟨ψ, w ∘ e.symm, hψ, hψα, fun S => ⟨hw _, h2 S⟩, ?_, ?_⟩
  · rw [h3]
    exact he.comp_equiv e.symm
  · rw [h3]
    exact h.comp_equiv e.symm

/-- **A family of surfaces** counts the intersections of discs, if each of its members does, for any
contact forms with the same orientation. -/
theorem countsDiscs_of_isIntersectionCount (hα : IsContactForm o α)
    {β : κ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hβ : ∀ k, IsContactForm o (β k))
    {c : κ → (ℂ → ℝ × M) → ℤ} (h : ∀ k, IsIntersectionCount (β k) (w k) (c k)) :
    CountsDiscs α w d fun D => ∑ k, d k * c k D := fun D hD hb =>
  ⟨fun k => c k D, fun k => preimage_swap_prod _ _ ▸
    ((h k D hD (hb k)).congr_form (hβ k) hα).swap, rfl⟩

/-- A count for a current of the form `α'` is the count for a family of surfaces for `α`. -/
theorem IsCurrentCount.exists_countsDiscs (hα : IsContactForm o α) (hα' : IsContactForm o α')
    {𝒞 : Set (ℝ × M) →₀ ℕ} {c : (ℂ → ℝ × M) → ℤ} (h : IsCurrentCount α' X' 𝒞 c) :
    ∃ u : ↥𝒞.support → Parametrisation M,
      (∀ k, (u k).IsTamedCurve α' X' ∧ (u k).image = (k : Set (ℝ × M))) ∧
        CountsDiscs α u (fun k => 𝒞 (k : Set (ℝ × M))) c := by
  obtain ⟨u, c', hu, hc⟩ := h
  exact ⟨u, fun k => ⟨(hu k).1, (hu k).2.1⟩, funext hc ▸
    countsDiscs_of_isIntersectionCount hα (fun _ => hα') fun k => (hu k).2.2⟩

end EmbeddedContact
