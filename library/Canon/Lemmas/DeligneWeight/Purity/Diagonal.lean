/-
The elements of degree `n` in the step `n` of a filtration with a Poincaré lemma.
-/
import Canon.Lemmas.DeligneWeight.Pair.CechHodge

/-!
# Filtrations with a Poincaré lemma

Let a complex with local conditions have a decreasing filtration such that near each point a closed
element of degree greater than `a` in the step `a` is the differential of an element in this step.
Then the elements of degree `n` in the step `n` whose differential belongs to the step `n + 1` have
the same cohomology near each point.  On a complex manifold these are the holomorphic forms.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.LocalFiltration.isLocalQuasiIso_mapStep`
-/

open Filter Set Topology

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

variable {X : Type u} [TopologicalSpace X] {H : LocalComplex.{u, v} X} {F : LocalComplex.{u, v'} X}
  {φ : H.Hom F} {m : ℤ}

/-- A map is a local quasi-isomorphism if each cocycle of its cone, a pair `(x, y)`, is near each
point the coboundary of a pair `(-x', y')`. -/
theorem Hom.IsLocalQuasiIso.of_exists (h : ∀ p, ∀ V ∈ 𝓝 p, ∀ (n : ℤ), ∀ x ∈ H.P V (n + 1) m,
    ∀ y ∈ F.P V n m, H.d x ∈ H.P V (n + 1 + 1) (m - 1) → φ.f x + F.d y ∈ F.P V (n + 1) (m - 1) →
      ∃ V' ∈ 𝓝 p, ∃ x' ∈ H.P V' n m, ∃ y' ∈ F.P V' (n - 1) m,
        x + H.d x' ∈ H.P V' (n + 1) (m - 1) ∧ y - (φ.f x' + F.d y') ∈ F.P V' n (m - 1)) :
    φ.IsLocalQuasiIso m := by
  rintro p V hV n ⟨x, y⟩ ⟨hx, hy⟩ ⟨hdx, hdy⟩
  obtain ⟨V', hV', x', hx', y', hy', h1, h2⟩ := h p V hV n x hx y hy (neg_mem_iff.1 hdx) hdy
  refine ⟨V', hV', (x', y'), ⟨?_, hy'⟩, ?_, h2⟩
  · rwa [sub_add_cancel]
  · change x - -H.d x' ∈ _
    rwa [sub_neg_eq_add]

namespace LocalFiltration

variable {R : H.LocalFiltration} {Q : F.LocalFiltration}

/-- **Filtrations with a Poincaré lemma.**  Let `H` consist of the elements of `F` of degree `n` in
the step `n` of the filtration whose differential belongs to the step `n + 1`.  If the elements of
degree less than `a` in the step `a` vanish and the others satisfy the Poincaré lemma, then `H` and
`F` have the same cohomology near each point. -/
theorem isLocalQuasiIso_mapStep (hφ : Function.Surjective φ.f)
    (hR : ∀ {a V x}, x ∈ R.Q a V ↔ φ.f x ∈ Q.Q a V)
    (hH : ∀ {V n k x}, x ∈ H.P V n k ↔
      φ.f x ∈ F.P V n k ∧ φ.f x ∈ Q.Q n V ∧ F.d (φ.f x) ∈ Q.Q (n + 1) V)
    (hm : ∀ V, Q.Q m V = ⊤) (hZ : ∀ {V n a}, F.P V n (m - 1) ≤ Q.Q a V)
    (hlt : ∀ {V n a x}, n < max a m → x ∈ F.P V n m → x ∈ Q.Q a V → x ∈ F.P V n (m - 1))
    (hP : ∀ {p V n a x}, V ∈ 𝓝 p → max a m ≤ n → x ∈ F.P V (n + 1) m → x ∈ Q.Q a V →
      F.d x ∈ F.P V (n + 1 + 1) (m - 1) →
        ∃ V' ∈ 𝓝 p, ∃ y ∈ F.P V' n m, y ∈ Q.Q a V' ∧ x - F.d y ∈ F.P V' (n + 1) (m - 1)) (a : ℤ) :
    (mapStep (φ := φ) hR.1 a).IsLocalQuasiIso m := by
  refine .of_exists fun p V hV n (h : H.A) hh (s : F.A) hs dh ds => ?_
  obtain ⟨-, hh⟩ := hh
  obtain ⟨hsa, hs⟩ := hs
  obtain ⟨hh, hh₁, -⟩ := hH.1 hh
  replace dh : F.d (φ.f h) ∈ F.P V (n + 1 + 1) (m - 1) := φ.f_d h ▸ (hH.1 dh.2).1
  replace ds : φ.f h + F.d s ∈ F.P V (n + 1) (m - 1) := ds.2
  -- it is enough to write `s` as a sum
  suffices ∃ V' ∈ 𝓝 p, V' ⊆ V ∧ ∃ t ∈ F.P V' n m, t ∈ Q.Q n V' ∧ t ∈ Q.Q a V' ∧
      ∃ u ∈ F.P V' (n - 1) m, u ∈ Q.Q a V' ∧ φ.f h + F.d t ∈ F.P V' (n + 1) (m - 1) ∧
        s - (t + F.d u) ∈ F.P V' n (m - 1) by
    obtain ⟨V', hV', hVV', t, ht, htn, hta, u, hu, hua, h1, h2⟩ := this
    obtain ⟨t, rfl⟩ := hφ t
    have h3 : φ.f (h + H.d t) = φ.f h + F.d (φ.f t) := by rw [map_add, φ.f_d]
    have h4 : F.d (φ.f t) ∈ Q.Q (n + 1) V' := by
      simpa using sub_mem (hZ (a := n + 1) h1) (Q.anti hVV' hh₁)
    exact ⟨V', hV', t, ⟨hR.2 hta, hH.2 ⟨ht, htn, h4⟩⟩, u, ⟨hua, hu⟩,
      ⟨hR.2 (h3 ▸ hZ h1), hH.2 (h3 ▸ ⟨h1, hZ h1, hZ (F.d_mem h1)⟩)⟩, hZ h2, h2⟩
  rcases lt_trichotomy n (max a m) with hna | hna | hna
  · -- the element `s` vanishes
    have h1 := hlt hna hs hsa
    refine ⟨V, hV, subset_rfl, 0, zero_mem _, zero_mem _, zero_mem _, 0, zero_mem _, zero_mem _, ?_,
      by simpa using h1⟩
    simpa using sub_mem ds (F.d_mem h1)
  · -- the element `s` belongs to `H`
    refine ⟨V, hV, subset_rfl, s, hs, ?_, hsa, 0, zero_mem _, zero_mem _, ds, by simp [zero_mem]⟩
    rcases max_choice a m with h1 | h1
    · rwa [hna, h1]
    · rw [hna, h1, hm]
      trivial
  · obtain ⟨V₁, hV₁, β, hβ, hβn, h1⟩ := hP hV (max_le le_rfl ((le_max_right a m).trans hna.le)) hh
      (Q.antitone_Q V (by omega) hh₁) dh
    have h2 : V ∩ V₁ ⊆ V := inter_subset_left
    have h3 : V ∩ V₁ ⊆ V₁ := inter_subset_right
    have hβa := Q.antitone_Q V₁ ((le_max_left a m).trans hna.le) hβn
    obtain ⟨V₂, hV₂, γ, hγ, hγa, h4⟩ := hP (n := n - 1) (a := a) (x := s + β) (inter_mem hV hV₁)
      (by omega) (by simpa using add_mem (F.anti h2 hs) (F.anti h3 hβ))
      (add_mem (Q.anti h2 hsa) (Q.anti h3 hβa)) <| by
        simpa [add_sub_sub_cancel] using sub_mem (F.anti h2 ds) (F.anti h3 h1)
    have h5 : V ∩ V₁ ∩ V₂ ⊆ V₁ := fun y hy => hy.1.2
    refine ⟨V ∩ V₁ ∩ V₂, inter_mem (inter_mem hV hV₁) hV₂, fun y hy => hy.1.1,
      -β, neg_mem (F.anti h5 hβ), neg_mem (Q.anti h5 hβn), neg_mem (Q.anti h5 hβa),
      γ, F.anti inter_subset_right hγ, Q.anti inter_subset_right hγa, ?_, ?_⟩
    · rw [map_neg, ← sub_eq_add_neg]
      exact F.anti h5 h1
    · rw [neg_add_eq_sub, ← sub_add, sub_add_eq_add_sub]
      simpa using F.anti inter_subset_right h4

end LocalFiltration

end FurtherNotions.DeligneWeight.LocalComplex
