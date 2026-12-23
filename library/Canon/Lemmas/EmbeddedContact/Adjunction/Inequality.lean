/-
Holomorphic currents have no negative index; those of index zero and one.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.ImmersedCurves
import Canon.Lemmas.EmbeddedContact.Adjunction.IndexBound

/-!
# The index inequality

Let all holomorphic curves in a symplectisation have a positive index, apart from the cylinders over
closed orbits.  Then holomorphic currents have no negative index.  Those of index zero consist of
cylinders over orbits, and those of index one of cylinders and of one embedded curve of index one.

## Main results

* `EmbeddedContact.Parametrises.exists_indexTerms`
* `EmbeddedContact.HasECHIndex.nonneg_and_eq_one`
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- Ends with one orbit and one sign. -/
theorem sum_single_apply {D Ω : Type*} [DecidableEq Ω] (S : Finset D) (σ : D → ℤˣ) (C : D → Ω)
    (a : D → ℕ) (s : ℤˣ) (g : Ω) : (∑ z ∈ S with σ z = s, Finsupp.single (C z) (a z)) g =
      ∑ z ∈ S with σ z = s ∧ C z = g, a z := by
  rw [Finsupp.finsetSum_apply, ← Finset.filter_filter, Finset.sum_filter (p := fun z => C z = g)]
  exact Finset.sum_congr rfl fun z _ => Finsupp.single_apply

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
  {u : ↥𝒞.support → Parametrisation M} {c : ↥𝒞.support → ℤ} {n : Set M → ℕ → ℤ}

/-- The ends of the components of a current. -/
theorem Parametrises.exists_isEnd (h : Parametrises α J p m 𝒞 u) :
    ∃ (σ : (i : ↥𝒞.support) → (u i).Domain → ℤˣ) (C : (i : ↥𝒞.support) → (u i).Domain → Set M)
      (a : (i : ↥𝒞.support) → (u i).Domain → ℕ),
      (∀ i, ∀ x ∈ (u i).punctures, (u i).IsEnd α x (σ i x) (C i x) (a i x) ∧
        a i x ≤ max (p (C i x)) (m (C i x))) ∧
      (∀ g, p g = ∑ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × M)) *
        ∑ x ∈ (u i).punctures with σ i x = 1 ∧ C i x = g, a i x) ∧
      ∀ g, m g = ∑ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × M)) *
        ∑ x ∈ (u i).punctures with σ i x = -1 ∧ C i x = g, a i x := by
  classical
  obtain ⟨-, -, P, N, hPN, hp, hm⟩ := h
  choose σ C a hue hP hN using hPN
  have hpg (g : Set M) : p g = ∑ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × M)) *
      ∑ x ∈ (u i).punctures with σ i x = 1 ∧ C i x = g, a i x := by
    rw [hp, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_apply, hP, sum_single_apply]; rfl
  have hmg (g : Set M) : m g = ∑ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × M)) *
      ∑ x ∈ (u i).punctures with σ i x = -1 ∧ C i x = g, a i x := by
    rw [hm, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_apply, hN, sum_single_apply]; rfl
  refine ⟨σ, C, a, fun i x hx => ⟨hue i x hx, ?_⟩, hpg, hmg⟩
  have h1 (s : ℤˣ) (hs : σ i x = s) : a i x ≤ ∑ j : ↥𝒞.support, 𝒞 (j : Set (ℝ × M)) *
      ∑ y ∈ (u j).punctures with σ j y = s ∧ C j y = C i x, a j y :=
    calc a i x ≤ ∑ y ∈ (u i).punctures with σ i y = s ∧ C i y = C i x, a i y :=
          Finset.single_le_sum (f := a i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.2 ⟨hx, hs, rfl⟩)
      _ ≤ 𝒞 (i : Set (ℝ × M)) * ∑ y ∈ (u i).punctures with σ i y = s ∧ C i y = C i x, a i y :=
          Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 i.2))
      _ ≤ _ := Finset.single_le_sum (f := fun j : ↥𝒞.support => 𝒞 (j : Set (ℝ × M)) *
          ∑ y ∈ (u j).punctures with σ j y = s ∧ C j y = C i x, a j y)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rcases Int.units_eq_one_or (σ i x) with h | h
  · exact ((h1 1 h).trans (hpg _).ge).trans (le_max_left _ _)
  · exact ((h1 (-1) h).trans (hmg _).ge).trans (le_max_right _ _)

/-- The terms of the index of a current exist. -/
theorem Parametrises.exists_indexTerms [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (h : Parametrises α J p m 𝒞 u)
    (hc : ∀ i, HasRelativeChernNumber α ψ (u i) (c i))
    (hn' : ∀ g ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p g) (m g)),
      HasOrbitIndex α J ψ g k (n g k)) :
    ∃ T : IndexTerms α J ψ n u c,
      (∀ g, p g = ∑ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × M)) *
        ∑ x ∈ (u i).punctures with T.σ i x = 1 ∧ T.C i x = g, T.a i x) ∧
      ∀ g, m g = ∑ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × M)) *
        ∑ x ∈ (u i).punctures with T.σ i x = -1 ∧ T.C i x = g, T.a i x := by
  classical
  obtain ⟨σ, C, a, hue, hp, hm⟩ := h.exists_isEnd
  obtain ⟨T, rfl, rfl, rfl⟩ := EmbeddedContact.exists_indexTerms (n := n) hα hJ hn hψ hψα
    h.isCurve hc fun i x hx => by
      obtain ⟨h1, h2⟩ := hue i x hx
      refine ⟨h1, hn' _ ?_ _ (Finset.mem_Icc.2 ⟨h1.1, h2⟩)⟩
      have h3 := h1.1.trans_le h2
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      lia
  exact ⟨T, hp, hm⟩

/-- **The index inequality.**  Currents have no negative index if no curve but the cylinders over
orbits has an index below one.  Those of index zero consist of cylinders; those of index one have
just one other component, an embedded curve of index one, which meets none of the cylinders. -/
theorem HasECHIndex.nonneg_and_eq_one [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n)
    {I : ℤ} (h : HasECHIndex α J p m 𝒞 I) :
    0 ≤ I ∧ (I = 0 → ∀ S ∈ 𝒞.support, ∃ C ∈ reebOrbits α, S = univ ×ˢ C) ∧
      (I = 1 → ∃ u : Parametrisation M, u.IsCurve α J ∧ ¬ IsOrbitCylinder α u ∧ 𝒞 u.image = 1 ∧
        HasCurveIndex α J u 1 ∧ InjOn u.map u.interior ∧
        (∀ z ∈ u.interior, FarFloer.Taubes.curveDeriv u z ≠ 0) ∧
        ∀ S ∈ 𝒞.support, S = u.image ∨ ∃ C ∈ reebOrbits α, S = univ ×ˢ C ∧ Disjoint S u.image) := by
  classical
  obtain ⟨hJ, ψ, hψ, hψα, u, hu, c, q, n, hc, hq, hn', rfl⟩ := h
  obtain ⟨T, hp, hm⟩ := hu.exists_indexTerms hα hn hJ hψ hψα hc hn'
  obtain ⟨h1, h2⟩ := T.card_le_indexValue hα hJ hn he hψ hψα
    (d := fun i : ↥𝒞.support => 𝒞 (i : Set (ℝ × M)))
    (fun i hi => hreg _ (T.isCurve i) (T.not_isOrbitCylinder hi) _ (T.hasCurveIndex hi))
    (fun i => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 i.2)) hc hq hp hm hn'
  have h3 {S : Set (ℝ × M)} (hS : S ∈ 𝒞.support) (hi : ⟨S, hS⟩ ∉ T.A) :
      S = univ ×ˢ T.Γ ⟨S, hS⟩ := (hu.image_eq ⟨S, hS⟩).symm.trans (T.image_eq hi)
  refine ⟨(Int.natCast_nonneg _).trans h1, fun hI S hS => ?_, fun hI => ?_⟩
  · have h4 : ⟨S, hS⟩ ∉ T.A := fun h => Finset.card_ne_zero_of_mem h (by lia)
    exact ⟨_, T.mem_reebOrbits h4, h3 hS h4⟩
  obtain ⟨i, hi⟩ : T.A.Nonempty := by
    by_contra! hA
    have h4 : p = m := Finsupp.ext fun g => by
      rw [hp, hm, T.sum_ends_eq hα hJ, T.sum_ends_eq hα hJ, hA]
      simp
    have h5 : ∀ i, c i = 0 := fun i => by
      have hi : i ∉ T.A := by simp [hA]
      exact (hc i).eq_zero hα hJ hψ hψα (T.isFrameOn hα hJ hi) (T.image_eq hi)
    have h6 : ∀ i j, q i j = 0 := fun i j => by
      have hi : i ∉ T.A := by simp [hA]
      have hj : j ∉ T.A := by simp [hA]
      exact (hq i j).eq_zero hα he (T.mem_reebOrbits hi) (T.mem_reebOrbits hj)
        (T.isFrameOn hα hJ hj) (T.image_eq hi) (T.image_eq hj)
    simp [indexValue, h4, h5, h6] at hI
  obtain ⟨h4, h5, h6, h7, h8, -⟩ := h2 hI.le i hi
  refine ⟨u i, T.isCurve i, T.not_isOrbitCylinder hi, (congrArg 𝒞 (hu.image_eq i)).trans h5,
    h6 ▸ T.hasCurveIndex hi, (T.isCurve i).injOn_map h8 hα hJ (fun _ => T.mem_iff hi)
      (fun _ => T.hasContactOrder hi) he, (T.isCurve i).forall_curveDeriv_ne_zero h8 hα hJ
        (fun _ => T.mem_iff hi) (fun _ => T.hasContactOrder hi), fun S hS => ?_⟩
  by_cases hj : (⟨S, hS⟩ : ↥𝒞.support) ∈ T.A
  · rw [h4, Finset.mem_singleton] at hj
    exact Or.inl (by rw [hu.image_eq i, ← hj])
  · have h9 := h7 _ hj
    rw [hu.image_eq ⟨S, hS⟩] at h9
    exact Or.inr ⟨_, T.mem_reebOrbits hj, h3 hS hj, h9⟩

end EmbeddedContact
