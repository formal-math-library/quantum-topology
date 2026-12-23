/-
The components of holomorphic currents of index one.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Inequality
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders

/-!
# Holomorphic currents of index one

For a regular structure a holomorphic current of index one consists of one embedded curve, with
multiplicity one, and of cylinders over closed orbits, which the curve does not meet. So the orbit
sets at its ends are those of the curve, with the orbits of the cylinders added.

## Main results

* `EmbeddedContact.HasECHIndex.exists_eq_add`: the curve and the cylinders.
* `EmbeddedContact.HasECHIndex.exists_eq_single_add`: the same for a given component.
* `EmbeddedContact.HasECHIndex.eq_add`: the orbit sets at the ends.
-/

open Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M} {P N p m q : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}

omit [T2Space M] [CompactSpace M] in
/-- The orbit sets at the ends of a map. -/
theorem Parametrisation.exists_hasEnds (h : ∀ z ∈ u.punctures, ∃ σ C k, u.IsEnd α z σ C k) :
    ∃ P N, u.HasEnds α P N := by
  choose! σ C k h using h
  exact ⟨_, _, σ, C, k, h, rfl, rfl⟩

/-- **Currents of index one** consist of one curve, with multiplicity one, and cylinders over closed
orbits, which it does not meet. -/
theorem HasECHIndex.exists_eq_add (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (h : HasECHIndex α J p m 𝒞 1) :
    ∃ (u : Parametrisation M) (P N q : Set M →₀ ℕ), u.IsCurve α J ∧ ¬ IsOrbitCylinder α u ∧
      u.HasEnds α P N ∧ InjOn u.map u.interior ∧ (∀ z ∈ u.interior, curveDeriv u z ≠ 0) ∧
      IsOrbitSet α q ∧ (∀ C ∈ q.support, Disjoint (univ ×ˢ C) u.image) ∧
      𝒞 = .single u.image 1 + cylinderCurrent q ∧ p = P + q ∧ m = N + q := by
  obtain ⟨u, hu, hu0, hu1, -, hinj, himm, hd⟩ := (h.nonneg_and_eq_one hα hn he hreg).2.2 rfl
  obtain ⟨hJ, ψ, -, -, v, ⟨hv, hvi, P, N, hPN, hp, hm⟩, -⟩ := h
  let k₀ : ↥𝒞.support := ⟨u.image, by simp [hu1]⟩
  have h1 (k : ↥𝒞.support) (hk : k ≠ k₀) := (hd k k.2).resolve_left fun h => hk (Subtype.ext h)
  choose! C hC hCk hCd using h1
  obtain ⟨q, hq, h2, h3, h4⟩ := exists_eq_single_add_of_forall_ne (k₀ := k₀) hu1 fun k hk =>
    ⟨hCk k hk, (hPN k).unique (((hv k).isTamedCurve hα hJ).hasEnds_of_image_eq hα
      (isTamedStructure_complexStructure hα hJ) (hC k hk) ((hvi k).trans (hCk k hk)))⟩
  obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα hJ (hv k₀) hu (hvi k₀)
  refine ⟨u, P k₀, N k₀, q, hu, hu0, hφ.hasEnds (hPN k₀), hinj, himm, fun D hD => ?_,
    fun D hD => ?_, h2, hp.trans h3, hm.trans h4⟩
  · obtain ⟨k, hk, rfl⟩ := hq D hD
    exact hC k hk
  · obtain ⟨k, hk, rfl⟩ := hq D hD
    exact hCk k hk ▸ hCd k hk

/-- **A component of a current of index one** that is no cylinder. -/
theorem HasECHIndex.exists_eq_single_add (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) {p m : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
    (h : HasECHIndex α J p m 𝒟 1) (hu : ¬ IsOrbitCylinder α u) (hu𝒟 : 𝒟 u.image ≠ 0) :
    ∃ q, 𝒟 = .single u.image 1 + cylinderCurrent q := by
  obtain ⟨w, -, -, q, -, -, -, -, -, hq, -, rfl, -, -⟩ := h.exists_eq_add hα hn he hreg
  refine ⟨q, ?_⟩
  suffices w.image = u.image by rw [this]
  by_contra h2
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h2), zero_add] at hu𝒟
  classical
  obtain ⟨C, hC, h5⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.2 hu𝒟))
  exact hu ⟨C, hq C hC, h5.symm⟩

/-- **The ends of a current of index one** are those of its curve and of the cylinders. -/
theorem HasECHIndex.eq_add (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hu : u.IsCurve α J) (hu0 : ¬ IsOrbitCylinder α u)
    (hPN : u.HasEnds α P N) (h : HasECHIndex α J p m (.single u.image 1 + cylinderCurrent q) 1) :
    InjOn u.map u.interior ∧ IsOrbitSet α q ∧ (∀ C ∈ q.support, Disjoint (univ ×ˢ C) u.image) ∧
      p = P + q ∧ m = N + q := by
  obtain ⟨w, P', N', q', hw, -, hw', hinj, -, hq', hd, h1, rfl, rfl⟩ :=
    h.exists_eq_add hα hn he hreg
  have hwu : w.image = u.image := by
    by_contra h2
    have h3 := DFunLike.congr_fun h1 u.image
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Ne.symm h2), zero_add] at h3
    have h4 : u.image ∈ (cylinderCurrent q').support := by
      rw [Finsupp.mem_support_iff, ← h3]
      exact (Nat.add_pos_left one_pos _).ne'
    classical
    obtain ⟨C, hC, h5⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h4)
    exact hu0 ⟨C, hq' C hC, h5.symm⟩
  obtain rfl : q = q' := cylinderCurrent_injective (add_left_cancel (hwu ▸ h1))
  obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα h.1 hw hu hwu
  obtain ⟨rfl, rfl⟩ := Parametrisation.HasEnds.unique (hφ.hasEnds hw') hPN
  refine ⟨fun z hz z' hz' h2 => φ.symm.injective (hinj ((hφ.mem_interior_iff z).2 hz)
    ((hφ.mem_interior_iff z').2 hz') ?_), hq', hwu ▸ hd, rfl, rfl⟩
  rw [← hφ.map_eq_symm hz, ← hφ.map_eq_symm hz', h2]

end EmbeddedContact
