/-
The Euler characteristic of grid homology with any number of marked columns on every component.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.EulerPolynomial
import Canon.Lemmas.ComparisonTheorems.LinkGrading.KnotPolynomial
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.GridEulerChar
import Canon.Lemmas.Grid.PresentationExists

/-!
# The Euler characteristic of grid homology and the Alexander polynomial of a link

Let a grid diagram present a link with `r ≥ 1` components, and set to zero the variables of `k_j`
columns of the component number `j`, at least one for every `j`.  The graded Euler characteristic
of grid homology is then, up to sign, the product of the `(1 - t_j⁻¹)^(k_j - 1)` with the
symmetrised Alexander polynomial of the link if `r = 1`, and with the product of this polynomial
and the `t_j^(1/2) - t_j^(-1/2)` if `r > 1` (Manolescu, Ozsváth, Szabó and Thurston, Section 6).

## Main results

* `ComparisonTheorems.LinkGrading.exists_isSymmetrizedAlexanderPolynomial`: the polynomial exists.
* `ComparisonTheorems.LinkGrading.exists_mapDomain_gradedEulerChar_eq`: the Euler characteristic.
* `ComparisonTheorems.LinkGrading.exists_gradedEulerChar_eq_smul_eulerPolynomial`: the same for a bigraded
  vector space that is grid homology.
-/

open scoped Manifold
open AddMonoidAlgebra

namespace ComparisonTheorems.LinkGrading

variable {r n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
  {G : Grid.Diagram n} {start : Fin r → Fin n}

/-- **Every link of the 3-sphere with at least one component has a symmetrised Alexander
polynomial.** -/
theorem exists_isSymmetrizedAlexanderPolynomial (hr : 1 ≤ r)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r) :
    ∃ Δ : AddMonoidAlgebra ℤ (Fin r → ℚ), L.IsSymmetrizedAlexanderPolynomial Δ := by
  obtain ⟨n, G, -, start, hG⟩ := Grid.Diagram.exists_presents_of_smooth hr L
  have hS : Grid.IsSignFunction (ZMod 2) (fun _ : Grid.EmptyRectB n => (1 : ℤˣ)) := Or.inl rfl
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨_, isSymmetrizedAlexanderPolynomial_mapDomain_normalized
      (isNormalizedAlexanderPolynomial_gradedEulerChar hG hS)⟩
  · exact (exists_gradedEulerChar_eq_smul_prod_mul hr hG hS).1

/-- **One marked column on every component**: the Euler characteristic of the hat version of grid
homology of a link with at least one component, up to sign. -/
theorem exists_mapDomain_gradedEulerChar_image_start (hr : 1 ≤ r) (hG : G.PresentsAt start L)
    {Δ : AddMonoidAlgebra ℤ (Fin r → ℚ)} (hΔ : L.IsSymmetrizedAlexanderPolynomial Δ) :
    ∃ ε : ℤˣ, mapDomain (fun (s : G.Component → ℚ) (j : Fin r) => s (G.comp (start j)))
        (Module.gradedEulerChar (ZMod 2) fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) d s) =
      (ε : ℤ) • (if r = 1 then Δ else
        (∏ j : Fin r, (single (Pi.single j (1 / 2 : ℚ)) (1 : ℤ) -
          single (Pi.single j (-1 / 2 : ℚ)) (1 : ℤ))) * Δ) := by
  have hS : Grid.IsSignFunction (ZMod 2) (fun _ : Grid.EmptyRectB n => (1 : ℤˣ)) := Or.inl rfl
  rcases hr.eq_or_lt with rfl | hr
  · obtain ⟨ε, hε⟩ := exists_eq_smul_mapDomain_normalized
      (isNormalizedAlexanderPolynomial_gradedEulerChar hG hS) hΔ
    exact ⟨ε, (mapDomain_regrade_gradedEulerChar_int hG hS _).trans
      (hε.trans (by rw [if_pos rfl]))⟩
  · rw [if_neg hr.ne']
    exact (exists_gradedEulerChar_eq_smul_prod_mul hr hG hS).2 Δ hΔ

/-- **Any number of marked columns on every component**: for `k_j ≥ 1` marked columns on the
component number `j` the Euler characteristic of grid homology has the further factors
`(1 - t_j⁻¹)^(k_j - 1)`. -/
theorem exists_mapDomain_gradedEulerChar_eq (hr : 1 ≤ r) (hG : G.PresentsAt start L)
    {Δ : AddMonoidAlgebra ℤ (Fin r → ℚ)} (hΔ : L.IsSymmetrizedAlexanderPolynomial Δ) {k : ℕ}
    {comp : Fin k → Fin r} (hcomp : Function.Surjective comp) {u : Fin k → Fin n}
    (hu : Function.Injective u) (huc : ∀ i, G.comp (u i) = G.comp (start (comp i))) :
    ∃ ε : ℤˣ, mapDomain (fun (s : G.Component → ℚ) (j : Fin r) => s (G.comp (start j)))
        (Module.gradedEulerChar (ZMod 2) fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d s) =
      (ε : ℤ) • eulerPolynomial comp Δ := by
  classical
  obtain ⟨ε, hε⟩ := exists_mapDomain_gradedEulerChar_image_start hr hG hΔ
  refine ⟨ε, ?_⟩
  rw [eulerPolynomial, ← mul_smul_comm, ← hε]
  have hS : Grid.IsSignFunction (ZMod 2) (fun _ : Grid.EmptyRectB n => (1 : ℤˣ)) := Or.inl rfl
  -- the factor of a component of the diagram
  set F : G.Component → AddMonoidAlgebra ℤ (G.Component → ℚ) := fun c =>
    1 - single (-(Pi.single c 1 : G.Component → ℚ)) (1 : ℤ) with hF
  have hF0 : ∀ c, F c ≠ 0 := fun c h => by
    have h1 := (single_left_inj (one_ne_zero (α := ℤ))).1 (sub_eq_zero.1 h)
    have h2 := congrFun h1 c
    norm_num at h2
  have hstart : Function.Injective start := fun i j h => hG.bijective.1 (congrArg G.comp h)
  -- the columns of `u` and those of `start` meet every component
  have hu' : ∀ c : G.Component, ∃ i ∈ Finset.univ.image u, G.comp i = c := fun c => by
    obtain ⟨j, rfl⟩ := hG.bijective.2 c
    obtain ⟨i, rfl⟩ := hcomp j
    exact ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i), huc i⟩
  have hs' : ∀ c : G.Component, ∃ i ∈ Finset.univ.image start, G.comp i = c := fun c => by
    obtain ⟨j, rfl⟩ := hG.bijective.2 c
    exact ⟨start j, Finset.mem_image_of_mem start (Finset.mem_univ j), rfl⟩
  have h1 := G.gradedEulerChar_gridHomology_mul_prod (ZMod 2) hS _ hu'
  have h2 := G.gradedEulerChar_gridHomology_mul_prod (ZMod 2) hS _ hs'
  set E : AddMonoidAlgebra ℤ (G.Component → ℚ) := ∏ j : Fin r, F (G.comp (start j)) ^
    ((Finset.univ.filter fun i => comp i = j).card - 1) with hE
  have hprod : ∏ i ∈ Finset.univ.image u, F (G.comp i) =
      E * ∏ i ∈ Finset.univ.image start, F (G.comp i) := by
    rw [Finset.prod_image hu.injOn, Finset.prod_image hstart.injOn, hE, ← Finset.prod_mul_distrib]
    simp only [huc]
    rw [← Finset.prod_fiberwise Finset.univ comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨i, hi⟩ := hcomp j
    have hpos : 0 < (Finset.univ.filter fun i => comp i = j).card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const,
      ← pow_succ, Nat.sub_add_cancel hpos]
  have hu1 := Finset.prod_compl_mul_prod (Finset.univ.image u) fun i => F (G.comp i)
  have hs1 := Finset.prod_compl_mul_prod (Finset.univ.image start) fun i => F (G.comp i)
  have hne : (∏ i ∈ (Finset.univ.image u)ᶜ, F (G.comp i)) *
      ∏ i ∈ Finset.univ.image start, F (G.comp i) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hF0 _)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hF0 _)
  have key : (Module.gradedEulerChar (ZMod 2) fun (d : ℤ) (s : G.Component → ℚ) =>
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d s) =
      E * Module.gradedEulerChar (ZMod 2) fun (d : ℤ) (s : G.Component → ℚ) =>
        G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) d s := by
    refine mul_right_cancel₀ hne ?_
    rw [← mul_assoc, h1, ← h2, mul_assoc, hs1, ← hu1, hprod]
    ring
  let e : G.Component ≃ Fin r := (Equiv.ofBijective _ hG.bijective).symm
  have he : ∀ j, e (G.comp (start j)) = j := fun j =>
    (Equiv.ofBijective _ hG.bijective).symm_apply_apply j
  have hEmap : mapDomainRingHom ℤ (G.regrade start) E = ∏ j : Fin r,
      (1 - single (Pi.single j (-1)) 1) ^ ((Finset.univ.filter fun i => comp i = j).card - 1) := by
    rw [hE, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hF, map_sub, map_one, Pi.single_neg]
    congr 2
    exact mapDomain_single.trans (by rw [map_neg, G.regrade_single start e he, he])
  rw [← hEmap]
  exact (congrArg (mapDomainRingHom ℤ (G.regrade start)) key).trans (map_mul _ _ _)

/-- **The Euler characteristic of a bigraded vector space that is grid homology**, with the gradings
indexed by the components of the link. -/
theorem exists_gradedEulerChar_eq_smul_eulerPolynomial (hr : 1 ≤ r) (hG : G.PresentsAt start L)
    {Δ : AddMonoidAlgebra ℤ (Fin r → ℚ)} (hΔ : L.IsSymmetrizedAlexanderPolynomial Δ) {k : ℕ}
    {comp : Fin k → Fin r} (hcomp : Function.Surjective comp) {u : Fin k → Fin n}
    (hu : Function.Injective u) (huc : ∀ i, G.comp (u i) = G.comp (start (comp i)))
    {H : ℤ → (Fin r → ℚ) → Type*} [∀ e s, AddCommGroup (H e s)] [∀ e s, Module (ZMod 2) (H e s)]
    (hH : ∀ (e : ℤ) (s : G.Component → ℚ), Nonempty (H e (fun j => s (G.comp (start j))) ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) e s)) :
    ∃ ε : ℤˣ, Module.gradedEulerChar (ZMod 2) H = (ε : ℤ) • eulerPolynomial comp Δ := by
  obtain ⟨ε, hε⟩ := exists_mapDomain_gradedEulerChar_eq hr hG hΔ hcomp hu huc
  let c : Fin r ≃ G.Component := Equiv.ofBijective _ hG.bijective
  refine ⟨ε, ?_⟩
  rw [← hε, ← Module.mapDomain_gradedEulerChar _ (Equiv.arrowCongr c (.refl ℚ)).symm.injective H
    fun e s hs => absurd ((Equiv.arrowCongr c (.refl ℚ)).symm.surjective s) hs]
  exact congrArg _ (Module.gradedEulerChar_congr _ _ fun e s => (hH e s).some.finrank_eq)

end ComparisonTheorems.LinkGrading
