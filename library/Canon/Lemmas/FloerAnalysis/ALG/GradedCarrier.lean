/-
A complex equivalent to one without differential and with one grading.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.Lemmas.Homology.HomogeneousClasses
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carriers of the homology

Let a relatively graded complex be equivalent to one with zero differential whose relative
degrees are the differences of one integer function.  The generators related to those of the
carrier span, closed under having a relative degree, a set on which one function again gives all
relative degrees; and the homology, degree by degree, is that of the carrier.

## Main definitions

* `FloerAnalysis.chainEquiv`: functions on a finite set of names of generators as chains.
* `FloerAnalysis.partialDegree`: a degree defined on a set of generators.

## Main results

* `FloerAnalysis.exists_carried_class`: the set, its grading and the equivalence.
-/

open Function

namespace FloerAnalysis

/-- The functions on a finite set of names of the generators as chains. -/
noncomputable def chainEquiv {X G : Type*} [Finite X] (e : X ≃ G) :
    (X → ZMod 2) ≃ₗ[ZMod 2] (G →₀ ZMod 2) :=
  (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) X).symm.trans (Finsupp.domLCongr e)

@[simp] theorem chainEquiv_apply {X G : Type*} [Finite X] (e : X ≃ G) (v : X → ZMod 2) (x : X) :
    chainEquiv e v (e x) = v x := by
  simp [chainEquiv]

@[simp] theorem chainEquiv_symm_apply {X G : Type*} [Finite X] (e : X ≃ G) (v : G →₀ ZMod 2)
    (x : X) : (chainEquiv e).symm v x = v (e x) := by
  conv_rhs => rw [← (chainEquiv e).apply_symm_apply v, chainEquiv_apply]

/-- A value of the image of a chain comes from the image of one of its generators. -/
theorem exists_mem_support_single {Y Z : Type*} (k : (Y →₀ ZMod 2) →ₗ[ZMod 2] (Z →₀ ZMod 2))
    (v : Y →₀ ZMod 2) (z : Z) (hz : k v z ≠ 0) :
    ∃ y, v y ≠ 0 ∧ z ∈ (k (Finsupp.single y 1)).support := by
  rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply] at hz
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  refine ⟨y, Finsupp.mem_support_iff.1 hy, Finsupp.mem_support_iff.2 fun h0 => hne ?_⟩
  rw [← mul_one (v y), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, h0,
    smul_zero]

open Classical in
/-- A degree that is defined on the generators of a set only. -/
noncomputable def partialDegree {X : Type*} (T : Set X) (gr : X → ℤ) (x : X) : Option ℤ :=
  if x ∈ T then some (gr x) else none

theorem partialDegree_eq_some {X : Type*} {T : Set X} {gr : X → ℤ} {x : X} {j : ℤ} :
    partialDegree T gr x = some j ↔ x ∈ T ∧ gr x = j := by
  by_cases h : x ∈ T <;> simp [partialDegree, h]

theorem partialDegree_eq_none {X : Type*} {T : Set X} {gr : X → ℤ} {x : X} :
    partialDegree T gr x = none ↔ x ∉ T := by
  by_cases h : x ∈ T <;> simp [partialDegree, h]

open Cancellation in
/-- **The carried class**: in a complex equivalent to a carrier without differential some set
closed under having a relative degree has one integer function for all degrees, and the homology
degree by degree is that of the carrier. -/
theorem exists_carried_class {G G' X Γ : Type*} [Fintype G] [Fintype X] [Preorder Γ]
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop} {A : G → Γ}
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {A' : G' → Γ}
    (he : AreFilteredHomotopyEquivalent d deg A d' deg' A') (hd : d = 0) {gr : G → ℤ}
    (hgr : ∀ x y m, deg x y m ↔ m = gr x - gr y) (e : X ≃ G')
    {δ : (X → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2)}
    (hδ : ∀ v, d' (chainEquiv e v) = chainEquiv e (δ v)) :
    ∃ (T : Set G') (gr' : G' → ℤ),
      (∀ x ∈ T, ∀ y ∈ T, ∀ m, deg' x y m ↔ m = gr' x - gr' y) ∧
      (∀ x y m, deg' x y m → (x ∈ T ↔ y ∈ T)) ∧
      HomologyEquivOver (0 : (G → ZMod 2) →ₗ[ZMod 2] (G → ZMod 2)) (fun x => some (gr x))
        Empty.elim δ (fun x => partialDegree T gr' (e x)) Empty.elim := by
  classical
  obtain ⟨-, h', f, g, h, hh, R, hf, hg, hR, -, -, hfd, hgd, hgf, hfg⟩ := he
  -- the class and its grading
  let P : G' → Prop := fun y => ∃ x x', R x x' ∧ ∃ m, deg' x' y m
  let gr' : G' → ℤ := fun y =>
    if hy : P y then gr hy.choose - hy.choose_spec.choose_spec.2.choose else 0
  have hgr' : ∀ {y} (x x' m), R x x' → deg' x' y m → gr' y = gr x - m := by
    intro y x x' m hx hm
    have hy : P y := ⟨x, x', hx, m, hm⟩
    have h1 := hy.choose_spec.choose_spec
    have h2 := h1.2.choose_spec
    simp only [gr', dif_pos hy]
    have := (hgr _ _ _).1 ((hR _ _ _ _ _ h1.1 hx).2
      (h'.deg_add _ _ _ _ _ h2 (h'.deg_symm _ _ _ hm)))
    linarith
  have hRP : ∀ {x y}, R x y → P y ∧ gr' y = gr x := fun {x y} hxy =>
    ⟨⟨x, y, hxy, 0, h'.deg_self y⟩, by rw [hgr' x y 0 hxy (h'.deg_self y), sub_zero]⟩
  refine ⟨{y | P y}, gr', fun y hy z hz n => ?_, fun y z n hn => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, x', hx, m, hm⟩ := hy
    obtain ⟨u, u', hu, l, hl⟩ := hz
    rw [hgr' x x' m hx hm, hgr' u u' l hu hl]
    refine ⟨fun h0 => ?_, ?_⟩
    · have := (hgr _ _ _).1 ((hR x x' u u' _ hx hu).2
        (h'.deg_add _ _ _ _ _ (h'.deg_add _ _ _ _ _ hm h0) (h'.deg_symm _ _ _ hl)))
      linarith
    · rintro rfl
      have := h'.deg_add _ _ _ _ _ (h'.deg_add _ _ _ _ _ (h'.deg_symm _ _ _ hm)
        ((hR x x' u u' _ hx hu).1 ((hgr _ _ _).2 rfl))) hl
      convert this using 1
      ring
  · rintro ⟨x, x', hx, m, hm⟩
    exact ⟨x, x', hx, m + n, h'.deg_add _ _ _ _ _ hm hn⟩
  · rintro ⟨x, x', hx, m, hm⟩
    exact ⟨x, x', hx, m + -n, h'.deg_add _ _ _ _ _ hm (h'.deg_symm _ _ _ hn)⟩
  -- the two maps, on functions
  let Φ := chainEquiv (Equiv.refl G)
  let F : (G → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
    (chainEquiv e).symm.toLinearMap ∘ₗ f ∘ₗ Φ.toLinearMap
  let B : (X → ZMod 2) →ₗ[ZMod 2] (G → ZMod 2) :=
    Φ.symm.toLinearMap ∘ₗ g ∘ₗ (chainEquiv e).toLinearMap
  have hfd' : ∀ v, d' (f v) = 0 := fun v => by
    have := LinearMap.congr_fun hfd v
    rw [hd] at this
    simpa using this.symm
  refine ⟨F, B, fun v => ?_, fun v => ?_, fun v _ => ?_, fun v hv => ?_, fun γ v hv x hx => ?_,
    fun γ v hv x hx => ?_, fun j => j.elim⟩
  · rw [LinearMap.zero_apply, map_zero]
    apply (chainEquiv e).injective
    rw [map_zero, ← hδ]
    simp [F, hfd']
  · have := LinearMap.congr_fun hgd (chainEquiv e v)
    rw [hd] at this
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this ⊢
    simp [B, ← hδ, this]
  · have := LinearMap.congr_fun hgf (Φ v)
    rw [hd] at this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply, map_zero,
      add_zero, LinearMap.sub_apply, LinearMap.id_apply] at this
    rw [LinearMap.range_zero, Submodule.mem_bot]
    apply Φ.injective
    rw [map_sub, map_zero, this]
    simp [F, B]
  · refine ⟨(chainEquiv e).symm (hh (chainEquiv e v)), ?_⟩
    apply (chainEquiv e).injective
    have := LinearMap.congr_fun hfg (chainEquiv e v)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at this
    rw [show d' (chainEquiv e v) = 0 by rw [hδ, hv, map_zero], map_zero, add_zero] at this
    rw [← hδ, LinearEquiv.apply_symm_apply, this]
    simp [F, B]
  · obtain ⟨u, hu, hmem⟩ := exists_mem_support_single f (Φ v) (e x) (by
      simpa [F] using hx)
    obtain ⟨hP, hgrx⟩ := hRP (hf u _ hmem).1
    have hu' := hv u (by simpa [Φ, chainEquiv] using hu)
    rw [← hu']
    exact partialDegree_eq_some.2 ⟨hP, hgrx⟩
  · obtain ⟨u, hu, hmem⟩ := exists_mem_support_single g (chainEquiv e v) x (by simpa [B, Φ] using hx)
    obtain ⟨hP, hgrx⟩ := hRP (hg u _ hmem).1
    obtain ⟨u, rfl⟩ := e.surjective u
    have hu' := hv u (by simpa using hu)
    rw [← hu']
    have hdeg : partialDegree {y | P y} gr' (e u) = some (gr x) :=
      partialDegree_eq_some.2 ⟨hP, hgrx⟩
    exact hdeg.symm

end FloerAnalysis
