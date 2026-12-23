/-
The first page of the spectral sequence of a complex filtered by a height of generators.
-/
import Canon.Homology.SpectralSequence
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.Homology.PageHomology
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The spectral sequence of a height of generators

Let a differential `d` on the space spanned by a set `X` of generators not lower a height
`h : X → ℤ`, and filter by `F q = ⟨x | q ≤ h x⟩`.

* `pageOneEquiv`: the term `E₁^q` is the homology of the generators of height `q` with the part of
  `d` that keeps the height.
* `pageOneEquiv_pageDifferential`: the differential `d₁` is induced by the part of `d` that
  raises the height by one.
* `converges_height`: a height with finitely many values gives a spectral sequence converging to
  the homology of `d`.

For an iterated mapping cone the height is the number of ones of a vertex of the cube.
-/

namespace FloerAnalysis.HeightPage

open HeegaardFloer Finsupp FilteredComplex

variable {X : Type*} (h : X → ℤ)

/-- The step `q` of the filtration by the height. -/
noncomputable abbrev step (q : ℤ) : Submodule (ZMod 2) (X →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x | q ≤ h x}

/-- The part of height `q` of an element. -/
noncomputable def restrict (q : ℤ) : (X →₀ ZMod 2) →ₗ[ZMod 2] ({x // h x = q} →₀ ZMod 2) :=
  lsubtypeDomain {x | h x = q}

/-- The component of `d` from the generators of height `q` to those of height `r`. -/
noncomputable def block (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (q r : ℤ) :
    ({x // h x = q} →₀ ZMod 2) →ₗ[ZMod 2] ({x // h x = r} →₀ ZMod 2) :=
  restrict h r ∘ₗ d ∘ₗ lmapDomain (ZMod 2) (ZMod 2) Subtype.val

variable {h}

/-- The component on an element: embed, apply `d`, restrict. -/
theorem block_apply (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (q r : ℤ)
    (v : {x // h x = q} →₀ ZMod 2) (y : {x // h x = r}) :
    block h d q r v y = d (Finsupp.mapDomain Subtype.val v) y :=
  rfl

/-- An element with support of height `q` lies in the step `q`. -/
theorem mapDomain_mem_step {q : ℤ} (v : {x // h x = q} →₀ ZMod 2) :
    Finsupp.mapDomain Subtype.val v ∈ step h q := by
  rw [Finsupp.mem_supported']
  intro x hx
  exact Finsupp.mapDomain_of_notMem_range v x fun ⟨⟨y, hy⟩, hyx⟩ =>
    hx (le_of_eq (hyx ▸ hy : h x = q).symm)

/-- An element of the step `q` differs from its part of height `q` by one of the step `q + 1`. -/
theorem sub_restrict_mem_step {q : ℤ} {z : X →₀ ZMod 2} (hz : z ∈ step h q) :
    z - Finsupp.mapDomain Subtype.val (restrict h q z) ∈ step h (q + 1) := by
  rw [Finsupp.mem_supported'] at hz ⊢
  intro x hx
  rw [Finsupp.sub_apply, sub_eq_zero]
  by_cases hxq : h x = q
  · exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective (restrict h q z)
      ⟨x, hxq⟩).symm
  · rw [Finsupp.mapDomain_of_notMem_range (f := Subtype.val) (restrict h q z) x
      (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hxq hy)]
    exact hz x fun (hle : q ≤ h x) => hx (show q + 1 ≤ h x by omega)

/-- The part of height `q` of an element of the step `q + 1` vanishes. -/
theorem restrict_eq_zero {q r : ℤ} (hr : q < r) {z : X →₀ ZMod 2} (hz : z ∈ step h r) :
    restrict h q z = 0 := by
  rw [Finsupp.mem_supported'] at hz
  refine Finsupp.ext fun x => hz x.1 fun hle => ?_
  have hx : h x.1 = q := x.2
  have hle' : r ≤ h x.1 := hle
  omega

/-- An element of the step `q` whose part of height `q` vanishes lies in the step `q + 1`. -/
theorem mem_step_succ {q : ℤ} {z : X →₀ ZMod 2} (hz : z ∈ step h q)
    (h0 : restrict h q z = 0) : z ∈ step h (q + 1) := by
  have h1 := sub_restrict_mem_step hz
  rwa [h0, Finsupp.mapDomain_zero, sub_zero] at h1

variable {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} (hd : d ∘ₗ d = 0)
  (hh : ∀ q, step h q ≤ (step h q).comap d)
include hh

/-- The part of height `q` of `d z` depends only on that of `z`, for `z` in the step `q`. -/
theorem restrict_apply {q : ℤ} {z : X →₀ ZMod 2} (hz : z ∈ step h q) :
    restrict h q (d z) =
      block h d q q (restrict h q z) := by
  have h1 := restrict_eq_zero (lt_add_one q) (hh (q + 1) (sub_restrict_mem_step hz))
  rw [map_sub, map_sub, sub_eq_zero] at h1
  exact h1

/-- The cycles of height `q` up to the next step are those whose part of height `q` is a cycle. -/
theorem mem_cycles_one_iff {q : ℤ} {z : X →₀ ZMod 2} :
    z ∈ cycles d (step h) (step h) 1 q ↔
      z ∈ step h q ∧ block h d q q (restrict h q z) = 0 := by
  constructor
  · rintro ⟨hz, hdz⟩
    exact ⟨hz, by rw [← restrict_apply hh hz]; exact restrict_eq_zero (lt_add_one q) hdz⟩
  · rintro ⟨hz, h0⟩
    exact ⟨hz, mem_step_succ (hh q hz) (by rw [restrict_apply hh hz, h0])⟩

/-- The denominator of `E₁^q`: elements whose part of height `q` is a boundary of that height. -/
theorem mem_boundaries_one_iff {q : ℤ} {z : X →₀ ZMod 2} (hz : z ∈ step h q) :
    z ∈ boundaries d d (step h) (step h) (step h) 1 q ↔
      restrict h q z ∈ LinearMap.range (block h d q q) := by
  constructor
  · intro hm
    obtain ⟨u, hu, v, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hm
    have hw' : w ∈ step h q := by simpa [cycles] using hw.1
    exact ⟨restrict h q w,
      by rw [map_add, restrict_eq_zero (lt_add_one q) hu.1, zero_add, restrict_apply hh hw']⟩
  · rintro ⟨w, hw⟩
    have hm := mapDomain_mem_step w
    have hdm := hh q hm
    refine Submodule.mem_sup.2 ⟨z - d (Finsupp.mapDomain Subtype.val w), ⟨?_, ?_⟩,
      d (Finsupp.mapDomain Subtype.val w), ⟨_, ⟨?_, ?_⟩, rfl⟩, sub_add_cancel _ _⟩
    · refine mem_step_succ (sub_mem hz hdm) ?_
      rw [map_sub, sub_eq_zero, ← hw]
      rfl
    · have h1 : z - d (Finsupp.mapDomain Subtype.val w) ∈ step h (q + 1) := by
        refine mem_step_succ (sub_mem hz hdm) ?_
        rw [map_sub, sub_eq_zero, ← hw]
        rfl
      simpa [cycles] using hh (q + 1) h1
    · simpa [cycles] using hm
    · simpa [cycles] using hdm

variable (h d) in
/-- The map from `Z₁^q` to the cycles of height `q`. -/
noncomputable def toPieceCycles (q : ℤ) :
    ↥(cycles d (step h) (step h) 1 q) →ₗ[ZMod 2] ↥(LinearMap.ker (block h d q q)) :=
  ((restrict h q).domRestrict _).codRestrict _ fun z =>
    ((mem_cycles_one_iff hh).1 z.2).2

variable (h d) in
/-- The map that the restriction to the height `q` induces from `E₁^q`. -/
noncomputable def pageOneMap (q : ℤ) :
    page d d (step h) (step h) (step h) 1 q →ₗ[ZMod 2] differentialHomology (block h d q q) :=
  Submodule.mapQ _ _ (toPieceCycles h d hh q) fun z hz =>
    (mem_boundaries_one_iff hh z.2.1).1 hz

/-- The restriction to the height `q` is bijective from `E₁^q` to the homology of that height. -/
theorem pageOneMap_bijective (q : ℤ) : Function.Bijective (pageOneMap h d hh q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hx' : restrict h q (z : X →₀ ZMod 2) ∈
        LinearMap.range (block h d q q) := homologyMk_eq_zero_iff.1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_boundaries_one_iff hh z.2.1).2 hx')
  · obtain ⟨⟨v, hv⟩, rfl⟩ := homologyMk_surjective _ y
    have hr : restrict h q (Finsupp.mapDomain Subtype.val v) = v :=
      Finsupp.ext fun a => Finsupp.mapDomain_apply Subtype.val_injective v a
    refine ⟨Submodule.Quotient.mk ⟨Finsupp.mapDomain Subtype.val v,
      (mem_cycles_one_iff hh).2 ⟨mapDomain_mem_step v, ?_⟩⟩, ?_⟩
    · rw [hr]; exact hv
    · exact congrArg (homologyMk _) (Subtype.ext hr)

variable (h d) in
/-- The term `E₁^q` is the homology of the generators of height `q`. -/
noncomputable def pageOneEquiv (q : ℤ) :
    page d d (step h) (step h) (step h) 1 q ≃ₗ[ZMod 2] differentialHomology (block h d q q) :=
  LinearEquiv.ofBijective (pageOneMap h d hh q) (pageOneMap_bijective hh q)

include hd in
/-- The part of `d` that raises the height by one commutes with the parts that keep it. -/
theorem block_succ_comm (q : ℤ) :
    block h d q (q + 1) ∘ₗ block h d q q =
      block h d (q + 1) (q + 1) ∘ₗ block h d q (q + 1) := by
  refine LinearMap.ext fun v => ?_
  set z := Finsupp.mapDomain Subtype.val v with hz_def
  have hz : z ∈ step h q := mapDomain_mem_step v
  set w := Finsupp.mapDomain Subtype.val (restrict h q (d z)) with hw_def
  have hr : d z - w ∈ step h (q + 1) := sub_restrict_mem_step (hh q hz)
  have hdd : d (d z) = 0 := LinearMap.congr_fun hd z
  have hw0 : restrict h (q + 1) w = 0 := Finsupp.ext fun y =>
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨a, ha⟩, hay⟩ => by
      have hy : h y.1 = q + 1 := y.2
      have ha' : h a = q := ha
      simp only at hay
      rw [← hay, ha'] at hy
      omega
  have h1 := restrict_apply hh hr
  rw [map_sub d, hdd, zero_sub, map_neg, map_sub (restrict h _), hw0, sub_zero,
    ZModModule.neg_eq_self] at h1
  exact h1

/-- The differential `d₁` is induced by the part of `d` that raises the height by one. -/
theorem pageOneEquiv_pageDifferential (q : ℤ)
    (x : page d d (step h) (step h) (step h) 1 q) :
    pageOneEquiv h d hh (q + 1)
        (pageDifferential d d d (step h) (step h) (step h) (step h) hd hd 1 q x) =
      homologyMap (block h d q (q + 1)) (block_succ_comm hd hh q) (pageOneEquiv h d hh q x) := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨hzq, hzc⟩ := (mem_cycles_one_iff hh).1 hz
  set w := Finsupp.mapDomain Subtype.val (restrict h q z) with hw_def
  have hr : z - w ∈ step h (q + 1) := sub_restrict_mem_step hzq
  refine homologyMk_eq_iff.2 ⟨restrict h (q + 1) (z - w), ?_⟩
  rw [← restrict_apply hh hr, map_sub d, map_sub]
  rfl

include hd in
/-- A height with values in `[a, b)` gives a spectral sequence converging to the homology. -/
theorem converges_height {a b : ℤ} (hab : ∀ x, a ≤ h x ∧ h x < b) :
    Converges d d (step h) (step h) (step h) := by
  have hmono : ∀ q, step h (q + 1) ≤ step h q := fun q =>
    Finsupp.supported_mono fun x (hx : q + 1 ≤ h x) => show q ≤ h x by omega
  have htop : ∀ p ≤ a, step h p = ⊤ := fun p hp => by
    rw [eq_top_iff]
    intro z _
    rw [Finsupp.mem_supported']
    intro x hx
    exact absurd (show p ≤ h x from hp.trans (hab x).1) hx
  refine converges_of_bounded d d _ _ _ hd hmono hmono hmono hh hh (p₀ := a) (p₁ := b)
    (fun p hp => by rw [htop p hp, htop a le_rfl]) ?_ fun p => ?_
  · rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    refine Finsupp.ext fun x => (Finsupp.mem_supported' _ _).1 hz x ?_
    exact fun (hle : b ≤ h x) => by have := (hab x).2; omega
  · rintro z ⟨-, w, rfl⟩
    exact ⟨w, by rw [htop a le_rfl]; exact Submodule.mem_top, rfl⟩

end FloerAnalysis.HeightPage
