import Canon.Algebra.Homology.SpectralSequence.Filtered
import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic.Sanity
import Canon.Algebra.Homology.SpectralSequence.Filtered.Widening.Agreement
import Canon.Lemmas.Homology.ConnectingMapRepresentative
import Mathlib.Data.Matrix.Basic

/-!
# Tests for the exact couple and the spectral sequence of a filtered chain complex

* The standard bigrading of the exact couple: `D¹_{p,q}` and `E¹_{p,q}` are the homology of
  `F_pA` and of `E⁰_pA` in total degree `p + q`; the second index is forced to be the
  complementary degree; in each bidegree the couple is the long exact homology sequence of
  `0 → F_{p-1}A → F_pA → E⁰_pA → 0`.
* The spectral sequence of the exact couple: `E¹` with `d¹` given on summands by the connecting
  map followed by the map induced by the quotient, the bigrading of the page `E^r`, the module
  `E` of the `(r - 1)`-fold derived couple, and the bidegree `(-r, r - 1)` of `d^r`.
* Examples: the filtration by degree of any chain complex over any ring (`E¹` lies on the line
  `q = 0`, where it is the complex itself with `d¹` its differential, and `d^r = 0` for
  `r ≥ 2`), and the cone of the identity of `ℤ` filtered by degree, whose spectral sequence has
  `E¹ ≠ 0` and `E² = 0`.
* Decreasing filtrations of cochain complexes: the filtration by degree, a growing family that
  is not one, the homological regrading and the regraded pages.
-/

noncomputable section

universe u

namespace ChainComplex.Filtration.Sanity

open CategoryTheory

open scoped DirectSum

section Algebra

variable {R : Type u} [Ring R]

/-- The summand of a direct sum at an index equal to `i` lies in the range of the inclusion of
the summand at `i`. -/
theorem lof_mem_range_lof {M : ℤ × ℤ → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)]
    {i i' : ℤ × ℤ} (h : i' = i) (z : M i') :
    DirectSum.lof R (ℤ × ℤ) M i' z ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ) M i) := by
  subst h
  exact LinearMap.mem_range_self _ z

/-- An element of the summand at `i'` whose image in the direct sum lies in the range of the
inclusion of another summand is zero. -/
theorem eq_zero_of_lof_mem_range_lof {M : ℤ × ℤ → Type u} [∀ x, AddCommGroup (M x)]
    [∀ x, Module R (M x)] {i i' : ℤ × ℤ} (h : i' ≠ i) (z : M i')
    (hz : DirectSum.lof R (ℤ × ℤ) M i' z ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ) M i)) :
    z = 0 := by
  obtain ⟨y, hy⟩ := hz
  have h1 := congrArg (fun f : ⨁ x, M x => f i') hy
  exact (DFinsupp.single_eq_same (i := i') (b := z)).symm.trans
    (h1.symm.trans (DFinsupp.single_eq_of_ne h))

/-- In an exact couple with `i = 0` the derived couple has `E' = 0`. -/
theorem subsingleton_derived_E_of_i_eq_zero (C : ExactCouple.{u, u} R) (h : C.i = 0) :
    Subsingleton C.derived.E := by
  have hD : ∀ d : C.derived.D, d = 0 := by
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show C.i.hom x = 0 by rw [h]; rfl)
  have key : ∀ e : C.derived.E, e = 0 := fun e => by
    obtain ⟨d, rfl⟩ := (C.derived.exact_jk e).1 (hD _)
    rw [hD d, map_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end Algebra

/-! ### The standard bigrading -/

section StandardBigrading

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- `D¹_{p,q} ≅ H_{p+q}(F_pA)`. -/
theorem nonempty_equiv_standardBigrading_gradeD (p q : ℤ) :
    Nonempty ((F.subcomplex p).homology (p + q) ≃ₗ[R] F.standardBigrading.gradeD (p, q)) :=
  ⟨F.standardBigradingEquivD p q⟩

/-- `E¹_{p,q} ≅ H_{p+q}(F_pA/F_{p-1}A)`. -/
theorem nonempty_equiv_standardBigrading_gradeE (p q : ℤ) :
    Nonempty ((F.gr p).homology (p + q) ≃ₗ[R] F.standardBigrading.gradeE (p, q)) :=
  ⟨F.standardBigradingEquivE p q⟩

/-- The bidegree of the summand `H_n(F_pA)` of `D` is `(p, n - p)`: the second index of the
standard bigrading is the complementary degree. -/
theorem mem_standardBigrading_gradeD_iff (p n : ℤ) (y : F.exactCouple.D) :
    y ∈ F.standardBigrading.gradeD (p, n - p) ↔
      ∃ x : (F.subcomplex p).homology n, DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n) x = y := by
  show y ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ)
    (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, p + (n - p))) ↔ _
  rw [show p + (n - p) = n by ring]
  rfl

/-- The bidegree of the summand `H_n(E⁰_pA)` of `E` is `(p, n - p)`. -/
theorem mem_standardBigrading_gradeE_iff (p n : ℤ) (y : F.exactCouple.E) :
    y ∈ F.standardBigrading.gradeE (p, n - p) ↔
      ∃ x : (F.gr p).homology n, DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n) x = y := by
  show y ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ)
    (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + (n - p))) ↔ _
  rw [show p + (n - p) = n by ring]
  rfl

/-- `im i_* = ker j_*` in each bidegree: the sequence `D¹_{p-1,q+1} → D¹_{p,q} → E¹_{p,q}` is
exact. -/
theorem standardBigrading_gradeD_inf_ker_j (p q : ℤ) :
    F.standardBigrading.gradeD (p, q) ⊓ LinearMap.ker F.exactCouple.j.hom =
      (F.standardBigrading.gradeD (p - 1, q + 1)).map F.exactCouple.i.hom := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n - p := ⟨p + q, by ring⟩
  rw [show ((p - 1, n - p + 1) : ℤ × ℤ) = (p - 1, n - (p - 1)) from Prod.ext rfl (by ring)]
  apply le_antisymm
  · rintro y ⟨hy, hj⟩
    obtain ⟨x, rfl⟩ := (mem_standardBigrading_gradeD_iff F p n y).1 hy
    have hj' := LinearMap.mem_ker.1 hj
    rw [F.exactCouple_j_eq_printedJ p n x] at hj'
    have hx : (F.printedJ p n).hom x = 0 := DirectSum.of_injective
      (β := fun z : ℤ × ℤ => ((F.gr z.1).homology z.2 : Type u)) (p, n)
      (hj'.trans (map_zero _).symm)
    obtain ⟨x', hx'⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((F.printed_shortExact p).homology_exact₂ n) x hx
    refine ⟨_, (mem_standardBigrading_gradeD_iff F (p - 1) n _).2 ⟨x', rfl⟩, ?_⟩
    rw [F.exactCouple_i_eq_printedI p n x']
    exact congrArg _ hx'
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, LinearMap.mem_ker.2 (F.exactCouple.exact_ij.apply_apply_eq_zero y)⟩
    have h := F.standardBigrading.map_i (p - 1, n - (p - 1)) (Submodule.mem_map_of_mem hy)
    rwa [show ((p - 1, n - (p - 1)) : ℤ × ℤ) + (1, -1) = (p, n - p) from
      Prod.ext (by simp) (by simp; ring)] at h

/-- `im j_* = ker k` in each bidegree: the sequence `D¹_{p,q} → E¹_{p,q} → D¹_{p-1,q}` is
exact. -/
theorem standardBigrading_gradeE_inf_ker_k (p q : ℤ) :
    F.standardBigrading.gradeE (p, q) ⊓ LinearMap.ker F.exactCouple.k.hom =
      (F.standardBigrading.gradeD (p, q)).map F.exactCouple.j.hom := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n - p := ⟨p + q, by ring⟩
  apply le_antisymm
  · rintro y ⟨hy, hk⟩
    obtain ⟨x, rfl⟩ := (mem_standardBigrading_gradeE_iff F p n y).1 hy
    have hk' := LinearMap.mem_ker.1 hk
    rw [F.exactCouple_k_eq_printedK p n x] at hk'
    have hx : (F.printedK p n).hom x = 0 := DirectSum.of_injective
      (β := fun z : ℤ × ℤ => ((F.subcomplex z.1).homology z.2 : Type u)) (p - 1, n - 1)
      (hk'.trans (map_zero _).symm)
    obtain ⟨x', hx'⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((F.printed_shortExact p).homology_exact₃ n (n - 1) (Int.sub_add_cancel n 1)) x hx
    refine ⟨_, (mem_standardBigrading_gradeD_iff F p n _).2 ⟨x', rfl⟩, ?_⟩
    rw [F.exactCouple_j_eq_printedJ p n x']
    exact congrArg _ hx'
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, LinearMap.mem_ker.2 (F.exactCouple.exact_jk.apply_apply_eq_zero y)⟩
    have h := F.standardBigrading.map_j (p, n - p) (Submodule.mem_map_of_mem hy)
    rwa [show ((p, n - p) : ℤ × ℤ) + (0, 0) = (p, n - p) from add_zero _] at h

/-- `im k = ker i_*` in each bidegree: the sequence `E¹_{p,q} → D¹_{p-1,q} → D¹_{p,q-1}` is
exact. -/
theorem standardBigrading_gradeD_inf_ker_i (p q : ℤ) :
    F.standardBigrading.gradeD (p - 1, q) ⊓ LinearMap.ker F.exactCouple.i.hom =
      (F.standardBigrading.gradeE (p, q)).map F.exactCouple.k.hom := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n - p := ⟨p + q, by ring⟩
  rw [show ((p - 1, n - p) : ℤ × ℤ) = (p - 1, n - 1 - (p - 1)) from Prod.ext rfl (by ring)]
  apply le_antisymm
  · rintro y ⟨hy, hi⟩
    obtain ⟨x, rfl⟩ := (mem_standardBigrading_gradeD_iff F (p - 1) (n - 1) y).1 hy
    have hi' := LinearMap.mem_ker.1 hi
    rw [F.exactCouple_i_eq_printedI p (n - 1) x] at hi'
    have hx : (F.printedI p (n - 1)).hom x = 0 := DirectSum.of_injective
      (β := fun z : ℤ × ℤ => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n - 1)
      (hi'.trans (map_zero _).symm)
    obtain ⟨x', hx'⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((F.printed_shortExact p).homology_exact₁ n (n - 1) (Int.sub_add_cancel n 1)) x hx
    refine ⟨_, (mem_standardBigrading_gradeE_iff F p n _).2 ⟨x', rfl⟩, ?_⟩
    rw [F.exactCouple_k_eq_printedK p n x']
    exact congrArg _ hx'
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, LinearMap.mem_ker.2 (F.exactCouple.exact_ki.apply_apply_eq_zero y)⟩
    have h := F.standardBigrading.map_k (p, n - p) (Submodule.mem_map_of_mem hy)
    rwa [show ((p, n - p) : ℤ × ℤ) + (-1, 0) = (p - 1, n - 1 - (p - 1)) from
      Prod.ext (by simp; ring) (by simp)] at h

/-- Indexing the summands of `D` and `E` by the filtration degree and the total degree is not a
standard bigrading when `E¹ ≠ 0`: the second index has to be the complementary degree. -/
theorem not_exists_standardBigrading_total_degree [Nontrivial F.exactCouple.E] :
    ¬ ∃ B : F.exactCouple.StandardBigrading,
      (∀ x, B.gradeD x = LinearMap.range (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) x)) ∧
      ∀ x, B.gradeE x = LinearMap.range (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.gr z.1).homology z.2 : Type u)) x) := by
  rintro ⟨B, hD, hE⟩
  have hi : F.exactCouple.i = 0 := by
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext R fun z => LinearMap.ext fun x => ?_)
    obtain ⟨p, n⟩ := z
    obtain ⟨p, rfl⟩ : ∃ p', p = p' - 1 := ⟨p + 1, by omega⟩
    show F.exactCouple.i.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p - 1, n) x) = 0
    have h0 : (DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
        (p - 1, n) x : F.exactCouple.D) ∈ B.gradeD (p - 1, n) :=
      (hD (p - 1, n)).ge ⟨x, rfl⟩
    have h := (hD _).le (B.map_i (p - 1, n) (Submodule.mem_map_of_mem h0))
    have e := F.exactCouple_i_eq_printedI p n x
    have h' : DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
        (p, n) ((F.printedI p n).hom x) ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ)
          (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) ((p - 1, n) + (1, -1))) :=
      e ▸ h
    exact e.trans ((congrArg _ (eq_zero_of_lof_mem_range_lof (fun h' => by
      have := congrArg Prod.snd h'; simp at this) _ h')).trans (map_zero _))
  have hk : F.exactCouple.k = 0 := by
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext R fun z => LinearMap.ext fun x => ?_)
    obtain ⟨p, n⟩ := z
    show F.exactCouple.k.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n) x) = 0
    have h0 : (DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u))
        (p, n) x : F.exactCouple.E) ∈ B.gradeE (p, n) :=
      (hE (p, n)).ge ⟨x, rfl⟩
    have h := (hD _).le (B.map_k (p, n) (Submodule.mem_map_of_mem h0))
    have e := F.exactCouple_k_eq_printedK p n x
    have h' : DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
        (p - 1, n - 1) ((F.printedK p n).hom x) ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ)
          (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) ((p, n) + (-1, 0))) :=
      e ▸ h
    exact e.trans ((congrArg _ (eq_zero_of_lof_mem_range_lof (fun h' => by
      have := congrArg Prod.snd h'; simp at this) _ h')).trans (map_zero _))
  obtain ⟨e, he⟩ := exists_ne (0 : F.exactCouple.E)
  obtain ⟨d, rfl⟩ := (F.exactCouple.exact_jk e).1 (by rw [hk]; rfl)
  obtain ⟨e', rfl⟩ := (F.exactCouple.exact_ki d).1 (by rw [hi]; rfl)
  exact he (by rw [hk]; exact map_zero _)

/-- `i_*` on a class, in the bigrading: `i` sends the class `x` of `H_n(F_{p-1}A)`, placed at
`(p - 1, n)`, to its image in `H_n(F_pA)` under the map induced by the inclusion
`F_{p-1}A ⊆ F_pA`, with no sign; the image lies in `D¹_{p,n-p}`. -/
theorem standardBigrading_i_lof (p n : ℤ) (x : (F.subcomplex (p - 1)).homology n) :
    F.exactCouple.i.hom (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p - 1, n) x) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n)
        ((HomologicalComplex.homologyMap (F.incl (by omega : p - 1 ≤ p)) n).hom x) ∧
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n)
        ((HomologicalComplex.homologyMap (F.incl (by omega : p - 1 ≤ p)) n).hom x) ∈
      F.standardBigrading.gradeD (p, n - p) :=
  ⟨F.exactCouple_i_eq_printedI p n x, (mem_standardBigrading_gradeD_iff F p n _).2 ⟨_, rfl⟩⟩

/-- `j_*` on a class, in the bigrading: `j` sends the class `x` of `H_n(F_pA)`, placed at
`(p, n)`, to its image in `H_n(E⁰_pA)` under the map induced by the quotient map
`F_pA → E⁰_pA`, with no sign; the image lies in `E¹_{p,n-p}`. -/
theorem standardBigrading_j_lof (p n : ℤ) (x : (F.subcomplex p).homology n) :
    F.exactCouple.j.hom (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n) x) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n)
        ((HomologicalComplex.homologyMap (F.π p) n).hom x) ∧
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n)
        ((HomologicalComplex.homologyMap (F.π p) n).hom x) ∈
      F.standardBigrading.gradeE (p, n - p) :=
  ⟨F.exactCouple_j_eq_printedJ p n x, (mem_standardBigrading_gradeE_iff F p n _).2 ⟨_, rfl⟩⟩

end StandardBigrading

/-! ### The spectral sequence and the bigradings of its pages -/

section SpectralSequence

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- `d¹` on the summand `H_n(E⁰_pA)` of `E¹`: the connecting map to `H_{n-1}(F_{p-1}A)` followed
by the map to `H_{n-1}(E⁰_{p-1}A)` induced by the quotient. -/
theorem spectralSequence_page_one_d_lof (p n : ℤ) (x : (F.gr p).homology n) :
    ((F.exactCouple.spectralSequence.page 1 le_rfl).d () ()).hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n) x) =
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u)) (p - 1, n - 1)
      ((HomologicalComplex.homologyMap (F.π (p - 1)) (n - 1)).hom
        (((F.printed_shortExact p).δ n (n - 1) (Int.sub_add_cancel n 1)).hom x)) := by
  show F.exactCouple.j.hom (F.exactCouple.k.hom (DirectSum.lof R (ℤ × ℤ)
    (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n) x)) = _
  rw [F.exactCouple_k_eq_printedK p n x]
  exact F.exactCouple_j_eq_printedJ (p - 1) (n - 1) _

/-- The bigrading of `E¹` is the standard one. -/
theorem pageBigrading_zero_gradeE : (F.pageBigrading 0).gradeE = F.standardBigrading.gradeE :=
  rfl

/-- The differential `d^{n+1} = jk` of the page `E^{n+1}` has bidegree `(-(n+1), n)`: it sends
`E^r_{p,q}` into `E^r_{p-r,q+r-1}`, `r = n + 1`. -/
theorem map_differential_pageBigrading_gradeE (n : ℕ) (p q : ℤ) :
    ((F.pageBigrading n).gradeE (p, q)).map (F.exactCouple.iterDerived n).differential.hom ≤
      (F.pageBigrading n).gradeE (p - (n + 1), q + n) := by
  rintro _ ⟨e, he, rfl⟩
  have h := (F.pageBigrading n).map_j _ (Submodule.mem_map_of_mem
    ((F.pageBigrading n).map_k (p, q) (Submodule.mem_map_of_mem he)))
  rwa [show ((p, q) : ℤ × ℤ) + (-1, 0) + (-(n : ℤ), (n : ℤ)) = (p - (n + 1), q + n) from
    Prod.ext (by simp; ring) (by simp)] at h

/-- `E^{n+2}_{p,q}` consists of the classes of the cycles of `E^{n+1}` that lie in
`E^{n+1}_{p,q}`. -/
theorem mem_pageBigrading_succ_gradeE_iff (n : ℕ) (x : ℤ × ℤ)
    (y : (F.exactCouple.iterDerived (n + 1)).E) :
    y ∈ (F.pageBigrading (n + 1)).gradeE x ↔
      ∃ z : LinearMap.ker (F.exactCouple.iterDerived n).shortComplex.g.hom,
        (z : (F.exactCouple.iterDerived n).E) ∈ (F.pageBigrading n).gradeE x ∧
          Submodule.Quotient.mk z = y :=
  Iff.rfl

/-- If every map `H_n(F_{p-1}A) → H_n(F_pA)` vanishes, then `i = 0` in the exact couple. -/
theorem exactCouple_i_eq_zero
    (h : ∀ p n, HomologicalComplex.homologyMap (F.incl (p := p - 1) (q := p) (by omega)) n = 0) :
    F.exactCouple.i = 0 := by
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext R fun z => LinearMap.ext fun x => ?_)
  obtain ⟨p, n⟩ := z
  obtain ⟨p, rfl⟩ : ∃ p', p = p' - 1 := ⟨p + 1, by omega⟩
  show F.exactCouple.i.hom (DirectSum.lof R (ℤ × ℤ)
    (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p - 1, n) x) = 0
  rw [F.exactCouple_i_eq_printedI p n x]
  show DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n)
    ((HomologicalComplex.homologyMap (F.incl (p := p - 1) (q := p) (by omega)) n).hom x) = 0
  rw [h p n, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

/-- If every map `H_n(F_{p-1}A) → H_n(F_pA)` vanishes, then `E² = 0`. -/
theorem spectralSequence_page_two_subsingleton
    (h : ∀ p n, HomologicalComplex.homologyMap (F.incl (p := p - 1) (q := p) (by omega)) n = 0) :
    Subsingleton ((F.exactCouple.spectralSequence.page 2 (by norm_num)).X ()) :=
  subsingleton_derived_E_of_i_eq_zero _ (exactCouple_i_eq_zero F h)

end SpectralSequence

/-! ### The tests that the planted errors are held against -/

section Caught

variable {R : Type} [Ring R] {A : ChainComplex (ModuleCat.{0} R) ℤ} (F : A.Filtration)

/-- `D¹_{p,q}` contains the summand `H_{p+q}(F_pA)` of `D`. -/
theorem lof_mem_standardBigrading_gradeD (p q : ℤ) (x : (F.subcomplex p).homology (p + q)) :
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type)) (p, p + q) x ∈
      F.standardBigrading.gradeD (p, q) :=
  ⟨x, rfl⟩

/-- `E¹_{p,q}` contains the summand `H_{p+q}(E⁰_pA)` of `E`. -/
theorem lof_mem_standardBigrading_gradeE (p q : ℤ) (x : (F.gr p).homology (p + q)) :
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type)) (p, p + q) x ∈
      F.standardBigrading.gradeE (p, q) :=
  ⟨x, rfl⟩

/-- The summand of bidegree `(p, q)` of `D` on the page `E¹` contains `H_{p+q}(F_pA)`. -/
theorem lof_mem_pageBigrading_zero_gradeD (p q : ℤ) (x : (F.subcomplex p).homology (p + q)) :
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type)) (p, p + q) x ∈
      (F.pageBigrading 0).gradeD (p, q) :=
  ⟨x, rfl⟩

/-- `E¹_{p,q}`, as a summand of the page `E¹`, contains `H_{p+q}(E⁰_pA)`. -/
theorem lof_mem_pageBigrading_zero_gradeE (p q : ℤ) (x : (F.gr p).homology (p + q)) :
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type)) (p, p + q) x ∈
      (F.pageBigrading 0).gradeE (p, q) :=
  ⟨x, rfl⟩

/-- `E¹` is the direct sum of the modules `H_n(E⁰_pA)`. -/
theorem nonempty_spectralSequence_page_one_equiv :
    Nonempty ((F.exactCouple.spectralSequence.page 1 le_rfl).X () ≃ₗ[R]
      ⨁ x : ℤ × ℤ, (F.gr x.1).homology x.2) :=
  ⟨LinearEquiv.refl R _⟩

end Caught

/-! ### The filtration by degree -/

section ByDegree

variable {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{u} R) ℤ)

/-- For the filtration by degree, `F_pA` vanishes in the degrees `n > p`. -/
theorem byDegree_subcomplex_subsingleton {p n : ℤ} (h : p < n) :
    Subsingleton (((byDegree A).subcomplex p).X n) := by
  have hb : (byDegree A).piece p n = ⊥ := byDegree_piece_of_lt A h
  have key : ∀ x : (byDegree A).piece p n, x = 0 := fun x =>
    Subtype.ext ((Submodule.mem_bot R).1 (by rw [← hb]; exact x.2))
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- For the filtration by degree, `D¹_{p,q} = 0` for `q > 0`. -/
theorem byDegree_standardBigrading_gradeD_eq_bot {p q : ℤ} (hq : 0 < q) :
    (byDegree A).standardBigrading.gradeD (p, q) = ⊥ := by
  have := byDegree_subcomplex_subsingleton A (by omega : p < p + q)
  have hs : Subsingleton (((byDegree A).subcomplex p).homology (p + q)) :=
    ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂
      (((byDegree A).subcomplex p).sc (p + q))
      (show Limits.IsZero (((byDegree A).subcomplex p).X (p + q)) from
        ModuleCat.isZero_of_subsingleton _))
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  exact (Submodule.mem_bot R).2 ((congrArg _ (hs.elim x 0)).trans (map_zero _))

/-- For the filtration by degree, `E¹_{p,q} = 0` for `q ≠ 0`: `E¹` lies on the line `q = 0`. -/
theorem byDegree_standardBigrading_gradeE_eq_bot {p q : ℤ} (hq : q ≠ 0) :
    (byDegree A).standardBigrading.gradeE (p, q) = ⊥ := by
  have := byDegree_gr_of_ne A (by omega : p + q ≠ p)
  have hs : Subsingleton (((byDegree A).gr p).homology (p + q)) :=
    ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂
      (((byDegree A).gr p).sc (p + q))
      (show Limits.IsZero (((byDegree A).gr p).X (p + q)) from
        ModuleCat.isZero_of_subsingleton _))
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  exact (Submodule.mem_bot R).2 ((congrArg _ (hs.elim x 0)).trans (map_zero _))

/-- For the filtration by degree, `H_n(E⁰_pA)` with `n = p` is `A_p`: the differentials of
`E⁰_pA` vanish, and its degree `p` part is `A_p`. -/
def byDegreeGrHomologyEquiv (p n : ℤ) (h : n = p) :
    ((byDegree A).gr p).homology n ≃ₗ[R] A.X p := by
  subst h
  exact ((((byDegree A).gr n).isoHomologyπ _ n rfl (byDegree_gr_d A n _ _)).symm ≪≫
    ((byDegree A).gr n).iCyclesIso n _ rfl (byDegree_gr_d A n _ _)).toLinearEquiv ≪≫ₗ
      grEquivOfTopBot (byDegree A) n n (byDegree_piece_of_le A le_rfl)
        (byDegree_piece_of_lt A (by omega))

/-- For the filtration by degree, `E¹_{p,0} ≅ A_p`: the line `q = 0` of `E¹` is the graded
module of `A`. -/
theorem byDegree_nonempty_standardBigrading_gradeE_equiv (p : ℤ) :
    Nonempty ((byDegree A).standardBigrading.gradeE (p, 0) ≃ₗ[R] A.X p) :=
  ⟨((byDegree A).standardBigradingEquivE p 0).symm ≪≫ₗ
    byDegreeGrHomologyEquiv A p (p + 0) (add_zero p)⟩

/-- The exact couple is used over a noncommutative ring: for a complex of modules over the ring
of `2 × 2` integer matrices, filtered by degree, `E¹_{p,0} ≅ A_p`. -/
theorem byDegree_nonempty_standardBigrading_gradeE_equiv_matrix
    (B : ChainComplex (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℤ)) ℤ) (p : ℤ) :
    Nonempty ((byDegree B).standardBigrading.gradeE (p, 0) ≃ₗ[Matrix (Fin 2) (Fin 2) ℤ] B.X p) :=
  byDegree_nonempty_standardBigrading_gradeE_equiv B p

/-- For the filtration by degree, the isomorphism `H_p(E⁰_pA) ≅ A_p` takes the class of a cycle
of `E⁰_pA` to the chain of `A_p` that the cycle is the class of. -/
theorem byDegreeGrHomologyEquiv_homologyπ (p : ℤ) (z : ((byDegree A).gr p).cycles p) :
    byDegreeGrHomologyEquiv A p p rfl ((((byDegree A).gr p).homologyπ p).hom z) =
      grEquivOfTopBot (byDegree A) p p (byDegree_piece_of_le A le_rfl)
        (byDegree_piece_of_lt A (by omega)) ((((byDegree A).gr p).iCycles p).hom z) :=
  congrArg (fun y => grEquivOfTopBot (byDegree A) p p (byDegree_piece_of_le A le_rfl)
      (byDegree_piece_of_lt A (by omega)) ((((byDegree A).gr p).iCycles p).hom y))
    ((((byDegree A).gr p).isoHomologyπ _ p rfl (byDegree_gr_d A p _ _)).hom_inv_id_apply z)

/-- For the filtration by degree, `A_p ≅ E¹_{p,0}`: a chain of degree `p` goes to the class of
its image in `E⁰_pA`, in the summand of bidegree `(p, 0)` of the page `E¹`. -/
def byDegreePageOneEquiv (p : ℤ) : A.X p ≃ₗ[R] ((byDegree A).pageBigrading 0).gradeE (p, 0) :=
  (byDegreeGrHomologyEquiv A p (p + 0) (add_zero p)).symm ≪≫ₗ
    (byDegree A).standardBigradingEquivE p 0

/-- For the filtration by degree, the element of `E¹_{p,0}` that `byDegreePageOneEquiv` assigns
to a chain of degree `p` is the homology class, in the summand `H_p(E⁰_pA)` of `E¹`, of any
cycle of `E⁰_pA` that is the class of the chain. -/
theorem byDegreePageOneEquiv_eq_lof (p : ℤ) (x : (byDegree A).piece p p)
    (z : ((byDegree A).gr p).cycles p)
    (hz : (((byDegree A).gr p).iCycles p).hom z = Submodule.Quotient.mk x) :
    (byDegreePageOneEquiv A p (x : A.X p) : ((byDegree A).exactCouple.iterDerived 0).E) =
      DirectSum.lof R (ℤ × ℤ) (fun z => (((byDegree A).gr z.1).homology z.2 : Type u)) (p, p)
        ((((byDegree A).gr p).homologyπ p).hom z) := by
  have key : ∀ (n : ℤ) (h : n = p), DirectSum.lof R (ℤ × ℤ)
      (fun z => (((byDegree A).gr z.1).homology z.2 : Type u)) (p, n)
        ((byDegreeGrHomologyEquiv A p n h).symm (x : A.X p)) =
      DirectSum.lof R (ℤ × ℤ) (fun z => (((byDegree A).gr z.1).homology z.2 : Type u)) (p, p)
        ((byDegreeGrHomologyEquiv A p p rfl).symm (x : A.X p)) := by
    intro n h
    subst h
    rfl
  refine (key (p + 0) (add_zero p)).trans (congrArg _ ?_)
  rw [LinearEquiv.symm_apply_eq, byDegreeGrHomologyEquiv_homologyπ, hz]
  rfl

/-- For the filtration by degree, `d¹` on the line `q = 0` of `E¹` is the differential of `A`:
it sends the class in `E¹_{p,0}` of a chain `a ∈ A_p` to the class in `E¹_{p-1,0}` of `d a`,
with no sign. -/
theorem byDegree_spectralSequence_page_one_d (p : ℤ) (a : A.X p) :
    (((byDegree A).exactCouple.spectralSequence.page 1 le_rfl).d () ()).hom
        (byDegreePageOneEquiv A p a : ((byDegree A).exactCouple.iterDerived 0).E) =
      (byDegreePageOneEquiv A (p - 1) ((A.d p (p - 1)).hom a) :
        ((byDegree A).exactCouple.iterDerived 0).E) := by
  have ha : a ∈ (byDegree A).piece p p :=
    byDegree_piece_of_le A (le_refl p) ▸ Submodule.mem_top
  have hda : (A.d p (p - 1)).hom a ∈ (byDegree A).piece (p - 1) (p - 1) :=
    byDegree_piece_of_le A (le_refl (p - 1)) ▸ Submodule.mem_top
  obtain ⟨z₃, hz₃⟩ : ∃ z : ((byDegree A).gr p).cycles p,
      (((byDegree A).gr p).iCycles p).hom z =
        Submodule.Quotient.mk (⟨a, ha⟩ : (byDegree A).piece p p) :=
    ⟨_, (((byDegree A).gr p).iCyclesIso p (p - 1) (by simp)
      (byDegree_gr_d A p _ _)).inv_hom_id_apply _⟩
  obtain ⟨z₁, hz₁, hδ⟩ : ∃ z₁ : ((byDegree A).subcomplex (p - 1)).cycles (p - 1),
      (((byDegree A).subcomplex (p - 1)).iCycles (p - 1)).hom z₁ =
        (⟨(A.d p (p - 1)).hom a, hda⟩ : (byDegree A).piece (p - 1) (p - 1)) ∧
      (((byDegree A).printed_shortExact p).δ p (p - 1) (Int.sub_add_cancel p 1)).hom
        ((((byDegree A).gr p).homologyπ p).hom z₃) =
        (((byDegree A).subcomplex (p - 1)).homologyπ (p - 1)).hom z₁ :=
    ((byDegree A).printed_shortExact p).moduleCat_δ_homologyπ p (p - 1)
      (Int.sub_add_cancel p 1) z₃ (⟨a, ha⟩ : (byDegree A).piece p p)
      (⟨(A.d p (p - 1)).hom a, hda⟩ : (byDegree A).piece (p - 1) (p - 1)) hz₃.symm
      (Subtype.ext rfl)
  have h5 : (((byDegree A).gr (p - 1)).iCycles (p - 1)).hom
      ((HomologicalComplex.cyclesMap ((byDegree A).π (p - 1)) (p - 1)).hom z₁) =
      Submodule.Quotient.mk
        (⟨(A.d p (p - 1)).hom a, hda⟩ : (byDegree A).piece (p - 1) (p - 1)) :=
    (congrArg (fun f => f.hom z₁)
      (HomologicalComplex.cyclesMap_i ((byDegree A).π (p - 1)) (p - 1))).trans
        (congrArg (fun y => (((byDegree A).π (p - 1)).f (p - 1)).hom y) hz₁)
  have h4 : (HomologicalComplex.homologyMap ((byDegree A).π (p - 1)) (p - 1)).hom
      ((((byDegree A).subcomplex (p - 1)).homologyπ (p - 1)).hom z₁) =
      (((byDegree A).gr (p - 1)).homologyπ (p - 1)).hom
        ((HomologicalComplex.cyclesMap ((byDegree A).π (p - 1)) (p - 1)).hom z₁) :=
    congrArg (fun f => f.hom z₁)
      (HomologicalComplex.homologyπ_naturality ((byDegree A).π (p - 1)) (p - 1))
  rw [byDegreePageOneEquiv_eq_lof A p ⟨a, ha⟩ z₃ hz₃,
    byDegreePageOneEquiv_eq_lof A (p - 1) ⟨_, hda⟩ _ h5,
    spectralSequence_page_one_d_lof (byDegree A) p p, hδ, h4]

/-- For the filtration by degree every page lies on the line `q = 0`: `E^{n+1}_{p,q} = 0` for
`q ≠ 0`. -/
theorem byDegree_pageBigrading_gradeE_eq_bot (n : ℕ) {p q : ℤ} (hq : q ≠ 0) :
    ((byDegree A).pageBigrading n).gradeE (p, q) = ⊥ := by
  induction n with
  | zero => exact byDegree_standardBigrading_gradeE_eq_bot A hq
  | succ n ih =>
    refine eq_bot_iff.2 fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := (mem_pageBigrading_succ_gradeE_iff (byDegree A) n (p, q) y).1 hy
    rw [ih, Submodule.mem_bot] at hz
    exact (Submodule.mem_bot R).2 ((congrArg _ (Subtype.ext hz : z = 0)).trans
      (Submodule.Quotient.mk_zero _))

/-- For the filtration by degree the spectral sequence collapses at `E²`: `d^r = 0` for `r ≥ 2`,
since `d^r` raises `q` by `r - 1 ≠ 0`. -/
theorem byDegree_differential_eq_zero (n : ℕ) (hn : n ≠ 0) :
    ((byDegree A).exactCouple.iterDerived n).differential = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  have hy : y ∈ ⨆ x, ((byDegree A).pageBigrading n).gradeE x := by
    rw [((byDegree A).pageBigrading n).isInternal_E.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun y =>
    ((byDegree A).exactCouple.iterDerived n).differential.hom y = 0) hy (fun x y hy => ?_)
    (map_zero _) fun y z hy hz => by rw [map_add, hy, hz, add_zero]
  have h := map_differential_pageBigrading_gradeE (byDegree A) n x.1 x.2
    (Submodule.mem_map_of_mem hy)
  by_cases hq : x.2 = 0
  · rwa [byDegree_pageBigrading_gradeE_eq_bot A n
      (by rw [hq, zero_add]; exact_mod_cast hn : x.2 + (n : ℤ) ≠ 0), Submodule.mem_bot] at h
  · rw [byDegree_pageBigrading_gradeE_eq_bot A n hq, Submodule.mem_bot] at hy
    rw [hy, map_zero]

end ByDegree

/-! ### The cone of the identity, filtered by degree -/

section Cone

/-- The cone of the identity of `ℤ` in every degree: `ℤ × ℤ` in each degree, with
`d (a, b) = (b, 0)`. It is exact. -/
def cone : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ (ℤ × ℤ)
  d i j := if j + 1 = i then
    ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)) else 0
  shape i j h := if_neg h
  d_comp_d' i j k hij hjk := by
    rw [if_pos (show j + 1 = i from hij), if_pos (show k + 1 = j from hjk)]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

theorem cone_d_apply {i j : ℤ} (h : j + 1 = i) (x : cone.X i) :
    (cone.d i j).hom x = ((x.2, 0) : ℤ × ℤ) := by
  show (if j + 1 = i then ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))
    else 0 : ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ (ℤ × ℤ)).hom x = _
  rw [if_pos h]
  rfl

/-- The subcomplex `F_p` of the cone filtered by degree is exact in the degrees `n < p`. -/
theorem cone_isZero_homology_subcomplex {p n : ℤ} (h : n < p) :
    Limits.IsZero (((byDegree cone).subcomplex p).homology n) := by
  refine HomologicalComplex.ExactAt.isZero_homology ?_
  rw [HomologicalComplex.exactAt_iff' _ (n + 1) n (n - 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : (cone.d n (n - 1)).hom x.1 = 0 := congrArg Subtype.val hx
  rw [cone_d_apply (by omega)] at hx'
  refine ⟨⟨((0, x.1.1) : ℤ × ℤ), by
    rw [byDegree_piece_of_le cone (by omega : n + 1 ≤ p)]; exact Submodule.mem_top⟩,
    Subtype.ext ?_⟩
  exact (cone_d_apply (i := n + 1) (j := n) rfl _).trans
    (Prod.ext rfl (congrArg Prod.fst hx').symm)

/-- For the cone filtered by degree every map `H_n(F_{p-1}A) → H_n(F_pA)` vanishes: its target
is zero for `n < p` and its source is zero for `n ≥ p`. -/
theorem cone_homologyMap_incl (p n : ℤ) :
    HomologicalComplex.homologyMap ((byDegree cone).incl (p := p - 1) (q := p) (by omega)) n =
      0 := by
  by_cases h : n < p
  · exact (cone_isZero_homology_subcomplex h).eq_of_tgt _ _
  · have := byDegree_subcomplex_subsingleton cone (by omega : p - 1 < n)
    exact (ShortComplex.isZero_homology_of_isZero_X₂ (((byDegree cone).subcomplex (p - 1)).sc n)
      (show Limits.IsZero (((byDegree cone).subcomplex (p - 1)).X n) from
        ModuleCat.isZero_of_subsingleton _)).eq_of_src _ _

/-- The spectral sequence of the cone filtered by degree has `E¹ ≠ 0`: `E¹_{0,0}` is the
degree `0` part `ℤ × ℤ` of the cone. -/
theorem cone_spectralSequence_page_one_nontrivial :
    Nontrivial (((byDegree cone).exactCouple.spectralSequence.page 1 le_rfl).X ()) := by
  have : Nontrivial (cone.X 0) := inferInstanceAs (Nontrivial (ℤ × ℤ))
  have : Nontrivial (((byDegree cone).gr 0).homology 0) :=
    (byDegreeGrHomologyEquiv cone 0 0 rfl).toEquiv.nontrivial
  exact (DirectSum.of_injective
    (β := fun z : ℤ × ℤ => ((((byDegree cone).gr z.1).homology z.2 : ModuleCat.{0} ℤ) : Type))
    (0, 0)).nontrivial

/-- The spectral sequence of the cone filtered by degree has `E² = 0`, as it must: the cone is
exact. -/
theorem cone_spectralSequence_page_two_subsingleton :
    Subsingleton (((byDegree cone).exactCouple.spectralSequence.page 2 (by norm_num)).X ()) :=
  spectralSequence_page_two_subsingleton _ cone_homologyMap_incl

end Cone

/-! ### Decreasing filtrations of cochain complexes -/

section Cochain

variable {R : Type u} [Ring R] (A : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The filtration of a cochain complex by degree: `F^pA` is `A` in the degrees `n ≥ p` and `0`
in the others. It is a subcomplex, the differential raising the degree. -/
def cochainByDegree : A.DecreasingFiltration where
  piece p n := if p ≤ n then ⊤ else ⊥
  anti p q h n := by
    dsimp only
    by_cases hq : q ≤ n
    · rw [if_pos hq, if_pos (h.trans hq)]
    · rw [if_neg hq]
      exact bot_le
  map_d p i j x hx := by
    by_cases hij : i + 1 = j
    · by_cases hp : p ≤ i
      · rw [if_pos (by omega : p ≤ j)]
        exact Submodule.mem_top
      · rw [if_neg hp] at hx
        rw [(Submodule.mem_bot R).1 hx, map_zero]
        exact zero_mem _
    · rw [A.shape i j hij]
      exact zero_mem _

/-- The pieces of a decreasing filtration of a cochain complex shrink, and each is closed under
the differential. -/
theorem decreasingFiltration_piece_le {A : CochainComplex (ModuleCat.{u} R) ℤ}
    (F : A.DecreasingFiltration) {p q : ℤ} (h : p ≤ q) (n : ℤ) :
    F.piece q n ≤ F.piece p n ∧ (F.piece p n).map (A.d n (n + 1)).hom ≤ F.piece p (n + 1) :=
  ⟨F.anti h n, Submodule.map_le_iff_le_comap.2 fun x hx => F.map_d p n (n + 1) x hx⟩

/-- A growing family of subcomplexes is not a decreasing filtration: in a degree where the
complex is not zero, no decreasing filtration has `F⁰ = 0` and `F¹` everything. -/
theorem not_exists_decreasingFiltration_piece_zero_eq_bot (n : ℤ) [Nontrivial (A.X n)] :
    ¬ ∃ F : A.DecreasingFiltration, F.piece 0 n = ⊥ ∧ F.piece 1 n = ⊤ := by
  rintro ⟨F, h0, h1⟩
  have h := F.anti (show (0 : ℤ) ≤ 1 by norm_num) n
  rw [h0, h1] at h
  exact top_ne_bot (le_bot_iff.1 h)

/-- The homological regrading of the filtration by degree of a cochain complex is the filtration
by degree of the regraded chain complex: `F_pA_n = A_n` for `n ≤ p` and `0` otherwise. -/
theorem cochainByDegree_toChain_piece (p n : ℤ) :
    (cochainByDegree A).toChain.piece p n = if n ≤ p then ⊤ else ⊥ := by
  show (if -p ≤ -n then ⊤ else ⊥ : Submodule R (A.X (-n))) = _
  by_cases h : n ≤ p
  · rw [if_pos h, if_pos (by omega)]
    rfl
  · rw [if_neg h, if_neg (by omega)]
    rfl

/-- The summand `E_{n+1}^{p,q}` of the cohomological spectral sequence of a decreasingly filtered
cochain complex is the summand `E^{n+1}_{-p,-q}` of the spectral sequence of its homological
regrading. -/
theorem decreasingFiltration_pageBigrading_gradeE {A : CochainComplex (ModuleCat.{u} R) ℤ}
    (F : A.DecreasingFiltration) (n : ℕ) (p q : ℤ) :
    (F.pageBigrading n).gradeE (p, q) = (F.toChain.pageBigrading n).gradeE (-p, -q) :=
  rfl

end Cochain

end ChainComplex.Filtration.Sanity

end
