import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.Comparison
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Systems of modules with projective chart ratios

A system of modules on the finite sets of indices has chart ratios when the index `j` of a set `S`
carries elements `a S j k` acting on the value at `S`, with `a S j j = 1` and
`a S j l * a S l k = a S j k`, when the values at singletons are finitely generated under these
elements and the value at `S` is the localisation of that at `{j}` at the ratios of `S`.

Such a system is, on non-empty sets, the degree zero Čech system of a finitely presented graded
module: every element over a singleton extends to a twisted section, finitely many of these
generate, and their relations are finitely generated.  So over a Noetherian ring its Čech
cohomology is finitely generated.

## Main definitions and results

* `GradedCech.ChartRatios`: the ratios on a system.
* `GradedCech.ChartRatios.exists_isSection`: twisted extension of elements.
* `GradedCech.ChartRatios.finite_homology`: finiteness.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace GradedCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type u} [CommRing B] {ι : Type} [Fintype ι]

section ComplexIso

variable [LinearOrder ι] {G G' : Finset ι ⥤ ModuleCat.{u} B}

/-- The complexes only see the non-empty sets. -/
def complexIso (e : ∀ s : Finset ι, s.Nonempty → (G.obj s ≅ G'.obj s))
    (he : ∀ {s t : Finset ι} (hs : s.Nonempty) (h : s ⊆ t),
      FinsetComplex.trans G h ≫ (e t (hs.mono h)).hom =
        (e s hs).hom ≫ FinsetComplex.trans G' h) :
    FinsetComplex.complex G ≅ FinsetComplex.complex G' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun _ ↦ Limits.Pi.mapIso fun s ↦ e s.1 (Finset.card_pos.1 (by rw [s.2]; omega))) (by
      rintro n _ rfl
      refine FinsetComplex.hom_ext G' fun t ht ↦ ?_
      have hproj (k : ℕ) {s : Finset ι} (hs : s.card = k + 1) :
          (Limits.Pi.mapIso fun s : FinsetComplex.Simplex ι k ↦
              e s.1 (Finset.card_pos.1 (by rw [s.2]; omega))).hom ≫ FinsetComplex.proj G' k s =
            FinsetComplex.proj G k s ≫ (e s (Finset.card_pos.1 (by omega))).hom := by
        simp [FinsetComplex.proj, hs]
      simp only [FinsetComplex.complex_d, Category.assoc, FinsetComplex.d_proj G' n ht,
        hproj (n + 1) (s := t) (by omega), Preadditive.comp_sum, Preadditive.comp_zsmul]
      rw [← Category.assoc, FinsetComplex.d_proj G n ht, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hcard : (t.erase i).card = n + 1 := by rw [Finset.card_erase_of_mem hi, ht]; omega
      rw [← Category.assoc, hproj n hcard, Preadditive.zsmul_comp, Category.assoc,
        ← he (Finset.card_pos.1 (by omega)) (Finset.erase_subset i t), Category.assoc])

end ComplexIso

variable [DecidableEq ι] {G : Finset ι ⥤ ModuleCat.{u} B}

/-- The transition map of a system, as a linear map. -/
abbrev res (G : Finset ι ⥤ ModuleCat.{u} B) {S T : Finset ι} (h : S ⊆ T) :
    ↑(G.obj S) →ₗ[B] ↑(G.obj T) :=
  (G.map (homOfLE h)).hom

omit [Fintype ι] [DecidableEq ι] in
theorem res_res {S T U : Finset ι} (h : S ⊆ T) (h' : T ⊆ U) (x : G.obj S) :
    res G h' (res G h x) = res G (h.trans h') x := by
  rw [show res G (h.trans h') = (G.map (homOfLE h ≫ homOfLE h')).hom from rfl, G.map_comp]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem res_self {S : Finset ι} (h : S ⊆ S) (x : G.obj S) : res G h x = x := by
  rw [show res G h = (G.map (𝟙 S)).hom from rfl, G.map_id]
  rfl

/-- Ratios of chart coordinates acting on a system of modules. -/
structure ChartRatios (G : Finset ι ⥤ ModuleCat.{u} B) where
  /-- The ring acting on the value at a set. -/
  ring : Finset ι → Type u
  [commRing : ∀ S, CommRing (ring S)]
  [module : ∀ S, Module (ring S) (G.obj S)]
  [smulCommClass : ∀ S, SMulCommClass (ring S) B (G.obj S)]
  /-- The ratio of the coordinate `k` to the coordinate `j`, over `S`. -/
  ratio (S : Finset ι) (j k : ι) : ring S
  /-- A coordinate over itself is one. -/
  ratio_self {S : Finset ι} {j : ι} : j ∈ S → ratio S j j = 1
  /-- Ratios multiply. -/
  ratio_mul {S : Finset ι} {j l : ι} (k : ι) :
    j ∈ S → l ∈ S → ratio S j l * ratio S l k = ratio S j k
  /-- The transition maps respect the ratios. -/
  res_smul {S T : Finset ι} (h : S ⊆ T) {j : ι} (hj : j ∈ S) (k : ι) (x : G.obj S) :
    res G h (ratio S j k • x) = ratio T j k • res G h x
  /-- Up to a power of the ratios of `S` everything over `S` comes from one chart. -/
  exists_res_eq {S : Finset ι} {j : ι} (hj : j ∈ S) (x : G.obj S) :
    ∃ (r : ℕ) (y : G.obj {j}),
      res G (Finset.singleton_subset_iff.2 hj) y = (∏ l ∈ S, ratio S j l) ^ r • x
  /-- What vanishes over `S` is killed by a power of its ratios. -/
  exists_smul_eq_zero {S : Finset ι} {j : ι} (hj : j ∈ S) (y : G.obj {j}) :
    res G (Finset.singleton_subset_iff.2 hj) y = 0 →
      ∃ r : ℕ, (∏ l ∈ S, ratio {j} j l) ^ r • y = 0
  /-- Finitely many elements generate the value at a chart under the ratios. -/
  exists_generators (j : ι) : ∃ (s : ℕ) (y : Fin s → G.obj {j}), ∀ p : Submodule B (G.obj {j}),
    (∀ i, y i ∈ p) → (∀ k, ∀ z ∈ p, ratio {j} j k • z ∈ p) → p = ⊤

namespace ChartRatios

variable (C : ChartRatios G)

instance (S : Finset ι) : CommRing (C.ring S) := C.commRing S

instance (S : Finset ι) : Module (C.ring S) (G.obj S) := C.module S

instance (S : Finset ι) : SMulCommClass (C.ring S) B (G.obj S) := C.smulCommClass S

instance (S : Finset ι) : SMulCommClass B (C.ring S) (G.obj S) := SMulCommClass.symm _ _ _

/-- The ratios inside a set are units. -/
def unit {S : Finset ι} {j k : ι} (hj : j ∈ S) (hk : k ∈ S) : (C.ring S)ˣ where
  val := C.ratio S j k
  inv := C.ratio S k j
  val_inv := by rw [C.ratio_mul j hj hk, C.ratio_self hj]
  inv_val := by rw [C.ratio_mul k hk hj, C.ratio_self hk]

/-- An integer power of the ratio of `k` to `j`. -/
def pw (S : Finset ι) (j k : ι) (n : ℤ) : C.ring S :=
  if 0 ≤ n then C.ratio S j k ^ n.toNat else C.ratio S k j ^ (-n).toNat

/-- The monomial with exponent `α` in the ratios to `j`. -/
def mon (S : Finset ι) (j : ι) (α : ι → ℤ) : C.ring S := ∏ k, C.pw S j k (α k)

variable {C} {S T : Finset ι} {j k l : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem pw_natCast (n : ℕ) : C.pw S j k n = C.ratio S j k ^ n := by
  simp [pw]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem pw_zero : C.pw S j k 0 = 1 := by
  simp [pw]

omit [Fintype ι] [DecidableEq ι] in
theorem pw_eq_zpow (hj : j ∈ S) (hk : k ∈ S) (n : ℤ) :
    C.pw S j k n = ((C.unit hj hk ^ n : (C.ring S)ˣ) : C.ring S) := by
  rcases n with n | n
  · simp [pw, unit]
  · simp [pw, unit, zpow_negSucc, ← inv_pow]

omit [Fintype ι] [DecidableEq ι] in
theorem pw_self (hj : j ∈ S) (n : ℤ) : C.pw S j j n = 1 := by
  simp [pw, C.ratio_self hj]

omit [Fintype ι] in
theorem pw_add (hj : j ∈ S) {m n : ℤ} (h : k ∉ S → 0 ≤ m ∧ 0 ≤ n) :
    C.pw S j k (m + n) = C.pw S j k m * C.pw S j k n := by
  by_cases hk : k ∈ S
  · simp [pw_eq_zpow hj hk, zpow_add]
  · obtain ⟨hm, hn⟩ := h hk
    lift m to ℕ using hm
    lift n to ℕ using hn
    rw [← Nat.cast_add, pw_natCast, pw_natCast, pw_natCast, pow_add]

omit [Fintype ι] in
theorem pw_mul (hj : j ∈ S) (hl : l ∈ S) {n : ℤ} (h : k ∉ S → 0 ≤ n) :
    C.pw S j l n * C.pw S l k n = C.pw S j k n := by
  by_cases hk : k ∈ S
  · rw [pw_eq_zpow hj hl, pw_eq_zpow hl hk, pw_eq_zpow hj hk, ← Units.val_mul, ← mul_zpow,
      show C.unit hj hl * C.unit hl hk = C.unit hj hk from Units.ext (C.ratio_mul k hj hl)]
  · lift n to ℕ using h hk
    rw [pw_natCast, pw_natCast, pw_natCast, ← mul_pow, C.ratio_mul k hj hl]

omit [Fintype ι] in
theorem prod_pw (hj : j ∈ S) (hl : l ∈ S) {κ : Type*} (s : Finset κ) (n : κ → ℤ) :
    ∏ i ∈ s, C.pw S j l (n i) = C.pw S j l (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      pw_add hj fun h ↦ absurd hl h]

theorem mon_add (hj : j ∈ S) {α β : ι → ℤ} (hα : ∀ k ∉ S, 0 ≤ α k) (hβ : ∀ k ∉ S, 0 ≤ β k) :
    C.mon S j (α + β) = C.mon S j α * C.mon S j β := by
  rw [mon, mon, mon, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ pw_add hj fun h ↦ ⟨hα k h, hβ k h⟩

theorem mon_change (hj : j ∈ S) (hl : l ∈ S) {α : ι → ℤ} (hα : ∀ k ∉ S, 0 ≤ α k) :
    C.mon S j α = C.pw S j l (∑ k, α k) * C.mon S l α := by
  rw [mon, mon, ← prod_pw hj hl, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ (pw_mul hj hl (hα k)).symm

theorem mon_single (k : ι) (n : ℤ) : C.mon S j (Pi.single k n) = C.pw S j k n := by
  rw [mon, Finset.prod_eq_single k, Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, pw_zero]
  · simp

theorem mon_nsmul_indicator (r : ℕ) :
    C.mon S j (r • indicator T) = (∏ l ∈ T, C.ratio S j l) ^ r := by
  rw [mon, ← Finset.prod_pow, ← Finset.prod_subset (Finset.subset_univ T) fun k _ hk ↦ by
    simp [indicator, hk]]
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [← pw_natCast]
    simp [indicator, hk]

omit [Fintype ι] [DecidableEq ι] in
theorem res_prod_smul (h : S ⊆ T) {κ : Type*} (s : Finset κ) (a : κ → C.ring S)
    (b : κ → C.ring T) (hab : ∀ i ∈ s, ∀ x, res G h (a i • x) = b i • res G h x)
    (x : G.obj S) : res G h ((∏ i ∈ s, a i) • x) = (∏ i ∈ s, b i) • res G h x := by
  classical
  induction s using Finset.induction generalizing x with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_smul, mul_smul,
      hab i (Finset.mem_insert_self i s), ih fun l hl ↦ hab l (Finset.mem_insert_of_mem hl)]

omit [DecidableEq ι] in
theorem res_mon_smul (h : S ⊆ T) (hj : j ∈ S) {α : ι → ℤ} (hα : ∀ k ∉ S, 0 ≤ α k)
    (x : G.obj S) : res G h (C.mon S j α • x) = C.mon T j α • res G h x := by
  refine res_prod_smul h _ _ _ (fun k _ y ↦ ?_) x
  have hpow {i i' : ι} (hi : i ∈ S) (n : ℕ) (y : G.obj S) :
      res G h (C.ratio S i i' ^ n • y) = C.ratio T i i' ^ n • res G h y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, C.res_smul h hi, ih]
  unfold pw
  split_ifs with hn
  · exact hpow hj _ y
  · exact hpow (by_contra fun hk ↦ hn (hα k hk)) _ y

theorem res_pow_smul (h : S ⊆ T) (hj : j ∈ S) (r : ℕ) (x : G.obj S) :
    res G h (C.ratio S j k ^ r • x) = C.ratio T j k ^ r • res G h x := by
  have hα : ∀ i ∉ S, 0 ≤ (Pi.single k (r : ℤ) : ι → ℤ) i := fun i _ ↦ by
    rw [Pi.single_apply]; split_ifs <;> simp
  simpa [mon_single, pw_natCast] using res_mon_smul (C := C) h hj hα x

theorem res_pow_prod_smul (h : S ⊆ T) (hj : j ∈ S) (U : Finset ι) (r : ℕ) (x : G.obj S) :
    res G h ((∏ l ∈ U, C.ratio S j l) ^ r • x) =
      (∏ l ∈ U, C.ratio T j l) ^ r • res G h x := by
  rw [← mon_nsmul_indicator, ← mon_nsmul_indicator]
  refine res_mon_smul h hj (fun i _ ↦ ?_) x
  simp only [Pi.smul_apply, indicator]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- The ratios of a set are invertible over it. -/
theorem isUnit_prod_ratio (hj : j ∈ S) : IsUnit (∏ l ∈ S, C.ratio S j l) :=
  IsUnit.prod_iff.2 fun _ hl ↦ (C.unit hj hl).isUnit

/-- What vanishes over a larger set is killed by a power of its ratios. -/
theorem exists_smul_eq_zero_of_subset (hj : j ∈ S) (h : S ⊆ T) (x : G.obj S)
    (hx : res G h x = 0) : ∃ r : ℕ, (∏ l ∈ T, C.ratio S j l) ^ r • x = 0 := by
  obtain ⟨r, y, hy⟩ := C.exists_res_eq hj x
  obtain ⟨r', hr'⟩ := C.exists_smul_eq_zero (h hj) y <| by
    rw [← res_res (Finset.singleton_subset_iff.2 hj) h, hy, res_pow_prod_smul h hj, hx,
      smul_zero]
  refine ⟨r', ((isUnit_prod_ratio (C := C) hj).pow r).smul_eq_zero.1 ?_⟩
  rw [smul_comm, ← hy, ← res_pow_prod_smul _ (Finset.mem_singleton_self j), hr', map_zero]

variable (C) in
/-- A twisted section of degree `e`: a family over the charts changing by the ratios. -/
def IsSection (e : ℕ) (x : ∀ k, ↑(G.obj {k})) : Prop :=
  ∀ k l, res G (show ({l} : Finset ι) ⊆ {k, l} by simp) (x l) =
    C.ratio {k, l} l k ^ e • res G (show ({k} : Finset ι) ⊆ {k, l} by simp) (x k)

omit [Fintype ι] in
theorem IsSection.res_eq {e : ℕ} {x : ∀ k, ↑(G.obj {k})} (hx : C.IsSection e x) [Fintype ι]
    (hk : k ∈ S) (hl : l ∈ S) :
    res G (Finset.singleton_subset_iff.2 hl) (x l) =
      C.ratio S l k ^ e • res G (Finset.singleton_subset_iff.2 hk) (x k) := by
  have h : ({k, l} : Finset ι) ⊆ S := Finset.insert_subset hk (Finset.singleton_subset_iff.2 hl)
  have := congrArg (res G h) (hx k l)
  rwa [res_pow_smul h (by simp), res_res, res_res] at this

/-- Every element over a chart extends to a twisted section of some degree. -/
theorem exists_isSection (j : ι) (y : G.obj {j}) :
    ∃ (e : ℕ) (x : ∀ k, ↑(G.obj {k})), C.IsSection e x ∧ x j = y := by
  -- extensions to each chart
  have h1 (k : ι) : ∃ (r : ℕ) (z : G.obj {k}),
      res G (show ({k} : Finset ι) ⊆ {k, j} by simp) z =
        C.ratio {k, j} k j ^ r • res G (show ({j} : Finset ι) ⊆ {k, j} by simp) y := by
    obtain ⟨r, z, hz⟩ := C.exists_res_eq (show k ∈ ({k, j} : Finset ι) by simp)
      (res G (show ({j} : Finset ι) ⊆ {k, j} by simp) y)
    refine ⟨r, z, hz.trans ?_⟩
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · rw [Finset.prod_pair hkj, C.ratio_self (by simp), one_mul]
  choose r z hz using h1
  let e₀ := Finset.univ.sup r
  let x₀ : ∀ k, ↑(G.obj {k}) :=
    Function.update (fun k ↦ C.ratio {k} k j ^ (e₀ - r k) • z k) j y
  have hxj : x₀ j = y := Function.update_self ..
  have hx₀ (k : ι) : res G (show ({k} : Finset ι) ⊆ {k, j} by simp) (x₀ k) =
      C.ratio {k, j} k j ^ e₀ • res G (show ({j} : Finset ι) ⊆ {k, j} by simp) y := by
    rcases eq_or_ne k j with rfl | hkj
    · rw [hxj, C.ratio_self (by simp), one_pow, one_smul]
    · rw [show x₀ k = _ from Function.update_of_ne hkj _ _,
        res_pow_smul _ (Finset.mem_singleton_self k), hz, smul_smul, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ k))]
  -- the failures of compatibility are killed by the coordinate of `j`
  have h2 (p : ι × ι) : ∃ s : ℕ, C.ratio {p.1, p.2} p.2 j ^ s •
      (res G (show ({p.2} : Finset ι) ⊆ {p.1, p.2} by simp) (x₀ p.2) -
        C.ratio {p.1, p.2} p.2 p.1 ^ e₀ •
          res G (show ({p.1} : Finset ι) ⊆ {p.1, p.2} by simp) (x₀ p.1)) = 0 := by
    obtain ⟨k, l⟩ := p
    dsimp only
    have hU : ({k, l} : Finset ι) ⊆ insert j {k, l} := Finset.subset_insert ..
    have hmove (i : ι) (hi : i ∈ ({k, l} : Finset ι)) :
        res G ((Finset.singleton_subset_iff.2 hi).trans hU) (x₀ i) =
          C.ratio (insert j {k, l}) i j ^ e₀ •
            res G (show ({j} : Finset ι) ⊆ insert j {k, l} by simp) y := by
      have h : ({i, j} : Finset ι) ⊆ insert j {k, l} :=
        Finset.insert_subset (hU hi) (by simp)
      have := congrArg (res G h) (hx₀ i)
      rwa [res_pow_smul h (by simp), res_res, res_res] at this
    have hzero : res G hU (res G (show ({l} : Finset ι) ⊆ {k, l} by simp) (x₀ l) -
        C.ratio {k, l} l k ^ e₀ •
          res G (show ({k} : Finset ι) ⊆ {k, l} by simp) (x₀ k)) = 0 := by
      rw [map_sub, res_pow_smul hU (by simp), res_res, res_res, hmove l (by simp),
        hmove k (by simp), smul_smul, ← mul_pow,
        C.ratio_mul j (by simp) (by simp), sub_self]
    obtain ⟨s, hs⟩ := exists_smul_eq_zero_of_subset (C := C) (show l ∈ ({k, l} : Finset ι) by simp)
      hU _ hzero
    refine ⟨s, ?_⟩
    by_cases hj : j ∈ ({k, l} : Finset ι)
    · rw [Finset.insert_eq_of_mem hj] at hs
      rw [((isUnit_prod_ratio (C := C) (show l ∈ ({k, l} : Finset ι) by simp)).pow s).smul_eq_zero.1
        hs, smul_zero]
    · rw [Finset.prod_insert hj, mul_pow, mul_comm, mul_smul] at hs
      exact ((isUnit_prod_ratio (C := C)
        (show l ∈ ({k, l} : Finset ι) by simp)).pow s).smul_eq_zero.1 hs
  choose s hs using h2
  let s₀ := Finset.univ.sup s
  refine ⟨e₀ + s₀, fun k ↦ C.ratio {k} k j ^ s₀ • x₀ k, fun k l ↦ ?_, ?_⟩
  · have h := congrArg (C.ratio {k, l} l j ^ (s₀ - s (k, l)) • ·) (hs (k, l))
    simp only [smul_zero] at h
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := s) (Finset.mem_univ (k, l))),
      smul_sub, sub_eq_zero] at h
    simp only [res_pow_smul _ (Finset.mem_singleton_self _)]
    rw [h, smul_smul, smul_smul]
    congr 1
    rw [show C.ratio {k, l} l j = C.ratio {k, l} l k * C.ratio {k, l} k j from
      (C.ratio_mul j (by simp) (by simp)).symm]
    ring
  · show C.ratio {j} j j ^ _ • x₀ j = y
    rw [hxj, C.ratio_self (Finset.mem_singleton_self j), one_pow, one_smul]

section Presentation

variable (C) {J : Type} (x : J → ∀ k, ↑(G.obj {k}))

/-- The evaluation of Laurent exponents at twisted sections. -/
def eval (S : Finset ι) {j : ι} (hj : j ∈ S) : ((J × (ι → ℤ)) →₀ B) →ₗ[B] ↑(G.obj S) :=
  Finsupp.linearCombination B fun p ↦
    C.mon S j p.2 • res G (Finset.singleton_subset_iff.2 hj) (x p.1 j)

variable {C x}

omit [DecidableEq ι] in
theorem eval_single (hj : j ∈ S) (p : J × (ι → ℤ)) (b : B) :
    C.eval x S hj (Finsupp.single p b) =
      b • C.mon S j p.2 • res G (Finset.singleton_subset_iff.2 hj) (x p.1 j) :=
  Finsupp.linearCombination_single ..

theorem eval_shift {d : J → ℤ} {m : ℤ} (hj : j ∈ S) {u : ι → ℤ} (hu : ∀ k ∉ S, 0 ≤ u k)
    {z : (J × (ι → ℤ)) →₀ B} (hz : z ∈ terms B d S m) :
    C.eval x S hj (shift u z) = C.mon S j u • C.eval x S hj z := by
  refine terms_induction (motive := fun z ↦ C.eval x S hj (shift u z) =
    C.mon S j u • C.eval x S hj z) (by simp) (fun a b ha hb ↦ by simp [ha, hb])
    (fun p hp b ↦ ?_) hz
  rw [shift_single, eval_single, eval_single, mon_add hj hp.2 hu, smul_comm, mul_comm, mul_smul,
    smul_comm b]

omit [DecidableEq ι] in
theorem eval_res {d : J → ℤ} {m : ℤ} (hj : j ∈ S) (h : S ⊆ T) {z : (J × (ι → ℤ)) →₀ B}
    (hz : z ∈ terms B d S m) : res G h (C.eval x S hj z) = C.eval x T (h hj) z := by
  refine terms_induction (motive := fun z ↦ res G h (C.eval x S hj z) = C.eval x T (h hj) z)
    (by simp) (fun a b ha hb ↦ by simp [ha, hb]) (fun p hp b ↦ ?_) hz
  rw [eval_single, eval_single, map_smul, res_mon_smul h hj hp.2, res_res]

theorem eval_change {e : J → ℕ} (hx : ∀ i, C.IsSection (e i) (x i)) {m : ℤ} (hj : j ∈ S)
    (hl : l ∈ S) {z : (J × (ι → ℤ)) →₀ B} (hz : z ∈ terms B (fun i ↦ (e i : ℤ)) S m) :
    C.eval x S hj z = C.pw S j l m • C.eval x S hl z := by
  refine terms_induction (motive := fun z ↦ C.eval x S hj z = C.pw S j l m • C.eval x S hl z)
    (by simp) (fun a b ha hb ↦ by simp [ha, hb]) (fun p hp b ↦ ?_) hz
  rw [eval_single, eval_single, smul_comm _ b, (hx p.1).res_eq hl hj, mon_change hj hl hp.2,
    ← pw_natCast, smul_smul, smul_smul]
  congr 2
  rw [← hp.1, pw_add hj fun h ↦ absurd hl h]
  ring

variable (x)

/-- The relations of twisted sections in degree `m`. -/
def relations (e : J → ℕ) (m : ℤ) : Submodule B ((J × (ι → ℤ)) →₀ B) :=
  terms B (fun i ↦ (e i : ℤ)) ∅ m ⊓
    ⨅ k, LinearMap.ker (C.eval x {k} (Finset.mem_singleton_self k))

theorem shift_mem_relations {e : J → ℕ} {m : ℤ} {u : ι → ℤ} (hu : ∀ k, 0 ≤ u k)
    {z : (J × (ι → ℤ)) →₀ B} (hz : z ∈ C.relations x e m) :
    shift u z ∈ C.relations x e (m + ∑ k, u k) := by
  simp only [relations, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hz ⊢
  refine ⟨shift_mem_terms subset_rfl (fun k _ ↦ hu k) rfl hz.1, fun k ↦ ?_⟩
  rw [eval_shift _ (fun i _ ↦ hu i) (terms_mono _ (Finset.empty_subset {k}) m hz.1), hz.2 k,
    smul_zero]

end Presentation

/-- Elements whose evaluation vanishes on every chart are saturated relations: the evaluation at
a set is injective on the system of the relations. -/
theorem exists_shift_mem_relations {J : Type} {x : J → ∀ k, ↑(G.obj {k})} {e : J → ℕ}
    (hx : ∀ i, C.IsSection (e i) (x i)) (hj : j ∈ S) {m : ℤ} {z : (J × (ι → ℤ)) →₀ B}
    (hz : z ∈ terms B (fun i ↦ (e i : ℤ)) S m) (hz0 : C.eval x S hj z = 0) :
    ∃ N : ℕ, shift (N • indicator S) z ∈ C.relations x e (m + ∑ k, (N • indicator S) k) := by
  obtain ⟨N, hN⟩ := exists_shift_mem_terms hz
  have hN' (U : Finset ι) := terms_mono (B := B) _ (Finset.empty_subset U) _ hN
  have hS0 : C.eval x S hj (shift (N • indicator S) z) = 0 := by
    rw [eval_shift hj (fun i hi ↦ by simp [indicator, hi]) hz, hz0, smul_zero]
  have hloc (k : ι) : ∃ r : ℕ, (∏ i ∈ S, C.ratio {k} k i) ^ r •
      C.eval x {k} (Finset.mem_singleton_self k) (shift (N • indicator S) z) = 0 := by
    obtain ⟨r, hr⟩ := C.exists_smul_eq_zero (Finset.mem_insert_self k S)
      (C.eval x {k} (Finset.mem_singleton_self k) (shift (N • indicator S) z)) <| by
        rw [eval_res _ _ (hN' {k}), eval_change hx _ (Finset.mem_insert_of_mem hj) (hN' _),
          ← eval_res hj (Finset.subset_insert k S) (hN' S), hS0, map_zero, smul_zero]
    refine ⟨r, ?_⟩
    by_cases hk : k ∈ S
    · rwa [Finset.insert_eq_of_mem hk] at hr
    · rwa [Finset.prod_insert hk, C.ratio_self (Finset.mem_singleton_self k), one_mul] at hr
  choose r hr using hloc
  let R := Finset.univ.sup r
  have hR : ∀ i, 0 ≤ (R • indicator S) i := fun i ↦ by
    simp only [Pi.smul_apply, indicator]; split_ifs <;> simp
  refine ⟨N + R, ?_⟩
  simp only [relations, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  rw [add_smul, ← shift_shift]
  refine ⟨shift_mem_terms subset_rfl (fun i _ ↦ hR i)
    (by simp [Finset.sum_add_distrib, add_assoc]) hN, fun k ↦ ?_⟩
  rw [eval_shift _ (fun i _ ↦ hR i) (hN' {k}), mon_nsmul_indicator,
    show R = R - r k + r k from
      (Nat.sub_add_cancel (Finset.le_sup (f := r) (Finset.mem_univ k))).symm,
    pow_add, mul_smul, hr k, smul_zero]

/-- Twisted sections through generators of a chart generate over every set containing it. -/
theorem exists_eval_eq {J : Type} {x : J → ∀ k, ↑(G.obj {k})} {e : J → ℕ} (hj : j ∈ S)
    {n : ℕ} (i₀ : Fin n → J) (hy : ∀ p : Submodule B (G.obj {j}),
      (∀ i, x (i₀ i) j ∈ p) → (∀ k, ∀ z ∈ p, C.ratio {j} j k • z ∈ p) → p = ⊤)
    (w : G.obj S) : ∃ z ∈ terms B (fun i ↦ (e i : ℤ)) S 0, C.eval x S hj z = w := by
  let d : J → ℤ := fun i ↦ (e i : ℤ)
  have hsing : ({j} : Finset ι) ⊆ S := Finset.singleton_subset_iff.2 hj
  let p : Submodule B (G.obj {j}) :=
    ((terms B d S 0).map (C.eval x S hj)).comap (res G hsing)
  have hp : p = ⊤ := by
    refine hy p (fun i ↦ ?_) fun k v hv ↦ ?_
    · have hmem : (i₀ i, (Pi.single j (-d (i₀ i)) : ι → ℤ)) ∈ exponents d S 0 :=
        ⟨by simp, fun k hk ↦
          (Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun hkj : k = j ↦ hk (hkj ▸ hj)) _).ge⟩
      refine ⟨_, single_mem_terms hmem 1, ?_⟩
      rw [eval_single, one_smul, mon_single, pw_self hj, one_smul]
    · obtain ⟨z, hz, hzv⟩ := hv
      have h₁ : ∀ i ∉ S, 0 ≤ (Pi.single k 1 : ι → ℤ) i := fun i _ ↦ by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have h₂ : ∀ i ∉ S, 0 ≤ (Pi.single j (-1) : ι → ℤ) i := fun i hi ↦
        (Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun hij : i = j ↦ hi (hij ▸ hj)) _).ge
      let u : ι → ℤ := Pi.single k 1 + Pi.single j (-1)
      have hu : ∀ i ∉ S, 0 ≤ u i := fun i hi ↦ add_nonneg (h₁ i hi) (h₂ i hi)
      have hsum : (0 : ℤ) + ∑ i, u i = 0 := by
        simp [u, Pi.add_apply, Finset.sum_add_distrib]
      refine ⟨shift u z, shift_mem_terms subset_rfl hu hsum hz, ?_⟩
      rw [eval_shift hj hu hz, hzv,
        C.res_smul hsing (Finset.mem_singleton_self j) k v, mon_add hj h₁ h₂, mon_single,
        mon_single, pw_self hj, mul_one, ← Int.natCast_one, pw_natCast, pow_one]
  obtain ⟨r, v, hv⟩ := C.exists_res_eq hj w
  obtain ⟨z, hz, hzv⟩ := (show v ∈ p from hp ▸ Submodule.mem_top)
  let u : ι → ℤ := Pi.single j (∑ i, (r • indicator S) i) - r • indicator S
  have hu : ∀ i ∉ S, 0 ≤ u i := fun i hi ↦ by
    simp [u, indicator, hi, Pi.single_eq_of_ne fun hij : i = j ↦ hi (hij ▸ hj)]
  refine ⟨shift u z, shift_mem_terms subset_rfl hu (by simp [u, Finset.sum_sub_distrib]) hz, ?_⟩
  rw [eval_shift hj hu hz, hzv, hv, ← mon_nsmul_indicator, smul_smul,
    ← mon_add hj hu fun i hi ↦ by simp [indicator, hi],
    show u + r • indicator S = _ from sub_add_cancel _ _, mon_single, pw_self hj, one_smul]

/-- Evaluation kills the relations. -/
theorem eval_eq_zero {J J' : Type} {x : J → ∀ k, ↑(G.obj {k})} {e : J → ℕ} {d' : J' → ℤ}
    {g : J' → (J × (ι → ℤ)) →₀ B}
    (hg : ∀ i, g i ∈ terms B (fun i ↦ (e i : ℤ)) ∅ (d' i))
    (hgen : ∀ m, (terms B d' ∅ m).map (map g) ≤ C.relations x e m) (hj : j ∈ S) {m : ℤ}
    {z : (J × (ι → ℤ)) →₀ B} (hz : z ∈ (terms B d' S m).map (map g)) :
    C.eval x S hj z = 0 := by
  obtain ⟨hzS, r, hr⟩ := (mem_map_terms_iff hg).1 hz
  have hr' := hgen _ hr
  simp only [relations, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hr'
  have h := eval_res (C := C) (x := x) (Finset.mem_singleton_self j)
    (Finset.singleton_subset_iff.2 hj) (terms_mono _ (Finset.empty_subset _) _ hr'.1)
  rw [hr'.2 j, map_zero, eval_shift hj (fun i hi ↦ by simp [indicator, hi]) hzS,
    mon_nsmul_indicator] at h
  exact ((isUnit_prod_ratio (C := C) hj).pow r).smul_eq_zero.1 h.symm

/-- On non-empty sets a system with chart ratios is the degree zero system of a finitely presented
graded module. -/
theorem exists_presentation [IsNoetherianRing B] (C : ChartRatios G) :
    ∃ (J J' : Type) (_ : Finite J) (_ : Finite J') (d : J → ℤ) (d' : J' → ℤ)
      (g : J' → (J × (ι → ℤ)) →₀ B),
      (∀ i, g i ∈ terms B d ∅ (d' i)) ∧
        ∃ α : ∀ S : Finset ι, S.Nonempty → ((system B d d' g 0).obj S ≅ G.obj S),
          ∀ {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T),
            (system B d d' g 0).map (homOfLE h) ≫ (α T (hS.mono h)).hom =
              (α S hS).hom ≫ G.map (homOfLE h) := by
  choose n y hy using C.exists_generators
  choose e x hx hxy using fun p : Σ j, Fin (n j) ↦ exists_isSection (C := C) p.1 (y p.1 p.2)
  let d : (Σ j, Fin (n j)) → ℤ := fun i ↦ (e i : ℤ)
  obtain ⟨s, d', g, hg, hgen⟩ := GradedCech.exists_generators d (C.relations x e)
    (fun _ ↦ inf_le_left) fun m k z hz ↦ by
      simpa using shift_mem_relations x (u := Pi.single k 1)
        (fun i ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num) hz
  let φ (S : Finset ι) (hS : S.Nonempty) : (system B d d' g 0).obj S ⟶ G.obj S :=
    subquotientDesc (ModuleCat.ofHom
      ((C.eval x S hS.choose_spec).comp (terms B d S 0).subtype))
      fun z hz ↦ eval_eq_zero hg (fun m ↦ (hgen m).le) hS.choose_spec hz
  have hφ {S : Finset ι} {j : ι} (hj : j ∈ S) (hS : S.Nonempty) (z : terms B d S 0) :
      φ S hS (subquotientMk (terms B d S 0) _ z) = C.eval x S hj z := by
    show C.eval x S hS.choose_spec z = _
    rw [eval_change hx hS.choose_spec hj z.2, pw_zero, one_smul]
  have hiso (S : Finset ι) (hS : S.Nonempty) : IsIso (φ S hS) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    obtain ⟨j, hj⟩ := id hS
    refine ⟨(injective_iff_map_eq_zero (φ S hS).hom).2 fun q hq ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨⟨z, hz⟩, rfl⟩ := subquotientMk_surjective _ _ q
      obtain ⟨N, hN⟩ := exists_shift_mem_relations hx hj hz ((hφ hj hS ⟨z, hz⟩).symm.trans hq)
      exact (subquotientMk_eq_zero_iff _).2 ((mem_map_terms_iff hg).2 ⟨hz, N, hgen _ ▸ hN⟩)
    · obtain ⟨z, hz, hzw⟩ := exists_eval_eq (e := e) hj (fun i ↦ ⟨j, i⟩)
        (fun p h ↦ hy j p fun i ↦ hxy ⟨j, i⟩ ▸ h i) w
      exact ⟨subquotientMk (terms B d S 0) _ ⟨z, hz⟩, (hφ hj hS ⟨z, hz⟩).trans hzw⟩
  refine ⟨_, _, inferInstance, inferInstance, d, d', g, hg,
    fun S hS ↦ @asIso _ _ _ _ (φ S hS) (hiso S hS), fun {S T} hS h ↦ ?_⟩
  refine subquotient_hom_ext fun z ↦ ?_
  show φ T (hS.mono h) (subquotientMk (terms B d T 0) _ (Submodule.inclusion (terms_mono d h 0) z))
    = res G h (φ S hS (subquotientMk (terms B d S 0) _ z))
  obtain ⟨j, hj⟩ := id hS
  rw [hφ (h hj), hφ hj, eval_res hj h z.2]
  rfl

/-- A system with chart ratios has finitely generated Čech cohomology over a Noetherian ring. -/
theorem finite_homology [IsNoetherianRing B] [LinearOrder ι] {G : Finset ι ⥤ ModuleCat.{u} B}
    (C : ChartRatios G) (q : ℕ) :
    Module.Finite B ((FinsetComplex.complex G).homology q) := by
  obtain ⟨J, J', _, _, d, d', g, hg, α, hα⟩ := C.exists_presentation
  have : Module.Finite B ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (.up ℕ) q).obj
      (FinsetComplex.complex (system B d d' g 0))) := GradedCech.finite_homology d d' g hg 0 q
  exact Module.Finite.equiv ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (.up ℕ) q).mapIso
    (complexIso α fun hs h ↦ hα hs h)).toLinearEquiv

end ChartRatios

end GradedCech
