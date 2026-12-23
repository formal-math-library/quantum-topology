/-
Tests for relatively graded filtered complexes and their homotopy equivalences.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.FloerAnalysis.TriangleMap
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Tests for `FloerAnalysis.AreFilteredHomotopyEquivalent`

* The relative gradings are exactly the relations that are zero on the diagonal, change sign and
  add; one in `ℤ` is the difference of an integer function, one modulo `n` sees residues only.
* The subcomplexes of all sufficiently large levels are the whole complex; generators at all the
  levels `0, 1, 2, …` form no complex, generators at all the levels `0, -1, -2, …` do.
* It is reflexive on complexes, symmetric and transitive.
* With the relative degree `M x - M y` of an integer grading it is filtered chain homotopy
  equivalence of `GridConcordance.FilteredComplex`s up to one shift of the grading.
* A pair `x ↦ y` of a differential is a complex exactly when the degree drops by one and the
  level does not rise; it is equivalent to the zero complex exactly when the two levels agree.
* The hat complex of the right-handed trefoil is equivalent to one generator when the Alexander
  filtration is forgotten, and to one generator at no level when it is kept.
* With every degree allowed it is the equivalence built from `IsFilteredChainMap` and
  `AreFilteredHomotopic`.
* Without differentials the number of generators, their levels, their relative degrees and the
  partition into parts with a common grading are invariants; a common shift is not, and a grading
  modulo two only sees the parity.
-/

namespace FloerAnalysis
namespace FilteredEquivalenceSanity

open GridConcordance (FilteredComplex FilteredHomotopyEquivalent)

section Supports

variable {G G' : Type*}

/-- A member of the support of the image of a chain comes from a generator of the chain. -/
theorem exists_mem_support_of_mem_support_apply (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2))
    (v : G →₀ ZMod 2) {y : G'} (hy : y ∈ (F v).support) :
    ∃ x ∈ v.support, y ∈ (F (Finsupp.single x 1)).support := by
  classical
  by_contra hcon
  push Not at hcon
  refine Finsupp.mem_support_iff.1 hy ?_
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [← mul_one (v x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    Finsupp.notMem_support_iff.1 (hcon x hx), smul_zero]

/-- A map that sends the generators in `s` into the span of `t` sends the span of `s` there. -/
theorem apply_mem_supported (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) {s : Set G}
    {t : Set G'} (h : ∀ x ∈ s, ∀ y ∈ (F (Finsupp.single x 1)).support, y ∈ t) {v : G →₀ ZMod 2}
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) s) :
    F v ∈ Finsupp.supported (ZMod 2) (ZMod 2) t := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := exists_mem_support_of_mem_support_apply F v hy
  exact h x (hv hx) y hxy

/-- Conversely the image of a generator in `s` then lies over `t`. -/
theorem mem_of_mem_support_apply (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) {s : Set G}
    {t : Set G'} (h : ∀ v ∈ Finsupp.supported (ZMod 2) (ZMod 2) s,
      F v ∈ Finsupp.supported (ZMod 2) (ZMod 2) t) {x : G} (hx : x ∈ s) {y : G'}
    (hy : y ∈ (F (Finsupp.single x 1)).support) : y ∈ t :=
  h _ (Finsupp.single_mem_supported _ _ hx) hy

end Supports

/-! ### Relative gradings -/

section Gradings

variable {G Γ : Type*} [Preorder Γ] {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {deg : G → G → ℤ → Prop} {A : G → Γ}

/-- Being a relative grading is the same as being zero on the diagonal, changing sign and
adding. -/
theorem isRelativelyGradedComplex_iff_laws :
    IsRelativelyGradedComplex d deg A ↔
      d ∘ₗ d = 0 ∧ ((∀ x, deg x x 0) ∧ (∀ x y m, deg x y m → deg y x (-m)) ∧
        ∀ x y z m n, deg x y m → deg y z n → deg x z (m + n)) ∧
      (∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, deg x y 1 ∧ A y ≤ A x) ∧ ∃ s, ∀ x, A x ≤ s :=
  ⟨fun h => ⟨h.d_comp_d, ⟨h.deg_self, h.deg_symm, h.deg_add⟩,
      fun x y hy => ⟨h.deg_of_mem_support x y hy, h.level_le_of_mem_support x y hy⟩,
      h.exists_level_le⟩,
    fun ⟨hd, ⟨h0, h1, h2⟩, h3, h4⟩ => ⟨hd, exists_grading_of_laws h0 h1 h2,
      fun x y hy => (h3 x y hy).1, fun x y hy => (h3 x y hy).2, h4⟩⟩

/-- **The filtration of the source.**  The spans of the generators of level at most `s` increase
with `s`, are kept by the differential and are the whole complex for all sufficiently large
`s`. -/
theorem filtration_laws (h : IsRelativelyGradedComplex d deg A) :
    Monotone (fun s => Finsupp.supported (ZMod 2) (ZMod 2) {x | A x ≤ s}) ∧
      (∀ s, ∀ v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x ≤ s},
        d v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x ≤ s}) ∧
      ∃ s₀, ∀ s, s₀ ≤ s → Finsupp.supported (ZMod 2) (ZMod 2) {x | A x ≤ s} = ⊤ := by
  refine ⟨fun s t hst => Finsupp.supported_mono fun x hx => le_trans hx hst,
    fun s v hv => apply_mem_supported d
      (fun x hx y hy => (h.level_le_of_mem_support x y hy).trans hx) hv, ?_⟩
  obtain ⟨s₀, hs₀⟩ := h.exists_level_le
  refine ⟨s₀, fun s hs => ?_⟩
  rw [Set.eq_univ_of_forall (s := {x | A x ≤ s}) fun x => (hs₀ x).trans hs,
    Finsupp.supported_univ]

/-- One generator at each of the levels `0, 1, 2, …`: no level holds the whole complex, and this
is no filtered complex. -/
theorem not_isRelativelyGradedComplex_unbounded :
    ¬ IsRelativelyGradedComplex (0 : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (fun n => (n : ℤ)) := fun h => by
  obtain ⟨s, hs⟩ := h.exists_level_le
  have := hs (s.toNat + 1)
  omega

/-- One generator at each of the levels `0, -1, -2, …`: this is a filtered complex, although the
levels are not bounded below. -/
theorem isRelativelyGradedComplex_descending :
    IsRelativelyGradedComplex (0 : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (fun n => -(n : ℤ)) where
  d_comp_d := by simp
  exists_grading := ⟨⊤, fun _ => 0, fun _ => 0, fun _ _ _ => rfl, fun x y m => by
    simp [Int.modEq_zero_iff]⟩
  deg_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy
  exists_level_le := ⟨0, fun n => by omega⟩

/-- **The grading of the source.**  If any two generators have a relative degree, and one only,
then this degree is the difference of one integer function. -/
theorem exists_function_of_existsUnique (h : IsRelativelyGradedComplex d deg A)
    (hone : ∀ x y, ∃! m, deg x y m) :
    ∃ M : G → ℤ, ∀ x y m, deg x y m ↔ M x - M y = m := by
  obtain ⟨part, δ, gr, -, hdeg⟩ := h.exists_grading
  refine ⟨gr, fun x y m => ?_⟩
  obtain ⟨a, ha, huniq⟩ := hone x y
  have hgr : deg x y (gr x - gr y) := (hdeg x y _).2 ⟨((hdeg x y a).1 ha).1, Int.ModEq.refl _⟩
  exact ⟨fun hm => (huniq _ hgr).trans (huniq m hm).symm, fun hm => hm ▸ hgr⟩

/-- The degrees of a generator over itself are the multiples of one number, and the degrees of
one generator over another, if there are any, a residue class modulo it. -/
theorem exists_modulus (h : IsRelativelyGradedComplex d deg A) (x : G) :
    ∃ N : ℕ, (∀ m, deg x x m ↔ (N : ℤ) ∣ m) ∧
      ∀ y m n, deg x y m → (deg x y n ↔ (N : ℤ) ∣ n - m) := by
  obtain ⟨part, δ, gr, -, hdeg⟩ := h.exists_grading
  refine ⟨δ x, fun m => ?_, fun y m n hm => ?_⟩
  · rw [hdeg, sub_self, Int.modEq_comm, Int.modEq_iff_dvd, sub_zero]
    exact ⟨fun h' => h'.2, fun h' => ⟨part.refl x, h'⟩⟩
  · obtain ⟨hxy, hm⟩ := (hdeg x y m).1 hm
    rw [hdeg, ← Int.modEq_iff_dvd]
    exact ⟨fun h' => hm.trans h'.2.symm, fun h' => ⟨hxy, h'.symm.trans hm⟩⟩

/-- A grading modulo `n` on one part has as its degrees the whole residue classes. -/
theorem isRelativelyGradedComplex_modEq (n : ℕ) (M : G → ℤ) :
    IsRelativelyGradedComplex (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => m ≡ M x - M y [ZMOD n]) (fun _ => (0 : ℤ)) where
  d_comp_d := by simp
  exists_grading := ⟨⊤, fun _ => n, M, fun _ _ _ => rfl,
    fun x y m => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩
  deg_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy
  exists_level_le := ⟨0, fun _ => le_rfl⟩

/-- A degree of `x` over `y` without one of `y` over `x` is no relative grading. -/
theorem not_isRelativelyGradedComplex_one_way :
    ¬ IsRelativelyGradedComplex (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => x ≤ y ∧ m = 0) (fun _ => (0 : ℤ)) := fun h => by
  simpa using (h.deg_symm 0 1 0 ⟨by decide, rfl⟩).1

/-- A degree with two values over a pair and one over a generator itself is no relative
grading. -/
theorem not_isRelativelyGradedComplex_two_values :
    ¬ IsRelativelyGradedComplex (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => if x = y then m = 0 else m = 1 ∨ m = -1) (fun _ => (0 : ℤ)) := fun h => by
  have := h.deg_add 0 1 0 1 1 (by simp) (by simp)
  simp at this

/-- A modulus that differs between two generators with a common degree is no relative grading. -/
theorem not_isRelativelyGradedComplex_lopsided :
    ¬ IsRelativelyGradedComplex (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x _ m => x = 0 → m = 0) (fun _ => (0 : ℤ)) := fun h => by
  simpa using h.deg_symm 1 0 5 (by simp) rfl

end Gradings

/-! ### An equivalence relation -/

section Relation

variable {G G' G'' Γ : Type*} [Preorder Γ]
  {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop} {A : G → Γ}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {A' : G' → Γ}
  {d'' : (G'' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)} {deg'' : G'' → G'' → ℤ → Prop}
  {A'' : G'' → Γ}

/-- A complex is equivalent to itself. -/
theorem equivalent_refl (hc : IsRelativelyGradedComplex d deg A) :
    AreFilteredHomotopyEquivalent d deg A d deg A := by
  classical
  refine ⟨hc, hc, LinearMap.id, LinearMap.id, 0, 0, (· = ·), ?_, ?_, ?_, ?_, ?_, by simp,
    by simp, by ext; simp, by ext; simp⟩
  · intro x y hy
    rw [LinearMap.id_apply, Finsupp.mem_support_single] at hy
    exact ⟨hy.1.symm, by rw [hy.1]⟩
  · intro x y hy
    rw [LinearMap.id_apply, Finsupp.mem_support_single] at hy
    exact ⟨hy.1, by rw [hy.1]⟩
  · rintro x x' y y' m rfl rfl
    exact Iff.rfl
  · simp
  · simp

/-- The relation is symmetric. -/
theorem equivalent_symm (h : AreFilteredHomotopyEquivalent d deg A d' deg' A') :
    AreFilteredHomotopyEquivalent d' deg' A' d deg A := by
  obtain ⟨hc, hc', f, g, k, k', R, hf, hg, hR, hk, hk', hfd, hgd, hgf, hfg⟩ := h
  exact ⟨hc', hc, g, f, k', k, fun x' x => R x x', hg, hf,
    fun x' x y' y m hx hy => (hR x x' y y' m hx hy).symm, hk', hk, hgd, hfd, hfg, hgf⟩

/-- The homotopy of a composite of two equivalences. -/
theorem composite_homotopy {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {f' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}
    {g' : (G'' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {l : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (hfd : f ∘ₗ d = d' ∘ₗ f) (hgd : g ∘ₗ d' = d ∘ₗ g)
    (hgf : d ∘ₗ k + k ∘ₗ d = g ∘ₗ f - LinearMap.id)
    (hl : d' ∘ₗ l + l ∘ₗ d' = g' ∘ₗ f' - LinearMap.id) :
    d ∘ₗ (k + g ∘ₗ l ∘ₗ f) + (k + g ∘ₗ l ∘ₗ f) ∘ₗ d =
      (g ∘ₗ g') ∘ₗ (f' ∘ₗ f) - LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun hgf x
  have h2 := congrArg g (LinearMap.congr_fun hl (f x))
  have h3 := LinearMap.congr_fun hgd (l (f x))
  have h4 := LinearMap.congr_fun hfd x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_add, map_sub] at h1 h2 h3 h4 ⊢
  rw [← h3, h4]
  calc d (k x) + g (d' (l (f x))) + (k (d x) + g (l (d' (f x))))
      = (d (k x) + k (d x)) + (g (d' (l (f x))) + g (l (d' (f x)))) := by abel
    _ = (g (f x) - x) + (g (g' (f' (f x))) - g (f x)) := by rw [h1, h2]
    _ = g (g' (f' (f x))) - x := by abel

/-- The supports of the composite homotopy. -/
theorem composite_homotopy_support {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {l : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {R : G → G' → Prop}
    (hf : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R x x' ∧ A' x' ≤ A x)
    (hg : ∀ x', ∀ x ∈ (g (Finsupp.single x' 1)).support, R x x' ∧ A x ≤ A' x')
    (hR : ∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m))
    (hk : ∀ x, ∀ y ∈ (k (Finsupp.single x 1)).support, deg y x 1 ∧ A y ≤ A x)
    (hl : ∀ x', ∀ y' ∈ (l (Finsupp.single x' 1)).support, deg' y' x' 1 ∧ A' y' ≤ A' x') (x : G) :
    ∀ y ∈ ((k + g ∘ₗ l ∘ₗ f) (Finsupp.single x 1)).support, deg y x 1 ∧ A y ≤ A x := by
  classical
  intro y hy
  rcases Finset.mem_union.1 (Finsupp.support_add hy) with hy | hy
  · exact hk x y hy
  obtain ⟨y', hy', hgy⟩ := exists_mem_support_of_mem_support_apply g _ hy
  obtain ⟨x', hx', hly⟩ := exists_mem_support_of_mem_support_apply l _ hy'
  obtain ⟨hdeg, hle⟩ := hl x' y' hly
  exact ⟨(hR y y' x x' 1 (hg y' y hgy).1 (hf x x' hx').1).2 hdeg,
    ((hg y' y hgy).2.trans hle).trans (hf x x' hx').2⟩

/-- The relation is transitive. -/
theorem equivalent_trans (h₁ : AreFilteredHomotopyEquivalent d deg A d' deg' A')
    (h₂ : AreFilteredHomotopyEquivalent d' deg' A' d'' deg'' A'') :
    AreFilteredHomotopyEquivalent d deg A d'' deg'' A'' := by
  obtain ⟨hc, -, f, g, k, k', R, hf, hg, hR, hk, hk', hfd, hgd, hgf, hfg⟩ := h₁
  obtain ⟨-, hc'', f', g', l, l', R', hf', hg', hR', hl, hl', hfd', hgd', hgf', hfg'⟩ := h₂
  refine ⟨hc, hc'', f' ∘ₗ f, g ∘ₗ g', k + g ∘ₗ l ∘ₗ f, l' + f' ∘ₗ k' ∘ₗ g',
    fun x x'' => ∃ x', R x x' ∧ R' x' x'', ?_, ?_, ?_,
    composite_homotopy_support hf hg hR hk hl,
    composite_homotopy_support (R := fun x'' x' => R' x' x'') hg' hf'
      (fun x'' x' y'' y' m hx hy => (hR' x' x'' y' y'' m hx hy).symm) hl' hk',
    ?_, ?_, composite_homotopy hfd hgd hgf hgf', composite_homotopy hgd' hfd' hfg' hfg⟩
  · intro x x'' hx
    obtain ⟨x', hx', hx''⟩ := exists_mem_support_of_mem_support_apply f' _ hx
    exact ⟨⟨x', (hf x x' hx').1, (hf' x' x'' hx'').1⟩, (hf' x' x'' hx'').2.trans (hf x x' hx').2⟩
  · intro x'' x hx
    obtain ⟨x', hx', hxx⟩ := exists_mem_support_of_mem_support_apply g _ hx
    exact ⟨⟨x', (hg x' x hxx).1, (hg' x'' x' hx').1⟩, (hg x' x hxx).2.trans (hg' x'' x' hx').2⟩
  · rintro x x'' y y'' m ⟨x', hx, hx'⟩ ⟨y', hy, hy'⟩
    exact (hR x x' y y' m hx hy).trans (hR' x' x'' y' y'' m hx' hy')
  · rw [LinearMap.comp_assoc, hfd, ← LinearMap.comp_assoc, hfd', LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hgd', ← LinearMap.comp_assoc, hgd, LinearMap.comp_assoc]

end Relation

/-! ### The graded case -/

section Graded

/-- The relative degree of an integer grading. -/
def degreeOf {G : Type*} (M : G → ℤ) (x y : G) (m : ℤ) : Prop := M x - M y = m

/-- It is a relative grading with one part and modulus zero. -/
theorem exists_grading_degreeOf {G : Type*} (M : G → ℤ) :
    ∃ (part : Setoid G) (δ : G → ℕ) (gr : G → ℤ), (∀ x y, part x y → δ x = δ y) ∧
      ∀ x y m, degreeOf M x y m ↔ part x y ∧ m ≡ gr x - gr y [ZMOD δ x] :=
  ⟨⊤, fun _ => 0, M, fun _ _ _ => rfl, fun x y m => by
    simp [degreeOf, Int.modEq_zero_iff, eq_comm]⟩

/-- A finitely generated filtered complex with the difference of its gradings is a relatively
graded filtered complex. -/
theorem isRelativelyGradedComplex_filteredComplex (C : FilteredComplex) :
    IsRelativelyGradedComplex C.d (degreeOf C.maslov) C.level where
  d_comp_d := C.d_comp_d
  exists_grading := exists_grading_degreeOf C.maslov
  deg_of_mem_support x y hy := by
    have := C.maslov_of_mem_support x y hy
    simp only [degreeOf]
    omega
  level_le_of_mem_support := C.level_le_of_mem_support
  exists_level_le := (Set.finite_range C.level).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩

/-- **The link.**  With the differences of integer gradings the relation is filtered chain
homotopy equivalence up to one shift of the grading. -/
theorem equivalent_iff_exists_shift (C C' : FilteredComplex) :
    AreFilteredHomotopyEquivalent C.d (degreeOf C.maslov) C.level C'.d (degreeOf C'.maslov)
        C'.level ↔
      ∃ c : ℤ, FilteredHomotopyEquivalent C.grading C.filtration C.d
        (fun e => C'.grading (e + c)) C'.filtration C'.d := by
  constructor
  · rintro ⟨-, -, f, g, k, k', R, hf, hg, hR, hk, hk', hfd, hgd, hgf, hfg⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ x x', R x x' → C'.maslov x' = C.maslov x + c := by
      by_cases hne : ∃ x x', R x x'
      · obtain ⟨x₀, x₀', h₀⟩ := hne
        refine ⟨C'.maslov x₀' - C.maslov x₀, fun x x' hx => ?_⟩
        have := (hR x x' x₀ x₀' (C.maslov x - C.maslov x₀) hx h₀).1 rfl
        simp only [degreeOf] at this
        omega
      · push Not at hne
        exact ⟨0, fun x x' hx => absurd hx (hne x x')⟩
    have hC' : GridConcordance.FilteredHomotopyEquivalent.IsComplex
        (fun e => C'.grading (e + c)) C'.filtration C'.d := by
      obtain ⟨b, hb⟩ := (Set.finite_range C'.level).bddAbove
      have h := GridConcordance.FilteredHomotopyEquivalent.IsComplex.of_supported
        (R := ZMod 2) (deg := fun x => C'.maslov x - c) (lev := C'.level) (d := C'.d)
        (fun x y hy => ⟨by have := C'.maslov_of_mem_support x y hy; omega,
          C'.level_le_of_mem_support x y hy⟩)
        (fun _ => LinearMap.congr_fun C'.d_comp_d _) ⟨b, fun x => hb ⟨x, rfl⟩⟩
      simp only [sub_eq_iff_eq_add] at h
      exact h
    refine ⟨c, GridConcordance.FilteredComplex.isComplex C, hC', f, g, k, k',
      fun e v hv => apply_mem_supported f ?_ hv,
      fun e v hv => apply_mem_supported g ?_ hv, fun e v hv => apply_mem_supported k ?_ hv,
      fun e v hv => apply_mem_supported k' ?_ hv, fun s v hv => apply_mem_supported f ?_ hv,
      fun s v hv => apply_mem_supported g ?_ hv, fun s v hv => apply_mem_supported k ?_ hv,
      fun s v hv => apply_mem_supported k' ?_ hv, hfd, hgd, hgf, hfg⟩
    · intro x (hx : C.maslov x = e) y hy
      show C'.maslov y = e + c
      rw [hc x y (hf x y hy).1, hx]
    · intro x (hx : C'.maslov x = e + c) y hy
      have := hc y x (hg x y hy).1
      show C.maslov y = e
      omega
    · intro x (hx : C.maslov x = e) y hy
      have : C.maslov y - C.maslov x = 1 := (hk x y hy).1
      show C.maslov y = e + 1
      omega
    · intro x (hx : C'.maslov x = e + c) y hy
      have : C'.maslov y - C'.maslov x = 1 := (hk' x y hy).1
      show C'.maslov y = e + 1 + c
      omega
    · exact fun x hx y hy => (hf x y hy).2.trans hx
    · exact fun x hx y hy => (hg x y hy).2.trans hx
    · exact fun x hx y hy => (hk x y hy).2.trans hx
    · exact fun x hx y hy => (hk' x y hy).2.trans hx
  · rintro ⟨c, -, -, f, g, k, k', hfM, hgM, hkM, hk'M, hfA, hgA, hkA, hk'A, hfd, hgd, hgf, hfg⟩
    refine ⟨isRelativelyGradedComplex_filteredComplex C,
      isRelativelyGradedComplex_filteredComplex C', f, g, k, k',
      fun x x' => C'.maslov x' = C.maslov x + c, ?_, ?_, ?_, ?_, ?_, hfd, hgd, hgf, hfg⟩
    · exact fun x y hy => ⟨mem_of_mem_support_apply f (hfM (C.maslov x)) rfl hy,
        mem_of_mem_support_apply f (hfA (C.level x)) (le_refl (C.level x)) hy⟩
    · intro x y hy
      have h : C.maslov y = C'.maslov x - c :=
        mem_of_mem_support_apply g (hgM (C'.maslov x - c))
          (show C'.maslov x = C'.maslov x - c + c by omega) hy
      exact ⟨by omega, mem_of_mem_support_apply g (hgA (C'.level x)) (le_refl (C'.level x)) hy⟩
    · intro x x' y y' m hx hy
      simp only [degreeOf]
      omega
    · intro x y hy
      have h : C.maslov y = C.maslov x + 1 :=
        mem_of_mem_support_apply k (hkM (C.maslov x)) rfl hy
      exact ⟨show C.maslov y - C.maslov x = 1 by omega,
        mem_of_mem_support_apply k (hkA (C.level x)) (le_refl (C.level x)) hy⟩
    · intro x y hy
      have h : C'.maslov y = C'.maslov x - c + 1 + c :=
        mem_of_mem_support_apply k' (hk'M (C'.maslov x - c))
          (show C'.maslov x = C'.maslov x - c + c by omega) hy
      exact ⟨show C'.maslov y - C'.maslov x = 1 by omega,
        mem_of_mem_support_apply k' (hk'A (C'.level x)) (le_refl (C'.level x)) hy⟩

/-- In particular equivalent filtered complexes are equivalent here. -/
theorem equivalent_of_filteredComplex {C C' : FilteredComplex} (h : C.Equivalent C') :
    AreFilteredHomotopyEquivalent C.d (degreeOf C.maslov) C.level C'.d (degreeOf C'.maslov)
      C'.level :=
  (equivalent_iff_exists_shift C C').2 ⟨0, by simpa [FilteredComplex.Equivalent] using h⟩

end Graded

/-! ### Two generators -/

section Pairs

/-- The differential `0 ↦ 1` on two generators. -/
noncomputable def pairD : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![Finsupp.single 1 1, 0]

/-- The pair sends `0` to `1`. -/
theorem pairD_zero : pairD (Finsupp.single 0 1) = Finsupp.single 1 1 := by
  simp [pairD]

/-- The pair sends `1` to zero. -/
theorem pairD_one : pairD (Finsupp.single 1 1) = 0 := by
  simp [pairD]

/-- A pair is a complex exactly when the degree drops by one and the level does not rise. -/
theorem isRelativelyGradedComplex_pair_iff (M A : Fin 2 → ℤ) :
    IsRelativelyGradedComplex pairD (degreeOf M) A ↔ M 0 - M 1 = 1 ∧ A 1 ≤ A 0 := by
  constructor
  · intro h
    have h1 : (1 : Fin 2) ∈ (pairD (Finsupp.single 0 1)).support := by simp [pairD_zero]
    exact ⟨h.deg_of_mem_support 0 1 h1, h.level_le_of_mem_support 0 1 h1⟩
  · rintro ⟨hM, hA⟩
    have key : ∀ x, ∀ y ∈ (pairD (Finsupp.single x 1)).support, x = 0 ∧ y = 1 := by
      intro x y hy
      fin_cases x
      · simpa [pairD_zero, Finsupp.mem_support_single] using hy
      · simp [pairD_one] at hy
    refine ⟨?_, exists_grading_degreeOf M, fun x y hy => ?_, fun x y hy => ?_,
      (Set.finite_range A).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩⟩
    · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      fin_cases x <;> simp [pairD_zero, pairD_one]
    · obtain ⟨rfl, rfl⟩ := key x y hy; exact hM
    · obtain ⟨rfl, rfl⟩ := key x y hy; exact hA

/-- An endomorphism whose square is not zero is no differential. -/
theorem not_isRelativelyGradedComplex_id (deg : Fin 1 → Fin 1 → ℤ → Prop) :
    ¬ IsRelativelyGradedComplex (LinearMap.id : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] _) deg
      (fun _ => (0 : ℤ)) := fun h => by
  have := LinearMap.congr_fun h.d_comp_d (Finsupp.single 0 1)
  simp at this

/-- The complex with no generators. -/
theorem isRelativelyGradedComplex_empty :
    IsRelativelyGradedComplex (0 : (Fin 0 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ _ => False)
      (fun _ => (0 : ℤ)) where
  d_comp_d := by simp
  exists_grading := exists_grading_of_laws (fun x => Fin.elim0 x) (fun x => Fin.elim0 x)
    fun x => Fin.elim0 x
  deg_of_mem_support x := Fin.elim0 x
  level_le_of_mem_support x := Fin.elim0 x
  exists_level_le := ⟨0, fun _ => le_rfl⟩

/-- A cancelling pair is equivalent to zero when, and only when, it is cancelled inside one
level: the filtration is seen. -/
theorem pair_equivalent_empty_iff {M A : Fin 2 → ℤ} (hM : M 0 - M 1 = 1) (hA : A 1 ≤ A 0) :
    AreFilteredHomotopyEquivalent pairD (degreeOf M) A (0 : (Fin 0 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun _ _ _ => False) (fun _ => (0 : ℤ)) ↔ A 0 = A 1 := by
  classical
  constructor
  · rintro ⟨-, -, f, g, k, k', R, -, -, -, hk, -, -, -, hgf, -⟩
    have hf0 : f (Finsupp.single 1 1) = 0 := Subsingleton.elim _ _
    have h1 := LinearMap.congr_fun hgf (Finsupp.single 1 1)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, pairD_one,
      map_zero, add_zero, LinearMap.id_apply, hf0, zero_sub] at h1
    have h0 : (0 : Fin 2) ∈ (k (Finsupp.single 1 1)).support := by
      by_contra h0
      have h2 : (1 : Fin 2) ∈ (pairD (k (Finsupp.single 1 1))).support := by simp [h1]
      obtain ⟨x, hx, hy⟩ := exists_mem_support_of_mem_support_apply pairD _ h2
      fin_cases x
      · exact h0 hx
      · simp [pairD_one] at hy
    exact le_antisymm (hk 1 0 h0).2 hA
  · intro heq
    refine ⟨(isRelativelyGradedComplex_pair_iff M A).2 ⟨hM, hA⟩, isRelativelyGradedComplex_empty,
      0, 0, Finsupp.linearCombination (ZMod 2) ![0, Finsupp.single 0 1], 0, fun _ _ => False,
      by simp, by simp, fun _ x' => Fin.elim0 x', ?_, by simp, by simp, by simp, ?_, by
        exact Finsupp.lhom_ext' fun x => Fin.elim0 x⟩
    · intro x y hy
      fin_cases x
      · simp at hy
      · simp at hy
        subst hy
        exact ⟨hM, heq.le⟩
    · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      fin_cases x <;> simp [pairD_zero, pairD_one, ZModModule.neg_eq_self]

/-- A pair that drops the level is a complex. -/
theorem pair_level_complex :
    IsRelativelyGradedComplex
      (Finsupp.linearCombination (ZMod 2) ![Finsupp.single (1 : Fin 2) (1 : ZMod 2), 0])
      (fun x y m => (![1, 0] : Fin 2 → ℤ) x - (![1, 0] : Fin 2 → ℤ) y = m)
      (![1, 0] : Fin 2 → ℤ) :=
  (isRelativelyGradedComplex_pair_iff ![1, 0] ![1, 0]).2 ⟨by simp, by simp⟩

/-- A pair inside one level is cancelled. -/
theorem pair_equivalent_empty :
    AreFilteredHomotopyEquivalent
      (Finsupp.linearCombination (ZMod 2) ![Finsupp.single (1 : Fin 2) (1 : ZMod 2), 0])
      (fun x y m => (![1, 0] : Fin 2 → ℤ) x - (![1, 0] : Fin 2 → ℤ) y = m) (fun _ => (0 : ℤ))
      (0 : (Fin 0 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ _ => False) (fun _ => (0 : ℤ)) :=
  (pair_equivalent_empty_iff (M := ![1, 0]) (A := fun _ => 0) (by simp) le_rfl).2 rfl

/-- A pair that drops the level is not cancelled. -/
theorem not_pair_drop_equivalent_empty :
    ¬ AreFilteredHomotopyEquivalent
      (Finsupp.linearCombination (ZMod 2) ![Finsupp.single (1 : Fin 2) (1 : ZMod 2), 0])
      (fun x y m => (![1, 0] : Fin 2 → ℤ) x - (![1, 0] : Fin 2 → ℤ) y = m) (![1, 0] : Fin 2 → ℤ)
      (0 : (Fin 0 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ _ => False) (fun _ => (0 : ℤ)) := fun h => by
  simpa using (pair_equivalent_empty_iff (M := ![1, 0]) (A := ![1, 0]) (by simp) (by simp)).1 h

end Pairs

/-! ### The hat complex of the right-handed trefoil -/

section Trefoil

/-- The differential of the three generators `a`, `b`, `c`: it sends `b` to `c`. -/
noncomputable def trefoilD : (Fin 3 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 3 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![0, Finsupp.single 2 1, 0]

/-- The Maslov gradings `0, -1, -2`. -/
def trefoilDegree : Fin 3 → ℤ := ![0, -1, -2]

/-- The Alexander levels `1, 0, -1`. -/
def trefoilLevel : Fin 3 → ℤ := ![1, 0, -1]

/-- The differential of a generator. -/
theorem trefoilD_single (x : Fin 3) : trefoilD (Finsupp.single x 1) =
    if x = 1 then Finsupp.single 2 1 else 0 := by
  fin_cases x <;> simp [trefoilD]

/-- It is a relatively graded filtered complex, with or without the Alexander levels. -/
theorem isRelativelyGradedComplex_trefoil (A : Fin 3 → ℤ) (hA : A 2 ≤ A 1) :
    IsRelativelyGradedComplex trefoilD (degreeOf trefoilDegree) A where
  d_comp_d := Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    fin_cases x <;> simp [trefoilD_single]
  exists_grading := exists_grading_degreeOf trefoilDegree
  deg_of_mem_support x y hy := by
    fin_cases x <;> simp [trefoilD_single] at hy
    subst hy
    simp [degreeOf, trefoilDegree]
  level_le_of_mem_support x y hy := by
    fin_cases x <;> simp [trefoilD_single] at hy
    subst hy
    exact hA
  exists_level_le := (Set.finite_range A).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩

/-- With the filtration forgotten it is equivalent to one generator, the homology of the
three-sphere. -/
theorem trefoil_equivalent_point :
    AreFilteredHomotopyEquivalent trefoilD (degreeOf trefoilDegree) (fun _ => (0 : ℤ))
      (0 : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] _) (degreeOf fun _ => 0) (fun _ => (0 : ℤ)) := by
  classical
  refine ⟨isRelativelyGradedComplex_trefoil _ le_rfl,
    ⟨by simp, exists_grading_degreeOf _, by simp, by simp, 0, fun _ => le_rfl⟩,
    Finsupp.linearCombination (ZMod 2) ![Finsupp.single 0 1, 0, 0],
    Finsupp.linearCombination (ZMod 2) ![Finsupp.single 0 1],
    Finsupp.linearCombination (ZMod 2) ![0, 0, Finsupp.single 1 1], 0, fun x _ => x = 0,
    ?_, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · intro x y hy
    fin_cases x <;> simp at hy
    exact ⟨rfl, le_rfl⟩
  · intro x y hy
    fin_cases x
    simp at hy
    exact ⟨hy, le_rfl⟩
  · rintro x x' y y' m rfl rfl
    simp [degreeOf]
  · intro x y hy
    fin_cases x <;> simp at hy
    subst hy
    exact ⟨show trefoilDegree 1 - trefoilDegree 2 = 1 by simp [trefoilDegree], le_rfl⟩
  all_goals
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [trefoilD_single, ZModModule.neg_eq_self]

/-- With the Alexander filtration it is equivalent to one generator at no level: the filtered
type remembers the knot. -/
theorem not_trefoil_equivalent_point (a : ℤ) :
    ¬ AreFilteredHomotopyEquivalent trefoilD (degreeOf trefoilDegree) trefoilLevel
      (0 : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] _) (degreeOf fun _ => 0) (fun _ => a) := by
  rintro ⟨-, -, f, g, k, k', R, -, -, -, hk, -, hfd, -, hgf, -⟩
  have hd1 : trefoilD (Finsupp.single 1 1) = Finsupp.single 2 1 := by simp [trefoilD_single]
  have hd2 : trefoilD (Finsupp.single 2 1) = 0 := by simp [trefoilD_single]
  have hf : f (Finsupp.single 2 1) = 0 := by
    simpa [hd1] using LinearMap.congr_fun hfd (Finsupp.single 1 1)
  have h1 := LinearMap.congr_fun hgf (Finsupp.single 2 1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, hd2, map_zero,
    add_zero, LinearMap.id_apply, hf, zero_sub] at h1
  have h2 : (2 : Fin 3) ∈ (trefoilD (k (Finsupp.single 2 1))).support := by simp [h1]
  obtain ⟨x, hx, hy⟩ := exists_mem_support_of_mem_support_apply trefoilD _ h2
  fin_cases x <;> simp [trefoilD_single] at hy
  have := (hk 2 1 hx).2
  simp [trefoilLevel] at this

end Trefoil

/-! ### Complexes without differential -/

section ZeroDifferential

variable {G G' Γ : Type*} [PartialOrder Γ] {deg : G → G → ℤ → Prop} {A : G → Γ}
  {deg' : G' → G' → ℤ → Prop} {A' : G' → Γ}

/-- Without differential every generator is joined by the relation to one of the same level. -/
theorem exists_partner
    (h : AreFilteredHomotopyEquivalent (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] _) deg A
      (0 : (G' →₀ ZMod 2) →ₗ[ZMod 2] _) deg' A') :
    ∃ R : G → G' → Prop, (∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m)) ∧
      ∀ x, ∃ x', R x x' ∧ A' x' = A x := by
  obtain ⟨-, -, f, g, k, k', R, hf, hg, hR, -, -, -, -, hgf, -⟩ := h
  refine ⟨R, hR, fun x => ?_⟩
  have h1 : g (f (Finsupp.single x 1)) = Finsupp.single x 1 := by
    have := LinearMap.congr_fun hgf (Finsupp.single x 1)
    exact sub_eq_zero.1 (by simpa using this.symm)
  have hx : x ∈ (g (f (Finsupp.single x 1))).support := by rw [h1]; simp
  obtain ⟨x', hx', hgx⟩ := exists_mem_support_of_mem_support_apply g _ hx
  exact ⟨x', (hf x x' hx').1, le_antisymm (hf x x' hx').2 (hg x' x hgx).2⟩

/-- Without differential the number of generators is an invariant. -/
theorem card_eq_of_equivalent [Finite G] [Finite G']
    (h : AreFilteredHomotopyEquivalent (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] _) deg A
      (0 : (G' →₀ ZMod 2) →ₗ[ZMod 2] _) deg' A') : Nat.card G = Nat.card G' := by
  obtain ⟨-, -, f, g, k, k', R, -, -, -, -, -, -, -, hgf, hfg⟩ := h
  simp only [LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at hgf hfg
  replace hgf : g ∘ₗ f = LinearMap.id := LinearMap.ext fun v =>
    sub_eq_zero.1 (LinearMap.congr_fun hgf v).symm
  replace hfg : f ∘ₗ g = LinearMap.id := LinearMap.ext fun v =>
    sub_eq_zero.1 (LinearMap.congr_fun hfg v).symm
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  have := (LinearEquiv.ofLinearMap f g hfg hgf).finrank_eq
  rwa [Module.finrank_finsupp_self, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at this

end ZeroDifferential

section TwoGenerators

/-- Two generators without differential form a complex for every grading and levels. -/
theorem isRelativelyGradedComplex_zero (M A : Fin 2 → ℤ) :
    IsRelativelyGradedComplex (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (degreeOf M) A where
  d_comp_d := by simp
  exists_grading := exists_grading_degreeOf M
  deg_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy
  exists_level_le := (Set.finite_range A).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩

/-- Two generators in two parts without a common grading. -/
theorem isRelativelyGradedComplex_parts :
    IsRelativelyGradedComplex (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => x = y ∧ m = 0) (fun _ => (0 : ℤ)) where
  d_comp_d := by simp
  exists_grading := ⟨⊥, fun _ => 0, fun _ => 0, fun _ _ _ => rfl, fun x y m => by
    simp [Int.modEq_zero_iff]⟩
  deg_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy
  exists_level_le := ⟨0, fun _ => le_rfl⟩

/-- Two generators with a grading modulo two. -/
theorem isRelativelyGradedComplex_even (M : Fin 2 → ℤ) :
    IsRelativelyGradedComplex (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => Even (M x - M y - m)) (fun _ => (0 : ℤ)) where
  d_comp_d := by simp
  exists_grading := ⟨⊤, fun _ => 2, M, fun _ _ _ => rfl, fun x y m => by
    simp [Int.modEq_iff_dvd, even_iff_two_dvd]⟩
  deg_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy
  exists_level_le := ⟨0, fun _ => le_rfl⟩

/-- A common shift of the grading is allowed. -/
theorem equivalent_shift (M A : Fin 2 → ℤ) (c : ℤ) :
    AreFilteredHomotopyEquivalent (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (degreeOf M) A
      (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (degreeOf fun i => M i + c) A := by
  rw [show degreeOf (fun i => M i + c) = degreeOf M by funext x y m; simp [degreeOf]]
  exact equivalent_refl (isRelativelyGradedComplex_zero M A)

/-- The relative degree is an invariant: degrees `0, 1` are not degrees `0, 0`. -/
theorem not_equivalent_degree :
    ¬ AreFilteredHomotopyEquivalent (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (degreeOf ![0, 1])
      (fun _ => (0 : ℤ)) (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (degreeOf ![0, 0])
      (fun _ => (0 : ℤ)) := fun h => by
  obtain ⟨R, hR, hpart⟩ := exists_partner h
  obtain ⟨x', hx, -⟩ := hpart 0
  obtain ⟨y', hy, -⟩ := hpart 1
  have := (hR 0 x' 1 y' (-1) hx hy).1 (by simp [degreeOf])
  fin_cases x' <;> fin_cases y' <;> simp [degreeOf] at this

/-- The levels are an invariant: levels `0, 0` are not levels `0, 1`. -/
theorem not_equivalent_level :
    ¬ AreFilteredHomotopyEquivalent (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (![0, 1] : Fin 2 → ℤ) (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (![0, 0] : Fin 2 → ℤ) := fun h => by
  obtain ⟨R, -, hpart⟩ := exists_partner h
  obtain ⟨x', -, hx⟩ := hpart 1
  fin_cases x' <;> simp at hx

/-- Two parts without a common grading are not one part. -/
theorem not_equivalent_parts :
    ¬ AreFilteredHomotopyEquivalent (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => x = y ∧ m = 0) (fun _ => (0 : ℤ))
      (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0) (fun _ => (0 : ℤ)) := fun h => by
  obtain ⟨R, hR, hpart⟩ := exists_partner h
  obtain ⟨x', hx, -⟩ := hpart 0
  obtain ⟨y', hy, -⟩ := hpart 1
  have := (hR 0 x' 1 y' 0 hx hy).2 rfl
  simp at this

/-- A grading modulo two sees only the parity: degrees `0, 2` are then degrees `0, 0`. -/
theorem equivalent_even :
    AreFilteredHomotopyEquivalent (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => Even ((![0, 2] : Fin 2 → ℤ) x - (![0, 2] : Fin 2 → ℤ) y - m))
      (fun _ => (0 : ℤ)) (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun _ _ m => Even m) (fun _ => (0 : ℤ)) := by
  have e : (fun (x y : Fin 2) m => Even ((![0, 2] : Fin 2 → ℤ) x - (![0, 2] : Fin 2 → ℤ) y - m)) =
      fun _ _ m => Even m := by
    funext x y m
    fin_cases x <;> fin_cases y <;> simp [Int.even_sub, parity_simps]
  have h := isRelativelyGradedComplex_even ![0, 2]
  rw [e] at h ⊢
  exact equivalent_refl h

/-- The differential is seen: a cancelling pair is not the same two generators without
differential. -/
theorem not_pair_equivalent_zero :
    ¬ AreFilteredHomotopyEquivalent
      (Finsupp.linearCombination (ZMod 2) ![Finsupp.single (1 : Fin 2) (1 : ZMod 2), 0])
      (fun x y m => (![1, 0] : Fin 2 → ℤ) x - (![1, 0] : Fin 2 → ℤ) y = m) (fun _ => (0 : ℤ))
      (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _)
      (fun x y m => (![1, 0] : Fin 2 → ℤ) x - (![1, 0] : Fin 2 → ℤ) y = m) (fun _ => (0 : ℤ)) :=
  fun h => by
    simpa using card_eq_of_equivalent (equivalent_trans (equivalent_symm h) pair_equivalent_empty)

/-- One generator is not two. -/
theorem not_equivalent_card :
    ¬ AreFilteredHomotopyEquivalent (0 : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (fun _ => (0 : ℤ)) (0 : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (fun _ => (0 : ℤ)) := fun h => by
  simpa using card_eq_of_equivalent h

/-- A generator has degree zero over itself in every complex. -/
theorem not_isRelativelyGradedComplex_no_degree :
    ¬ IsRelativelyGradedComplex (0 : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ _ => False)
      (fun _ => (0 : ℤ)) := fun h => h.deg_self 0

/-- One generator cannot be raised by a level. -/
theorem not_equivalent_level_one :
    ¬ AreFilteredHomotopyEquivalent (0 : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (fun _ => (0 : ℤ)) (0 : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] _) (fun _ _ m => m = 0)
      (fun _ => (1 : ℤ)) := fun h => by
  obtain ⟨R, -, hpart⟩ := exists_partner h
  obtain ⟨x', -, hx⟩ := hpart 0
  simp at hx

end TwoGenerators

section Ungraded

variable {G G' Γ : Type*} [Preorder Γ]
  {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {A : G → Γ}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {A' : G' → Γ}

/-- With every degree allowed the equivalence is that of filtered complexes with levels bounded
above: filtered chain maps in the two directions whose composites are filtered chain homotopic to
the identities. -/
theorem equivalent_ungraded_iff :
    AreFilteredHomotopyEquivalent d (fun _ _ _ => True) A d' (fun _ _ _ => True) A' ↔
      (DoesNotRaiseLevel Finsupp.basisSingleOne A A d ∧ d ∘ₗ d = 0 ∧ ∃ s, ∀ x, A x ≤ s) ∧
      (DoesNotRaiseLevel Finsupp.basisSingleOne A' A' d' ∧ d' ∘ₗ d' = 0 ∧ ∃ s, ∀ x, A' x ≤ s) ∧
      ∃ f g, IsFilteredChainMap Finsupp.basisSingleOne A A' d d' f ∧
        IsFilteredChainMap Finsupp.basisSingleOne A' A d' d g ∧
        AreFilteredHomotopic Finsupp.basisSingleOne A A d d (g ∘ₗ f) LinearMap.id ∧
        AreFilteredHomotopic Finsupp.basisSingleOne A' A' d' d' (f ∘ₗ g) LinearMap.id := by
  simp only [IsFilteredChainMap, AreFilteredHomotopic, DoesNotRaiseLevel,
    Finsupp.coe_basisSingleOne]
  constructor
  · rintro ⟨hd, hd', f, g, h, h', R, hf, hg, -, hh, hh', cf, cg, e, e'⟩
    exact ⟨⟨hd.level_le_of_mem_support, hd.d_comp_d, hd.exists_level_le⟩,
      ⟨hd'.level_le_of_mem_support, hd'.d_comp_d, hd'.exists_level_le⟩, f, g,
      ⟨cf.symm, fun x y hy => (hf x y hy).2⟩, ⟨cg.symm, fun x y hy => (hg x y hy).2⟩,
      ⟨h, fun x y hy => (hh x y hy).2, e.symm⟩, ⟨h', fun x y hy => (hh' x y hy).2, e'.symm⟩⟩
  · rintro ⟨⟨hd, dd, hs⟩, ⟨hd', dd', hs'⟩, f, g, ⟨cf, hf⟩, ⟨cg, hg⟩, ⟨h, hh, e⟩, ⟨h', hh', e'⟩⟩
    exact ⟨⟨dd, exists_grading_of_laws (fun _ => trivial) (fun _ _ _ _ => trivial)
          fun _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, hd, hs⟩,
      ⟨dd', exists_grading_of_laws (fun _ => trivial) (fun _ _ _ _ => trivial)
          fun _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, hd', hs'⟩,
      f, g, h, h', fun _ _ => True, fun x y hy => ⟨trivial, hf x y hy⟩,
      fun x y hy => ⟨trivial, hg x y hy⟩, fun _ _ _ _ _ _ _ => Iff.rfl,
      fun x y hy => ⟨trivial, hh x y hy⟩, fun x y hy => ⟨trivial, hh' x y hy⟩,
      cf.symm, cg.symm, e.symm, e'.symm⟩

end Ungraded

end FilteredEquivalenceSanity
end FloerAnalysis
