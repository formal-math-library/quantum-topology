/-
Basic lemmas on filtrations of a differential module and the induced filtration on homology.
-/
import Canon.Homology.Filtration
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Lemmas on filtered differential modules

Membership in the induced filtration, monotonicity, the extreme terms, and the elementary
theory of the grading attached to a decreasing filtration of finite length.
-/

namespace FilteredComplex

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

section Induced

variable (d : M →ₗ[R] M) (F : ℤ → Submodule R M)

/-- A homology class lies in the `n`-th term of the induced filtration exactly when it is the
class of a cycle that lies in `F n`. -/
theorem mem_inducedFiltration_iff {n : ℤ}
    {x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)} :
    x ∈ inducedFiltration d F n ↔
      ∃ z : LinearMap.ker d, (z : M) ∈ F n ∧ Submodule.Quotient.mk z = x := by
  simp only [inducedFiltration, Submodule.mem_map, Submodule.mkQ_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

/-- The class of a cycle lying in `F n` lies in the `n`-th term of the induced filtration. -/
theorem mk_mem_inducedFiltration {n : ℤ} (z : LinearMap.ker d) (hz : (z : M) ∈ F n) :
    (Submodule.Quotient.mk z :
      LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ∈
      inducedFiltration d F n :=
  (mem_inducedFiltration_iff d F).2 ⟨z, hz, rfl⟩

/-- A decreasing family induces a decreasing family on homology. -/
theorem inducedFiltration_antitone (hF : Antitone F) : Antitone (inducedFiltration d F) := by
  intro m n hmn x hx
  obtain ⟨z, hz, rfl⟩ := (mem_inducedFiltration_iff d F).1 hx
  exact mk_mem_inducedFiltration d F z (hF hmn hz)

/-- Where the family is the whole module, the induced term is the whole homology. -/
theorem inducedFiltration_eq_top {n : ℤ} (h : F n = ⊤) : inducedFiltration d F n = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact mk_mem_inducedFiltration d F z (by simp [h])

/-- Where the family is zero, the induced term is zero. -/
theorem inducedFiltration_eq_bot {n : ℤ} (h : F n = ⊥) : inducedFiltration d F n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := (mem_inducedFiltration_iff d F).1 hx
  rw [h, Submodule.mem_bot] at hz
  have : z = 0 := Subtype.ext hz
  simp [this]

end Induced

section Grading

variable {F : ℤ → Submodule R M}

/-- The zero element has no grading. -/
theorem not_hasGrading_zero (i : ℤ) : ¬ HasGrading F (0 : M) i :=
  fun h => h.2 (Submodule.zero_mem _)

/-- An element that has a grading is not zero. -/
theorem HasGrading.ne_zero {x : M} {i : ℤ} (h : HasGrading F x i) : x ≠ 0 := by
  rintro rfl
  exact not_hasGrading_zero i h

/-- For a decreasing filtration, an element of grading `i` lies in `F j` exactly when `j ≤ i`. -/
theorem HasGrading.mem_iff (hF : Antitone F) {x : M} {i : ℤ} (h : HasGrading F x i) {j : ℤ} :
    x ∈ F j ↔ j ≤ i := by
  constructor
  · intro hj
    by_contra hij
    exact h.2 (hF (by omega : i + 1 ≤ j) hj)
  · intro hj
    exact hF hj h.1

/-- For a decreasing filtration the grading of an element is unique. -/
theorem HasGrading.unique (hF : Antitone F) {x : M} {i j : ℤ} (hi : HasGrading F x i)
    (hj : HasGrading F x j) : i = j :=
  le_antisymm ((hj.mem_iff hF).1 hi.1) ((hi.mem_iff hF).1 hj.1)

/-- For a decreasing filtration, `x` has grading `i` exactly when `i` is the greatest index of
a term containing `x`. -/
theorem hasGrading_iff_isGreatest (hF : Antitone F) {x : M} {i : ℤ} :
    HasGrading F x i ↔ IsGreatest {j | x ∈ F j} i := by
  constructor
  · intro h
    exact ⟨h.1, fun j hj => (h.mem_iff hF).1 hj⟩
  · rintro ⟨hi, hub⟩
    refine ⟨hi, fun h => ?_⟩
    have := hub h
    omega

/-- In a decreasing filtration that starts at the whole module and ends at zero, every nonzero
element has a grading. -/
theorem exists_hasGrading (hF : Antitone F) {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥) {x : M}
    (hx : x ≠ 0) : ∃ i, HasGrading F x i := by
  have hne : ∃ j, x ∈ F j := ⟨a, by simp [ha]⟩
  have hbdd : ∀ j, x ∈ F j → j ≤ b := by
    intro j hj
    by_contra hjb
    have : x ∈ F b := hF (by omega : b ≤ j) hj
    rw [hb, Submodule.mem_bot] at this
    exact hx this
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd ⟨b, hbdd⟩ hne
  refine ⟨i, hi, fun h => ?_⟩
  have := hmax (i + 1) h
  omega

/-- In such a filtration the grading of a nonzero element lies between the two ends. -/
theorem HasGrading.bounds (hF : Antitone F) {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥) {x : M}
    {i : ℤ} (h : HasGrading F x i) : a ≤ i ∧ i < b := by
  constructor
  · exact (h.mem_iff hF).1 (by simp [ha])
  · by_contra hib
    have : x ∈ F b := hF (by omega : b ≤ i) h.1
    rw [hb, Submodule.mem_bot] at this
    exact h.ne_zero this

/-- Scaling by a unit does not change the grading. -/
theorem hasGrading_smul_iff {c : R} (hc : IsUnit c) {x : M} {i : ℤ} :
    HasGrading F (c • x) i ↔ HasGrading F x i := by
  obtain ⟨u, rfl⟩ := hc
  have key : ∀ j, (u : R) • x ∈ F j ↔ x ∈ F j := fun j =>
    ⟨fun h => by simpa using (F j).smul_mem ((u⁻¹ : Rˣ) : R) h, fun h => (F j).smul_mem _ h⟩
  simp only [HasGrading, key]

/-- The set of gradings of nonzero elements, for a decreasing filtration running from the whole
module at `a` to zero at `b`, lies in the interval from `a` to `b`. -/
theorem gradings_subset_Ico (hF : Antitone F) {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥) :
    {i | ∃ x : M, x ≠ 0 ∧ HasGrading F x i} ⊆ Set.Ico a b := by
  rintro i ⟨x, -, h⟩
  exact h.bounds hF ha hb

end Grading

end FilteredComplex

/-!
# Chain maps of differential modules and induced filtrations

For endomorphisms `d` of `M` and `d'` of `M'`, a linear map `f : M → M'` with `f ∘ d = d' ∘ f`
induces a map `FilteredComplex.homologyMap` from `ker d / im d` to `ker d' / im d'`. It is
compatible with composition, and a chain map that shifts a filtration by `k` induces a map that
shifts the induced filtration by `k`.
-/

namespace FilteredComplex

variable {R M M' M'' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The map induced on homology `ker d / im d → ker d' / im d'` by a linear map `f` that
commutes with the two endomorphisms. -/
def homologyMap (d : M →ₗ[R] M) (d' : M' →ₗ[R] M') (f : M →ₗ[R] M')
    (hf : f ∘ₗ d = d' ∘ₗ f) :
    (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')) :=
  Submodule.mapQ _ _
    (f.restrict (p := LinearMap.ker d) (q := LinearMap.ker d') fun x hx => by
      have h := LinearMap.congr_fun hf x
      simp only [LinearMap.comp_apply] at h
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← h, hx, map_zero])
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨f y, ?_⟩
      have h := LinearMap.congr_fun hf y
      simp only [LinearMap.comp_apply] at h
      simp only [Submodule.coe_subtype] at hy
      simp [LinearMap.restrict_apply, ← h, hy])

variable {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} {d'' : M'' →ₗ[R] M''}

/-- A chain map sends cycles to cycles. -/
theorem map_mem_ker {f : M →ₗ[R] M'} (hf : f ∘ₗ d = d' ∘ₗ f) (z : LinearMap.ker d) :
    f z ∈ LinearMap.ker d' := by
  have h := LinearMap.congr_fun hf z
  simp only [LinearMap.comp_apply] at h
  rw [LinearMap.mem_ker, ← h, z.2, map_zero]

/-- The induced map sends the class of a cycle `z` to the class of `f z`. -/
theorem homologyMap_mk {f : M →ₗ[R] M'} (hf : f ∘ₗ d = d' ∘ₗ f) (z : LinearMap.ker d) :
    homologyMap d d' f hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f z, map_mem_ker hf z⟩ :=
  rfl

/-- The map induced by a composite is the composite of the induced maps. -/
theorem homologyMap_comp {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''} (hf : f ∘ₗ d = d' ∘ₗ f)
    (hg : g ∘ₗ d' = d'' ∘ₗ g) (hgf : (g ∘ₗ f) ∘ₗ d = d'' ∘ₗ (g ∘ₗ f)) :
    homologyMap d d'' (g ∘ₗ f) hgf = homologyMap d' d'' g hg ∘ₗ homologyMap d d' f hf := by
  ext ⟨z, hz⟩
  rfl

/-- The induced map of a composite, applied to a class. -/
theorem homologyMap_comp_apply {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''} (hf : f ∘ₗ d = d' ∘ₗ f)
    (hg : g ∘ₗ d' = d'' ∘ₗ g) (hgf : (g ∘ₗ f) ∘ₗ d = d'' ∘ₗ (g ∘ₗ f))
    (x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :
    homologyMap d d'' (g ∘ₗ f) hgf x = homologyMap d' d'' g hg (homologyMap d d' f hf x) := by
  rw [homologyMap_comp hf hg hgf]
  rfl

/-- The induced map depends only on the chain map. -/
theorem homologyMap_congr {f g : M →ₗ[R] M'} (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d = d' ∘ₗ g)
    (h : f = g) : homologyMap d d' f hf = homologyMap d d' g hg := by
  subst h
  rfl

/-- A chain map that carries `F i` into `F' (i + k)` induces a map that carries the `i`-th term
of the induced filtration into the `(i + k)`-th. -/
theorem homologyMap_mem_inducedFiltration {f : M →ₗ[R] M'} (hf : f ∘ₗ d = d' ∘ₗ f)
    {F : ℤ → Submodule R M} {F' : ℤ → Submodule R M'} {i j : ℤ}
    (hF : ∀ x ∈ F i, f x ∈ F' j)
    {x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)}
    (hx : x ∈ inducedFiltration d F i) :
    homologyMap d d' f hf x ∈ inducedFiltration d' F' j := by
  obtain ⟨z, hz, rfl⟩ := (mem_inducedFiltration_iff d F).1 hx
  rw [homologyMap_mk]
  exact mk_mem_inducedFiltration d' F' _ (hF _ hz)

end FilteredComplex

/-!
# The degree filtration of a module with a basis

For a basis `b` and a degree `q` on its index set, `FilteredComplex.degreeFiltration b q n` is
spanned by the basis vectors of degree at least `n`. An element lies in it when all the basis
vectors in its support have degree at least `n`, so the grading of a nonzero element is the
least degree in its support.
-/

namespace FilteredComplex

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (b : Module.Basis ι R M) (q : ι → ℤ)

/-- The filtration of a module with a basis `b` by an integer degree `q` on the basis: the
`n`-th term is spanned by the basis vectors of degree at least `n`. -/
def degreeFiltration (n : ℤ) : Submodule R M :=
  Submodule.span R (b '' {i | n ≤ q i})

/-- An element lies in the `n`-th term of the degree filtration exactly when every basis vector
in its support has degree at least `n`. -/
theorem mem_degreeFiltration_iff {n : ℤ} {x : M} :
    x ∈ degreeFiltration b q n ↔ ∀ i ∈ (b.repr x).support, n ≤ q i := by
  rw [degreeFiltration, b.mem_span_image]
  rfl

/-- A basis vector of degree at least `n` lies in the `n`-th term. -/
theorem basis_mem_degreeFiltration {n : ℤ} {i : ι} (h : n ≤ q i) :
    b i ∈ degreeFiltration b q n :=
  Submodule.subset_span ⟨i, h, rfl⟩

/-- The degree filtration is decreasing. -/
theorem degreeFiltration_antitone : Antitone (degreeFiltration b q) := by
  intro m n hmn
  exact Submodule.span_mono (Set.image_mono fun i (hi : n ≤ q i) => hmn.trans hi)

/-- Below all degrees the degree filtration is the whole module. -/
theorem degreeFiltration_eq_top {n : ℤ} (h : ∀ i, n ≤ q i) : degreeFiltration b q n = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  exact (mem_degreeFiltration_iff b q).2 fun i _ => h i

/-- Above all degrees the degree filtration is zero. -/
theorem degreeFiltration_eq_bot {n : ℤ} (h : ∀ i, q i < n) : degreeFiltration b q n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [mem_degreeFiltration_iff] at hx
  have : b.repr x = 0 := by
    ext i
    by_contra hi
    have := hx i (Finsupp.mem_support_iff.2 hi)
    exact absurd (h i) (by omega)
  simpa using this

/-- On a finite index set the degree filtration has finite length. -/
theorem exists_degreeFiltration_bounds [Finite ι] :
    ∃ lo hi : ℤ, degreeFiltration b q lo = ⊤ ∧ degreeFiltration b q hi = ⊥ := by
  obtain ⟨lo, hlo⟩ := (Set.finite_range q).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range q).bddAbove
  refine ⟨lo, hi + 1, degreeFiltration_eq_top b q fun i => hlo ⟨i, rfl⟩,
    degreeFiltration_eq_bot b q fun i => ?_⟩
  have := hhi ⟨i, rfl⟩
  omega

/-- A nonzero element has grading `n` for the degree filtration exactly when `n` is the least
degree of a basis vector in its support. -/
theorem hasGrading_degreeFiltration_iff {n : ℤ} {x : M} :
    HasGrading (degreeFiltration b q) x n ↔
      (∀ i ∈ (b.repr x).support, n ≤ q i) ∧ ∃ i ∈ (b.repr x).support, q i = n := by
  rw [HasGrading, mem_degreeFiltration_iff, mem_degreeFiltration_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    push Not at h2
    obtain ⟨i, hi, hlt⟩ := h2
    exact ⟨i, hi, le_antisymm (by omega) (h1 i hi)⟩
  · rintro ⟨h1, i, hi, rfl⟩
    refine ⟨h1, fun h => ?_⟩
    have := h i hi
    omega

/-- A basis vector has grading equal to its degree. -/
theorem hasGrading_basis [Nontrivial R] (i : ι) : HasGrading (degreeFiltration b q) (b i) (q i) := by
  rw [hasGrading_degreeFiltration_iff]
  simp

/-- A function on a finite type lies in the `n`-th term of the filtration by a degree `q`, for
the standard basis, exactly when it vanishes at the points of degree less than `n`. -/
theorem mem_degreeFiltration_basisFun_iff {κ : Type*} [Finite κ] (q : κ → ℤ) {n : ℤ}
    {f : κ → R} :
    f ∈ degreeFiltration (Pi.basisFun R κ) q n ↔ ∀ i, f i ≠ 0 → n ≤ q i := by
  rw [mem_degreeFiltration_iff]
  simp [Finsupp.mem_support_iff]

end FilteredComplex
