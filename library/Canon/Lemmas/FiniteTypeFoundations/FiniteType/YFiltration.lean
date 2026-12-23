/-
The Y-filtration of the span of a Y-equivalence class.
-/
import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.FiniteTypeFoundations.JacobiCategory.Strutless
import Canon.Lemmas.FiniteTypeFoundations.Topology.DegreeMono
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.InternalDegree

/-!
# The Y-filtration and universality

The alternating sums of surgeries along `k` disjoint Y-graphs span the `k`-th step of the
Y-filtration of the rational span of a Y-equivalence class; invariants of degree at most `n` are
the functionals that kill step `n + 1`. A family of values which carries the Y-filtration to the
filtration by internal degree, injectively on the graded quotients, therefore gives all
invariants of degree at most `n` through its truncation at internal degree `n`.

## Main definitions

* `FiniteTypeFoundations.zMap`: a family of values, extended linearly.
* `FiniteTypeFoundations.strutless`: the series without struts of one internal degree.

## Main results

* `FiniteTypeFoundations.isDegreeLE_iff_vanishes`, `yFiltration_antitone`.
* `FiniteTypeFoundations.universality_of_filtered`: the universal invariant.
* `FiniteTypeFoundations.mem_yFiltration_succ`: injectivity on a graded quotient from a section.
-/

open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The values, extended linearly. -/
def zMap {M₀ : LagrangianClass g f} (z : yGraphClass M₀ → topSubstantial ℚ g f) :
    (yGraphClass M₀ →₀ ℚ) →ₗ[ℚ] JacobiSeries ℚ (Fin g ⊕ Fin f) :=
  (topSubstantial ℚ g f).subtype ∘ₗ Finsupp.linearCombination ℚ z

/-- The series of diagrams without strut of internal degree `k`. -/
abbrev strutless (g f k : ℕ) : Submodule ℚ (JacobiSeries ℚ (Fin g ⊕ Fin f)) :=
  JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) k

/-- The linear extension at an alternating sum. -/
theorem linearCombination_alternatingSum {A : Type*} {k : ℕ} (u : A → ℚ)
    (W : Finset (Fin k) → A) :
    Finsupp.linearCombination ℚ u
        (∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1) =
      ∑ p : Finset (Fin k), (-1 : ℤ) ^ p.card • u (W p) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul, smul_eq_mul]
  push_cast
  rfl

/-- **Degree at most `n` is vanishing on step `n + 1` of the Y-filtration.** -/
theorem isDegreeLE_iff_vanishes (M₀ : LagrangianClass g f) (n : ℕ) (u : yGraphClass M₀ → ℚ) :
    IsDegreeLE (yGraphClass M₀) n u ↔
      ∀ x ∈ yFiltration M₀ (n + 1), Finsupp.linearCombination ℚ u x = 0 := by
  constructor
  · intro h x hx
    refine LinearMap.mem_ker.mp (Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr ?_) hx)
    obtain ⟨c, M, hM, P, G, U, κ, R, W, hG, hd, hR, rfl⟩ := hy
    exact (linearCombination_alternatingSum u W).trans (h c M hM P G U κ R W hG hd hR)
  · intro h c M hM P G U κ R W hG hd hR
    exact (linearCombination_alternatingSum u W).symm.trans
      (h _ (Submodule.subset_span ⟨c, M, hM, P, G, U, κ, R, W, hG, hd, hR, rfl⟩))

/-- The Y-filtration decreases. -/
theorem yFiltration_antitone (M₀ : LagrangianClass g f) : Antitone (yFiltration M₀) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rcases k with _ | n
  · exact le_top
  intro x hx
  by_contra hno
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
  have hu : Finsupp.linearCombination ℚ (fun c => φ (Finsupp.single c 1)) = φ := by
    ext c
    simp
  refine hφx ?_
  rw [← hu]
  refine (isDegreeLE_iff_vanishes M₀ (n + 1) _).mp (IsDegreeLE.succ ?_) x hx
  rw [isDegreeLE_iff_vanishes, hu]
  intro y hy
  exact (Submodule.eq_bot_iff _).mp hφ _ (Submodule.mem_map_of_mem hy)

/-- The i-filtration decreases. -/
theorem JacobiSeries.iFilter_antitone (k : Type*) [CommRing k] (C : Type) :
    Antitone (JacobiSeries.iFilter k C) :=
  fun _ _ h => biInf_mono fun _ hi => Finset.range_mono h hi

/-- A functional that vanishes where a linear map lands in a subspace factors through that map
by a functional that vanishes on the subspace. -/
theorem exists_comp_eq_of_preimage_le {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (Z : V →ₗ[K] W) (P : Submodule K W) (L : V →ₗ[K] K)
    (h : ∀ x, Z x ∈ P → L x = 0) :
    ∃ φ : W →ₗ[K] K, (∀ x ∈ P, φ x = 0) ∧ ∀ x, φ (Z x) = L x := by
  have hle : LinearMap.ker (P.mkQ ∘ₗ Z) ≤ LinearMap.ker L := fun x hx =>
    h x ((Submodule.Quotient.mk_eq_zero P).mp hx)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (P.mkQ ∘ₗ Z)).liftQ L hle ∘ₗ
      (P.mkQ ∘ₗ Z).quotKerEquivRange.symm.toLinearMap)
  refine ⟨ψ ∘ₗ P.mkQ, fun x hx => ?_, fun x => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx,
      map_zero]
  · have e := LinearMap.congr_fun hψ ⟨(P.mkQ ∘ₗ Z) x, LinearMap.mem_range_self _ _⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply] at e
    refine e.trans ?_
    exact (congrArg _ ((P.mkQ ∘ₗ Z).quotKerEquivRange_symm_apply_image x
      (LinearMap.mem_range_self _ x))).trans (Submodule.liftQ_apply _ _ x)

/-- **Universality**: values that carry the Y-filtration to the i-filtration and are injective on
the graded quotients give every invariant of degree at most `n` by their truncation. -/
theorem universality_of_filtered {M₀ : LagrangianClass g f}
    (z : yGraphClass M₀ → topSubstantial ℚ g f)
    (h1 : ∀ k, ∀ x ∈ yFiltration M₀ k, zMap z x ∈ JacobiSeries.iFilter ℚ _ k)
    (h2 : ∀ k, ∀ x ∈ yFiltration M₀ k, zMap z x ∈ JacobiSeries.iFilter ℚ _ (k + 1) →
      x ∈ yFiltration M₀ (k + 1))
    (n : ℕ) (u : yGraphClass M₀ → ℚ) :
    IsDegreeLE (yGraphClass M₀) n u ↔
      ∃ φ : topSubstantial ℚ g f →ₗ[ℚ] ℚ,
        (∀ x : topSubstantial ℚ g f,
          x.1 ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (n + 1) → φ x = 0) ∧
        ∀ c, u c = φ (z c) := by
  rw [isDegreeLE_iff_vanishes]
  let P : Submodule ℚ (topSubstantial ℚ g f) :=
    (JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (n + 1)).comap (topSubstantial ℚ g f).subtype
  have hker : ∀ x, zMap z x ∈ JacobiSeries.iFilter ℚ _ (n + 1) → x ∈ yFiltration M₀ (n + 1) := by
    intro x hx
    have key : ∀ k ≤ n + 1, x ∈ yFiltration M₀ k := by
      intro k
      induction k with
      | zero => exact fun _ => Submodule.mem_top
      | succ k ih =>
        exact fun hk => h2 k x (ih (by omega)) (JacobiSeries.iFilter_antitone ℚ _ hk hx)
    exact key _ le_rfl
  constructor
  · intro h
    obtain ⟨φ, hφ, hu⟩ := exists_comp_eq_of_preimage_le (Finsupp.linearCombination ℚ z) P
      (Finsupp.linearCombination ℚ u) fun x hx => h x (hker x (Submodule.mem_comap.mp hx))
    refine ⟨φ, fun x hx => hφ x (Submodule.mem_comap.mpr hx), fun c => ?_⟩
    simpa using (hu (Finsupp.single c 1)).symm
  · rintro ⟨φ, hφ, hu⟩ x hx
    have e : Finsupp.linearCombination ℚ u = φ ∘ₗ Finsupp.linearCombination ℚ z := by
      ext c
      simp [hu]
    rw [e, LinearMap.comp_apply]
    exact hφ _ (h1 _ x hx)

/-- Two projections to stable conditions commute. -/
theorem DiagramSpace.keep_keep_comm {k : Type*} [CommRing k] {C : Type}
    {P Q : DiagramSpace.Condition C} (hP : P.Stable) (hQ : Q.Stable) (x : DiagramSpace k C) :
    DiagramSpace.keep k hP (DiagramSpace.keep k hQ x) =
      DiagramSpace.keep k hQ (DiagramSpace.keep k hP x) := by
  refine LinearMap.congr_fun (f := (DiagramSpace.keep k hP).comp (DiagramSpace.keep k hQ))
    (g := (DiagramSpace.keep k hQ).comp (DiagramSpace.keep k hP))
    (DiagramSpace.hom_ext fun p L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs with h h' <;> simp [DiagramSpace.keep_of, *]

/-- A projection to a stable condition is idempotent. -/
theorem DiagramSpace.keep_keep_self {k : Type*} [CommRing k] {C : Type}
    {P : DiagramSpace.Condition C} (hP : P.Stable) (x : DiagramSpace k C) :
    DiagramSpace.keep k hP (DiagramSpace.keep k hP x) = DiagramSpace.keep k hP x := by
  refine LinearMap.congr_fun (f := (DiagramSpace.keep k hP).comp (DiagramSpace.keep k hP))
    (g := DiagramSpace.keep k hP) (DiagramSpace.hom_ext fun p L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs with h <;> simp [DiagramSpace.keep_of, *]

/-- A series without struts of internal degree `k` has its part of that degree only. -/
theorem iDegreePart_of_mem_strutless {k : ℕ} {d : JacobiSeries ℚ (Fin g ⊕ Fin f)}
    (hd : d ∈ strutless g f k) : JacobiSeries.iDegreePart ℚ _ k d = d := by
  obtain ⟨a, rfl⟩ := hd
  refine GradedCompletion.ext fun n => ?_
  simp only [JacobiSeries.iDegreePart, JacobiSeries.yPart, LinearMap.comp_apply,
    GradedCompletion.component_mapL]
  rw [DiagramSpace.keep_keep_comm, DiagramSpace.keep_keep_self]

/-- A unit of i-degree `0` does not hide a series of higher i-filter. -/
theorem mem_iFilter_of_expStruts_mul {C : Type} [Fintype C] (A : Matrix C C ℚ) {n : ℕ}
    {d : JacobiSeries ℚ C} (h : JacobiSeries.expStruts ℚ A * d ∈ JacobiSeries.iFilter ℚ C n) :
    d ∈ JacobiSeries.iFilter ℚ C n := by
  have h0 : JacobiSeries.expStruts ℚ (-A) ∈ JacobiSeries.iFilter ℚ C 0 := by
    simp [JacobiSeries.iFilter]
  have e := JacobiSeries.iFilter_mul h0 h
  rwa [← mul_assoc, mul_comm (JacobiSeries.expStruts ℚ (-A)),
    SmallPairings.expStruts_mul_expStruts_neg A (-A) (add_neg_cancel A), one_mul,
    Nat.zero_add] at e

/-- **Injectivity on a graded quotient of the Y-filtration** from a map of diagrams onto it that
the values undo. -/
theorem mem_yFiltration_succ {M₀ : LagrangianClass g f}
    (z : yGraphClass M₀ → topSubstantial ℚ g f)
    (A : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ)
    (h1 : ∀ k, ∀ x ∈ yFiltration M₀ k, zMap z x ∈ JacobiSeries.iFilter ℚ _ k)
    (k : ℕ) (S : strutless g f k →ₗ[ℚ] (yGraphClass M₀ →₀ ℚ))
    (hS : yFiltration M₀ k ≤ LinearMap.range S ⊔ yFiltration M₀ (k + 1))
    (hz : ∀ d, zMap z (S d) - JacobiSeries.expStruts ℚ A * d.1 ∈
      JacobiSeries.iFilter ℚ _ (k + 1)) :
    ∀ x ∈ yFiltration M₀ k, zMap z x ∈ JacobiSeries.iFilter ℚ _ (k + 1) →
      x ∈ yFiltration M₀ (k + 1) := by
  intro x hx hzx
  obtain ⟨_, ⟨d, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp (hS hx)
  have hzS : zMap z (S d) ∈ JacobiSeries.iFilter ℚ _ (k + 1) := by
    rw [map_add] at hzx
    simpa using sub_mem hzx (h1 (k + 1) y hy)
  have hd : d.1 ∈ JacobiSeries.iFilter ℚ _ (k + 1) :=
    mem_iFilter_of_expStruts_mul A (by simpa using sub_mem hzS (hz d))
  have hd0 : d = 0 := by
    refine Subtype.ext ?_
    simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker] at hd
    rw [← iDegreePart_of_mem_strutless d.2]
    exact hd k (Finset.self_mem_range_succ k)
  rw [hd0, map_zero, zero_add]
  exact hy

end FiniteTypeFoundations

end
