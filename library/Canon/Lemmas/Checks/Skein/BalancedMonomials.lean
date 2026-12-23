/-
Balanced monomials and intersection numbers of the edges with closed curves.
-/
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# Balanced monomials as intersection numbers

The square root Chekhov–Fock algebra of an ideal triangulation is spanned by the balanced
monomials: in every face the exponents of the three sides have an even sum.  Modulo two these
exponents are the intersection numbers of the edges with a class in the first homology of the
surface.  Every such class is carried by finitely many disjoint simple closed curves which cross
the edges transversally, and its intersection number with an edge is the number of crossings; the
statement is proved in this form.

## Main results

* `Checks.BalancedMonomials.crossings_mem_balancedExponents`: every closed curve crosses the edges
  in balanced numbers.
* `Checks.BalancedMonomials.monomial_mem_balanced_iff_exists_curves`: a monomial is balanced exactly
  when its exponents are, modulo two, the numbers of crossings with a system of closed curves.
-/

open scoped Manifold ContDiff
open Set Surface Surface.IdealTriangulation

noncomputable section

namespace Checks.BalancedMonomials

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- The number of times in one period at which the closed curve `γ`, of period `1`, is on the
edge `e`. -/
def crossings (lam : IdealTriangulation S F E) (γ : ℝ → S) (e : E) : ℕ :=
  {s ∈ Ico (0 : ℝ) 1 | γ s ∈ lam.edgeSet e}.ncard

section Cut

variable {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- At the cut time `t j` the curve is on the edge of its side `a j` of the face `f j`, and on no
other. -/
theorem apply_mem_edgeSet_iff (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) (e : E) :
    γ (t j) ∈ lam.edgeSet e ↔ lam.side (f j) (a j) = e := by
  obtain ⟨x, hx, -, hs⟩ := h.isSidePoint_start j
  have h1 : γ (t j) ∈ lam.edgeSet (lam.side (f j) (a j)) := hs ▸ lam.faceMap_mem_edgeSet hx
  refine ⟨fun h2 => ?_, fun h2 => h2 ▸ h1⟩
  by_contra hne
  exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) h1 h2

/-- The times of one period at which a cut curve is on the edge `e`. -/
theorem setOf_apply_mem_edgeSet (h : lam.IsCutStructure γ m t f a b y)
    (hp : Function.Periodic γ 1) (e : E) :
    {s ∈ Ico (0 : ℝ) 1 | γ s ∈ lam.edgeSet e} =
      (fun j : ℕ => Int.fract (t j)) '' {j | j < m ∧ lam.side (f j) (a j) = e} := by
  have hfract : ∀ r, γ (Int.fract r) = γ r := fun r => by
    have := hp.sub_zsmul_eq (x := r) ⌊r⌋
    rwa [zsmul_one] at this
  ext s
  constructor
  · rintro ⟨hs, hse⟩
    obtain ⟨j, rfl⟩ := (h.mem_edgeSet_iff s).1 ⟨e, hse⟩
    have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
    have h0 := Int.emod_nonneg j hm.ne'
    have hj : ((j % m).toNat : ℤ) = j % m := Int.toNat_of_nonneg h0
    have hdiv : j = j % m + j / m * m := by rw [mul_comm]; exact (Int.emod_add_mul_ediv j m).symm
    refine ⟨(j % m).toNat, ⟨?_, ?_⟩, ?_⟩
    · have := Int.emod_lt_of_pos j hm
      omega
    · rw [hj, ← h.f_add_mul _ (j / m), ← h.a_add_mul _ (j / m), ← hdiv]
      exact (apply_mem_edgeSet_iff h j e).1 hse
    · have h1 := h.t_add_mul (j % m) (j / m)
      rw [← hdiv] at h1
      show Int.fract (t ((j % m).toNat : ℤ)) = t j
      rw [hj, ← Int.fract_add_intCast _ (j / m), ← h1]
      exact Int.fract_eq_self.2 hs
  · rintro ⟨j, ⟨-, hj⟩, rfl⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    show γ (Int.fract (t j)) ∈ _
    rw [hfract]
    exact (apply_mem_edgeSet_iff h j e).2 hj

/-- Different cut times of one period are different modulo the period. -/
theorem injOn_fract (h : lam.IsCutStructure γ m t f a b y) :
    InjOn (fun j : ℕ => Int.fract (t j)) {j | j < m} := by
  intro i hi j hj hij
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hij
  have h1 : t i = t (j + z * m) := by rw [h.t_add_mul]; linarith
  have h2 : (i : ℤ) = j + z * m := h.strictMono.injective h1
  have hi' : (i : ℤ) < m := by exact_mod_cast hi
  have hj' : (j : ℤ) < m := by exact_mod_cast hj
  have hz0 : z = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  subst hz0
  simpa using h2

/-- The number of crossings of a cut curve with the edge `e`. -/
theorem crossings_eq [DecidableEq E] (h : lam.IsCutStructure γ m t f a b y)
    (hp : Function.Periodic γ 1) (e : E) :
    crossings lam γ e = ∑ j ∈ Finset.range m, if lam.side (f j) (a j) = e then 1 else 0 := by
  rw [crossings, setOf_apply_mem_edgeSet h hp e,
    ((injOn_fract h).mono fun j hj => hj.1).ncard_image, ← Finset.card_filter,
    ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- The sum of a periodic function over a period does not depend on where the period starts. -/
theorem sum_range_shift {φ : ℤ → ℕ} (hφ : ∀ j, φ (j + m) = φ j) :
    ∑ j ∈ Finset.range m, φ (j + 1) = ∑ j ∈ Finset.range m, φ j := by
  have h1 := Finset.sum_range_succ (fun j : ℕ => φ j) m
  have h2 := Finset.sum_range_succ' (fun j : ℕ => φ j) m
  have h0 : φ m = φ (0 : ℕ) := by simpa using hφ 0
  push_cast at h1 h2 h0
  omega

/-- An edge with the two different sides `p` and `q` is a side of the face `g` once for each of the
two which is a side of `g`. -/
theorem sum_side_eq [DecidableEq F] [DecidableEq E] {p q : F × Fin 3} (hpq : p ≠ q)
    (hs : lam.side p.1 p.2 = lam.side q.1 q.2) (g : F) :
    (∑ k, if lam.side q.1 q.2 = lam.side g k then 1 else 0) =
      (if p.1 = g then 1 else 0) + if q.1 = g then 1 else 0 := by
  have hone : ∀ r : F × Fin 3, (∑ k, if r = (g, k) then 1 else 0) = if r.1 = g then 1 else 0 := by
    rintro ⟨r, i⟩
    by_cases h : r = g <;> simp [h]
  rw [← hone p, ← hone q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : lam.side q.1 q.2 = lam.side g k
  · rcases lam.side_le_two p q (g, k) hs h with h1 | h1 | h1
    · exact absurd h1 hpq
    · have h2 : p ≠ (g, k) := fun h3 => hpq (h3.trans h1.symm)
      simp [h1, h2]
    · have h2 : q ≠ (g, k) := fun h3 => hpq (h1.trans h3.symm)
      simp [h, h1, h2]
  · have h1 : p ≠ (g, k) := by
      rintro rfl
      exact h hs.symm
    have h2 : q ≠ (g, k) := by
      rintro rfl
      exact h rfl
    simp [h, h1, h2]

/-- A cut curve crosses the three sides of the face `g` twice for each of its pieces in `g`. -/
theorem sum_crossings_eq [DecidableEq F] (h : lam.IsCutStructure γ m t f a b y)
    (hp : Function.Periodic γ 1) (g : F) :
    ∑ k, crossings lam γ (lam.side g k) = 2 * ∑ j ∈ Finset.range m, if f j = g then 1 else 0 := by
  classical
  have h1 : ∀ k, crossings lam γ (lam.side g k) = ∑ j ∈ Finset.range m,
      if lam.side (f (j + 1)) (a (j + 1)) = lam.side g k then 1 else 0 := fun k => by
    rw [crossings_eq h hp]
    exact (sum_range_shift (φ := fun j => if lam.side (f j) (a j) = lam.side g k then 1 else 0)
      fun j => by rw [h.f_add, h.a_add]).symm
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j : ℕ, (∑ k, if lam.side (f (j + 1)) (a (j + 1)) = lam.side g k then 1 else 0) =
      (if f j = g then 1 else 0) + if f (j + 1) = g then 1 else 0 := fun j =>
    sum_side_eq (p := (f j, b j)) (q := (f (j + 1), a (j + 1))) (h.side_ne j) (h.side_eq j) g
  simp only [h2]
  rw [Finset.sum_add_distrib, sum_range_shift (φ := fun j => if f j = g then 1 else 0)
    fun j => by rw [h.f_add], two_mul]

end Cut

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A closed curve which crosses the edges transversally is on each of them at finitely many times
of one period. -/
theorem finite_setOf_apply_mem_edgeSet {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hp : Function.Periodic γ 1) (ht : lam.IsEdgeTransverse γ) (e : E) :
    {s ∈ Ico (0 : ℝ) 1 | γ s ∈ lam.edgeSet e}.Finite := by
  by_cases hm : ∃ s e, γ s ∈ lam.edgeSet e
  · obtain ⟨m, t, f, a, b, y, hcs⟩ := ht.exists_isCutStructure h hγ hp hm
    rw [setOf_apply_mem_edgeSet hcs hp]
    exact ((Set.finite_Iio m).subset fun j hj => hj.1).image _
  · push Not at hm
    simp [hm]

/-- **A closed curve crosses the edges in balanced numbers.**  Let `γ` be a smooth closed curve
which crosses the edges of a smooth ideal triangulation transversally.  Then it crosses the three
sides of every face an even number of times: it enters the face as often as it leaves it. -/
theorem crossings_mem_balancedExponents {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hp : Function.Periodic γ 1) (ht : lam.IsEdgeTransverse γ) :
    (fun e => (crossings lam γ e : ℤ)) ∈ balancedExponents lam.side := by
  classical
  intro g
  by_cases hm : ∃ s e, γ s ∈ lam.edgeSet e
  · obtain ⟨m, t, f, a, b, y, hcs⟩ := ht.exists_isCutStructure h hγ hp hm
    have h1 := sum_crossings_eq hcs hp g
    rw [Fin.sum_univ_three] at h1
    refine ⟨∑ j ∈ Finset.range m, if f j = g then 1 else 0, ?_⟩
    beta_reduce
    rw [← two_mul]
    exact_mod_cast h1
  · push Not at hm
    simp [crossings, hm]

/-- A system of disjoint simple closed curves meets the edge `e` in as many points as its curves
cross it in one period. -/
theorem ncard_iUnion_range_inter {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o)
    {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i))
    (e : E) : ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard = ∑ i, crossings lam (γ i) e := by
  have hfin := fun i =>
    finite_setOf_apply_mem_edgeSet h (hγ.contMDiff i) (hγ.periodic i) (ht i) e
  have hfin' : ∀ i, Finite {s ∈ Ico (0 : ℝ) 1 | γ i s ∈ lam.edgeSet e} := hfin
  let φ : (Σ i, {s ∈ Ico (0 : ℝ) 1 | γ i s ∈ lam.edgeSet e}) →
      ((⋃ i, range (γ i)) ∩ lam.edgeSet e : Set S) :=
    fun p => ⟨γ p.1 p.2, mem_iUnion.2 ⟨p.1, mem_range_self _⟩, p.2.2.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i, s, hs, hse⟩ ⟨j, r, hr, hre⟩ heq
      obtain ⟨rfl, k, hk⟩ := hγ.eq_imp i j s r (congrArg Subtype.val heq)
      have hk0 : k = 0 := by
        have h1 : (k : ℝ) < 1 := by linarith [hr.2, hs.1]
        have h2 : (-1 : ℝ) < k := by linarith [hr.1, hs.2]
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      subst hk0
      simp only [Int.cast_zero, add_zero] at hk
      subst hk
      rfl
    · rintro ⟨x, hx, hxe⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      have hfract : γ i (Int.fract s) = γ i s := by
        have := (hγ.periodic i).sub_zsmul_eq (x := s) ⌊s⌋
        rwa [zsmul_one] at this
      exact ⟨⟨i, Int.fract s, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hfract ▸ hxe⟩,
        Subtype.ext hfract⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_sigma]
  rfl

/-- **Balanced weights are intersection numbers.**  For a smooth ideal triangulation of an oriented
surface without boundary, an integer weight on the edges is balanced exactly when there are
finitely many disjoint smooth simple closed curves, crossing the edges transversally, which meet
every edge, modulo two, in as many points as its weight says. -/
theorem mem_balancedExponents_iff_exists_curves [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) (k : E → ℤ) :
    k ∈ balancedExponents lam.side ↔
      ∃ (n : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ ∧ (∀ i, lam.IsEdgeTransverse (γ i)) ∧
        ∀ e, k e ≡ ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard [ZMOD 2] := by
  constructor
  · intro hk
    -- the residues of the weights come from corner numbers
    let s : F → Fin 3 → ℕ := fun f j => (k (lam.side f j) % 2).toNat
    have hs : ∀ f j, (s f j : ℤ) = k (lam.side f j) % 2 := fun f j =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)
    have hx : ∀ f, ∃ x : Fin 3 → ℕ, ∀ j, k (lam.side f j) % 2 = x j + x (j + 1) := by
      intro f
      obtain ⟨r, hr⟩ := hk f
      refine ⟨![(s f 0 + s f 2 - s f 1) / 2, (s f 0 + s f 1 - s f 2) / 2,
        (s f 1 + s f 2 - s f 0) / 2], fun j => ?_⟩
      have h0 := hs f 0
      have h1 := hs f 1
      have h2 := hs f 2
      fin_cases j <;> simp <;> omega
    choose x hx using hx
    obtain ⟨C, n, γ, hγ, rfl, hC⟩ :=
      exists_isNormalCurve_of_cornerNumbers h (k := fun e => k e % 2) x hx
    exact ⟨n, γ, hγ.toIsCurveSystem, hγ.isEdgeTransverse, fun e => by
      rw [← hC e]
      exact (Int.mod_modEq _ _).symm⟩
  · rintro ⟨n, γ, hγ, ht, hk⟩ f
    have h1 := sum_mem (S := balancedExponents lam.side) fun i (_ : i ∈ Finset.univ) =>
      crossings_mem_balancedExponents h (hγ.contMDiff i) (hγ.periodic i) (ht i)
    have h2 := h1 f
    simp only [Finset.sum_apply, ← Nat.cast_sum, ← ncard_iUnion_range_inter h hγ ht] at h2
    have h3 := ((hk (lam.side f 0)).add (hk (lam.side f 1))).add (hk (lam.side f 2))
    rw [Int.even_iff] at h2 ⊢
    exact h3.eq.trans h2

/-- **Balanced monomials are intersection numbers.**  A monomial of the Chekhov–Fock algebra of a
smooth ideal triangulation of an oriented surface without boundary lies in the square root algebra
exactly when its exponents are, modulo two, the numbers of points in which the edges meet some
system of disjoint simple closed curves. -/
theorem monomial_mem_balanced_iff_exists_curves [Fintype F] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {R : Type*} [CommRing R]
    [Nontrivial R] (q : Rˣ) (k : E → ℤ) :
    Skein.ChekhovFock.monomial q lam.side k ∈ Skein.ChekhovFock.balanced q lam.side ↔
      ∃ (n : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ ∧ (∀ i, lam.IsEdgeTransverse (γ i)) ∧
        ∀ e, k e ≡ ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard [ZMOD 2] :=
  (Skein.ChekhovFock.monomial_mem_balanced_iff q lam.side).trans
    (mem_balancedExponents_iff_exists_curves h k)

end Checks.BalancedMonomials
