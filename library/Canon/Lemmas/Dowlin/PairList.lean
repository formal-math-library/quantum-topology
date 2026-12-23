/-
The homology of a factorisation extended by a list of pairs of scalars, with degrees.
-/
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Lists of pairs

A pair comes with an integer `j`, the degree of its first scalar; the second one has degree
`2 - j` and every endomorphism lowers the degree by two, a scalar of degree `j` by `2 j`
(`Dowlin.IsDegree`).  Degrees of elements are given by additive projections `π d`.  In an
extension by a pair the second summand is shifted by `2 j - 2` (`Dowlin.pairProj`).

`Dowlin.HasPairsHomology l D π N K e` says that, after extending `D` by the pairs of `l` one after
the other, the homology modulo the copies of `N` is cyclic with annihilator `K` and has a
generator of degree `e`.  It does not depend on `D` up to homotopy equivalences of degree zero
(`Dowlin.HasPairsHomology.of_homotopyEquivalence`), nor on the order of the pairs
(`Dowlin.HasPairsHomology.perm`).  If one scalar chosen from each pair gives, in the order of the
list, regular elements, it is the homology of `D` modulo these elements, the degree shifted by
`2 j - 2` for every pair where the first scalar is chosen (`Dowlin.hasPairsHomology_of_picks`).

## Main declarations

* `Dowlin.HasPairsHomology`, `Dowlin.pickModule`, `Dowlin.IsRegularPicks`.
* `Dowlin.hasPairsHomology_of_picks`.
-/

open LinearMap

namespace Dowlin

universe u v

variable {R : Type u} [CommRing R] {M M' : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- The scalar `f` lowers the degree by `2 j`. -/
def IsDegree (π : ℤ → M →+ M) (f : R) (j : ℤ) : Prop :=
  ∀ d v, π (d - 2 * j) (f • v) = f • π d v

/-- The projections to the degrees of an extension by a pair whose first scalar has degree
`j`. -/
def pairProj (j : ℤ) (π : ℤ → M →+ M) (d : ℤ) : M × M →+ M × M :=
  (π d).prodMap (π (d - (2 * j - 2)))

/-- The value of `pairProj`. -/
@[simp]
theorem pairProj_apply (j : ℤ) (π : ℤ → M →+ M) (d : ℤ) (v : M × M) :
    pairProj j π d v = (π d v.1, π (d - (2 * j - 2)) v.2) :=
  rfl

/-- Degrees of scalars are the same in an extension. -/
theorem IsDegree.pairProj {π : ℤ → M →+ M} {f : R} {i : ℤ} (h : IsDegree π f i) (j : ℤ) :
    IsDegree (pairProj j π) f i := by
  intro d v
  have h₂ := h (d - (2 * j - 2)) v.2
  rw [show d - (2 * j - 2) - 2 * i = d - 2 * i - (2 * j - 2) by ring] at h₂
  simp [h d v.1, h₂]

/-- An extension by a pair again lowers the degree by two. -/
theorem pairProj_pairExtend {π : ℤ → M →+ M} {D : M →ₗ[R] M}
    (hD : ∀ d v, π (d - 2) (D v) = D (π d v)) {f g : R} {j : ℤ} (hf : IsDegree π f j)
    (hg : IsDegree π g (2 - j)) (d : ℤ) (v : M × M) :
    pairProj j π (d - 2) (D.pairExtend f g v) = D.pairExtend f g (pairProj j π d v) := by
  have h₁ := hg (d - (2 * j - 2)) v.2
  have h₂ := hf d v.1
  have h₃ := hD (d - (2 * j - 2)) v.2
  rw [show d - (2 * j - 2) - 2 * (2 - j) = d - 2 by ring] at h₁
  rw [show d - (2 * j - 2) - 2 = d - 2 * j by ring] at h₃
  simp only [pairExtend_apply, pairProj_apply, map_add, map_sub, hD d v.1,
    show d - 2 - (2 * j - 2) = d - 2 * j by ring, h₁, h₂, h₃]

/-- The homology of `D` extended by the pairs of a list, modulo the copies of `N`, is cyclic with
annihilator `K` and a generator of degree `e`. -/
def HasPairsHomology : ∀ {M : Type v} [AddCommGroup M] [Module R M], List (R × R × ℤ) →
    (M →ₗ[R] M) → (ℤ → M →+ M) → Submodule R M → Ideal R → ℤ → Prop
  | _, _, _, [], D, π, N, K, e => ∃ z, π e z = z ∧ IsCyclicHomology D N K z
  | _, _, _, p :: l, D, π, N, K, e =>
    HasPairsHomology l (D.pairExtend p.1 p.2.1) (pairProj p.2.2 π) (N.prod N) K e

/-- Unfolding one pair, modulo the zero submodule. -/
theorem hasPairsHomology_cons {p : R × R × ℤ} {l : List (R × R × ℤ)} {D : M →ₗ[R] M}
    {π : ℤ → M →+ M} {K : Ideal R} {e : ℤ} :
    HasPairsHomology (p :: l) D π ⊥ K e ↔
      HasPairsHomology l (D.pairExtend p.1 p.2.1) (pairProj p.2.2 π) ⊥ K e :=
  iff_of_eq (congrArg (HasPairsHomology l _ _ · K e) (Submodule.prod_bot (R := R) (M := M)))

/-- The homology of extensions passes along a homotopy equivalence of degree zero. -/
theorem HasPairsHomology.of_homotopyEquivalence {l : List (R × R × ℤ)} {D : M →ₗ[R] M}
    {D' : M' →ₗ[R] M'} {π : ℤ → M →+ M} {π' : ℤ → M' →+ M'} {K : Ideal R} {e : ℤ}
    (h : HasPairsHomology l D π ⊥ K e) (φ : HomotopyEquivalence D D')
    (hφ : ∀ d v, φ.toMap (π d v) = π' d (φ.toMap v)) : HasPairsHomology l D' π' ⊥ K e := by
  induction l generalizing M M' with
  | nil =>
    obtain ⟨z, hz, hc⟩ := h
    exact ⟨φ.toMap z, by rw [← hφ, hz], hc.of_homotopyEquivalence φ⟩
  | cons p l ih =>
    rw [hasPairsHomology_cons] at h ⊢
    exact ih h (φ.pairExtend p.1 p.2.1) fun d v => by simp [HomotopyEquivalence.pairExtend, hφ]

/-- The interchange of two extensions. -/
def swapPairs (D : M →ₗ[R] M) (a b : R × R) :
    HomotopyEquivalence ((D.pairExtend a.1 a.2).pairExtend b.1 b.2)
      ((D.pairExtend b.1 b.2).pairExtend a.1 a.2) where
  toMap := (((fst R M M).comp (fst R _ (M × M))).prod ((fst R M M).comp (snd R (M × M) _))).prod
    (((snd R M M).comp (fst R _ (M × M))).prod (-(snd R M M).comp (snd R (M × M) _)))
  invMap := (((fst R M M).comp (fst R _ (M × M))).prod ((fst R M M).comp (snd R (M × M) _))).prod
    (((snd R M M).comp (fst R _ (M × M))).prod (-(snd R M M).comp (snd R (M × M) _)))
  homotopy := 0
  homotopy' := 0
  toMap_comm v := by ext <;> simp <;> abel
  invMap_comm v := by ext <;> simp <;> abel
  invMap_toMap v := by simp
  toMap_invMap v := by simp

/-- **The order of the pairs does not matter.** -/
theorem HasPairsHomology.perm {l l' : List (R × R × ℤ)} {D : M →ₗ[R] M} {π : ℤ → M →+ M}
    {K : Ideal R} {e : ℤ} (h : HasPairsHomology l D π ⊥ K e) (hl : l.Perm l') :
    HasPairsHomology l' D π ⊥ K e := by
  induction hl generalizing M with
  | nil => exact h
  | cons p _ ih =>
    rw [hasPairsHomology_cons] at h ⊢
    exact ih h
  | swap a b l =>
    rw [hasPairsHomology_cons, hasPairsHomology_cons] at h ⊢
    exact h.of_homotopyEquivalence (swapPairs D (b.1, b.2.1) (a.1, a.2.1)) fun d v => by
      ext <;> simp [swapPairs, sub_right_comm]
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- A pair with one of its scalars chosen, the first for `true`. -/
abbrev Pick (R : Type u) : Type u := (R × R × ℤ) × Bool

/-- The chosen scalar. -/
def pickScalar (p : Pick R) : R := cond p.2 p.1.1 p.1.2.1

/-- The degree that choosing this scalar adds to the generator. -/
def pickShift (p : Pick R) : ℤ := cond p.2 (2 * p.1.2.2 - 2) 0

/-- The submodule `N` with the multiples of the chosen scalars. -/
def pickModule : List (Pick R) → Submodule R M → Submodule R M
  | [], N => N
  | p :: l, N => pickModule l N ⊔ (pickScalar p • (LinearMap.id : M →ₗ[R] M)).range

/-- Every chosen scalar is regular modulo `N` and the ones after it. -/
def IsRegularPicks : List (Pick R) → Submodule R M → Prop
  | [], _ => True
  | p :: l, N =>
    (∀ v, pickScalar p • v ∈ pickModule l N → v ∈ pickModule l N) ∧ IsRegularPicks l N

/-- The submodule is contained in the enlarged one. -/
theorem le_pickModule (l : List (Pick R)) (N : Submodule R M) : N ≤ pickModule l N := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => exact ih.trans le_sup_left

/-- The multiples of a chosen scalar lie in the enlarged submodule. -/
theorem smul_mem_pickModule {l : List (Pick R)} {p : Pick R} (hp : p ∈ l) (N : Submodule R M)
    (v : M) : pickScalar p • v ∈ pickModule l N := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Submodule.mem_sup_right ⟨v, rfl⟩
    · exact Submodule.mem_sup_left (ih hp)

/-- The enlarged submodule of a product. -/
theorem pickModule_prod (l : List (Pick R)) (N : Submodule R M) :
    pickModule l (N.prod N) = (pickModule l N).prod (pickModule l N) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [pickModule, pickModule, ih, ← Submodule.prod_sup_prod]
    congr 1
    ext ⟨a, b⟩
    simp [Prod.ext_iff]

/-- Regular choices are regular on a product. -/
theorem IsRegularPicks.prod {l : List (Pick R)} {N : Submodule R M} (h : IsRegularPicks l N) :
    IsRegularPicks l (N.prod N) := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    refine ⟨fun v hv => ?_, ih h.2⟩
    rw [pickModule_prod] at hv ⊢
    exact ⟨h.1 _ hv.1, h.1 _ hv.2⟩

/-- The enlarged submodule is stable under a map that commutes with the scalars. -/
theorem map_mem_pickModule {D : M →ₗ[R] M} {N : Submodule R M} (hN : ∀ v ∈ N, D v ∈ N)
    (l : List (Pick R)) : ∀ v ∈ pickModule l N, D v ∈ pickModule l N := by
  induction l with
  | nil => exact hN
  | cons p l ih =>
    intro v hv
    obtain ⟨u, hu, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (ih u hu))
      (Submodule.mem_sup_right ⟨D w, by simp⟩)

/-- The enlarged submodule is stable under the projections to the degrees, if the scalars are
homogeneous. -/
theorem proj_mem_pickModule {π : ℤ → M →+ M} {N : Submodule R M}
    (hN : ∀ d, ∀ v ∈ N, π d v ∈ N) (l : List (Pick R))
    (hl : ∀ p ∈ l, IsDegree π p.1.1 p.1.2.2 ∧ IsDegree π p.1.2.1 (2 - p.1.2.2)) :
    ∀ d, ∀ v ∈ pickModule l N, π d v ∈ pickModule l N := by
  induction l with
  | nil => exact hN
  | cons p l ih =>
    intro d v hv
    obtain ⟨u, hu, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨i, hi⟩ : ∃ i, IsDegree π (pickScalar p) i := by
      obtain ⟨⟨f, g, j⟩, _ | _⟩ := p
      · exact ⟨_, (hl _ List.mem_cons_self).2⟩
      · exact ⟨_, (hl _ List.mem_cons_self).1⟩
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left
      (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) d u hu))
      (Submodule.mem_sup_right ⟨π (d + 2 * i) w, ?_⟩)
    simpa using (hi (d + 2 * i) w).symm

/-- **Reduction of a list of pairs.**  If the chosen scalars are regular, the homology of the
extension is that of `D` modulo their multiples. -/
theorem hasPairsHomology_of_picks {l : List (Pick R)} {D : M →ₗ[R] M} {π : ℤ → M →+ M}
    {N : Submodule R M} {K : Ideal R} {y : M} {e : ℤ} (hreg : IsRegularPicks l N)
    (hN : ∀ v ∈ N, D v ∈ N) (hπN : ∀ d, ∀ v ∈ N, π d v ∈ N)
    (hπ : ∀ d v, π d (π d v) = π d v) (hD : ∀ d v, π (d - 2) (D v) = D (π d v))
    (hl : ∀ p ∈ l, IsDegree π p.1.1 p.1.2.2 ∧ IsDegree π p.1.2.1 (2 - p.1.2.2))
    (hc : ∀ v, D (D v) + (l.map fun p => p.1.1 * p.1.2.1).sum • v ∈ N)
    (hy : π e y = y) (h : IsCyclicHomology D (pickModule l N) K y) :
    HasPairsHomology (l.map Prod.fst) D π N K (e + (l.map pickShift).sum) := by
  induction l generalizing M e with
  | nil => exact ⟨y, by simpa using hy, h⟩
  | cons p l ih =>
    have hP := map_mem_pickModule hN l
    have hπP := proj_mem_pickModule hπN l fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨hfj, hgj⟩ := hl p List.mem_cons_self
    have hc' : ∀ v, D (D v) + (p.1.1 * p.1.2.1) • v ∈ pickModule l N := by
      intro v
      have hsum : (l.map fun q => q.1.1 * q.1.2.1).sum • v ∈ pickModule l N := by
        rw [List.sum_smul, List.map_map]
        refine list_sum_mem fun _ hx => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        obtain ⟨⟨f, g, j⟩, _ | _⟩ := q
        · simpa [pickScalar, mul_comm f, mul_smul] using
            smul_mem_pickModule hq N (f • v)
        · simpa [pickScalar, mul_smul] using smul_mem_pickModule hq N (g • v)
      have h' := sub_mem (le_pickModule l N (hc v)) hsum
      simpa [add_smul, ← add_assoc] using h'
    obtain ⟨z, hz, hcyc⟩ : ∃ z, pairProj p.1.2.2 π (e + pickShift p) z = z ∧
        IsCyclicHomology (D.pairExtend p.1.1 p.1.2.1)
          ((pickModule l N).prod (pickModule l N)) K z := by
      obtain ⟨⟨f, g, j⟩, _ | _⟩ := p
      · -- the second scalar is chosen
        obtain ⟨x, hx⟩ := h.exists_lift
        have hx' : g • π (e - 2 + 2 * (2 - j)) (-x) - (-D) y ∈ pickModule l N := by
          have h' := (pickModule l N).neg_mem (hπP (e - 2) _ hx)
          simp only [pickScalar, cond_false, map_sub, hD e y, hy] at h'
          have h₁ := hgj (e - 2 + 2 * (2 - j)) x
          rw [add_sub_cancel_right] at h₁
          rw [h₁] at h'
          convert h' using 1
          simp only [LinearMap.neg_apply, map_neg, smul_neg]
          module
        refine ⟨(y, π (e - 2 + 2 * (2 - j)) (-x)), ?_, IsCyclicHomology.swap
          (h.neg.pairExtend (fun v hv => by simpa using hP v hv) (hreg.1) (fun v => ?_) hx')⟩
        · simp only [pickShift, cond_false, add_zero, pairProj_apply, hy, Prod.mk.injEq,
            true_and]
          rw [show e - (2 * j - 2) = e - 2 + 2 * (2 - j) by ring, hπ]
        · simpa [mul_comm g f] using hc' v
      · -- the first scalar is chosen
        obtain ⟨x, hx⟩ := h.exists_lift
        have hx' : f • π (e - 2 + 2 * j) x - D y ∈ pickModule l N := by
          have h' := hπP (e - 2) _ hx
          have h₁ := hfj (e - 2 + 2 * j) x
          rw [add_sub_cancel_right] at h₁
          simpa [pickScalar, map_sub, hD e y, hy, h₁] using h'
        refine ⟨(π (e - 2 + 2 * j) x, y), ?_, h.pairExtend hP hreg.1 hc' hx'⟩
        simp only [pickShift, cond_true, pairProj_apply, Prod.mk.injEq,
          show e + (2 * j - 2) = e - 2 + 2 * j by ring, hπ, true_and]
        rw [show e - 2 + 2 * j - (2 * j - 2) = e by ring, hy]
    have h' := ih (N := N.prod N) (π := pairProj p.1.2.2 π) (D := D.pairExtend p.1.1 p.1.2.1)
      (y := z) (e := e + pickShift p) hreg.2.prod
      (fun v hv => by
        refine ⟨?_, ?_⟩ <;> simp only [pairExtend_apply]
        · exact add_mem (hN _ hv.1) (Submodule.smul_mem _ _ hv.2)
        · exact sub_mem (Submodule.smul_mem _ _ hv.1) (hN _ hv.2))
      (fun d v hv => ⟨hπN _ _ hv.1, hπN _ _ hv.2⟩)
      (fun d v => by simp [hπ]) (pairProj_pairExtend hD hfj hgj)
      (fun q hq => ⟨(hl q (List.mem_cons_of_mem _ hq)).1.pairProj _,
        (hl q (List.mem_cons_of_mem _ hq)).2.pairProj _⟩)
      (fun v => by
        rw [pairExtend_pairExtend]
        exact ⟨by simpa [add_smul, add_assoc] using hc v.1,
          by simpa [add_smul, add_assoc] using hc v.2⟩)
      hz (by rwa [pickModule_prod])
    rw [List.map_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact h'

end Dowlin
