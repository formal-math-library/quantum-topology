import Canon.Lemmas.Cluster.Scattering.WallProduct
import Canon.Lemmas.Cluster.TransversalZeros
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval

/-!
# The crossings of a generic path

To each degree a generic path crosses the hyperplanes of the primitive degrees at finitely many
times, one hyperplane at each time. Its path-ordered product in a diagram is the product over
these times of the crossings of the products of the wall functions.

## Main definitions

* `Cluster.IsCrossingTimes`: the times and normals of the crossings up to a degree.

## Main statements

* `Cluster.IsGenericPath.exists_isCrossingTimes`;
* `Cluster.IsCrossingTimes.exists_isCrossingList`.
-/

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

omit [Fintype ι] in
/-- The degree of a multiple bounds that of the vector. -/
theorem degree_le_degree_nsmul (n : ex →₀ ℕ) {c : ℕ} (hc : 0 < c) :
    n.degree ≤ (c • n).degree := by
  rw [map_nsmul, smul_eq_mul]
  exact Nat.le_mul_of_pos_left _ hc

/-- At a generic point the degrees whose covectors vanish are multiples of one primitive
vector. -/
theorem IsGenericOn.exists_eq_nsmul {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (h : IsGenericOn (wallNormal n) y) {ν : ex →₀ ℕ} (hν : intPairing (wallNormal ν) y = 0) :
    ∃ c : ℕ, ν = c • n := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · exact ⟨0, by rw [zero_smul]⟩
  obtain ⟨c, n', hc, hn', rfl, -⟩ := exists_eq_nsmul_primitive hν0
  rw [wallNormal_nsmul, intPairing_zsmul_left, mul_eq_zero, Int.cast_eq_zero] at hν
  exact ⟨c, by rw [h.normal_eq hn hn' (hν.resolve_left (by omega))]⟩

/-- The times `ts`, in increasing order, with the primitive normals `n`, are the crossings of
the path with the hyperplanes of the degrees up to `N`. -/
def IsCrossingTimes (γ : ℝ → ι → ℝ) (N : ℕ) (ts : List ℝ) (n : ℝ → ex →₀ ℕ) : Prop :=
  ts.Pairwise (· < ·) ∧
    (∀ t ∈ ts, (0 < t ∧ t < 1) ∧ Finset.univ.gcd (n t) = 1 ∧ (n t).degree ≤ N ∧
      intPairing (wallNormal (n t)) (γ t) = 0) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ν : ex →₀ ℕ, ν ≠ 0 → ν.degree ≤ N →
      intPairing (wallNormal ν) (γ t) = 0 → t ∈ ts ∧ ∃ c : ℕ, ν = c • n t

/-- A generic path has finitely many crossings up to each degree. -/
theorem IsGenericPath.exists_isCrossingTimes {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) (N : ℕ) :
    ∃ (ts : List ℝ) (n : ℝ → ex →₀ ℕ), IsCrossingTimes γ N ts n := by
  classical
  set D : Finset (ex →₀ ℕ) := (Finset.Iic (∑ i : ex, Finsupp.single i N)).filter
    fun ν => ν ≠ 0 ∧ ν.degree ≤ N with hD
  have hmemD : ∀ ν : ex →₀ ℕ, ν ≠ 0 → ν.degree ≤ N → ν ∈ D := fun ν h0 hν => by
    refine Finset.mem_filter.2 ⟨Finset.mem_Iic.2 fun j => ?_, h0, hν⟩
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j
      (fun i _ h => Finsupp.single_eq_of_ne h.symm) (fun h => absurd (Finset.mem_univ j) h),
      Finsupp.single_eq_same]
    exact (Finsupp.le_degree j ν).trans hν
  have hdiff := hγ.1.differentiable (by simp)
  have hder : ∀ (ν : ex →₀ ℕ) (t : ℝ),
      deriv (fun s => intPairing (wallNormal ν) (γ s)) t =
        intPairing (wallNormal ν) (deriv γ t) :=
    fun ν t => (hasDerivAt_intPairing_comp _ (hdiff t)).deriv
  have hfin : ∀ ν ∈ D,
      {t : ℝ | 0 < t ∧ t < 1 ∧ intPairing (wallNormal ν) (γ t) = 0}.Finite := fun ν hν =>
    TransversalZeros.finite_setOf_zero (continuous_intPairing_comp _ hdiff).continuousOn
      fun t ht h0 => by
        rw [hder]
        exact (hγ.2.2.2.2 t ht _ (wallNormal_ne_zero (Finset.mem_filter.1 hν).2.1) h0).2
  have hT : (⋃ ν ∈ D, {t : ℝ | 0 < t ∧ t < 1 ∧ intPairing (wallNormal ν) (γ t) = 0}).Finite :=
    D.finite_toSet.biUnion hfin
  have hex : ∀ t : ℝ, ∃ n : ex →₀ ℕ, t ∈ hT.toFinset →
      Finset.univ.gcd n = 1 ∧ n.degree ≤ N ∧ intPairing (wallNormal n) (γ t) = 0 := by
    intro t
    by_cases ht : t ∈ hT.toFinset
    · simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at ht
      obtain ⟨ν, hν, -, -, h0⟩ := ht
      obtain ⟨c, n, hc, hn, rfl, -⟩ := exists_eq_nsmul_primitive (Finset.mem_filter.1 hν).2.1
      refine ⟨n, fun _ => ⟨hn, (degree_le_degree_nsmul n hc).trans (Finset.mem_filter.1 hν).2.2,
        ?_⟩⟩
      rw [wallNormal_nsmul, intPairing_zsmul_left, mul_eq_zero, Int.cast_eq_zero] at h0
      exact h0.resolve_left (by omega)
    · exact ⟨0, fun h => absurd h ht⟩
  choose n hn using hex
  refine ⟨hT.toFinset.sort (· ≤ ·), n, (Finset.sortedLT_sort _).pairwise, fun t ht => ?_,
    fun t ht ν hν0 hν h0 => ?_⟩
  · rw [Finset.mem_sort] at ht
    obtain ⟨h1, h2, h3⟩ := hn t ht
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at ht
    obtain ⟨-, -, ht0, ht1, -⟩ := ht
    exact ⟨⟨ht0, ht1⟩, h1, h2, h3⟩
  · have ht' : t ∈ hT.toFinset := by
      simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
      refine ⟨ν, hmemD ν hν0 hν, ht.1.lt_of_ne fun h => ?_, ht.2.lt_of_ne fun h => ?_, h0⟩
      · subst h
        exact wallNormal_ne_zero hν0 (hγ.2.2.1.eq_zero h0)
      · subst h
        exact wallNormal_ne_zero hν0 (hγ.2.2.2.1.eq_zero h0)
    obtain ⟨h1, -, h3⟩ := hn t ht'
    exact ⟨by rw [Finset.mem_sort]; exact ht',
      ((hγ.2.2.2.2 t ht _ (wallNormal_ne_zero (ne_zero_of_gcd_eq_one h1)) h3).1).exists_eq_nsmul
        h1 h0⟩

variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] [DecidableEq ι]

/-- In a diagram the path-ordered product along a path with known crossing times is the product over the crossing
times of the crossings of the products of the wall functions. -/
theorem IsCrossingTimes.exists_isCrossingList {γ : ℝ → ι → ℝ}
    (hB : ∀ i j : ex, B i j = -B j i) (𝔇 : ScatteringDiagram B k) (q : kˣ) {N : ℕ}
    {ts : List ℝ} {n : ℝ → ex →₀ ℕ} (h : IsCrossingTimes γ N ts n) :
    ∃ l, 𝔇.IsCrossingList γ N l ∧ pathOrderedProduct q γ l =
      eventProduct B q (ts.map fun t => (n t, 𝔇.wallProductAt N (γ t),
        SignType.sign (intPairing (wallNormal (n t)) (deriv γ t)))) := by
  classical
  set l : List (ℝ × Wall B k) :=
    ts.flatMap fun t => (𝔇.wallsAt N (γ t)).toList.map fun W => (t, W) with hl
  have hmem : ∀ x : ℝ × Wall B k, x ∈ l ↔ x.1 ∈ ts ∧ x.2 ∈ 𝔇.wallsAt N (γ x.1) := by
    intro x
    simp only [hl, List.mem_flatMap, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨t, ht, W, hW, rfl⟩
      exact ⟨ht, hW⟩
    · exact fun ⟨h1, h2⟩ => ⟨x.1, h1, x.2, h2, rfl⟩
  have hwall : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ W ∈ 𝔇.wallsAt N (γ t), t ∈ ts ∧ W.normal = n t := by
    intro t ht W hW
    obtain ⟨-, hWy, j, hj, hjN, -⟩ := ScatteringDiagram.mem_wallsAt.1 hW
    obtain ⟨hts, c, hc⟩ := h.2.2 t ht W.normal W.normal_ne_zero'
      ((Nat.le_mul_of_pos_left _ hj).trans hjN) (W.intPairing_eq_zero hWy)
    refine ⟨hts, eq_of_zsmul_wallNormal (h.2.1 t hts).2.1 W.normal_primitive one_ne_zero
      (b := (c : ℤ)) ?_⟩
    rw [one_smul, hc, wallNormal_nsmul]
  have hIcc : ∀ t ∈ ts, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(h.2.1 t ht).1.1.le, (h.2.1 t ht).1.2.le⟩
  have hcl : 𝔇.IsCrossingList γ N l := by
    refine ⟨?_, ?_, fun x => ?_⟩
    · rw [hl, List.nodup_flatMap]
      refine ⟨fun t _ => (Finset.nodup_toList _).map fun a b hab => congrArg Prod.snd hab,
        h.1.imp fun {a b} hab => ?_⟩
      intro x hxa hxb
      simp only [List.mem_map] at hxa hxb
      obtain ⟨_, -, rfl⟩ := hxa
      obtain ⟨_, -, he⟩ := hxb
      exact hab.ne (congrArg Prod.fst he).symm
    · rw [hl, List.pairwise_flatMap]
      refine ⟨fun t _ => List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_refl t),
        h.1.imp fun {a b} hab x hx y hy => ?_⟩
      simp only [List.mem_map] at hx hy
      obtain ⟨_, -, rfl⟩ := hx
      obtain ⟨_, -, rfl⟩ := hy
      exact hab.le
    · rw [hmem]
      constructor
      · intro ⟨h1, h2⟩
        obtain ⟨ha, hb, hc⟩ := ScatteringDiagram.mem_wallsAt.1 h2
        exact ⟨(h.2.1 _ h1).1.1, (h.2.1 _ h1).1.2, ha, hc, hb⟩
      · intro ⟨h1, h2, h3, h4, h5⟩
        have hW := ScatteringDiagram.mem_wallsAt.2 ⟨h3, h5, h4⟩
        exact ⟨(hwall x.1 ⟨h1.le, h2.le⟩ x.2 hW).1, hW⟩
  refine ⟨l, hcl, ?_⟩
  rw [pathOrderedProduct_eq_eventProduct hB q γ h.1 (n := n)
    (fun t ht => ne_zero_of_gcd_eq_one (h.2.1 t ht).2.1) hcl.2.1 fun x hx => by
      obtain ⟨h1, h2⟩ := (hmem x).1 hx
      exact ⟨h1, (hwall x.1 (hIcc _ h1) x.2 h2).2⟩]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [hcl.prod_filter_eq (h.2.1 t ht).1.1 (h.2.1 t ht).1.2]

end Cluster
