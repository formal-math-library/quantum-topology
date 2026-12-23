import Canon.Cluster.Scattering.Wall
import Canon.Lemmas.Checks.Cluster.AdjacentChamber
import Canon.Lemmas.FurtherTheorems.ThetaBases.SeedCoordinates
import Canon.FurtherTheorems.ThetaBases
import Canon.FurtherTheorems.ThetaBases.ClusterComplex

/-!
# Tests for the chambers of the cluster complex

The chamber of the first seed is the positive chamber, neighbouring chambers are separated by a
wall and meet in it, and the integral points of a chamber are the g-vectors of the cluster monomials
of its seed.  Without frozen indices the chambers are the cones of the g-vectors of the seeds, which
the library has as `Cluster.clusterChamber`: the tests have the first seed and its neighbours, and
`FurtherTheorems.ThetaBases.clusterChamber_seedAfter` has every seed.  In type `A₂` there are five
chambers, which fill the plane.  For two vertices with two arrows the chambers leave out a ray.
-/

noncomputable section

namespace FurtherTheorems.ClusterComplexSanity

open Cluster GarsideBaxter.DonaldsonThomas FurtherTheorems.ThetaBases

variable {J : Type*} [DecidableEq J] {ex : Finset J}

/-- Property: the chamber of the first seed is the positive chamber `C⁺`. -/
theorem fockGoncharovChamber_nil [Fintype J] (ε : Matrix J J ℤ) :
    fockGoncharovChamber ε ([] : List ex) = positiveChamber ex :=
  rfl

/-- **Values**: the neighbouring chamber lies on the other side of the wall `⟨e k, x⟩ = 0`, where
the new basis vectors `e i + [ε i k]₊ e k` are non-negative. -/
theorem mem_fockGoncharovChamber_singleton_iff (ε : Matrix J J ℤ) (k : ex) (x : J → ℝ) :
    x ∈ fockGoncharovChamber ε [k] ↔
      x k ≤ 0 ∧ ∀ i ∈ ex, i ≠ k → 0 ≤ x i + max (ε i k) 0 * x k := by
  have h : ∀ i, seedCoordinates ε [(k : J)] x i =
      if i = k then -x k else x i + max (ε i k) 0 * x k - ε i k * max (x k) 0 := fun _ => rfl
  constructor
  · intro hx
    have hk : x k ≤ 0 := by simpa [h] using hx k k.2
    refine ⟨hk, fun i hi hik => ?_⟩
    simpa [h, hik, hk] using hx i hi
  · rintro ⟨hk, hx⟩ i hi
    by_cases hik : i = k
    · simpa [h, hik] using hk
    · simpa [h, hik, hk] using hx i hi hik

/-- Property: two mutations at the same index lead back to the same chamber. -/
theorem fockGoncharovChamber_cons_cons (ε : Matrix J J ℤ) (k : ex) (ks : List ex) :
    fockGoncharovChamber ε (k :: k :: ks) = fockGoncharovChamber ε ks := by
  simp only [fockGoncharovChamber, List.map_cons, seedCoordinates_cons_cons]

/-- Property: neighbouring chambers meet in the wall between them, a common face. -/
theorem fockGoncharovChamber_append_inter (ε : Matrix J J ℤ) (ks : List ex) (k : ex) :
    fockGoncharovChamber ε (ks ++ [k]) ∩ fockGoncharovChamber ε ks =
      {x ∈ fockGoncharovChamber ε ks | seedCoordinates ε (ks.map Subtype.val) x k = 0} := by
  have h : ∀ x, x ∈ fockGoncharovChamber ε (ks ++ [k]) ↔ seedCoordinates ε (ks.map Subtype.val) x ∈
      fockGoncharovChamber ((ks.map Subtype.val).foldl (matrixMutation id) ε) [k] := fun x => by
    simp only [fockGoncharovChamber, List.map_append, seedCoordinates_append]
    rfl
  ext x
  rw [Set.mem_inter_iff, h, mem_fockGoncharovChamber_singleton_iff]
  constructor
  · rintro ⟨⟨hk, -⟩, hx⟩
    exact ⟨hx, le_antisymm hk (hx k k.2)⟩
  · rintro ⟨hx, hk⟩
    exact ⟨⟨hk.le, fun i hi _ => by rw [hk, mul_zero, add_zero]; exact hx i hi⟩, hx⟩

/-- **Link**: the integral points of a chamber are the g-vectors of the cluster monomials of its
seed. -/
theorem exists_isClusterMonomial_iff [Fintype J] (k : Type*) [Field k] {d : J → ℕ+}
    {ε : Matrix J J ℤ} (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (ks : List ex) (q : J → ℤ) :
    (∃ f : FractionRing (MvPolynomial J k), IsClusterMonomial ε ks q f) ↔
      (fun i => (dualBasisPoint d q i : ℝ)) ∈ fockGoncharovChamber ε ks := by
  have h : ∀ i, 0 ≤ dualBasisPoint d (dualCoordinates ε ks q) i ↔ 0 ≤ dualCoordinates ε ks q i :=
    fun i => mul_nonneg_iff_of_pos_left (lt_of_le_of_ne (Int.natCast_nonneg _)
      (multiplierLcm_div_ne_zero d i).symm)
  constructor
  · rintro ⟨f, hq, -⟩ i hi
    rw [seedCoordinates_dualBasisPoint ks hε]
    exact Int.cast_nonneg ((h i).2 (hq i hi))
  · intro hq
    refine ⟨_, fun i hi => (h i).1 ?_, rfl⟩
    have := hq i hi
    rw [seedCoordinates_dualBasisPoint ks hε] at this
    exact Int.cast_nonneg_iff.1 this

/-- **Link**: without frozen indices the chambers of the first seed and of its neighbours are the
library's cluster chambers, the cones of the g-vectors of these seeds. -/
theorem fockGoncharovChamber_eq_clusterChamber {n : ℕ} {d : Fin n → ℕ+}
    {ε : Matrix (Fin n) (Fin n) ℤ}
    (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) :
    (∀ h, fockGoncharovChamber ε ([] : List (Finset.univ : Finset (Fin n))) =
        clusterChamber d ε hε (principalInitialSeed ε) h) ∧
      ∀ k h, fockGoncharovChamber ε [(⟨k, Finset.mem_univ k⟩ : (Finset.univ : Finset (Fin n)))] =
        clusterChamber d ε hε (Checks.ClusterChamber.adjacentSeed ε k) h := by
  refine ⟨fun h => ?_, fun k h => Set.ext fun x => ?_⟩
  · rw [clusterChamber_principalInitialSeed, fockGoncharovChamber_nil]
    simp [positiveChamber]
  · rw [Checks.ClusterChamber.mem_clusterChamber_mutationAt,
      mem_fockGoncharovChamber_singleton_iff]
    simp

/-! ### Seeds with two indices -/

section RankTwo

/-- **Values** in type `A₂`: the chambers of two seeds that are not neighbours of the first. -/
theorem mem_fockGoncharovChamber_typeATwo (x : Fin 2 → ℝ) :
    (x ∈ fockGoncharovChamber !![0, 1; -1, 0] [(⟨0, by decide⟩ : (Finset.univ : Finset (Fin 2))),
        ⟨1, by decide⟩] ↔ x 0 ≤ 0 ∧ x 1 ≤ 0) ∧
      (x ∈ fockGoncharovChamber !![0, 1; -1, 0] [(⟨1, by decide⟩ : (Finset.univ : Finset (Fin 2))),
        ⟨0, by decide⟩] ↔ 0 ≤ x 0 ∧ x 0 + x 1 ≤ 0) := by
  have h : ∀ k : Fin 2, matrixMutation id !![0, 1; -1, 0] k = !![0, -1; 1, 0] := by decide
  have hc : ∀ i j : (Finset.univ : Finset (Fin 2)),
      x ∈ fockGoncharovChamber !![0, 1; -1, 0] [i, j] ↔
        (fun l : Fin 2 => if l = i then -x i else
          x l + max ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) l i) 0 * x i -
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) l i * max (x i) 0) ∈
          fockGoncharovChamber (matrixMutation id !![0, 1; -1, 0] (i : Fin 2)) [j] :=
    fun _ _ => Iff.rfl
  rw [hc, hc, h, h, mem_fockGoncharovChamber_singleton_iff, mem_fockGoncharovChamber_singleton_iff]
  constructor
  · rcases le_total (x 0) 0 with h | h <;> simp [h]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · rcases le_total (x 1) 0 with h | h <;> simp [h] <;>
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- Property: in type `A₂` the chambers fill the plane. -/
theorem exists_mem_fockGoncharovChamber_typeATwo (x : Fin 2 → ℝ) :
    ∃ ks : List (Finset.univ : Finset (Fin 2)),
      x ∈ fockGoncharovChamber !![0, 1; -1, 0] ks := by
  rcases le_total 0 (x 0) with ha | ha <;> rcases le_total 0 (x 1) with hb | hb
  · exact ⟨[], fun i _ => by fin_cases i <;> assumption⟩
  · rcases le_total 0 (x 0 + x 1) with h | h
    · exact ⟨[⟨1, by decide⟩], (mem_fockGoncharovChamber_singleton_iff _ _ x).2 ⟨hb, by simpa⟩⟩
    · exact ⟨_, (mem_fockGoncharovChamber_typeATwo x).2.2 ⟨ha, h⟩⟩
  · exact ⟨[⟨0, by decide⟩], (mem_fockGoncharovChamber_singleton_iff _ _ x).2 ⟨ha, by simpa⟩⟩
  · exact ⟨_, (mem_fockGoncharovChamber_typeATwo x).1.2 ⟨ha, hb⟩⟩

/-- Property: in type `A₂` five mutations, at the two indices in turn, lead back to the first
chamber. -/
theorem fockGoncharovChamber_pentagon :
    fockGoncharovChamber !![0, 1; -1, 0] [(⟨0, by decide⟩ : (Finset.univ : Finset (Fin 2))),
      ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] =
        positiveChamber Finset.univ := by
  have h0 : ∀ a b ks, seedCoordinates !![0, 1; -1, 0] (0 :: ks) ![a, b] =
      seedCoordinates !![0, -1; 1, 0] ks ![-a, b + max a 0] := fun a b ks => by
    rw [seedCoordinates, show matrixMutation id !![0, 1; -1, 0] (0 : Fin 2) = !![0, -1; 1, 0] by
      decide]
    congr 1
    funext i
    fin_cases i <;> simp
  have h1 : ∀ a b ks, seedCoordinates !![0, -1; 1, 0] (1 :: ks) ![a, b] =
      seedCoordinates !![0, 1; -1, 0] ks ![a + max b 0, -b] := fun a b ks => by
    rw [seedCoordinates, show matrixMutation id !![0, -1; 1, 0] (1 : Fin 2) = !![0, 1; -1, 0] by
      decide]
    congr 1
    funext i
    fin_cases i <;> simp
  have hx : ∀ a b, seedCoordinates !![0, 1; -1, 0] [0, 1, 0, 1, 0] ![a, b] = ![b, a] := by
    intro a b
    rw [h0, h1, h0, h1, h0, seedCoordinates]
    simp only [Matrix.vecCons_inj, and_true, max_def]
    constructor <;> split_ifs <;> linarith
  ext x
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
  simp only [fockGoncharovChamber, List.map_cons, List.map_nil, Set.mem_ofPred_eq, hx]
  simp [positiveChamber, and_comm]

/-- For two vertices with two arrows the chambers leave out the ray through `(1, -1)`. -/
theorem notMem_fockGoncharovChamber_kronecker (ks : List (Finset.univ : Finset (Fin 2))) :
    ![1, -1] ∉ fockGoncharovChamber !![0, 2; -2, 0] ks := by
  have key : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ![(s : ℝ), -s] ∉ fockGoncharovChamber !![0, 2 * s; -(2 * s), 0] ks := by
    induction ks with
    | nil =>
      intro s hs h
      have h0 : (0 : ℝ) ≤ s := h 0 (by simp)
      have h1 : (0 : ℝ) ≤ -s := h 1 (by simp)
      rcases hs with rfl | rfl
      · norm_num at h1
      · norm_num at h0
    | cons k ks ih =>
      intro s hs h
      have hM : ∀ j : Fin 2, matrixMutation id !![0, 2 * s; -(2 * s), 0] j =
          !![0, 2 * -s; -(2 * -s), 0] := by
        rcases hs with rfl | rfl <;> decide
      refine ih (-s) (by omega) (hM k ▸ Eq.mp (congrArg (· ∈ _) (funext fun i => ?_)) h)
      generalize (k : Fin 2) = j
      rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num
  simpa using key 1 (.inl rfl)

end RankTwo

end FurtherTheorems.ClusterComplexSanity

end
