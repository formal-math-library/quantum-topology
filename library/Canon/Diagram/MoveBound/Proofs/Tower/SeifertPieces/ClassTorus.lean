/-
A torus of the frontier of a level and a class on it that kills the fibre.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartWave
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronComponents
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Exists
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# A torus and a class that kills the fibre

A torus of the frontier of a level has bounded flat coordinates.  If a map of the level to the
circle kills the fibre, does not lift on the torus and lifts with bounded variation on boundedly
many convex sets, then the primitive pair of the fibre is bounded, and on the torus the map is a
non-zero power of the map of the pair, up to a map that lifts.

## Main results

* `LowDimensionalTopology.Tower.IsPolyhedronWith.isPolyhedronWith_frontier`: the frontier is a polyhedron.
* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_boundedChart`: the chart of a torus of the frontier.
* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_classTorus`: the pair and the map.
-/

open Set Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The frontier of a polyhedron of space is a polyhedron. -/
theorem IsPolyhedronWith.isPolyhedronWith_frontier {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPolyhedronWith t X) : IsPolyhedronWith ((128 * t + 4) ^ 12) (frontier X) := by
  classical
  obtain ⟨T, hcard, hT, -, -, hfr⟩ := hX.exists_complex_affine
    (hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) _)
    continuous_const.continuousOn
  set S := T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) =>
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier X
  have hun : ⋃ s ∈ S, convexHull ℝ (s : Set _) = frontier X :=
    subset_antisymm (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2) fun x hx =>
      let ⟨s, hs, hsX, hxs⟩ := hfr x hx
      mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hsX⟩, hxs⟩
  rw [← hun]
  refine (IsPolyhedronWith.biUnion_finset S (B := 1) fun s hs => ?_).mono ?_
  · have := hT s (Finset.filter_subset _ _ hs)
    exact isPolyhedronWith_convexHull_finset this.1 this.2.1
  · rw [mul_one]
    refine (Finset.card_filter_le _ _).trans (hcard.trans (le_of_eq ?_))
    simp

/-- A polynomial under a double exponential. -/
theorem polyhedron_size_le_iteratedExp (t : ℕ) :
    (128 * t + 4) ^ 12 + 10 ≤ iteratedExp 2 (t + 10) := by
  calc (128 * t + 4) ^ 12 + 10 ≤ (2 * (128 * t + 4)) ^ 12 := by
        rw [mul_pow]
        have := Nat.one_le_pow 12 (128 * t + 4) (by omega)
        norm_num
        omega
    _ ≤ (2 ^ (t + 17)) ^ 12 := by
        refine Nat.pow_le_pow_left ?_ 12
        have := Nat.lt_two_pow_self (n := t)
        rw [pow_add]
        omega
    _ = 2 ^ (12 * (t + 17)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ 2 ^ (t + 10) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := Nat.lt_two_pow_self (n := t)
        rw [pow_add]
        omega
    _ = _ := by simp [iteratedExp_succ, iteratedExp_zero]

/-- The bound of the periods is under a tower. -/
theorem periodBound_le_tower {x K N : ℕ} (hx : 10 ≤ x) (hK : K ≤ x)
    (hN : N ≤ iteratedExp 12 x) :
    2 * K * 3 ^ (3 * N ^ 2) * (K + 1) ≤ iteratedExp 14 x := by
  set y := iteratedExp 12 x with hy
  have hxy : x ≤ y := self_le_iteratedExp 12 x
  have hy20 : 20 ≤ y := by
    have : 2 * iteratedExp 11 x ≤ y := two_mul_iteratedExp_le 11 (x := x) (by omega)
    have := self_le_iteratedExp 11 x
    omega
  have hsq : ∀ n, 20 ≤ n → 6 * n ^ 2 + 2 * n + 2 ≤ 2 ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith [Nat.mul_le_mul hn hn]
  have hexp := hsq y hy20
  rw [show (14 : ℕ) = 1 + 1 + 12 from rfl, iteratedExp_add, ← hy,
    show iteratedExp (1 + 1) y = 2 ^ 2 ^ y by simp [iteratedExp_succ, iteratedExp_zero]]
  calc 2 * K * 3 ^ (3 * N ^ 2) * (K + 1)
      ≤ 2 ^ 1 * 2 ^ y * (2 ^ 2) ^ (3 * y ^ 2) * 2 ^ (y + 1) := by
        have hlt := Nat.lt_two_pow_self (n := y)
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) ?_) ?_
        · exact (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hN 2))).trans
            (Nat.pow_le_pow_left (by norm_num) _)
        · rw [pow_succ]
          omega
    _ = 2 ^ (6 * y ^ 2 + 2 * y + 2) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right two_pos hexp

namespace IsSeifertLevel

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- A torus of the frontier has a bounded chart. -/
theorem exists_boundedChart (hX : IsSeifertLevel t X h) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier X) :
    ∃ c d, IsTorusChart (iteratedExp 12 (t + 10)) (connectedComponentIn (frontier X) x) c d := by
  obtain ⟨c, d, hc⟩ := (hX.polyhedron.isPolyhedronWith_frontier.connectedComponentIn
    hx).exists_torusChart (hX.tori x hx)
  refine ⟨c, d, hc.mono ?_⟩
  rw [show (12 : ℕ) = 10 + 2 from rfl, iteratedExp_add]
  exact iteratedExp_mono_right 10 (polyhedron_size_le_iteratedExp t)

/-- **A torus and a class that kills the fibre.**  The chart of the torus, the bounded pair of
the fibre with its straight circles, and the map as a non-zero power of the pair. -/
theorem exists_classTorus (hX : IsSeifertLevel t X h) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier X) (F : C(X, Circle))
    (hkill : ∀ y : X,
      Circle.fundamentalGroupEquiv (F y) (FundamentalGroup.map F y (h y)) = 1)
    (hne : ¬ ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn θ (connectedComponentIn (frontier X) x) ∧
      ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) x →
        F y = Circle.exp (2 * Real.pi * θ y))
    {ι : Type*} [Fintype ι] (S : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ i, Convex ℝ (S i)) (hcov : ∀ y ∈ connectedComponentIn (frontier X) x, ∃ i, y ∈ S i)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → ℝ) (K : ℕ) (hι : Fintype.card ι ≤ K)
    (hφc : ∀ i, ContinuousOn (φ i) (S i ∩ connectedComponentIn (frontier X) x))
    (hφ : ∀ i, ∀ y : X,
      (y : EuclideanSpace ℝ (Fin 3)) ∈ S i ∩ connectedComponentIn (frontier X) x →
        Circle.exp (2 * Real.pi * φ i y) = F y)
    (hvar : ∀ i, ∀ y ∈ S i ∩ connectedComponentIn (frontier X) x,
      ∀ y' ∈ S i ∩ connectedComponentIn (frontier X) x, |φ i y - φ i y'| ≤ K) :
    let T := connectedComponentIn (frontier X) x
    let B := iteratedExp 14 (t + K + 10)
    ∃ c d, ∃ p : ℤ × ℤ, IsTorusChart B T c d ∧ IsCoprime p.1 p.2 ∧ |p.1| ≤ B ∧ |p.2| ≤ B ∧
      (∃ k : ℤ, k ≠ 0 ∧ ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn θ T ∧
        ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ T →
          F y = Circle.exp (2 * Real.pi * (k * periodFunctional p (d y) + θ y))) ∧
      ∀ r : ℝ, ∃ ρ : Circle → EuclideanSpace ℝ (Fin 3), Continuous ρ ∧ Function.Injective ρ ∧
        range ρ = {y ∈ T | Circle.exp (2 * Real.pi * periodFunctional p (d y)) =
          Circle.exp (2 * Real.pi * r)} ∧
        ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) = ρ 1 → ∃ l : Path y y,
          (∀ s : unitInterval,
            (l s : EuclideanSpace ℝ (Fin 3)) = ρ (Circle.exp (2 * Real.pi * (s : ℝ)))) ∧
          fromPath (qmk l) = h y := by
  intro T B
  obtain ⟨c, d, hc⟩ := hX.exists_boundedChart hx
  have hTX : T ⊆ X := (connectedComponentIn_subset _ _).trans hX.polyhedron.isClosed.frontier_subset
  have hT : connectedComponentIn (frontier X) (c 0) = T :=
    (connectedComponentIn_eq (hc.apply_mem 0)).symm
  obtain ⟨p, hp, hmult, hcirc⟩ := hX.isFibreClass.exists_chartFunctional hc hTX hT
  let c' : C(ℂ, X) := ⟨fun z => ⟨c z, hTX (hc.apply_mem z)⟩, hc.continuous.subtype_mk _⟩
  let cT : C(ℂ, T) := ⟨fun z => ⟨c z, hc.apply_mem z⟩, hc.continuous.subtype_mk _⟩
  have hcT : IsLatticeCover cT :=
    ⟨fun y => ⟨d y, Subtype.ext (hc.section_spec _ y.2).1⟩,
      fun z w => Subtype.ext_iff.trans (hc.eq_iff z w)⟩
  obtain ⟨G, q, hG⟩ := hcT.exists_periodicLift
    (F.comp ⟨inclusion hTX, continuous_inclusion hTX⟩)
  have hq : IsPeriodicLift c' F G q := hG
  obtain ⟨k, hk⟩ := hmult c' F G q (fun _ => rfl) hq (hkill _)
  have hLd : ∀ z, ∃ m : ℤ, periodFunctional p (d (c z)) = periodFunctional p z + m := fun z => by
    obtain ⟨m, n, e⟩ := (hc.eq_iff (d (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
    exact ⟨_, by rw [← periodFunctional_add, ← e, add_sub_cancel]⟩
  set θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => G (d y) - k * periodFunctional p (d y)
    with hθ
  have hθc : ContinuousOn θ T := by
    refine hc.continuousOn_of_comp ?_
    rw [show θ ∘ c = fun z => G z - k * periodFunctional p z from funext fun z => ?_]
    · fun_prop
    obtain ⟨m, n, e⟩ := (hc.eq_iff (d (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
    have e' : d (c z) = z + (m + n * Complex.I) := by rw [← e]; ring
    simp only [Function.comp_apply, hθ, e', periodFunctional_add, hq.2, hk, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    push_cast
    ring
  have hrep : ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ T →
      F y = Circle.exp (2 * Real.pi * (k * periodFunctional p (d y) + θ y)) := fun y hy => by
    rw [show (k : ℝ) * periodFunctional p (d y) + θ y = G (d y) by simp [hθ]]
    rw [hq.1]
    exact congrArg F (Subtype.ext (hc.section_spec _ hy).1.symm)
  have hk0 : k ≠ 0 := fun e => hne ⟨θ, hθc, fun y hy => by
    rw [hrep y hy, e]; simp⟩
  obtain ⟨h1, h2⟩ := hc.abs_period_le_of_cover hTX (fun _ => rfl) hq S hS hcov φ K hφc hφ hvar
  rw [finrank_euclideanSpace, Fintype.card_fin] at h1 h2
  have hB : (2 * Fintype.card ι * 3 ^ (3 * iteratedExp 12 (t + 10) ^ 2) * (K + 1) : ℕ) ≤ B := by
    refine le_trans ?_ (periodBound_le_tower (x := t + K + 10) (K := K)
      (N := iteratedExp 12 (t + 10)) (by omega) (by omega) (iteratedExp_mono_right 12 (by omega)))
    gcongr
  have hNB : iteratedExp 12 (t + 10) ≤ B :=
    iteratedExp_le_iteratedExp (by norm_num) (by omega)
  have hle : ∀ a b : ℤ, b = k * a → |b| ≤ B → |a| ≤ B := fun a b e hb =>
    le_trans (by
      rw [e, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hk0)) hb
  refine ⟨c, d, p, hc.mono hNB, hp, hle p.1 q.1 (by simp [hk]) (h1.trans ?_),
    hle p.2 q.2 (by simp [hk]) (h2.trans ?_), ⟨k, hk0, θ, hθc, hrep⟩, hcirc⟩ <;>
    exact_mod_cast hB

end IsSeifertLevel

end LowDimensionalTopology.Tower
