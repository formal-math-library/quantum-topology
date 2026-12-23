/-
Neighbourhoods of the diagonal at the scale of a compact set.
-/
import Canon.FieldTheory.BV.Parametrix
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Scales over compact sets

Points are linked by a set of pairs when one of the two orders lies in it.  For a compact set and
a neighbourhood of the diagonal there is a smaller one whose chains of three links that start in
the compact set stay in a compact set and in the neighbourhood, with a closed margin.

## Main definitions and results

* `BVTheory.IsLinked`, `BVTheory.IsSmallOver`, `BVTheory.IsClusteredOver`.
* `BVTheory.exists_link_compact`, `BVTheory.exists_scale`.
-/

open scoped Manifold Topology
open Set Filter Metric

noncomputable section

universe u

namespace BVTheory

variable {M : Type u} {k : ℕ}

/-- One of the two orders of the points is a pair in `V`. -/
def IsLinked (V : Set (Fin 2 → M)) (a b : M) : Prop := ![a, b] ∈ V ∨ ![b, a] ∈ V

theorem IsLinked.symm {V : Set (Fin 2 → M)} {a b : M} (h : IsLinked V a b) : IsLinked V b a :=
  Or.symm h

theorem IsLinked.mono {V V' : Set (Fin 2 → M)} {a b : M} (h : IsLinked V a b) (hV : V ⊆ V') :
    IsLinked V' a b :=
  h.imp (fun h => hV h) fun h => hV h

/-- The pairs in `S` with a point in `K` are linked by `V`. -/
def IsSmallOver (S : Set (Fin 2 → M)) (K : Set M) (V : Set (Fin 2 → M)) : Prop :=
  ∀ a b, IsLinked S a b → a ∈ K → IsLinked V a b

theorem IsSmallOver.mono {S : Set (Fin 2 → M)} {K K' : Set M} {V V' : Set (Fin 2 → M)}
    (h : IsSmallOver S K V) (hK : K' ⊆ K) (hV : V ⊆ V') : IsSmallOver S K' V' :=
  fun a b hab ha => (h a b hab (hK ha)).mono hV

theorem IsSmallOver.of_subset {S : Set (Fin 2 → M)} {V : Set (Fin 2 → M)} (h : S ⊆ V)
    (K : Set M) : IsSmallOver S K V :=
  fun _ _ hab _ => hab.mono h

/-- In the tuples of `S` with a point in `K` any two points are linked by `V`. -/
def IsClusteredOver (S : Set (Fin k → M)) (K : Set M) (V : Set (Fin 2 → M)) : Prop :=
  ∀ x ∈ S, ∀ p, x p ∈ K → ∀ i j, IsLinked V (x i) (x j)

theorem IsClusteredOver.mono {S : Set (Fin k → M)} {K K' : Set M} {V V' : Set (Fin 2 → M)}
    (h : IsClusteredOver S K V) (hK : K' ⊆ K) (hV : V ⊆ V') : IsClusteredOver S K' V' :=
  fun x hx p hp i j => (h x hx p (hK hp) i j).mono hV

variable [TopologicalSpace M]

/-- Linked points vary in an open set. -/
theorem isOpen_setOf_isLinked {V : Set (Fin 2 → M)} (hV : IsOpen V) (i j : Fin k) :
    IsOpen {x : Fin k → M | IsLinked V (x i) (x j)} := by
  refine (hV.preimage (f := fun x : Fin k → M => ![x i, x j]) (continuous_pi fun a => ?_)).union
    (hV.preimage (f := fun x : Fin k → M => ![x j, x i]) (continuous_pi fun a => ?_)) <;>
  · fin_cases a <;> simpa using continuous_apply _

/-- The clustered tuples form an open set. -/
theorem isOpen_setOf_clustered {V : Set (Fin 2 → M)} (hV : IsOpen V) {K : Set M}
    (hK : IsClosed K) :
    IsOpen {x : Fin k → M | ∀ p, x p ∈ K → ∀ i j, IsLinked V (x i) (x j)} := by
  rw [show {x : Fin k → M | ∀ p, x p ∈ K → ∀ i j, IsLinked V (x i) (x j)} =
      ⋂ p, ({x : Fin k → M | x p ∈ K}ᶜ ∪ ⋂ i, ⋂ j, {x | IsLinked V (x i) (x j)}) by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]]
  exact isOpen_iInter_of_finite fun p => (hK.preimage (continuous_apply p)).isOpen_compl.union
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_setOf_isLinked hV i j)

/-- A tuple of pairs as a pair. -/
theorem mem_isDiagonalNhd_pair {V : Set (Fin 2 → M)} (hV : IsDiagonalNhd V) (a : M) :
    ![a, a] ∈ V := by
  convert hV.2 a using 1
  funext i
  fin_cases i <;> rfl

/-- Finitely many neighbourhoods of the diagonal meet in one. -/
theorem IsDiagonalNhd.iInter {ι : Type*} [Finite ι] {V : ι → Set (Fin k → M)}
    (hV : ∀ i, IsDiagonalNhd (V i)) : IsDiagonalNhd (⋂ i, V i) :=
  ⟨isOpen_iInter_of_finite fun i => (hV i).1, fun x => mem_iInter.2 fun i => (hV i).2 x⟩

theorem IsDiagonalNhd.inter {V V' : Set (Fin k → M)} (hV : IsDiagonalNhd V)
    (hV' : IsDiagonalNhd V') : IsDiagonalNhd (V ∩ V') :=
  ⟨hV.1.inter hV'.1, fun x => ⟨hV.2 x, hV'.2 x⟩⟩

variable [T2Space M] [LocallyCompactSpace M]

/-- The points linked to a compact set by a small enough neighbourhood of the diagonal lie in any
given neighbourhood of it that has compact closure. -/
theorem exists_link_compact {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ C', IsCompact C' ∧ C ⊆ C' ∧ C' ⊆ U ∧ ∃ V : Set (Fin 2 → M), IsDiagonalNhd V ∧
      ∀ a b, a ∈ C → IsLinked V a b → b ∈ C' := by
  obtain ⟨C', hC', hCC', hC'U⟩ := exists_compact_between hC hU hCU
  refine ⟨C', hC', hCC'.trans interior_subset, hC'U,
    ({x : Fin 2 → M | x 0 ∈ C ∧ x 1 ∉ interior C'} ∪
      {x | x 1 ∈ C ∧ x 0 ∉ interior C'})ᶜ, ⟨?_, ?_⟩, ?_⟩
  · exact (((hC.isClosed.preimage (continuous_apply 0)).inter
      (isOpen_interior.isClosed_compl.preimage (continuous_apply 1))).union
        ((hC.isClosed.preimage (continuous_apply 1)).inter
          (isOpen_interior.isClosed_compl.preimage (continuous_apply 0)))).isOpen_compl
  · intro x
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_and, not_not]
    exact ⟨fun h => hCC' h, fun h => hCC' h⟩
  · intro a b ha hab
    simp only [IsLinked, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_and, not_not,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hab
    exact interior_subset (hab.elim (fun h => h.1 ha) fun h => h.2 ha)

variable [SecondCountableTopology M]

/-- **A scale for a compact set**, inside any given neighbourhood of it. -/
theorem exists_scale {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {W : Set (Fin 2 → M)} (hW : IsDiagonalNhd W) :
    ∃ V F, IsDiagonalNhd V ∧ IsClosed F ∧ ∃ K₁ K', IsCompact K₁ ∧ IsCompact K' ∧
      K ⊆ interior K₁ ∧ K₁ ⊆ K' ∧ K' ⊆ U ∧
      (∀ a b c e, a ∈ K₁ → IsLinked V a b → IsLinked V b c → IsLinked V c e →
        b ∈ K' ∧ c ∈ K' ∧ e ∈ K') ∧
      (∀ a b c d e f g, a ∈ K₁ → IsLinked V a b → IsLinked V b c → IsLinked V c d →
        IsLinked V a e → IsLinked V e f → IsLinked V f g → ![d, g] ∈ F) ∧
      ∀ a b, a ∈ K' → b ∈ K' → ![a, b] ∈ F → IsLinked W a b := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨r, hr, hrK, hrU⟩ : ∃ r, 0 < r ∧ IsCompact (cthickening r K) ∧ cthickening r K ⊆ U := by
    obtain ⟨D, hD, hKD, hDU⟩ := exists_compact_between hK hU hKU
    obtain ⟨r, hr, h⟩ := hK.exists_cthickening_subset_open isOpen_interior hKD
    have h' := h.trans interior_subset
    exact ⟨r, hr, hD.of_isClosed_subset isClosed_cthickening h', h'.trans hDU⟩
  have hO : IsOpen {p : M × M | IsLinked W p.1 p.2} := by
    refine (hW.1.preimage (f := fun p : M × M => ![p.1, p.2]) (continuous_pi fun a => ?_)).union
      (hW.1.preimage (f := fun p : M × M => ![p.2, p.1]) (continuous_pi fun a => ?_)) <;>
    · fin_cases a <;> simp [continuous_fst, continuous_snd]
  obtain ⟨δ, hδ, hδW⟩ := (hrK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open
    hO (by rintro _ ⟨a, -, rfl⟩; exact Or.inl (mem_isDiagonalNhd_pair hW a))
  set ε := min r δ / 16 with hε
  have hεpos : 0 < ε := by have := lt_min hr hδ; positivity
  have hεr : 8 * ε < r := by
    have := min_le_left r δ; linarith
  have hεδ : 8 * ε < δ := by
    have := min_le_right r δ; linarith
  refine ⟨{x | dist (x 0) (x 1) < ε}, {x | dist (x 0) (x 1) ≤ 6 * ε},
    ⟨isOpen_lt ((continuous_apply 0).dist (continuous_apply 1)) continuous_const,
      fun x => by simpa using hεpos⟩,
    isClosed_le ((continuous_apply 0).dist (continuous_apply 1)) continuous_const,
    cthickening ε K, cthickening r K,
    hrK.of_isClosed_subset isClosed_cthickening (cthickening_mono (by linarith) K), hrK,
    (self_subset_thickening hεpos K).trans ((isOpen_thickening).subset_interior_iff.2
      (thickening_subset_cthickening ε K)),
    cthickening_mono (by linarith) K, hrU, ?_, ?_, ?_⟩
  · intro a b c e ha hab hbc hce
    simp only [IsLinked, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      dist_comm b a, dist_comm c b, dist_comm e c, or_self] at hab hbc hce
    obtain ⟨a₀, ha₀, had⟩ := (mem_thickening_iff).1
      (cthickening_subset_thickening' (δ₁ := ε) (δ₂ := 2 * ε) (by linarith) (by linarith) K ha)
    have key : ∀ x, dist a x ≤ 3 * ε → x ∈ cthickening r K := fun x hx =>
      mem_cthickening_of_dist_le x a₀ r K ha₀ (by
        have := dist_triangle x a a₀; rw [dist_comm x a] at this; linarith)
    have h1 := dist_triangle a b c
    have h2 := dist_triangle a c e
    exact ⟨key b (by linarith), key c (by linarith), key e (by linarith)⟩
  · intro a b c d e f g _ hab hbc hcd hae hef hfg
    simp only [IsLinked, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      dist_comm b a, dist_comm c b, dist_comm d c, dist_comm e a, dist_comm f e, dist_comm g f,
      or_self] at hab hbc hcd hae hef hfg
    show dist (![d, g] 0) (![d, g] 1) ≤ 6 * ε
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := dist_triangle4 a b c d
    have h2 := dist_triangle4 a e f g
    have h3 := dist_triangle d a g
    rw [dist_comm d a] at h3
    linarith
  · intro a b ha _ hab
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hab
    refine hδW (a := (a, b)) ((mem_thickening_iff).2 ⟨(a, a), ⟨a, ha, rfl⟩, ?_⟩)
    rw [Prod.dist_eq]
    simp only [dist_self, dist_comm b a]
    exact max_lt hδ (by linarith)

end BVTheory
