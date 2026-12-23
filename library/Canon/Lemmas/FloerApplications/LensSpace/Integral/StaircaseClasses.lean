/-
From the classes of a lens space surgery to the staircase over a field.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseField

/-!
# Classes, hooks and points over a field

A differential that keeps labels, with an odd number of generators in each class and homology of
dimension at most the number of labels, has one-dimensional homology in each class.  If the middle
hooks of a full knot complex are such classes and the levels of the generators lie within `g`,
then every hook has one-dimensional homology, and so at most one class sits over each point.  The
field is arbitrary; this is the algebra of a lens space surgery read modulo any prime.

## Main results

* `FarFloer.LensSpace.blockRank_eq_of_intertwine`: a bijective chain map between two blocks.
* `FarFloer.LensSpace.natCard_class_eq_two_mul_blockRank_add_one`: the classes.
* `FarFloer.LensSpace.regionDim_point_le_one_of_hooks`: the hooks and the points.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module KnotFloer

section Classes

variable {k X L : Type*} [Field k]

/-- The image of a block is that of the span of its set. -/
theorem range_blockMap_eq_map {ι : Type*} (E : (ι →₀ k) →ₗ[k] (ι →₀ k)) (S : Set ι) :
    LinearMap.range (blockMap E S) = (supported k k S).map (blockMap E S) := by
  refine le_antisymm ?_ LinearMap.map_le_range
  rintro _ ⟨v, rfl⟩
  refine ⟨coordProj k S v, ?_, ?_⟩
  · rw [← range_coordProj]
    exact ⟨v, rfl⟩
  · simp only [blockMap, LinearMap.comp_apply, coordProj_coordProj_of_subset subset_rfl]

/-- A chain map that carries the span of one set bijectively to that of another keeps the rank of
the block. -/
theorem blockRank_eq_of_intertwine {ι : Type*} {d : (X →₀ k) →ₗ[k] (X →₀ k)}
    {D : (ι →₀ k) →ₗ[k] (ι →₀ k)} {P : Set X} {Q : Set ι} (Ψ : (X →₀ k) →ₗ[k] (ι →₀ k))
    (hsurj : (supported k k P).map Ψ = supported k k Q)
    (hinj : Disjoint (supported k k P) (LinearMap.ker Ψ))
    (hchain : ∀ v ∈ supported k k P, blockMap D Q (Ψ v) = Ψ (blockMap d P v)) :
    blockRank D Q = blockRank d P := by
  have h : LinearMap.range (blockMap D Q) = (LinearMap.range (blockMap d P)).map Ψ := by
    rw [range_blockMap_eq_map D Q, ← hsurj, ← Submodule.map_comp, range_blockMap_eq_map d P,
      ← Submodule.map_comp]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hchain v hv).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, hchain v hv⟩
  have hle : LinearMap.range (blockMap d P) ≤ supported k k P :=
    range_coordProj (k := k) P ▸ range_blockMap_le P
  have hi : Function.Injective (Ψ.domRestrict (LinearMap.range (blockMap d P))) :=
    LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun v hv =>
      (Submodule.mem_bot k).2 (Subtype.ext (Submodule.disjoint_def.1 hinj v.1 (hle v.2) hv)))
  rw [blockRank, blockRank, h, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hi

variable {d : (X →₀ k) →ₗ[k] (X →₀ k)} [Finite X] [Fintype L] {lab : X → L}
  (hd : d ∘ₗ d = 0) (hlab : ∀ x y, d (single x 1) y ≠ 0 → lab y = lab x)

include hlab in
/-- The rank of a differential that keeps labels is at most the sum over the classes. -/
theorem finrank_range_le_sum_blockRank :
    finrank k (LinearMap.range d) ≤ ∑ l, blockRank d (lab ⁻¹' {l}) := by
  classical
  have hd' : d = ∑ l, blockMap d (lab ⁻¹' {l}) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      blockMap, coordProj_apply, coordProj_single, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single (lab y) (fun l _ hl => if_neg (Ne.symm hl)) (by simp), if_pos rfl]
    split_ifs with h
    · rfl
    · rw [map_zero, Finsupp.zero_apply]
      by_contra hne
      exact h (hlab x y hne).symm
  have hle : ∀ s : Finset L,
      finrank k (LinearMap.range (∑ l ∈ s, blockMap d (lab ⁻¹' {l}))) ≤
        ∑ l ∈ s, blockRank d (lab ⁻¹' {l}) := fun s => by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl]
      calc finrank k (LinearMap.range (blockMap d (lab ⁻¹' {l}) +
              ∑ l ∈ s, blockMap d (lab ⁻¹' {l})))
          ≤ finrank k ↥(LinearMap.range (blockMap d (lab ⁻¹' {l})) ⊔
              LinearMap.range (∑ l ∈ s, blockMap d (lab ⁻¹' {l}))) := by
            refine Submodule.finrank_mono ?_
            rintro _ ⟨v, rfl⟩
            exact add_mem (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right ⟨v, rfl⟩)
        _ ≤ _ := (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
            rw [blockRank]
            omega)
  exact (congrArg (fun f => finrank k (LinearMap.range f)) hd').le.trans (hle Finset.univ)

include hd hlab in
/-- **Classes of odd size and total at most their number.**  A differential that keeps labels,
with an odd number of generators in each class and homology of dimension at most the number of
labels, has one dimension of homology in each class. -/
theorem natCard_class_eq_two_mul_blockRank_add_one
    (hodd : ∀ l, Odd (Nat.card (lab ⁻¹' {l} : Set X)))
    (htot : Nat.card X ≤ 2 * finrank k (LinearMap.range d) + Fintype.card L) (l : L) :
    Nat.card (lab ⁻¹' {l} : Set X) = 2 * blockRank d (lab ⁻¹' {l}) + 1 := by
  classical
  have hc : Nat.card X = ∑ l, Nat.card (lab ⁻¹' {l} : Set X) := by
    rw [← Nat.card_sigma]
    exact (Nat.card_congr (Equiv.sigmaFiberEquiv lab)).symm
  have hle : ∀ m ∈ (Finset.univ : Finset L),
      2 * blockRank d (lab ⁻¹' {m}) + 1 ≤ Nat.card (lab ⁻¹' {m} : Set X) := fun m _ => by
    have h := two_mul_blockRank_le (D := d) (P := lab ⁻¹' {m}) (blockMap_comp_self hd
      fun p hp r _ y h1 _ => (hlab p y h1).trans hp)
    obtain ⟨n, hn⟩ := hodd m
    omega
  have hr := finrank_range_le_sum_blockRank hlab
  have heq : ∑ m, (2 * blockRank d (lab ⁻¹' {m}) + 1) =
      ∑ m, Nat.card (lab ⁻¹' {m} : Set X) := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hc, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ]
    omega
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 heq l (Finset.mem_univ l)).symm

end Classes

variable {G k : Type*} [Field k] [Finite G] {D : (G × ℤ →₀ k) →ₗ[k] (G × ℤ →₀ k)} {A : G → ℤ}
  (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

include hD hfil hU in
/-- **At most one class over each point.**  The levels lie within `g`, and the axes and the hooks
strictly within `g` have one dimension of homology. -/
theorem regionDim_point_le_one_of_hooks {g : ℤ} (hrange : ∀ x, |A x| ≤ g)
    (hi : regionDim D A {p : ℤ × ℤ | p.1 = 0} = 1) (hj : regionDim D A {p : ℤ × ℤ | p.2 = 0} = 1)
    (hhook : ∀ s, |s| < g → regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1) (m : ℤ) :
    regionDim D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} ≤ 1 := by
  refine regionDim_point_le_one hD hfil hU (fun s => ?_) m
  rcases le_or_gt g |s| with hs | hs
  · rcases le_abs.1 hs with h | h
    · rw [(regionDim_hook_of_levels hU s).1 fun x => ((abs_le.1 (hrange x)).2).trans h, hi]
    · rw [(regionDim_hook_of_levels hU s).2 fun x => by
        have := (abs_le.1 (hrange x)).1
        omega, hj]
  · exact hhook s hs

end FarFloer.LensSpace

end
