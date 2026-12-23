/-
The classes of a cable fixed by permutations of its parallels and the coinvariants of their braids.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.PermBraids
import Canon.Lemmas.Lasagna.CablingDirectedSystem.Average
import Canon.Lemmas.Lasagna.CablingSystem.Composite
import Canon.Lemmas.StatementNotions.PairInsertion.Basic
import Canon.StatementNotions.StrandPermutation.Sanity

/-!
# Fixed classes and coinvariants

Let each permutation that keeps the directions of the parallels act by exactly one map, in
characteristic zero.  Then the average of a class over these permutations has the same image in the
coinvariants of the braid cobordisms, and it is determined by this image.

## Main results

* `Lasagna.mk_of_isAverage`: averages in the coinvariants.
-/

noncomputable section

open scoped Manifold DirectSum
open Metric StatementNotions

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {F : Type w} [Field F] {N : ℕ} {A : Theory.{v} F N} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A braid cobordism of the parallels acts as its permutation. -/
theorem exists_inTheory_of_isBraid (A : Theory.{v} F N) {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) :
    ∃ f, IsStrandPermutation.InTheory A T (fun i => (b.perm i).1.sumCongr (b.perm i).2) f ∧
      ∀ d v, DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => v) =
          DirectSum.of (fun p => A.space (cable T k) p) d (f d v) := by
  obtain ⟨f, hf⟩ := StrandPermutationSanity.exists_actsBy (A := A) E hE.eulerCharacteristic_eq
  exact ⟨f, .braid hE hf, hf⟩

variable (hσ : ∀ σ ∈ parabolicSubgroup k, ∃! f, IsStrandPermutation.InTheory A T σ f)

include hσ

/-- The coinvariants do not see permutations that keep the directions. -/
theorem mk_permutation {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))}
    (h : σ ∈ parabolicSubgroup k) {f : ∀ d : ℤ × ℤ, Module.End F (A.space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory A T σ f) (d : ℤ × ℤ) (x : A.space (cable T k) d) :
    SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d (f d x)) =
      SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d x) := by
  choose τ hτ using fun i => h i (Set.mem_univ i)
  obtain ⟨b, E, hE, rfl⟩ := FloerLinks.CabledHomology.exists_isBraid_perm T τ
  obtain rfl : σ = fun i => (b.perm i).1.sumCongr (b.perm i).2 := funext fun i => (hτ i).symm
  obtain ⟨g, hg, e⟩ := exists_inTheory_of_isBraid A hE
  obtain rfl := (hσ _ h).unique hf hg
  have h : DirectSum.of (fun p => A.space (cable T k) p) d x - DirectSum.of _ _ _ ∈
      Submodule.span F (cableBraidRelators A T k) :=
    Submodule.subset_span ⟨b, E, d, x, hE, rfl⟩
  rw [← e]
  exact ((Submodule.Quotient.eq _).2 h).symm

variable [CharZero F]

/-- An average has the same image in the coinvariants, and is zero if this image is zero. -/
theorem mk_of_isAverage {d d' : ℤ × ℤ} {x : A.space (cable T k) d} {y : A.space (cable T k) d'}
    (h : IsCablingDirectedSystem.IsAverage A T (parabolicSubgroup k) x y) :
    SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d' y) =
        SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d x) ∧
      (SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d x) = 0 →
        y = 0) := by
  obtain ⟨a, ha, haf, -, hag⟩ := exists_average (A := A) (T := T)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit hσ
  rw [ha] at h
  refine ⟨h ▸ hag d _ (SymmetrizedCable.mk A T k ∘ₗ DirectSum.lof F _
    (fun p => A.space (cable T k) p) d) (fun σ h f hf => mk_permutation hσ h hf d) x, fun h0 => ?_⟩
  -- the averages on all bidegrees together kill the relators
  have hP : Submodule.span F (cableBraidRelators A T k) ≤ LinearMap.ker (DirectSum.lmap a) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    obtain ⟨f, hf, e⟩ := exists_inTheory_of_isBraid A hE
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, e]
    refine (DirectSum.lmap_lof a d v).trans (Eq.trans (congrArg _ ?_)
      (DirectSum.lmap_lof a d (f d v)).symm)
    exact (LinearMap.congr_fun (congrFun (haf _ (fun i _ => ⟨b.perm i, rfl⟩) f hf).2 d) v).symm
  have h1 := hP ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [LinearMap.mem_ker] at h1
  have h2 := h.trans ((DirectSum.lmap_lof a d x).symm.trans h1)
  exact (map_eq_zero_iff _ (DirectSum.of_injective (β := fun p => A.space (cable T k) p) d')).1 h2

end Lasagna

end
