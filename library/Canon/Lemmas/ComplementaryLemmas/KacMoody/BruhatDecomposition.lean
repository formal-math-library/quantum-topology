/-
The Bruhat decomposition of a Kac–Moody Tits system.
-/
import Canon.AlgebraicGeometry.Group.KacMoody.Basic
import Mathlib.GroupTheory.DoubleCoset

/-!
# The Bruhat decomposition

Let `B` and `N` be the subgroups of a Kac–Moody Tits system on `G`, and `W` its Weyl group.  Every
element of `G` lies in `B n B` for some `n ∈ N`, and `B n B` determines the class of `n` in `W`:
`G` is the disjoint union of the double cosets `B w B`.

## Main results

* `ComplementaryLemmas.BruhatDecomposition.exists_mem_cell`: the double cosets cover `G`.
* `ComplementaryLemmas.BruhatDecomposition.toWeyl_eq_of_mem_cell`: they are disjoint.
* `ComplementaryLemmas.BruhatDecomposition.existsUnique_mem_cell`: the decomposition.
-/

namespace ComplementaryLemmas.BruhatDecomposition

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X} {k G : Type*} [Field k] [Group G]
  (S : D.TitsSystem k G)

/-- The double coset `B n B`. -/
abbrev cell (n : S.normalizer) : Set G :=
  DoubleCoset.doubleCoset (n : G) S.borel S.borel

/-- The union of the double cosets `B n B` is stable under `N` on the left. -/
theorem exists_mul_mem_cell (w : D.cartan.toCoxeterMatrix.Group) :
    ∀ m : S.normalizer, S.toWeyl m = w → ∀ g, (∃ n, g ∈ cell S n) → ∃ n, (m : G) * g ∈ cell S n := by
  induction w using D.cartan.toCoxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one =>
    rintro m hm g ⟨n, hn⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hn
    exact ⟨n, DoubleCoset.mem_doubleCoset.2 ⟨m * b, mul_mem ((S.toWeyl_eq_one_iff m).1 hm) hb, c, hc,
      by simp only [mul_assoc]⟩⟩
  | mul_simple_left w i ih =>
    rintro m hm g hg
    rw [CoxeterMatrix.toCoxeterSystem_simple] at hm
    obtain ⟨s, hs⟩ := S.toWeyl_surjective (D.cartan.toCoxeterMatrix.simple i)
    obtain ⟨n, hn⟩ := ih (s⁻¹ * m) (by rw [map_mul, map_inv, hs, hm, inv_mul_cancel_left]) g hg
    obtain ⟨b, hb, c, hc, h⟩ := DoubleCoset.mem_doubleCoset.1 hn
    have hmg : (m : G) * g = s * b * n * c := by
      rw [mul_assoc (s : G), mul_assoc (s : G), ← h]
      simp [mul_assoc]
    obtain ⟨b₁, hb₁, b₂, hb₂, h | h⟩ := S.bruhat i s n hs b hb
    · exact ⟨n, DoubleCoset.mem_doubleCoset.2 ⟨b₁, hb₁, b₂ * c, mul_mem hb₂ hc, by
        rw [hmg, h]; simp only [mul_assoc]⟩⟩
    · exact ⟨s * n, DoubleCoset.mem_doubleCoset.2 ⟨b₁, hb₁, b₂ * c, mul_mem hb₂ hc, by
        rw [hmg, h]; simp only [mul_assoc]⟩⟩

/-- **The double cosets `B n B` cover `G`.** -/
theorem exists_mem_cell (g : G) : ∃ n, g ∈ cell S n := by
  have h : g ∈ Subgroup.closure ((S.borel : Set G) ∪ S.normalizer) := by
    rw [← Subgroup.sup_eq_closure, S.sup_eq_top]
    exact Subgroup.mem_top g
  have hB : ∀ b ∈ S.borel, ∀ y, (∃ n, y ∈ cell S n) → ∃ n, b * y ∈ cell S n := by
    rintro b hb y ⟨n, hn⟩
    obtain ⟨c, hc, d, hd, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hn
    exact ⟨n, DoubleCoset.mem_doubleCoset.2 ⟨b * c, mul_mem hb hc, d, hd, by
      simp only [mul_assoc]⟩⟩
  induction h using Subgroup.closure_induction_left with
  | one => exact ⟨1, DoubleCoset.mem_doubleCoset.2 ⟨1, one_mem _, 1, one_mem _, by simp⟩⟩
  | mul_left x hx y _ ih =>
    obtain hx | hx := hx
    exacts [hB x hx y ih, exists_mul_mem_cell S _ ⟨x, hx⟩ rfl y ih]
  | inv_mul_cancel x hx y _ ih =>
    obtain hx | hx := hx
    exacts [hB _ (inv_mem hx) y ih, exists_mul_mem_cell S _ ⟨x⁻¹, inv_mem hx⟩ rfl y ih]

/-- **The double cosets `B n B` are disjoint**: they determine the class of `n` in `W`. -/
theorem toWeyl_eq_of_mem_cell {n m : S.normalizer} (h : (n : G) ∈ cell S m) :
    S.toWeyl n = S.toWeyl m := by
  let cs := D.cartan.toCoxeterMatrix.toCoxeterSystem
  have key : ∀ l, ∀ n m : S.normalizer, cs.length (S.toWeyl n) = l →
      l ≤ cs.length (S.toWeyl m) → (n : G) ∈ cell S m → S.toWeyl n = S.toWeyl m := by
    intro l
    induction l with
    | zero =>
      intro n m hn _ h
      have hn1 := cs.length_eq_zero_iff.1 hn
      obtain ⟨b, hb, c, hc, e⟩ := DoubleCoset.mem_doubleCoset.1 h
      have hm : (m : G) ∈ S.borel := by
        have : (m : G) = b⁻¹ * n * c⁻¹ := by rw [e]; group
        rw [this]
        exact mul_mem (mul_mem (inv_mem hb) ((S.toWeyl_eq_one_iff n).1 hn1)) (inv_mem hc)
      rw [hn1, (S.toWeyl_eq_one_iff m).2 hm]
    | succ l ih =>
      intro n m hn hle h
      have hne : S.toWeyl n ≠ 1 := fun e => by
        rw [e, cs.length_one] at hn
        omega
      obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
      have hi' := (cs.isLeftDescent_iff (w := S.toWeyl n) (i := i)).1 hi
      obtain ⟨s, hs⟩ := S.toWeyl_surjective (cs.simple i)
      have hs' : S.toWeyl s = D.cartan.toCoxeterMatrix.simple i :=
        hs.trans (CoxeterMatrix.toCoxeterSystem_simple _ ▸ rfl)
      obtain ⟨b, hb, c, hc, e⟩ := DoubleCoset.mem_doubleCoset.1 h
      have hsn : S.toWeyl (s * n) = cs.simple i * S.toWeyl n := by rw [map_mul, hs]
      have hsm : S.toWeyl (s * m) = cs.simple i * S.toWeyl m := by rw [map_mul, hs]
      have hlen : cs.length (S.toWeyl (s * n)) = l := by rw [hsn]; omega
      have hmul : ((s * n : S.normalizer) : G) = s * b * m * c := by
        rw [Subgroup.coe_mul, e]; simp only [mul_assoc]
      obtain ⟨b₁, hb₁, b₂, hb₂, h | h⟩ := S.bruhat i s m hs' b hb
      · have := ih (s * n) m hlen (by omega) (DoubleCoset.mem_doubleCoset.2
          ⟨b₁, hb₁, b₂ * c, mul_mem hb₂ hc, by rw [hmul, h]; simp only [mul_assoc]⟩)
        rw [this] at hlen
        omega
      · have h₁ := cs.length_simple_mul (S.toWeyl m) i
        have := ih (s * n) (s * m) hlen (by rw [hsm]; omega) (DoubleCoset.mem_doubleCoset.2
          ⟨b₁, hb₁, b₂ * c, mul_mem hb₂ hc, by rw [hmul, h]; simp only [mul_assoc]⟩)
        rw [hsn, hsm] at this
        exact mul_left_cancel this
  obtain hle | hle := le_total (cs.length (S.toWeyl n)) (cs.length (S.toWeyl m))
  · exact key _ n m rfl hle h
  · refine (key _ m n rfl hle ?_).symm
    obtain ⟨b, hb, c, hc, e⟩ := DoubleCoset.mem_doubleCoset.1 h
    exact DoubleCoset.mem_doubleCoset.2 ⟨b⁻¹, inv_mem hb, c⁻¹, inv_mem hc, by rw [e]; group⟩

/-- **The Bruhat decomposition**: every element of `G` lies in `B w B` for exactly one `w ∈ W`. -/
theorem existsUnique_mem_cell (g : G) :
    ∃! w, ∃ n, S.toWeyl n = w ∧ g ∈ cell S n := by
  obtain ⟨n, hn⟩ := exists_mem_cell S g
  refine ⟨S.toWeyl n, ⟨n, rfl, hn⟩, ?_⟩
  rintro w ⟨m, rfl, hm⟩
  obtain ⟨b, hb, c, hc, h⟩ := DoubleCoset.mem_doubleCoset.1 hn
  obtain ⟨b', hb', c', hc', h'⟩ := DoubleCoset.mem_doubleCoset.1 hm
  refine toWeyl_eq_of_mem_cell S (DoubleCoset.mem_doubleCoset.2
    ⟨b'⁻¹ * b, mul_mem (inv_mem hb') hb, c * c'⁻¹, mul_mem hc (inv_mem hc'), ?_⟩)
  have : (m : G) = b'⁻¹ * g * c'⁻¹ := by rw [h']; group
  rw [this, h]
  group

end ComplementaryLemmas.BruhatDecomposition
