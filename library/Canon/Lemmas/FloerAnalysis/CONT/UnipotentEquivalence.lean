/-
Unipotent degree zero chain maps are filtered homotopy equivalences.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.Continuation.Unipotent
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount

/-!
# Continuation maps are filtered equivalences

Two relatively graded filtered complexes on the same generators, with the same relative grading
and levels, are filtered homotopy equivalent as soon as some chain map between them has unit
diagonal, strictly lowers an auxiliary weight off the diagonal, has degree zero and does not
raise the level: it is then an isomorphism of filtered complexes and no homotopies are needed.
The second theorem puts this in terms of counts: the map counts finitely many points, which come
with a pair of generators, and the chain map identity is the evenness of the broken pairs.

## Main results

* `FloerAnalysis.UnipotentEquivalence.of_chainMap`: the equivalence from such a chain map.
* `FloerAnalysis.UnipotentEquivalence.of_counts`: the equivalence from counts of solutions.
-/

open FloerAnalysis.BrokenCount

namespace FloerAnalysis.UnipotentEquivalence

variable {G Γ W : Type*} [Finite G] [Preorder Γ] [Preorder W]

/-- A chain map between two graded filtered complexes on the same generators that has unit
diagonal, strictly lowers a weight off it, has degree zero and does not raise the level is a
filtered homotopy equivalence. -/
theorem of_chainMap {d d' f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
    {A : G → Γ} (hd : IsRelativelyGradedComplex d deg A)
    (hd' : IsRelativelyGradedComplex d' deg A) (w : G → W)
    (hchain : d'.comp f = f.comp d) (hdiag : ∀ x, f (Finsupp.single x 1) x = 1)
    (hlow : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → y ≠ x → w y < w x)
    (hdeg : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → deg x y 0 ∧ A y ≤ A x) :
    AreFilteredHomotopyEquivalent d deg A d' deg A := by
  obtain ⟨g, hfg, hgf, hgd, hg⟩ := exists_inverse_chainMap_of_unipotent f d d' w
    (fun x y => deg x y 0 ∧ A y ≤ A x) (fun x => ⟨hd.deg_self x, le_rfl⟩)
    (fun x y z h h' => ⟨by simpa using hd.deg_add x y z 0 0 h.1 h'.1, h'.2.trans h.2⟩)
    hdiag hlow hdeg hchain
  refine ⟨hd, hd', f, g, 0, 0, fun x y => deg x y 0, ?_, ?_, ?_, ?_, ?_, hchain.symm, hgd.symm,
    ?_, ?_⟩
  · exact fun x x' hx' => hdeg x x' (Finsupp.mem_support_iff.1 hx')
  · intro x' x hx
    obtain ⟨h0, hA⟩ := hg x' x (Finsupp.mem_support_iff.1 hx)
    exact ⟨by simpa using hd.deg_symm x' x 0 h0, hA⟩
  · intro x x' y y' m hx hy
    have hx' : deg x' x 0 := by simpa using hd.deg_symm x x' 0 hx
    have hy' : deg y' y 0 := by simpa using hd.deg_symm y y' 0 hy
    constructor
    · intro h
      simpa using hd.deg_add x' y y' m 0 (by simpa using hd.deg_add x' x y 0 m hx' h) hy
    · intro h
      simpa using hd.deg_add x y' y m 0 (by simpa using hd.deg_add x x' y' 0 m hx h) hy'
  · simp
  · simp
  · rw [hgf]
    ext
    simp
  · rw [hfg]
    ext
    simp

/-- Complexes whose differentials count the points of `M` and `M'` are filtered homotopy
equivalent when finitely many points of `N x y` are given for every pair of generators, one
(mod 2) for `x = y`, each of degree zero, not raising the level and strictly lowering the weight
unless `x = y`, and the composable pairs `(M, N)` and `(N, M')` are even in number over every
juxtaposed class. -/
theorem of_counts {c c' : G → G → ZMod 2} {M M' N : G → G → Type*}
    [∀ x y, Finite (M x y)] [∀ x y, Finite (M' x y)] [∀ x y, Finite (N x y)]
    (hc : ∀ x y, c x y = (Nat.card (M x y) : ZMod 2))
    (hc' : ∀ x y, c' x y = (Nat.card (M' x y) : ZMod 2))
    {deg : G → G → ℤ → Prop} {A : G → Γ}
    (hd : IsRelativelyGradedComplex
      (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (c x y)) deg A)
    (hd' : IsRelativelyGradedComplex
      (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (c' x y)) deg A)
    (w : G → W) (hdiag : ∀ x, (Nat.card (N x x) : ZMod 2) = 1)
    (hN : ∀ x y, N x y → deg x y 0 ∧ A y ≤ A x ∧ (y ≠ x → w y < w x))
    {C : G → G → Type*} (j : ∀ x z, (Σ y, N x y × M' y z) ⊕ (Σ y, M x y × N y z) → C x z)
    (heven : ∀ x z φ, (Nat.card {t // j x z t = φ} : ZMod 2) = 0) :
    AreFilteredHomotopyEquivalent
      (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (c x y)) deg A
      (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (c' x y)) deg A := by
  have hne : ∀ x y, (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y,
      Finsupp.single y (Nat.card (N x y) : ZMod 2)) (Finsupp.single x 1) y ≠ 0 →
      Nonempty (N x y) := by
    intro x y h
    rw [linearCombination_single_apply] at h
    by_contra hN'
    rw [not_nonempty_iff] at hN'
    simp at h
  exact of_chainMap hd hd' w (comp_eq_comp (fun _ _ => rfl) hc' hc (fun _ _ => rfl) j heven)
    (fun x => (linearCombination_single_apply _ x x).trans (hdiag x))
    (fun x y h => (hne x y h).elim fun n => (hN x y n).2.2)
    fun x y h => (hne x y h).elim fun n => ⟨(hN x y n).1, (hN x y n).2.1⟩

end FloerAnalysis.UnipotentEquivalence
