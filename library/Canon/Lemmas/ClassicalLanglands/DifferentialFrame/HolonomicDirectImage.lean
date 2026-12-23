import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.HolonomicLocalization
import Mathlib.RingTheory.FiniteType

/-!
# Direct images of holonomic modules from an affine open subset

Let `φ : R → R'` be a map of finitely generated `k`-algebras and `ψ` a map of rings with frames
over it, carrying the frame to the frame, as for the restriction of operators to an affine open
subset. A holonomic module over the target is holonomic over the source: its growth does not see
the difference, and over the source the growth gives finite generation.

## Main results

* `DifferentialFrame.HasGrowth.restrict`: growth passes to the source.
* `DifferentialFrame.HasCharDimLE.restrict`: so does holonomicity.
-/

noncomputable section

open Module

namespace DifferentialFrame

variable {k R D R' D' : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  [CommRing R'] [Algebra k R'] [Ring D'] [Algebra k D'] {n : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame R' D' n} (φ : R →ₐ[k] R') (ψ : D →+* D')
  {M : Type*} [AddCommGroup M] [Module k M] [Module D M] [Module D' M]

omit [Algebra k D] [Algebra k D'] in
/-- Growth passes along a map carrying the frame to the frame, the generators of the source
being among those of the target. -/
theorem HasGrowth.restrict {σ τ : Type*} {g : σ → R} {g' : τ → R'} (e : σ → τ)
    (he : ∀ s, φ (g s) = g' (e s)) (hcoeff : ∀ r, ψ (Φ.coeff r) = Ψ.coeff (φ r))
    (hop : ∀ i, ψ (Φ.op i) = Ψ.op i) (hsmul : ∀ (P : D) (m : M), P • m = ψ P • m) {d : ℕ}
    (h : Ψ.HasGrowth k g' M d) : Φ.HasGrowth k g M d := by
  obtain ⟨F, c, hF, hc⟩ := h
  refine ⟨F, c, ⟨hF.mono, hF.finite, fun s j m hm => ?_, fun i j m hm => ?_, hF.exhaustive⟩, hc⟩
  · rw [hsmul, hcoeff, he]
    exact hF.coeff_mem (e s) j m hm
  · rw [hsmul, hop]
    exact hF.op_mem i j m hm

/-- A holonomic module over the target of such a map is holonomic over the source. For the
restriction of operators to an affine open subset this says that the direct image of a holonomic
module is holonomic. -/
theorem HasCharDimLE.restrict [CharZero k] [Algebra.FiniteType k R] [Algebra.FiniteType k R']
    [IsScalarTower k D M] [IsScalarTower k D' M]
    (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hk' : ∀ c, Ψ.coeff (algebraMap k R' c) = algebraMap k D' c)
    (x : Fin n → R) (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
    (hcoeff : ∀ r, ψ (Φ.coeff r) = Ψ.coeff (φ r)) (hop : ∀ i, ψ (Φ.op i) = Ψ.op i)
    (hsmul : ∀ (P : D) (m : M), P • m = ψ P • m) (h : Ψ.HasCharDimLE M n) :
    Φ.HasCharDimLE M n := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k R›.out
  obtain ⟨t, ht⟩ := ‹Algebra.FiniteType k R'›.out
  set g : s → R := Subtype.val
  set g' : s ⊕ t → R' := Sum.elim (fun a => φ (g a)) Subtype.val with hg'def
  have hg : Algebra.adjoin k (Set.range g) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs
  have hg' : Algebra.adjoin k (Set.range g') = ⊤ :=
    top_le_iff.1 <| ht.symm.le.trans <| Algebra.adjoin_mono fun a ha => ⟨Sum.inr ⟨a, ha⟩, rfl⟩
  exact ((h.hasGrowth hk' hg').restrict φ ψ (g := g) Sum.inl (fun a => rfl) hcoeff hop
    hsmul).hasCharDimLE hk x hx hg

end DifferentialFrame
