import Canon.AlgebraicGeometry.FunctorOfPoints.AffineRing
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of the spectrum of a coordinate ring

The coordinate ring of an affine group scheme over a commutative ring `k` is the `k`-algebra that
corepresents its functor of points.  This file gathers what decides whether the spectrum of such
a ring is connected:

* the spectra of any two algebras that corepresent the same functor are homeomorphic;
* the spectrum of a ring is connected exactly when the ring is not zero and `0` and `1` are its
  only idempotents;
* the ring of pairs of integers of the same parity has a connected spectrum, which is not
  irreducible: it is the union of two copies of `Spec ℤ` that meet at the prime `2`.
-/

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ConnectedExample

/-! ### Any corepresenting algebra will do -/

section Transport

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable] {A : CommAlgCat.{u} k}

/-- The spectrum of every algebra that corepresents `G` is homeomorphic to the spectrum of the
chosen coordinate ring of `G`. -/
def spectrumHomeomorph (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    PrimeSpectrum A ≃ₜ
      PrimeSpectrum (ringOfFunctions (C := CommAlgCat.{u} k) (G ⋙ forget GrpCat)) :=
  PrimeSpectrum.homeomorphOfRingEquiv (CommAlgCat.algEquivOfIso
    (e.uniqueUpToIso (G ⋙ forget GrpCat).corepresentableBy)).toRingEquiv

end Transport

/-! ### Idempotents and connectedness -/

/-- The spectrum of a commutative ring is connected exactly when the ring is not zero and `0` and
`1` are its only idempotents. -/
theorem connectedSpace_primeSpectrum_iff (R : Type u) [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1 := by
  rw [connectedSpace_iff_clopen, PrimeSpectrum.nonempty_iff_nontrivial]
  refine and_congr_right fun _ => ⟨fun h a ha => ?_, fun h s hs => ?_⟩
  · rcases h _ (PrimeSpectrum.isClopen_iff.2 ⟨a, ha, rfl⟩) with h0 | h1
    · exact Or.inl (ha.eq_zero_of_isNilpotent
        ((PrimeSpectrum.basicOpen_eq_bot_iff a).1 (SetLike.coe_injective h0)))
    · refine Or.inr (sub_eq_zero.1 (ha.one_sub.eq_zero_of_isNilpotent
        ((PrimeSpectrum.basicOpen_eq_bot_iff (1 - a)).1 (SetLike.coe_injective ?_)))).symm
      ext p
      have hp : a ∉ p.asIdeal :=
        (h1.symm ▸ Set.mem_univ p : p ∈ (PrimeSpectrum.basicOpen a : Set _))
      have h0 : a * (1 - a) ∈ p.asIdeal := by
        rw [mul_sub, mul_one, ha.eq, sub_self]
        exact zero_mem _
      simpa using (p.isPrime.mem_or_mem h0).resolve_left hp
  · obtain ⟨a, ha, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    rcases h a ha with rfl | rfl
    · left; simp
    · right; simp

/-! ### The point -/

/-- The `k`-algebra `k` corepresents the functor `R ↦ 1`: there is one `k`-algebra map from `k`
to `R`. -/
def pointCorep (k : Type u) [CommRing k] :
    ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of PUnit.{u + 1}) ⋙
      forget GrpCat).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{u + 1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-! ### Pairs of integers of the same parity -/

/-- The ring of the pairs of integers `(a, b)` with `a ≡ b` modulo `2`. -/
abbrev ParityPairs : Subring (ℤ × ℤ) :=
  RingHom.eqLocus ((Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ))
    ((Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ))

/-- The only idempotents of the ring of pairs of the same parity are `0` and `1`: the pairs
`(1, 0)` and `(0, 1)` are not in it. -/
theorem eq_zero_or_one_of_isIdempotentElem_parityPairs (a : ParityPairs)
    (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := a
  have hx : x * x = x := congrArg (fun b : ParityPairs => b.1.1) ha
  have hy : y * y = y := congrArg (fun b : ParityPairs => b.1.2) ha
  have hxy' : ((x : ℤ) : ZMod 2) = ((y : ℤ) : ZMod 2) := hxy
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hx with rfl | rfl <;>
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hy with rfl | rfl
  · exact Or.inl rfl
  · exact absurd hxy' (by decide)
  · exact absurd hxy' (by decide)
  · exact Or.inr rfl

/-- The spectrum of the ring of pairs of the same parity is connected. -/
theorem connectedSpace_primeSpectrum_parityPairs : ConnectedSpace (PrimeSpectrum ParityPairs) :=
  (connectedSpace_primeSpectrum_iff ParityPairs).2
    ⟨inferInstance, eq_zero_or_one_of_isIdempotentElem_parityPairs⟩

/-- The spectrum of the ring of pairs of the same parity is not irreducible: `(2, 0)` and
`(0, 2)` are not nilpotent and their product is `0`. -/
theorem not_irreducibleSpace_primeSpectrum_parityPairs :
    ¬ IrreducibleSpace (PrimeSpectrum ParityPairs) := by
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  intro h
  have hu : ((2, 0) : ℤ × ℤ) ∈ ParityPairs :=
    show (((2 : ℤ) : ℤ) : ZMod 2) = (((0 : ℤ) : ℤ) : ZMod 2) by decide
  have hv : ((0, 2) : ℤ × ℤ) ∈ ParityPairs :=
    show (((0 : ℤ) : ℤ) : ZMod 2) = (((2 : ℤ) : ℤ) : ZMod 2) by decide
  have h0 : (⟨(2, 0), hu⟩ * ⟨(0, 2), hv⟩ : ParityPairs) ∈ nilradical ParityPairs := by
    rw [show (⟨(2, 0), hu⟩ * ⟨(0, 2), hv⟩ : ParityPairs) = 0 from Subtype.ext (by simp)]
    exact zero_mem _
  rcases h.mem_or_mem h0 with h1 | h1
  · obtain ⟨n, hn⟩ := mem_nilradical.1 h1
    have := congrArg (fun b : ParityPairs => b.1.1) hn
    exact pow_ne_zero n two_ne_zero this
  · obtain ⟨n, hn⟩ := mem_nilradical.1 h1
    have := congrArg (fun b : ParityPairs => b.1.2) hn
    exact pow_ne_zero n two_ne_zero this

end AlgebraicGeometry.AffineGroupScheme.ConnectedExample
