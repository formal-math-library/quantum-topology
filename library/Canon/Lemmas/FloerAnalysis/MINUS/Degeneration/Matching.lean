/-
The degeneration parity under a correspondence of classes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs

/-!
# Correspondences and the degeneration parity

The parity sees the orbits only through the products of their numbers over the pairs of classes of
index one whose juxtaposition covers the surface once, and whether it does is read off the
multiplicities of the two classes.  So a bijection of generators and classes that keeps index one
and multiplicities, and these products, keeps the parity.

## Main results

* `FloerAnalysis.Degeneration.isFull_juxtapose_iff`: complementary multiplicities.
* `FloerAnalysis.Degeneration.parity_eq_of_matches`: the parity is kept.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.Degeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {α β : Fin d → Circle → S} {w : Fin l → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A juxtaposition covers the surface once exactly when the multiplicities of its two classes
add to one. -/
theorem isFull_juxtapose_iff {x y z : Gen α β} (φ : Cls α β x y) (ψ : Cls α β y z) :
    IsFull α β (juxtapose φ ψ) ↔ ∀ p ∈ offCurves (range ∘ α) (range ∘ β), ∀ n m,
      IsClassMultiplicity (range ∘ α) (range ∘ β) p φ n →
      IsClassMultiplicity (range ∘ α) (range ∘ β) p ψ m → n + m = 1 := by
  refine forall₂_congr fun p hp => ⟨fun h n m hn hm => ?_, fun h => ?_⟩
  · exact (existsUnique_mult (juxtapose φ ψ) hp).unique
      (isClassMultiplicity_juxtapose hp x.2 y.2 z.2 hn hm) h
  · obtain ⟨n, hn, -⟩ := existsUnique_mult φ hp
    obtain ⟨m, hm, -⟩ := existsUnique_mult ψ hp
    exact h n m hn hm ▸ isClassMultiplicity_juxtapose hp x.2 y.2 z.2 hn hm

/-- A class of index one has finitely many orbits. -/
theorem SquareInputs.finite_orbits (h : SquareInputs α β w J) {x y : Gen α β} {φ : Cls α β x y}
    (hφ : IsMaslovIndex (range ∘ α) (range ∘ β) φ 1) : (Orbits α β J φ).Finite := by
  have := h.finite x y (exponent α β w φ)
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (β := {t : Disc α β J x y // exponent α β w t.1.1 = exponent α β w φ})
    (fun O => ⟨⟨⟨φ, hφ⟩, O⟩, rfl⟩) fun O O' e => ?_)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val e)).2

/-- The pairs that cover the surface once, sorted by their two classes. -/
def fullPairsByClasses (x : Gen α β) : FullPairs α β J x ≃
    Σ (y : Gen α β) (φ : {φ : Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 1})
      (ψ : {ψ : Cls α β y x //
        IsMaslovIndex (range ∘ α) (range ∘ β) ψ 1 ∧ IsFull α β (juxtapose φ.1 ψ)}),
      ↥(Orbits α β J φ.1) × ↥(Orbits α β J ψ.1) where
  toFun t := ⟨t.2.1, t.2.2.1, ⟨t.2.2.2.1.1, t.2.2.2.1.2.1, t.2.2.2.1.2.2.symm ▸ t.1.2⟩, t.2.2.2.2⟩
  invFun s := ⟨⟨_, s.2.2.1.2.2⟩, s.1, s.2.1, ⟨s.2.2.1.1, s.2.2.1.2.1, rfl⟩, s.2.2.2⟩
  left_inv := by
    rintro ⟨⟨χ, hχ⟩, y, φ, ⟨ψ, hψ, hc⟩, o⟩
    change juxtapose φ.1 ψ = χ at hc
    subst hc
    rfl
  right_inv _ := rfl

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d' : ℕ} {α' β' : Fin d' → Circle → S'}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' d',
    TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}

/-- **A correspondence keeps the parity**: bijections of the generators and classes that keep
index one and multiplicities, and the products of the numbers of orbits over the pairs of classes
that cover the surface once. -/
theorem parity_eq_of_matches (g : Gen α β ≃ Gen α' β')
    (E : ∀ x y, Cls α β x y ≃ Cls α' β' (g x) (g y)) {h : S → S'} (hh : Surjective h)
    (hoff : ∀ p, h p ∈ offCurves (range ∘ α') (range ∘ β') ↔
      p ∈ offCurves (range ∘ α) (range ∘ β))
    (hidx : ∀ x y φ, IsMaslovIndex (range ∘ α') (range ∘ β') (E x y φ) 1 ↔
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1)
    (hmult : ∀ p ∈ offCurves (range ∘ α) (range ∘ β), ∀ x y φ n,
      IsClassMultiplicity (range ∘ α') (range ∘ β') (h p) (E x y φ) n ↔
        IsClassMultiplicity (range ∘ α) (range ∘ β) p φ n)
    (hfin : ∀ (x y : Gen α β) (φ : Cls α β x y),
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 → (Orbits α β J φ).Finite)
    (hfin' : ∀ (x y : Gen α' β') (φ : Cls α' β' x y),
      IsMaslovIndex (range ∘ α') (range ∘ β') φ 1 → (Orbits α' β' J' φ).Finite)
    (hcount : ∀ x y φ ψ, IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
      IsMaslovIndex (range ∘ α) (range ∘ β) ψ 1 → IsFull α β (juxtapose φ ψ) →
      (Orbits α' β' J' (E x y φ)).ncard * (Orbits α' β' J' (E y x ψ)).ncard =
        (Orbits α β J φ).ncard * (Orbits α β J ψ).ncard)
    (x : Gen α β) : parity α' β' J' (g x) = parity α β J x := by
  have hfull : ∀ y φ ψ, IsFull α' β' (juxtapose (E x y φ) (E y x ψ)) ↔
      IsFull α β (juxtapose φ ψ) := fun y φ ψ => by
    rw [isFull_juxtapose_iff, isFull_juxtapose_iff]
    refine ⟨fun H p hp n m hn hm => H _ ((hoff p).2 hp) n m ((hmult p hp _ _ φ n).2 hn)
      ((hmult p hp _ _ ψ m).2 hm), fun H q hq n m hn hm => ?_⟩
    obtain ⟨p, rfl⟩ := hh q
    have hp := (hoff p).1 hq
    exact H p hp n m ((hmult p hp _ _ φ n).1 hn) ((hmult p hp _ _ ψ m).1 hm)
  refine congrArg (Nat.cast : ℕ → ZMod 2) (Nat.card_congr ?_).symm
  refine ((fullPairsByClasses x).trans (Equiv.sigmaCongr g fun y => ?_)).trans
    (fullPairsByClasses (g x)).symm
  refine Equiv.sigmaCongr ((E x y).subtypeEquiv fun φ => (hidx x y φ).symm) fun φ => ?_
  refine Equiv.sigmaCongr ((E y x).subtypeEquiv fun ψ =>
    and_congr (hidx y x ψ).symm (hfull y φ.1 ψ).symm) fun ψ => Classical.choice ?_
  have := (hfin x y φ.1 φ.2).to_subtype
  have := (hfin y x ψ.1 ψ.2.1).to_subtype
  have := (hfin' _ _ _ ((hidx x y φ.1).2 φ.2)).to_subtype
  have := (hfin' _ _ _ ((hidx y x ψ.1).2 ψ.2.1)).to_subtype
  show Nonempty (↥(Orbits α β J φ.1) × ↥(Orbits α β J ψ.1) ≃
    ↥(Orbits α' β' J' (E x y φ.1)) × ↥(Orbits α' β' J' (E y x ψ.1)))
  refine Finite.card_eq.1 ?_
  rw [Nat.card_prod, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq]
  exact (hcount x y φ.1 ψ.1 φ.2 ψ.2.1 ψ.2.2).symm

end FloerAnalysis.Degeneration

end
