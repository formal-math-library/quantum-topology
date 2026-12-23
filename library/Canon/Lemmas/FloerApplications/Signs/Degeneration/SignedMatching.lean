/-
Lemmas only: the signed count of the pairs that cover the surface once, under a correspondence.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPairs
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Matching

/-!
# Correspondences and the signed count of full pairs

The signed count of the pairs of discs of index one that cover the surface once is the sum, over
the pairs of classes whose juxtaposition does, of the products of the signed counts of the two
classes.  So a bijection of generators and classes that keeps index one, multiplicities and these
products keeps the signed count.

## Main results

* `FarFloer.Signs.Degeneration.finsum_sigma_mul`: sums of products over pairs.
* `FarFloer.Signs.Degeneration.signedFull_eq_finsum`: the sum over pairs of classes.
* `FarFloer.Signs.Degeneration.signedFull_eq_of_matches`: the signed count is kept.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FarFloer.Signs.Degeneration

/-- A finite sum is the sum over the values of a map of the sums over its fibres. -/
theorem finsum_eq_finsum_fibres {T C : Type*} [Finite T] (π : T → C) (f : T → ℤ) :
    ∑ᶠ t, f t = ∑ᶠ c, ∑ᶠ t : {t // π t = c}, f t := by
  classical
  have := Fintype.ofFinite T
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image π)
    (g := π) fun t _ => Finset.mem_image_of_mem π (Finset.mem_univ t),
    finsum_eq_sum_of_support_subset (s := Finset.univ.image π)]
  · exact Finset.sum_congr rfl fun c _ => by
      rw [Finset.sum_subtype (p := fun t => π t = c) _ (by simp), ← finsum_eq_sum_of_fintype]
  · intro c hc
    by_contra hne
    have : IsEmpty {t // π t = c} :=
      ⟨fun t => hne (Finset.mem_image.2 ⟨t.1, Finset.mem_univ _, t.2⟩)⟩
    exact hc (finsum_of_isEmpty _)

/-- A finite sum of products over pairs in two families is the sum of the products of the sums. -/
theorem finsum_sigma_mul {I : Type*} {A B : I → Type*} (a : ∀ i, A i → ℤ) (b : ∀ i, B i → ℤ)
    [Finite (Σ i, A i × B i)] :
    ∑ᶠ t : Σ i, A i × B i, a t.1 t.2.1 * b t.1 t.2.2 =
      ∑ᶠ i, (∑ᶠ s, a i s) * ∑ᶠ s, b i s := by
  rw [finsum_eq_finsum_fibres (fun t : Σ i, A i × B i => t.1)]
  refine finsum_congr fun i => ?_
  rw [← finsum_comp_equiv (Equiv.sigmaSubtype (β := fun i => A i × B i) i).symm]
  rcases isEmpty_or_nonempty (A i × B i) with hem | ⟨⟨s₀, s₁⟩⟩
  · rcases isEmpty_prod.1 hem with h | h <;> simp [finsum_of_isEmpty]
  · have hinj : Injective fun s : A i × B i => (⟨i, s⟩ : Σ i, A i × B i) :=
      fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have := Finite.of_injective _ hinj
    have : Finite (A i) := Finite.of_injective (fun s => (s, s₁)) fun _ _ h => congrArg Prod.fst h
    have : Finite (B i) := Finite.of_injective (fun s => (s₀, s)) fun _ _ h => congrArg Prod.snd h
    have := Fintype.ofFinite (A i)
    have := Fintype.ofFinite (B i)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}
  {α β : Fin d → Circle → S}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))

/-- Two classes of index one, there and back, whose juxtaposition covers the surface once. -/
abbrev FullClasses (x : Gen α β) : Type _ :=
  Σ (y : Gen α β) (φ : {φ : Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 1}),
    {ψ : Cls α β y x // IsMaslovIndex (range ∘ α) (range ∘ β) ψ 1 ∧ IsFull α β (juxtapose φ.1 ψ)}

/-- **The pairs sorted by their two classes.** -/
theorem signedFull_eq_finsum (x : Gen α β) [Finite (FullPairs α β J x)] :
    signedFull α β o J x = ∑ᶠ c : FullClasses x,
      (∑ᶠ O ∈ Orbits α β J c.2.1.1, o.diskSign (x := x) (y := c.1) J c.2.1.1 O) *
        ∑ᶠ O ∈ Orbits α β J c.2.2.1, o.diskSign (x := c.1) (y := x) J c.2.2.1 O := by
  simp only [← finsum_set_coe_eq_finsum_mem]
  let e : FullPairs α β J x ≃
      Σ c : FullClasses x, ↥(Orbits α β J c.2.1.1) × ↥(Orbits α β J c.2.2.1) :=
    { toFun := fun t => ⟨⟨(fullPairsByClasses x t).1, (fullPairsByClasses x t).2.1,
        (fullPairsByClasses x t).2.2.1⟩, (fullPairsByClasses x t).2.2.2⟩
      invFun := fun s => (fullPairsByClasses x).symm ⟨s.1.1, s.1.2.1, s.1.2.2, s.2⟩
      left_inv := fun t => (fullPairsByClasses x).symm_apply_apply t
      right_inv := fun _ => rfl }
  have : Finite (Σ c : FullClasses x, ↥(Orbits α β J c.2.1.1) × ↥(Orbits α β J c.2.2.1)) :=
    Finite.of_equiv _ e
  refine (finsum_eq_of_bijective e e.bijective fun _ => rfl).trans
    (finsum_sigma_mul (I := FullClasses x)
      (fun c (O : ↥(Orbits α β J c.2.1.1)) => o.diskSign (x := x) (y := c.1) J c.2.1.1 O.1)
      fun c (O : ↥(Orbits α β J c.2.2.1)) => o.diskSign (x := c.1) (y := x) J c.2.2.1 O.1)

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d' : ℕ}
  {α' β' : Fin d' → Circle → S'}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
  (o' : CoherentOrientation 𝒥' (torus (range ∘ α')) (torus (range ∘ β')))

/-- **A correspondence keeps the signed count**: bijections of the generators and classes that
keep index one and multiplicities, and the products of the signed counts over the pairs of classes
that cover the surface once. -/
theorem signedFull_eq_of_matches (g : Gen α β ≃ Gen α' β')
    (E : ∀ x y, Cls α β x y ≃ Cls α' β' (g x) (g y)) {h : S → S'} (hh : Surjective h)
    (hoff : ∀ p, h p ∈ offCurves (range ∘ α') (range ∘ β') ↔
      p ∈ offCurves (range ∘ α) (range ∘ β))
    (hidx : ∀ x y φ, IsMaslovIndex (range ∘ α') (range ∘ β') (E x y φ) 1 ↔
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1)
    (hmult : ∀ p ∈ offCurves (range ∘ α) (range ∘ β), ∀ x y φ n,
      IsClassMultiplicity (range ∘ α') (range ∘ β') (h p) (E x y φ) n ↔
        IsClassMultiplicity (range ∘ α) (range ∘ β) p φ n)
    (x : Gen α β) [Finite (FullPairs α β J x)] [Finite (FullPairs α' β' J' (g x))]
    (hcount : ∀ y φ ψ, IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
      IsMaslovIndex (range ∘ α) (range ∘ β) ψ 1 → IsFull α β (juxtapose φ ψ) →
      (∑ᶠ O ∈ Orbits α' β' J' (E x y φ), o'.diskSign (x := g x) (y := g y) J' (E x y φ) O) *
          ∑ᶠ O ∈ Orbits α' β' J' (E y x ψ),
            o'.diskSign (x := g y) (y := g x) J' (E y x ψ) O =
        (∑ᶠ O ∈ Orbits α β J φ, o.diskSign (x := x) (y := y) J φ O) *
          ∑ᶠ O ∈ Orbits α β J ψ, o.diskSign (x := y) (y := x) J ψ O) :
    signedFull α' β' o' J' (g x) = signedFull α β o J x := by
  have hfull : ∀ y φ ψ, IsFull α' β' (juxtapose (E x y φ) (E y x ψ)) ↔
      IsFull α β (juxtapose φ ψ) := fun y φ ψ => by
    rw [isFull_juxtapose_iff, isFull_juxtapose_iff]
    refine ⟨fun H p hp n m hn hm => H _ ((hoff p).2 hp) n m ((hmult p hp _ _ φ n).2 hn)
      ((hmult p hp _ _ ψ m).2 hm), fun H q hq n m hn hm => ?_⟩
    obtain ⟨p, rfl⟩ := hh q
    have hp := (hoff p).1 hq
    exact H p hp n m ((hmult p hp _ _ φ n).1 hn) ((hmult p hp _ _ ψ m).1 hm)
  rw [signedFull_eq_finsum, signedFull_eq_finsum]
  symm
  refine finsum_eq_of_bijective (Equiv.sigmaCongr g fun y => Equiv.sigmaCongr
    ((E x y).subtypeEquiv fun φ => (hidx x y φ).symm) fun φ => (E y x).subtypeEquiv fun ψ =>
      and_congr (hidx y x ψ).symm (hfull y φ.1 ψ).symm) (Equiv.bijective _) fun c => ?_
  exact (hcount c.1 c.2.1.1 c.2.2.1 c.2.1.2 c.2.2.2.1 c.2.2.2.2).symm

end FarFloer.Signs.Degeneration

end
