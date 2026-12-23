/-
The coefficients of the differential of the flavours as numbers of discs, and its square.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.PairCounts
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# The discs of index one sorted by their multiplicity at the basepoint

Let each multiplicity at the basepoint have finitely many discs of index one between two
generators of a set closed under classes.  Then the coefficient `c x y n` of the differential of
the flavours is the number of these discs modulo two, and the convolution of `c` with itself
counts the composable pairs by the multiplicity of their juxtaposition.  The pairs over a class
that is no full loop are even, and the full loops are counted by the degeneration parity, so the
convolution vanishes (Ozsváth and Szabó, Theorem 4.1).

## Main definitions

* `FloerAnalysis.DiscLevels.LevelDisc α β z J x y n`: the discs of multiplicity `n`.
* `FloerAnalysis.DiscLevels.Inputs α β z J G`: finiteness, positivity and even pairs.

## Main results

* `FloerAnalysis.DiscLevels.levelCount_eq_natCard`: the coefficients.
* `FloerAnalysis.DiscLevels.Inputs.convolve_eq_zero`: the square.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.DiscLevels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α β : Fin d → Circle → S) (z : S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The discs of index one from `x` to `y` of multiplicity `n` at `z`. -/
abbrev LevelDisc (x y : Gen α β) (n : ℤ) : Type _ :=
  {t : Disc α β J x y // IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n}

/-- The count of the discs from `x` to `y` at the drop `n` of levels. -/
abbrev count (x y : Gen α β) (n : ℤ) : ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z J
    (x : SymmetricProductSpace S d) y n

variable {α β z J}

/-- The counts vanish for negative drops of levels. -/
theorem count_of_neg (x y : Gen α β) {n : ℤ} (hn : n < 0) : count α β z J x y n = 0 :=
  if_pos hn

/-- **The coefficients are numbers of discs.** -/
theorem levelCount_eq_natCard (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β} {n : ℤ} (hn : 0 ≤ n)
    (hfin : Finite (LevelDisc α β z J x y n)) :
    count α β z J x y n = (Nat.card (LevelDisc α β z J x y n) : ZMod 2) := by
  have hμ : ∀ (φ : Cls α β x y), IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
      ∀ μ, IsMaslovIndex (range ∘ α) (range ∘ β) φ μ → μ = 1 := fun φ h μ h' =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique h' h
  have hm : ∀ (φ : Cls α β x y), IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n →
      ∀ k, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ k ↔ k = n := fun φ h k =>
    ⟨fun h' => (existsUnique_mult φ hz).unique h' h, fun h' => h' ▸ h⟩
  let e : (Σ φ : {φ : Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧
        ((∀ μ, IsMaslovIndex (range ∘ α) (range ∘ β) φ μ → μ = 1) ∧
          ∀ k, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ k ↔ k = n)},
      ↥(Orbits α β J φ.1)) ≃ LevelDisc α β z J x y n :=
    { toFun := fun t => ⟨⟨⟨t.1.1, t.1.2.1⟩, t.2⟩, (t.1.2.2.2 n).2 rfl⟩
      invFun := fun t => ⟨⟨t.1.1.1, t.1.1.2, hμ _ t.1.1.2, hm _ t.2⟩, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [count, levelCount, if_neg (not_lt.2 hn), ← Nat.card_congr e]
  exact HatDifferential.diskCount_eq_natCard (Finite.of_equiv _ e.symm)

variable (α β z J) in
/-- On the generators in `G`: finitely many discs of each multiplicity, none negative, evenly many
pairs over the classes of index two that are no full loops, and vanishing parities. -/
structure Inputs (G : Set (Gen α β)) : Prop where
  /-- The point lies off the circles. -/
  off : z ∈ offCurves (range ∘ α) (range ∘ β)
  /-- Each multiplicity has finitely many discs. -/
  finite : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (LevelDisc α β z J x y n)
  /-- The discs are not negative at the point. -/
  nonneg : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
    ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n
  /-- The pairs are even over every class of index two that is no full loop. -/
  even : ∀ (x v : Gen α β) (χ : Cls α β x v),
    IsMaslovIndex (range ∘ α) (range ∘ β) χ 2 → ¬ (x = v ∧ IsFull α β χ) →
      (Nat.card (PairsOver α β J χ) : ZMod 2) = 0
  /-- The degeneration parities vanish. -/
  parity_eq_zero : ∀ x ∈ G, parity α β J x = 0
  /-- A class joins generators of the set only to generators of the set. -/
  closed : ∀ x y : Gen α β, x ∈ G → Nonempty (Cls α β x y) → y ∈ G

variable {G : Set (Gen α β)} (h : Inputs α β z J G) (hα : CurveFamily.IsCurveFamily α)
  (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)

include h hα hβ hαβ in
/-- **The composable pairs of one multiplicity are even in number.** -/
theorem Inputs.natCard_composable_eq_zero [Finite G] {x v : Gen α β} (hx : x ∈ G) (hv : v ∈ G)
    (n : ℤ) :
    (Nat.card {t : Composable α β J x v //
      IsClassMultiplicity (range ∘ α) (range ∘ β) z (glue t) n} : ZMod 2) = 0 := by
  classical
  have : Finite {t : Composable α β J x v //
      IsClassMultiplicity (range ∘ α) (range ∘ β) z (glue t) n} :=
    finite_pairs (A := Disc α β J) (B := Disc α β J) (f := fun _ _ t => t.1.1) (g := fun _ _ t => t.1.1) h.off
      (fun x y t => h.nonneg x y _ ⟨_, t.2.2⟩) (fun x y t => h.nonneg x y _ ⟨_, t.2.2⟩)
      h.closed h.finite h.finite hx hv n
  set T := {t : Composable α β J x v //
    IsClassMultiplicity (range ∘ α) (range ∘ β) z (glue t) n}
  -- the fibre over a class of the pairs is even unless the class is a full loop
  have hfib : ∀ χ : Cls α β x v, ¬ (x = v ∧ IsFull α β χ) →
      (Nat.card {t : Composable α β J x v // glue t = χ} : ZMod 2) = 0 := fun χ hχ => by
    by_cases h2 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 2
    · rw [Nat.card_congr (pairsOverEquiv χ)]
      exact h.even x v χ h2 hχ
    · have : IsEmpty {t : Composable α β J x v // glue t = χ} := ⟨fun ⟨t, ht⟩ => h2 (ht ▸
        (isMaslovIndex_juxtapose hα hβ hαβ x.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl)⟩
      simp
  have hrest : (Nat.card {t : T // ¬ (x = v ∧ IsFull α β (glue t.1))} : ZMod 2) = 0 := by
    refine BrokenCount.natCard_eq_zero_of_fibers
      (fun t : {t : T // ¬ (x = v ∧ IsFull α β (glue t.1))} => glue t.1.1) fun χ => ?_
    by_cases hχ : ¬ (x = v ∧ IsFull α β χ) ∧
        IsClassMultiplicity (range ∘ α) (range ∘ β) z χ n
    · rw [← hfib χ hχ.1]
      exact congrArg Nat.cast (Nat.card_congr
        { toFun := fun t => ⟨t.1.1.1, t.2⟩
          invFun := fun t => ⟨⟨⟨t.1, t.2.symm ▸ hχ.2⟩, t.2.symm ▸ hχ.1⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
    · have : IsEmpty {t : {t : T // ¬ (x = v ∧ IsFull α β (glue t.1))} // glue t.1.1 = χ} :=
        ⟨fun t => hχ ⟨t.2 ▸ t.1.2, t.2 ▸ t.1.1.2⟩⟩
      simp
  rw [Nat.card_congr (Equiv.sumCompl fun t : T => x = v ∧ IsFull α β (glue t.1)).symm,
    Nat.card_sum, Nat.cast_add, hrest, add_zero]
  by_cases hfull : x = v ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := hfull
    rw [← h.parity_eq_zero x hx, parity, ← Nat.card_congr (fullPairsEquiv x)]
    exact congrArg Nat.cast (Nat.card_congr
      { toFun := fun t => ⟨t.1.1, t.2.2⟩
        invFun := fun t => ⟨⟨t.1, t.2 z h.off⟩, rfl, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  · have : IsEmpty {t : T // x = v ∧ IsFull α β (glue t.1)} := ⟨fun t => hfull
      ⟨t.2.1, (existsUnique_mult (glue t.1.1) h.off).unique t.1.2 (t.2.2 z h.off)⟩⟩
    simp

include h hα hβ hαβ in
/-- **The square of the differential of the flavours is zero**, as the convolution of its
coefficients with themselves. -/
theorem Inputs.convolve_eq_zero [Finite G] (x v : G) (n : ℤ) :
    FlavourLevels.convolve (fun a b : G => count α β z J a b)
      (fun a b : G => count α β z J a b) x v n = 0 := by
  have hc : ∀ (a b : G) k, 0 ≤ k →
      count α β z J a b k = (Nat.card (LevelDisc α β z J a.1 b.1 k) : ZMod 2) :=
    fun a b k hk => levelCount_eq_natCard hα hβ hαβ h.off hk (h.finite a.1 a.2 b.1 b.2 k)
  exact (convolve_eq_natCard (A := Disc α β J) (B := Disc α β J) (f := fun _ _ t => t.1.1) (g := fun _ _ t => t.1.1) h.off
    (fun x y t => h.nonneg x y _ ⟨_, t.2.2⟩) (fun x y t => h.nonneg x y _ ⟨_, t.2.2⟩)
    h.closed h.finite h.finite hc hc x v n).trans
      (h.natCard_composable_eq_zero hα hβ hαβ x.2 v.2 n)

include h hα hβ hαβ in
/-- A count that is not zero has a disc. -/
theorem Inputs.nonempty_of_count_ne_zero {x y : Gen α β} (hx : x ∈ G) (hy : y ∈ G) {n : ℤ}
    (hne : count α β z J x y n ≠ 0) : Nonempty (LevelDisc α β z J x y n) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hn : 0 ≤ n := not_lt.1 fun hn => hne (count_of_neg x y hn)
  rw [levelCount_eq_natCard hα hβ hαβ h.off hn (h.finite x hx y hy n), Nat.card_of_isEmpty] at hne
  exact hne Nat.cast_zero

end FloerAnalysis.DiscLevels
