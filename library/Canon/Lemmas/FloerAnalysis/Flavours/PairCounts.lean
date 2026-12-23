/-
The convolution of two numbers of points over classes as a number of composable pairs.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs

/-!
# Composable pairs sorted by the multiplicity at the basepoint

Let two families of points over classes be non-negative at a point off the circles, and finitely
many of each multiplicity there between the generators of a set closed under classes.  Then the
convolution of their numbers modulo two is the number of the composable pairs whose juxtaposition
has the given multiplicity, as multiplicities add (Ozsváth and Szabó, p.48).

## Main definitions

* `FloerAnalysis.DiscLevels.Counted f z x y n`: the points of multiplicity `n`.
* `FloerAnalysis.DiscLevels.Pairs f g z x v n`: the pairs whose juxtaposition has multiplicity `n`.

## Main results

* `FloerAnalysis.DiscLevels.finite_pairs`: the pairs of one multiplicity are finitely many.
* `FloerAnalysis.DiscLevels.convolve_eq_natCard`: the convolution counts them.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.DiscLevels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}

/-- The points of the multiplicity `n` at `z`, the map `f` giving their classes. -/
abbrev Counted {A : Gen α β → Gen α β → Type*} (f : ∀ x y, A x y → Cls α β x y) (z : S)
    (x y : Gen α β) (n : ℤ) : Type _ :=
  {a : A x y // IsClassMultiplicity (range ∘ α) (range ∘ β) z (f x y a) n}

/-- The composable pairs whose juxtaposition has multiplicity `n` at `z`. -/
abbrev Pairs {A B : Gen α β → Gen α β → Type*} (f : ∀ x y, A x y → Cls α β x y)
    (g : ∀ x y, B x y → Cls α β x y) (z : S) (x v : Gen α β) (n : ℤ) : Type _ :=
  {t : Σ y : Gen α β, A x y × B y v //
    IsClassMultiplicity (range ∘ α) (range ∘ β) z
      (juxtapose (f x t.1 t.2.1) (g t.1 v t.2.2)) n}

variable {z : S} (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
  {A B : Gen α β → Gen α β → Type*}
  {f : ∀ x y, A x y → Cls α β x y} {g : ∀ x y, B x y → Cls α β x y}
  (hf : ∀ x y (a : A x y) n, IsClassMultiplicity (range ∘ α) (range ∘ β) z (f x y a) n → 0 ≤ n)
  (hg : ∀ x y (b : B x y) n, IsClassMultiplicity (range ∘ α) (range ∘ β) z (g x y b) n → 0 ≤ n)
  {G : Set (Gen α β)}
  (hclosed : ∀ x y : Gen α β, x ∈ G → Nonempty (Cls α β x y) → y ∈ G)

include hz hf hg hclosed in
/-- The pairs of one multiplicity, sorted by the multiplicity of the first. -/
theorem exists_equiv_pairs {x v : Gen α β} (hx : x ∈ G) (n : ℤ) :
    Nonempty ((Σ (y : G) (k : ↥(Finset.Icc (0 : ℤ) n)),
        Counted f z x y.1 k.1 × Counted g z y.1 v (n - k.1)) ≃ Pairs f g z x v n) := by
  refine ⟨Equiv.ofBijective (fun s => ⟨⟨s.1.1, s.2.2.1.1, s.2.2.2.1⟩, ?_⟩) ⟨?_, ?_⟩⟩
  · have := isClassMultiplicity_juxtapose hz x.2 s.1.1.2 v.2 s.2.2.1.2 s.2.2.2.2
    rwa [add_sub_cancel] at this
  · rintro ⟨⟨y, hy⟩, ⟨k, hk⟩, ⟨t₁, ht₁⟩, t₂, ht₂⟩ ⟨⟨y', hy'⟩, ⟨k', hk'⟩, ⟨t₁', ht₁'⟩, t₂', ht₂'⟩ e
    replace e : (⟨y, t₁, t₂⟩ : Σ y : Gen α β, A x y × B y v) = ⟨y', t₁', t₂'⟩ :=
      congrArg Subtype.val e
    cases e
    obtain rfl : k = k' := (existsUnique_mult (f x y t₁) hz).unique ht₁ ht₁'
    rfl
  · rintro ⟨⟨y, t₁, t₂⟩, ht⟩
    have hy : y ∈ G := hclosed x y hx ⟨f x y t₁⟩
    obtain ⟨k, hk, -⟩ := existsUnique_mult (f x y t₁) hz
    obtain ⟨k', hk', -⟩ := existsUnique_mult (g y v t₂) hz
    have h₁ := hf x y t₁ k hk
    have h₂ := hg y v t₂ k' hk'
    have hsum : k + k' = n := (existsUnique_mult (juxtapose _ _) hz).unique
      (isClassMultiplicity_juxtapose hz x.2 y.2 v.2 hk hk') ht
    exact ⟨⟨⟨y, hy⟩, ⟨k, Finset.mem_Icc.2 ⟨h₁, by omega⟩⟩, ⟨t₁, hk⟩, t₂,
      by rwa [show n - k = k' by omega]⟩, rfl⟩

variable [Finite G]
  (hfinA : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (Counted f z x y n))
  (hfinB : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (Counted g z x y n))

include hz hf hg hclosed hfinA hfinB

/-- Finitely many pairs have one multiplicity. -/
theorem finite_pairs {x v : Gen α β} (hx : x ∈ G) (hv : v ∈ G) (n : ℤ) :
    Finite (Pairs f g z x v n) := by
  obtain ⟨e⟩ := exists_equiv_pairs hz hf hg hclosed (v := v) hx n
  have := fun (y : G) k => hfinA x hx y.1 y.2 k
  have := fun (y : G) k => hfinB y.1 y.2 v hv k
  exact Finite.of_equiv _ e

/-- **The convolution of the numbers of points is the number of pairs.** -/
theorem convolve_eq_natCard {a b : G → G → ℤ → ZMod 2}
    (ha : ∀ (x y : G) n, 0 ≤ n → a x y n = (Nat.card (Counted f z x.1 y.1 n) : ZMod 2))
    (hb : ∀ (x y : G) n, 0 ≤ n → b x y n = (Nat.card (Counted g z x.1 y.1 n) : ZMod 2))
    (x v : G) (n : ℤ) :
    FlavourLevels.convolve a b x v n = (Nat.card (Pairs f g z x.1 v.1 n) : ZMod 2) := by
  classical
  have := Fintype.ofFinite G
  have := fun (y : G) k => hfinA x.1 x.2 y.1 y.2 k
  have := fun (y : G) k => hfinB y.1 y.2 v.1 v.2 k
  obtain ⟨e⟩ := exists_equiv_pairs hz hf hg hclosed (v := v.1) x.2 n
  rw [← Nat.card_congr e, FlavourLevels.convolve, finsum_eq_sum_of_fintype, Nat.card_sigma,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Nat.card_sigma, Nat.cast_sum, ← Finset.sum_coe_sort (Finset.Icc (0 : ℤ) n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := Finset.mem_Icc.1 k.2
  rw [ha _ _ _ hk.1, hb _ _ _ (by omega), Nat.card_prod, Nat.cast_mul]

end FloerAnalysis.DiscLevels
