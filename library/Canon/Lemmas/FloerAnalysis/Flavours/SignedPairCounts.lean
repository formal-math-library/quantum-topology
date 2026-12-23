/-
Convolutions of weighted numbers of points as weighted numbers of composable pairs.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.PairCounts

/-!
# Weighted composable pairs

Give every point over a class a weight in a ring, for example a sign.  Then the convolution of
two weighted counts, sorted by the multiplicity at the basepoint, is the count of the composable
pairs weighted by the products.  So two convolutions agree as soon as the weighted pairs over
each single class do, as they do at the two ends of the oriented one-manifolds of Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, p.52.

## Main definitions

* `FloerAnalysis.DiscLevels.weightCount f w z x y n`: the weighted count.

## Main results

* `FloerAnalysis.DiscLevels.convolve_weightCount`: the convolution counts pairs.
* `FloerAnalysis.DiscLevels.convolve_weightCount_comm`: equal over each class, equal convolutions.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.DiscLevels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {R : Type*} [CommRing R]

/-- The sum of the weights of the points of multiplicity `n`. -/
def weightCount {A : Gen α β → Gen α β → Type*} (f : ∀ x y, A x y → Cls α β x y)
    (w : ∀ x y, A x y → R) (z : S) (x y : Gen α β) (n : ℤ) : R :=
  ∑ᶠ a : Counted f z x y n, w x y a.1

variable {z : S} {A B A' B' : Gen α β → Gen α β → Type*}
  {f : ∀ x y, A x y → Cls α β x y} {g : ∀ x y, B x y → Cls α β x y}
  {f' : ∀ x y, A' x y → Cls α β x y} {g' : ∀ x y, B' x y → Cls α β x y}
  {wA : ∀ x y, A x y → R} {wB : ∀ x y, B x y → R}
  {wA' : ∀ x y, A' x y → R} {wB' : ∀ x y, B' x y → R}

omit [RiemannSurface S] [Nonempty S] in
/-- The weighted count vanishes where the points are non-negative and `n` is negative. -/
theorem weightCount_of_neg
    (hf : ∀ x y (a : A x y) n, IsClassMultiplicity (range ∘ α) (range ∘ β) z (f x y a) n → 0 ≤ n)
    (x y : Gen α β) {n : ℤ} (hn : n < 0) : weightCount f wA z x y n = 0 := by
  have : IsEmpty (Counted f z x y n) := ⟨fun a => absurd (hf x y a.1 n a.2) (not_le.2 hn)⟩
  exact finsum_of_isEmpty _

omit [RiemannSurface S] [Nonempty S] in
/-- A multiplicity with a weighted count that is not zero has a point. -/
theorem nonempty_of_weightCount_ne_zero {x y : Gen α β} {n : ℤ}
    (h : weightCount f wA z x y n ≠ 0) : Nonempty (Counted f z x y n) := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  exact h (finsum_of_isEmpty _)

variable (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
  (hf : ∀ x y (a : A x y) n, IsClassMultiplicity (range ∘ α) (range ∘ β) z (f x y a) n → 0 ≤ n)
  (hg : ∀ x y (b : B x y) n, IsClassMultiplicity (range ∘ α) (range ∘ β) z (g x y b) n → 0 ≤ n)
  {G : Set (Gen α β)}
  (hclosed : ∀ x y : Gen α β, x ∈ G → Nonempty (Cls α β x y) → y ∈ G)
  [Finite G]
  (hfinA : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (Counted f z x y n))
  (hfinB : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (Counted g z x y n))

include hz hf hg hclosed hfinA hfinB in
/-- **The convolution of weighted counts is the weighted count of pairs.** -/
theorem convolve_weightCount (x v : G) (n : ℤ) :
    FlavourLevels.convolve (fun a b : G => weightCount f wA z a.1 b.1)
        (fun a b : G => weightCount g wB z a.1 b.1) x v n =
      ∑ᶠ t : Pairs f g z x.1 v.1 n, wA x.1 t.1.1 t.1.2.1 * wB t.1.1 v.1 t.1.2.2 := by
  classical
  have := Fintype.ofFinite G
  have := fun (y : G) k => hfinA x.1 x.2 y.1 y.2 k
  have := fun (y : G) k => hfinB y.1 y.2 v.1 v.2 k
  have := fun (y : G) k => Fintype.ofFinite (Counted f z x.1 y.1 k)
  have := fun (y : G) k => Fintype.ofFinite (Counted g z y.1 v.1 k)
  have := finite_pairs hz hf hg hclosed hfinA hfinB x.2 v.2 n
  have := Fintype.ofFinite (Pairs f g z x.1 v.1 n)
  obtain ⟨e, he⟩ : ∃ e : (Σ (y : G) (k : ↥(Finset.Icc (0 : ℤ) n)),
      Counted f z x.1 y.1 k.1 × Counted g z y.1 v.1 (n - k.1)) ≃ Pairs f g z x.1 v.1 n,
      ∀ s, (e s).1 = ⟨s.1.1, s.2.2.1.1, s.2.2.2.1⟩ := by
    refine ⟨Equiv.ofBijective (fun s => ⟨⟨s.1.1, s.2.2.1.1, s.2.2.2.1⟩, ?_⟩) ⟨?_, ?_⟩,
      fun s => rfl⟩
    · have := isClassMultiplicity_juxtapose hz x.1.2 s.1.1.2 v.1.2 s.2.2.1.2 s.2.2.2.2
      rwa [add_sub_cancel] at this
    · rintro ⟨⟨y, hy⟩, ⟨k, hk⟩, ⟨t₁, ht₁⟩, t₂, ht₂⟩ ⟨⟨y', hy'⟩, ⟨k', hk'⟩, ⟨t₁', ht₁'⟩, t₂', ht₂'⟩ e
      replace e : (⟨y, t₁, t₂⟩ : Σ y : Gen α β, A x.1 y × B y v.1) = ⟨y', t₁', t₂'⟩ :=
        congrArg Subtype.val e
      cases e
      obtain rfl : k = k' := (existsUnique_mult (f x.1 y t₁) hz).unique ht₁ ht₁'
      rfl
    · rintro ⟨⟨y, t₁, t₂⟩, ht⟩
      obtain ⟨k, hk, -⟩ := existsUnique_mult (f x.1 y t₁) hz
      obtain ⟨k', hk', -⟩ := existsUnique_mult (g y v.1 t₂) hz
      have h₁ := hf x.1 y t₁ k hk
      have h₂ := hg y v.1 t₂ k' hk'
      have hsum : k + k' = n := (existsUnique_mult (juxtapose _ _) hz).unique
        (isClassMultiplicity_juxtapose hz x.1.2 y.2 v.1.2 hk hk') ht
      exact ⟨⟨⟨y, hclosed x.1 y x.2 ⟨f x.1 y t₁⟩⟩, ⟨k, Finset.mem_Icc.2 ⟨h₁, by omega⟩⟩,
        ⟨t₁, hk⟩, t₂, by rwa [show n - k = k' by omega]⟩, rfl⟩
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e, FlavourLevels.convolve,
    finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc (0 : ℤ) n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weightCount, weightCount, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [he]

variable
  (hf' : ∀ x y (a : A' x y) n, IsClassMultiplicity (range ∘ α) (range ∘ β) z (f' x y a) n → 0 ≤ n)
  (hg' : ∀ x y (b : B' x y) n, IsClassMultiplicity (range ∘ α) (range ∘ β) z (g' x y b) n → 0 ≤ n)
  (hfinA' : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (Counted f' z x y n))
  (hfinB' : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (Counted g' z x y n))

include hz hf hg hclosed hfinA hfinB hf' hg' hfinA' hfinB' in
/-- **Two convolutions agree when the weighted pairs over each class do.** -/
theorem convolve_weightCount_comm {x v : G} {n : ℤ}
    (hends : ∀ χ : Cls α β x.1 v.1, IsClassMultiplicity (range ∘ α) (range ∘ β) z χ n →
      ∑ᶠ t : {t : Σ y : Gen α β, A x.1 y × B y v.1 //
          juxtapose (f x.1 t.1 t.2.1) (g t.1 v.1 t.2.2) = χ},
        wA x.1 t.1.1 t.1.2.1 * wB t.1.1 v.1 t.1.2.2 =
      ∑ᶠ t : {t : Σ y : Gen α β, A' x.1 y × B' y v.1 //
          juxtapose (f' x.1 t.1 t.2.1) (g' t.1 v.1 t.2.2) = χ},
        wA' x.1 t.1.1 t.1.2.1 * wB' t.1.1 v.1 t.1.2.2) :
    FlavourLevels.convolve (fun a b : G => weightCount f wA z a.1 b.1)
        (fun a b : G => weightCount g wB z a.1 b.1) x v n =
      FlavourLevels.convolve (fun a b : G => weightCount f' wA' z a.1 b.1)
        (fun a b : G => weightCount g' wB' z a.1 b.1) x v n := by
  classical
  rw [convolve_weightCount hz hf hg hclosed hfinA hfinB,
    convolve_weightCount hz hf' hg' hclosed hfinA' hfinB']
  have := finite_pairs hz hf hg hclosed hfinA hfinB x.2 v.2 n
  have := finite_pairs hz hf' hg' hclosed hfinA' hfinB' x.2 v.2 n
  have := Fintype.ofFinite (Pairs f g z x.1 v.1 n)
  have := Fintype.ofFinite (Pairs f' g' z x.1 v.1 n)
  let π : Pairs f g z x.1 v.1 n → Cls α β x.1 v.1 := fun t => juxtapose (f _ _ t.1.2.1) (g _ _ t.1.2.2)
  let π' : Pairs f' g' z x.1 v.1 n → Cls α β x.1 v.1 :=
    fun t => juxtapose (f' _ _ t.1.2.1) (g' _ _ t.1.2.2)
  set T := Finset.univ.image π ∪ Finset.univ.image π'
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (t := T) (g := π) fun t _ => Finset.mem_union_left _
      (Finset.mem_image_of_mem π (Finset.mem_univ t)),
    ← Finset.sum_fiberwise_of_maps_to (t := T) (g := π') fun t _ => Finset.mem_union_right _
      (Finset.mem_image_of_mem π' (Finset.mem_univ t))]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  have hn : IsClassMultiplicity (range ∘ α) (range ∘ β) z χ n := by
    rcases Finset.mem_union.1 hχ with h | h <;> obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h <;>
      exact t.2
  rw [Finset.sum_subtype (p := fun t => π t = χ) _ (by simp), ← finsum_eq_sum_of_fintype,
    Finset.sum_subtype (p := fun t => π' t = χ) _ (by simp), ← finsum_eq_sum_of_fintype]
  let e : {t : Σ y : Gen α β, A x.1 y × B y v.1 //
      juxtapose (f x.1 t.1 t.2.1) (g t.1 v.1 t.2.2) = χ} ≃ {t // π t = χ} :=
    { toFun := fun t => ⟨⟨t.1, t.2.symm ▸ hn⟩, t.2⟩
      invFun := fun t => ⟨t.1.1, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : {t : Σ y : Gen α β, A' x.1 y × B' y v.1 //
      juxtapose (f' x.1 t.1 t.2.1) (g' t.1 v.1 t.2.2) = χ} ≃ {t // π' t = χ} :=
    { toFun := fun t => ⟨⟨t.1, t.2.symm ▸ hn⟩, t.2⟩
      invFun := fun t => ⟨t.1.1, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv e, ← finsum_comp_equiv e']
  exact hends χ hn

end FloerAnalysis.DiscLevels
