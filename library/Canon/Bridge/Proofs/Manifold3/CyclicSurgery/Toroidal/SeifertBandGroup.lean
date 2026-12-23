/-
The group of a piece split along a vertical band.
-/
import Canon.Lemmas.GroupTheory.PushoutTorsion
import Canon.Lemmas.GroupTheory.PushoutCentre
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The group of a piece split along a band

A vertical band of a Seifert fibred piece makes its group the group of the complement of the band
with one more generator `t` which commutes with the fibre `h`.  A slope `h ^ x * t ^ d` is killed
in the amalgam of the complement with a cyclic group along `h = z ^ d`, so the fibre keeps its
infinite order, and for `|d| ≥ 2` so does a torus `⟨h, g * t⟩` with `g` outside the powers of `h`.

## Main results

* `Manifold3.CyclicSurgery.IsBandSplitting.exists_crossing`: the crossing homomorphism.
* `Manifold3.CyclicSurgery.IsBandSplitting.exists_retraction`: a slope crossing once.
* `Manifold3.CyclicSurgery.IsBandSplitting.exists_amalgamHom`: a slope crossing more often.
-/

open Function Monoid

noncomputable section

namespace Manifold3.CyclicSurgery

/-- The group `G` is that of `GA` with one more generator `t` commuting with the element `h` of
infinite order: a homomorphism from `GA` and a value for `t` that commutes with the image of `h`
are those of one homomorphism from `G`, and of only one. -/
structure IsBandSplitting {GA G : Type} [Group GA] [Group G] (ι : GA →* G) (t : G) (h : GA) :
    Prop where
  /-- The generator commutes with `h`. -/
  commute : Commute t (ι h)
  /-- The order of `h` is infinite. -/
  not_isOfFinOrder : ¬ IsOfFinOrder h
  /-- The universal property. -/
  existsUnique_hom : ∀ {K : Type} [Group K] (f : GA →* K) (k : K), Commute k (f h) →
    ∃! Φ : G →* K, Φ.comp ι = f ∧ Φ t = k

namespace IsBandSplitting

variable {GA G : Type} [Group GA] [Group G] {ι : GA →* G} {t : G} {h : GA}

/-- The homomorphism with given values on `GA` and at `t`. -/
theorem exists_hom (hs : IsBandSplitting ι t h) {K : Type} [Group K] (f : GA →* K) (k : K)
    (hk : Commute k (f h)) : ∃ Φ : G →* K, Φ.comp ι = f ∧ Φ t = k :=
  (hs.existsUnique_hom f k hk).exists

/-- The homomorphism that counts the crossings of the band. -/
theorem exists_crossing (hs : IsBandSplitting ι t h) :
    ∃ cr : G →* Multiplicative ℤ, cr.comp ι = 1 ∧ cr t = Multiplicative.ofAdd 1 :=
  hs.exists_hom 1 _ (Commute.all _ _)

/-- **A slope crossing once** is killed by a homomorphism that is the identity on the
complement. -/
theorem exists_retraction (hs : IsBandSplitting ι t h) (x : ℤ) {d : ℤ} (hd : d.natAbs = 1) :
    ∃ Φ : G →* GA, Φ.comp ι = MonoidHom.id GA ∧ Φ t = h ^ (-(x * d)) ∧
      Φ (ι h ^ x * t ^ d) = 1 := by
  obtain ⟨Φ, hΦι, hΦt⟩ :=
    hs.exists_hom (MonoidHom.id GA) (h ^ (-(x * d))) ((Commute.refl h).zpow_left _)
  refine ⟨Φ, hΦι, hΦt, ?_⟩
  have hh : Φ (ι h) = h := DFunLike.congr_fun hΦι h
  have hdd : d * d = 1 := by
    rcases Int.natAbs_eq d with e | e <;> rw [e, hd] <;> rfl
  rw [map_mul, map_zpow, map_zpow, hh, hΦt, ← zpow_mul, ← zpow_add]
  convert zpow_zero h
  linear_combination -x * hdd

/-- **A slope crossing more often** is killed by a homomorphism on which the fibre and a torus
`⟨h, g * t⟩` with `g` no power of `h` are free abelian. -/
theorem exists_amalgamHom (hs : IsBandSplitting ι t h) {x d : ℤ} (hxd : IsCoprime x d)
    (hd : 2 ≤ d.natAbs) :
    ∃ (K : Type) (_ : Group K) (Φ : G →* K), Φ (ι h ^ x * t ^ d) = 1 ∧
      (∀ n : ℤ, Φ (ι h) ^ n = 1 → n = 0) ∧
      ∀ g ∉ Subgroup.zpowers h, ∀ a n : ℤ, Φ (ι h) ^ a * Φ (ι g * t) ^ n = 1 →
        a = 0 ∧ n = 0 := by
  have hd0 : d ≠ 0 := by omega
  let φ : Bool → Multiplicative ℤ →* GA × Multiplicative ℤ := fun b =>
    bif b then (MonoidHom.inl GA (Multiplicative ℤ)).comp (zpowersHom GA h)
    else (MonoidHom.inr GA (Multiplicative ℤ)).comp
      (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd d))
  have hφ : ∀ b, Injective (φ b) := by
    intro b y z hyz
    refine Multiplicative.toAdd.injective ?_
    cases b
    · have h' := congrArg (fun q => (Prod.snd q).toAdd) hyz
      simpa [φ, hd0] using h'
    · exact injective_zpow_iff_not_isOfFinOrder.2 hs.not_isOfFinOrder (congrArg Prod.fst hyz)
  let u : GA →* PushoutI φ :=
    (PushoutI.of (φ := φ) true).comp (MonoidHom.inl GA (Multiplicative ℤ))
  let z : Multiplicative ℤ →* PushoutI φ :=
    (PushoutI.of (φ := φ) false).comp (MonoidHom.inr GA (Multiplicative ℤ))
  let e : PushoutI φ := PushoutI.base φ (Multiplicative.ofAdd 1)
  have hu : u h = e := by
    refine Eq.trans ?_ (PushoutI.of_apply_eq_base φ true (Multiplicative.ofAdd 1))
    show PushoutI.of (φ := φ) true (h, 1) = _
    congr 1
    simp [φ]
  have hz : z (Multiplicative.ofAdd d) = e := by
    refine Eq.trans ?_ (PushoutI.of_apply_eq_base φ false (Multiplicative.ofAdd 1))
    show PushoutI.of (φ := φ) false (1, Multiplicative.ofAdd d) = _
    congr 1
    simp [φ]
  obtain ⟨Φ, hΦι, hΦt⟩ := hs.exists_hom u (z (Multiplicative.ofAdd (-x)))
    (by rw [hu, ← hz]; exact Commute.map (Commute.all _ _) z)
  have hh : Φ (ι h) = e := (DFunLike.congr_fun hΦι h).trans hu
  have he : ∀ n : ℤ, e ^ n = PushoutI.base φ (Multiplicative.ofAdd n) := fun n => by
    show PushoutI.base φ (Multiplicative.ofAdd 1) ^ n = _
    rw [← map_zpow, ← Int.ofAdd_mul, one_mul]
  have hfree : ∀ n : ℤ, e ^ n = 1 → n = 0 := fun n hn => by
    rw [he] at hn
    exact congrArg Multiplicative.toAdd
      (PushoutI.base_injective hφ (hn.trans (map_one _).symm))
  refine ⟨PushoutI φ, inferInstance, Φ, ?_, fun n hn => hfree n (by rwa [hh] at hn),
    fun g hg a n hgn => ?_⟩
  · have hzz : ∀ k m : ℤ, z (Multiplicative.ofAdd k) ^ m = z (Multiplicative.ofAdd (k * m)) :=
      fun k m => by rw [← map_zpow z, ← Int.ofAdd_mul]
    rw [map_mul, map_zpow, map_zpow, hh, hΦt, ← hz, hzz, hzz, ← map_mul z, ← ofAdd_add,
      show d * x + -x * d = 0 by ring, ofAdd_zero, map_one]
  -- a positive power of the product of two letters outside the base is outside the base
  let L : List (Σ _ : Bool, GA × Multiplicative ℤ) :=
    [⟨true, (g, 1)⟩, ⟨false, (1, Multiplicative.ofAdd (-x))⟩]
  have hL : (L.map fun l => PushoutI.of (φ := φ) l.1 l.2).prod = Φ (ι g * t) := by
    rw [map_mul, hΦt, ← MonoidHom.comp_apply, hΦι]
    simp [L, u, z]
  have hout : ∀ l ∈ L, l.2 ∉ (φ l.1).range := by
    intro l hl
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rintro ⟨y, hy⟩
      exact hg ⟨y.toAdd, congrArg Prod.fst hy⟩
    · rintro ⟨y, hy⟩
      have h1 := congrArg (fun q => (Prod.snd q).toAdd) hy
      simp [φ] at h1
      have hdx : d ∣ x := ⟨-y.toAdd, by linarith [h1]⟩
      have := Int.isUnit_iff_natAbs_eq.1 (hxd.isUnit_of_dvd' hdx dvd_rfl)
      omega
  have hword : ∀ L' : List (Σ _ : Bool, GA × Multiplicative ℤ),
      (∀ l ∈ L', l.2 ∉ (φ l.1).range) → (L'.IsChain fun l l' => l.1 ≠ l'.1) →
      (L'.map fun l => PushoutI.of (φ := φ) l.1 l.2).prod ∈ (PushoutI.base φ).range → L' = [] := by
    intro L' hout' hchain hmem
    let w : CoprodI.Word fun _ : Bool => GA × Multiplicative ℤ :=
      ⟨L', fun l hl e => hout' l hl (by rw [e]; exact one_mem _), hchain⟩
    exact congrArg CoprodI.Word.toList (PushoutI.Reduced.eq_empty_of_mem_range hφ (w := w) hout'
      ((PushoutI.ofCoprodI_word_prod (φ := φ) w).symm ▸ hmem))
  have key : ∀ m : ℕ, Φ (ι g * t) ^ m ∈ (PushoutI.base φ).range → m = 0 := by
    intro m hm
    have h3 := hword (List.replicate m L).flatten (fun l hl => by
        simp only [List.mem_flatten, List.mem_replicate] at hl
        obtain ⟨_, ⟨-, rfl⟩, hl⟩ := hl
        exact hout l hl)
      (PushoutI.isChain_flatten_replicate (L := L) (by simp [L]) (by simp [L]) (by simp [L]) m)
      (by rwa [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
        List.prod_replicate, hL])
    by_contra hm0
    simp [L, hm0] at h3
  rw [hh] at hgn
  have hmem : ∀ k : ℤ, Φ (ι g * t) ^ (k * n) ∈ (PushoutI.base φ).range := fun k => by
    refine ⟨Multiplicative.ofAdd (-a * k), ?_⟩
    rw [← he, mul_comm k, zpow_mul (Φ (ι g * t)), eq_inv_of_mul_eq_one_right hgn, ← zpow_neg,
      ← zpow_mul]
  have hn : n = 0 := by
    refine Int.natAbs_eq_zero.1 (key n.natAbs ?_)
    rcases Int.natAbs_eq n with e | e
    · rw [← zpow_natCast, show (n.natAbs : ℤ) = 1 * n by omega]
      exact hmem 1
    · rw [← zpow_natCast, show (n.natAbs : ℤ) = -1 * n by omega]
      exact hmem (-1)
  rw [hn, zpow_zero, mul_one] at hgn
  exact ⟨hfree a hgn, hn⟩

end IsBandSplitting

end Manifold3.CyclicSurgery
