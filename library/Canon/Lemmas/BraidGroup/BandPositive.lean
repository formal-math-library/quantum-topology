import Canon.Lemmas.BraidGroup.BandGenerator
import Canon.Lemmas.BraidGroup.SigmaPositive
import Canon.Lemmas.Braid.DualSummit
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
The products of band generators in `BraidGroup n`, the group presented by the Artin generators
`sigma i`: words and exponent sums, the divisors of `δ`, lengths, and heads. The statements are
about `Submonoid.closure (Set.range bandGenerator)` and about the least length of a word; most
are carried over from the braid group `Braid.BraidGroup n` along `BraidGroup.artinEquiv`, where
the band generators, `δ` and the exponent sum form a Garside structure
(`Braid.dualSummitHyp`).
-/

namespace Garside.IsGarside

variable {G : Type*} [Group G] {P : Submonoid G} {Δ : G} {ℓ : G → ℤ}

/-- In a Garside structure a simple prefix `a` of `x` is the head of `x` exactly when no simple
prefix of `x` is longer than `a`. -/
theorem isHead_iff_forall_len_le (h : IsGarside P Δ ℓ) {x a : G} (hx : x ∈ P)
    (ha : IsSimple P Δ a) (hax : Prefix P a x) :
    IsHead P Δ x a ↔ ∀ s, IsSimple P Δ s → Prefix P s x → ℓ s ≤ ℓ a := by
  constructor
  · intro hh s hs hsx
    exact h.len_le_of_prefix (hh.2.2 s hs hsx)
  · intro hmax
    obtain ⟨H, hH⟩ := h.exists_isHead hx
    have haH : Prefix P a H := hH.2.2 a ha hax
    have e : a = H := h.eq_of_prefix_of_len_le haH (hmax H hH.1 hH.2.1)
    rw [e]
    exact hH

end Garside.IsGarside

namespace BraidGroup

open SigmaWord

variable {n : ℕ}

/-! ### Words and exponent sums -/

/-- A braid is a product of band generators exactly when the isomorphism to `Braid.BraidGroup`
sends it to a positive band braid. -/
theorem artinEquiv_mem_bandSubmonoid_iff {x : BraidGroup n} :
    artinEquiv n x ∈ Braid.bandSubmonoid n ↔
      x ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  rw [← map_artinEquiv_closure_range_bandGenerator]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [← (artinEquiv n).injective e]
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The products of band generators are the braids of the lists of band letters. -/
theorem mem_closure_range_bandGenerator_iff_exists_list {x : BraidGroup n} :
    x ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) ↔
      ∃ w : List (BandLetter n), (w.map bandGenerator).prod = x := by
  constructor
  · intro hx
    induction hx using Submonoid.closure_induction with
    | mem s hs => obtain ⟨a, rfl⟩ := hs; exact ⟨[a], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u ++ v, by simp⟩
  · rintro ⟨w, rfl⟩
    refine Submonoid.list_prod_mem _ fun y hy => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy
    exact Submonoid.subset_closure ⟨a, rfl⟩

/-- The isomorphism to `Braid.BraidGroup` is compatible with the exponent sums. -/
theorem exponentSum_artinEquiv (x : BraidGroup n) :
    Braid.BraidGroup.exponentSum n (artinEquiv n x) = exponentSum n x := by
  have h : (Braid.BraidGroup.exponentSum n).comp (artinEquiv n).toMonoidHom = exponentSum n := by
    apply PresentedGroup.ext
    intro i
    show Braid.BraidGroup.exponentSum n (artinEquiv n (sigma i)) = exponentSum n (sigma i)
    rw [artinEquiv_sigma, Braid.BraidGroup.exponentSum_σ, exponentSum_sigma]
  exact DFunLike.congr_fun h x

/-- A band generator has exponent sum `1`. -/
theorem toAdd_exponentSum_bandGenerator (a : BandLetter n) :
    Multiplicative.toAdd (exponentSum n (bandGenerator a)) = 1 := by
  rw [← exponentSum_artinEquiv, artinEquiv_bandGenerator]
  exact Braid.DualGarside.toAdd_exponentSum_band a.2

/-- The exponent sum of the braid of a list of band letters is the length of the list. -/
theorem toAdd_exponentSum_prod_map_bandGenerator (w : List (BandLetter n)) :
    Multiplicative.toAdd (exponentSum n (w.map bandGenerator).prod) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, ih, toAdd_exponentSum_bandGenerator,
      List.length_cons]
    push_cast
    ring

/-- A product of band generators has a nonnegative exponent sum. -/
theorem toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator {x : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))) :
    0 ≤ Multiplicative.toAdd (exponentSum n x) := by
  obtain ⟨w, rfl⟩ := mem_closure_range_bandGenerator_iff_exists_list.1 hx
  rw [toAdd_exponentSum_prod_map_bandGenerator]
  exact Int.natCast_nonneg _

/-- A product of band generators of exponent sum `0` is trivial. -/
theorem eq_one_of_mem_closure_range_bandGenerator_of_exponentSum {x : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n))))
    (h0 : Multiplicative.toAdd (exponentSum n x) = 0) : x = 1 := by
  obtain ⟨w, rfl⟩ := mem_closure_range_bandGenerator_iff_exists_list.1 hx
  rw [toAdd_exponentSum_prod_map_bandGenerator] at h0
  have hw : w = [] := List.length_eq_zero_iff.1 (by exact_mod_cast h0)
  subst hw
  rfl

/-- A product of band generators of exponent sum `1` is a band generator. -/
theorem exists_eq_bandGenerator_of_exponentSum {x : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n))))
    (h1 : Multiplicative.toAdd (exponentSum n x) = 1) : ∃ a, x = bandGenerator a := by
  obtain ⟨w, rfl⟩ := mem_closure_range_bandGenerator_iff_exists_list.1 hx
  rw [toAdd_exponentSum_prod_map_bandGenerator] at h1
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (by exact_mod_cast h1 : w.length = 1)
  exact ⟨a, by simp⟩

/-- Only the trivial braid is a product of band generators together with its inverse. -/
theorem eq_one_of_mem_closure_range_bandGenerator_of_inv_mem {x : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n))))
    (hx' : x⁻¹ ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))) : x = 1 := by
  apply eq_one_of_mem_closure_range_bandGenerator_of_exponentSum hx
  have h1 := toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator hx
  have h2 := toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator hx'
  rw [map_inv, toAdd_inv] at h2
  omega

/-- The inverse of a band generator is not a product of band generators. -/
theorem bandGenerator_inv_notMem_closure_range_bandGenerator (a : BandLetter n) :
    (bandGenerator a)⁻¹ ∉ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  intro h
  have h2 := toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator h
  rw [map_inv, toAdd_inv, toAdd_exponentSum_bandGenerator] at h2
  omega

/-- The inverse of an Artin generator is not a product of band generators. -/
theorem sigma_inv_notMem_closure_range_bandGenerator (i : Fin (n - 1)) :
    (sigma i)⁻¹ ∉ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  rw [← bandGenerator_adjacentLetter]
  exact bandGenerator_inv_notMem_closure_range_bandGenerator _

/-- Every product of Artin generators is a product of band generators. -/
theorem closure_range_sigma_le_closure_range_bandGenerator (n : ℕ) :
    Submonoid.closure (Set.range (sigma (n := n))) ≤
      Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  rw [Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  exact Submonoid.subset_closure ⟨adjacentLetter i, bandGenerator_adjacentLetter i⟩

/-- On three strands the band generator of the strands `2` and `0` is not a product of Artin
generators. -/
theorem bandGenerator_two_zero_notMem_closure_range_sigma :
    bandGenerator (⟨((2 : Fin 3), 0), by decide⟩ : BandLetter 3) ∉
      Submonoid.closure (Set.range (sigma (n := 3))) := by
  rw [← artinEquiv_mem_positiveSubmonoid_iff, artinEquiv_bandGenerator]
  exact Braid.band_two_zero_notMem_positiveSubmonoid

/-! ### The element `δ` -/

/-- The exponent sum of `δ` is `n - 1`. -/
theorem toAdd_exponentSum_dualGarside (n : ℕ) :
    Multiplicative.toAdd (exponentSum n (dualGarside n)) = ((n - 1 : ℕ) : ℤ) := by
  rw [← exponentSum_artinEquiv, artinEquiv_dualGarside]
  exact Braid.DualGarside.toAdd_exponentSum_dualGarside n

/-- The element `δ` is a product of band generators. -/
theorem dualGarside_mem_closure_range_bandGenerator (n : ℕ) :
    dualGarside n ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  rw [← artinEquiv_mem_bandSubmonoid_iff, artinEquiv_dualGarside]
  exact Braid.dualGarside_mem_bandSubmonoid n

/-- Conjugation by `δ` preserves the products of band generators. -/
theorem dualGarside_conj_mem_closure_range_bandGenerator {x : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))) :
    dualGarside n * x * (dualGarside n)⁻¹ ∈
      Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  rw [← artinEquiv_mem_bandSubmonoid_iff] at hx ⊢
  rw [map_mul, map_mul, map_inv, artinEquiv_dualGarside]
  exact Braid.DualGarside.dualGarside_conj_mem hx

/-- Conjugation by the inverse of `δ` preserves the products of band generators. -/
theorem dualGarside_inv_conj_mem_closure_range_bandGenerator {x : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))) :
    (dualGarside n)⁻¹ * x * dualGarside n ∈
      Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  rw [← artinEquiv_mem_bandSubmonoid_iff] at hx ⊢
  rw [map_mul, map_mul, map_inv, artinEquiv_dualGarside]
  exact Braid.DualGarside.dualGarside_inv_conj_mem hx

/-! ### The two-sided order and the divisors of `δ` -/

/-- For the two-sided order of a submonoid, the elements above `1` are those of the
submonoid. -/
theorem _root_.Submonoid.garsideLE_one_iff {G : Type*} [Group G] (P : Submonoid G) {W : G} :
    P.GarsideLE 1 W ↔ W ∈ P := by
  constructor
  · rintro ⟨p₁, h₁, p₂, h₂, rfl⟩
    rw [mul_one]
    exact P.mul_mem h₁ h₂
  · exact fun hW => ⟨W, hW, 1, P.one_mem, by rw [mul_one, mul_one]⟩

/-- For the two-sided order of the products of band generators, a braid is below `δ` exactly
when it divides `δ` on the left. -/
theorem garsideLE_dualGarside_iff {A : BraidGroup n} :
    (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n) ↔
      A⁻¹ * dualGarside n ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  constructor
  · rintro ⟨p₁, h₁, p₂, h₂, e⟩
    have e' : A⁻¹ * dualGarside n = p₂ * ((dualGarside n)⁻¹ * p₁ * dualGarside n) := by
      have hA : A = p₁⁻¹ * dualGarside n * p₂⁻¹ := by rw [e]; group
      rw [hA]
      group
    rw [e']
    exact Submonoid.mul_mem _ h₂ (dualGarside_inv_conj_mem_closure_range_bandGenerator h₁)
  · intro h
    exact ⟨1, Submonoid.one_mem _, _, h, by group⟩

/-- The braids between `1` and `δ` for the two-sided order are the products of
band generators that divide `δ` on the left with a quotient of the same kind. -/
theorem mem_canonicalSet_iff {A : BraidGroup n} :
    A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} ↔
      A ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) ∧
        A⁻¹ * dualGarside n ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  show _ ∧ _ ↔ _
  rw [Submonoid.garsideLE_one_iff, garsideLE_dualGarside_iff]

/-- The braids between `1` and `δ` correspond to the simple elements of the Garside
structure of the band generators on `Braid.BraidGroup`. -/
theorem mem_canonicalSet_iff_artinEquiv {A : BraidGroup n} :
    A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} ↔
      artinEquiv n A ∈ Garside.simples (Braid.bandGenerators n) (Braid.dualGarside n) := by
  rw [mem_canonicalSet_iff]
  show _ ↔ artinEquiv n A ∈ Braid.bandSubmonoid n ∧
    (artinEquiv n A)⁻¹ * Braid.dualGarside n ∈ Braid.bandSubmonoid n
  rw [artinEquiv_mem_bandSubmonoid_iff, ← artinEquiv_dualGarside, ← map_inv, ← map_mul,
    artinEquiv_mem_bandSubmonoid_iff]

/-! ### Lengths -/

/-- The least length of a list of band letters for the braid of a list is the length of that
list: all lists of band letters for one braid have the same length. -/
theorem sInf_length_prod_map_bandGenerator (w : List (BandLetter n)) :
    sInf {k | ∃ w' : List (BandLetter n), w'.length = k ∧
      (w'.map bandGenerator).prod = (w.map bandGenerator).prod} = w.length := by
  have hset : {k | ∃ w' : List (BandLetter n), w'.length = k ∧
      (w'.map bandGenerator).prod = (w.map bandGenerator).prod} = {w.length} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w', rfl, e⟩
      have h := congrArg (fun x => Multiplicative.toAdd (exponentSum n x)) e
      simp only [toAdd_exponentSum_prod_map_bandGenerator] at h
      exact_mod_cast h
    · rintro rfl
      exact ⟨w, rfl, rfl⟩
  rw [hset, csInf_singleton]

/-- The least length of a list of band letters for a product of band generators is its
exponent sum. -/
theorem natCast_sInf_length_eq_exponentSum {x : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))) :
    ((sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
      (w.map bandGenerator).prod = x} : ℕ) : ℤ) = Multiplicative.toAdd (exponentSum n x) := by
  obtain ⟨w, rfl⟩ := mem_closure_range_bandGenerator_iff_exists_list.1 hx
  rw [sInf_length_prod_map_bandGenerator, toAdd_exponentSum_prod_map_bandGenerator]

/-- The least length of a list of band letters for the trivial braid is `0`. -/
theorem sInf_length_one (n : ℕ) :
    sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
      (w.map bandGenerator).prod = (1 : BraidGroup n)} = 0 :=
  sInf_length_prod_map_bandGenerator ([] : List (BandLetter n))

/-- The least length of a list of band letters for a band generator is `1`. -/
theorem sInf_length_bandGenerator (a : BandLetter n) :
    sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
      (w.map bandGenerator).prod = bandGenerator a} = 1 := by
  have h := sInf_length_prod_map_bandGenerator [a]
  rw [List.map_singleton, List.prod_singleton] at h
  exact h

/-- The least length of a list of band letters for `δ` is `n - 1`. -/
theorem sInf_length_dualGarside (n : ℕ) :
    sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
      (w.map bandGenerator).prod = dualGarside n} = n - 1 := by
  have h := natCast_sInf_length_eq_exponentSum (dualGarside_mem_closure_range_bandGenerator n)
  rw [toAdd_exponentSum_dualGarside] at h
  exact_mod_cast h

/-- The least length of a list of band letters is additive on products of band generators. -/
theorem sInf_length_mul {x y : BraidGroup n}
    (hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n))))
    (hy : y ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))) :
    sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = x * y} =
      sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = x} +
        sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = y} := by
  have h := natCast_sInf_length_eq_exponentSum (Submonoid.mul_mem _ hx hy)
  rw [map_mul, toAdd_mul, ← natCast_sInf_length_eq_exponentSum hx,
    ← natCast_sInf_length_eq_exponentSum hy] at h
  exact_mod_cast h

/-- A braid that is not a product of band generators has no list of band letters, and the
least length is the default `0`. -/
theorem sInf_length_eq_zero_of_notMem {x : BraidGroup n}
    (hx : x ∉ Submonoid.closure (Set.range (bandGenerator (n := n)))) :
    sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = x} = 0 := by
  have hset : {k | ∃ w : List (BandLetter n), w.length = k ∧
      (w.map bandGenerator).prod = x} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨w, _, e⟩
    exact hx (mem_closure_range_bandGenerator_iff_exists_list.2 ⟨w, e⟩)
  rw [hset, Nat.sInf_empty]

/-- The least length of a list of band letters for a braid is the length of its image in
`Braid.BraidGroup` as a word in the band generators there. -/
theorem sInf_length_eq_positiveLength_artinEquiv (x : BraidGroup n) :
    sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = x} =
      Garside.positiveLength (Braid.bandGenerators n) (artinEquiv n x) := by
  by_cases hx : x ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))
  · have h1 := natCast_sInf_length_eq_exponentSum hx
    have h2 := Braid.dual_natCast_positiveLength_of_mem (artinEquiv_mem_bandSubmonoid_iff.2 hx)
    rw [exponentSum_artinEquiv] at h2
    exact_mod_cast h1.trans h2.symm
  · rw [sInf_length_eq_zero_of_notMem hx]
    have hx' : artinEquiv n x ∉ Submonoid.closure (Braid.bandGenerators n) :=
      fun h => hx (artinEquiv_mem_bandSubmonoid_iff.1 h)
    exact (Garside.Graded.sInf_length_eq_zero hx').symm

/-! ### Heads -/

/-- The length of a divisor of `δ` is at most `n - 1`. -/
theorem sInf_length_le_of_mem_canonicalSet {A : BraidGroup n}
    (hA : A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)}) :
    sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = A} ≤
      n - 1 := by
  obtain ⟨h1, h2⟩ := mem_canonicalSet_iff.1 hA
  have e1 := natCast_sInf_length_eq_exponentSum h1
  have e2 := toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator h2
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_exponentSum_dualGarside] at e2
  omega

/-- A divisor of `δ` of length `n - 1` is `δ`. -/
theorem eq_dualGarside_of_mem_canonicalSet_of_le {A : BraidGroup n}
    (hA : A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)})
    (hle : n - 1 ≤ sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
      (w.map bandGenerator).prod = A}) : A = dualGarside n := by
  obtain ⟨h1, h2⟩ := mem_canonicalSet_iff.1 hA
  have e1 := natCast_sInf_length_eq_exponentSum h1
  have e2 := toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator h2
  have h0 : A⁻¹ * dualGarside n = 1 := by
    apply eq_one_of_mem_closure_range_bandGenerator_of_exponentSum h2
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_exponentSum_dualGarside] at e2 ⊢
    omega
  exact inv_mul_eq_one.1 h0

/-- A factorisation `A * Q` with `A` a divisor of `δ` and `Q` a product of band generators is
left-weighted in the sense of Birman, Ko and Lee, the first factor being as long as possible,
exactly when `A` corresponds to the head of the product in the Garside structure of the band
generators on `Braid.BraidGroup`. -/
theorem leftWeighted_iff_isHead_artinEquiv (hn : 2 ≤ n) {A Q : BraidGroup n} :
    (A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} ∧
      Q ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) ∧
      ∀ A' Q', A' ∈ {A : BraidGroup n |
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
            (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A
              (dualGarside n)} →
        Q' ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) →
        A' * Q' = A * Q →
        sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = A'} ≤
          sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
            (w.map bandGenerator).prod = A}) ↔
      Q ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) ∧
        Garside.IsHead (Braid.bandSubmonoid n) (Braid.dualGarside n) (artinEquiv n (A * Q))
          (artinEquiv n A) := by
  have hg := (Braid.dualSummitHyp n hn).isGarside
  have key : ∀ {X Y : BraidGroup n}, X ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) →
      Y ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) →
      (sInf {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = X} ≤
          sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
            (w.map bandGenerator).prod = Y} ↔
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (artinEquiv n X)) ≤
          Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (artinEquiv n Y))) := by
    intro X Y hX hY
    rw [exponentSum_artinEquiv, exponentSum_artinEquiv, ← natCast_sInf_length_eq_exponentSum hX,
      ← natCast_sInf_length_eq_exponentSum hY, Nat.cast_le]
  constructor
  · rintro ⟨hA, hQ, hmax⟩
    refine ⟨hQ, ?_⟩
    have hA' := mem_canonicalSet_iff_artinEquiv.1 hA
    have hAP := (mem_canonicalSet_iff.1 hA).1
    have hx : artinEquiv n (A * Q) ∈ Submonoid.closure (Braid.bandGenerators n) :=
      artinEquiv_mem_bandSubmonoid_iff.2 (Submonoid.mul_mem _ hAP hQ)
    have hax : Garside.Prefix (Submonoid.closure (Braid.bandGenerators n)) (artinEquiv n A)
        (artinEquiv n (A * Q)) := by
      show (artinEquiv n A)⁻¹ * artinEquiv n (A * Q) ∈ Braid.bandSubmonoid n
      rw [map_mul, inv_mul_cancel_left]
      exact artinEquiv_mem_bandSubmonoid_iff.2 hQ
    refine (hg.isHead_iff_forall_len_le hx hA' hax).2 fun s hs hsx => ?_
    have hs' : (artinEquiv n).symm s ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A
            (dualGarside n)} := by
      rw [mem_canonicalSet_iff_artinEquiv, MulEquiv.apply_symm_apply]
      exact hs
    have hQ' : ((artinEquiv n).symm s)⁻¹ * (A * Q) ∈
        Submonoid.closure (Set.range (bandGenerator (n := n))) := by
      rw [← artinEquiv_mem_bandSubmonoid_iff, map_mul, map_inv, MulEquiv.apply_symm_apply]
      exact hsx
    have h := hmax _ _ hs' hQ' (mul_inv_cancel_left _ _)
    have h' := (key (mem_canonicalSet_iff.1 hs').1 hAP).1 h
    rwa [MulEquiv.apply_symm_apply] at h'
  · rintro ⟨hQ, hh⟩
    have hA : A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} :=
      mem_canonicalSet_iff_artinEquiv.2 hh.1
    refine ⟨hA, hQ, fun A' Q' hA' hQ' e => ?_⟩
    refine (key (mem_canonicalSet_iff.1 hA').1
      (mem_canonicalSet_iff.1 hA).1).2 ?_
    apply hg.len_le_of_prefix
    apply hh.2.2 _ (mem_canonicalSet_iff_artinEquiv.1 hA')
    show (artinEquiv n A')⁻¹ * artinEquiv n (A * Q) ∈ Braid.bandSubmonoid n
    rw [← e, map_mul, inv_mul_cancel_left]
    exact artinEquiv_mem_bandSubmonoid_iff.2 hQ'

/-- A divisor `A` of `δ` is the first factor of a left-weighted factorisation of `X` exactly when
it corresponds to the head of `X` in the Garside structure of the band generators on
`Braid.BraidGroup`. -/
theorem maximalHead_iff_isHead_artinEquiv (hn : 2 ≤ n) {X A : BraidGroup n} :
    (∃ Q, A * Q = X ∧
      (A ∈ {A : BraidGroup n |
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
            (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A
              (dualGarside n)} ∧
        Q ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) ∧
        ∀ A' Q', A' ∈ {A : BraidGroup n |
            (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
              (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A
                (dualGarside n)} →
          Q' ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) →
          A' * Q' = A * Q →
          sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
              (w.map bandGenerator).prod = A'} ≤
            sInf {k | ∃ w : List (BandLetter n), w.length = k ∧
              (w.map bandGenerator).prod = A})) ↔
      Garside.IsHead (Braid.bandSubmonoid n) (Braid.dualGarside n) (artinEquiv n X)
        (artinEquiv n A) := by
  constructor
  · rintro ⟨Q, rfl, h⟩
    exact ((leftWeighted_iff_isHead_artinEquiv hn).1 h).2
  · intro hh
    have hQ : A⁻¹ * X ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
      rw [← artinEquiv_mem_bandSubmonoid_iff, map_mul, map_inv]
      exact hh.2.1
    refine ⟨A⁻¹ * X, mul_inv_cancel_left _ _, (leftWeighted_iff_isHead_artinEquiv hn).2 ⟨hQ, ?_⟩⟩
    rwa [mul_inv_cancel_left]

/-- The head of the image of a braid in `Braid.BraidGroup`, read back in `BraidGroup n`: a
divisor `A` of `δ` that divides `X` on the left and is divided on the left by every divisor of
`δ` that divides `X` on the left. -/
theorem isHead_artinEquiv_iff {X A : BraidGroup n} :
    Garside.IsHead (Braid.bandSubmonoid n) (Braid.dualGarside n) (artinEquiv n X)
        (artinEquiv n A) ↔
      A ∈ {A : BraidGroup n |
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
            (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} ∧
        A⁻¹ * X ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) ∧
        ∀ A' ∈ {A : BraidGroup n |
            (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
              (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)},
          A'⁻¹ * X ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) →
          A'⁻¹ * A ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  have pre : ∀ Y Z : BraidGroup n,
      Garside.Prefix (Braid.bandSubmonoid n) (artinEquiv n Y) (artinEquiv n Z) ↔
        Y⁻¹ * Z ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
    intro Y Z
    show (artinEquiv n Y)⁻¹ * artinEquiv n Z ∈ Braid.bandSubmonoid n ↔ _
    rw [← map_inv, ← map_mul, artinEquiv_mem_bandSubmonoid_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mem_canonicalSet_iff_artinEquiv.2 h1, (pre A X).1 h2,
      fun A' hA' hA'X => (pre A' A).1 (h3 _ (mem_canonicalSet_iff_artinEquiv.1 hA')
        ((pre A' X).2 hA'X))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mem_canonicalSet_iff_artinEquiv.1 h1, (pre A X).2 h2, fun s hs hsX => ?_⟩
    have hs' : (artinEquiv n).symm s ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A
            (dualGarside n)} := by
      rw [mem_canonicalSet_iff_artinEquiv, MulEquiv.apply_symm_apply]
      exact hs
    have h := h3 _ hs' ((pre _ X).1 (by rwa [MulEquiv.apply_symm_apply]))
    have h' := (pre _ A).2 h
    rwa [MulEquiv.apply_symm_apply] at h'

/-- Every product of band generators has exactly one head for the Garside structure of the
band generators, read in `BraidGroup n` through the isomorphism to `Braid.BraidGroup`. -/
theorem existsUnique_isHead_artinEquiv (hn : 2 ≤ n) {X : BraidGroup n}
    (hX : X ∈ Submonoid.closure (Set.range (bandGenerator (n := n)))) :
    ∃! A : BraidGroup n, Garside.IsHead (Braid.bandSubmonoid n) (Braid.dualGarside n)
      (artinEquiv n X) (artinEquiv n A) := by
  have hg := (Braid.dualSummitHyp n hn).isGarside
  obtain ⟨a, ha⟩ := hg.exists_isHead (artinEquiv_mem_bandSubmonoid_iff.2 hX)
  refine ⟨(artinEquiv n).symm a, ?_, fun B hB => ?_⟩
  · show Garside.IsHead _ _ _ (artinEquiv n ((artinEquiv n).symm a))
    rw [MulEquiv.apply_symm_apply]
    exact ha
  · have e := hg.isHead_unique hB ha
    rw [← e, MulEquiv.symm_apply_apply]

/-! ### Divisors of `δ` of small length and colength -/

/-- The trivial braid lies between `1` and `δ`. -/
theorem one_mem_canonicalSet (n : ℕ) :
    (1 : BraidGroup n) ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} :=
  mem_canonicalSet_iff.2 ⟨Submonoid.one_mem _, by
    rw [inv_one, one_mul]; exact dualGarside_mem_closure_range_bandGenerator n⟩

/-- The element `δ` lies between `1` and `δ`. -/
theorem dualGarside_mem_canonicalSet (n : ℕ) :
    dualGarside n ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} :=
  mem_canonicalSet_iff.2 ⟨dualGarside_mem_closure_range_bandGenerator n, by
    rw [inv_mul_cancel]; exact Submonoid.one_mem _⟩

/-- Every band generator lies between `1` and `δ`. -/
theorem bandGenerator_mem_canonicalSet (a : BandLetter n) :
    bandGenerator a ∈ {A : BraidGroup n |
      (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} := by
  obtain ⟨Q, hQ, e⟩ := exists_bandGenerator_mul_eq_dualGarside a
  refine mem_canonicalSet_iff.2 ⟨Submonoid.subset_closure ⟨a, rfl⟩, ?_⟩
  rw [← e, inv_mul_cancel_left]
  exact hQ

/-- The quotient of `δ` by a band generator on the right lies between `1` and `δ`. -/
theorem dualGarside_mul_bandGenerator_inv_mem_canonicalSet (a : BandLetter n) :
    dualGarside n * (bandGenerator a)⁻¹ ∈ {A : BraidGroup n |
      (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} := by
  have hc := dualGarside_conj_mem_closure_range_bandGenerator
    (Submonoid.subset_closure ⟨a, rfl⟩ :
      bandGenerator a ∈ Submonoid.closure (Set.range (bandGenerator (n := n))))
  have he : Multiplicative.toAdd (exponentSum n
      (dualGarside n * bandGenerator a * (dualGarside n)⁻¹)) = 1 := by
    have e1 : exponentSum n (dualGarside n * bandGenerator a * (dualGarside n)⁻¹) =
        exponentSum n (bandGenerator a) := by
      rw [map_mul, map_mul, map_inv, mul_comm (exponentSum n (dualGarside n)), mul_assoc,
        mul_inv_cancel, mul_one]
    rw [e1, toAdd_exponentSum_bandGenerator]
  obtain ⟨b, hb⟩ := exists_eq_bandGenerator_of_exponentSum hc he
  obtain ⟨Q, hQ, e⟩ := exists_bandGenerator_mul_eq_dualGarside b
  have e' : dualGarside n * (bandGenerator a)⁻¹ = Q := by
    have h1 : dualGarside n * (bandGenerator a)⁻¹ = (bandGenerator b)⁻¹ * dualGarside n := by
      rw [← hb]; group
    rw [h1, ← e, inv_mul_cancel_left]
  refine mem_canonicalSet_iff.2 ⟨by rw [e']; exact hQ, ?_⟩
  have h2 : (dualGarside n * (bandGenerator a)⁻¹)⁻¹ * dualGarside n = bandGenerator a := by group
  rw [h2]
  exact Submonoid.subset_closure ⟨a, rfl⟩

/-- A braid between `1` and `δ` of exponent sum `0` is trivial. -/
theorem eq_one_of_mem_canonicalSet_of_exponentSum {A : BraidGroup n}
    (hA : A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)})
    (h : Multiplicative.toAdd (exponentSum n A) = 0) : A = 1 :=
  eq_one_of_mem_closure_range_bandGenerator_of_exponentSum
    (mem_canonicalSet_iff.1 hA).1 h

/-- A braid between `1` and `δ` of exponent sum `n - 1` is `δ`. -/
theorem eq_dualGarside_of_mem_canonicalSet_of_exponentSum {A : BraidGroup n}
    (hA : A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)})
    (h : Multiplicative.toAdd (exponentSum n A) = ((n - 1 : ℕ) : ℤ)) : A = dualGarside n := by
  have h0 : A⁻¹ * dualGarside n = 1 := by
    apply eq_one_of_mem_closure_range_bandGenerator_of_exponentSum
      (mem_canonicalSet_iff.1 hA).2
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_exponentSum_dualGarside, h]
    ring
  exact inv_mul_eq_one.1 h0

/-- A braid between `1` and `δ` of exponent sum `n - 2` is the quotient of `δ` by a band
generator on the right. -/
theorem exists_eq_dualGarside_mul_inv_of_mem_canonicalSet {A : BraidGroup n}
    (hA : A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)})
    (h : Multiplicative.toAdd (exponentSum n A) + 1 = ((n - 1 : ℕ) : ℤ)) :
    ∃ a, A = dualGarside n * (bandGenerator a)⁻¹ := by
  have h1 : Multiplicative.toAdd (exponentSum n (A⁻¹ * dualGarside n)) = 1 := by
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_exponentSum_dualGarside, ← h]
    ring
  obtain ⟨a, ha⟩ := exists_eq_bandGenerator_of_exponentSum
    (mem_canonicalSet_iff.1 hA).2 h1
  exact ⟨a, by rw [← ha]; group⟩

/-- The exponent sum of a braid between `1` and `δ` lies between `0` and `n - 1`. -/
theorem toAdd_exponentSum_mem_Icc_of_mem_canonicalSet {A : BraidGroup n}
    (hA : A ∈ {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)}) :
    0 ≤ Multiplicative.toAdd (exponentSum n A) ∧
      Multiplicative.toAdd (exponentSum n A) ≤ ((n - 1 : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := mem_canonicalSet_iff.1 hA
  have e1 := toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator h1
  have e2 := toAdd_exponentSum_nonneg_of_mem_closure_range_bandGenerator h2
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_exponentSum_dualGarside] at e2
  exact ⟨e1, by omega⟩

/-- The set of braids between `1` and `δ` is the image of the set of simple elements of the
Garside structure of the band generators on `Braid.BraidGroup`. -/
theorem canonicalSet_eq_image (n : ℕ) :
    {A : BraidGroup n |
        (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE A (dualGarside n)} =
      (artinEquiv n).symm '' Garside.simples (Braid.bandGenerators n) (Braid.dualGarside n) := by
  ext A
  rw [mem_canonicalSet_iff_artinEquiv]
  constructor
  · exact fun h => ⟨_, h, MulEquiv.symm_apply_apply _ _⟩
  · rintro ⟨s, hs, rfl⟩
    rwa [MulEquiv.apply_symm_apply]

/-! ### Three strands -/

/-- On three strands `δ = σ₁ σ₀`. -/
theorem dualGarside_three : dualGarside 3 = (sigma 1 * sigma 0 : BraidGroup 3) := by
  rw [dualGarside_eq_prod_sigma, show List.finRange (3 - 1) = [0, 1] from rfl]
  simp

/-- On three strands the braids between `1` and `δ` are the trivial braid, the three band
generators and `δ`. -/
theorem canonicalSet_three :
    {A : BraidGroup 3 |
        (Submonoid.closure (Set.range (bandGenerator (n := 3)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := 3)))).GarsideLE A (dualGarside 3)} =
      {1, sigma 0, sigma 1, bandGenerator (⟨((2 : Fin 3), 0), by decide⟩ : BandLetter 3),
        dualGarside 3} := by
  have e1 : (artinEquiv 3).symm (Braid.band (2 : Fin 3) 0) =
      bandGenerator (⟨((2 : Fin 3), 0), by decide⟩ : BandLetter 3) := by
    rw [MulEquiv.symm_apply_eq, artinEquiv_bandGenerator]
  have e2 : (artinEquiv 3).symm (Braid.dualGarside 3) = dualGarside 3 := by
    rw [MulEquiv.symm_apply_eq, artinEquiv_dualGarside]
  rw [canonicalSet_eq_image, Braid.dual_simples_three]
  simp only [Set.image_insert_eq, Set.image_singleton, map_one, artinEquiv_symm_σ, e1, e2]

/-- On three strands there are five braids between `1` and `δ`. -/
theorem ncard_canonicalSet_three :
    {A : BraidGroup 3 |
        (Submonoid.closure (Set.range (bandGenerator (n := 3)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := 3)))).GarsideLE A
            (dualGarside 3)}.ncard = 5 := by
  rw [canonicalSet_eq_image,
    Set.ncard_image_of_injective _ (artinEquiv 3).symm.injective, Braid.dual_ncard_simples_three]

/-- On three strands the head of `σ₀ σ₁`, for the Garside structure of the band generators, is
`σ₀`. -/
theorem isHead_artinEquiv_sigma_zero_mul_sigma_one :
    Garside.IsHead (Braid.bandSubmonoid 3) (Braid.dualGarside 3)
      (artinEquiv 3 (sigma 0 * sigma 1)) (artinEquiv 3 (sigma 0)) := by
  rw [map_mul, artinEquiv_sigma, artinEquiv_sigma]
  exact ((Braid.dualSummitHyp 3 (by norm_num)).isLeftWeighted_iff
    (Braid.dual_σ_mem_simples (n := 3) 0) (Braid.dual_σ_mem_simples (n := 3) 1)).1
    Braid.dual_isLeftWeighted_σ_zero_σ_one

/-- On three strands `σ₀ σ₁` does not lie between `1` and `δ`. -/
theorem sigma_zero_mul_sigma_one_notMem_canonicalSet :
    (sigma 0 * sigma 1 : BraidGroup 3) ∉ {A : BraidGroup 3 |
      (Submonoid.closure (Set.range (bandGenerator (n := 3)))).GarsideLE 1 A ∧
        (Submonoid.closure (Set.range (bandGenerator (n := 3)))).GarsideLE A (dualGarside 3)} := by
  intro h
  have e := eq_dualGarside_of_mem_canonicalSet_of_exponentSum h (by
    rw [map_mul, toAdd_mul, exponentSum_sigma, exponentSum_sigma]
    rfl)
  rw [dualGarside_three] at e
  exact sigma_zero_mul_sigma_one_ne e

/-! ### Four strands -/

/-- On four strands `δ = a₃₂ a₂₁ a₁₀`, strands numbered from `0`. -/
theorem dualGarside_four :
    dualGarside 4 = bandGenerator (⟨((3 : Fin 4), 2), by decide⟩ : BandLetter 4) *
      bandGenerator (⟨((2 : Fin 4), 1), by decide⟩ : BandLetter 4) *
      bandGenerator (⟨((1 : Fin 4), 0), by decide⟩ : BandLetter 4) := by
  rw [dualGarside, show List.finRange (4 - 1) = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

/-- On four strands `δ = (a₃₀ a₂₁) a₃₁`: the product of the two parallel band generators
`a₃₀` and `a₂₁` divides `δ` on the left. -/
theorem bandGenerator_mul_bandGenerator_mul_eq_dualGarside_four :
    bandGenerator (⟨((3 : Fin 4), 0), by decide⟩ : BandLetter 4) *
        bandGenerator (⟨((2 : Fin 4), 1), by decide⟩ : BandLetter 4) *
        bandGenerator (⟨((3 : Fin 4), 1), by decide⟩ : BandLetter 4) = dualGarside 4 := by
  have h1 := bandGenerator_mul_bandGenerator (n := 4) (t := 2) (s := 1) (r := 0)
    (by decide) (by decide)
  have h2 := bandGenerator_mul_bandGenerator (n := 4) (t := 3) (s := 2) (r := 0)
    (by decide) (by decide)
  have h3 := bandGenerator_mul_bandGenerator (n := 4) (t := 3) (s := 2) (r := 1)
    (by decide) (by decide)
  have h4 := bandGenerator_mul_bandGenerator' (n := 4) (t := 3) (s := 2) (r := 1)
    (by decide) (by decide)
  rw [dualGarside_four, mul_assoc, ← h4, ← h3, ← mul_assoc, ← h2, mul_assoc, ← h1, ← mul_assoc]

/-- On four strands the product `a₃₀ a₂₁` lies between `1` and `δ`. -/
theorem bandGenerator_mul_bandGenerator_mem_canonicalSet_four :
    bandGenerator (⟨((3 : Fin 4), 0), by decide⟩ : BandLetter 4) *
        bandGenerator (⟨((2 : Fin 4), 1), by decide⟩ : BandLetter 4) ∈ {A : BraidGroup 4 |
      (Submonoid.closure (Set.range (bandGenerator (n := 4)))).GarsideLE 1 A ∧
        (Submonoid.closure (Set.range (bandGenerator (n := 4)))).GarsideLE A (dualGarside 4)} := by
  refine mem_canonicalSet_iff.2 ⟨Submonoid.mul_mem _
    (Submonoid.subset_closure ⟨_, rfl⟩) (Submonoid.subset_closure ⟨_, rfl⟩), ?_⟩
  rw [← bandGenerator_mul_bandGenerator_mul_eq_dualGarside_four, inv_mul_cancel_left]
  exact Submonoid.subset_closure ⟨_, rfl⟩

/-- On four strands the braids between `1` and `δ` are the trivial braid, the six band
generators, the six quotients of `δ` by a band generator, and `δ`. -/
theorem canonicalSet_four :
    {A : BraidGroup 4 |
        (Submonoid.closure (Set.range (bandGenerator (n := 4)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := 4)))).GarsideLE A (dualGarside 4)} =
      {1} ∪ Set.range (bandGenerator (n := 4)) ∪
        Set.range (fun a : BandLetter 4 => dualGarside 4 * (bandGenerator a)⁻¹) ∪
        {dualGarside 4} := by
  ext A
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro hA
    obtain ⟨h0, h3⟩ := toAdd_exponentSum_mem_Icc_of_mem_canonicalSet hA
    have hcases : Multiplicative.toAdd (exponentSum 4 A) = 0 ∨
        Multiplicative.toAdd (exponentSum 4 A) = 1 ∨
        Multiplicative.toAdd (exponentSum 4 A) + 1 = ((4 - 1 : ℕ) : ℤ) ∨
        Multiplicative.toAdd (exponentSum 4 A) = ((4 - 1 : ℕ) : ℤ) := by
      have : ((4 - 1 : ℕ) : ℤ) = 3 := rfl
      omega
    rcases hcases with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (eq_one_of_mem_canonicalSet_of_exponentSum hA h)))
    · obtain ⟨a, ha⟩ := exists_eq_bandGenerator_of_exponentSum
        (mem_canonicalSet_iff.1 hA).1 h
      exact Or.inl (Or.inl (Or.inr ⟨a, ha.symm⟩))
    · obtain ⟨a, ha⟩ := exists_eq_dualGarside_mul_inv_of_mem_canonicalSet hA h
      exact Or.inl (Or.inr ⟨a, ha.symm⟩)
    · exact Or.inr (eq_dualGarside_of_mem_canonicalSet_of_exponentSum hA h)
  · rintro (((rfl | ⟨a, rfl⟩) | ⟨a, rfl⟩) | rfl)
    · exact one_mem_canonicalSet 4
    · exact bandGenerator_mem_canonicalSet a
    · exact dualGarside_mul_bandGenerator_inv_mem_canonicalSet a
    · exact dualGarside_mem_canonicalSet 4

/-- On four strands there are fourteen braids between `1` and `δ`. -/
theorem ncard_canonicalSet_four :
    {A : BraidGroup 4 |
        (Submonoid.closure (Set.range (bandGenerator (n := 4)))).GarsideLE 1 A ∧
          (Submonoid.closure (Set.range (bandGenerator (n := 4)))).GarsideLE A
            (dualGarside 4)}.ncard = 14 := by
  have e3 : Multiplicative.toAdd (exponentSum 4 (dualGarside 4)) = 3 :=
    toAdd_exponentSum_dualGarside 4
  have eb : ∀ a : BandLetter 4, Multiplicative.toAdd (exponentSum 4 (bandGenerator a)) = 1 :=
    toAdd_exponentSum_bandGenerator
  have eq : ∀ a : BandLetter 4, Multiplicative.toAdd
      (exponentSum 4 (dualGarside 4 * (bandGenerator a)⁻¹)) = 2 := by
    intro a
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, e3, eb]
    rfl
  have e1 : Multiplicative.toAdd (exponentSum 4 (1 : BraidGroup 4)) = 0 := by
    rw [map_one]; rfl
  have hcard : Nat.card (BandLetter 4) = 6 := by
    rw [Nat.card_eq_fintype_card]
    exact Braid.card_bandIndex 4
  have inj2 : Function.Injective (fun a : BandLetter 4 => dualGarside 4 * (bandGenerator a)⁻¹) :=
    fun a b h => bandGenerator_injective (inv_injective (mul_left_cancel h))
  have d1 : Disjoint ({1} : Set (BraidGroup 4)) (Set.range (bandGenerator (n := 4))) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨a, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    have := eb a
    rw [hx, e1] at this
    omega
  have d2 : Disjoint (({1} : Set (BraidGroup 4)) ∪ Set.range (bandGenerator (n := 4)))
      (Set.range (fun a : BandLetter 4 => dualGarside 4 * (bandGenerator a)⁻¹)) := by
    rw [Set.disjoint_left]
    rintro x (hx | ⟨b, rfl⟩) ⟨a, ha⟩
    · rw [Set.mem_singleton_iff] at hx
      have := eq a
      rw [show dualGarside 4 * (bandGenerator a)⁻¹ = x from ha, hx, e1] at this
      omega
    · have := eq a
      rw [show dualGarside 4 * (bandGenerator a)⁻¹ = bandGenerator b from ha, eb] at this
      omega
  have d3 : Disjoint (({1} : Set (BraidGroup 4)) ∪ Set.range (bandGenerator (n := 4)) ∪
      Set.range (fun a : BandLetter 4 => dualGarside 4 * (bandGenerator a)⁻¹))
      ({dualGarside 4} : Set (BraidGroup 4)) := by
    rw [Set.disjoint_left]
    rintro x ((hx | ⟨b, rfl⟩) | ⟨b, rfl⟩) hx'
    · rw [Set.mem_singleton_iff] at hx hx'
      rw [hx'] at hx
      rw [hx, e1] at e3
      omega
    · rw [Set.mem_singleton_iff] at hx'
      have := eb b
      rw [hx', e3] at this
      omega
    · rw [Set.mem_singleton_iff] at hx'
      have := eq b
      rw [show dualGarside 4 * (bandGenerator b)⁻¹ = dualGarside 4 from hx', e3] at this
      omega
  rw [canonicalSet_four, Set.ncard_union_eq d3, Set.ncard_union_eq d2, Set.ncard_union_eq d1,
    Set.ncard_singleton, Set.ncard_singleton, Set.ncard_range_of_injective bandGenerator_injective,
    Set.ncard_range_of_injective inj2, hcard]

end BraidGroup
