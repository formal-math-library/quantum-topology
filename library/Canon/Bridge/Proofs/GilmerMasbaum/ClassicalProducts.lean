/-
Products of eyeglasses and at most one tripod.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.ClassicalGenerators
import Canon.Bridge.Proofs.GilmerMasbaum.LatticeProduct
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.Shuffle

/-!
# Products of classical values

At `A = -1` a word of crossings changes the value of a row by a sign and moves the labels with its
permutation.  The stacking product of two rows of petals is the row of their juxtaposition followed
by such a word that keeps petals, so the values multiply and the powers of `h` add.  With a product
the doubled pairs with at most one triangle are values held in `h` to half their degree.

## Main definitions

* `Canon.BHMVPlanar.pairDegree`: the occurrences of the petals in a list of pairs.

## Main results

* `Canon.BHMVPlanar.hasClassicalValue_of_mem_standardSpan`.
-/

noncomputable section

open CategoryTheory Finset
open scoped Manifold
open Canon.PlanarMatching (petalSize petalLabel fstVar sndVar)
open BracketMonomial (monomial ends IsStandard standardSpan)

namespace Canon

namespace TL

variable {κ : Type*} [CommRing κ] {δ : κ} {n g : ℕ}

/-- The crossings of a word at `A = -1` give a sign and move the labels with its permutation. -/
theorem rowValue_comp_crossingWord (hδ : δ = -2) {u : κˣ} (hu : (u : κ) = -1)
    (blk : Fin n → Fin g) (f : TLCat.of δ 0 ⟶ TLCat.of δ n) (w : List (Fin (n - 1))) :
    rowValue blk (f ≫ crossingWord u δ w) =
      (-1 : κ) ^ w.length • rowValue (blk ∘ wordPerm w) f := by
  induction w using List.reverseRecOn generalizing blk with
  | nil => simp
  | append_singleton w k ih =>
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by have := k.isLt; omega⟩
    have hu' : ((u⁻¹ : κˣ) : κ) = -1 := by
      rw [Units.inv_eq_of_mul_eq_one_right (a := -1) (by rw [hu]; ring)]
    rw [crossingWord_concat, ← Category.assoc, crossingAt,
      rowValue_comp_crossing hδ hu hu' blk k, ih, wordPerm_concat,
      show Equiv.swap (PlanarMatching.skipEquiv (n := N) k (.inl 0))
          (PlanarMatching.skipEquiv (n := N) k (.inl 1)) =
        Equiv.swap (⟨k, by omega⟩ : Fin (N + 2)) ⟨k + 1, by omega⟩ by
        congr 1,
      List.length_append, List.length_singleton, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]
    simp

variable {R S : Type*} [CommRing R] [CommRing S] {δ₀ : R} {δ₁ : S}

theorem mapHom_id (φ : R →+* S) (n : ℕ) :
    mapHom δ₁ φ (𝟙 (TLCat.of δ₀ n)) = 𝟙 (TLCat.of δ₁ n) := by
  rw [← diagram_id, ← diagram_id, mapHom_diagram]

theorem mapHom_crossingWord (φ : R →+* S) (hφ : φ δ₀ = δ₁) (u : Rˣ) (w : List (Fin (n - 1))) :
    mapHom δ₁ φ (crossingWord u δ₀ w) = crossingWord (Units.map (φ : R →* S) u) δ₁ w := by
  induction w using List.reverseRecOn with
  | nil => exact mapHom_id φ n
  | append_singleton w k ih =>
    rw [crossingWord_concat, crossingWord_concat, mapHom_comp φ hφ, ih, crossingAt, crossingAt,
      map_add, mapHom_smul, mapHom_smul, mapHom_id, mapHom_diagram]
    rfl

theorem rowValue_comp_eqToHom {m : ℕ} (h : n = m) (blk : Fin m → Fin g)
    (f : TLCat.of δ 0 ⟶ TLCat.of δ n) :
    rowValue blk (f ≫ eqToHom (congrArg (TLCat.of δ) h)) = rowValue (blk ∘ Fin.cast h) f := by
  subst h
  simp

theorem mapHom_comp_eqToHom (φ : R →+* S) {m : ℕ} (h : n = m)
    (f : TLCat.of δ₀ 0 ⟶ TLCat.of δ₀ n) :
    mapHom δ₁ φ (f ≫ eqToHom (congrArg (TLCat.of δ₀) h)) =
      mapHom δ₁ φ f ≫ eqToHom (congrArg (TLCat.of δ₁) h) := by
  subst h
  simp

end TL

namespace BHMVPlanar

variable {g p : ℕ} [Fact p.Prime] {A : ℂˣ} {O : Subring ℂ} {κ : Type*} [CommRing κ]
  {π : O →+* κ} {δ : O}

variable (hδ : (δ : ℂ) = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hπ : π δ = -2)
  {a a' : Fin g → ℕ} {k k' : ℕ}

include hδ hπ in
/-- Values multiply, up to a sign, and the powers of `h` add. -/
theorem HasClassicalValue.mul (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ O) (hAO : (A : ℂ) ∈ O)
    (hπA : π ⟨A, hAO⟩ = -1) {P P' : MvPolynomial (Fin g × Bool) κ}
    (h : HasClassicalValue A π δ a k P) (h' : HasClassicalValue A π δ a' k' P') :
    HasClassicalValue A π δ (a + a') (k + k') (P * P') := by
  obtain ⟨f, rfl, w, hw, e⟩ := h
  obtain ⟨f', rfl, w', hw', e'⟩ := h'
  obtain ⟨hsize, W, hW, hprod⟩ := exists_stateMul_petalVector (A := A) (δ := (δ : ℂ))
    (by rw [hδ]; ring) a a'
  let u : Oˣ := ⟨⟨A, hAO⟩, ⟨_, hA'⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  set F : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (a + a')) :=
    TL.tensorHom δ f f' ≫ eqToHom (congrArg (TLCat.of δ) hsize) ≫ TL.crossingWord u δ W with hF
  have hu : Units.map (O.subtype : O →* ℂ) u = A := Units.ext rfl
  have hval : TL.rowValue (petalLabel (a + a')) (TL.mapHom (π δ) π F) =
      (-1 : κ) ^ W.length • (TL.rowValue (petalLabel a) (TL.mapHom (π δ) π f) *
        TL.rowValue (petalLabel a') (TL.mapHom (π δ) π f')) := by
    rw [hF, ← Category.assoc, TL.mapHom_comp π rfl, TL.mapHom_crossingWord π rfl,
      TL.rowValue_comp_crossingWord hπ (u := Units.map (π : O →* κ) u) hπA,
      TL.mapHom_comp_eqToHom π hsize, TL.rowValue_comp_eqToHom hsize,
      show (petalLabel (a + a') ∘ TL.wordPerm W) ∘ Fin.cast hsize =
        Fin.append (petalLabel a) (petalLabel a') from funext hW]
    exact congrArg _ ((congrArg (TL.rowValue _) (TL.mapHom_tensorHom π f f')).trans
      (TL.rowValue_tensorHom _ _ _ _))
  have hvec : ∃ z ∈ vLattice O A g,
      (Submodule.mkQ _ (petalVector A (δ : ℂ) (a + a') (TL.mapHom (δ : ℂ) O.subtype F)) :
        bhmvStateSpace ℂ A [g]) = (1 - (A : ℂ) ^ 2) ^ (k + k') • z := by
    refine ⟨stateMul g ℂ A w w', stateMul_mem_vLattice O A hw hw', ?_⟩
    rw [hF, ← Category.assoc, TL.mapHom_comp (δ' := (δ : ℂ)) O.subtype rfl,
      TL.mapHom_crossingWord (δ₁ := (δ : ℂ)) O.subtype rfl, hu, TL.mapHom_comp_eqToHom O.subtype hsize]
    erw [TL.mapHom_tensorHom]
    rw [Category.assoc, ← hprod, e, e']
    simp only [map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, add_comm k k']
  have key := (show HasClassicalValue A π δ (a + a') (k + k') _ from ⟨F, hval, hvec⟩).smul
    ((-1) ^ W.length)
  rwa [map_pow, map_neg, map_one, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_smul] at key

/-! ### Standard monomials -/

/-- The occurrences of the petals in a list of pairs. -/
def pairDegree (L : List (Fin g × Fin g)) : Fin g → ℕ :=
  (L.map fun e => Pi.single e.1 1 + Pi.single e.2 1).sum

theorem count_ends (L : List (Fin g × Fin g)) (j : Fin g) :
    (ends L).count j = pairDegree L j := by
  induction L with
  | nil => simp [ends, pairDegree]
  | cons e L ih =>
    simp only [ends, Multiset.count_cons, ih, pairDegree, List.map_cons, List.sum_cons,
      Pi.add_apply, Pi.single_apply]
    ring

theorem sum_pairDegree (L : List (Fin g × Fin g)) : ∑ j, pairDegree L j = 2 * L.length := by
  induction L with
  | nil => simp [pairDegree]
  | cons e L ih =>
    simp only [pairDegree, List.map_cons, List.sum_cons, Pi.add_apply, sum_add_distrib,
      List.length_cons, sum_pi_single', mem_univ, if_true] at ih ⊢
    omega

variable (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O)
  (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ O)
  (hπA : π ⟨A, hAO⟩ = -1) (hsurj : Function.Surjective π) (h2 : IsUnit (2 : κ))
include hδ hπ hp2 hA hAO hA' hπA hsurj h2

omit hp2 hA hAO hA' hδ hπA hπ h2 in
theorem HasClassicalValue.smul' {a : Fin g → ℕ} {k : ℕ} {P : MvPolynomial (Fin g × Bool) κ}
    (h : HasClassicalValue A π δ a k P) (c : κ) : HasClassicalValue A π δ a k (c • P) := by
  obtain ⟨c, rfl⟩ := hsurj c
  exact h.smul c

omit hA' hπA in
/-- The square of a bracket. -/
theorem hasClassicalValue_pair (a b : Fin g) :
    HasClassicalValue A π δ (Pi.single a 1 + Pi.single b 1) 1
      (monomial (fstVar κ) (sndVar κ) [(a, b), (a, b)]) := by
  obtain ⟨t, ht⟩ := (h2.neg).exists_left_inv
  rcases lt_trichotomy a b with h | rfl | h
  · have := (hasClassicalValue_eyeglass hp2 hA hAO hδ hπ h).smul' hsurj t
    rwa [smul_smul, ht, one_smul] at this
  · simpa [monomial, BracketMonomial.bracket_self] using HasClassicalValue.zero
  · have := (hasClassicalValue_eyeglass hp2 hA hAO hδ hπ h).smul' hsurj t
    rw [smul_smul, ht, one_smul, add_comm] at this
    convert this using 1
    simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      BracketMonomial.bracket_swap (fstVar κ) (sndVar κ) b a]
    ring

omit hA' hπA in
/-- A triangle. -/
theorem hasClassicalValue_triangle (a b c : Fin g) :
    HasClassicalValue A π δ (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) 1
      (monomial (fstVar κ) (sndVar κ) [(a, b), (b, c), (c, a)]) := by
  obtain ⟨t, ht⟩ : ∃ t : κ, t * (-4) = 1 :=
    ((show IsUnit (4 : κ) by convert h2.mul h2 using 1; norm_num).neg).exists_left_inv
  have key : ∀ {i j l : Fin g} {v : Fin g → ℕ} {P : MvPolynomial (Fin g × Bool) κ}, i < j → j < l →
      v = Pi.single i 1 + Pi.single j 1 + Pi.single l 1 →
      (P = monomial (fstVar κ) (sndVar κ) [(i, j), (j, l), (l, i)] ∨
        P = -monomial (fstVar κ) (sndVar κ) [(i, j), (j, l), (l, i)]) →
      HasClassicalValue A π δ v 1 P := by
    intro i j l v P hij hjl hv hP
    have h := (hasClassicalValue_tripod hp2 hA hAO hδ hπ hij hjl).smul' hsurj t
    rw [smul_smul, ht, one_smul, ← hv] at h
    rcases hP with rfl | rfl
    · exact h
    · simpa using h.smul' hsurj (-1)
  by_cases hab : a = b
  · subst hab
    simpa [monomial, BracketMonomial.bracket_self] using HasClassicalValue.zero
  by_cases hbc : b = c
  · subst hbc
    simpa [monomial, BracketMonomial.bracket_self] using HasClassicalValue.zero
  by_cases hac : a = c
  · subst hac
    simpa [monomial, BracketMonomial.bracket_self] using HasClassicalValue.zero
  rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hbc with hbc | hbc <;>
    rcases lt_or_gt_of_ne hac with hac | hac
  · exact key hab hbc rfl (.inl rfl)
  · exact absurd (hab.trans hbc) hac.asymm
  · exact key hac hbc (by abel) (.inr (by
          simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            BracketMonomial.bracket]
          ring))
  · exact key hac hab (by abel) (.inl (by
          simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            BracketMonomial.bracket]
          ring))
  · exact key hab hac (by abel) (.inr (by
          simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            BracketMonomial.bracket]
          ring))
  · exact key hbc hac (by abel) (.inl (by
          simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            BracketMonomial.bracket]
          ring))
  · exact absurd (hbc.trans hab) hac.asymm
  · exact key hbc hab (by abel) (.inr (by
          simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            BracketMonomial.bracket]
          ring))

omit hπ hA' hπA hsurj h2 in
/-- No brackets. -/
theorem hasClassicalValue_one : HasClassicalValue A π δ (0 : Fin g → ℕ) 0 1 := by
  have h0 : 0 = petalSize (0 : Fin g → ℕ) := by
    rw [PlanarMatching.petalSize_eq_sum]
    simp
  refine ⟨TL.diagram δ ((PlanarMatching.id 0).cast rfl h0), ?_, ?_⟩
  · rw [TL.mapHom_diagram, TL.rowValue_diagram_cast, PlanarMatching.rowBracket,
      prod_eq_one fun x => x.elim0]
  · rw [TL.mapHom_diagram]
    set D : PlanarMatching 0 (petalSize (0 : Fin g → ℕ)) := (PlanarMatching.id 0).cast rfl h0
    obtain ⟨w, hw, e⟩ := exists_mkQ_petalVector_sub_nestTrace hp2 hA hAO hδ
      (TL.diagram_mem_integralHoms (R := O) (δ := (δ : ℂ)) D)
    refine ⟨(1 - (A : ℂ) ^ 2) • w + nestTrace (δ : ℂ) _ (TL.diagram (δ : ℂ) D) •
      bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])),
      add_mem ?_ ?_, by rw [pow_zero, one_smul, ← e, sub_add_cancel]⟩
    · exact (vLattice O A g).smul_mem (⟨_, sub_mem (one_mem O) (pow_mem hAO 2)⟩ : O) hw
    · refine (vLattice O A g).smul_mem (⟨nestTrace (δ : ℂ) _ (TL.diagram (δ : ℂ) D), ?_⟩ : O)
        vector_emptyLink_mem_vLattice
      rw [nestTrace, TL.diagram_comp, map_smul, TL.closureTrace_diagram, smul_eq_mul]
      exact mul_mem (pow_mem δ.2 _) (pow_mem δ.2 _)

/-- Doubled pairs. -/
theorem hasClassicalValue_double : ∀ L : List (Fin g × Fin g),
    HasClassicalValue A π δ (pairDegree L) L.length (monomial (fstVar κ) (sndVar κ) (L ++ L))
  | [] => by simpa [monomial, pairDegree] using hasClassicalValue_one hδ hp2 hA hAO
  | e :: L => by
    have h := HasClassicalValue.mul hδ hπ hA' hAO hπA
      (hasClassicalValue_pair hδ hπ hp2 hA hAO hsurj h2 e.1 e.2) (hasClassicalValue_double L)
    rw [add_comm 1] at h
    convert h using 1
    · simp [pairDegree]
    · simp
    · simp only [monomial, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil]
      ring

/-- **Standard monomials are held in `h` to half their degree.** -/
theorem hasClassicalValue_of_mem_standardSpan (a : Fin g → ℕ) {m : Multiset (Fin g)}
    (hm : ∀ j, m.count j = 2 * a j) {P : MvPolynomial (Fin g × Bool) κ}
    (hP : P ∈ standardSpan κ (fstVar κ) (sndVar κ) m) :
    HasClassicalValue A π δ a ((∑ j, a j) / 2) P := by
  induction hP using Submodule.span_induction with
  | zero => exact .zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul' hsurj c
  | mem x hx =>
    obtain ⟨F, hF, hends, rfl⟩ := hx
    obtain ⟨L, rfl | ⟨i, j, l, rfl⟩⟩ := hF
    · obtain rfl : a = pairDegree L := funext fun j => by
        have := hm j
        rw [← hends, BracketMonomial.ends_append, Multiset.count_add, count_ends] at this
        omega
      rw [sum_pairDegree, Nat.mul_div_cancel_left _ two_pos]
      exact hasClassicalValue_double hδ hπ hp2 hA hAO hA' hπA hsurj h2 L
    · obtain rfl : a = Pi.single i 1 + Pi.single j 1 + Pi.single l 1 + pairDegree L :=
        funext fun x => by
          have := hm x
          rw [← hends, BracketMonomial.ends_append, BracketMonomial.ends_append,
            Multiset.count_add, Multiset.count_add, count_ends, count_ends] at this
          simp only [pairDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Pi.add_apply, add_zero] at this ⊢
          omega
      rw [show (∑ x : Fin g,
          (Pi.single i 1 + Pi.single j 1 + Pi.single l 1 + pairDegree L : Fin g → ℕ) x) / 2 =
          1 + L.length by
        simp only [Pi.add_apply, sum_add_distrib, sum_pairDegree, sum_pi_single', mem_univ,
          if_true]
        omega, BracketMonomial.monomial_append]
      exact HasClassicalValue.mul hδ hπ hA' hAO hπA
        (hasClassicalValue_triangle hδ hπ hp2 hA hAO hsurj h2 i j l)
        (hasClassicalValue_double hδ hπ hp2 hA hAO hA' hπA hsurj h2 L)

end BHMVPlanar

end Canon

end
