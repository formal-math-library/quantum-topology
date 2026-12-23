/-
Invariance of the homology of every flavour from maps that are homotopy inverse up to bijections.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Preorder.Finite

/-!
# Equivalences of the complexes of all flavours

The flavour `+` is torsion over the polynomials, so an isomorphism of hat homologies gives one for
`+`.  For `-` and `∞` this fails for complexes without an integral grading, and one needs homotopy
inverses.  In Floer theory a composite of two triangle maps is chain homotopic to a map that is
the nearest point map plus terms of lower energy (Ozsváth and Szabó, Proposition 9.8), and the
latter is bijective on the chains of every flavour.  We prove that a bijective map of this shape
on the two sides suffices for an isomorphism of the homologies linear over the polynomials.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasFiniteSupport c`: only finitely many multiplicities occur.
* `FloerAnalysis.FlavourLevels.IsTriangular e E p`: the leading part of `p` is the bijection `e`
  with unit coefficients, and all else lowers the energy `E`.

## Main results

* `FloerAnalysis.FlavourLevels.bijective_levelMap_of_isTriangular`: such a map is bijective.
* `FloerAnalysis.FlavourLevels.exists_linearEquiv_of_homotopy`: homotopy inverses up to triangular
  maps give isomorphic homology in every flavour.
-/

open HeegaardFloer
open scoped Polynomial

noncomputable section

namespace FloerAnalysis.PolynomialHomology

open HeegaardFloer.PolynomialHomology

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {U δ : Module.End R M} {U' δ' : Module.End R N}

/-- A chain map `A` that commutes with `U`, with a chain map `B` such that both composites are
bijections up to boundaries of homotopies, induces an isomorphism on homology. -/
theorem exists_linearEquiv_of_bijective (h : Commute U δ) (h' : Commute U' δ') (A : M →ₗ[R] N)
    (B : N →ₗ[R] M) (H : M →ₗ[R] M) (H' : N →ₗ[R] N) (P : M →ₗ[R] M) (P' : N →ₗ[R] N)
    (hsq : ∀ v, δ (δ v) = 0) (hsq' : ∀ w, δ' (δ' w) = 0) (hA : ∀ v, A (δ v) = δ' (A v))
    (hB : ∀ w, B (δ' w) = δ (B w)) (hAU : ∀ v, A (U v) = U' (A v))
    (hP : Function.Bijective P) (hP' : Function.Bijective P')
    (hBA : ∀ v, B (A v) - P v = δ (H v) + H (δ v))
    (hAB : ∀ w, A (B w) - P' w = δ' (H' w) + H' (δ' w)) :
    Nonempty (polynomialHomology U δ ≃ₗ[R[X]] polynomialHomology U' δ') := by
  have hPδ : ∀ v, P (δ v) = δ (P v) := fun v => by
    have e : B (A (δ v)) - P (δ v) = δ (B (A v) - P v) := by
      rw [hBA, hBA, map_add, hsq, hsq, zero_add, map_zero, add_zero]
    rw [map_sub, hA, hB, sub_right_inj] at e
    exact e
  have hPδ' : ∀ w, P' (δ' w) = δ' (P' w) := fun w => by
    have e : A (B (δ' w)) - P' (δ' w) = δ' (A (B w) - P' w) := by
      rw [hAB, hAB, map_add, hsq', hsq', zero_add, map_zero, add_zero]
    rw [map_sub, hB, hA, sub_right_inj] at e
    exact e
  obtain ⟨Φ, hΦ⟩ := exists_map h h' A (fun v hv => by rw [← hA, hv, map_zero])
    (fun v => ⟨A v, (hA v).symm⟩) (fun v _ => by rw [hAU, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun a ha => ?_, fun b => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    rw [hΦ] at ha
    obtain ⟨e, he⟩ := (cycleClass_eq_zero h').1 ha
    obtain ⟨u, hu⟩ := hP.2 (B e - H v)
    refine (cycleClass_eq_zero h).2 ⟨u, hP.1 ?_⟩
    have h1 := hBA v
    rw [hv, map_zero, add_zero] at h1
    rw [hPδ, hu, map_sub, ← hB, he, ← h1]
    abel
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h' b
    obtain ⟨w', hw'⟩ := hP'.2 w
    have hw'0 : δ' w' = 0 := hP'.1 (by rw [map_zero, hPδ', hw', hw])
    have h1 := hAB w'
    rw [hw'0, map_zero, add_zero, hw'] at h1
    refine ⟨cycleClass h (B w') (by rw [← hB, hw'0, map_zero]), (hΦ _ _).trans ?_⟩
    exact cycleClass_eq h' ⟨H' w', h1.symm⟩

end FloerAnalysis.PolynomialHomology

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ}

/-- The coefficients vanish for negative multiplicities and, between any two generators, for all
but finitely many multiplicities. -/
structure HasFiniteSupport (c : G → G' → ℤ → R) : Prop where
  /-- No negative multiplicity occurs. -/
  neg : ∀ x y n, n < 0 → c x y n = 0
  /-- Finitely many multiplicities occur. -/
  finite : ∀ x y, {n | c x y n ≠ 0}.Finite

/-- With finite support the sums are finite on all levels. -/
theorem HasFiniteSupport.isSummable {c : G → G' → ℤ → R} (hc : HasFiniteSupport c) (L : Set ℤ) :
    IsSummable c L :=
  isSummable_of_finite hc.finite L

/-- A convolution of coefficients with finite support has finite support. -/
theorem HasFiniteSupport.convolve [Finite G'] {c : G → G' → ℤ → R} {d : G' → G'' → ℤ → R}
    (hc : HasFiniteSupport c) (hd : HasFiniteSupport d) :
    HasFiniteSupport (convolve c d) where
  neg x z n hn := by simp [FlavourLevels.convolve, Finset.Icc_eq_empty (by omega : ¬(0 : ℤ) ≤ n)]
  finite x z := by
    refine (Set.finite_iUnion fun y => (hc.finite x y).image2 (· + ·) (hd.finite y z)).subset
      fun n hn => ?_
    obtain ⟨y, hy⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
      (f := fun y => ∑ k ∈ Finset.Icc 0 n, c x y k * d y z (n - k))
      (by rwa [finsum_mem_univ])
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.2
    exact Set.mem_iUnion.2 ⟨y, k, left_ne_zero_of_mul hk, n - k, right_ne_zero_of_mul hk,
      add_sub_cancel k n⟩

/-- The map given by coefficients is additive in them. -/
theorem levelMap_add [Finite G'] {a b : G → G' → ℤ → R} (ha : IsSummable a L)
    (hb : IsSummable b L) :
    levelMap (a + b) L = levelMap a L + levelMap b L := by
  have hab : IsSummable (a + b) L := fun x y i hi => ((ha x y i hi).union (hb x y i hi)).subset
    fun k hk => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
      exact hk.2 (by simp [h.1 hk.1, h.2 hk.1])
  refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
  obtain ⟨x, i⟩ := p
  obtain ⟨y, k⟩ := q
  simp [levelMap_single_apply ha, levelMap_single_apply hb, levelMap_single_apply hab, mul_add]

/-- The sum of coefficients with finite support has finite support. -/
theorem HasFiniteSupport.add {a b : G → G' → ℤ → R} (ha : HasFiniteSupport a)
    (hb : HasFiniteSupport b) : HasFiniteSupport (a + b) where
  neg x y n hn := by simp [ha.neg x y n hn, hb.neg x y n hn]
  finite x y := ((ha.finite x y).union (hb.finite x y)).subset fun n hn => by
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hne
    exact hn (by simp [hne.1, hne.2])

/-- The composite of two maps with finite support, on the levels of a flavour. -/
theorem levelMap_levelMap [Finite G'] [Finite G''] {c : G → G' → ℤ → R} {d : G' → G'' → ℤ → R}
    (hc : HasFiniteSupport c) (hd : HasFiniteSupport d) (f : Flavour) (v : G × f.levels →₀ R) :
    levelMap d f.levels (levelMap c f.levels v) = levelMap (convolve c d) f.levels v :=
  have := ordConnected_levels f
  LinearMap.congr_fun (levelMap_comp hc.neg hd.neg (hc.isSummable _) (hd.isSummable _)
    ((hc.convolve hd).isSummable _)) v

/-- The coefficient of the bijection `e` is a unit, and every other coefficient that is not zero
lowers the energy `E` below that of the image under `e`. -/
structure IsTriangular {α : Type*} [Preorder α] (e : G ≃ G') (E : G' → α) (p : G → G' → ℤ → R) :
    Prop where
  /-- The leading coefficient. -/
  isUnit : ∀ x, IsUnit (p x (e x) 0)
  /-- The others lower the energy. -/
  lt : ∀ x y n, p x y n ≠ 0 → (y = e x ∧ n = 0) ∨ E y < E (e x)

/-- **A triangular map is bijective** on the chains of any set of levels with finite sums. -/
theorem bijective_levelMap_of_isTriangular [Finite G'] {α : Type*} [Preorder α] {e : G ≃ G'}
    {E : G' → α} {p : G → G' → ℤ → R} (h : IsTriangular e E p) (hs : IsSummable p L) :
    Function.Bijective (levelMap p L) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · by_contra hne
    obtain ⟨⟨x, i⟩, hx, hmax⟩ := v.support.exists_maximalFor (fun q : G × L => E (e q.1))
      (Finsupp.support_nonempty_iff.2 hne)
    have h0 := DFunLike.congr_fun hv (e x, i)
    rw [levelMap_apply hs, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.sum, Finset.sum_eq_single_of_mem (x, i) hx ?_, sub_self] at h0
    · exact Finsupp.mem_support_iff.1 hx ((h.isUnit x).mul_left_eq_zero.1 h0)
    · rintro ⟨x', j⟩ hx' hne'
      by_contra hc
      rcases h.lt x' (e x) _ (right_ne_zero_of_mul hc) with ⟨he, hn⟩ | hlt
      · exact hne' (Prod.ext (e.injective he).symm (Subtype.ext (sub_eq_zero.1 hn)))
      · exact lt_irrefl _ (hlt.trans_le (hmax hx' hlt.le))
  · have hwf : WellFounded fun y y' : G' => E y < E y' :=
      have : IsTrans G' fun y y' => E y < E y' := ⟨fun _ _ _ => lt_trans⟩
      have : Std.Irrefl fun y y' : G' => E y < E y' := ⟨fun _ => lt_irrefl _⟩
      Finite.wellFounded_of_trans_of_irrefl _
    suffices key : ∀ (y : G') (k : L) (r : R),
        Finsupp.single (y, k) r ∈ LinearMap.range (levelMap p L) by
      induction w using Finsupp.induction_linear with
      | zero => exact zero_mem (LinearMap.range (levelMap p L))
      | add a b ha hb => exact add_mem (s := LinearMap.range (levelMap p L)) ha hb
      | single q r => exact key q.1 q.2 r
    intro y
    induction y using hwf.induction with
    | _ y ih =>
      intro k r
      obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨u, hu⟩ := h.isUnit x
      set v := levelMap p L (Finsupp.single (x, k) (r * ↑u⁻¹))
      have hlead : v (e x, k) = r := by
        simp [v, levelMap_single_apply hs, ← hu, mul_assoc]
      have hrest : v - Finsupp.single (e x, k) r ∈ LinearMap.range (levelMap p L) := by
        rw [← Finsupp.sum_single (v - Finsupp.single (e x, k) r)]
        refine Submodule.sum_mem _ fun ⟨y', j⟩ hy' => ih y' ?_ j _
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hy'
        rcases eq_or_ne (y', j) (e x, k) with he | he
        · rw [he, hlead, Finsupp.single_eq_same, sub_self] at hy'
          exact absurd rfl hy'
        · rw [Finsupp.single_eq_of_ne he, sub_zero, levelMap_single_apply hs] at hy'
          rcases h.lt x y' _ (right_ne_zero_of_mul hy') with ⟨h1, h2⟩ | h1
          · exact absurd (Prod.ext h1 (Subtype.ext (sub_eq_zero.1 h2).symm)) he
          · exact h1
      have := sub_mem (LinearMap.mem_range_self (levelMap p L)
        (Finsupp.single (x, k) (r * ↑u⁻¹))) hrest
      rwa [sub_sub_cancel] at this

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} (f : Flavour) (hs : IsSummable c f.levels)
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G f.levels (levelMap c f.levels v) =
    levelMap c f.levels (lowerLevel R G f.levels v)
  exact lowerLevel_levelMap f hs hc v

/-- **Invariance in every flavour.**  Chain maps `a`, `b` given by coefficients with finite
support, whose composites differ from triangular maps by the boundaries of homotopies `h`, `h'`,
give isomorphic homology over the polynomials on the levels of each flavour. -/
theorem exists_linearEquiv_of_homotopy [Finite G] [Finite G'] {α β : Type*} [Preorder α]
    [Preorder β] {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {a : G → G' → ℤ → R}
    {b : G' → G → ℤ → R} {h : G → G → ℤ → R} {h' : G' → G' → ℤ → R} {p : G → G → ℤ → R}
    {p' : G' → G' → ℤ → R} {e : G ≃ G} {E : G → α} {e' : G' ≃ G'} {E' : G' → β}
    (hc : HasFiniteSupport c) (hc' : HasFiniteSupport c') (ha : HasFiniteSupport a)
    (hb : HasFiniteSupport b) (hh : HasFiniteSupport h) (hh' : HasFiniteSupport h')
    (hp : HasFiniteSupport p) (hp' : HasFiniteSupport p')
    (hsq : convolve c c = 0) (hsq' : convolve c' c' = 0)
    (hca : convolve c a = convolve a c') (hcb : convolve c' b = convolve b c)
    (htri : IsTriangular e E p) (htri' : IsTriangular e' E' p')
    (hab : convolve a b = p + (convolve h c + convolve c h))
    (hba : convolve b a = p' + (convolve h' c' + convolve c' h')) (f : Flavour) :
    Nonempty (levelHomology c f.levels ≃ₗ[R[X]] levelHomology c' f.levels) := by
  have hzero : ∀ v, levelMap (0 : G → G → ℤ → R) f.levels v = 0 := fun v => by
    simp [levelMap, Finsupp.linearCombination_apply]
  have hzero' : ∀ v, levelMap (0 : G' → G' → ℤ → R) f.levels v = 0 := fun v => by
    simp [levelMap, Finsupp.linearCombination_apply]
  refine PolynomialHomology.exists_linearEquiv_of_bijective
    (commute_lowerLevel f (hc.isSummable _) hc.neg)
    (commute_lowerLevel f (hc'.isSummable _) hc'.neg)
    (levelMap a f.levels) (levelMap b f.levels) (levelMap h f.levels) (levelMap h' f.levels)
    (levelMap p f.levels) (levelMap p' f.levels)
    (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_)
    (fun v => (lowerLevel_levelMap f (ha.isSummable _) ha.neg v).symm)
    (bijective_levelMap_of_isTriangular htri (hp.isSummable _))
    (bijective_levelMap_of_isTriangular htri' (hp'.isSummable _)) (fun v => ?_) fun v => ?_
  · exact (levelMap_levelMap hc hc f v).trans (by rw [hsq, hzero])
  · exact (levelMap_levelMap hc' hc' f v).trans (by rw [hsq', hzero'])
  · exact (levelMap_levelMap hc ha f v).trans (by rw [hca]; exact (levelMap_levelMap ha hc' f v).symm)
  · exact (levelMap_levelMap hc' hb f v).trans (by rw [hcb]; exact (levelMap_levelMap hb hc f v).symm)
  · change levelMap b _ (levelMap a _ v) - _ =
      levelMap c _ (levelMap h _ v) + levelMap h _ (levelMap c _ v)
    have s₁ := (hh.convolve hc).isSummable f.levels
    have s₂ := (hc.convolve hh).isSummable f.levels
    rw [levelMap_levelMap ha hb f, levelMap_levelMap hh hc f, levelMap_levelMap hc hh f, hab,
      levelMap_add (hp.isSummable _) (((hh.convolve hc).add (hc.convolve hh)).isSummable _),
      levelMap_add s₁ s₂]
    simp
  · change levelMap a _ (levelMap b _ v) - _ =
      levelMap c' _ (levelMap h' _ v) + levelMap h' _ (levelMap c' _ v)
    have s₁ := (hh'.convolve hc').isSummable f.levels
    have s₂ := (hc'.convolve hh').isSummable f.levels
    rw [levelMap_levelMap hb ha f, levelMap_levelMap hh' hc' f, levelMap_levelMap hc' hh' f, hba,
      levelMap_add (hp'.isSummable _) (((hh'.convolve hc').add (hc'.convolve hh')).isSummable _),
      levelMap_add s₁ s₂]
    simp

end FloerAnalysis.FlavourLevels
