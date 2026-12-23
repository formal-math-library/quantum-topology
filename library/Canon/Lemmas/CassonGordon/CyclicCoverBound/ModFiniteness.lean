/-
Finite dimension of the rational homology of a cyclic covering of prime power degree of an
infinite cyclic covering.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.FiltrationLift
import Canon.Lemmas.CassonGordon.CyclicCoverBound.ModAlgebra
import Canon.Lemmas.CyclicCover.WangFiniteRat
import Canon.Lemmas.SingularHomology.FreeCyclicCovering

/-!
# Cyclic coverings of prime power degree of an infinite cyclic covering

Let `E` be an infinite cyclic covering of a space `Y` with the integral homology of a circle and
`π : E' → E` a regular cyclic covering of degree `p ^ a`, where `E'` is itself an infinite cyclic
covering of a space `Y'`.  If the homology of `E` and of `E'` is finitely generated over the
Laurent polynomials, the rational homology of `E'` is finite dimensional: modulo `p` the homology
of `E` is finite, as `t - 1` is onto, so by the filtration of the chains of `E'` by the powers of
`g - 1`, `g` the generator of the deck group of `π`, that of `E'` is finite modulo `p`.

## Main results

* `CassonGordon.exists_finset_cycles_mod_of_homology`,
  `CassonGordon.exists_finset_homology_mod_of_cycles`: between homology and cycles modulo `p`.
* `CassonGordon.exists_finset_cycles_mod_of_covering`: the lift to a cyclic covering.
* `CassonGordon.finite_homology_rat_of_cyclic_covering`: finite dimension.
-/

open CategoryTheory AlgebraicTopology

namespace CassonGordon

variable {X : Type} [TopologicalSpace X] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- A singular chain killed by a nonzero integer vanishes. -/
theorem eq_zero_of_nsmul_chain_eq_zero (hp : p ≠ 0) {n : ℕ}
    (c : (singularChainComplexB ℤ X).X n) (h : p • c = 0) : c = 0 := by
  have h1 := congrArg (chainEquiv X n) h
  rw [map_nsmul, map_zero] at h1
  exact (chainEquiv X n).map_eq_zero_iff.1 ((smul_eq_zero.1 h1).resolve_left hp)

/-- If the `p`-torsion of the `k`-th homology and the quotient by `p` of the next homology group
are finite, there are finitely many cycles modulo `p` of degree `k + 1`, up to boundaries and
multiples of `p`. -/
theorem exists_finset_cycles_mod_of_homology (k : ℕ)
    [Finite {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) // p • x = 0}]
    (hs : ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)), ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v) :
    ∃ s : Finset ((singularChainComplexB ℤ X).X (k + 1)), ∀ c b, chainD X k c = p • b →
      ∃ y ∈ s, ∃ e f, c = y + chainD X (k + 1) e + p • f := by
  classical
  have := Fintype.ofFinite {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) // p • x = 0}
  obtain ⟨s, hs⟩ := hs
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let e₀ := singularHomologyEquivB X k ℤ
  let e₁ := singularHomologyEquivB X (k + 1) ℤ
  let Hk := {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) // p • x = 0}
  -- a chain for each class of `p`-torsion, and a cycle for each class modulo `p`
  let P : Hk → (singularChainComplexB ℤ X).X (k + 1) → Prop := fun x c => ∃ b,
    IsCycle ℤ _ k b ∧ chainD X k c = p • b ∧ cycleClass ℤ _ k b = e₀ x.1
  let rep : Hk → (singularChainComplexB ℤ X).X (k + 1) := fun x =>
    if h : ∃ c, P x c then h.choose else 0
  choose ζ hζ hζ' using fun z => exists_cycleClass ℤ (k + 1) (e₁ z)
  refine ⟨(Finset.univ ×ˢ s).image fun xz => rep xz.1 + ζ xz.2, fun c b hc => ?_⟩
  have hb : IsCycle ℤ (singularChainComplexB ℤ X) k b := by
    cases k with
    | zero => exact isCycle_zero ℤ b
    | succ k =>
      refine (isCycle_succ_iff ℤ k b).2 (eq_zero_of_nsmul_chain_eq_zero hp _ ?_)
      change p • chainD X k b = 0
      rw [← map_nsmul, ← hc, chainD_chainD]
  have hbp : p • cycleClass ℤ (singularChainComplexB ℤ X) k b = 0 := by
    rw [← natCast_zsmul, ← (cycleClass_zsmul _ k p b hb).2, natCast_zsmul, ← hc]
    exact cycleClass_d ℤ k c
  let x : Hk := ⟨e₀.symm (cycleClass ℤ _ k b), by rw [← map_nsmul, hbp, map_zero]⟩
  have hP : ∃ c, P x c := ⟨c, b, hb, hc, (e₀.apply_symm_apply _).symm⟩
  have hrep : rep x = hP.choose := dif_pos hP
  obtain ⟨b', hb', hc', hbb'⟩ := hP.choose_spec
  rw [← hrep] at hc'
  obtain ⟨e, he⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k (b - b') (hb.sub ℤ k hb') (by
    rw [cycleClass_sub ℤ k _ _ hb hb', hbb', e₀.apply_symm_apply, sub_self])
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (c - rep x - p • e) := by
    refine (isCycle_succ_iff ℤ k _).2 ?_
    change chainD X k _ = 0
    rw [map_sub, map_sub, map_nsmul, hc, hc', ← smul_sub, ← smul_sub, ← he]
    exact (congrArg (p • ·) (sub_self (chainD X k e))).trans (smul_zero _)
  obtain ⟨z, hz, v, hv⟩ := hs (e₁.symm (cycleClass ℤ _ (k + 1) (c - rep x - p • e)))
  obtain ⟨w, hw, hw'⟩ := exists_cycleClass ℤ (k + 1) (e₁ v)
  have hwp : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (p • w) := by
    rw [← natCast_zsmul]
    exact hw.zsmul (k + 1) p
  obtain ⟨d, hd⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (k + 1)
    (c - rep x - p • e - (ζ z + p • w)) (hcyc.sub ℤ _ ((hζ z).add ℤ _ hwp)) (by
      rw [cycleClass_sub ℤ _ _ _ hcyc ((hζ z).add ℤ _ hwp), cycleClass_add ℤ _ _ _ (hζ z) hwp,
        hζ' z, ← natCast_zsmul w, (cycleClass_zsmul _ (k + 1) p w hw).2, hw', sub_eq_zero,
        natCast_zsmul, ← map_nsmul, ← map_add, ← hv, LinearEquiv.apply_symm_apply])
  refine ⟨_, Finset.mem_image.2 ⟨(x, z), Finset.mem_product.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩, d,
    e + w, ?_⟩
  rw [show chainD X (k + 1) d = c - rep x - p • e - (ζ z + p • w) from hd, smul_add]
  abel

/-- If there are finitely many cycles modulo `p` of degree `k + 1`, the quotient by `p` of the
homology of degree `k + 1` is finite. -/
theorem exists_finset_homology_mod_of_cycles (k : ℕ)
    (hs : ∃ s : Finset ((singularChainComplexB ℤ X).X (k + 1)), ∀ c b, chainD X k c = p • b →
      ∃ y ∈ s, ∃ e f, c = y + chainD X (k + 1) e + p • f) :
    ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)), ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v := by
  classical
  obtain ⟨s, hs⟩ := hs
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let e₁ := singularHomologyEquivB X (k + 1) ℤ
  let P : (singularChainComplexB ℤ X).X (k + 1) → (singularChainComplexB ℤ X).X (k + 1) → Prop :=
    fun y c => IsCycle ℤ _ (k + 1) c ∧ ∃ e f, c = y + chainD X (k + 1) e + p • f
  let rep := fun y => if h : ∃ c, P y c then h.choose else 0
  refine ⟨s.image fun y => e₁.symm (cycleClass ℤ _ (k + 1) (rep y)), fun x => ?_⟩
  obtain ⟨c, hc, hcx⟩ := exists_cycleClass ℤ (k + 1) (e₁ x)
  obtain ⟨y, hy, e, f, hf⟩ := hs c 0 (by rw [smul_zero]; exact (isCycle_succ_iff ℤ k c).1 hc)
  have hP : ∃ c, P y c := ⟨c, hc, e, f, hf⟩
  have hrep : rep y = hP.choose := dif_pos hP
  obtain ⟨hc', e', f', hf'⟩ := hP.choose_spec
  rw [← hrep] at hc' hf'
  have hsub : c - rep y = chainD X (k + 1) (e - e') + p • (f - f') := by
    rw [map_sub, smul_sub, hf, hf']
    abel
  have hff : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (f - f') := by
    refine (isCycle_succ_iff ℤ k _).2 (eq_zero_of_nsmul_chain_eq_zero hp _ ?_)
    change p • chainD X k (f - f') = 0
    rw [← map_nsmul, eq_sub_iff_add_eq'.2 hsub.symm, map_sub, map_sub, chainD_chainD, sub_zero]
    exact sub_eq_zero.2 (((isCycle_succ_iff ℤ k c).1 hc).trans
      ((isCycle_succ_iff ℤ k _).1 hc').symm)
  refine ⟨_, Finset.mem_image_of_mem _ hy, e₁.symm (cycleClass ℤ _ (k + 1) (f - f')),
    e₁.injective ?_⟩
  have hd : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (chainD X (k + 1) (e - e')) :=
    isCycle_d ℤ (k + 1) _
  have hd0 : cycleClass ℤ (singularChainComplexB ℤ X) (k + 1) (chainD X (k + 1) (e - e')) = 0 :=
    cycleClass_d ℤ (k + 1) _
  have hpf : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (p • (f - f')) := by
    rw [← natCast_zsmul]
    exact hff.zsmul (k + 1) p
  rw [map_add, map_nsmul, e₁.apply_symm_apply, e₁.apply_symm_apply, ← hcx,
    eq_add_of_sub_eq' hsub, cycleClass_add ℤ _ _ _ hc' (hd.add ℤ _ hpf),
    cycleClass_add ℤ _ _ _ hd hpf, hd0, zero_add, ← natCast_zsmul, (cycleClass_zsmul _ _ _ _ hff).2,
    natCast_zsmul]

section Covering

variable {E' E : Type} [TopologicalSpace E'] [TopologicalSpace E] {π : C(E', E)} (G : E' ≃ₜ E')
  {a : ℕ}

/-- **The lift to a cyclic covering.**  If `π : E' → E` is a covering whose fibres are the orbits
of `G`, of order `p ^ a` without fixed points, and `E` has finitely many cycles modulo `p` of
degree `k + 1`, so has `E'`. -/
theorem exists_finset_cycles_mod_of_covering (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (hπG : ∀ x, π (G x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x) (hG : G ^ p ^ a = 1)
    (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x) (k : ℕ)
    (hs : ∃ s : Finset ((singularChainComplexB ℤ E).X (k + 1)), ∀ c b, chainD E k c = p • b →
      ∃ y ∈ s, ∃ e f, c = y + chainD E (k + 1) e + p • f) :
    ∃ s : Finset ((singularChainComplexB ℤ E').X (k + 1)), ∀ c b, chainD E' k c = p • b →
      ∃ y ∈ s, ∃ e f, c = y + chainD E' (k + 1) e + p • f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ a ≠ 0 := pow_ne_zero _ hp
  refine exists_finset_cycles_mod_lift (a := a) (chainD E' (k + 1)) (chainD E' k) (chainD_chainD k)
    (chainD E (k + 1)) (chainD E k) (chainPush π (k + 2)) (chainPush π (k + 1)) (chainPush π k)
    (chainPush_chainD π (k + 1)) (chainPush_chainD π k) (chainAct E' (k + 2) G)
    (chainAct E' (k + 1) G) (chainAct E' k G) (chainD_chainAct G (k + 1)) (chainD_chainAct G k)
    (fun x => ?_) (chainAct_pow_eq_one hG _) (chainPush_surjective_of_isCoveringMap hπ hsurj _)
    (chainPush_surjective_of_isCoveringMap hπ hsurj _) (fun x hx => ?_) ?_ hs
  · change chainPush π k (chainPush (G : C(E', E')) k x) = chainPush π k x
    rw [← chainPush_comp]
    congr 2
    ext y
    exact hπG y
  · exact exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib (k + 1) x hx
  · exact exists_eq_of_sub_one_pow_apply_eq_nsmul _ (chainAct_pow_eq_one hG k)
      (fun y => eq_zero_of_nsmul_chain_eq_zero hp y)
      (exists_eq_chainAct_sub_of_norm_eq_zero G hπ hsurj hπG hfib hq k)
      fun y hy => exists_eq_norm_of_chainAct_eq G hq hG hfree k y (sub_eq_zero.1 hy)

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [AddAction ℤ E]
  [AddAction ℤ E'] {q : E → Y} {q' : E' → Y'}

/-- **Cyclic coverings of prime power degree of the infinite cyclic covering of a homology
circle.**  Their rational homology is finite dimensional in positive degrees, when the integral
homology of both coverings is shift finitely generated. -/
theorem finite_homology_rat_of_cyclic_covering (hq : IsAddQuotientCoveringMap q ℤ)
    [PathConnectedSpace E]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ))
    (h₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)))
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y,
          hq.continuous_const_vadd 1⟩)).hom.toAddMonoidHom)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) (hπG : ∀ x, π (G x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x) (hG : G ^ p ^ a = 1)
    (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x)
    (hq' : IsAddQuotientCoveringMap q' ℤ) (k : ℕ)
    (hfg' : (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E'))).IsShiftFG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E' => (1 : ℤ) +ᵥ y,
          hq'.continuous_const_vadd 1⟩)).hom.toAddMonoidHom) :
    Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of E')) := by
  -- modulo `p` the homology of `E` is finite
  have hE : ∀ k, 1 ≤ k → Finite {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // p • x = 0} ∧
      ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)), ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v := by
    intro k hk
    refine (hfg k).finite_torsion_and_quotient p
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).mapIso
        (Alexander.deckIso hq 1)).toLinearEquiv.bijective fun x => ?_
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      exact CyclicCovering.exists_vadd_sub_eq_of_addEquiv_int hq h₁ x
    · exact CyclicCovering.exists_vadd_sub_eq_of_subsingleton hq k (h₂ k h) x
  have : Finite {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // p • x = 0} := by
    rcases k.eq_zero_or_pos with rfl | hk
    · -- in degree zero the homology is free
      let e := singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) E
      have hz : ∀ x : {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // p • x = 0}, x.1 = 0 := fun x => by
        have h := congrArg e x.2
        rw [map_nsmul, map_zero] at h
        exact e.map_eq_zero_iff.1 ((smul_eq_zero.1 h).resolve_left (Fact.out : p.Prime).ne_zero)
      have : Subsingleton {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // p • x = 0} :=
        ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
      infer_instance
    · exact (hE k hk).1
  obtain ⟨s, hs⟩ := exists_finset_homology_mod_of_cycles k
    (exists_finset_cycles_mod_of_covering G hπ hsurj hπG hfib hG hfree k
      (exists_finset_cycles_mod_of_homology k (hE (k + 1) (Nat.le_add_left 1 k)).2))
  exact hfg'.finite_rat_of_finite_quotient p
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).mapIso
      (Alexander.deckIso hq' 1)).toLinearEquiv.bijective hs
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj (ModuleCat.of ℚ ℚ)).mapIso
      (Alexander.deckIso hq' 1)).toLinearEquiv
    (singularHomologyIntToRat E' (k + 1))
    (singularHomologyIntToRat_map (k + 1)
      (⟨fun y : E' => (1 : ℤ) +ᵥ y, hq'.continuous_const_vadd 1⟩ : C(E', E')))
    exists_int_smul_eq_singularHomologyIntToRat
    (fun m hm => exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero hm)

end Covering

end CassonGordon
