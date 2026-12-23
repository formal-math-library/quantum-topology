/-
The Wang sequence of an infinite cyclic covering over a base with the rational homology of a
circle, and finite dimension of the rational homology of the covering.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.CyclicCover.ShiftFinite
import Canon.Lemmas.CyclicCover.WangFinite
import Canon.Lemmas.SingularHomology.IntToRat

/-!
# Infinite cyclic coverings of a rational homology circle

Let `p : E → Y` be a quotient covering map for an action of the integers on a path connected
space `E`, and let `t` be the map induced on homology by the deck transformation `y ↦ 1 +ᵥ y`.
This file shows that `t - 1` is bijective on the rational homology of `E` in positive degrees,
and that this homology is finite dimensional, when the first integral homology of `Y` is
infinite cyclic and the *rational* homology of `Y` vanishes in the degrees `k ≥ 2`: when `Y` is
a rational homology circle.  This is the situation of the complement of a knotted sphere of
codimension two in a closed manifold that is only known to be a rational homology sphere.

* If the `(k + 1)`-st rational homology of `Y` vanishes, then an integral class of degree `k`
  of `E` that is fixed by `t` is killed by a nonzero integer
  (`CyclicCovering.exists_zsmul_eq_zero_of_vadd_eq_of_subsingleton_rat`), so that `t - 1` is
  injective on the `k`-th rational homology of `E`
  (`CyclicCovering.eq_zero_of_vadd_eq_of_subsingleton_rat`).
* If the `k`-th rational homology of `Y` vanishes, then every integral class of degree `k` of
  `E` has a nonzero integral multiple of the form `t z' - z'`
  (`CyclicCovering.exists_vadd_sub_eq_zsmul_of_subsingleton_rat`), so that `t - 1` is surjective
  on the `k`-th rational homology of `E`
  (`CyclicCovering.exists_vadd_sub_eq_of_subsingleton_rat`).
* Together with the integral statement in degree one, `t - 1` is bijective on the rational
  homology of `E` in all positive degrees
  (`CyclicCovering.bijective_vadd_sub_rat_of_subsingleton_rat`), and the rational homology of
  `E` is finite dimensional in every degree in which the integral homology is shift finitely
  generated (`CyclicCovering.finite_homology_rat_of_subsingleton_rat`).

The algebraic input is a form of Nakayama's lemma: a finitely generated module over `ℤ[T;T⁻¹]`
in which every element has a nonzero integral multiple in the image of `T - 1` is a torsion
module (`Alexander.isTorsion_of_forall_exists_zsmul_eq`).
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite LaurentPolynomial

/-- **Nakayama's lemma for `T - 1`, up to integral multiples.**  Let `M` be a finitely generated
module over the Laurent polynomials such that every element of `M` has a nonzero integral
multiple of the form `T y - y`.  Then `M` is a torsion module: it is annihilated by a Laurent
polynomial whose value at `1` is a nonzero integer. -/
theorem Alexander.isTorsion_of_forall_exists_zsmul_eq {M : Type*} [AddCommGroup M]
    [_root_.Module ℤ[T;T⁻¹] M] [_root_.Module.Finite ℤ[T;T⁻¹] M]
    (h : ∀ x : M, ∃ n : ℤ, n ≠ 0 ∧ ∃ y : M, (T 1 : ℤ[T;T⁻¹]) • y - y = n • x) :
    _root_.Module.IsTorsion ℤ[T;T⁻¹] M := by
  classical
  obtain ⟨s, hs⟩ := (_root_.Module.Finite.fg_top (R := ℤ[T;T⁻¹]) (M := M))
  choose n hn y hy using h
  set I : Ideal ℤ[T;T⁻¹] := Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])} with hI
  set N : ℤ := ∏ x ∈ s, n x with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hn x
  -- multiplication by `N` maps `M` into `(T - 1) M`
  have hmem : ∀ x : M, (N : ℤ[T;T⁻¹]) • x ∈ I • (⊤ : Submodule ℤ[T;T⁻¹] M) := by
    intro x
    have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (s : Set M) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ : ∃ c : ℤ, N = c * n x := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n hx
        exact ⟨c, hc.trans (mul_comm _ _)⟩
      have h1 : (N : ℤ[T;T⁻¹]) • x = (c : ℤ[T;T⁻¹]) • ((T 1 - 1 : ℤ[T;T⁻¹]) • y x) := by
        rw [sub_smul, one_smul, hy x, ← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹] (n x) x, smul_smul,
          hc, Int.cast_mul]
      rw [h1]
      exact Submodule.smul_mem _ _
        (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)
    | zero =>
      rw [smul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [smul_comm]
      exact Submodule.smul_mem _ a hx
  -- Cayley–Hamilton for the endomorphism `N`
  obtain ⟨q, hq, -, hcoeff, hq0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero ℤ[T;T⁻¹]
      (algebraMap ℤ[T;T⁻¹] (_root_.Module.End ℤ[T;T⁻¹] M) (N : ℤ[T;T⁻¹])) I (by
        rintro _ ⟨x, rfl⟩
        exact hmem x)
  rw [Polynomial.aeval_algebraMap_apply] at hq0
  set r : ℤ[T;T⁻¹] := Polynomial.aeval (N : ℤ[T;T⁻¹]) q with hr
  have hrx : ∀ x : M, r • x = 0 := fun x => by
    have h1 := congrArg (fun g : _root_.Module.End ℤ[T;T⁻¹] M => g x) hq0
    simpa [_root_.Module.algebraMap_end_apply] using h1
  -- the value of `r` at `1` is a power of `N`
  have hε : ∀ a ∈ I, eval₂ (RingHom.id ℤ) 1 a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_sub, map_one, eval₂_T, one_zpow, Units.val_one, sub_self, zero_mul]
  have hmap : q.map (eval₂ (RingHom.id ℤ) 1) = Polynomial.X ^ q.natDegree := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy k q.natDegree with hk | hk | hk
    · rw [if_neg hk.ne]
      exact hε _ (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hk) (hcoeff k))
    · rw [if_pos hk, hk, hq.coeff_natDegree, map_one]
    · rw [if_neg hk.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
  have hr1 : eval₂ (RingHom.id ℤ) 1 r = N ^ q.natDegree := by
    have h1 : eval₂ (RingHom.id ℤ) 1 r =
        Polynomial.eval (eval₂ (RingHom.id ℤ) 1 (N : ℤ[T;T⁻¹]))
          (q.map (eval₂ (RingHom.id ℤ) 1)) := by
      rw [hr, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map,
        Algebra.algebraMap_self, RingHom.comp_id]
    rw [h1, hmap, Polynomial.eval_pow, Polynomial.eval_X, map_intCast, Int.cast_id]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hr1
    exact pow_ne_zero _ hN0 hr1.symm
  exact fun {x} => ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩, hrx x⟩

/-- **Finite dimension from finite generation under an automorphism, up to integral
multiples.**  Let `t` be an automorphism of an abelian group `M` such that `M` is shift finitely
generated and every element of `M` has a nonzero integral multiple of the form `t y - y`, and
let `V` be a rational vector space with an automorphism `τ` and an additive map `j : M → V`
that carries `t` to `τ`, whose image spans `V` up to integer denominators and whose kernel
consists of the elements killed by a nonzero integer (so `V` is `M` tensored with `ℚ`).  Then
`V` is finite dimensional. -/
theorem Module.Finite.of_isShiftFG_of_forall_exists_zsmul_eq_sub {M V : Type*} [AddCommGroup M]
    [AddCommGroup V] [Module ℚ V] {t : M →+ M} (ht : Function.Bijective t)
    (hfg : (⊤ : AddSubgroup M).IsShiftFG t)
    (hsub : ∀ x : M, ∃ n : ℤ, n ≠ 0 ∧ ∃ y : M, t y - y = n • x)
    (τ : V ≃ₗ[ℚ] V) (j : M →+ V) (hj : ∀ m : M, j (t m) = τ (j m))
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : M, (n : ℚ) • v = j m)
    (hker : ∀ m : M, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • m = 0) : Module.Finite ℚ V := by
  let _ : Module ℤ[T;T⁻¹] M := moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
  have hT : ∀ x : M, (T 1 : ℤ[T;T⁻¹]) • x = t x := fun x =>
    moduleOfLinearEquiv_T_smul (AddEquiv.ofBijective t ht).toIntLinearEquiv x
  have : Module.Finite ℤ[T;T⁻¹] M := Module.Finite.of_isShiftFG_top hT hfg
  have := LaurentPolynomial.isNoetherianRing ℤ
  have := Module.finitePresentation_of_finite ℤ[T;T⁻¹] M
  have htor : Module.IsTorsion ℤ[T;T⁻¹] M := Alexander.isTorsion_of_forall_exists_zsmul_eq
    fun x => by
      obtain ⟨n, hn, y, hy⟩ := hsub x
      exact ⟨n, hn, y, (congrArg (· - y) (hT y)).trans hy⟩
  obtain ⟨Δ, hΔ⟩ := Module.exists_isOrder_laurent_int M
  obtain ⟨hfin, -⟩ := LaurentPolynomial.associated_mapRingHom_toLaurent_charpoly τ j
    (fun m => by rw [hT, hj]) hsurj hker hΔ
    (hΔ.ne_zero_iff_isTorsion_of_finitePresentation.2 htor)
  exact hfin

namespace AlgebraicTopology

variable {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (n : ℕ)

/-- An integral multiple of a cycle of a complex of abelian groups is a cycle. -/
theorem IsCycle.zsmul {x : K.X n} (hx : IsCycle ℤ K n x) (m : ℤ) : IsCycle ℤ K n (m • x) :=
  int_smul_eq_zsmul (K.X n).isModule m x ▸ hx.smul ℤ n m

end AlgebraicTopology

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- If every class in the `(k + 1)`-st integral homology of the base of an infinite cyclic
covering is killed by a nonzero integer, then so is every class in the `k`-th homology of the
covering space that is fixed by the deck transformation. -/
theorem exists_smul_eq_zero_of_homologyMap_deck_eq (k : ℕ)
    (hY : ∀ y : (singularChainComplexB ℤ Y).homology (k + 1), ∃ n : ℤ, n ≠ 0 ∧ n • y = 0)
    (z : (singularChainComplexB ℤ E).homology k)
    (hz : (HomologicalComplex.homologyMap (singularChainMap ℤ (deck hp 1)) k).hom z = z) :
    ∃ n : ℤ, n ≠ 0 ∧ n • z = 0 := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_cycleClass ℤ k z
  -- `t ζ - ζ` is a boundary `∂ w`
  have htζ := isCycle_map ℤ (singularChainMap ℤ (deck hp 1)) k ζ hζ
  have h1 : cycleClass ℤ _ k (((singularChainMap ℤ (deck hp 1)).f k).hom ζ - ζ) = 0 := by
    rw [cycleClass_sub ℤ k _ _ htζ hζ, ← homologyMap_cycleClass ℤ _ k ζ hζ, hz, sub_self]
  obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k _ (htζ.sub ℤ k hζ) h1
  -- the image of `w` in the base is a cycle, a multiple of which is a boundary `∂ v`
  have h2 : IsCycle ℤ _ (k + 1) (((singularChainMap ℤ (proj hp)).f (k + 1)).hom w) := by
    rw [isCycle_succ_iff]
    have h3 := congrArg (fun g => g.hom w) ((singularChainMap ℤ (proj hp)).comm (k + 1) k)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
    rw [h3, hw, map_sub, singularChainMap_proj_deck, sub_self]
  obtain ⟨n, hn, h4⟩ :=
    hY (cycleClass ℤ _ (k + 1) (((singularChainMap ℤ (proj hp)).f (k + 1)).hom w))
  rw [← (cycleClass_zsmul _ (k + 1) n _ h2).2] at h4
  obtain ⟨v, hv⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (k + 1) _ (h2.zsmul (k + 1) n) h4
  obtain ⟨v', rfl⟩ := surjective_singularChainMap_proj hp (k + 1 + 1) v
  -- so `n w - ∂ v'` dies in the base, and is `t u - u`
  have h5 : ((singularChainMap ℤ (proj hp)).f (k + 1)).hom
      (n • w - ((singularChainComplexB ℤ E).d (k + 1 + 1) (k + 1)).hom v') = 0 := by
    rw [map_sub, map_zsmul, ← hv, sub_eq_zero]
    exact congrArg (fun g => g.hom v') ((singularChainMap ℤ (proj hp)).comm (k + 1 + 1) (k + 1))
  obtain ⟨u, hu⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hp (k + 1) _ h5
  -- hence `n ζ - ∂ u` is fixed by the deck transformation, so that `n ζ = ∂ u`
  have h6 : n • ζ - ((singularChainComplexB ℤ E).d (k + 1) k).hom u = 0 := by
    apply eq_zero_of_singularChainMap_deck_eq hp
    have h7 := congrArg ((singularChainComplexB ℤ E).d (k + 1) k).hom hu
    have h8 : ((singularChainComplexB ℤ E).d (k + 1) k).hom
        (((singularChainComplexB ℤ E).d (k + 1 + 1) (k + 1)).hom v') = 0 :=
      congrArg (fun g => g.hom v') ((singularChainComplexB ℤ E).d_comp_d (k + 1 + 1) (k + 1) k)
    have h9 := congrArg (fun g => g.hom u) ((singularChainMap ℤ (deck hp 1)).comm (k + 1) k)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h9
    rw [map_sub, map_sub, h8, sub_zero, map_zsmul, hw, zsmul_sub] at h7
    rw [map_sub, map_zsmul, ← h9]
    exact sub_eq_sub_iff_sub_eq_sub.1 h7
  refine ⟨n, hn, ?_⟩
  rw [← (cycleClass_zsmul _ k n ζ hζ).2, sub_eq_zero.1 h6, cycleClass_d]

/-- If every class in the `k`-th integral homology of the base of an infinite cyclic covering
is killed by a nonzero integer, then every class in the `k`-th homology of the covering space
has a nonzero integral multiple of the form `t z' - z'`, for the deck transformation `t`. -/
theorem exists_homologyMap_deck_sub_eq_smul (k : ℕ)
    (hY : ∀ y : (singularChainComplexB ℤ Y).homology k, ∃ n : ℤ, n ≠ 0 ∧ n • y = 0)
    (z : (singularChainComplexB ℤ E).homology k) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ z',
      (HomologicalComplex.homologyMap (singularChainMap ℤ (deck hp 1)) k).hom z' - z' =
        n • z := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_cycleClass ℤ k z
  -- a multiple of the image of `ζ` in the base is a boundary `∂ w`, and `w` lifts to `ŵ`
  have hpζ := isCycle_map ℤ (singularChainMap ℤ (proj hp)) k ζ hζ
  obtain ⟨n, hn, h1⟩ := hY (cycleClass ℤ _ k (((singularChainMap ℤ (proj hp)).f k).hom ζ))
  rw [← (cycleClass_zsmul _ k n _ hpζ).2] at h1
  obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k _ (hpζ.zsmul k n) h1
  obtain ⟨ŵ, rfl⟩ := surjective_singularChainMap_proj hp (k + 1) w
  -- so `n ζ - ∂ ŵ` dies in the base, and is `t u - u`
  have h2 : ((singularChainMap ℤ (proj hp)).f k).hom
      (n • ζ - ((singularChainComplexB ℤ E).d (k + 1) k).hom ŵ) = 0 := by
    rw [map_sub, map_zsmul, ← hw, sub_eq_zero]
    exact congrArg (fun g => g.hom ŵ) ((singularChainMap ℤ (proj hp)).comm (k + 1) k)
  obtain ⟨u, hu⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hp k _ h2
  -- `u` is a cycle, since `t - 1` is injective on chains
  have hu' : IsCycle ℤ _ k u := by
    apply eq_zero_of_singularChainMap_deck_eq hp
    change ((singularChainMap ℤ (deck hp 1)).f ((ComplexShape.down ℕ).next k)).hom
        (((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom u) =
      ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom u
    have h3 := congrArg ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom hu
    have h4 : ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom ζ = 0 := hζ
    have h5 : ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom
        (((singularChainComplexB ℤ E).d (k + 1) k).hom ŵ) = 0 := isCycle_d ℤ k ŵ
    rw [map_sub, map_sub, map_zsmul, h4, zsmul_zero, h5, sub_zero] at h3
    have h6 := congrArg (fun g => g.hom u)
      ((singularChainMap ℤ (deck hp 1)).comm k ((ComplexShape.down ℕ).next k))
    exact h6.symm.trans (sub_eq_zero.1 h3.symm)
  refine ⟨n, hn, cycleClass ℤ _ k u, ?_⟩
  rw [homologyMap_cycleClass ℤ _ k u hu',
    ← cycleClass_sub ℤ k _ _ (isCycle_map ℤ _ k u hu') hu', ← hu,
    cycleClass_sub ℤ k _ _ (hζ.zsmul k n) (isCycle_d ℤ k ŵ), cycleClass_d, sub_zero,
    (cycleClass_zsmul _ k n ζ hζ).2]

/-- If the `k`-th rational homology of a space vanishes, then every class in its `k`-th integral
homology is killed by a nonzero integer. -/
theorem exists_zsmul_eq_zero_of_subsingleton_rat (X : Type) [TopologicalSpace X] (k : ℕ)
    (hX : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)))
    (y : (singularChainComplexB ℤ X).homology k) : ∃ n : ℤ, n ≠ 0 ∧ n • y = 0 := by
  obtain ⟨n, hn, h⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero
    (z := (singularHomologyEquivB X k ℤ).symm y) (Subsingleton.elim _ _)
  refine ⟨n, hn, ?_⟩
  have h1 := congrArg (singularHomologyEquivB X k ℤ) h
  rwa [map_zsmul, map_zero, LinearEquiv.apply_symm_apply] at h1

include hp in
/-- **Classes fixed by the deck transformation are torsion.**  If the `(k + 1)`-st rational
homology of the base of an infinite cyclic covering vanishes, then a class in the `k`-th
integral homology of the covering space that is fixed by the map induced by the deck
transformation `y ↦ 1 +ᵥ y` is killed by a nonzero integer. -/
theorem exists_zsmul_eq_zero_of_vadd_eq_of_subsingleton_rat (k : ℕ)
    (hY : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom z = z) :
    ∃ n : ℤ, n ≠ 0 ∧ n • z = 0 := by
  obtain ⟨n, hn, h⟩ := exists_smul_eq_zero_of_homologyMap_deck_eq hp k
    (exists_zsmul_eq_zero_of_subsingleton_rat Y (k + 1) hY) (singularHomologyEquivB E k ℤ z)
    ((singularHomologyEquivB_map k ℤ (deck hp 1) z).symm.trans
      (congrArg (singularHomologyEquivB E k ℤ) hz))
  refine ⟨n, hn, (singularHomologyEquivB E k ℤ).injective ?_⟩
  rw [map_zsmul, map_zero]
  exact h

include hp in
/-- **The deck transformation on homology, up to integral multiples.**  If the `k`-th rational
homology of the base of an infinite cyclic covering vanishes, then every class `z` in the `k`-th
integral homology of the covering space has a nonzero integral multiple of the form
`t z' - z'`, where `t` is induced by the deck transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_vadd_sub_eq_zsmul_of_subsingleton_rat (k : ℕ)
    (hY : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ z', (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom
          ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom z' - z' = n • z := by
  obtain ⟨n, hn, w, hw⟩ := exists_homologyMap_deck_sub_eq_smul hp k
    (exists_zsmul_eq_zero_of_subsingleton_rat Y k hY) (singularHomologyEquivB E k ℤ z)
  refine ⟨n, hn, (singularHomologyEquivB E k ℤ).symm w,
    (singularHomologyEquivB E k ℤ).injective ?_⟩
  have h1 := singularHomologyEquivB_map k ℤ (deck hp 1) ((singularHomologyEquivB E k ℤ).symm w)
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [map_sub, LinearEquiv.apply_symm_apply, map_zsmul, ← hw]
  exact congrArg (· - w) h1

include hp in
/-- **The deck transformation fixes no rational class.**  If the `(k + 1)`-st rational homology
of the base of an infinite cyclic covering vanishes, then a class in the `k`-th rational
homology of the covering space that is fixed by the map induced by the deck transformation
`y ↦ 1 +ᵥ y` is zero. -/
theorem eq_zero_of_vadd_eq_of_subsingleton_rat (k : ℕ)
    (hY : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)))
    (v : ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))
    (hv : (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom v = v) :
    v = 0 := by
  have hnat := singularHomologyIntToRat_map k
    (⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩ : C(E, E))
  obtain ⟨n, hn, m, hm⟩ := exists_int_smul_eq_singularHomologyIntToRat v
  -- `t m - m` vanishes rationally, hence is killed by a nonzero integer `n'`
  have h1 : singularHomologyIntToRat E k
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom m - m) =
      0 := by
    rw [map_sub, hnat, ← hm, map_smul, hv, sub_self]
  obtain ⟨n', hn', h2⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero h1
  -- so `n' • m` is fixed by `t`, and is killed by a nonzero integer `n''`
  have h3 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom (n' • m) =
      n' • m := by
    rw [zsmul_sub, sub_eq_zero] at h2
    rw [map_zsmul]
    exact h2
  obtain ⟨n'', hn'', h4⟩ := exists_zsmul_eq_zero_of_vadd_eq_of_subsingleton_rat hp k hY _ h3
  have h5 := congrArg (singularHomologyIntToRat E k) h4
  rw [map_zsmul, map_zsmul, map_zero, ← hm, ← Int.cast_smul_eq_zsmul ℚ n',
    ← Int.cast_smul_eq_zsmul ℚ n'', smul_smul, smul_smul] at h5
  exact (smul_eq_zero.1 h5).resolve_left (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hn'')
    (Int.cast_ne_zero.2 hn')) (Int.cast_ne_zero.2 hn))

include hp in
/-- **The deck transformation on rational homology.**  If the `k`-th rational homology of the
base of an infinite cyclic covering vanishes, then every class `v` in the `k`-th rational
homology of the covering space is of the form `t v' - v'`, where `t` is induced by the deck
transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_vadd_sub_eq_of_subsingleton_rat (k : ℕ)
    (hY : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)))
    (v : ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of E)) :
    ∃ v', (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom v' - v' =
      v := by
  have hnat := singularHomologyIntToRat_map k
    (⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩ : C(E, E))
  obtain ⟨n, hn, m, hm⟩ := exists_int_smul_eq_singularHomologyIntToRat v
  obtain ⟨n', hn', m', hm'⟩ := exists_vadd_sub_eq_zsmul_of_subsingleton_rat hp k hY m
  have h := congrArg (singularHomologyIntToRat E k) hm'
  rw [map_sub, hnat, map_zsmul, ← hm, ← Int.cast_smul_eq_zsmul ℚ n', smul_smul] at h
  refine ⟨((n' : ℚ) * (n : ℚ))⁻¹ • singularHomologyIntToRat E k m', ?_⟩
  rw [map_smul, ← smul_sub, h, smul_smul, inv_mul_cancel₀ (mul_ne_zero (Int.cast_ne_zero.2 hn')
    (Int.cast_ne_zero.2 hn)), one_smul]

include hp in
/-- **The Wang sequence over a base with the rational homology of a circle.**  Let `p : E → Y`
be a quotient covering map for an action of the integers on a path connected space `E`, and
suppose that the first integral homology of `Y` is infinite cyclic.  Let `k ≥ 1` be a degree
such that the `(k + 1)`-st rational homology of `Y` vanishes, and also the `k`-th if `k ≥ 2`.
Then the map `t - 1` is bijective on the `k`-th rational homology of `E`, where `t` is induced
by the deck transformation `y ↦ 1 +ᵥ y`. -/
theorem bijective_vadd_sub_rat_of_subsingleton_rat [PathConnectedSpace E]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ)) {k : ℕ} (hk : 1 ≤ k)
    (h₂ : 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)))
    (h₃ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y))) :
    Function.Bijective fun z : ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of E) =>
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom z - z := by
  constructor
  · intro v w hvw
    refine sub_eq_zero.1 (eq_zero_of_vadd_eq_of_subsingleton_rat hp k h₃ _ ?_)
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.1 hvw
  · intro v
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      -- in degree one the integral homology of the base is known
      have hnat := singularHomologyIntToRat_map 1
        (⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩ : C(E, E))
      obtain ⟨n, hn, m, hm⟩ := exists_int_smul_eq_singularHomologyIntToRat v
      obtain ⟨m', rfl⟩ := exists_vadd_sub_eq_of_addEquiv_int hp h₁ m
      refine ⟨(n : ℚ)⁻¹ • singularHomologyIntToRat E 1 m', ?_⟩
      change (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom
            ((n : ℚ)⁻¹ • singularHomologyIntToRat E 1 m') -
          (n : ℚ)⁻¹ • singularHomologyIntToRat E 1 m' = v
      rw [map_sub, hnat] at hm
      rw [map_smul, ← smul_sub, ← hm, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hn),
        one_smul]
    · exact exists_vadd_sub_eq_of_subsingleton_rat hp k (h₂ h) v

include hp in
/-- **Finite dimension of the rational homology of an infinite cyclic covering of a rational
homology circle.**  Let `p : E → Y` be a quotient covering map for an action of the integers on
a path connected space `E`, and suppose that the first integral homology of `Y` is infinite
cyclic.  Let `k` be a degree such that, if `k ≥ 2`, the `k`-th rational homology of `Y`
vanishes.  If the `k`-th integral homology of `E` is shift finitely generated, that is,
generated by finitely many classes under the map induced by the deck transformation
`y ↦ 1 +ᵥ y` and its inverse, then the `k`-th rational homology of `E` is finite
dimensional. -/
theorem finite_homology_rat_of_subsingleton_rat [PathConnectedSpace E]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ)) (k : ℕ)
    (h₂ : 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)))
    (hfg : (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y,
          hp.continuous_const_vadd 1⟩)).hom.toAddMonoidHom) :
    Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- in degree zero the homology of a path connected space is the coefficient module
    have : Finite (ZerothHomotopy E) := Finite.of_subsingleton
    exact Module.Finite.equiv
      (singularHomologyZeroLinearEquiv (ModuleCat.of ℚ ℚ) E).symm
  · refine Module.Finite.of_isShiftFG_of_forall_exists_zsmul_eq_sub
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).mapIso
        (Alexander.deckIso hp 1)).toLinearEquiv.bijective hfg ?_
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).mapIso
        (Alexander.deckIso hp 1)).toLinearEquiv
      (singularHomologyIntToRat E k)
      (singularHomologyIntToRat_map k
        (⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩ : C(E, E)))
      exists_int_smul_eq_singularHomologyIntToRat
      (fun m hm => exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero hm)
    intro x
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      obtain ⟨y, hy⟩ := exists_vadd_sub_eq_of_addEquiv_int hp h₁ x
      exact ⟨1, one_ne_zero, y, hy.trans (one_zsmul x).symm⟩
    · exact exists_vadd_sub_eq_zsmul_of_subsingleton_rat hp k (h₂ h) x

end CyclicCovering
