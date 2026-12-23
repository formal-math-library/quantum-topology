/-
The strong Kirby colours of a simple Lie algebra at the level one.
-/
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.ColourExpansion
import Canon.Lemmas.QuantumInvariant.LevelOneSimple

/-!
# Strong Kirby colours at `v = 1`

At `v = 1` the invariant of a coloured link is the product of the dimensions of its colours
(Proposition 8.3 of Habiro and Lê), so all invariance conditions on a colour `Ω` hold there and
only the non-degeneracy remains.  Hence `WRT.Lie.IsStrongKirbyColor` should hold at the level `1`
exactly for the colours `∑ Ω μ • V_μ` of a simple Lie algebra whose dimension `∑ Ω μ dim V_μ` at
`v = 1` is not zero: this is `Checks.KirbyColours.isStrongKirbyColor_one_iff`.

The coefficients of a colour are Laurent polynomials in `v` over the complex numbers.  So the
values at `v = 1` are taken in the ring of the rational functions without a pole there.
-/

open scoped Manifold
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT WRT.Lie

namespace Checks.KirbyColours

/-- The rational functions without a pole at `ζ` form a ring, on which the evaluation at `ζ` is a
homomorphism. -/
theorem exists_evalHom (ζ : ℂ) : ∃ (R : Subring (RatFunc ℂ)) (ev : R →+* ℂ),
    (∀ x : RatFunc ℂ, x ∈ R ↔ Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0) ∧
      ∀ x : R, ev x = RatFunc.eval (RingHom.id ℂ) ζ (x : RatFunc ℂ) := by
  have hdvd : ∀ {x y z : RatFunc ℂ}, z.denom ∣ x.denom * y.denom →
      Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0 →
      Polynomial.eval₂ (RingHom.id ℂ) ζ y.denom ≠ 0 →
      Polynomial.eval₂ (RingHom.id ℂ) ζ z.denom ≠ 0 := fun hz hx hy h => by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ ζ hz h
    rw [Polynomial.eval₂_mul] at this
    exact mul_ne_zero hx hy this
  have hneg : ∀ {x : RatFunc ℂ}, Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0 →
      Polynomial.eval₂ (RingHom.id ℂ) ζ (-x).denom ≠ 0 := fun {x} hx => by
    refine hdvd (x := -1) (y := x) ?_ ?_ hx
    · rw [← neg_one_mul]
      exact RatFunc.denom_mul_dvd _ _
    · rw [show (-1 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (-1) by simp,
        RatFunc.denom_algebraMap]
      simp
  let R : Subring (RatFunc ℂ) :=
    { carrier := {x | Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0}
      mul_mem' := fun hx hy => hdvd (RatFunc.denom_mul_dvd _ _) hx hy
      one_mem' := by simp [RatFunc.denom_one]
      add_mem' := fun hx hy => hdvd (RatFunc.denom_add_dvd _ _) hx hy
      zero_mem' := by simp [RatFunc.denom_zero]
      neg_mem' := fun hx => hneg hx }
  refine ⟨R, ⟨⟨⟨fun x => RatFunc.eval (RingHom.id ℂ) ζ (x : RatFunc ℂ), RatFunc.eval_one _ _⟩,
    fun x y => RatFunc.eval_mul _ _ x.2 y.2⟩, RatFunc.eval_zero _ _,
    fun x y => RatFunc.eval_add _ _ x.2 y.2⟩, fun x => Iff.rfl, fun x => rfl⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- At `v = 1` the invariant of a closed braid is the product of the dimensions of the colours of
its components, for colours whose coefficients have no pole there. -/
theorem eval_one_braidValue_of_regular (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (κ : ReshetikhinTuraev.Component w → (I → ℤ) → RatFunc ℂ)
    (hκ : ∀ k μ, Polynomial.eval₂ (RingHom.id ℂ) 1 (κ k μ).denom ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) 1
        (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w κ) =
      ∏ k, ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (κ k (col b)) := by
  classical
  obtain ⟨R, ev, hR, hev⟩ := exists_evalHom 1
  set B := Finset.univ.image col with hB
  have hBcol : ∀ b, col b ∈ B := fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hsing : ∀ (μ : ReshetikhinTuraev.Component w → B) (k : ReshetikhinTuraev.Component w)
      (ν : I → ℤ), (if (μ k : I → ℤ) = ν then (1 : RatFunc ℂ) else 0) ∈ laurentRing ℂ :=
    fun μ k ν => by
      split_ifs
      exacts [Subring.one_mem _, Subring.zero_mem _]
  have hJ : ∀ μ : ReshetikhinTuraev.Component w → B,
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        (fun k ν => if (μ k : I → ℤ) = ν then 1 else 0) ∈ R := fun μ =>
    (hR _).2 (eval₂_denom_ne_zero_of_mem_laurentRing
      (braidValue_mem_laurentRing hρ hw₀ w _ (hsing μ)) one_ne_zero)
  have hκ' : ∀ k μ, κ k μ ∈ R := fun k μ => (hR _).2 (hκ k μ)
  have hexp := FurtherTheory.Sl2LevelThree.braidValue_eq_sum_colours (s := ratParam) ρ B hBcol
    (braiding C ratParam ρ ρ w₀) w κ
  have hcoe : braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w κ =
      ((∑ μ : ReshetikhinTuraev.Component w → B, (∏ k, (⟨κ k (μ k), hκ' _ _⟩ : R)) *
        ⟨_, hJ μ⟩ : R) : RatFunc ℂ) := by
    rw [hexp]
    push_cast
    rfl
  have hval : ∀ μ : ReshetikhinTuraev.Component w → B,
      RatFunc.eval (RingHom.id ℂ) 1 (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        fun k ν => if (μ k : I → ℤ) = ν then 1 else 0) =
      ∏ k, ∑ b, if (μ k : I → ℤ) = col b then 1 else 0 := fun μ => by
    refine (eval_one_braidValue hρ hw₀ w _ (hsing μ)).trans
      (Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_)
    split_ifs
    exacts [RatFunc.eval_one _ _, RatFunc.eval_zero _ _]
  have hterm : ∀ μ : ReshetikhinTuraev.Component w → B,
      ev ((∏ k, (⟨κ k (μ k), hκ' _ _⟩ : R)) * ⟨_, hJ μ⟩) =
        ∏ k, RatFunc.eval (RingHom.id ℂ) 1 (κ k (μ k)) *
          ∑ b, if (μ k : I → ℤ) = col b then 1 else 0 := fun μ => by
    rw [map_mul, map_prod, hev, hval, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => congrArg (· * _) (hev _)
  rw [hcoe, ← hev, map_sum, Finset.sum_congr rfl fun μ _ => hterm μ]
  rw [← Fintype.prod_sum fun (k : ReshetikhinTuraev.Component w) (μ : B) =>
    RatFunc.eval (RingHom.id ℂ) 1 (κ k μ) * ∑ b, if (μ : I → ℤ) = col b then 1 else 0]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single ⟨col b, hBcol b⟩
    (fun μ _ hμ => by rw [if_neg fun h => hμ (Subtype.ext h), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]

/-- At `v = 1` the invariant of a closed braid whose components, named by `e`, carry the colours
`κ a` is the product of their dimensions. -/
theorem colouredValue_one_of_regular (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) {n m : ℕ} (w : List (Fin (n - 1) × Bool))
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Function.Bijective e)
    (κ : Fin m → (I → ℤ) → RatFunc ℂ)
    (hκ : ∀ a μ, Polynomial.eval₂ (RingHom.id ℂ) 1 (κ a μ).denom ≠ 0) :
    colouredValue C 1 ρ col w₀ w e κ = ∏ a, ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (κ a (col b)) := by
  have h1 : ∀ a μ, (∑ a', if e a' = e a then κ a' μ else 0) = κ a μ := fun a μ => by
    rw [Finset.sum_eq_single a (fun a' _ ha' => if_neg fun h' => ha' (he.1 h'))
      (fun ha => absurd (Finset.mem_univ a) ha), if_pos rfl]
  rw [colouredValue, eval_one_braidValue_of_regular hρ hw₀ w _ fun k μ => ?_,
    ← (Equiv.ofBijective e he).prod_comp]
  · simp only [Equiv.ofBijective_apply, h1]
  · obtain ⟨a, rfl⟩ := he.2 k
    rw [h1]
    exact hκ a μ

/-- The coefficients of colours, Laurent polynomials in `v` over `ℂ`, have no pole at a level. -/
theorem regular_of_mem_coeffRing {ζ : ℂ} (hζ : ζ ≠ 0) {x : RatFunc ℂ}
    (hx : x ∈ IsStrongKirbyColor.coeffRing C) :
    Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0 := by
  obtain ⟨R, ev, hR, -⟩ := exists_evalHom ζ
  have hpow : ∀ k : ℤ, ((ratParam ^ k : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ R := fun k => by
    rw [hR, Units.val_zpow_eq_zpow_val]
    exact eval₂_denom_ne_zero_of_mem_laurentRing (zpow_mem_laurentRing k) hζ
  rw [← hR]
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact hpow _
    · rw [← zpow_neg]
      exact hpow _
  | algebraMap c =>
    rw [hR, IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ), RatFunc.denom_algebraMap]
    simp
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | mul y z _ _ hy hz => exact R.mul_mem hy hz

/-- The dimension at `v = 1` of a colour is the same in every sum of highest weight modules that
contains the modules of the colour. -/
theorem sum_eval_one_eq (hC : C.IsFiniteType) (hρ : IsHighestWeightSum C ratParam ρ col) {N' : ℕ}
    {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N') (Fin N') (RatFunc ℂ)}
    {col' : Fin N' → I → ℤ} (hρ' : IsHighestWeightSum C ratParam ρ' col')
    {Ω : (I → ℤ) → RatFunc ℂ} (h : Function.support Ω ⊆ Set.range col)
    (h' : Function.support Ω ⊆ Set.range col') :
    ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (Ω (col' b)) =
      ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (Ω (col b)) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have hfin : (Function.support Ω).Finite := (Set.finite_range col).subset h
  have hsum : ∀ {k : ℕ} (c : Fin k → I → ℤ), ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (Ω (c b)) =
      ∑ μ ∈ hfin.toFinset, (Fintype.card {b // c b = μ} : ℂ) *
        RatFunc.eval (RingHom.id ℂ) 1 (Ω μ) := fun {k} c => by
    have h1 : ∀ μ, (Fintype.card {b // c b = μ} : ℂ) * RatFunc.eval (RingHom.id ℂ) 1 (Ω μ) =
        ∑ b, if c b = μ then RatFunc.eval (RingHom.id ℂ) 1 (Ω μ) else 0 := fun μ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
    rw [Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq]
    split_ifs with hb
    · rfl
    · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hb
      rw [hb, RatFunc.eval_zero]
  rw [hsum, hsum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Set.Finite.mem_toFinset] at hμ
  rw [← eval_one_sum_K_neg_twoRho hC hρ μ, ← eval_one_sum_K_neg_twoRho hC hρ' μ]
  congr 2
  exact sum_K_neg_twoRho_eq (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX) hρ' hρ
    hw₀ (h' hμ) (h hμ)

/-- **The strong Kirby colours at the level `1`.**  Let `ρ` be a sum of highest weight modules that
contains the modules `V_μ` of the colour `Ω = ∑ Ω μ • V_μ`.  Then `Ω` is a strong Kirby colour at
`v = 1` exactly when the Lie algebra is simple, the coefficients lie in `ℂ[v, v⁻¹]`, and the
dimension of `Ω` at `v = 1`, the sum over the basis vectors `b` of `ρ` of the value of the
coefficient at the colour of `b`, is not zero. -/
theorem isStrongKirbyColor_one_iff (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) {Ω : (I → ℤ) → RatFunc ℂ}
    (hsub : Function.support Ω ⊆ Set.range col) :
    IsStrongKirbyColor C 1 Ω ↔ C.IsSimple ∧ (∀ μ, Ω μ ∈ IsStrongKirbyColor.coeffRing C) ∧
      ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (Ω (col b)) ≠ 0 := by
  classical
  have hval : ∀ {N' : ℕ}
      {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N') (Fin N') (RatFunc ℂ)} {col' : Fin N' → I → ℤ} {w₀' : List I},
      IsHighestWeightSum C ratParam ρ' col' → C.IsLongestWord w₀' →
      (∀ μ, Ω μ ∈ IsStrongKirbyColor.coeffRing C) → ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      IsStrongKirbyColor.value C 1 ρ' col' (braiding C ratParam ρ' ρ' w₀') Ω w =
        (∑ b, RatFunc.eval (RingHom.id ℂ) 1 (Ω (col' b))) ^
          Fintype.card (ReshetikhinTuraev.Component w) := fun hρ' hw₀' hΩ _ w => by
    rw [IsStrongKirbyColor.value, eval_one_braidValue_of_regular hρ' hw₀' w _ fun _ μ =>
      regular_of_mem_coeffRing one_ne_zero (hΩ μ), Finset.prod_const, Finset.card_univ]
  constructor
  · intro h
    refine ⟨h.1, h.2.2.1.2.2, fun h0 => ?_⟩
    refine (h.2.2.2 N ρ col w₀ hρ hw₀ hsub).1 ?_
    rw [hval hρ hw₀ h.2.2.1.2.2, h0, ReshetikhinTuraev.card_component_pos_kink, pow_one]
  · rintro ⟨hC, hΩ, hne⟩
    refine ⟨hC, IsOfFinOrder.one, ⟨(Set.finite_range col).subset hsub, fun μ hμ i => ?_, hΩ⟩,
      fun N' ρ' col' w₀' hρ' hw₀' hsub' => ?_⟩
    · obtain ⟨a, rfl⟩ := hsub hμ
      exact hρ.nonneg (fun n hn =>
        pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX n hn) a i
    have hne' := hne
    rw [← sum_eval_one_eq hC.1 hρ hρ' hsub hsub'] at hne'
    refine ⟨?_, ?_, fun n n' m m' w w' L L' e e' hL hL' => ?_⟩
    · rw [hval hρ' hw₀' hΩ]
      exact pow_ne_zero _ hne'
    · rw [hval hρ' hw₀' hΩ]
      exact pow_ne_zero _ hne'
    · have hm : Fintype.card (ReshetikhinTuraev.Component w) = m := by
        rw [← Fintype.card_of_bijective hL.bijective, Fintype.card_fin]
      have hm' : Fintype.card (ReshetikhinTuraev.Component w') = m' := by
        rw [← Fintype.card_of_bijective hL'.bijective, Fintype.card_fin]
      refine ⟨fun ⟨g, _⟩ => ?_, fun ⟨g, _⟩ => ?_, fun f i j β _ _ _ => ?_⟩
      · rw [hval hρ' hw₀' hΩ, hval hρ' hw₀' hΩ, hm, hm', Fin.equiv_iff_eq.1 ⟨g⟩]
      · rw [hval hρ' hw₀' hΩ, hval hρ' hw₀' hΩ, hm, hm', Fin.equiv_iff_eq.1 ⟨g⟩]
      · have hκ : ∀ (t : Fin m → I → ℤ) (a : Fin m) (μ : I → ℤ),
            Polynomial.eval₂ (RingHom.id ℂ) 1
              ((if a = j then Ω else Pi.single (t a) 1) μ).denom ≠ 0 := by
          intro t a μ
          split_ifs
          · exact regular_of_mem_coeffRing one_ne_zero (hΩ μ)
          · rw [Pi.single_apply]
            split_ifs <;> simp [RatFunc.denom_one, RatFunc.denom_zero]
        rw [colouredValue_one_of_regular hρ' hw₀' w hL.bijective _ (hκ fun a => C.toWeight (β a)),
          colouredValue_one_of_regular hρ' hw₀' w' hL'.bijective _
            fun b μ => hκ (fun a => C.toWeight (β a)) (f.symm b) μ]
        exact (Fintype.prod_equiv f.symm _ _ fun b => rfl).symm

end Checks.KirbyColours
