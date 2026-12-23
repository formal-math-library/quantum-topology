/-
The polynomial representation of the algebra on the weight lattice is faithful.
-/
import Canon.Lemmas.DAHA.TypeA.WeightLattice

/-!
# Faithfulness on the weight lattice

On the weight lattice every element is the image of a sum `∑ f_(b,w)(X) Y^b T_w` in which the
exponents of the `f_(b,w)` have total degree in `[0, N)` and every `b` has first entry `0`.  Such
an element maps a monomial into a band of `N` degrees, where `X_1 ⋯ X_N - 1` has no multiple
except zero, and the characters of these `Y^b` are different at `v = 1`.

## Main results

* `DAHA.TypeA.weightPolynomialRep_injective`: the faithfulness.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e u v : Kˣ}

/-- The exponent moved along `(1, …, 1)` to total degree in `[0, N)`. -/
def bandShift (a : Exponent n) : Exponent n := a - fun _ => (∑ j, a j) / (n + 1 : ℤ)

/-- The exponent moved along `(1, …, 1)` to first entry `0`. -/
def firstShift (b : Exponent n) : Exponent n := b - fun _ => b 0

/-- The total degree after the move lies in `[0, N)`. -/
theorem sum_bandShift (a : Exponent n) :
    0 ≤ ∑ j, bandShift a j ∧ ∑ j, bandShift a j < (n + 1 : ℤ) := by
  have h : ∑ j, bandShift a j = (∑ j, a j) % (n + 1 : ℤ) := by
    simp [bandShift, Finset.sum_sub_distrib, Int.emod_def]
  rw [h]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- The polynomial with every exponent moved into the band. -/
def bandPoly : Laurent K n →ₗ[K] Laurent K n :=
  (AddMonoidAlgebra.basis (Exponent n) K).constr K fun a => mon (bandShift a)

/-- The value of `bandPoly` on a monomial. -/
theorem bandPoly_mon (a : Exponent n) : bandPoly (mon a : Laurent K n) = mon (bandShift a) := by
  rw [bandPoly, show (mon a : Laurent K n) = AddMonoidAlgebra.basis (Exponent n) K a by simp [mon],
    Module.Basis.constr_basis]

/-- The exponents of a moved polynomial lie in the band. -/
theorem bandPoly_band (f : Laurent K n) {a : Exponent n} (ha : (bandPoly f).coeff a ≠ 0) :
    0 ≤ ∑ j, a j ∧ ∑ j, a j < (n + 1 : ℤ) := by
  classical
  by_contra hne
  refine ha ?_
  clear ha
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single x c =>
    rw [show (AddMonoidAlgebra.single x c : Laurent K n) = c • mon x by
      simp [mon, AddMonoidAlgebra.smul_single], map_smul, bandPoly_mon]
    have hx : bandShift x ≠ a := fun h => hne (h ▸ sum_bandShift x)
    simp [mon, hx]

/-! ### The image in the algebra of the weight lattice -/

/-- The anti-involution sends the product of the variables to the inverse of `π^N`. -/
theorem reverseHom_liftProd :
    Units.map ((reverseHom : ScaledAlgebra n q e v →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ) :
        ScaledAlgebra n q e v →* (ScaledAlgebra n q e v)ᵐᵒᵖ) (Words.liftProd tUnit xUnit (n + 1)) =
      opUnit (MulOpposite.op ((piUnit : (ScaledAlgebra n q e v)ˣ) ^ (n + 1))⁻¹) := by
  obtain ⟨hx, -, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  have hup : ∀ k, Words.up
      (fun i => opUnit (MulOpposite.op (tUnit i : (ScaledAlgebra n q e v)ˣ))) k =
      opUnit (MulOpposite.op (Words.down tUnit k)) := fun k => by
    induction k with
    | zero => exact (map_one opUnit).symm
    | succ k ih => rw [Words.up, ih, ← map_mul, ← MulOpposite.op_mul, Words.down]
  rw [← rels.pow_x_up le_rfl, map_pow, map_mul, Words.map_up, hx,
    show (_ ∘ tUnit) = fun i => opUnit (MulOpposite.op (tUnit i)) from funext ht, hup, ← map_mul,
    ← MulOpposite.op_mul, ← map_pow, ← MulOpposite.op_pow]
  congr 2
  rw [← inv_pow]
  congr 1
  rw [y]
  group

/-- `Y^(-1, …, -1)` is `1` on the weight lattice. -/
theorem toWeight_yLaurent_one :
    toWeight n u v (yLaurent (mon fun _ => -1)) = 1 := by
  have h : (yLaurent (mon fun _ => -1) : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) =
      (((piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) ^ (n + 1))⁻¹ :
        (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) := by
    rw [yLaurent_apply, invertVars_mon,
      show -(fun _ : Fin (n + 1) => (-1 : ℤ)) =
        fun j : Fin (n + 1) => if (j : ℕ) < n + 1 then (1 : ℤ) else 0 from
        funext fun j => by simp [Fin.is_le], ofLaurent_indicator le_rfl]
    exact congrArg (fun z => MulOpposite.unop (Units.val z)) reverseHom_liftProd
  have h1 := (toWeight_one n u v).2
  have h2 : Units.map (toWeight n u v :
      ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v) (piUnit ^ (n + 1))⁻¹ = 1 := by
    rw [map_inv, h1, inv_one]
  rw [h]
  exact congrArg Units.val h2

/-- `Y^b` depends on the weight of `b` alone. -/
theorem toWeight_yLaurent_firstShift (b : Exponent n) :
    toWeight n u v (yLaurent (mon (firstShift b))) = toWeight n u v (yLaurent (mon b)) := by
  let Φ : Exponent n → WeightAlgebra n u v := fun c => toWeight n u v (yLaurent (mon c))
  have hmul : ∀ c d, Φ (c + d) = Φ c * Φ d := fun c d => by
    simp only [Φ, ← mon_mul, map_mul]
  have hone : Φ (fun _ => -1) = 1 := toWeight_yLaurent_one
  have hm : ∀ (m : ℤ) (c : Exponent n), Φ (c + fun _ => m) = Φ c := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [← Pi.zero_def]
    | succ i ih =>
      intro c
      rw [← ih c, show (c + fun _ => (i : ℤ)) = (c + fun _ => (i : ℤ) + 1) + fun _ => -1 by
        funext j; simp only [Pi.add_apply]; ring, hmul _ fun _ => -1, hone, mul_one]
    | pred i ih =>
      intro c
      rw [show (c + fun _ => -(i : ℤ) - 1) = (c + fun _ => -(i : ℤ)) + fun _ => -1 by
        funext j; simp only [Pi.add_apply]; ring, hmul, hone, mul_one, ih]
  show Φ (firstShift b) = Φ b
  rw [show firstShift b = b + fun _ => -b 0 from sub_eq_add_neg _ _, hm]

/-- A polynomial and its move into the band have the same image. -/
theorem toWeight_bandPoly (f : Laurent K n) :
    toWeight n u v (scaledOfLaurent (bandPoly f)) = toWeight n u v (scaledOfLaurent f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single x c =>
    rw [show (AddMonoidAlgebra.single x c : Laurent K n) = c • mon x by
      simp [mon, AddMonoidAlgebra.smul_single]]
    simp only [map_smul, bandPoly_mon]
    exact congrArg (c • ·) (toWeight_mon_eq_iff.2
      ⟨(∑ j, x j) / (n + 1 : ℤ), (sub_add_cancel x _).symm⟩)

/-- Every element is the image of a normal form with polynomials in the band and first entries
`0`. -/
theorem exists_band_normalForm (z : WeightAlgebra n u v) :
    ∃ l, toWeight n u v (normalForm n _ _ v l) = z ∧
      ∀ p ∈ l.support, p.1 0 = 0 ∧
        ∀ a, (l p).coeff a ≠ 0 → 0 ≤ ∑ j, a j ∧ ∑ j, a j < (n + 1 : ℤ) := by
  classical
  obtain ⟨l, rfl⟩ := toWeight_normalForm_surjective (u := u) (v := v) z
  refine ⟨(l.mapRange bandPoly (map_zero _)).mapDomain fun p => (firstShift p.1, p.2), ?_, ?_⟩
  · induction l using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add] at *
      rw [Finsupp.mapRange_add (fun x y => map_add bandPoly x y), Finsupp.mapDomain_add,
        map_add, map_add, ha, hb]
    | single p f =>
      simp only [Finsupp.mapRange_single, Finsupp.mapDomain_single, normalForm_single, map_mul,
        toWeight_bandPoly, toWeight_yLaurent_firstShift]
  · intro p hp
    obtain ⟨p₀, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
    refine ⟨sub_self _, fun a ha => ?_⟩
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at ha
    obtain ⟨p', -, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    rw [Finsupp.single_apply] at hp'
    split_ifs at hp' with h
    · exact bandPoly_band _ hp'
    · simp at hp'

/-! ### Degrees -/

/-- A member of a degree part has no coefficient in another degree. -/
theorem sum_eq_of_mem_degreePart {f : Laurent K n} {d : ℤ} (hf : f ∈ degreePart K n d) :
    ∀ a, f.coeff a ≠ 0 → ∑ j, a j = d := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    intro a ha
    have : b = a := by
      by_contra h
      simp [mon, h] at ha
    exact this ▸ hb
  | zero => simp
  | add x y _ _ hx hy =>
    intro a ha
    by_cases h : x.coeff a = 0
    · exact hy a (by simpa [h] using ha)
    · exact hx a h
  | smul c x _ hx =>
    exact fun a ha => hx a fun h => ha (by simp [h])

/-- The inverse shift keeps the degree. -/
theorem shift_symm_mem_degreePart (q e : Kˣ) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) : (scaledShift q e).symm f ∈ degreePart K n d := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [show (scaledShift q e).symm (mon a : Laurent K n) =
      (↑(shiftScalar q e ((rotate n).symm a))⁻¹ : K) • mon ((rotate n).symm a) by
        simp [scaledShift_symm_single, shiftInvHom, mon, AddMonoidAlgebra.smul_single]]
    exact Submodule.smul_mem _ _ (mon_mem_degreePart
      ((Equiv.sum_comp (finRotate (n + 1)) a).trans ha))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- `Y^b` and the products of the `T` keep the degree. -/
theorem polynomialRep_normal_mem_degreePart (b : Exponent n) (w : List ℕ) {f : Laurent K n}
    {d : ℤ} (hf : f ∈ degreePart K n d) :
    scaledRep n q e v (yLaurent (mon b)) ((wordOperator v w).val f) ∈ degreePart K n d := by
  obtain ⟨-, hP, hT⟩ := polynomialRep_units n q e v
  let P : Subgroup (Module.End K (Laurent K n))ˣ :=
    { carrier := {W | ∀ g ∈ degreePart K n d, W.val g ∈ degreePart K n d ∧
        (W⁻¹).val g ∈ degreePart K n d}
      one_mem' := fun g hg => by simpa using hg
      mul_mem' := fun hV hW g hg =>
        ⟨(hV _ (hW g hg).1).1, by rw [mul_inv_rev]; exact (hW _ (hV g hg).2).2⟩
      inv_mem' := fun hV g hg => ⟨(hV g hg).2, by simpa using (hV g hg).1⟩ }
  have ht : ∀ i, heckeUnit v i ∈ P := fun i g hg => by
    by_cases hi : i < n
    · rw [heckeUnit_apply v hi, heckeUnit_inv_apply v hi]
      exact ⟨demazureLusztig_mem_degreePart v _ hg,
        sub_mem (demazureLusztig_mem_degreePart v _ hg) (Submodule.smul_mem _ _ hg)⟩
    · simp [heckeUnit, hi, hg]
  have hp : shiftUnit q e ∈ P := fun g hg =>
    ⟨shift_mem_degreePart q e hg, shift_symm_mem_degreePart q e hg⟩
  have hdown : ∀ k, Words.down (heckeUnit v) k ∈ P := fun k => by
    induction k with
    | zero => exact one_mem P
    | succ k ih => exact mul_mem (ht k) ih
  have hy : ∀ k, Units.map (scaledRep n q e v :
      ScaledAlgebra n q e v →* Module.End K (Laurent K n)) (y k) ∈ P := fun k => by
    induction k with
    | zero =>
      rw [y, map_mul, Words.map_down, hP, show (_ ∘ tUnit) = heckeUnit v from funext hT]
      exact mul_mem hp (hdown n)
    | succ k ih =>
      rw [y, map_mul, map_mul, map_inv, hT k]
      exact mul_mem (mul_mem (inv_mem (ht k)) ih) (inv_mem (ht k))
  let Z : Multiplicative (Exponent n) →* (Module.End K (Laurent K n))ˣ :=
    (Units.map (((scaledRep n q e v).comp yLaurent : Laurent K n →ₐ[K] _) :
      Laurent K n →* Module.End K (Laurent K n))).comp
      { toFun := fun a => ⟨mon a.toAdd, mon (-a.toAdd),
          by rw [mon_mul, add_neg_cancel, mon_zero],
          by rw [mon_mul, neg_add_cancel, mon_zero]⟩
        map_one' := Units.ext (by simp [mon_zero])
        map_mul' := fun a a' => Units.ext (by simp [mon_mul]) }
  have hZ : Multiplicative.ofAdd b ∈ P.comap Z := by
    rw [show b = ∑ j, b j • eps j from funext fun k => by simp [eps, Pi.single_apply],
      ofAdd_sum]
    refine Subgroup.prod_mem _ fun j _ => ?_
    rw [ofAdd_zsmul]
    refine zpow_mem ?_ _
    rw [Subgroup.mem_comap, show Z (Multiplicative.ofAdd (eps j)) =
      Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n)) (y j) from
      Units.ext (congrArg (scaledRep n q e v) (yLaurent_mon_eps j))]
    exact hy j
  have hw : wordOperator v w ∈ P :=
    list_prod_mem fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact ht i
  exact (hZ _ (hw f hf).1).1

/-- A multiple of `X_1 ⋯ X_N - 1` supported in `N` consecutive degrees is zero. -/
theorem eq_zero_of_band {F : Laurent K n} (hF : F ∈ weightKernel K n) {d : ℤ}
    (h : ∀ a, F.coeff a ≠ 0 → d ≤ ∑ j, a j ∧ ∑ j, a j < d + (n + 1 : ℤ)) : F = 0 := by
  classical
  obtain ⟨g, rfl⟩ := hF
  by_contra hg0
  have hg : g.coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.2 fun h0 => hg0 ?_
    rw [show g = 0 from AddMonoidAlgebra.ext h0, map_zero]
  have hco : ∀ a : Exponent n, (LinearMap.mulLeft (Laurent K n) (mon (fun _ => 1) - 1) g).coeff a =
      g.coeff (a - fun _ => 1) - g.coeff a := fun a => by
    simp [LinearMap.mulLeft_apply, sub_mul, mon, AddMonoidAlgebra.coeff_single_mul_apply,
      neg_add_eq_sub]
  obtain ⟨a, ha, hmax⟩ := g.coeff.support.exists_max_image (fun a => ∑ j, a j) hg
  obtain ⟨b, hb, hmin⟩ := g.coeff.support.exists_min_image (fun a => ∑ j, a j) hg
  have hlow := h b (by
    rw [hco]
    have h0 : g.coeff (b - fun _ => 1) = 0 := by
      by_contra h0
      have := hmin _ (Finsupp.mem_support_iff.2 h0)
      simp [Finset.sum_sub_distrib] at this
      omega
    rw [h0, zero_sub, neg_ne_zero]
    exact Finsupp.mem_support_iff.1 hb)
  have hhigh := h (a + fun _ => 1) (by
    rw [hco, add_sub_cancel_right]
    have h0 : g.coeff (a + fun _ => 1) = 0 := by
      by_contra h0
      have := hmax _ (Finsupp.mem_support_iff.2 h0)
      simp [Finset.sum_add_distrib] at this
      omega
    rw [h0, sub_zero]
    exact Finsupp.mem_support_iff.1 ha)
  have := hmin a ha
  simp [Finset.sum_add_distrib] at hhigh this
  omega

/-- **The polynomial representation on the weight lattice is faithful** for `q = u^(2N)`, with
`u`, `v` the two variables. -/
theorem weightPolynomialRep_injective {u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) (n : ℕ) :
    Function.Injective (weightPolynomialRep n u v) := by
  classical
  set K := FractionRing (MvPolynomial (Fin 2) ℚ)
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨l, rfl, hl⟩ := exists_band_normalForm z
  rw [show weightPolynomialRep n u v (toWeight n u v _) = preWeightRep n u v _ from
    RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _] at hz
  set ρ := scaledRep n (u ^ (2 * (n + 1))) (u ^ 2) v
  set G : Laurent K n →ₗ[K] Laurent K n := ρ (normalForm n _ _ v l)
  have hG : ∀ g, G g = ∑ p ∈ l.support,
      l p * ρ (yLaurent (mon p.1)) ((wordOperator v p.2.1).val g) := fun g => by
    simp only [G, normalForm, Finsupp.lsum_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, ρ, map_mul,
      Module.End.mul_apply, polynomialRep_ofLaurent, polynomialRep_wordElem]
  have hker : ∀ g, G g ∈ weightKernel K n := fun g => by
    have h := LinearMap.congr_fun hz (Submodule.Quotient.mk g : WeightLaurent K n)
    rw [LinearMap.zero_apply] at h
    exact (Submodule.Quotient.mk_eq_zero (weightIdeal K n)).1 h
  have hzero : G = 0 := by
    refine (AddMonoidAlgebra.basis (Exponent n) K).ext fun x => ?_
    rw [LinearMap.zero_apply]
    refine eq_zero_of_band (hker _) (d := ∑ j, x j) fun a ha => ?_
    rw [hG, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at ha
    obtain ⟨p, hp, hpa⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hF := sum_eq_of_mem_degreePart (polynomialRep_normal_mem_degreePart
      (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v) p.1 p.2.1
      (f := AddMonoidAlgebra.basis (Exponent n) K x) (d := ∑ j, x j)
      (by rw [AddMonoidAlgebra.basis_apply]; exact mon_mem_degreePart rfl))
    obtain ⟨c, hc, c', hc', rfl⟩ := Finset.mem_add.1
      (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hpa))
    have h1 := (hl p hp).2 c (Finsupp.mem_support_iff.1 hc)
    have h2 := hF c' (Finsupp.mem_support_iff.1 hc')
    simp only [Pi.add_apply, Finset.sum_add_distrib, h2]
    omega
  have hq := hasValueAtOne_zpow (u := u ^ (2 * (n + 1))) (X 0 ^ (2 * (n + 1)))
    (by rw [Units.val_pow_eq_pow_val, hu, map_pow]) (by simp [substOne])
  have he := hasValueAtOne_zpow (u := u ^ 2) (X 0 ^ 2)
    (by rw [Units.val_pow_eq_pow_val, hu, map_pow]) (by simp [substOne])
  have hspec : ∀ w : List ℕ, SpecializesAtOne (K := K) (n := n) (wordOperator v w).val
      (wordOperator (1 : Kˣ) w).val := fun w => by
    induction w with
    | nil => exact fun _ _ h => h
    | cons i w ih => exact (specializesAtOne_heckeUnit hv i).1.mul ih
  have key := eq_zero_of_sum_normalForm_eq_zero hv hq he l.support (fun p => p.1)
    (fun p => wordPerm n p.2.1)
    (fun p _ p' _ h => Prod.ext (Prod.ext_iff.1 h).1
      (Subtype.ext (wordPerm_injOn le_rfl p.2.2 p'.2.2 (Prod.ext_iff.1 h).2)))
    (fun p => (wordOperator v p.2.1).val) (fun p => (wordOperator (1 : Kˣ) p.2.1).val)
    (fun p _ => hspec _) (fun p _ b => wordOperator_one_mon _ b) l
    (fun p hp p' hp' h => by
      have hexp : ∀ k, (∑ j, p.1 j) - (n + 1 : ℤ) * p.1 k =
          (∑ j, p'.1 j) - (n + 1 : ℤ) * p'.1 k := fun k => by
        have h' := h (eps k)
        simp only [translationChar_mon, Units.val_inj, eps, Pi.single_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← zpow_natCast, ← zpow_mul,
          ← zpow_add] at h'
        have hm : u ^ ((2 : ℤ) * (∑ j, p.1 j) + ((2 * (n + 1) : ℕ) : ℤ) * -p.1 k -
            ((2 : ℤ) * (∑ j, p'.1 j) + ((2 * (n + 1) : ℕ) : ℤ) * -p'.1 k)) = 1 := by
          rw [zpow_sub, mul_inv_eq_one]
          simpa using h'
        have := ((independentParameters_variables hu hv).eq_zero (b := 0) (by simpa using hm)).1
        linarith
      have h0 := hexp 0
      rw [(hl p hp).1, (hl p' hp').1] at h0
      funext k
      have hk := hexp k
      exact mul_left_cancel₀ (show (n + 1 : ℤ) ≠ 0 by omega) (by linarith))
    fun g => by
      have := (hG g).symm.trans (LinearMap.congr_fun hzero g)
      simpa using this
  have hl0 : l = 0 := Finsupp.ext fun p => by
    by_contra hp
    exact hp (key p (Finsupp.mem_support_iff.2 hp))
  rw [hl0, map_zero, map_zero]

end DAHA.TypeA
