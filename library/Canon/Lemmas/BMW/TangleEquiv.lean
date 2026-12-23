import Canon.Lemmas.BMW.TangleGenerated
import Canon.Lemmas.BMW.TangleInjective
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The theorem of Morton and Wassermann for all invertible parameters

Over the generic ring the map from the algebra of generators and relations to the algebra of
tangles is an isomorphism.  Here it is carried to every commutative ring in which `λ` and `z` are
units and `λ⁻¹ - λ = z (δ - 1)`, for at least one strand: `δ` need not be a unit.

## Main results

* `KauffmanTangleAlgebra.exists_algHom`: maps out of the tangle algebra by a change of rings.
* `BWMAlgebra.toTangle_bijective`: the map of Morton and Wassermann is bijective.
-/

open Diagram Diagram.Sliced

namespace KauffmanTangleAlgebra

variable {S : Type*} [CommRing S] {lam' : Sˣ} {δ' z' : S} {n : ℕ}
variable {R : Type*} [CommRing R] {lam : Rˣ} {δ z : R} {A : Type*} [Ring A] [Algebra R A]

/-- A ring map from the tangle algebra over another ring gives a map of algebras with the same
values on tangles, as soon as the parameters have the same images. -/
theorem exists_algHom (ψ : KauffmanTangleAlgebra S lam' δ' z' n →+* A)
    (hlam : ψ (algebraMap S _ lam') = algebraMap R A lam)
    (hδ : ψ (algebraMap S _ δ') = algebraMap R A δ)
    (hz : ψ (algebraMap S _ z') = algebraMap R A z) :
    ∃ Ψ : KauffmanTangleAlgebra R lam δ z n →ₐ[R] A,
      ∀ T, Ψ (mk lam δ z T) = ψ (mk lam' δ' z' T) := by
  have hlam' : ψ (algebraMap S _ ((lam'⁻¹ : Sˣ) : S)) = algebraMap R A ((lam⁻¹ : Rˣ) : R) := by
    refine left_inv_eq_right_inv (a := ψ (algebraMap S _ (lam' : S))) ?_ ?_
    · rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    · rw [hlam, ← map_mul, Units.mul_inv, map_one]
  let ρ := MonoidAlgebra.lift R A (StripTangle n)
    ((ψ : KauffmanTangleAlgebra S lam' δ' z' n →* A).comp (mk lam' δ' z'))
  have hd : ∀ {w : List (List Elementary)} (hw : IsSliced w n n),
      ρ (diagram R hw) = ψ (mk lam' δ' z' (StripTangle.mk w hw)) :=
    fun hw => MonoidAlgebra.lift_of _ _
  refine ⟨RingQuot.liftAlgHom R ⟨ρ, ?_⟩, fun T =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)⟩
  rintro x y ⟨u, v, l, r, ⟨hp, hm, he, hi, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ |
    ⟨hk, hc, rfl, rfl⟩⟩
  · simp only [map_sub, map_smul, hd]
    rw [← map_sub, mk_skein _ _ _ _ rfl rfl rfl rfl hp hm he hi, Algebra.smul_def, map_mul, hz,
      ← Algebra.smul_def, map_sub]
  · simp only [map_smul, hd]
    rw [mk_curl_pos _ _ _ _ rfl rfl hk hc, Algebra.smul_def, map_mul, hlam', ← Algebra.smul_def]
  · simp only [map_smul, hd]
    rw [mk_curl_neg _ _ _ _ rfl rfl hk hc, Algebra.smul_def, map_mul, hlam, ← Algebra.smul_def]
  · simp only [map_smul, hd]
    rw [mk_loop _ _ _ _ rfl rfl hk hc, Algebra.smul_def, map_mul, hδ, ← Algebra.smul_def]

end KauffmanTangleAlgebra

namespace BWMAlgebra

variable {S : Type*} [CommRing S] {lam' : Sˣ} {δ' z' : S}
variable {R : Type*} [CommRing R] {lam : Rˣ} {δ z : R}

/-- A ring map that preserves the parameters gives a map of the algebras of generators and
relations that preserves the generators. -/
theorem exists_ringHom_map (f : S →+* R) (hlam : Units.map (f : S →* R) lam' = lam)
    (hδ : f δ' = δ) (hz : f z' = z) (n : ℕ) :
    ∃ φ : BWMAlgebra S lam' δ' z' n →+* BWMAlgebra R lam δ z n,
      (∀ s, φ (algebraMap S _ s) = algebraMap R _ (f s)) ∧
      (∀ i : Fin (n - 1), φ (g lam' δ' z' i : BWMAlgebra S lam' δ' z' n) =
        (g lam δ z i : BWMAlgebra R lam δ z n)) ∧
      ∀ i : Fin (n - 1), φ (e lam' δ' z' i) = e lam δ z i := by
  let _ : Algebra S (BWMAlgebra R lam δ z n) :=
    ((algebraMap R (BWMAlgebra R lam δ z n)).comp f).toAlgebra'
      fun s x => Algebra.commutes (f s) x
  have hs : ∀ (s : S) (x : BWMAlgebra R lam δ z n), s • x = f s • x := fun s x => by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have hl : f (lam' : S) = lam := congrArg Units.val hlam
  have hl' : f ((lam'⁻¹ : Sˣ) : S) = ((lam⁻¹ : Rˣ) : R) := by
    rw [← hlam, ← map_inv]; rfl
  have hr := relations lam δ z (n := n)
  have hR : Relations lam' δ' z' (g lam δ z (n := n)) (e lam δ z) :=
    { e_mul_e := fun i => by rw [hs, hδ]; exact hr.e_mul_e i
      braid := hr.braid
      g_comm := hr.g_comm
      g_e_comm := hr.g_e_comm
      e_comm := hr.e_comm
      e_e_e := hr.e_e_e
      g_g_e := hr.g_g_e
      e_g_g := hr.e_g_g
      skein := fun i => by rw [hs, hz]; exact hr.skein i
      g_mul_e := fun i => by rw [hs, hl']; exact hr.g_mul_e i
      e_mul_g := fun i => by rw [hs, hl']; exact hr.e_mul_g i
      e_g_e := fun i k h => by rw [hs, hl]; exact hr.e_g_e i k h }
  exact ⟨(lift hR).toRingHom, fun s => (lift hR).commutes s, fun i => lift_g hR i,
    fun i => lift_e hR i⟩

/-- If the map of Morton and Wassermann is bijective over one ring, then it is injective over
another one whose algebra of generators and relations embeds in an algebra where the generators
and the parameters of both rings agree. -/
theorem toTangle_injective_of_bijective {n : ℕ} {A : Type*} [Ring A] [Algebra R A]
    (hb : Function.Bijective (toTangle lam' δ' z' n)) (φ : BWMAlgebra S lam' δ' z' n →+* A)
    (φ' : BWMAlgebra R lam δ z n →ₐ[R] A) (hφ' : Function.Injective φ')
    (hlam : φ (algebraMap S _ lam') = algebraMap R A lam)
    (hδ : φ (algebraMap S _ δ') = algebraMap R A δ)
    (hz : φ (algebraMap S _ z') = algebraMap R A z)
    (hg : ∀ i : Fin (n - 1), φ (g lam' δ' z' i : BWMAlgebra S lam' δ' z' n) =
      φ' (g lam δ z i : BWMAlgebra R lam δ z n))
    (he : ∀ i : Fin (n - 1), φ (e lam' δ' z' i) = φ' (e lam δ z i)) :
    Function.Injective (toTangle lam δ z n) := by
  let E := AlgEquiv.ofBijective (toTangle lam' δ' z' n) hb
  have hE : ∀ s, φ (E.symm (algebraMap S _ s)) = φ (algebraMap S _ s) := fun s => by
    rw [E.symm.commutes]
  obtain ⟨Ψ, hΨ⟩ := KauffmanTangleAlgebra.exists_algHom (lam := lam) (δ := δ) (z := z)
    (φ.comp E.symm.toRingEquiv.toRingHom) ((hE _).trans hlam) ((hE _).trans hδ) ((hE _).trans hz)
  have h : Ψ.comp (toTangle lam δ z n) = φ' := by
    refine algHom_ext (fun i => ?_) (fun i => ?_)
    · rw [AlgHom.comp_apply, toTangle_g, ← hg]
      refine (hΨ _).trans (congrArg φ (E.symm_apply_eq.2 ?_))
      exact (toTangle_g _ _ _ _ i).symm
    · rw [AlgHom.comp_apply, toTangle_e, ← he]
      refine (hΨ _).trans (congrArg φ (E.symm_apply_eq.2 ?_))
      exact (toTangle_e _ _ _ _ i).symm
  refine Function.Injective.of_comp (f := Ψ) ?_
  rw [← h] at hφ'
  exact hφ'

/-- The map of Morton and Wassermann is injective over a ring that embeds in a field with a square
root of `-1`, if `z` is a unit and the free loop is not zero. -/
theorem toTangle_injective_of_injective {K : Type*} [Field K] (f : R →+* K)
    (hf : Function.Injective f) (j : Kˣ) (hj : (j : K) * j = -1) (z : Rˣ)
    (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) (h0 : δ ≠ 0) (n : ℕ) :
    Function.Injective (toTangle lam δ (z : R) n) := by
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, Units.map (f : R →* K) lam = j⁻¹ * a :=
    ⟨j * Units.map (f : R →* K) lam, by rw [inv_mul_cancel_left]⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Kˣ, Units.map (f : R →* K) z = j⁻¹ * z₀ :=
    ⟨j * Units.map (f : R →* K) z, by rw [inv_mul_cancel_left]⟩
  have hl : f (lam : R) = ((j⁻¹ * a : Kˣ) : K) := congrArg Units.val ha
  have hz : f (z : R) = ((j⁻¹ * z₀ : Kˣ) : K) := congrArg Units.val hz₀
  have hj0 := j.ne_zero
  have ha0 := a.ne_zero
  have hz0 := z₀.ne_zero
  have hf0 : f δ ≠ 0 := fun h' => h0 (hf (h'.trans (map_zero f).symm))
  have hK : (f lam)⁻¹ - f lam = f z * (f δ - 1) := by
    rw [← map_one f, ← map_sub, ← map_mul, ← h, map_sub, map_units_inv]
  have hδ : f δ = -BMWAlgebraB.delta a z₀ := by
    rw [BMWAlgebraB.delta]
    rw [hl, hz] at hK
    simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hK ⊢
    field_simp at hK ⊢
    linear_combination hj - hK
  obtain ⟨F, hFl, hFd, hFz⟩ := GenericRing.exists_ringHom (Units.map (f : R →* K) lam)
    (.mk0 (f δ) hf0) (f z) (by rw [Units.val_inv_eq_inv_val]; exact hK)
  obtain ⟨φ, hφ, hφg, hφe⟩ := exists_ringHom_plus (lam := GenericRing.lam)
    (δ := (GenericRing.delta : GenericRing)) (z := GenericRing.z) n F a z₀ j hj
    (Units.ext (hFl.trans hl)) (hFd.trans hδ) (hFz.trans hz)
  obtain ⟨φ', hφ', hφg', hφe'⟩ := exists_ringHom_plus n f a z₀ j hj ha hδ hz
  let _ : Algebra R (BMWAlgebraB K a z₀ n) :=
    ((algebraMap K (BMWAlgebraB K a z₀ n)).comp f).toAlgebra'
      fun r x => Algebra.commutes (f r) x
  refine toTangle_injective_of_bijective
    ⟨toTangle_injective n, toTangle_surjective _ _ _ n GenericRing.delta.isUnit⟩ φ
    (⟨φ', hφ'⟩ : BWMAlgebra R lam δ z n →ₐ[R] BMWAlgebraB K a z₀ n) ?_
    ((hφ _).trans (congrArg _ hFl)) ((hφ _).trans (congrArg _ hFd))
    ((hφ _).trans (congrArg _ hFz)) (fun i => (hφg i).trans (hφg' i).symm)
    (fun i => (hφe i).trans (hφe' i).symm)
  refine (injective_iff_map_eq_zero φ').2 fun x hx => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    ((span_normalWord_eq_top lam δ (z : R) n).ge (Submodule.mem_top (x := x)))
  choose u hu using exists_map_normalWord n φ' hj hφg' hφe'
  simp only [map_sum, Algebra.smul_def, map_mul, hφ', hu] at hx
  simp only [← Algebra.smul_def, smul_smul] at hx
  refine Finset.sum_eq_zero fun s _ => ?_
  have h := Fintype.linearIndependent_iff.1 (BMWAlgebraB.linearIndependent_normalWord a z₀ n)
    _ hx s
  rw [hf ((Units.mul_left_eq_zero (u s)).1 h |>.trans (map_zero f).symm), zero_smul]

universe u in
/-- A domain embeds in a field with a square root of `-1`. -/
theorem exists_field_mul_self_eq_neg_one (D : Type u) [CommRing D] [IsDomain D] :
    ∃ (K : Type u) (_ : Field K) (f : D →+* K) (j : Kˣ),
      Function.Injective f ∧ (j : K) * j = -1 := by
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (FractionRing D)) two_pos
  refine ⟨_, inferInstance, (algebraMap (FractionRing D) (AlgebraicClosure (FractionRing D))).comp
    (algebraMap D (FractionRing D)), Units.mkOfMulEqOne j (-j) (by linear_combination -hj),
    (algebraMap (FractionRing D) _).injective.comp (IsFractionRing.injective D _),
    (sq j).symm.trans hj⟩

open LaurentPolynomial in
/-- There is a domain with units `l`, `x` which a ring map takes to any two given units of `R`, and
with an element `d ≠ 0` for which `l⁻¹ - l = x (d - 1)`: the ring of Laurent polynomials over the
integers in two variables. -/
theorem exists_generic_domain (R : Type*) [CommRing R] :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (l x : Dˣ) (d : D),
      ((l⁻¹ : Dˣ) : D) - l = x * (d - 1) ∧ d ≠ 0 ∧
        ∀ a b : Rˣ, ∃ e : D →+* R, Units.map (e : D →* R) l = a ∧ Units.map (e : D →* R) x = b := by
  let l := ((isUnit_T 1).map (C : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹][T;T⁻¹])).unit
  let x : ℤ[T;T⁻¹][T;T⁻¹]ˣ := (isUnit_T 1).unit
  let e₁ : ℤ[T;T⁻¹][T;T⁻¹] →+* ℤ := eval₂ (eval₂ (RingHom.id ℤ) 1) 1
  have hl : Units.map (e₁ : _ →* ℤ) l = 1 := Units.ext (by simp [e₁, l])
  refine ⟨_, inferInstance, inferInstance, l, x, 1 + ((x⁻¹ : _ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
    (((l⁻¹ : _ˣ) : _) - (l : _)), ?_, fun h => ?_, fun a b =>
    ⟨eval₂ (eval₂ (Int.castRingHom R) a) b, Units.ext (by simp [l]), Units.ext (by simp [x])⟩⟩
  · rw [add_sub_cancel_left, Units.mul_inv_cancel_left]
  · have hl' : Units.map (e₁ : _ →* ℤ) l⁻¹ = 1 := by rw [map_inv, hl, inv_one]
    have he := congrArg e₁ h
    rw [map_add, map_mul, map_sub, map_one, map_zero,
      show e₁ ((l⁻¹ : _ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = 1 from congrArg Units.val hl',
      show e₁ l = 1 from congrArg Units.val hl, sub_self, mul_zero, add_zero] at he
    exact one_ne_zero he

/-- **The theorem of Morton and Wassermann** over every commutative ring in which `λ` and `z` are
units, for at least one strand: the algebra of generators and relations is the algebra of
tangles. -/
theorem toTangle_bijective (z : Rˣ) (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) {n : ℕ}
    (hn : 1 ≤ n) : Function.Bijective (toTangle lam δ (z : R) n) := by
  refine ⟨?_, toTangle_surjective_of_pos _ _ _ hn⟩
  obtain ⟨D, _, _, l, x, d, hd, h0, hD⟩ := exists_generic_domain R
  obtain ⟨K, _, f, j, hf, hj⟩ := exists_field_mul_self_eq_neg_one D
  obtain ⟨e, rfl, rfl⟩ := hD lam z
  have hδ : e d = δ := by
    have he := congrArg e hd
    rw [map_sub, map_mul, map_sub, map_one] at he
    exact sub_left_injective
      ((Units.map (e : D →* R) x).isUnit.mul_left_cancel (he.symm.trans h))
  obtain ⟨φ, hφ, hφg, hφe⟩ := exists_ringHom_map e rfl hδ rfl n
  exact toTangle_injective_of_bijective ⟨toTangle_injective_of_injective f hf j hj x hd h0 n,
    toTangle_surjective_of_pos _ _ _ hn⟩ φ (AlgHom.id R _) Function.injective_id (hφ _)
    ((hφ _).trans (congrArg _ hδ)) (hφ _) hφg hφe

end BWMAlgebra
