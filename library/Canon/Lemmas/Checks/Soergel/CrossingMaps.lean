import Canon.Lemmas.Checks.Soergel.ComplexEquivalence
import Canon.Lemmas.Soergel.BottSamelson

/-!
# The polynomial ring, the bimodules `B_i` and the maps between them

* The complex `Soergel.regular` is the unit of the tensor product of complexes of graded bimodules,
  and it is the only unit (`Checks.SoergelComplexes.nonempty_iso_regular`).
* The bimodule `B_i` consists of the pairs of polynomials `(u, v)` with `u - v` divisible by
  `x_i - x_(i+1)`: the functions on the union of the diagonal and the graph of the transposition
  (`Checks.SoergelComplexes.mem_range_pairMap_iff`).
* The maps `B_i → R(1)` and `R(-1) → B_i` of degree zero are the multiples of the multiplication and
  of `1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)`.  So over a field any map that is not zero gives the complexes of
  Elias and Hogancamp for the two crossings (`Checks.SoergelComplexes.nonempty_cone_iso_positiveEH`,
  `Checks.SoergelComplexes.nonempty_cone_iso_negativeEH`).
-/

open CategoryTheory MvPolynomial Soergel TensorProduct

noncomputable section

namespace Checks.SoergelComplexes

section Unit

variable {k : Type} [CommRing k] {n : ℕ}

/-- A bijective bimodule map of degree zero that respects the differentials is an isomorphism of
complexes of graded bimodules. -/
def isoOfEquiv {M N : BimoduleComplex k n} (e : M.carrier ≃ₗ[k] N.carrier)
    (he : BimoduleComplex.IsBimodHom M N 0 0 e.toLinearMap) (hd : ∀ m, e (M.d m) = N.d (e m)) :
    (⟨M⟩ : BigradedComplex k n) ≅ ⟨N⟩ :=
  BigradedComplex.isoMk (M := ⟨M⟩) (N := ⟨N⟩) e he.xl he.xr
    (fun a b m => ⟨fun hm => by simpa using he.mem a b m hm, fun hm => by
      simpa using (BimoduleComplex.IsBimodHom.symm e he).mem a b _ hm⟩) hd

/-- The polynomial ring is a left unit of the tensor product. -/
def leftUnitIso (M : BimoduleComplex k n) :
    (⟨M⟩ : BigradedComplex k n) ≅ ⟨(regular k n).tensor M⟩ :=
  isoOfEquiv (BimoduleComplex.leftUnitEquiv M) (BimoduleComplex.leftUnitEquiv_isBimodHom M)
    (BimoduleComplex.leftUnitEquiv_d M)

/-- The polynomial ring is a right unit of the tensor product. -/
def rightUnitIso (M : BimoduleComplex k n) :
    (⟨M⟩ : BigradedComplex k n) ≅ ⟨M.tensor (regular k n)⟩ :=
  isoOfEquiv (BimoduleComplex.rightUnitEquiv M) (BimoduleComplex.rightUnitEquiv_isBimodHom M)
    (BimoduleComplex.rightUnitEquiv_d M)

/-- A complex of graded bimodules that is a left unit of the tensor product is the polynomial
ring. -/
theorem nonempty_iso_regular {U : BimoduleComplex k n}
    (hU : ∀ M : BimoduleComplex k n, Nonempty ((⟨U.tensor M⟩ : BigradedComplex k n) ≅ ⟨M⟩)) :
    Nonempty ((⟨U⟩ : BigradedComplex k n) ≅ ⟨regular k n⟩) :=
  (hU (regular k n)).map (rightUnitIso U).trans

end Unit

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

open Soergel.Crossing in
/-- The map `B_i → R` that sends `f ⊗ g` to the product of `f` and the transposed polynomial
`s_i(g)`. -/
def twistedMul : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k :=
  mulMap k n i - LinearMap.mulLeft k (X (lo n i) - X (hi n i)) ∘ₗ nu k n i

/-- The twisted multiplication by means of the divided difference operator. -/
theorem twistedMul_apply
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    twistedMul k n i t = mulMap k n i t - (X (lo n i) - X (hi n i)) * Crossing.nu k n i t :=
  rfl

/-- The twisted multiplication sends `f ⊗ g` to `f s_i(g)`. -/
theorem twistedMul_tmul (f g : MvPolynomial (Fin n) k) :
    twistedMul k n i (f ⊗ₜ[invariants k n i] g) = f * swapVar k n i g := by
  have h : (X (lo n i) - X (hi n i)) * demazure (lo n i) (hi n i) g = g - swapVar k n i g :=
    demazure_spec (lo n i) (hi n i) g
  rw [twistedMul_apply, mulMap_tmul, Crossing.nu_tmul]
  linear_combination -f * h

/-- An element `f ⊗ g` of `B_i` as the pair of the polynomials `f g` and `f s_i(g)`. -/
def pairMap : (soergel k n i).carrier →ₗ[k] MvPolynomial (Fin n) k × MvPolynomial (Fin n) k :=
  (mulMap k n i).prod (twistedMul k n i)

/-- An element of `B_i` is determined by its pair of polynomials. -/
theorem pairMap_injective : Function.Injective (pairMap k n i) := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
  have h1 : mulMap k n i t = 0 := congrArg Prod.fst ht
  have h2 : mulMap k n i t - (X (lo n i) - X (hi n i)) * Crossing.nu k n i t = 0 :=
    congrArg Prod.snd ht
  have h3 : Crossing.nu k n i t = 0 := (isRegular_X_sub_X (Crossing.lo_ne_hi n i)).left (by
    change (X (lo n i) - X (hi n i)) * _ = (X (lo n i) - X (hi n i)) * 0
    linear_combination h1 - h2)
  refine (Crossing.eq_incl_mulMap_sub k n i t).trans ?_
  rw [h1, h3, map_zero, mul_zero, sub_zero]
  rfl

/-- The pairs of polynomials that belong to `B_i` are those that agree where the two variables
agree. -/
theorem mem_range_pairMap_iff (u v : MvPolynomial (Fin n) k) :
    (u, v) ∈ LinearMap.range (pairMap k n i) ↔ X (lo n i) - X (hi n i) ∣ u - v := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : mulMap k n i t = u := congrArg Prod.fst ht
    have h2 : mulMap k n i t - (X (lo n i) - X (hi n i)) * Crossing.nu k n i t = v :=
      congrArg Prod.snd ht
    exact ⟨Crossing.nu k n i t, by linear_combination h2 - h1⟩
  · rintro ⟨h, hh⟩
    have h0 (f : MvPolynomial (Fin n) k) : Crossing.nu k n i (Crossing.incl k n i f) = 0 := by
      rw [Crossing.incl_apply, Crossing.nu_tmul, demazure_one (Crossing.lo_ne_hi n i), mul_zero]
    have h1 : mulMap k n i (Crossing.incl k n i u -
        Crossing.xi k n i (lo n i) * Crossing.incl k n i h) = u := by
      rw [map_sub, Crossing.mulMap_incl, Crossing.mulMap_xi_mul, sub_zero]
    have h2 : Crossing.nu k n i (Crossing.incl k n i u -
        Crossing.xi k n i (lo n i) * Crossing.incl k n i h) = h := by
      rw [map_sub, h0, Crossing.nu_xi_mul, h0, Crossing.mulMap_incl, mul_zero, zero_sub, zero_sub,
        neg_neg]
    refine ⟨Crossing.incl k n i u - Crossing.xi k n i (lo n i) * Crossing.incl k n i h,
      Prod.ext h1 ((twistedMul_apply k n i _).trans ?_)⟩
    rw [h1, h2, ← hh, sub_sub_cancel]

/-- The product with `f ⊗ g`, on the pairs of polynomials. -/
theorem pairMap_tmul_mul (f g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    pairMap k n i ((f ⊗ₜ[invariants k n i] g * t :
      MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) =
      (f * g * mulMap k n i t, f * swapVar k n i g * twistedMul k n i t) := by
  refine Prod.ext ((mulMap_mul k n i _ t).trans (congrArg (· * _) (mulMap_tmul k n i f g))) ?_
  change twistedMul k n i _ = f * swapVar k n i g * twistedMul k n i t
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, twistedMul_tmul, twistedMul_tmul, map_mul]
    ring
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- The variables act on the pairs of polynomials by multiplication from the left, and from the
right by multiplication that is twisted by the transposition on the second polynomial. -/
theorem pairMap_xl_xr (j : Fin n) (t : (soergel k n i).carrier) :
    pairMap k n i ((soergel k n i).xl j t) =
        (X j * (pairMap k n i t).1, X j * (pairMap k n i t).2) ∧
      pairMap k n i ((soergel k n i).xr j t) =
        (X j * (pairMap k n i t).1, swapVar k n i (X j) * (pairMap k n i t).2) := by
  refine ⟨(pairMap_tmul_mul k n i (X j) 1 t).trans ?_, (pairMap_tmul_mul k n i 1 (X j) t).trans ?_⟩
  · rw [map_one, mul_one]
    rfl
  · rw [one_mul, one_mul]
    rfl

/-- An element of `B_i` has degree `a` if its two polynomials have degree `a + 1`. -/
theorem mem_soergel_piece_iff (a : ℤ) (t : (soergel k n i).carrier) :
    t ∈ (soergel k n i).piece a 0 ↔
      (pairMap k n i t).1 ∈ polyPiece k n (a + 1) ∧
        (pairMap k n i t).2 ∈ polyPiece k n (a + 1) := by
  rw [Crossing.soergel_piece_zero]
  change t ∈ soergelPiece k n i (a + 1) ↔ mulMap k n i t ∈ _ ∧
    mulMap k n i t - (X (lo n i) - X (hi n i)) * Crossing.nu k n i t ∈ _
  have hX : (X (lo n i) - X (hi n i) : MvPolynomial (Fin n) k) ∈ polyPiece k n 2 :=
    sub_mem (X_mem_polyPiece k n _) (X_mem_polyPiece k n _)
  constructor
  · intro ht
    have h := mul_mem_polyPiece k n _ _ _ _ hX (Crossing.nu_mem k n i ht)
    rw [add_sub_cancel] at h
    exact ⟨Crossing.mulMap_mem_polyPiece k n i ht,
      sub_mem (Crossing.mulMap_mem_polyPiece k n i ht) h⟩
  · rintro ⟨h1, h2⟩
    have h3 : Crossing.nu k n i t ∈ polyPiece k n (a + 1 - 2) :=
      Crossing.mem_polyPiece_of_X_sub_X_mul_mem k n (Crossing.lo_ne_hi n i) (by
        have h := sub_mem h1 h2
        rwa [sub_sub_cancel] at h)
    have h4 := X_mul_mem_polyPiece k n (lo n i) _ _ h3
    rw [sub_add_cancel] at h4
    have h5 : Crossing.nu k n i t ⊗ₜ[invariants k n i] X (lo n i) ∈ soergelPiece k n i (a + 1) :=
      Submodule.subset_span ⟨a + 1 - 2, _, _, h3, by
        rw [sub_sub_cancel]
        exact X_mem_polyPiece k n _, rfl⟩
    rw [Crossing.eq_incl_mulMap_sub k n i t, Crossing.xi, Crossing.incl_apply k n i
      (Crossing.nu k n i t), sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, mul_one]
    exact sub_mem (Crossing.incl_mem k n i h1) (sub_mem (Crossing.incl_mem k n i h4) h5)

/-- A polynomial of degree zero is constant. -/
theorem exists_eq_C {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n 0) : ∃ c : k, f = C c := by
  refine ⟨coeff 0 f, MvPolynomial.ext _ _ fun d => ?_⟩
  rw [coeff_C]
  split_ifs with hd
  · rw [hd]
  · by_contra hne
    have h : Finsupp.weight (fun _ : Fin n => (2 : ℤ)) d = 0 := hf hne
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_mul] at h
    have h1 : ∑ j ∈ d.support, d j = 0 := by
      exact_mod_cast (mul_eq_zero.mp h).resolve_right two_ne_zero
    refine hd (Finsupp.ext fun j => ?_).symm
    by_contra hj
    exact hj (Finset.sum_eq_zero_iff.mp h1 j (Finsupp.mem_support_iff.mpr hj))

/-- Every map of graded bimodules from `B_i` to `R(1)` is a multiple of the multiplication. -/
theorem exists_eq_smul_mulMap
    (φ : (soergel k n i).carrier →ₗ[k] ((regular k n).shift (-1) 1).carrier)
    (hφ : (soergel k n i).IsHom ((regular k n).shift (-1) 1) 1 φ) :
    ∃ c : k, φ = c • mulMap k n i := by
  let ψ : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k := φ
  have hl (j : Fin n) (f g : MvPolynomial (Fin n) k) :
      ψ ((f * X j) ⊗ₜ[invariants k n i] g) = ψ (f ⊗ₜ[invariants k n i] g) * X j := by
    have h := LinearMap.congr_fun (hφ.1 j) (f ⊗ₜ[invariants k n i] g)
    change ψ (X j ⊗ₜ[invariants k n i] 1 * f ⊗ₜ[invariants k n i] g) = X j * ψ _ at h
    rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, mul_comm (X j) (ψ _)] at h
  have hr (j : Fin n) (f g : MvPolynomial (Fin n) k) :
      ψ (f ⊗ₜ[invariants k n i] (g * X j)) = ψ (f ⊗ₜ[invariants k n i] g) * X j := by
    have h := LinearMap.congr_fun (hφ.2.1 j) (f ⊗ₜ[invariants k n i] g)
    change ψ (1 ⊗ₜ[invariants k n i] X j * f ⊗ₜ[invariants k n i] g) = X j * ψ _ at h
    rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, mul_comm (X j) (ψ _)] at h
  have h0 : Crossing.incl k n i 1 ∈ (soergel k n i).piece (-1) 0 := by
    rw [Crossing.soergel_piece_zero, neg_add_cancel]
    exact Crossing.incl_mem k n i (one_mem_polyPiece k n)
  have h1 : ψ (1 ⊗ₜ[invariants k n i] 1) ∈ (regular k n).piece (-1 - -1) (0 + 1 - 1) :=
    hφ.2.2 _ _ _ h0
  rw [sub_self, zero_add, sub_self, regular_piece_zero] at h1
  obtain ⟨c, hc⟩ := exists_eq_C k n h1
  have hg (f g : MvPolynomial (Fin n) k) :
      ψ (f ⊗ₜ[invariants k n i] g) = ψ (f ⊗ₜ[invariants k n i] 1) * g := by
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [← mul_one (C a), ← smul_eq_C_mul, tmul_smul, map_smul, smul_eq_C_mul, smul_eq_C_mul,
        mul_one, mul_comm]
    | add p q hp hq => rw [tmul_add, map_add, hp, hq, mul_add]
    | mul_X p j hp => rw [hr, hp, mul_assoc]
  have hf (f : MvPolynomial (Fin n) k) :
      ψ (f ⊗ₜ[invariants k n i] 1) = ψ (1 ⊗ₜ[invariants k n i] 1) * f := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [← mul_one (C a), ← smul_eq_C_mul, ← smul_tmul', map_smul, smul_eq_C_mul, smul_eq_C_mul,
        mul_one, mul_comm]
    | add p q hp hq => rw [add_tmul, map_add, hp, hq, mul_add]
    | mul_X p j hp => rw [hl, hp, mul_assoc]
  refine ⟨c, show ψ = c • mulMap k n i from LinearMap.ext fun t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul f g => rw [LinearMap.smul_apply, mulMap_tmul, hg, hf, hc, smul_eq_C_mul, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Every map of graded bimodules from `R(-1)` to `B_i` is a multiple of the map that sends `1` to
`x_i ⊗ 1 - 1 ⊗ x_(i+1)`. -/
theorem exists_eq_smul_unitMap
    (φ : ((regular k n).shift 1 (-1)).carrier →ₗ[k] (soergel k n i).carrier)
    (hφ : ((regular k n).shift 1 (-1)).IsHom (soergel k n i) 1 φ) :
    ∃ c : k, φ = c • unitMap k n i := by
  let ψ : MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k := φ
  have hl (j : Fin n) (f : MvPolynomial (Fin n) k) :
      ψ (X j * f) = X j ⊗ₜ[invariants k n i] 1 * ψ f := LinearMap.congr_fun (hφ.1 j) f
  have hr (j : Fin n) (f : MvPolynomial (Fin n) k) :
      ψ (X j * f) = 1 ⊗ₜ[invariants k n i] X j * ψ f := LinearMap.congr_fun (hφ.2.1 j) f
  have h1 : unitMap k n i (Crossing.nu k n i (ψ 1)) = ψ 1 :=
    Crossing.unitMap_nu_of_xi_mul_eq_zero k n i (by
      rw [Crossing.xi, sub_mul, ← hl, ← hr, sub_self])
  have h2 : ψ 1 ∈ soergelPiece k n i 2 := by
    have h := hφ.2.2 1 (-1) (BimoduleComplex.ofPoly 1) (by
      change _ ∈ (regular k n).piece (1 - 1) (-1 - -1)
      rw [sub_self, sub_self]
      exact BimoduleComplex.ofPoly_one_mem_piece)
    rwa [neg_add_cancel, Crossing.soergel_piece_zero, one_add_one_eq_two] at h
  obtain ⟨c, hc⟩ := exists_eq_C k n (sub_self (2 : ℤ) ▸ Crossing.nu_mem k n i h2)
  refine ⟨c, show ψ = c • unitMap k n i from LinearMap.ext fun f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, map_smul, ← h1, hc, ← mul_one (C c),
      ← smul_eq_C_mul, map_smul, LinearMap.smul_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [mul_comm, hl, hp, LinearMap.smul_apply, LinearMap.smul_apply, unitMap_X_mul,
      mul_smul_comm]

variable {k n} in
/-- The complex `(A → B)` does not change if the map is multiplied by a unit. -/
def coneIsoOfUnit {A B : BimoduleComplex k n} {f g : A.carrier →ₗ[k] B.carrier}
    {hf : A.IsHom B 1 f} {hd : B.d ∘ₗ f + f ∘ₗ A.d = 0} {hg : A.IsHom B 1 g}
    {hd' : B.d ∘ₗ g + g ∘ₗ A.d = 0} (c : kˣ) (h : f = (c : k) • g) :
    (⟨BimoduleComplex.cone A B f hf hd⟩ : BigradedComplex k n) ≅
      ⟨BimoduleComplex.cone A B g hg hd'⟩ :=
  BigradedComplex.isoMk (M := ⟨BimoduleComplex.cone A B f hf hd⟩)
    (N := ⟨BimoduleComplex.cone A B g hg hd'⟩)
    ((LinearEquiv.refl k A.carrier).prodCongr (LinearEquiv.smulOfUnit c⁻¹))
    (fun i m => Prod.ext rfl (map_smul (B.xl i) _ m.2).symm)
    (fun i m => Prod.ext rfl (map_smul (B.xr i) _ m.2).symm)
    (fun a b m => and_congr_right fun _ => (Submodule.smul_mem_iff_of_isUnit _ c⁻¹.isUnit).symm)
    fun m => Prod.ext rfl (by
      change c⁻¹ • (f m.1 + B.d m.2) = g m.1 + B.d (c⁻¹ • m.2)
      rw [h, smul_add, LinearMap.smul_apply, ← Units.smul_def, inv_smul_smul, Units.smul_def,
        Units.smul_def, map_smul])

/-- Over a field, any map of graded bimodules from `B_i` to `R(1)` that is not zero gives the
complex of the crossing `σ_i`. -/
theorem nonempty_cone_iso_positiveEH {K : Type} [Field K] {n : ℕ} (i : Fin (n - 1))
    {φ : (soergel K n i).carrier →ₗ[K] ((regular K n).shift (-1) 1).carrier}
    (hφ : (soergel K n i).IsHom ((regular K n).shift (-1) 1) 1 φ)
    (hd : ((regular K n).shift (-1) 1).d ∘ₗ φ + φ ∘ₗ (soergel K n i).d = 0) (h0 : φ ≠ 0) :
    Nonempty ((⟨BimoduleComplex.cone _ _ φ hφ hd⟩ : BigradedComplex K n) ≅ ⟨positiveEH K n i⟩) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_mulMap K n i φ hφ
  have hc0 : c ≠ 0 := fun h => h0 (by rw [hc, h, zero_smul]; rfl)
  exact ⟨coneIsoOfUnit (Units.mk0 c hc0) hc⟩

/-- Over a field, any map of graded bimodules from `R(-1)` to `B_i` that is not zero gives the
complex of the inverse crossing `σ_i⁻¹`. -/
theorem nonempty_cone_iso_negativeEH {K : Type} [Field K] {n : ℕ} (i : Fin (n - 1))
    {φ : ((regular K n).shift 1 (-1)).carrier →ₗ[K] (soergel K n i).carrier}
    (hφ : ((regular K n).shift 1 (-1)).IsHom (soergel K n i) 1 φ)
    (hd : (soergel K n i).d ∘ₗ φ + φ ∘ₗ ((regular K n).shift 1 (-1)).d = 0) (h0 : φ ≠ 0) :
    Nonempty ((⟨BimoduleComplex.cone _ _ φ hφ hd⟩ : BigradedComplex K n) ≅ ⟨negativeEH K n i⟩) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_unitMap K n i φ hφ
  have hc0 : c ≠ 0 := fun h => h0 (by rw [hc, h, zero_smul]; rfl)
  exact ⟨coneIsoOfUnit (Units.mk0 c hc0) hc⟩

end Checks.SoergelComplexes
