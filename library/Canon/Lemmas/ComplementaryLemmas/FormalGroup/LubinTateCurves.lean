import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LubinTateModule

/-!
# The curves of the Lubin–Tate formal `A`-module with given Witt coordinates

Let `A` be a discrete valuation ring with finite residue field of `q` elements, and let `F` be the
Lubin–Tate formal `A`-module. For every `A`-algebra `B` a sequence `b` in `B` gives a curve of `F`
over `B`, naturally in `B`. If `B ⊂ L` for a `K`-algebra `L`, the logarithm carries it to
`Σ π⁻ⁿ wₙ(b) t^{qⁿ}`.
-/

noncomputable section

open MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule RamifiedWitt

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Tuples over `B ⊂ L` with the same image under `f` are equal. -/
theorem eq_of_map_subst_eq {B L : Type*} [CommRing B] [CommRing L] [Algebra B L] {m : ℕ}
    {f : Fin m → MvPowerSeries (Fin m) L} (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hinj : Function.Injective (algebraMap B L)) {γ δ : Fin m → PowerSeries B}
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hδ : ∀ j, PowerSeries.constantCoeff (δ j) = 0)
    (h : ∀ i, (f i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (γ j)) =
      (f i).subst fun j ↦ PowerSeries.map (algebraMap B L) (δ j)) : γ = δ := by
  have h0 {γ : Fin m → PowerSeries B} (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (j : Fin m) :
      MvPowerSeries.constantCoeff (PowerSeries.map (algebraMap B L) (γ j)) = 0 := by
    change PowerSeries.constantCoeff _ = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ, map_zero]
  have := eq_of_subst_eq hf (h0 hγ) (h0 hδ) h
  refine funext fun i ↦ PowerSeries.ext fun n ↦ hinj ?_
  rw [← PowerSeries.coeff_map, congrFun this i, PowerSeries.coeff_map]

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K] {π : A} {q : ℕ}
  (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)

/-- The curve with the coordinates `b`. -/
def wittCurve {B : Type*} [CommRing B] [Algebra A B] (b : ℕ → B) : PowerSeries B :=
  PowerSeries.map (MvPolynomial.aeval b : MvPolynomial ℕ A →ₐ[A] B)
    (exists_wittCurve K hπ hcard hq MvPolynomial.X).choose

/-- The Lubin–Tate formal `A`-module over `B`. -/
def lubinTateModule (B : Type*) [CommRing B] [Algebra A B] : MvFormalAModule A B 1 :=
  mapModule (exists_lubinTateModule K hπ hcard hq).choose (Algebra.ofId A B)

section Algebra

variable {B : Type*} [CommRing B] [Algebra A B]

/-- The curve with the coordinates `b` has no constant term. -/
theorem constantCoeff_wittCurve (b : ℕ → B) :
    PowerSeries.constantCoeff (wittCurve K hπ hcard hq b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, wittCurve, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (exists_wittCurve K hπ hcard hq MvPolynomial.X).choose_spec.1, map_zero]

/-- The image of the curve with the coordinates `b` has no constant term. -/
theorem constantCoeff_map_wittCurve {L : Type*} [CommRing L] (φ : B →+* L) (b : ℕ → B) :
    MvPowerSeries.constantCoeff (PowerSeries.map φ (wittCurve K hπ hcard hq b)) = 0 := by
  change PowerSeries.constantCoeff _ = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wittCurve, map_zero]

/-- The curve with the coordinates `b` is natural. -/
theorem map_wittCurve {B' : Type*} [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (b : ℕ → B) :
    PowerSeries.map (φ : B →+* B') (wittCurve K hπ hcard hq b) =
      wittCurve K hπ hcard hq fun n ↦ φ (b n) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [wittCurve, wittCurve, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact MvPolynomial.comp_aeval_apply b φ _

variable {L : Type*} [CommRing L] [Algebra A L] [Algebra B L] [Algebra K L] [IsScalarTower A B L]
  [IsScalarTower A K L]

/-- The logarithm of the Lubin–Tate formal `A`-module over `B ⊂ L`. -/
theorem isLogarithm_lubinTateModule :
    (lubinTateModule K hπ hcard hq B).toInfiniteDimFormalAModule.IsLogarithm
      (lubinTateLogMap K π q L) :=
  isLogarithm_map (exists_lubinTateModule K hπ hcard hq).choose_spec (ψ := algebraMap A B)
    (ρ := IsScalarTower.toAlgHom A K L) (fun a ↦ by
      rw [← IsScalarTower.algebraMap_apply A B L]
      exact (IsScalarTower.algebraMap_apply A K L a).symm) (fun _ ↦ rfl) fun _ _ ↦ rfl

/-- The image of the curve with the coordinates `b` under the logarithm. -/
theorem subst_wittCurve (b : ℕ → B) (j : Fin 1) : (lubinTateLogMap K π q L j).subst
    (fun _ : Fin 1 ↦ PowerSeries.map (algebraMap B L) (wittCurve K hπ hcard hq b)) =
      ghostSeries Unit (algebraMap K L (algebraMap A K π)⁻¹) q fun n ↦
        algebraMap B L (ghost (algebraMap A B π) q b n) := by
  obtain ⟨h0, h1⟩ := (exists_wittCurve K hπ hcard hq (σ := ℕ) MvPolynomial.X).choose_spec
  have h := congrArg (MvPowerSeries.map (specialise K (algebraMap B L) b)) (h1 j)
  have hs : HasSubst fun _ : Fin 1 ↦ PowerSeries.map (algebraMap _ (MvPolynomial ℕ K))
      (exists_wittCurve K hπ hcard hq (σ := ℕ) MvPolynomial.X).choose :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by
      change PowerSeries.constantCoeff _ = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  have hC (c : K) : specialise K (algebraMap B L) b (algebraMap K _ c) = algebraMap K L c :=
    specialise_C _ _ _
  have hlog : MvPowerSeries.map (specialise K (algebraMap B L) b)
      (lubinTateLogMap K π q (MvPolynomial ℕ K) j) = lubinTateLogMap K π q L j :=
    MvPowerSeries.ext fun n ↦ by
      rw [coeff_map, coeff_map, coeff_map, hC]
  have hcurve : MvPowerSeries.map (specialise K (algebraMap B L) b)
      (PowerSeries.map (algebraMap _ (MvPolynomial ℕ K))
        (exists_wittCurve K hπ hcard hq (σ := ℕ) MvPolynomial.X).choose) =
      PowerSeries.map (algebraMap B L) (wittCurve K hπ hcard hq b) :=
    PowerSeries.ext fun n ↦ specialise_map (K := K) b _
  have hghost (n : ℕ) : specialise K (algebraMap B L) b (algebraMap _ (MvPolynomial ℕ K)
      (ghost (MvPolynomial.C π) q MvPolynomial.X n)) =
        algebraMap B L (ghost (algebraMap A B π) q b n) := by
    refine (specialise_map (K := K) b _).trans (congrArg _ ?_)
    simp only [ghost, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  rw [map_subst hs, hlog, hcurve, map_ghostSeries, hC] at h
  simp only [hghost] at h
  exact h

end Algebra

section Operations

variable {B : Type*} [CommRing B] [Algebra A B]

/-- A curve with given ghost components over a ring of polynomials. -/
theorem wittCurve_eq {σ : Type*} (c : ℕ → MvPolynomial σ A) {γ : PowerSeries (MvPolynomial σ A)}
    (hγ : PowerSeries.constantCoeff γ = 0)
    (h : ∀ j, (lubinTateLogMap K π q (MvPolynomial σ K) j).subst
      (fun _ : Fin 1 ↦ PowerSeries.map (algebraMap _ (MvPolynomial σ K)) γ) =
        ghostSeries Unit (algebraMap K _ (algebraMap A K π)⁻¹) q fun n ↦
          algebraMap _ (MvPolynomial σ K) (ghost (MvPolynomial.C π) q c n)) :
    γ = wittCurve K hπ hcard hq c :=
  congrFun (eq_of_map_subst_eq (f := lubinTateLogMap K π q (MvPolynomial σ K)) (γ := fun _ ↦ γ)
    (δ := fun _ ↦ wittCurve K hπ hcard hq c)
    (fun j ↦ modEqDegree_map_X _ (modEqDegree_two_lubinTateLog K π hq j))
    (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K)) (fun _ ↦ hγ)
    (fun _ ↦ constantCoeff_wittCurve K hπ hcard hq c)
    fun j ↦ (h j).trans (subst_wittCurve K hπ hcard hq c j).symm) 0

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] in
/-- The ghost components of `0, c₀, c₁, …`. -/
theorem ghost_shift (hq : q ≠ 0) (ϖ : B) (c : ℕ → B) (n : ℕ) :
    ghost ϖ q (fun k ↦ if k = 0 then 0 else c (k - 1)) n =
      if n = 0 then 0 else ϖ * ghost ϖ q c (n - 1) := by
  cases n with
  | zero => simp [ghost]
  | succ n =>
    rw [ghost, ghost, Finset.sum_range_succ', Finset.mul_sum]
    simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.add_sub_add_right,
      zero_pow (pow_ne_zero _ hq), mul_zero, add_zero, pow_succ', mul_assoc]

/-- The curve with the coordinates `0, b₀, b₁, …`. -/
theorem expand_wittCurve (b : ℕ → B) : PowerSeries.expand q (by omega) (wittCurve K hπ hcard hq b) =
    wittCurve K hπ hcard hq fun n ↦ if n = 0 then 0 else b (n - 1) := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.expand q (by omega)
      (wittCurve K hπ hcard hq fun n ↦ (MvPolynomial.X (b n) : MvPolynomial B A))) = 0 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_wittCurve]
  have h := wittCurve_eq K hπ hcard hq
    (fun n ↦ if n = 0 then 0 else (MvPolynomial.X (b (n - 1)) : MvPolynomial B A)) h0 fun j ↦ ?_
  · have := congrArg (PowerSeries.map ((MvPolynomial.aeval id : MvPolynomial B A →ₐ[A] B) :
      MvPolynomial B A →+* B)) h
    rw [PowerSeries.map_expand, map_wittCurve, map_wittCurve] at this
    simp only [apply_ite (MvPolynomial.aeval id : MvPolynomial B A →ₐ[A] B), map_zero,
      MvPolynomial.aeval_X, id] at this
    exact this
  · have hs : HasSubst fun _ : Fin 1 ↦ PowerSeries.map (algebraMap _ (MvPolynomial B K))
        (wittCurve K hπ hcard hq fun n ↦ (MvPolynomial.X (b n) : MvPolynomial B A)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_map_wittCurve K hπ hcard hq _ _
    simp only [PowerSeries.map_expand]
    refine (expand_subst q (by omega) hs).symm.trans ?_
    rw [subst_wittCurve]
    refine (expand_ghostSeries hq _ (algebraMap_inv_mul K hπ B)).trans
      (congrArg _ (funext fun n ↦ ?_))
    refine Eq.trans ?_ (congrArg (algebraMap _ _) (ghost_shift (by omega) (MvPolynomial.C π)
      (fun n ↦ (MvPolynomial.X (b n) : MvPolynomial B A)) n)).symm
    rw [apply_ite (algebraMap _ _), map_zero, map_mul]
    rfl

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [Algebra A B] in
/-- Base change of `γ(ct)`. -/
theorem map_rescale {B' : Type*} [CommRing B'] (φ : B →+* B') (c : B) (γ : PowerSeries B) :
    PowerSeries.map φ (PowerSeries.rescale c γ) =
      PowerSeries.rescale (φ c) (PowerSeries.map φ γ) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, map_mul,
      map_pow, PowerSeries.coeff_map]

omit [Algebra A B] [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)]
  [CommRing A] in
/-- Substitution and `t ↦ ct`. -/
theorem rescale_subst {ι : Type*} {γ : ι → PowerSeries B} (hγ : HasSubst γ)
    (f : MvPowerSeries ι B) (c : B) :
    PowerSeries.rescale c (f.subst γ) = f.subst fun j ↦ PowerSeries.rescale c (γ j) := by
  simp only [PowerSeries.rescale_eq, MvPowerSeries.rescale_eq_subst]
  exact subst_comp_subst_apply hγ (HasSubst.smul_X _) f

/-- The curve with the coordinates `c^{qⁿ} bₙ`. -/
theorem rescale_wittCurve (c : B) (b : ℕ → B) :
    PowerSeries.rescale c (wittCurve K hπ hcard hq b) =
      wittCurve K hπ hcard hq fun n ↦ c ^ q ^ n * b n := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.rescale (MvPolynomial.X c)
      (wittCurve K hπ hcard hq fun n ↦ (MvPolynomial.X (b n) : MvPolynomial B A))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wittCurve, mul_zero]
  have h := wittCurve_eq K hπ hcard hq
    (fun n ↦ MvPolynomial.X c ^ q ^ n * (MvPolynomial.X (b n) : MvPolynomial B A)) h0 fun j ↦ ?_
  · have := congrArg (PowerSeries.map ((MvPolynomial.aeval id : MvPolynomial B A →ₐ[A] B) :
      MvPolynomial B A →+* B)) h
    rw [map_rescale, map_wittCurve, map_wittCurve] at this
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, id, RingHom.coe_coe] at this
    exact this
  · have hs : HasSubst fun _ : Fin 1 ↦ PowerSeries.map (algebraMap _ (MvPolynomial B K))
        (wittCurve K hπ hcard hq fun n ↦ (MvPolynomial.X (b n) : MvPolynomial B A)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_map_wittCurve K hπ hcard hq _ _
    simp only [map_rescale]
    rw [← rescale_subst hs, subst_wittCurve, rescale_ghostSeries]
    refine congrArg _ (funext fun n ↦ ?_)
    rw [ghost_pow_mul, map_mul, map_pow]
    rfl

/-- The linear coefficient of the curve with the coordinates `b` is `b₀`. -/
theorem coeff_one_wittCurve (b : ℕ → B) :
    PowerSeries.coeff 1 (wittCurve K hπ hcard hq b) = b 0 := by
  have h (c : ℕ → MvPolynomial B A) : PowerSeries.coeff 1 (wittCurve K hπ hcard hq c) = c 0 := by
    have hinj := MvPolynomial.map_injective (σ := B) _ (FaithfulSMul.algebraMap_injective A K)
    have h1 := modEqDegree_two_subst (modEqDegree_map_X (algebraMap K (MvPolynomial B K))
      (modEqDegree_two_lubinTateLog K π hq 0)) (φ := fun _ : Fin 1 ↦ PowerSeries.map
        (algebraMap _ (MvPolynomial B K)) (wittCurve K hπ hcard hq c))
      (fun _ ↦ constantCoeff_map_wittCurve K hπ hcard hq _ _) (Finsupp.single () 1)
      (by rw [Finsupp.degree_single]; omega)
    rw [subst_wittCurve, coeff_ghostSeries_pow (n := Finsupp.single () 1) _ hq _ (k := 0)
      ((Finsupp.single_eq_same ..).trans (pow_zero q).symm), pow_zero, one_mul] at h1
    refine hinj ((PowerSeries.coeff_map _ _ _).symm.trans (h1.symm.trans (congrArg _ ?_)))
    simp [ghost]
  have h2 := congrArg (MvPolynomial.aeval id : MvPolynomial B A →ₐ[A] B)
    (h fun n ↦ MvPolynomial.X (b n))
  rw [MvPolynomial.aeval_X] at h2
  refine Eq.trans ?_ h2
  have h3 := congrArg (PowerSeries.coeff 1) (map_wittCurve K hπ hcard hq
    (MvPolynomial.aeval id : MvPolynomial B A →ₐ[A] B) fun n ↦ MvPolynomial.X (b n))
  simp only [MvPolynomial.aeval_X, id] at h3
  rw [← h3, PowerSeries.coeff_map]
  rfl

/-- A curve determines its coordinates. -/
theorem eq_zero_of_wittCurve_eq_zero {b : ℕ → B} (h : wittCurve K hπ hcard hq b = 0) (n : ℕ) :
    b n = 0 := by
  induction n generalizing b with
  | zero => rw [← coeff_one_wittCurve K hπ hcard hq b, h, map_zero]
  | succ n ih =>
    refine ih (b := fun n ↦ b (n + 1)) (PowerSeries.ext fun k ↦ ?_)
    have h0 : b 0 = 0 := by rw [← coeff_one_wittCurve K hπ hcard hq b, h, map_zero]
    have hb : (fun n ↦ if n = 0 then 0 else b (n - 1 + 1)) = b := funext fun n ↦ by
      cases n with
      | zero => rw [if_pos rfl, h0]
      | succ n => rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel]
    have h1 := expand_wittCurve K hπ hcard hq fun n ↦ b (n + 1)
    rw [hb, h] at h1
    have h2 := congrArg (PowerSeries.coeff (q * k)) h1
    rwa [PowerSeries.coeff_expand_mul, map_zero] at h2

/-- Over a ring of polynomials, a curve whose image under the logarithm is supported in the powers
of `q` is given by its coordinates. -/
theorem exists_eq_wittCurve {σ : Type*} {δ : PowerSeries (MvPolynomial σ A)}
    (h0 : PowerSeries.constantCoeff δ = 0) (h : ∀ n, q ^ Nat.log q n ≠ n →
      PowerSeries.coeff n ((lubinTateLogMap K π q (MvPolynomial σ K) 0).subst fun _ : Fin 1 ↦
        PowerSeries.map (algebraMap _ (MvPolynomial σ K)) δ) = 0) :
    ∃ c : ℕ → MvPolynomial σ A, δ = wittCurve K hπ hcard hq c := by
  set G : PowerSeries (MvPolynomial σ K) := (lubinTateLogMap K π q (MvPolynomial σ K) 0).subst
    fun _ : Fin 1 ↦ PowerSeries.map (algebraMap _ (MvPolynomial σ K)) δ with hGdef
  set u : MvPolynomial σ K := algebraMap K (MvPolynomial σ K) (algebraMap A K π)⁻¹
  have huv := algebraMap_inv_mul K hπ σ
  have hG : IsOfType (polynomialResidueData A K σ) (singleType u) fun _ : Fin 1 ↦ G := by
    have := (isOfType_lubinTateLog_polynomial K (π := π) hcard σ).subst
      (singleType_inv_mul_mem K hπ σ) (G := fun _ ↦ δ) fun _ ↦ h0
    have e : (fun j : Fin 1 ↦ (lubinTateLogMap K π q (MvPolynomial σ K) j).subst fun _ : Fin 1 ↦
        MvPowerSeries.map (algebraMap _ (MvPolynomial σ K)) δ) = fun _ ↦ G :=
      funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
    rwa [e] at this
  have hrem (N : ℕ) (hN : N ≠ 0) : PowerSeries.coeff N G - u * MvPolynomial.expand q
      (if q ∣ N then PowerSeries.coeff (N / q) G else 0) ∈
        (algebraMap (MvPolynomial σ A) (MvPolynomial σ K)).range := by
    subst hcard
    have h1 := hG.coeff_mem 0 (Finsupp.single () N)
    rw [coeff_remainder_singleType G (by rwa [Finsupp.degree_single])] at h1
    have h2 := coeff_twist_one (D := polynomialResidueData A K σ) G N
    rw [σ_polynomialResidueData K rfl] at h2
    have h3 : PowerSeries.coeff N G - u * PowerSeries.coeff N
        (twist (polynomialResidueData A K σ) Unit 1 G) ∈
          (algebraMap (MvPolynomial σ A) (MvPolynomial σ K)).range := h1
    rw [h2] at h3
    exact h3
  set v : MvPolynomial σ K := algebraMap (MvPolynomial σ A) (MvPolynomial σ K) (MvPolynomial.C π)
  have hv : MvPolynomial.expand q v = v := by
    change MvPolynomial.expand q (MvPolynomial.map (algebraMap A K) (MvPolynomial.C π)) = _
    rw [← MvPolynomial.map_expand, MvPolynomial.expand_C]
    rfl
  have hstep (n : ℕ) : ∃ r : MvPolynomial σ A, PowerSeries.coeff (q ^ (n + 1)) G =
      algebraMap _ _ r + u * MvPolynomial.expand q (PowerSeries.coeff (q ^ n) G) := by
    obtain ⟨r, hr⟩ := hrem (q ^ (n + 1)) (pow_ne_zero _ (by omega))
    rw [if_pos (dvd_pow_self q n.succ_ne_zero), pow_succ, Nat.mul_div_cancel _ (by omega)] at hr
    exact ⟨r, by rw [hr, pow_succ, sub_add_cancel]⟩
  choose r hr using hstep
  have key (n : ℕ) {y : MvPolynomial σ A}
      (hy : algebraMap _ _ y = v ^ n * PowerSeries.coeff (q ^ n) G) :
      algebraMap _ _ (MvPolynomial.C π ^ (n + 1) * r n + MvPolynomial.expand q y) =
        v ^ (n + 1) * PowerSeries.coeff (q ^ (n + 1)) G := by
    have h1 : algebraMap (MvPolynomial σ A) (MvPolynomial σ K) (MvPolynomial.expand q y) =
        v ^ n * MvPolynomial.expand q (PowerSeries.coeff (q ^ n) G) := by
      refine (MvPolynomial.map_expand _ _ _).trans ((congrArg (MvPolynomial.expand q) hy).trans ?_)
      rw [map_mul, map_pow, hv]
    rw [map_add, map_mul, map_pow, h1, hr]
    linear_combination -(v ^ n * MvPolynomial.expand q (PowerSeries.coeff (q ^ n) G)) * huv
  have hy (n : ℕ) : ∃ y : MvPolynomial σ A,
      algebraMap _ _ y = v ^ n * PowerSeries.coeff (q ^ n) G := by
    induction n with
    | zero =>
      obtain ⟨y, hy⟩ := hrem 1 one_ne_zero
      rw [if_neg (by rw [Nat.dvd_one]; omega), map_zero, mul_zero, sub_zero] at hy
      exact ⟨y, by rw [hy, pow_zero, pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨_, key n hy⟩
  choose y hy using hy
  have hinj := (polynomialResidueData A K σ).injective
  have hc : y ∈ congruent σ π q := fun n ↦
    ⟨r n, by rw [hinj ((hy (n + 1)).trans (key n (hy n)).symm), add_sub_cancel_right]⟩
  have hbase : IsBase π q := hcard ▸ isBase_of_irreducible hπ
  refine ⟨ofGhost (MvPolynomial.C π) q y, wittCurve_eq K hπ hcard hq _ h0 fun j ↦ ?_⟩
  rw [hbase.ghost_ofGhost hc, Subsingleton.elim j 0]
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_ghostSeries']
  split_ifs with hN
  · rw [hy, hN, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  · exact h N hN

end Operations

end ComplementaryLemmas.FunctionalEquation
