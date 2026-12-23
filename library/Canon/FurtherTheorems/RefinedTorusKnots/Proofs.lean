/-
Proof that the refined Chern–Simons invariants of torus knots are those of the double affine Hecke
algebra.
-/
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.KnotElement
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.ModularValue
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Representation
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Symmetrizer
import Canon.Lemmas.FurtherNotions.RefinedTorusKnots.KnotOperator
import Canon.FurtherTheorems.RefinedTorusKnots.Statements

/-!
# Refined Chern–Simons invariants and the double affine Hecke algebra: proof

The proof of `FurtherTheorems.RefinedTorusKnots.torusKnotElement_eq_knotOperator`.  The elements and
the superpolynomials are homogeneous, so the normalisation `c = 0` gives the others.
-/

noncomputable section

open DAHA.TypeA FurtherNotions.RefinedTorusKnots MvPolynomial

namespace FurtherTheorems.RefinedTorusKnots

/-- **The knot operators are the operators of the images of `P_μ(X)`** under the automorphisms of
the double affine Hecke algebra. -/
theorem isKnotOperator_iff_actsOnTorusSpace {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram}
    {P : B → Laurent ℂ n} {b : Module.Basis B ℂ (TorusSpace n r v)} (hL : IsRefinedLevel n k β r v)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} {Q : Laurent ℂ n} (hQ : ∀ Q', IsMacdonaldSpecialization r v μ Q' ↔ Q' = Q)
    (hQs : Q ∈ symmetricLaurent ℂ n) (w : FreeGroup (Fin 2))
    {W : Module.End ℂ (TorusSpace n r v)} :
    IsKnotOperator hL hb μ ((modularImage w).1 0 0) ((modularImage w).1 1 0) W ↔
      ActsOnTorusSpace (tauWord n r v w (ofLaurent Q)) W := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨S, T, hS, hT, hact, -⟩ := exists_refined_operators hb hL hr
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  have hmem := ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) hQs
  obtain ⟨A, hA⟩ :=
    exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE hmem
  have hword : ∀ h,
      (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h)).1 0 0 =
        (modularImage w).1 0 0 →
      (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h)).1 1 0 =
        (modularImage w).1 1 0 →
      ActsOnTorusSpace (tauWord n r v w (ofLaurent Q))
        ((FreeGroup.lift ![S, T⁻¹] h).val * A * ((FreeGroup.lift ![S, T⁻¹] h)⁻¹).val) :=
    fun h h0 h1 => by
      rw [tauWord_eq_scalarTauWord, scalarTauWord_ofLaurent_eq (by rw [mul_one, sq])
        (mem_symmetricLaurent.1 hQs) h0.symm h1.symm]
      exact actsOnTorusSpace_word hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE hact h
        hmem hA
  rw [isKnotOperator_iff hL hr hb]
  constructor
  · rintro ⟨S', T', h, Q', A', hS', hT', h0, h1, hQ', hA', rfl⟩
    obtain rfl : S' = S := Units.ext (hS'.trans hS.symm)
    obtain rfl : T' = T := Units.ext (hT'.trans hT.symm)
    obtain rfl := (hQ Q').1 hQ'
    obtain rfl := actsOnTorusSpace_unique hA hA'
    exact hword h h0 h1
  · intro hW
    obtain ⟨h, hh⟩ := exists_word (modularImage w)
    exact ⟨S, T, h, Q, A, hS, hT, by rw [hh], by rw [hh], (hQ Q).2 rfl, hA,
      actsOnTorusSpace_unique hW (hword h (by rw [hh]) (by rw [hh]))⟩

/-- The numbers `1 + t + ⋯ + t^j`, `j < N`, are not zero at a level. -/
theorem geom_sum_ne_zero {n k β : ℕ} {r v : ℂˣ} (hL : IsRefinedLevel n k β r v) {j : ℕ}
    (hj : j ≤ n) :
    ∑ i ∈ Finset.range (j + 1), ((v : ℂ) ^ 2) ^ i ≠ 0 := by
  intro h
  have h1 := geom_sum_mul ((v : ℂ) ^ 2) (j + 1)
  rw [h, zero_mul, eq_comm, sub_eq_zero] at h1
  have h2 : (r ^ 2) ^ (β * (j + 1)) = 1 := by
    rw [pow_mul, ← hL.sq_root]
    exact Units.ext (by simpa using h1)
  have h3 := Nat.le_of_dvd (Nat.mul_pos hL.beta_pos j.succ_pos)
    (hL.isPrimitiveRoot_sq.dvd_of_pow_eq_one _ h2)
  exact absurd h3 (not_le.2 (lt_of_le_of_lt (Nat.mul_le_mul_left β (Nat.succ_le_succ hj))
    hL.lt_order))

/-- The numbers `1 + t + ⋯ + t^j` are not zero for the variable `t`. -/
theorem generic_geom_sum_ne_zero {V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hV : V.val = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), (V.val ^ 2) ^ i ≠ 0 := by
  intro h
  rw [hV] at h
  simp only [← map_pow, ← map_sum] at h
  have h1 := (FaithfulSMul.algebraMap_injective _ _) (h.trans (map_zero _).symm)
  have h2 := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) h1
  simp only [map_sum, map_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, map_zero, Nat.cast_eq_zero] at h2
  omega

/-- The powers of the variable `t^(1/2)` have the powers of `v` as values. -/
private theorem isRationalValue_zpow {r v : ℂˣ} {V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hV : V.val = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) (k : ℤ) :
    MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] (V ^ k).val (v ^ k).val := by
  have h : ∀ {M : Type} [Group M] (a : M), a ^ k * a ^ (-k).toNat = a ^ k.toNat :=
    fun {M _} a => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
      exact congrArg (a ^ ·) (by omega)
  have hX : ∀ m : ℕ, aeval ![(r : ℂ), (v : ℂ)] (X 1 ^ m : MvPolynomial (Fin 2) ℚ) =
      (v ^ m).val := fun m => by simp
  refine ⟨X 1 ^ k.toNat, X 1 ^ (-k).toNat, ?_, ?_, ?_⟩
  · rw [hX]
    exact Units.ne_zero _
  · rw [map_pow, map_pow, ← hV, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, h]
  · rw [hX, hX, ← Units.val_mul, h]

/-- A symmetric polynomial has one value at the centred point, whatever the order of the
coordinates. -/
theorem algHom_apply_eq_evalRho {K : Type*} [Field K] {n : ℕ} {v : Kˣ} {ε : Laurent K n →ₐ[K] K}
    (hε : ∀ j : Fin (n + 1), ε (mon (eps j)) = (v ^ (-(n : ℤ) + 2 * ((n : ℤ) - j))).val)
    {f : Laurent K n} (hf : f ∈ symmetricLaurent K n) : ε f = evalRho v f :=
  algHom_apply_eq_of_symmetric (mem_symmetricLaurent.1 hf) Fin.revPerm fun j => by
    have hj : ((Fin.revPerm j : ℕ) : ℤ) = n - j := by
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hε, ← hj]
    simp [evalRho, rhoScalar, mon, eps, Pi.single_apply, ← sub_eq_neg_add]

/-- The elements of torus knots for Cherednik's `Y_j`, that is for `c = 0`: the word `w` gives that
of the knot of its first column. -/
theorem exists_isTorusKnotElement_iff {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}
    (h0 : ∀ j ≤ n, ∑ i ∈ Finset.range (j + 1), ((v : K) ^ 2) ^ i ≠ 0) :
    ∃ e : DAHA.TypeA.Algebra n (r ^ 2) v,
      (∀ f ∈ symmetricLaurent K n, polynomialRep n (r ^ 2) v e f = f) ∧
      ∀ f ∈ symmetricLaurent K n, ∀ (w : FreeGroup (Fin 2)) (H : DAHA.TypeA.Algebra n (r ^ 2) v),
        IsTorusKnotElement r v f ((modularImage w).1 0 0) ((modularImage w).1 1 0) H 0 ↔
          H = tauWord n r v w (ofLaurent f) * e := by
  obtain ⟨e, he⟩ := exists_spherical_unit (r := r) h0
  have hunit : e ∈ sphericalAlgebra n r v ∧
      ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z :=
    ⟨by simp only [he], fun z hz => ⟨by simp only [he, hz], by simp only [he, hz]⟩⟩
  have hid : AlgHom.id K (DAHA.TypeA.Algebra n (r ^ 2) v) = scaleHom 1 (v ^ (0 : ℤ)) :=
    forall_eq_smul_iff.1 fun j => ⟨rfl, rfl, by simp⟩
  refine ⟨e, fun f hf => by simp only [he, hf, mem_symmetricLaurent.1 hf, implies_true],
    fun f hf w H => ?_⟩
  refine (isTorusKnotElement_iff (g := w) hf hunit ⟨rfl, rfl⟩ H 0).trans ?_
  rewrite [← hid]
  exact Iff.rfl

/-- A homogeneous polynomial is scaled by a power. -/
private theorem degreeScaleHom_eq_of_coeff {K : Type*} [Field K] {n : ℕ} {f : Laurent K n} {d : ℤ}
    (hd : ∀ a : Exponent n, f.coeff a ≠ 0 → ∑ j, a j = d) (u : Kˣ) :
    degreeScaleHom u f = (u ^ d).val • f := by
  ext a
  have hs : ((u ^ d).val • f).coeff a = (u ^ d).val * f.coeff a := by
    first
    | rfl
    | simp
  have hc : (u ^ ∑ j, a j).val * f.coeff a = (u ^ d).val * f.coeff a := by
    by_cases h : f.coeff a = 0
    · rw [h, mul_zero, mul_zero]
    · rw [hd a h]
  exact (coeff_degreeScale u f a).trans (hc.trans hs.symm)

/-- The images of a homogeneous polynomial under the automorphisms are homogeneous. -/
private theorem scaleHom_tauWord_ofLaurent {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}
    {f : Laurent K n} {d : ℤ} (hd : ∀ a : Exponent n, f.coeff a ≠ 0 → ∑ j, a j = d)
    (w : FreeGroup (Fin 2)) (a b : Kˣ) :
    (scaleHom a b : DAHA.TypeA.Algebra n (r ^ 2) v →ₐ[K] DAHA.TypeA.Algebra n (r ^ 2) v)
        (tauWord n r v w (ofLaurent f)) =
      ((a ^ (modularImage w).1 0 0 * b ^ (modularImage w).1 1 0) ^ d).val •
        tauWord n r v w (ofLaurent f) := by
  rw [tauWord_eq_scalarTauWord, scaleHom_comp_scalarTauWord, scaleHom_ofLaurent,
    degreeScaleHom_eq_of_coeff hd, map_smul, map_smul]

/-- The elements of a torus knot for the factors `t^(c/2)` of the `Y_j` are multiples of that for
`c = 0`. -/
private theorem isTorusKnotElement_iff_eq_smul {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}
    {f : Laurent K n} {d : ℤ} (hd : ∀ a : Exponent n, f.coeff a ≠ 0 → ∑ j, a j = d)
    {w : FreeGroup (Fin 2)} {H₀ : DAHA.TypeA.Algebra n (r ^ 2) v}
    (h₀ : IsTorusKnotElement r v f ((modularImage w).1 0 0) ((modularImage w).1 1 0) H₀ 0)
    (H : DAHA.TypeA.Algebra n (r ^ 2) v) (c : ℤ) :
    IsTorusKnotElement r v f ((modularImage w).1 0 0) ((modularImage w).1 1 0) H c ↔
      H = (v ^ (c * (modularImage w).1 1 0 * d)).val • H₀ := by
  obtain ⟨hf, _, _, e, _, _, _, he, _⟩ := id h₀
  have h : ∀ (H' : DAHA.TypeA.Algebra n (r ^ 2) v) (c' : ℤ),
      IsTorusKnotElement r v f ((modularImage w).1 0 0) ((modularImage w).1 1 0) H' c' ↔
        H' = (v ^ (c' * (modularImage w).1 1 0 * d)).val •
          (tauWord n r v w (ofLaurent f) * e) := fun H' c' => by
    refine (isTorusKnotElement_iff (g := w) hf he ⟨rfl, rfl⟩ H' c').trans ?_
    rw [scaleHom_tauWord_ofLaurent hd w 1 (v ^ c'), smul_mul_assoc, one_zpow, one_mul, ← zpow_mul,
      ← zpow_mul, mul_assoc c']
  have h1 := (h H₀ 0).1 h₀
  simp only [zero_mul, zpow_zero, Units.val_one, one_smul] at h1
  rw [h, h1]

/-- Operators that preserve the degree commute with the scalings. -/
private theorem degreeScaleHom_commute {K : Type*} [Field K] {n : ℕ}
    {T : Module.End K (Laurent K n)}
    (hT : ∀ (d : ℤ) (f : Laurent K n), f ∈ degreePart K n d → T f ∈ degreePart K n d) (a : Kˣ)
    (f : Laurent K n) : degreeScaleHom a (T f) = T (degreeScaleHom a f) := by
  have hmon : ∀ b : Exponent n, degreeScaleHom a (T (mon b)) = T (degreeScaleHom a (mon b)) :=
    fun b => by
      have hm : (mon b : Laurent K n) ∈ degreePart K n (∑ j, b j) :=
        Submodule.subset_span ⟨b, rfl, rfl⟩
      rw [degreeScaleHom_eq_smul (hT _ _ hm), degreeScaleHom_eq_smul hm, map_smul]
  induction f using AddMonoidAlgebra.induction_on
  next b => exact hmon b
  next hf hg => simp only [map_add, hf, hg]
  next hf => simp only [map_smul, hf]

/-- The first generator acts by multiplication. -/
private theorem polynomialRep_xUnit {K : Type*} [Field K] {n : ℕ} {q v : Kˣ} (f : Laurent K n) :
    polynomialRep n q v (xUnit : (DAHA.TypeA.Algebra n q v)ˣ).val f = laurentVar K n 0 * f := by
  first
  | exact (LinearMap.congr_fun (congrArg Units.val (polynomialRep_units n q 1 v).1) f :)
  | exact polynomialRep_x (0 : Fin (n + 1)) f

/-- The generator `π` acts by the shift. -/
private theorem polynomialRep_piUnit {K : Type*} [Field K] {n : ℕ} {q v : Kˣ} (f : Laurent K n) :
    polynomialRep n q v (piUnit : (DAHA.TypeA.Algebra n q v)ˣ).val f = scaledShift q 1 f := by
  have h : polynomialRep n q v (xUnit * piUnit : (DAHA.TypeA.Algebra n q v)ˣ).val f =
      laurentVar K n 0 * scaledShift q 1 f := polynomialRep_raise f
  rw [Units.val_mul, map_mul, Module.End.mul_apply, ← polynomialRep_xUnit (q := q) (v := v)] at h
  have hi : ∀ g : Laurent K n, polynomialRep n q v (xUnit⁻¹ : (DAHA.TypeA.Algebra n q v)ˣ).val
      (polynomialRep n q v (xUnit : (DAHA.TypeA.Algebra n q v)ˣ).val g) = g := fun g => by
    rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
  exact (hi _).symm.trans ((congrArg _ h).trans (hi _))

/-- The polynomial representation is compatible with the scalings. -/
private theorem degreeScaleHom_polynomialRep {K : Type*} [Field K] {n : ℕ} {q v : Kˣ} (a : Kˣ)
    (H : DAHA.TypeA.Algebra n q v) (f : Laurent K n) :
    degreeScaleHom a (polynomialRep n q v H f) =
      polynomialRep n q v
        ((scaleHom a 1 : DAHA.TypeA.Algebra n q v →ₐ[K] DAHA.TypeA.Algebra n q v) H)
        (degreeScaleHom a f) := by
  let s : DAHA.TypeA.Algebra n q v →ₐ[K] DAHA.TypeA.Algebra n q v := scaleHom a 1
  let D : Module.End K (Laurent K n) := (degreeScaleHom a).toLinearMap
  let D' : Module.End K (Laurent K n) := (degreeScaleHom a⁻¹).toLinearMap
  have h1 : D * D' = 1 := LinearMap.ext fun f => (degreeScale a).apply_symm_apply f
  have h2 : D' * D = 1 := LinearMap.ext fun f => (degreeScale a).symm_apply_apply f
  obtain ⟨g, hg⟩ : ∃ g : DAHA.TypeA.Algebra n q v →ₐ[K] Module.End K (Laurent K n),
      ∀ z, g z = D * (polynomialRep n q v z * D') :=
    ⟨AlgHom.ofLinearMap ((LinearMap.mulLeft K D).comp
      ((LinearMap.mulRight K D').comp (polynomialRep n q v).toLinearMap))
      (by
        show D * (polynomialRep n q v 1 * D') = 1
        rw [map_one, one_mul, h1])
      (fun y z => by
        show D * (polynomialRep n q v (y * z) * D') =
          D * (polynomialRep n q v y * D') * (D * (polynomialRep n q v z * D'))
        rw [map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc D' D, h2, one_mul]), fun _ => rfl⟩
  have hgen : ∀ z, (∀ f, degreeScaleHom a (polynomialRep n q v z f) =
      polynomialRep n q v (s z) (degreeScaleHom a f)) →
      g z = ((polynomialRep n q v).comp s) z := fun z hz => by
    rw [hg]
    exact LinearMap.ext fun f => (hz (D' f)).trans
      (congrArg (fun y => polynomialRep n q v (s z) y) (LinearMap.congr_fun h1 f))
  have hx : s (xUnit : (DAHA.TypeA.Algebra n q v)ˣ).val =
      a.val • (xUnit : (DAHA.TypeA.Algebra n q v)ˣ).val :=
    (congrArg Units.val (scaleHom_apply a 1).1).trans (_root_.Algebra.smul_def _ _).symm
  have hpi : s (piUnit : (DAHA.TypeA.Algebra n q v)ˣ).val =
      (1 : Kˣ).val • (piUnit : (DAHA.TypeA.Algebra n q v)ˣ).val :=
    (congrArg Units.val (scaleHom_apply a 1).2.1).trans (_root_.Algebra.smul_def _ _).symm
  have ht : ∀ i, s (tUnit i : (DAHA.TypeA.Algebra n q v)ˣ).val =
      (tUnit i : (DAHA.TypeA.Algebra n q v)ˣ).val := fun i =>
    congrArg Units.val ((scaleHom_apply a 1).2.2 i)
  have hvar : degreeScaleHom a (laurentVar K n 0) = a.val • laurentVar K n 0 :=
    degreeScaleHom_mon_eps a 0
  have hall : g = (polynomialRep n q v).comp s := by
    refine hom_ext (hgen _ fun f => ?_) (hgen _ fun f => ?_) fun i hi => hgen _ fun f => ?_
    · rw [hx, map_smul, LinearMap.smul_apply, polynomialRep_xUnit, polynomialRep_xUnit, map_mul,
        hvar, smul_mul_assoc]
    · rw [hpi, Units.val_one, one_smul]
      refine degreeScaleHom_commute (fun d f hf => ?_) a f
      rw [polynomialRep_piUnit]
      apply shift_mem_degreePart
      exact hf
    · rw [ht]
      refine degreeScaleHom_commute (fun d f hf => ?_) a f
      rw [polynomialRep_tUnit_apply]
      exact (heckeUnit_mem_degreePart v hi hf).1
  have h3 := LinearMap.congr_fun ((hg H).symm.trans (DFunLike.congr_fun hall H)) (D f)
  exact (congrArg (fun y => D (polynomialRep n q v H y)) (LinearMap.congr_fun h2 f).symm).trans h3

/-- The image of a homogeneous polynomial under an automorphism has a homogeneous value at `1`. -/
private theorem degreeScaleHom_tauWord_apply_one {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}
    {f : Laurent K n} {d : ℤ} (hd : ∀ a : Exponent n, f.coeff a ≠ 0 → ∑ j, a j = d)
    (w : FreeGroup (Fin 2)) (a : Kˣ) :
    degreeScaleHom a (polynomialRep n (r ^ 2) v (tauWord n r v w (ofLaurent f)) 1) =
      (a ^ ((modularImage w).1 0 0 * d)).val •
        polynomialRep n (r ^ 2) v (tauWord n r v w (ofLaurent f)) 1 := by
  rw [degreeScaleHom_polynomialRep, map_one (degreeScaleHom a : Laurent K n →ₐ[K] Laurent K n),
    scaleHom_tauWord_ofLaurent hd, map_smul, LinearMap.smul_apply, one_zpow, mul_one, ← zpow_mul]

/-- The value of a homogeneous symmetric polynomial at a multiple of the centred point. -/
private theorem algHom_apply_eq_mul_evalRho {K : Type*} [Field K] {n : ℕ} {v : Kˣ}
    {ε : Laurent K n →ₐ[K] K} {c d : ℤ}
    (hε : ∀ j : Fin (n + 1), ε (mon (eps j)) = (v ^ (c + n - 2 * (j : ℤ))).val)
    {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    (hd : ∀ a : Kˣ, degreeScaleHom a f = (a ^ d).val • f) :
    ε f = (v ^ (c * d)).val * evalRho v f := by
  have hj : ∀ j : Fin (n + 1), (ε.comp (degreeScaleHom (v ^ (-c)))) (mon (eps j)) =
      (v ^ (-(n : ℤ) + 2 * ((n : ℤ) - j))).val := fun j => by
    rw [AlgHom.comp_apply, degreeScaleHom_mon_eps, map_smul, hε, smul_eq_mul, ← Units.val_mul,
      ← zpow_add]
    exact congrArg (fun k : ℤ => (v ^ k).val) (by ring)
  have h := algHom_apply_eq_evalRho hj hf
  rw [AlgHom.comp_apply, hd, map_smul, smul_eq_mul] at h
  rw [← h, ← mul_assoc, ← Units.val_mul, ← zpow_mul, ← zpow_add,
    show c * d + -c * d = 0 by ring, zpow_zero, Units.val_one, one_mul]

/-- Proof of `FurtherTheorems.RefinedTorusKnots.torusKnotElement_eq_knotOperator`.

Route: the published proof.  Conjugation by `S` and `T⁻¹` is the action of `σ` and `τ₋` on the
spherical algebra (`exists_refined_operators`), so the knot operator of `T(m, l)` is that of the
image of `P_μ(X)` under a word (`isKnotOperator_iff_actsOnTorusSpace`), which is `P_(m,l)` up to the
unit of the spherical algebra (`exists_isTorusKnotElement_iff`); and `⟨1| S` is the evaluation
(`vacuumExpectation_eq_evaluation`).  The facts cited there are proved here: the unit exists
(`exists_spherical_unit`), `P_(m,l)` does not depend on the word (`scalarTauWord_ofLaurent_eq`), the
space has a basis of Macdonald polynomials (`exists_isTorusBasis`), and `SL(2, ℤ)` acts by `S` and
`T` (`exists_torus_representation`).  The other normalisations follow from `c = 0`, as the elements
and their values at `1` are homogeneous.  Departure: the action of `SL(2, ℤ)` is derived from the
one by conjugation, whose scalars are removed with roots. -/
theorem torusKnotElement_eq_knotOperator_proved {n k β : ℕ} {r v : ℂˣ}
    (hL : IsRefinedLevel n k β r v)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) {m l : ℤ} (hml : IsCoprime m l) :
    (∃ (B : Finset YoungDiagram) (P : B → Laurent ℂ n) (b : Module.Basis B ℂ (TorusSpace n r v)),
      IsTorusBasis k r v B P b) ∧
    ∀ (B : Finset YoungDiagram) (P : B → Laurent ℂ n) (b : Module.Basis B ℂ (TorusSpace n r v))
      (hb : IsTorusBasis k r v B P b),
      (∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 ≤ k → μ ∈ B) ∧
      (β = 1 → ∀ μ ∈ B, μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k) ∧
      (∃ (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ) (TorusSpace n r v)) (c d : ℂˣ),
        ρ ModularGroup.S⁻¹ = c.val • refinedS hL hb ∧ ρ ModularGroup.T = d.val • refinedT hL hb) ∧
      ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 ≤ k →
        ∃ (Q : Laurent ℂ n) (H : ℤ → DAHA.TypeA.Algebra n (r ^ 2) v)
          (W : Module.End ℂ (TorusSpace n r v))
          (hW : IsKnotOperator hL hb μ m l W) (x : ℤ → FractionRing (MvPolynomial (Fin 2) ℚ)),
          (∀ Q', IsMacdonaldSpecialization r v μ Q' ↔ Q' = Q) ∧
          (∀ c H', IsTorusKnotElement r v Q m l H' c ↔ H' = H c) ∧
          (∀ W', IsKnotOperator hL hb μ m l W' ↔ W' = W) ∧
          (∀ c y, IsDAHASuperpolynomial n μ m l y c ↔ y = x c) ∧
          (∀ c, ActsOnTorusSpace (H c) ((v ^ (c * l * μ.card)).val • W)) ∧
          vacuumExpectation hW = evaluation n (r ^ 2) v (H 0) ∧
          ∀ c, MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] (x c)
            ((v ^ (c * (m + l) * μ.card)).val * vacuumExpectation hW) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  refine ⟨exists_isTorusBasis hL, fun B P b hb =>
    ⟨fun μ hn hk => (hb.mem_iff hL μ).2 ⟨hn, hk.trans (Nat.le_add_left k (μ.rowLen n)),
      hk.trans_lt (Nat.lt_add_of_pos_right hL.beta_pos)⟩, ?_,
      exists_torus_representation hL hr hb, fun μ hn hk => ?_⟩⟩
  · rintro rfl μ hμ
    obtain ⟨hn, -, hk⟩ := (hb.mem_iff hL μ).1 hμ
    exact ⟨hn, Nat.lt_succ_iff.1 hk⟩
  obtain ⟨w, rfl, rfl⟩ : ∃ w : FreeGroup (Fin 2), (modularImage w).1 0 0 = m ∧
      (modularImage w).1 1 0 = l := by
    obtain ⟨h, h0, h1⟩ := exists_sigma_minus_word_column hml
    exact ⟨_, h0, h1⟩
  obtain ⟨Q, hQ, hpe, -⟩ :=
    exists_isMacdonaldSpecialization hL hn (hk.trans (Nat.le_add_left k (μ.rowLen n)))
  have hQs := mem_symmetricLaurent.2 hpe.1
  obtain ⟨R, V, G, hR, hV, hG, hv⟩ := id hQ
  have hGs := mem_symmetricLaurent.2 hG.symmetric
  have hunique : ∀ Q', IsMacdonaldSpecialization r v μ Q' ↔ Q' = Q := fun Q' =>
    ⟨fun hQ' => by
      ext a
      exact (hQ'.isRationalValue_coeff hR hV hG a).unique (hv a), fun h => h ▸ hQ⟩
  have hdG : ∀ a : Exponent n, G.coeff a ≠ 0 → ∑ j, a j = (μ.card : ℤ) := fun a ha =>
    hG.sum_eq_card ha
  have hdQ : ∀ a : Exponent n, Q.coeff a ≠ 0 → ∑ j, a j = (μ.card : ℤ) := fun a ha =>
    hdG a fun h0 => by
      have h1 : MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] (G.coeff a) (Q.coeff a) := hv a
      have h2 : MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)]
          (0 : FractionRing (MvPolynomial (Fin 2) ℚ)) (0 : ℂ) :=
        ⟨0, 1, by simp, by simp, by simp⟩
      rw [h0] at h1
      exact ha (h1.unique h2)
  obtain ⟨e, he, hH⟩ := exists_isTorusKnotElement_iff (r := r) fun j hj => geom_sum_ne_zero hL hj
  obtain ⟨e', he', hH'⟩ := exists_isTorusKnotElement_iff (n := n) (r := R)
    fun j _ => generic_geom_sum_ne_zero hV j
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨W, hW⟩ := exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq
    hL.sq_root hE (tauWord_mem_finiteHeckeCentralizer w
      (ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) hQs))
  have hact : ActsOnTorusSpace (tauWord n r v w (ofLaurent Q) * e) W := fun f => by
    obtain ⟨g, hg, hWg⟩ := hW f
    exact ⟨g, by rw [map_mul, Module.End.mul_apply, he f f.2, hg], hWg⟩
  have hknot := (isKnotOperator_iff_actsOnTorusSpace hL hr hb hunique hQs w).2 hW
  have hvac := vacuumExpectation_eq_evaluation hL hb hknot hact
  have hval : ∀ {K : Type} [Field K] {r v : Kˣ} {e H : DAHA.TypeA.Algebra n (r ^ 2) v},
      (∀ f ∈ symmetricLaurent K n, polynomialRep n (r ^ 2) v e f = f) →
        evaluation n (r ^ 2) v (H * e) = evaluation n (r ^ 2) v H := fun {K _ r v e H} he => by
    show evalRho v (polynomialRep n (r ^ 2) v (H * e) 1) = evalRho v (polynomialRep n (r ^ 2) v H 1)
    rw [map_mul, Module.End.mul_apply, he 1 (one_mem _)]
  have hsymm : polynomialRep n (R ^ 2) V (tauWord n R V w (ofLaurent G) * e') 1 ∈
      symmetricLaurent _ n := by
    rw [map_mul, Module.End.mul_apply, he' 1 (one_mem _)]
    exact mem_symmetricLaurent.2 (simpleSwap_polynomialRep (mem_finiteHeckeCentralizer.1
      (tauWord_mem_finiteHeckeCentralizer w (ofLaurent_mem_finiteHeckeCentralizer hGs)))
      fun i => map_one _)
  have hdeg : ∀ a : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ,
      degreeScaleHom a (polynomialRep n (R ^ 2) V (tauWord n R V w (ofLaurent G) * e') 1) =
        (a ^ ((modularImage w).1 0 0 * (μ.card : ℤ))).val •
          polynomialRep n (R ^ 2) V (tauWord n R V w (ofLaurent G) * e') 1 := fun a => by
    rw [map_mul, Module.End.mul_apply, he' 1 (one_mem _)]
    exact degreeScaleHom_tauWord_apply_one hdG w a
  have helement := fun (c : ℤ) (H' : DAHA.TypeA.Algebra n (R ^ 2) V) =>
    isTorusKnotElement_iff_eq_smul hdG ((hH' G hGs w _).2 rfl) H' c
  have hvalue : ∀ (c : ℤ) (ε : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n →ₐ[
      FractionRing (MvPolynomial (Fin 2) ℚ)] FractionRing (MvPolynomial (Fin 2) ℚ)),
      (∀ j : Fin (n + 1), ε (mon (eps j)) = (V ^ (c + n - 2 * (j : ℤ))).val) →
      ε (polynomialRep n (R ^ 2) V ((V ^ (c * (modularImage w).1 1 0 * (μ.card : ℤ))).val •
        (tauWord n R V w (ofLaurent G) * e')) 1) =
      (V ^ (c * ((modularImage w).1 0 0 + (modularImage w).1 1 0) * (μ.card : ℤ))).val *
        evaluation n (R ^ 2) V (tauWord n R V w (ofLaurent G) * e') := fun c ε hε => by
    rw [map_smul, LinearMap.smul_apply, map_smul, algHom_apply_eq_mul_evalRho hε hsymm hdeg,
      smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    exact congrArg (fun k : ℤ => (V ^ k).val *
      evaluation n (R ^ 2) V (tauWord n R V w (ofLaurent G) * e')) (by ring)
  have hrat : MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)]
      (evaluation n (R ^ 2) V (tauWord n R V w (ofLaurent G) * e')) (vacuumExpectation hknot) := by
    rw [hvac, hval he, hval he']
    exact isRationalValue_evaluation_tauWord (hR ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 0)
      (hV ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 1) hv w
  refine ⟨Q, fun c => (v ^ (c * (modularImage w).1 1 0 * (μ.card : ℤ))).val •
      (tauWord n r v w (ofLaurent Q) * e), W, hknot,
    fun c => (V ^ (c * ((modularImage w).1 0 0 + (modularImage w).1 1 0) * (μ.card : ℤ))).val *
      evaluation n (R ^ 2) V (tauWord n R V w (ofLaurent G) * e'), hunique,
    fun c H' => isTorusKnotElement_iff_eq_smul hdQ ((hH Q hQs w _).2 rfl) H' c, fun W' => ?_,
    fun c y => ⟨?_, ?_⟩, fun c f => ?_,
    hvac.trans (by simp only [zero_mul, zpow_zero, Units.val_one, one_smul]),
    fun c => (isRationalValue_zpow hV _).mul hrat⟩
  · rw [isKnotOperator_iff_actsOnTorusSpace hL hr hb hunique hQs]
    exact ⟨fun h => actsOnTorusSpace_unique h hW, fun h => h ▸ hW⟩
  · rintro ⟨R', V', G', H', ε, hR', hV', hG', hH'', hε, rfl⟩
    obtain rfl : R' = R := Units.ext (hR'.trans hR.symm)
    obtain rfl : V' = V := Units.ext (hV'.trans hV.symm)
    obtain rfl := hG'.unique (independentParameters_sq_variables hR hV) hG
    rw [(helement c H').1 hH'']
    exact hvalue c ε hε
  · rintro rfl
    have hε := evalPoint_mon_eps fun j : Fin (n + 1) => V ^ (c + n - 2 * (j : ℤ))
    exact ⟨R, V, G, _, _, hR, hV, hG, (helement c _).2 rfl, hε, (hvalue c _ hε).symm⟩
  · obtain ⟨g, hg, hWg⟩ := hact f
    refine ⟨(v ^ (c * (modularImage w).1 1 0 * (μ.card : ℤ))).val • g, ?_,
      congrArg ((v ^ (c * (modularImage w).1 1 0 * (μ.card : ℤ))).val • ·) hWg⟩
    rw [map_smul]
    exact congrArg ((v ^ (c * (modularImage w).1 1 0 * (μ.card : ℤ))).val • ·) hg

end FurtherTheorems.RefinedTorusKnots

end
