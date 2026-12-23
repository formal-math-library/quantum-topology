import Canon.DAHA.TypeA.EvaluationPairing.Sanity
import Canon.DAHA.TypeA.JonesPolynomial.Sanity
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Level
import Canon.Lemmas.FurtherTheory.IteratedJones.CableValues
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Superpolynomial
import Canon.FurtherTheorems.RefinedTorusKnots

/-!
# Tests for torus knots in the double affine Hecke algebra

*Elements.*  Each symmetric polynomial and torus knot has exactly one element, whatever the word,
and it is in the spherical algebra; other polynomials have none.  `P_(1,0)` is multiplication by
`f`, `P_(0,1)` is `f(Y)` and takes `1` to `f(t^(N-1), …, t, 1)`, and `SL(2, ℤ)` permutes the
elements.  In one variable they are `X`, `Y` and `q^(-1/2) X Y`; with the formulas that Gorsky and
Neguț print the first would be `q X`.

*Superpolynomials.*  Each torus knot and colour has exactly one in each normalisation: the value of
`P_(m,l) · 1`, which for Cherednik's is the DAHA-Jones polynomial times `P_μ(t^ρ)`.  Those of
`T(m, l)` and `T(l, m)` agree.  The values of the unknot and, for one box, of the trefoil are
computed in every rank.
-/

noncomputable section

namespace FurtherTheorems.RefinedTorusKnotsSanity

open DAHA.TypeA RefinedTorusKnots

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- **`P_(m,l)` does not depend on the word**: for symmetric `f` of degree `d` and the unit `e` of
the spherical algebra it is `t^(c l d / 2) γ(f(X)) e` for each word `γ` whose matrix has the first
column `(m, l)`. -/
theorem isTorusKnotElement_word {f : Laurent K n} (hf : f ∈ symmetricLaurent K n) {d : ℤ}
    (hd : f ∈ degreePart K n d) {e : Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    {m l : ℤ} {g : FreeGroup (Fin 2)}
    (hg : (modularImage g).1 0 0 = m ∧ (modularImage g).1 1 0 = l) (H : Algebra n (r ^ 2) v)
    (c : ℤ) : IsTorusKnotElement r v f m l H c ↔
      H = (v ^ (c * l * d)).val • (tauWord n r v g (ofLaurent f) * e) :=
  isTorusKnotElement_iff_smul hf hd he hg H c

/-- There is at most one element for each polynomial, torus knot and factor. -/
theorem isTorusKnotElement_unique {f : Laurent K n} {m l c : ℤ} {H H' : Algebra n (r ^ 2) v}
    (h : IsTorusKnotElement r v f m l H c) (h' : IsTorusKnotElement r v f m l H' c) : H = H' := by
  obtain ⟨hf, w, -, e, -, hw, -, he, -⟩ := id h
  have hcol : (modularImage (w * sigmaWord⁻¹)).1 0 0 = m ∧
      (modularImage (w * sigmaWord⁻¹)).1 1 0 = l := by
    rw [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      coe_modularImage_sigmaWord]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] using hw
  exact ((isTorusKnotElement_iff hf he hcol _ c).1 h).trans
    ((isTorusKnotElement_iff hf he hcol _ c).1 h').symm

/-- **`P_(1,0)` is `f(X) e`.** -/
theorem isTorusKnotElement_one_zero {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    {e : Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    (H : Algebra n (r ^ 2) v) (c : ℤ) :
    IsTorusKnotElement r v f 1 0 H c ↔ H = ofLaurent f * e := by
  rw [isTorusKnotElement_iff hf he (g := 1) (by simp), map_one, AlgEquiv.one_apply,
    scaleHom_one_ofLaurent]

/-- **`P_(0,1)` is `f(Y) e`**, for the `Y_j` with the factor `t^(c/2)`. -/
theorem isTorusKnotElement_zero_one {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    {e : Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    {F : Laurent K n →ₐ[K] Algebra n (r ^ 2) v} {c : ℤ}
    (hF : ∀ j : Fin (n + 1), F (mon (eps j)) = (v ^ c).val • (y j).val) (H : Algebra n (r ^ 2) v) :
    IsTorusKnotElement r v f 0 1 H c ↔ H = F f * e := by
  obtain rfl : F = (scaleHom 1 (v ^ c)).comp yLaurent := laurent_algHom_ext fun j => by
    rw [hF, AlgHom.comp_apply, yLaurent_mon_eps]
    exact (forall_eq_smul_iff.2 rfl j).2.2.symm
  rw [isTorusKnotElement_iff hf he (g := sigmaWord * (sigmaWord * sigmaWord)) ?_,
    ← yLaurent_eq_tauWord hf, AlgHom.comp_apply]
  rw [(modularImage_mul_column _ _).2, (modularImage_mul_column _ _).2, coe_modularImage_sigmaWord]
  simp

/-- `P_(0,1)` of the sum of the variables is `δ_1 = Y_1 + ⋯ + Y_N` in the spherical algebra, where
`Y_j` is `t^((N-1)/2)` times Cherednik's. -/
theorem isTorusKnotElement_delta {e : Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z) :
    IsTorusKnotElement r v (variableSum K n) 0 1
      ((∑ j : Fin (n + 1), (v ^ n).val • ((y j : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v)) *
        e) := by
  have hF : ∀ j : Fin (n + 1), yLaurent (degreeScaleHom (v ^ (n : ℤ)) (mon (eps j))) =
      (v ^ (n : ℤ)).val • (y j : (Algebra n (r ^ 2) v)ˣ).val := fun j => by
    rw [degreeScaleHom_mon_eps, map_smul, yLaurent_mon_eps]
  refine (isTorusKnotElement_zero_one EvaluationPairingSanity.symmetricLaurent_values.1 he
    (F := yLaurent.comp (degreeScaleHom (v ^ (n : ℤ)))) hF _).2 ?_
  rw [variableSum, map_sum]
  exact congrArg (· * e)
    (Finset.sum_congr rfl fun j _ => ((hF j).trans (by rw [zpow_natCast])).symm)

/-- The elements of torus knots lie in the spherical algebra. -/
theorem mem_sphericalAlgebra_of_isTorusKnotElement {f : Laurent K n} {m l c : ℤ}
    {H : Algebra n (r ^ 2) v} (hH : IsTorusKnotElement r v f m l H c) :
    H ∈ sphericalAlgebra n r v := by
  obtain ⟨hf, w, F, e, θ, -, hF, he, hθ, rfl⟩ := hH
  obtain rfl : F = yLaurent := laurent_algHom_ext fun j => (hF j).trans (yLaurent_mon_eps j).symm
  obtain rfl := forall_eq_smul_iff.1 hθ
  rw [unit_mul_yLaurent_mul hf he]
  refine scaleHom_mem_sphericalAlgebra _ (tauWord_mem_sphericalAlgebra w ?_)
  exact mul_mem_sphericalAlgebra (yLaurent_eq_tauWord hf ▸ tauWord_mem_finiteHeckeCentralizer _
    (ofLaurent_mem_finiteHeckeCentralizer hf)) he.1

/-- Only symmetric polynomials have an element: with two variables `X_1` has none. -/
theorem not_isTorusKnotElement_variable (m l : ℤ) (H : Algebra 1 (r ^ 2) v) :
    ¬ IsTorusKnotElement r v (mon (eps 0)) m l H := by
  rintro ⟨hf, -⟩
  have hne : swapExponent 0 (eps 0 : Exponent 1) ≠ eps 0 := fun h => by
    simpa [swapExponent, eps] using congrFun h 0
  have h := congrArg (fun P : Laurent K 1 => P.coeff (eps 0)) (mem_symmetricLaurent.1 hf 0)
  simp [simpleSwap, mon, hne] at h

/-- Only torus knots have an element: `m` and `l` are coprime. -/
theorem isCoprime_of_isTorusKnotElement {f : Laurent K n} {m l c : ℤ} {H : Algebra n (r ^ 2) v}
    (hH : IsTorusKnotElement r v f m l H c) : IsCoprime m l := by
  obtain ⟨-, w, -, -, -, ⟨rfl, rfl⟩, -⟩ := hH
  have h := (modularImage w).2
  rw [Matrix.det_fin_two] at h
  exact ⟨-(modularImage w).1 1 0, (modularImage w).1 0 0, by linear_combination h⟩

/-- `SL(2, ℤ)` permutes the elements for Cherednik's `Y_j`: a word carries that of `(m, l)` to that
of the image of `(m, l)` under its matrix. -/
theorem isTorusKnotElement_tauWord {f : Laurent K n} {m l : ℤ} {H : Algebra n (r ^ 2) v}
    (hH : IsTorusKnotElement r v f m l H 0) (g : FreeGroup (Fin 2)) :
    IsTorusKnotElement r v f ((modularImage g).1 0 0 * m + (modularImage g).1 0 1 * l)
      ((modularImage g).1 1 0 * m + (modularImage g).1 1 1 * l) (tauWord n r v g H) 0 := by
  obtain ⟨hf, w, F, e, θ, ⟨rfl, rfl⟩, hF, he, hθ, rfl⟩ := hH
  obtain rfl : θ = AlgHom.id K _ := (forall_eq_smul_iff.1 hθ).trans
    (forall_eq_smul_iff.1 fun j => ⟨rfl, rfl, by simp⟩).symm
  refine ⟨hf, g * w, F, e, _, ?_, hF, he, hθ, by
    rw [map_mul (tauWord n r v), AlgEquiv.mul_apply]; rfl⟩
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Maps of the double affine Hecke algebra are equal if they agree on the `T_i`, `X_1`, `Y_1`. -/
theorem algHom_ext_xy {φ ψ : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v}
    (ht : ∀ j, φ (tUnit j).val = ψ (tUnit j).val) (hx : φ (x 0).val = ψ (x 0).val)
    (hy : φ (y 0).val = ψ (y 0).val) : φ = ψ := by
  have ht' : Units.map (φ : Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) ∘ tUnit =
      Units.map (ψ : Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) ∘ tUnit :=
    funext fun j => Units.ext (ht j)
  have hy' : Units.map (φ : Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) (y 0) =
      Units.map (ψ : Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) (y 0) := Units.ext hy
  rw [y, map_mul, map_mul, Words.map_down, Words.map_down, ht'] at hy'
  rw [x, Words.lift_zero] at hx
  exact hom_ext_units (Units.ext hx) (mul_right_cancel hy') (congrFun ht')

/-- **`τ₊` and `τ₋` in the `Y_j` with the factor**: Gorsky and Neguț write these automorphisms in
their own `Y_j`.  If Cherednik's formulas hold for the `Y_j` with the factor, then the element is the
image of `e f(Y) e` for the same `Y_j`. -/
theorem isTorusKnotElement_lift {c : ℤ} {Y : Algebra n (r ^ 2) v} (hY : Y = (v ^ c).val • (y 0).val)
    {τ : Fin 2 → Algebra n (r ^ 2) v ≃ₐ[K] Algebra n (r ^ 2) v}
    (ht : ∀ a j, τ a (tUnit j).val = (tUnit j).val)
    (h₀ : τ 0 (x 0).val = (x 0).val ∧ τ 0 Y = r⁻¹.val • ((x 0).val * Y))
    (h₁ : τ 1 Y = Y ∧ τ 1 (x 0).val = r.val • (Y * (x 0).val))
    {f : Laurent K n} (hf : f ∈ symmetricLaurent K n) {e : Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    {F : Laurent K n →ₐ[K] Algebra n (r ^ 2) v}
    (hF : ∀ j : Fin (n + 1), F (mon (eps j)) = (v ^ c).val • (y j).val) (g : FreeGroup (Fin 2)) :
    IsTorusKnotElement r v f ((modularImage g).1 0 1) ((modularImage g).1 1 1)
      (FreeGroup.lift τ g (e * F f * e)) c := by
  obtain ⟨θ, hθ⟩ : ∃ θ : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v, θ = scaleHom 1 (v ^ c) :=
    ⟨_, rfl⟩
  have hv := forall_eq_smul_iff.2 hθ
  obtain ⟨h0, h1, -⟩ := JonesPolynomialSanity.tauWord_values (n := n) r v 1 1 0
  have hw : ∀ a j, τ a (θ (tUnit j).val) = θ (tauWord n r v (.of a) (tUnit j).val) := fun a j => by
    rw [tauWord_eq_scalarTauWord, scalarTauWord_tUnit, (hv j).1, ht]
  have hx : ∀ a, τ a (θ (x 0).val) = θ (tauWord n r v (.of a) (x 0).val) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [h0, (AlgebraSanity.tauPlus_values r v 0).1, (hv 0).2.1, h₀.1]
    · rw [h1, (AlgebraSanity.tauMinus_values r v 0).2, (hv 0).2.1, h₁.2, Units.val_mul,
        Units.val_mul, map_mul, map_mul, (hv 0).2.1, (hv 0).2.2, ← hY, mul_assoc, Algebra.smul_def]
      exact congrArg (· * _) (θ.commutes _).symm
  have hy : ∀ a, τ a (θ (y 0).val) = θ (tauWord n r v (.of a) (y 0).val) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [h0, (AlgebraSanity.tauPlus_values r v 0).2, (hv 0).2.2, ← hY, h₀.2, Units.val_mul,
        Units.val_mul, map_mul, map_mul, (hv 0).2.1, (hv 0).2.2, ← hY, mul_assoc, Algebra.smul_def]
      exact congrArg (· * _) (θ.commutes _).symm
    · rw [h1, (AlgebraSanity.tauMinus_values r v 0).1, (hv 0).2.2, ← hY, h₁.1]
  have hword : ∀ h, FreeGroup.lift τ g (θ h) = θ (tauWord n r v g h) := by
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of a =>
      rw [FreeGroup.lift_apply_of]
      exact AlgHom.congr_fun (algHom_ext_xy (φ := (τ a).toAlgHom.comp θ)
        (ψ := θ.comp (tauWord n r v (.of a)).toAlgHom) (hw a) (hx a) (hy a))
    | inv_of a ih =>
      intro h
      rw [map_inv, map_inv, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ih, ← AlgEquiv.mul_apply,
        mul_inv_cancel]
      rfl
    | mul g w hg hw =>
      intro h
      rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hw, hg]
  refine ⟨hf, g, yLaurent, e, θ, ⟨rfl, rfl⟩, yLaurent_mon_eps, he, hv, ?_⟩
  obtain rfl : F = θ.comp yLaurent := laurent_algHom_ext fun j => by
    rw [hF, AlgHom.comp_apply, yLaurent_mon_eps, (hv j).2.2]
  rw [← hword, map_mul θ, map_mul θ, hθ, scaleHom_unit he]
  rfl

/-- In one variable the unit of the spherical algebra is that of the whole algebra. -/
theorem unit_one_variable : (1 : Algebra 0 (r ^ 2) v) ∈ sphericalAlgebra 0 r v ∧
    ∀ z ∈ sphericalAlgebra 0 r v, 1 * z = z ∧ z * 1 = z :=
  ⟨fun i => i.elim0, fun z _ => ⟨one_mul z, mul_one z⟩⟩

/-- In one variable the elements of `X` for `(1, 0)`, `(0, 1)` and `(1, 1)` are `X`, `Y` and
`q^(-1/2) X Y`. -/
theorem isTorusKnotElement_one_variable (H : Algebra 0 (r ^ 2) v) :
    (IsTorusKnotElement r v (mon (eps 0)) 1 0 H ↔ H = (x 0 : (Algebra 0 (r ^ 2) v)ˣ)) ∧
      (IsTorusKnotElement r v (mon (eps 0)) 0 1 H ↔ H = (y 0 : (Algebra 0 (r ^ 2) v)ˣ)) ∧
      (IsTorusKnotElement r v (mon (eps 0)) 1 1 H ↔
        H = (scalar _ r⁻¹ * x 0 * y 0 : (Algebra 0 (r ^ 2) v)ˣ)) := by
  have hf : (mon (eps 0) : Laurent K 0) ∈ symmetricLaurent K 0 :=
    mem_symmetricLaurent.2 fun i => i.elim0
  have hY := yLaurent_mon_eps (q := r ^ 2) (e := 1) (v := v) (0 : Fin 1)
  have hX := ofLaurent_mon_eps (q := r ^ 2) (e := 1) (v := v) (0 : Fin 1)
  have h := isTorusKnotElement_zero_one hf (unit_one_variable (r := r) (v := v)) (F := yLaurent)
    (c := 0) fun j => by rw [yLaurent_mon_eps, zpow_zero, Units.val_one, one_smul]
  show (IsTorusKnotElement r v _ 1 0 H 0 ↔ _) ∧ (IsTorusKnotElement r v _ 0 1 H 0 ↔ _) ∧
    (IsTorusKnotElement r v _ 1 1 H 0 ↔ _)
  refine ⟨by
    rw [isTorusKnotElement_one_zero hf unit_one_variable, mul_one]
    exact Iff.of_eq (congrArg (H = ·) hX), by
    rw [h H, mul_one]
    exact Iff.of_eq (congrArg (H = ·) hY), ?_⟩
  have hτ := JonesPolynomialSanity.tauWord_plus_y (n := 0) r v
  have h11 := isTorusKnotElement_tauWord ((h _).2 rfl) (FreeGroup.of 0)
  rw [mul_one, hY] at h11
  replace h11 : IsTorusKnotElement r v (mon (eps 0)) 1 1 (tauWord 0 r v (.of 0) (y 0).val) 0 := by
    simpa [modularImage, coe_upperLetter] using h11
  rw [hτ] at h11
  exact ⟨fun hH => isTorusKnotElement_unique hH h11, fun hH => hH ▸ h11⟩

/-- **The formulas that Gorsky and Neguț print** for `SL(2, ℤ)` are `τ₊(Y) = Y X` and `τ₋(X) = X Y`,
where `Y` is the inverse of Cherednik's `Y`.  In one variable the matrix `[[0, 1], [-1, 0]]` then
takes `Y` to `q X`, so the element of `(1, 0)` would not be `X`, as they say. -/
theorem printed_one_variable {τ τ' : Algebra 0 (r ^ 2) v ≃ₐ[K] Algebra 0 (r ^ 2) v}
    {X Y : (Algebra 0 (r ^ 2) v)ˣ} (hX : X = x 0) (hY : Y = (y 0)⁻¹)
    (h₁ : τ X = X) (h₂ : τ Y = (Y * X : (Algebra 0 (r ^ 2) v)ˣ)) (h₃ : τ' Y = Y)
    (h₄ : τ' X = (X * Y : (Algebra 0 (r ^ 2) v)ˣ)) :
    τ (τ'.symm (τ Y)) = ((r ^ 2 : Kˣ) : K) • (X : Algebra 0 (r ^ 2) v) := by
  replace hY : Y = piUnit⁻¹ := by rw [hY, y, Words.down, mul_one]
  have h₅ : τ'.symm (τ Y) = (Y * X * Y⁻¹ : (Algebra 0 (r ^ 2) v)ˣ) := by
    rw [h₂, AlgEquiv.symm_apply_eq]
    have h : Units.map (τ' : Algebra 0 (r ^ 2) v →* Algebra 0 (r ^ 2) v) (Y * X * Y⁻¹) = Y * X := by
      rw [map_mul, map_mul, map_inv, show Units.map (τ' : _ →* _) Y = Y from Units.ext h₃,
        show Units.map (τ' : _ →* _) X = X * Y from Units.ext h₄]
      group
    exact (congrArg Units.val h).symm
  have h₆ : Units.map (τ : Algebra 0 (r ^ 2) v →* Algebra 0 (r ^ 2) v) (Y * X * Y⁻¹) =
      scalar _ (r ^ 2) * X := by
    rw [map_mul, map_mul, map_inv, show Units.map (τ : _ →* _) X = X from Units.ext h₁,
      show Units.map (τ : _ →* _) Y = Y * X from Units.ext h₂]
    have h := (rels (n := 0) (q := r ^ 2) (e := 1) (v := v)).p_last
    rw [← x, ← hX, show (xUnit : (Algebra 0 (r ^ 2) v)ˣ) = X from by rw [hX, x, Words.lift_zero],
      one_mul, mul_assoc, scalar, map_inv, eq_inv_mul_iff_mul_eq, ← scalar] at h
    calc Y * X * X * (Y * X)⁻¹ = piUnit⁻¹ * (X * piUnit) := by rw [hY]; group
      _ = scalar _ (r ^ 2) * X := by
        rw [← h, ← mul_assoc, ← (scalar_central _ _).eq]; group
  rw [h₅]
  exact (congrArg Units.val h₆).trans (Algebra.smul_def _ _).symm

/-- In one variable `X` is not the element of `(0, 1)`. -/
theorem not_isTorusKnotElement_one_variable :
    ¬ IsTorusKnotElement r v (mon (eps 0)) 0 1 (x 0 : (Algebra 0 (r ^ 2) v)ˣ).val := by
  intro h
  have h1 := congrArg (fun H => polynomialRep 0 (r ^ 2) v H 1)
    ((isTorusKnotElement_one_variable _).2.1.1 h)
  obtain ⟨hx, hp, -⟩ := polynomialRep_units 0 (r ^ 2) 1 v
  have e1 : polynomialRep 0 (r ^ 2) v (xUnit : (Algebra 0 (r ^ 2) v)ˣ) 1 = mon (eps 0) := by
    refine (LinearMap.congr_fun (congrArg Units.val hx) 1).trans ?_
    simp [monUnit_apply]
  have e2 : polynomialRep 0 (r ^ 2) v (piUnit : (Algebra 0 (r ^ 2) v)ˣ) 1 = 1 :=
    (LinearMap.congr_fun (congrArg Units.val hp) 1).trans (map_one (scaledShift (r ^ 2) 1))
  simp only [x, y, Words.lift_zero, Words.down, mul_one, e1, e2] at h1
  have h2 := congrArg (fun p : Laurent K 0 => p.coeff 0) h1
  simp [mon, eps] at h2

/-- In two variables the unit of the whole algebra is not an element of a torus knot. -/
theorem not_isTorusKnotElement_one (m l : ℤ) :
    ¬ IsTorusKnotElement r v (1 : Laurent K 1) m l 1 := fun h =>
  EvaluationPairingSanity.one_notMem_sphericalAlgebra
    (mem_sphericalAlgebra_of_isTorusKnotElement h)

/-- A polynomial that is not symmetric has no elements. -/
theorem not_isTorusKnotElement_of_notMem {f : Laurent K n} (hf : f ∉ symmetricLaurent K n) (m l : ℤ)
    (H : Algebra n (r ^ 2) v) : ¬ IsTorusKnotElement r v f m l H := fun h => hf h.1

/-- Generic `t` is not a root of unity. -/
theorem pow_ne_one_of_generic (hgen : IndependentParameters (r ^ 2) v) (j : ℕ) :
    ((v : K) ^ 2) ^ (j + 1) ≠ 1 := fun h => by
  have h2 : (r ^ 2) ^ (0 : ℤ) * v ^ ((2 * (j + 1) : ℕ) : ℤ) = (1 : Kˣ) := Units.ext (by
    rw [zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, h, Units.val_one])
  have := (hgen.eq_zero h2).2
  omega

/-- **Every symmetric polynomial has exactly one element for each torus knot**, unless a sum
`1 + t + ⋯ + t^j` with `j < N` is `0`. -/
theorem existsUnique_isTorusKnotElement
    (h0 : ∀ j ≤ n, ∑ i ∈ Finset.range (j + 1), ((v : K) ^ 2) ^ i ≠ 0) {f : Laurent K n}
    (hf : f ∈ symmetricLaurent K n) {m l : ℤ} (hml : IsCoprime m l) (c : ℤ) :
    ∃! H, IsTorusKnotElement r v f m l H c := by
  obtain ⟨e, he, h1, -⟩ := exists_spherical_unit (r := r) h0
  obtain ⟨M, hm, hl⟩ := hml.exists_SL2_col 0
  obtain ⟨g, rfl⟩ := modularImage_surjective M
  have h := fun H => isTorusKnotElement_iff hf ⟨he, h1⟩ ⟨hm, hl⟩ H c
  exact ⟨_, (h _).2 rfl, fun H hH => (h H).1 hH⟩

/-- `P_(1,0)` multiplies every symmetric polynomial by `f`. -/
theorem isTorusKnotElement_mul
    (h0 : ∀ j ≤ n, ∑ i ∈ Finset.range (j + 1), ((v : K) ^ 2) ^ i ≠ 0) {f g : Laurent K n}
    (hf : f ∈ symmetricLaurent K n) (hg : g ∈ symmetricLaurent K n) {H : Algebra n (r ^ 2) v}
    (hH : IsTorusKnotElement r v f 1 0 H) : polynomialRep n (r ^ 2) v H g = f * g := by
  obtain ⟨e, he, h1, -, -, hact⟩ := exists_spherical_unit (r := r) h0
  rw [(isTorusKnotElement_one_zero hf ⟨he, h1⟩ H _).1 hH, map_mul, Module.End.mul_apply, hact g hg,
    polynomialRep_ofLaurent]

/-- **The factor of the `Y_j`**: `P_(0,1)` takes `1` to `f(t^(N-1), …, t, 1)`, as for Gorsky and
Neguț. -/
theorem isTorusKnotElement_apply_one
    (h0 : ∀ j ≤ n, ∑ i ∈ Finset.range (j + 1), ((v : K) ^ 2) ^ i ≠ 0) {f : Laurent K n}
    (hf : f ∈ symmetricLaurent K n) {H : Algebra n (r ^ 2) v}
    (hH : IsTorusKnotElement r v f 0 1 H) :
    polynomialRep n (r ^ 2) v H 1 = evalPow v f • (1 : Laurent K n) := by
  obtain ⟨e, he, h1, -, -, hact⟩ := exists_spherical_unit (r := r) h0
  have hF : ∀ j : Fin (n + 1), yLaurent (degreeScaleHom (v ^ (n : ℤ)) (mon (eps j))) =
      (v ^ (n : ℤ)).val • (y j : (Algebra n (r ^ 2) v)ˣ).val := fun j => by
    rw [degreeScaleHom_mon_eps, map_smul, yLaurent_mon_eps]
  rw [(isTorusKnotElement_zero_one hf ⟨he, h1⟩
    (F := yLaurent.comp (degreeScaleHom (v ^ (n : ℤ)))) hF H).1 hH, map_mul, Module.End.mul_apply,
    hact 1 (one_mem _), AlgHom.comp_apply]
  have hχ := evalPoint_mon_eps fun j : Fin (n + 1) => v ^ ((n : ℤ) - 2 * j)
  refine (polynomialRep_yLaurent_of_eigen (fun j => polynomialRep_y_one (by omega)) _ hχ _).trans ?_
  congr 1
  refine algHom_apply_eq_of_symmetric
    (χ' := (evalPoint fun j : Fin (n + 1) => v ^ ((n : ℤ) - 2 * j)).comp
      (degreeScaleHom (v ^ (n : ℤ)))) (χ := evalPow v) (mem_symmetricLaurent.1 hf) Fin.revPerm
    fun j => ?_
  have hj : ((Fin.revPerm j : ℕ) : ℤ) = n - j := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hP : evalPow v (mon (eps (Fin.revPerm j)) : Laurent K n) =
      (v ^ (2 * ((Fin.revPerm j : ℕ) : ℤ))).val := by
    simp [mon, eps, evalPow_single, Pi.single_apply]
  rw [AlgHom.comp_apply, degreeScaleHom_mon_eps, map_smul, hχ, smul_eq_mul, ← Units.val_mul,
    ← zpow_add, hP, hj]
  congr 2
  ring

/-- `P_(0,-1)` multiplies the Macdonald polynomial of `μ` by `f(q^μ t^ρ)`, for Cherednik's `Y_j`. -/
theorem isTorusKnotElement_macdonald (hgen : IndependentParameters (r ^ 2) v) {f G : Laurent K n}
    (hf : f ∈ symmetricLaurent K n) {μ : YoungDiagram} (hG : IsMacdonaldPolynomial (r ^ 2) v μ G)
    {H : Algebra n (r ^ 2) v} (hH : IsTorusKnotElement r v f 0 (-1) H 0) :
    polynomialRep n (r ^ 2) v H G =
      evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ f) • G := by
  obtain ⟨e, he, h1, -, -, hact⟩ := exists_spherical_unit (n := n) (r := r) (v := v)
    fun j _ h => pow_ne_one_of_generic hgen j (by rw [← sub_eq_zero, ← geom_sum_mul, h, zero_mul])
  have hid : scaleHom 1 (v ^ (0 : ℤ)) = AlgHom.id K (Algebra n (r ^ 2) v) :=
    (forall_eq_smul_iff.1 fun j => ⟨rfl, rfl, by simp⟩).symm
  rw [(isTorusKnotElement_iff hf ⟨he, h1⟩ (g := sigmaWord) (by simp [coe_modularImage_sigmaWord])
    H 0).1 hH, hid, AlgHom.id_apply, map_mul, Module.End.mul_apply,
    hact G (mem_symmetricLaurent.2 hG.symmetric)]
  exact polynomialRep_sigma_macdonald hgen hG ⟨f, hf⟩

/-- `P_(m,l) · 1` is a symmetric polynomial, for a Macdonald polynomial of degree `m |μ|`. -/
theorem polynomialRep_one_mem (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {G : Laurent K n} (hG : IsMacdonaldPolynomial (r ^ 2) v μ G) {m l c : ℤ}
    {H : Algebra n (r ^ 2) v} (hH : IsTorusKnotElement r v G m l H c) :
    polynomialRep n (r ^ 2) v H 1 ∈ symmetricLaurent K n ∧
      polynomialRep n (r ^ 2) v H 1 ∈ degreePart K n (m * μ.card) := by
  refine ⟨mem_symmetricLaurent.2 (simpleSwap_polynomialRep (mem_finiteHeckeCentralizer.1
    (mem_finiteHeckeCentralizer_of_spherical (mem_sphericalAlgebra_of_isTorusKnotElement hH)))
    fun i => map_one _), ?_⟩
  obtain ⟨e, he, h1, -, -, hact⟩ := exists_spherical_unit (n := n) (r := r) (v := v)
    fun j _ h => pow_ne_one_of_generic hgen j (by rw [← sub_eq_zero, ← geom_sum_mul, h, zero_mul])
  obtain ⟨M, hm, hl⟩ := (isCoprime_of_isTorusKnotElement hH).exists_SL2_col 0
  obtain ⟨g, rfl⟩ := modularImage_surjective M
  have hGd := FurtherTheory.IteratedJones.mem_degreePart_of_isMacdonaldPolynomial hG
  rw [(isTorusKnotElement_iff_smul hH.1 hGd ⟨he, h1⟩ ⟨hm, hl⟩ H c).1 hH, map_smul,
    LinearMap.smul_apply, polynomialRep_mul_unit hact, ← hm, ← add_zero (_ * _)]
  exact Submodule.smul_mem _ _ (FurtherTheory.IteratedJones.wordAction_mem_degreePart r g hGd
    FurtherTheory.IteratedJones.one_mem_degreePart)

section Values

variable {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
  (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))
include hR hV

/-- The superpolynomial from the value at the centred point, for each element `P_(m,l)`. -/
theorem isDAHASuperpolynomial_iff_evalRho {μ : YoungDiagram} {m l c : ℤ}
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n} {H : Algebra n (R ^ 2) V}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (hH : IsTorusKnotElement R V G m l H c)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    IsDAHASuperpolynomial n μ m l x c ↔
      x = (V ^ (c * (m * μ.card))).val * evalRho V (polynomialRep n (R ^ 2) V H 1) := by
  have hgen := independentParameters_sq_variables hR hV
  obtain ⟨hs, hd⟩ := polynomialRep_one_mem hgen hG hH
  constructor
  · rintro ⟨R', V', G', H', ε, hR', hV', hG', hH', hε, rfl⟩
    obtain rfl : R' = R := Units.ext (hR'.trans hR.symm)
    obtain rfl : V' = V := Units.ext (hV'.trans hV.symm)
    obtain rfl := hG'.unique hgen hG
    obtain rfl := isTorusKnotElement_unique hH hH'
    exact eval_eq_mul_evalRho hε hs hd
  · rintro rfl
    have hε := evalPoint_mon_eps fun j : Fin (n + 1) => V ^ (c + n - 2 * (j : ℤ))
    exact ⟨R, V, G, H, _, hR, hV, hG, hH, hε, (eval_eq_mul_evalRho hε hs hd).symm⟩

/-- **The source's `ε_N`** is the value at the principal point. -/
theorem isDAHASuperpolynomial_iff_evalPow {μ : YoungDiagram} {m l : ℤ}
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n} {H : Algebra n (R ^ 2) V}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (hH : IsTorusKnotElement R V G m l H)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    IsDAHASuperpolynomial n μ m l x ↔ x = evalPow V (polynomialRep n (R ^ 2) V H 1) := by
  rw [isDAHASuperpolynomial_iff_evalRho hR hV hG hH,
    ← FurtherTheory.IteratedJones.evalPow_eq_smul_evalRho
      (polynomialRep_one_mem (independentParameters_sq_variables hR hV) hG hH).2]

/-- **The superpolynomial is the DAHA-Jones polynomial times `P_μ(t^ρ)`**, up to a power of `t`: in
Cherednik's normalisation `c = 0` there is none. -/
theorem isDAHASuperpolynomial_iff {μ : YoungDiagram} {m l : ℤ}
    {F : FractionRing (MvPolynomial (Fin 2) ℚ)} (hF : IsJonesPolynomial n R V m l μ F)
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (x : FractionRing (MvPolynomial (Fin 2) ℚ)) (c : ℤ) :
    IsDAHASuperpolynomial n μ m l x c ↔
      x = (V ^ (c * (m + l) * μ.card)).val * (F * evalRho V G) := by
  obtain ⟨P, g, hP, hne, hg, rfl⟩ := hF
  obtain rfl := hP.unique (independentParameters_sq_variables hR hV) hG
  rw [isDAHASuperpolynomial_iff_evaluation hR hV hG hg, div_mul_cancel₀ _ hne]

/-- **The trefoil in the colour of one box** has in every rank the value
`q⁻³ (1 + q t - q t^N)` times that of the unknot. -/
theorem isDAHASuperpolynomial_trefoil {μ : YoungDiagram} (hμ : μ.card = 1)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    IsDAHASuperpolynomial n μ 3 2 x ↔
      x = (R ^ (-6 : ℤ)).val * (1 + R ^ 2 * V ^ 2 - R ^ 2 * (V ^ 2) ^ (n + 1)) *
        ∑ i ∈ Finset.range (n + 1), (V.val ^ 2) ^ i := by
  have hgen := independentParameters_sq_variables hR hV
  rw [isDAHASuperpolynomial_iff hR hV ((JonesPolynomialSanity.isJonesPolynomial_trefoil_iff
      (pow_ne_one_of_generic hgen n) hμ).2 rfl)
    ((FurtherTheory.OneBoxMacdonald.isMacdonaldPolynomial_iff (n := n) (R ^ 2) V hμ _).2 rfl),
    FurtherTheory.OneBoxMacdonald.evalRho_variableSum]
  have h : (V ^ ((n : ℤ) * (3 + 2) * μ.card)).val * (V ^ (-(4 * n : ℤ))).val *
      (V ^ (-(n : ℤ))).val = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, hμ]
    ring_nf
    simp
  rw [Units.val_mul]
  refine Eq.congr rfl ?_
  linear_combination ((R ^ (-6 : ℤ)).val * (1 + R ^ 2 * V ^ 2 - R ^ 2 * (V ^ 2) ^ (n + 1)) *
    ∑ i ∈ Finset.range (n + 1), (V.val ^ 2) ^ i) * h

/-- **The unknot `T(1, 0)` has the value `P_μ(t^(N-1), …, t, 1)`.** -/
theorem isDAHASuperpolynomial_unknot {μ : YoungDiagram}
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (x : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    IsDAHASuperpolynomial n μ 1 0 x ↔ x = evalPow V G := by
  obtain ⟨F, hF, -⟩ := JonesPolynomialSanity.existsUnique_isJonesPolynomial (n := n)
    (independentParameters_sq_variables hR hV) (isCoprime_one_left (x := (0 : ℤ))) hG.length_le
  obtain ⟨P, -, hP, hne, -⟩ := id hF
  rw [isDAHASuperpolynomial_iff hR hV (JonesPolynomialSanity.isJonesPolynomial_unknot hP hne) hG,
    one_mul, add_zero, mul_one, ← FurtherTheory.IteratedJones.evalPow_eq_smul_evalRho
      (FurtherTheory.IteratedJones.mem_degreePart_of_isMacdonaldPolynomial hG)]

/-- For two boxes in a row and `N = 2` the unknot has the value
`1 + t² + (1 + q) (1 - t) t / (1 - q t)`. -/
theorem isDAHASuperpolynomial_twoBox {μ : YoungDiagram} (h₀ : μ.rowLen 0 = 2)
    (h₁ : μ.rowLen 1 = 0) (x : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    IsDAHASuperpolynomial 1 μ 1 0 x ↔
      x = 1 + V ^ 4 + (1 + R ^ 2) * (1 - V ^ 2) / (1 - R ^ 2 * V ^ 2) * V ^ 2 := by
  obtain rfl : μ = MacdonaldSanity.twoBox := YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => by
    have h := μ.rowLen_anti 1 i
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, MacdonaldSanity.twoBox_rowLen]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [h₀]
    · simpa [hi.ne'] using (h hi).trans (h₁.le.trans (Nat.zero_le j)))
  have hgen := independentParameters_sq_variables hR hV
  have hq : ((R ^ 2 : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) ≠ 1 := fun h => by
    simpa using (hgen.eq_zero (a := 1) (b := 0) (by simpa using Units.ext h)).1
  have hqt : 1 - ((R ^ 2 : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) * V ^ 2 ≠ 0 := fun h => by
    simpa using (hgen.eq_zero (a := 1) (b := 2) (by
      rw [zpow_one]
      exact Units.ext (sub_eq_zero.1 h).symm)).1
  rw [isDAHASuperpolynomial_unknot hR hV (MacdonaldSanity.isMacdonald_two_two_variables _ _ hqt hq)]
  have h : ∀ a : Exponent 1, evalPow V (mon a : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) 1) =
      V.val ^ (2 * a 1) := fun a => by
    simp [mon, evalPow_single, Fin.sum_univ_two]
  simp [h]

end Values

/-- **Each torus knot and colour has exactly one superpolynomial** in each normalisation. -/
theorem existsUnique_isDAHASuperpolynomial {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1) {m l : ℤ}
    (hml : IsCoprime m l) (c : ℤ) : ∃! x, IsDAHASuperpolynomial n μ m l x c := by
  obtain ⟨R, V, hR, hV⟩ := exists_variable_units
  obtain ⟨F, hF, -⟩ := JonesPolynomialSanity.existsUnique_isJonesPolynomial (n := n)
    (independentParameters_sq_variables hR hV) hml hμ
  obtain ⟨G, g, hG, -⟩ := id hF
  exact ⟨_, (isDAHASuperpolynomial_iff hR hV hF hG _ c).2 rfl,
    fun y hy => (isDAHASuperpolynomial_iff hR hV hF hG y c).1 hy⟩

/-- Colours with more than `N` rows have no superpolynomial, and only torus knots have one. -/
theorem isDAHASuperpolynomial_imp {μ : YoungDiagram} {m l c : ℤ}
    {x : FractionRing (MvPolynomial (Fin 2) ℚ)} (h : IsDAHASuperpolynomial n μ m l x c) :
    μ.colLen 0 ≤ n + 1 ∧ IsCoprime m l := by
  obtain ⟨_, _, _, _, _, _, _, hG, hH, _⟩ := h
  exact ⟨hG.length_le, isCoprime_of_isTorusKnotElement hH⟩

/-- `T(m, l)` and `T(l, m)` have the same superpolynomial in each normalisation. -/
theorem isDAHASuperpolynomial_swap {μ : YoungDiagram} {m l c : ℤ}
    {x : FractionRing (MvPolynomial (Fin 2) ℚ)} :
    IsDAHASuperpolynomial n μ l m x c ↔ IsDAHASuperpolynomial n μ m l x c := by
  have key : ∀ {m l : ℤ}, IsDAHASuperpolynomial n μ l m x c →
      IsDAHASuperpolynomial n μ m l x c := by
    intro m l h
    obtain ⟨R, V, hR, hV⟩ := exists_variable_units
    obtain ⟨hμ, hml⟩ := isDAHASuperpolynomial_imp h
    obtain ⟨F, hF, -⟩ := JonesPolynomialSanity.existsUnique_isJonesPolynomial (n := n)
      (independentParameters_sq_variables hR hV) hml hμ
    obtain ⟨G, g, hG, -⟩ := id hF
    rw [isDAHASuperpolynomial_iff hR hV hF hG, add_comm] at h
    exact (isDAHASuperpolynomial_iff hR hV
      (JonesPolynomialSanity.isJonesPolynomial_symmetries.2.2 hF) hG _ _).2 h
  exact ⟨key, key⟩

end FurtherTheorems.RefinedTorusKnotsSanity

end
