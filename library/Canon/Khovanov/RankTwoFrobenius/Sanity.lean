/-
Tests for the rank two Frobenius algebras.
-/
import Canon.Frobenius.BaseChange.Sanity
import Canon.Khovanov.RankTwoFrobenius
import Canon.Khovanov.RankTwo.Sanity
import Canon.Khovanov.FrobeniusAlgebra
import Canon.Frobenius.Twist.Sanity
import Canon.Lemmas.Frobenius.QuadraticBaseChange
import Canon.Lemmas.Frobenius.RankTwoExistence
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the rank two Frobenius algebras

The structure maps of the bundled algebra on its basis, Khovanov's algebra at `h = t = 0`, a
non-example, and the universal case.  The systems `F₃` over `ℤ[t]` and `F₆` over `𝔽₂[H]` are
cases of it and `F₂` is a twist of the one at `h = t = 0`; the dual system is the one of `-h` and
`t`; every system that is free of rank two is a twist of one of these algebras, and the twists
have the structure constants of the system `F₄`, uniquely so for a given splitting element; `X ↦ X - a` changes the parameters, and when `2`
is invertible removes `h`.
-/

namespace KhovanovB

namespace RankTwoFrobeniusSanity

open scoped TensorProduct QuadraticAlgebra

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- Value. The structure maps of `rankTwoFrobenius h t` are the counit and comultiplication
above. -/
theorem frobenius_structure :
    HEq (Coalgebra.counit (R := R) (A := rankTwoFrobenius h t)) (rankTwoCounit h t) ∧
      HEq (Coalgebra.comul (R := R) (A := rankTwoFrobenius h t)) (rankTwoComul h t) :=
  ⟨HEq.rfl, HEq.rfl⟩

/-- Value. In the Frobenius algebra with parameters `h`, `t` an element of trace `1` solves
`x * x = h x + t`. -/
theorem frobenius_relation :
    ∃ x : rankTwoFrobenius h t, Coalgebra.counit (R := R) x = 1 ∧ x * x = h • x + t • 1 := by
  refine ⟨(ω : QuadraticAlgebra R t h), rfl, ?_⟩
  exact (QuadraticAlgebra.omega_mul_omega_eq_add).trans (add_comm _ _)

/-- Value. The bundled algebra is free on `1` and an element `x` with `x * x = h x + t`, the
counit takes `1` to `0` and `x` to `1`, and the comultiplication takes `1` to
`1 ⊗ x + x ⊗ 1 - h (1 ⊗ 1)` and `x` to `x ⊗ x + t (1 ⊗ 1)`. -/
theorem frobenius_values :
    Coalgebra.counit (R := R) (1 : rankTwoFrobenius h t) = 0 ∧
      ∃ x : rankTwoFrobenius h t,
        Function.Bijective (fun p : R × R => p.1 • (1 : rankTwoFrobenius h t) + p.2 • x) ∧
          x * x = h • x + t • 1 ∧ Coalgebra.counit (R := R) x = 1 ∧
          Coalgebra.comul (R := R) (1 : rankTwoFrobenius h t) =
            (1 : rankTwoFrobenius h t) ⊗ₜ[R] x + x ⊗ₜ[R] (1 : rankTwoFrobenius h t) -
              h • ((1 : rankTwoFrobenius h t) ⊗ₜ[R] (1 : rankTwoFrobenius h t)) ∧
          Coalgebra.comul (R := R) x =
            x ⊗ₜ[R] x +
              t • ((1 : rankTwoFrobenius h t) ⊗ₜ[R] (1 : rankTwoFrobenius h t)) := by
  refine ⟨rfl, (ω : QuadraticAlgebra R t h), ⟨fun p q e => ?_, fun z => ?_⟩, ?_, rfl,
    rankTwoComul_one h t, rankTwoComul_omega h t⟩
  · change (p.1 • (1 : QuadraticAlgebra R t h) + p.2 • (ω : QuadraticAlgebra R t h)) =
      q.1 • (1 : QuadraticAlgebra R t h) + q.2 • (ω : QuadraticAlgebra R t h) at e
    have h1 := congrArg QuadraticAlgebra.re e
    have h2 := congrArg QuadraticAlgebra.im e
    simp [-smul_eq_mul] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · let w : QuadraticAlgebra R t h := z
    refine ⟨(w.re, w.im), show (w.re • (1 : QuadraticAlgebra R t h) +
      w.im • (ω : QuadraticAlgebra R t h)) = w from ?_⟩
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · exact (QuadraticAlgebra.omega_mul_omega_eq_add).trans (add_comm _ _)

/-- Value. In the bundled algebra the element `X` itself has trace `1`, as in the source, and not
`-1` as after the twist by `-1`. -/
theorem frobenius_omega :
    Coalgebra.counit (R := R) (A := (rankTwoFrobenius h t).carrier)
      (ω : QuadraticAlgebra R t h) = (1 : R) :=
  rfl

/-- Property. The comultiplication is forced by the counit: every Frobenius coalgebra on the
algebra with `ε 1 = 0` and `ε X = 1` has `Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)` and
`Δ X = X ⊗ X + t (1 ⊗ 1)`. -/
theorem frobenius_comul_unique (c : Coalgebra R (QuadraticAlgebra R t h))
    (hc : @FrobeniusAlgebra R (QuadraticAlgebra R t h) _ _ _ c)
    (hε : c.counit = rankTwoCounit h t) :
    c.comul 1 = (1 : QuadraticAlgebra R t h) ⊗ₜ[R] ω + ω ⊗ₜ[R] (1 : QuadraticAlgebra R t h) -
        h • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) ∧
      c.comul ω = (ω : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
        t • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) := by
  have h0 := FrobeniusAlgebra.comul_eq_of_counit_eq c (rankTwoCoalgebra h t) hc
    (rankTwoCoalgebra_frobenius h t) hε
  rw [h0]
  exact ⟨rankTwoComul_one h t, rankTwoComul_omega h t⟩

/-- Give-back. At `h = t = 0` it is isomorphic, as a Frobenius algebra, to Khovanov's algebra
of dual numbers. -/
theorem frobenius_specialize_khovanov :
    ∃ e : rankTwoFrobenius (0 : R) 0 →ₐc[R] frobeniusAlgebra R, Function.Bijective e := by
  obtain ⟨hb, hε, hΔ⟩ := RankTwoSanity.specialize_khovanov (R := R)
  let e : rankTwoFrobenius (0 : R) 0 →ₐc[R] frobeniusAlgebra R :=
    { toFun := RankTwoSanity.toDualNumber (R := R)
      map_add' := map_add RankTwoSanity.toDualNumber
      map_smul' := map_smul RankTwoSanity.toDualNumber
      counit_comp := LinearMap.ext hε
      map_comp_comul := LinearMap.ext fun a => (hΔ a).symm
      map_one' := map_one RankTwoSanity.toDualNumber
      map_mul' := map_mul RankTwoSanity.toDualNumber }
  exact ⟨e, hb⟩

/-- Non-example. At `h = 1`, `t = 0` over a nonzero ring there is an element of counit `1` that
squares to itself; at `h = t = 0` there is none. -/
theorem frobenius_idempotent [Nontrivial R] :
    (∃ x : rankTwoFrobenius (1 : R) 0, Coalgebra.counit (R := R) x = 1 ∧ x * x = x) ∧
      ¬ ∃ x : rankTwoFrobenius (0 : R) 0, Coalgebra.counit (R := R) x = 1 ∧ x * x = x := by
  constructor
  · obtain ⟨x, h1, h2⟩ := frobenius_relation (1 : R) 0
    exact ⟨x, h1, by rw [h2]; simp⟩
  · rintro ⟨x, h1, h2⟩
    have him : QuadraticAlgebra.im (R := R) (a := 0) (b := 0) x = 1 := h1
    have e1 := congrArg (QuadraticAlgebra.re (R := R) (a := 0) (b := 0)) h2
    have e2 := congrArg (QuadraticAlgebra.im (R := R) (a := 0) (b := 0)) h2
    change _ * _ + 0 * _ * _ = _ at e1
    change _ * _ + _ * _ + 0 * _ * _ = _ at e2
    rw [him] at e1 e2
    refine one_ne_zero (α := R) ?_
    linear_combination (2 * QuadraticAlgebra.re (R := R) (a := 0) (b := 0) x - 1) * e2 -
      (4 : R) * e1

/-- Give-back. Over `ℤ[h, t]`, with the two different variables as the parameters, it is
Khovanov's `F₅`: carrier, counit and comultiplication are those of `X * X = h X + t`, and an
element of trace `1` solves this equation. -/
theorem universal_structure :
    (rankTwoFrobenius universalH universalT).carrier =
        QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) universalT universalH ∧
      universalH ≠ universalT ∧
      ∃ x : rankTwoFrobenius universalH universalT,
        Coalgebra.counit (R := MvPolynomial (Fin 2) ℤ) x = 1 ∧
          x * x = universalH • x + universalT • 1 :=
  ⟨rfl, fun e => absurd (MvPolynomial.X_injective e) (by decide),
    frobenius_relation universalH universalT⟩

/-- Property. The counit makes the algebra self-dual: only zero has trace `0` against every
element. -/
theorem frobenius_pairing_nondegenerate (a : rankTwoFrobenius h t)
    (ha : ∀ b : rankTwoFrobenius h t, Coalgebra.counit (R := R) (a * b) = 0) : a = 0 := by
  let w : QuadraticAlgebra R t h := a
  have e1 : (w * 1).im = 0 := ha (1 : QuadraticAlgebra R t h)
  have e2 : (w * ω).im = 0 := ha (ω : QuadraticAlgebra R t h)
  simp only [mul_one] at e1
  simp [e1] at e2
  exact (QuadraticAlgebra.ext e2 e1 : w = 0)

/-- Example. In characteristic two, with `t = 0`, it is Bar-Natan's system `F₆` over `𝔽₂[H]`:
`Δ 1 = 1 ⊗ X + X ⊗ 1 + H (1 ⊗ 1)` and `Δ X = X ⊗ X`, with `X * X = H X`. -/
theorem frobenius_barNatan :
    ∃ x : rankTwoFrobenius (Polynomial.X : Polynomial (ZMod 2)) 0,
      Coalgebra.counit (R := Polynomial (ZMod 2)) x = 1 ∧
      x * x = (Polynomial.X : Polynomial (ZMod 2)) • x ∧
      Coalgebra.comul (R := Polynomial (ZMod 2)) (1 : rankTwoFrobenius Polynomial.X 0) =
        1 ⊗ₜ x + x ⊗ₜ 1 + (Polynomial.X : Polynomial (ZMod 2)) • (1 ⊗ₜ 1) ∧
      Coalgebra.comul (R := Polynomial (ZMod 2)) x = x ⊗ₜ x := by
  have h1 : rankTwoComul (Polynomial.X : Polynomial (ZMod 2)) 0 1 =
      (1 : QuadraticAlgebra (Polynomial (ZMod 2)) 0 Polynomial.X) ⊗ₜ[Polynomial (ZMod 2)] ω +
        ω ⊗ₜ 1 + (Polynomial.X : Polynomial (ZMod 2)) • (1 ⊗ₜ 1) := by
    rw [rankTwoComul_one, sub_eq_iff_eq_add, add_assoc, ← add_smul]
    have hc : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X = 0 := by
      rw [← two_mul,
        show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from (Polynomial.C_ofNat 2).symm,
        show (2 : ZMod 2) = 0 from rfl, map_zero, zero_mul]
    rw [hc]
    simp
  have h2 : rankTwoComul (Polynomial.X : Polynomial (ZMod 2)) 0 ω =
      (ω : QuadraticAlgebra (Polynomial (ZMod 2)) 0 Polynomial.X) ⊗ₜ[Polynomial (ZMod 2)] ω := by
    rw [rankTwoComul_omega, zero_smul, add_zero]
  have h3 : (ω : QuadraticAlgebra (Polynomial (ZMod 2)) 0 Polynomial.X) * ω =
      (Polynomial.X : Polynomial (ZMod 2)) • ω := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, zero_add]
  exact ⟨(ω : QuadraticAlgebra (Polynomial (ZMod 2)) 0 Polynomial.X), rfl, h3, h1, h2⟩

/-- Example. Over `ℤ[t]`, with `h = 0`, it is the system `F₃`: `X * X = t`, `ε X = 1`,
`Δ 1 = 1 ⊗ X + X ⊗ 1` and `Δ X = X ⊗ X + t (1 ⊗ 1)`. -/
theorem frobenius_ringOfT :
    ∃ x : rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X,
      Coalgebra.counit (R := Polynomial ℤ) x = 1 ∧
      x * x = (Polynomial.X : Polynomial ℤ) • 1 ∧
      Coalgebra.comul (R := Polynomial ℤ) (1 : rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X) =
        1 ⊗ₜ x + x ⊗ₜ 1 ∧
      Coalgebra.comul (R := Polynomial ℤ) x =
        x ⊗ₜ x + (Polynomial.X : Polynomial ℤ) • (1 ⊗ₜ 1) := by
  have h1 : rankTwoComul (0 : Polynomial ℤ) Polynomial.X 1 =
      (1 : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0) ⊗ₜ[Polynomial ℤ] ω + ω ⊗ₜ 1 := by
    rw [rankTwoComul_one, zero_smul, sub_zero]
  have h3 : (ω : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0) * ω =
      (Polynomial.X : Polynomial ℤ) • 1 := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, add_zero]
  exact ⟨(ω : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0), rfl, h3, h1,
    rankTwoComul_omega 0 Polynomial.X⟩

/-- Example. Over `ℤ[c]` the twist of the system at `h = t = 0` by `1 - c X` is the system `F₂`,
with `ε 1 = -c`, `ε X = 1`, `Δ 1 = 1 ⊗ X + X ⊗ 1 + c X ⊗ X` and `Δ X = X ⊗ X`. -/
theorem frobenius_twist_ringOfC :
    let c : Polynomial ℤ := Polynomial.X
    let A := QuadraticAlgebra (Polynomial ℤ) (0 : Polynomial ℤ) 0
    let G := (rankTwoFrobenius (0 : Polynomial ℤ) 0).twist (CommFrobAlgCat.TwistSanity.oneSubMul c)
    (Coalgebra.counit (R := Polynomial ℤ) (A := G.carrier) (1 : A) : Polynomial ℤ) = -c ∧
      (Coalgebra.counit (R := Polynomial ℤ) (A := G.carrier) (ω : A) : Polynomial ℤ) = 1 ∧
      Coalgebra.comul (R := Polynomial ℤ) (A := G.carrier) (1 : A) =
        ((1 : A) ⊗ₜ[Polynomial ℤ] ω + ω ⊗ₜ[Polynomial ℤ] 1 + c • (ω ⊗ₜ[Polynomial ℤ] ω) :
          A ⊗[Polynomial ℤ] A) ∧
      Coalgebra.comul (R := Polynomial ℤ) (A := G.carrier) (ω : A) =
        ((ω : A) ⊗ₜ[Polynomial ℤ] ω : A ⊗[Polynomial ℤ] A) :=
  CommFrobAlgCat.TwistSanity.twist_rankTwo Polynomial.X

/-- The pairing of the algebra of `-h`, `t` with that of `h`, `t`: `1` and `X` of the first are
dual to `X` and `1` of the second. -/
def dualPairing : QuadraticAlgebra R t (-h) →ₗ[R] Module.Dual R (QuadraticAlgebra R t h) where
  toFun a := a.re • QuadraticAlgebra.imₗ t h + a.im • QuadraticAlgebra.reₗ t h
  map_add' a b := by ext x; simp; ring
  map_smul' r a := by ext x; simp; ring

/-- Property. The dual system is the one of `-h` and `t`: under a bijective pairing the unit,
product, counit and comultiplication of each are the counit, comultiplication, unit and product
of the other. -/
theorem frobenius_dual :
    Function.Bijective (dualPairing h t) ∧
      (∀ x : QuadraticAlgebra R t h, dualPairing h t 1 x =
        Coalgebra.counit (R := R) (A := (rankTwoFrobenius h t).carrier) x) ∧
      (∀ a : QuadraticAlgebra R t (-h), dualPairing h t a 1 =
        Coalgebra.counit (R := R) (A := (rankTwoFrobenius (-h) t).carrier) a) ∧
      (∀ a b x, dualPairing h t (a * b) x =
        LinearMap.mul' R R (TensorProduct.map (dualPairing h t a) (dualPairing h t b)
          (Coalgebra.comul (R := R) (A := (rankTwoFrobenius h t).carrier) x))) ∧
      ∀ a x y, dualPairing h t a (x * y) =
        LinearMap.mul' R R (TensorProduct.map ((dualPairing h t).flip x) ((dualPairing h t).flip y)
          (Coalgebra.comul (R := R) (A := (rankTwoFrobenius (-h) t).carrier) a)) := by
  refine ⟨⟨fun a b e => ?_, fun f => ⟨⟨f ω, f 1⟩, ?_⟩⟩, fun x => ?_, fun a => ?_, fun a b x => ?_,
    fun a x y => ?_⟩
  · have h1 := LinearMap.congr_fun e ω
    have h2 := LinearMap.congr_fun e 1
    simp [dualPairing] at h1 h2
    exact QuadraticAlgebra.ext h1 h2
  · exact rankTwo_linearMap_ext h t (by simp [dualPairing]) (by simp [dualPairing])
  · show dualPairing h t 1 x = rankTwoCounit h t x
    simp [dualPairing, rankTwoCounit]
  · show dualPairing h t a 1 = rankTwoCounit (-h) t a
    simp [dualPairing, rankTwoCounit]
  · show dualPairing h t (a * b) x = LinearMap.mul' R R
      (TensorProduct.map (dualPairing h t a) (dualPairing h t b) (rankTwoComul h t x))
    simp [dualPairing, rankTwoComul]
    ring
  · show dualPairing h t a (x * y) = LinearMap.mul' R R
      (TensorProduct.map ((dualPairing h t).flip x) ((dualPairing h t).flip y)
        (rankTwoComul (-h) t a))
    simp [dualPairing, rankTwoComul]
    ring

/-- Property. Every Frobenius algebra that is free of rank two is, as a Frobenius algebra, a twist
of the algebra of some `h` and `t`. -/
theorem frobenius_rankTwo_universal (F : CommFrobAlgCat.{u, u} R)
    (hF : Nonempty (Module.Basis (Fin 2) R F.carrier)) :
    ∃ (h t : R) (y : (rankTwoFrobenius h t).carrierˣ)
      (f : ((rankTwoFrobenius h t).twist y).carrier →ₐc[R] F.carrier), Function.Bijective f := by
  obtain ⟨h, t, φ, y, hy⟩ := RankTwoFrobenius.exists_algEquiv_twist hF
    (Coalgebra.counit : F.carrier →ₗ[R] R) FrobeniusAlgebra.bijective_counit_mulLeft
  let y' : (rankTwoFrobenius h t).carrierˣ :=
    Units.map φ.symm.toAlgHom.toRingHom.toMonoidHom y
  let e : ((rankTwoFrobenius h t).twist y').carrier ≃ₐ[R] F.carrier := φ
  obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e fun a => by
    let b : QuadraticAlgebra R t h := a
    show (Coalgebra.counit (φ b) : R) = rankTwoCounit h t (φ.symm y * b)
    rw [hy, map_mul, φ.symm_apply_apply]
    rfl
  refine ⟨h, t, y', f, ?_⟩
  have : ⇑f = ⇑e := funext hf
  rw [this]
  exact e.bijective

/-- Property. The change `X ↦ X - a` carries the system of `h`, `t` to the one of `h + 2 a` and
`t - h a - a²`, as Frobenius algebras. -/
theorem frobenius_shift (a : R) :
    ∃ f : (rankTwoFrobenius h t).carrier →ₐc[R]
        (rankTwoFrobenius (h + 2 * a) (t - h * a - a ^ 2)).carrier,
      Function.Bijective f ∧ f (ω : QuadraticAlgebra R t h) =
        (⟨-a, 1⟩ : QuadraticAlgebra R (t - h * a - a ^ 2) (h + 2 * a)) := by
  let f : QuadraticAlgebra R t h →ₐ[R] QuadraticAlgebra R (t - h * a - a ^ 2) (h + 2 * a) :=
    QuadraticAlgebra.lift ⟨⟨-a, 1⟩, by
      refine QuadraticAlgebra.ext ?_ ?_ <;> simp <;> ring⟩
  let g : QuadraticAlgebra R (t - h * a - a ^ 2) (h + 2 * a) →ₐ[R] QuadraticAlgebra R t h :=
    QuadraticAlgebra.lift ⟨⟨a, 1⟩, by
      refine QuadraticAlgebra.ext ?_ ?_ <;> simp <;> ring⟩
  have hf : ∀ z, f z = ⟨z.re - a * z.im, z.im⟩ := fun z => by
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [f, QuadraticAlgebra.lift]
    ring
  have hg : ∀ z, g z = ⟨z.re + a * z.im, z.im⟩ := fun z => by
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [g, QuadraticAlgebra.lift]
    ring
  have hgf : ∀ x, g (f x) = x := fun x => by
    rw [hf, hg]
    exact QuadraticAlgebra.ext (sub_add_cancel _ _) rfl
  have hfg : ∀ x, f (g x) = x := fun x => by
    rw [hg, hf]
    exact QuadraticAlgebra.ext (add_sub_cancel_right _ _) rfl
  let e₀ := AlgEquiv.ofBijective f
    ⟨Function.LeftInverse.injective hgf, Function.RightInverse.surjective hfg⟩
  let e : (rankTwoFrobenius h t).carrier ≃ₐ[R]
      (rankTwoFrobenius (h + 2 * a) (t - h * a - a ^ 2)).carrier := e₀
  obtain ⟨b, hb⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e fun z => by
    exact congrArg QuadraticAlgebra.im (hf z)
  refine ⟨b, ?_, (hb _).trans ((hf ω).trans ?_)⟩
  · rw [show ⇑b = ⇑e from funext hb]
    exact e.bijective
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp

/-- Property. When `2` is invertible `h` is removed by `X ↦ X + h/2`: the system of `h`, `t` is
that of `0` and `t + h²/4`. -/
theorem frobenius_remove_h [Invertible (2 : R)] :
    ∃ f : (rankTwoFrobenius h t).carrier →ₐc[R]
        (rankTwoFrobenius (0 : R) (t + h ^ 2 * ⅟(2 : R) ^ 2)).carrier, Function.Bijective f := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  have e₁ : h + 2 * (-(h * ⅟(2 : R))) = 0 := by linear_combination -h * h2
  have e₂ : t - h * (-(h * ⅟(2 : R))) - (-(h * ⅟(2 : R))) ^ 2 = t + h ^ 2 * ⅟(2 : R) ^ 2 := by
    linear_combination -(h ^ 2 * ⅟(2 : R)) * h2
  have key := frobenius_shift h t (-(h * ⅟(2 : R)))
  rw [e₁, e₂] at key
  exact ⟨key.choose, key.choose_spec.1⟩

/-- The comultiplication in coordinates. -/
theorem rankTwoComul_eq (z : QuadraticAlgebra R t h) :
    rankTwoComul h t z =
      z.re • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] ω + (ω : QuadraticAlgebra R t h) ⊗ₜ[R] 1 -
        h • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h))) +
      z.im • ((ω : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
        t • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h))) := by
  conv_lhs => rw [show z = z.re • 1 + z.im • ω by ext <;> simp]
  rw [map_add, map_smul, map_smul, rankTwoComul_one, rankTwoComul_omega]

/-- The counit twisted by `z` and the comultiplication twisted by `w`, for `z w = 1`, in
coordinates. -/
theorem twist_F4_values (z w : QuadraticAlgebra R t h) (hzw : z * w = 1) :
    ∃ a c e f : R, a * e - c * f = 0 ∧ a * f + c * h * f - c * e * t = 1 ∧
      rankTwoCounit h t (z * 1) = -c ∧ rankTwoCounit h t (z * ω) = a ∧
      rankTwoComul h t (w * 1) =
        (e * t - h * f) • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) +
          e • ((ω : QuadraticAlgebra R t h) ⊗ₜ[R] ω) +
          f • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] ω + (ω : QuadraticAlgebra R t h) ⊗ₜ[R] 1) ∧
      rankTwoComul h t (w * ω) =
        (f * t) • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)) +
          (e * t) • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
            (ω : QuadraticAlgebra R t h) ⊗ₜ[R] 1) +
          (f + e * h) • ((ω : QuadraticAlgebra R t h) ⊗ₜ[R] ω) := by
  have hre := congrArg QuadraticAlgebra.re hzw
  have him := congrArg QuadraticAlgebra.im hzw
  simp at hre him
  refine ⟨z.re + h * z.im, -z.im, w.im, w.re, by linear_combination him,
    by linear_combination hre, by simp [rankTwoCounit], by simp [rankTwoCounit], ?_, ?_⟩
  · rw [mul_one, rankTwoComul_eq h t w]
    module
  · have hwre : (w * ω).re = t * w.im := by simp
    have hwim : (w * ω).im = w.re + h * w.im := by simp
    rw [rankTwoComul_eq h t (w * ω), hwre, hwim]
    module

/-- Property. Every twist has the structure constants of the system `F₄`: there are `a`, `c`,
`e`, `f` with `a e - c f = 0` and `a f + c h f - c e t = 1` such that `ε 1 = -c`, `ε X = a`,
`Δ 1 = (e t - h f) 1 ⊗ 1 + e X ⊗ X + f (1 ⊗ X + X ⊗ 1)` and
`Δ X = f t 1 ⊗ 1 + e t (1 ⊗ X + X ⊗ 1) + (f + e h) X ⊗ X`. -/
theorem frobenius_twist_F4 (y : (rankTwoFrobenius h t).carrierˣ) :
    let A := QuadraticAlgebra R t h
    let G := (rankTwoFrobenius h t).twist y
    ∃ a c e f : R, a * e - c * f = 0 ∧ a * f + c * h * f - c * e * t = 1 ∧
      (Coalgebra.counit (R := R) (A := G.carrier) (1 : A) : R) = -c ∧
      (Coalgebra.counit (R := R) (A := G.carrier) (ω : A) : R) = a ∧
      Coalgebra.comul (R := R) (A := G.carrier) (1 : A) =
        ((e * t - h * f) • ((1 : A) ⊗ₜ[R] (1 : A)) + e • ((ω : A) ⊗ₜ[R] ω) +
          f • ((1 : A) ⊗ₜ[R] ω + (ω : A) ⊗ₜ[R] 1) : A ⊗[R] A) ∧
      Coalgebra.comul (R := R) (A := G.carrier) (ω : A) =
        ((f * t) • ((1 : A) ⊗ₜ[R] (1 : A)) + (e * t) • ((1 : A) ⊗ₜ[R] ω + (ω : A) ⊗ₜ[R] 1) +
          (f + e * h) • ((ω : A) ⊗ₜ[R] ω) : A ⊗[R] A) := by
  exact twist_F4_values h t y.val y.inv y.val_inv

/-- Property. Khovanov's proposition on `F₄`: for a system `F` and an element `x` with `1`, `x` a
basis there are unique `a`, `c`, `e`, `f`, `h`, `t` with `a e - c f = 0`,
`a f + c h f - c e t = 1` that give the structure maps of `F` on this basis by the formulas of
`F₄`, and `F` is then a twist of the system of `h` and `t`, by a map sending `X` to `x`. -/
theorem frobenius_universal_F4 (F : CommFrobAlgCat.{u, u} R) (x : F)
    (hx : Function.Bijective fun p : R × R => p.1 • (1 : F) + p.2 • x) :
    ∃! q : R × R × R × R × R × R,
      let ⟨a, c, e, f, h, t⟩ := q
      a * e - c * f = 0 ∧ a * f + c * h * f - c * e * t = 1 ∧ x * x = h • x + t • 1 ∧
        Coalgebra.counit (R := R) (1 : F) = -c ∧ Coalgebra.counit (R := R) x = a ∧
        Coalgebra.comul (R := R) (1 : F) =
          (e * t - h * f) • ((1 : F) ⊗ₜ[R] (1 : F)) + e • (x ⊗ₜ[R] x) +
            f • ((1 : F) ⊗ₜ[R] x + x ⊗ₜ[R] (1 : F)) ∧
        Coalgebra.comul (R := R) x =
          (f * t) • ((1 : F) ⊗ₜ[R] (1 : F)) + (e * t) • ((1 : F) ⊗ₜ[R] x + x ⊗ₜ[R] (1 : F)) +
            (f + e * h) • (x ⊗ₜ[R] x) ∧
        ∃ (y : (rankTwoFrobenius h t).carrierˣ)
          (φ : ((rankTwoFrobenius h t).twist y).carrier →ₐc[R] F.carrier),
          Function.Bijective φ ∧ φ (ω : QuadraticAlgebra R t h) = x := by
  let P := LinearEquiv.ofBijective
    ((LinearMap.fst R R R).smulRight (1 : F) + (LinearMap.snd R R R).smulRight x) hx
  obtain ⟨t, h, hsq⟩ : ∃ t h : R, x * x = t • (1 : F) + h • x :=
    let ⟨p, hp⟩ := hx.2 (x * x); ⟨p.1, p.2, hp.symm⟩
  let φ₀ : QuadraticAlgebra R t h →ₐ[R] F := QuadraticAlgebra.lift ⟨x, hsq⟩
  have hφ : ∀ z, φ₀ z = z.re • (1 : F) + z.im • x := fun z => by
    simp [φ₀, QuadraticAlgebra.lift]
  have hb : Function.Bijective φ₀ := by
    refine ⟨fun z w hzw => ?_, fun a => ?_⟩
    · rw [hφ, hφ] at hzw
      have := hx.1 (a₁ := (z.re, z.im)) (a₂ := (w.re, w.im)) hzw
      exact QuadraticAlgebra.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
    · obtain ⟨p, hp⟩ := hx.2 a
      exact ⟨⟨p.1, p.2⟩, (hφ _).trans hp⟩
  let φ₁ : QuadraticAlgebra R t h ≃ₐ[R] F := AlgEquiv.ofBijective φ₀ hb
  obtain ⟨b, hbim⟩ := FrobeniusAlgebra.bijective_counit_mulLeft (R := R) (A := F.carrier) |>.2
    ((QuadraticAlgebra.imₗ (R := R) (a := t) (b := h)) ∘ₗ φ₁.symm.toAlgHom.toLinearMap)
  let y₀ : QuadraticAlgebra R t h :=
    ⟨Coalgebra.counit (R := R) x - h * Coalgebra.counit (R := R) (1 : F),
      Coalgebra.counit (R := R) (1 : F)⟩
  have key : ∀ z, Coalgebra.counit (R := R) (φ₀ z) = (y₀ * z).im := fun z => by
    rw [hφ]
    simp [y₀]
    ring
  have hb' : ∀ z, (y₀ * φ₁.symm b * z).im = z.im := fun z => by
    have := LinearMap.congr_fun hbim (φ₁ z)
    simp at this
    rw [mul_assoc, ← key]
    show Coalgebra.counit (R := R) (φ₁ (φ₁.symm b * z)) = z.im
    rw [map_mul, φ₁.apply_symm_apply, this]
  have hy : y₀ * φ₁.symm b = 1 :=
    RankTwoFrobenius.eq_of_im_eq (by simpa using hb' 1) (by rw [one_mul]; exact hb' _)
  let y : (rankTwoFrobenius h t).carrierˣ :=
    ⟨y₀, φ₁.symm b, hy, ((mul_comm (φ₁.symm b) y₀).trans hy :)⟩
  let φ₂ : ((rankTwoFrobenius h t).twist y).carrier ≃ₐ[R] F.carrier := φ₁
  obtain ⟨φ, hφeq⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv φ₂ fun z => key z
  have hφω : φ (ω : QuadraticAlgebra R t h) = x := (hφeq _).trans ((hφ _).trans (by simp))
  have hone : φ₁ 1 = 1 := map_one φ₁
  have homega : φ₁ ω = x := (hφ _).trans (by simp)
  have hε : ∀ z, Coalgebra.counit (R := R) (φ₁ z) = rankTwoCounit h t (y₀ * z) := key
  have push : ∀ z, Coalgebra.comul (R := R) (φ₁ z) =
      TensorProduct.map φ₁.toLinearMap φ₁.toLinearMap (rankTwoComul h t (φ₁.symm b * z)) :=
    fun z => FrobeniusAlgebra.comul_algEquiv φ₂ (fun w => key w) z
  obtain ⟨a, c, e, f, r₁, r₂, e₁, e₂, d₁, d₂⟩ :=
    twist_F4_values h t y₀ (φ₁.symm b) hy
  have w₁ : Coalgebra.counit (R := R) (1 : F) = -c := by rw [← hone, hε, e₁]
  have w₂ : Coalgebra.counit (R := R) x = a := by rw [← homega, hε, e₂]
  have w₃ : Coalgebra.comul (R := R) (1 : F) =
      (e * t - h * f) • ((1 : F) ⊗ₜ[R] (1 : F)) + e • (x ⊗ₜ[R] x) +
        f • ((1 : F) ⊗ₜ[R] x + x ⊗ₜ[R] (1 : F)) := by
    rw [← hone, push, d₁]
    simp [homega]
  have w₄ : Coalgebra.comul (R := R) x =
      (f * t) • ((1 : F) ⊗ₜ[R] (1 : F)) + (e * t) • ((1 : F) ⊗ₜ[R] x + x ⊗ₜ[R] (1 : F)) +
        (f + e * h) • (x ⊗ₜ[R] x) := by
    rw [← homega, push, d₂]
    simp [homega]
  refine ⟨(a, c, e, f, h, t), ⟨r₁, r₂, by rw [hsq, add_comm], w₁, w₂, w₃, w₄, y, φ, ?_, hφω⟩, ?_⟩
  · rw [show ⇑φ = ⇑φ₂ from funext hφeq]
    exact φ₂.bijective
  · rintro ⟨a', c', e', f', h', t'⟩ ⟨-, -, s, u₁, u₂, v, -, -⟩
    have hp : ((t', h') : R × R) = (t, h) := hx.1 (by
      show t' • (1 : F) + h' • x = t • (1 : F) + h • x
      rw [← hsq, s, add_comm])
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hp
    rw [v] at w₃
    have hP₀ : P.symm (1 : F) = (1, 0) := P.symm_apply_eq.2 (show (1 : F) = (1 : R) • (1 : F) + (0 : R) • x by simp)
    have hP₁ : P.symm x = (0, 1) :=
      P.symm_apply_eq.2 (show x = (0 : R) • (1 : F) + (1 : R) • x by simp)
    let p₁ : F →ₗ[R] R := LinearMap.fst R R R ∘ₗ P.symm.toLinearMap
    let p₂ : F →ₗ[R] R := LinearMap.snd R R R ∘ₗ P.symm.toLinearMap
    have we := congrArg (fun T => LinearMap.mul' R R (TensorProduct.map p₂ p₂ T)) w₃
    have wf := congrArg (fun T => LinearMap.mul' R R (TensorProduct.map p₁ p₂ T)) w₃
    simp [p₁, p₂, hP₀, hP₁] at we wf
    rw [u₁] at w₁
    rw [u₂] at w₂
    simp [we, wf, w₂, neg_injective w₁]

/-- Property. Reversing the sign of both the counit and the comultiplication gives an isomorphic
system, by `X ↦ h - X`. -/
theorem frobenius_twist_neg_one :
    ∃ f : ((rankTwoFrobenius h t).twist (-1)).carrier →ₐc[R] (rankTwoFrobenius h t).carrier,
      Function.Bijective f ∧ f (ω : QuadraticAlgebra R t h) =
        (⟨h, -1⟩ : QuadraticAlgebra R t h) := by
  let s : QuadraticAlgebra R t h →ₐ[R] QuadraticAlgebra R t h :=
    QuadraticAlgebra.lift ⟨⟨h, -1⟩, by refine QuadraticAlgebra.ext ?_ ?_ <;> simp [add_comm]⟩
  have hs : ∀ z, s z = ⟨z.re + h * z.im, -z.im⟩ := fun z => by
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [s, QuadraticAlgebra.lift]
    ring
  have hss : ∀ z, s (s z) = z := fun z => by
    rw [hs, hs]
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp
  let e₀ := AlgEquiv.ofBijective s (Function.Involutive.bijective hss)
  let e : ((rankTwoFrobenius h t).twist (-1)).carrier ≃ₐ[R] (rankTwoFrobenius h t).carrier := e₀
  obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e fun z => by
    let w : QuadraticAlgebra R t h := z
    show (s w).im = ((-1 : QuadraticAlgebra R t h) * w).im
    simp [hs]
  refine ⟨f, ?_, (hf _).trans ((hs ω).trans ?_)⟩
  · rw [show ⇑f = ⇑e from funext hf]
    exact e.bijective
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp

/-- Property. `F₅` is universal among these systems: for any two elements of a commutative ring
exactly one homomorphism from `ℤ[h, t]` takes `h` and `t` to them, and the base change of `F₅`
along it is their system. -/
theorem universal_parameters {R₀ : Type} [CommRing R₀] (h t : R₀) :
    (∃! ψ : MvPolynomial (Fin 2) ℤ →+* R₀, ψ universalH = h ∧ ψ universalT = t) ∧
      ∀ ψ : MvPolynomial (Fin 2) ℤ →+* R₀, ψ universalH = h → ψ universalT = t →
        Nonempty ((rankTwoFrobenius universalH universalT).baseChange ψ ≅
          rankTwoFrobenius h t) := by
  refine ⟨⟨MvPolynomial.eval₂Hom (Int.castRingHom R₀) ![h, t], by simp [universalH, universalT],
    fun ψ hψ => MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_⟩, fun ψ hh ht => ?_⟩
  · fin_cases i
    · simpa [universalH] using hψ.1
    · simpa [universalT] using hψ.2
  · subst hh ht
    exact ⟨(CommFrobAlgCat.BaseChangeSanity.exists_baseChange_rankTwo_iso ψ _ _).choose⟩

end RankTwoFrobeniusSanity

end KhovanovB
