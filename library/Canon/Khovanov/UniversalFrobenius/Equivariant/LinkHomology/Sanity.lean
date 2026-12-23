/-
Tests for the link homology of the equivariant rank two Frobenius system.
-/
import Canon.Frobenius.BaseChange.Sanity
import Canon.Khovanov.RankTwoComplex.Sanity
import Canon.Khovanov.RankTwoFrobenius.Sanity
import Canon.Khovanov.RankTwoGrading
import Canon.Khovanov.UniversalFrobenius.Equivariant.LinkHomology
import Canon.Khovanov.UniversalFrobenius.Equivariant.Sanity
import Canon.Lemmas.FurtherTheory.FibreIntegration.UnitaryRingIso
import Canon.Lemmas.FurtherTheory.FibreIntegration.SystemComparison
import Canon.Khovanov.Lee
import Canon.Lemmas.Khovanov.RankTwoHomologyPart
import Canon.Lemmas.Khovanov.RankTwoInvariance
import Canon.Lemmas.Khovanov.RankTwoShift
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Lemmas.Lee.PlanarCube
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Diagram.Presents
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for the link homology of the equivariant Frobenius system

* The system has integration as its counit, `A_G` is free on `1` and the class `X` of the quotient
  bundle, and its comultiplication is `Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`, `Δ X = X ⊗ X + t (1 ⊗ 1)`
  with `h = c₁` and `t = -c₂`; it is the only Frobenius structure with this counit.
* The counit lowers the degree by two and has `ε X² = c₁`, `ε X³ = c₁² - c₂`; the handle element
  squares to `c₁² - 4 c₂`, so the system is none of `F₁`, `F₃`, `F₇` over `R_G`.
* Its quotients by `(h)` and `(t)` are `F₃` over `ℤ[t]` and `F₇` over `ℤ[h]`, the latter `F₆`
  modulo `2`, and its dual is the system with `-h` in place of `h`.
* Every other class of degree `2` that integrates to `1` gives parameters with the same link
  homology, linearly over `R_G` and with the bidegrees; the negative of `X` is no such class.
* The link homology exists for every diagram, as the standard signs are a sign assignment; it does
  not depend on the signs and is the same for diagrams of isotopic oriented links.
* At `h = t = 0` it becomes Khovanov homology, the case of the system `F₁`, and at `h = 0`, `t = 1`
  over the rationals Lee homology, of dimension `2 ^ m` for `m` components.
* The homology of the round circle is `A_G{-1}` and that of two circles `A ⊗ A`; on the two curls
  with one crossing the homology vanishes off the place `0` and has the degrees of the circle. The
  Hopf link with two positive crossings has homology in the place `2` and none in `-2`.
-/

namespace KhovanovB

open AlgebraicTopology MulAction DirectSum Diagram CategoryTheory FurtherTheory
open scoped LinearAlgebra.Projectivization QuadraticAlgebra TensorProduct

namespace EquivariantSystemSanity

open EquivariantFrobeniusSystem (quotientClass isQuotientChernClass_quotientClass h t h_mem t_mem linkHomology linkHomologyPart)

attribute [local instance] equivariantLineAlgebra

/-- The class `c₁` as an element of `H^*(BU(2))`. -/
noncomputable abbrev ringChernOne : EquivariantPointRing :=
  DirectSum.of (fun k => singularCohomologyB ℤ
    (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 2 chernOne

/-- The class `c₂` as an element of `H^*(BU(2))`. -/
noncomputable abbrev ringChernTwo : EquivariantPointRing :=
  DirectSum.of (fun k => singularCohomologyB ℤ
    (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 4 chernTwo

/-- Khovanov's signs are a sign assignment of every diagram. -/
theorem signs (D : PD) : IsSignAssignment D edgeSign :=
  SignAssignmentSanity.isSignAssignment_edgeSign D

/-- A class of `A_G` as an element of the system. -/
noncomputable abbrev toSystem (x : EquivariantLineRing) : EquivariantFrobeniusSystem.carrier := x

/-- Uniqueness. The counit of the system is the only integration along the fibre. -/
theorem eq_equivariantIntegration {f : EquivariantLineRing →+ EquivariantPointRing}
    (hf : IsFibreIntegration f) : f = equivariantIntegration :=
  existsUnique_fibreIntegration.unique hf isFibreIntegration_equivariantIntegration

/-- Give-back. The counit of the system is integration along the fibre, which takes
`π^* a + π^* b X` to `b`, and `A_G` is free on `1` and `X`. -/
theorem counit_and_free :
    (∀ x : EquivariantLineRing,
        Coalgebra.counit (R := EquivariantPointRing) (toSystem x) = equivariantIntegration x) ∧
      (∀ a b, equivariantIntegration (linePullback a + linePullback b * EquivariantFrobeniusSystem.X) =
        b) ∧
      Function.Bijective fun p : EquivariantPointRing × EquivariantPointRing =>
        linePullback p.1 + linePullback p.2 * EquivariantFrobeniusSystem.X :=
  ⟨fun _ => rfl, fun a b =>
    FurtherTheory.apply_add isFibreIntegration_equivariantIntegration isQuotientChernClass_quotientClass a b,
    EquivariantFrobeniusSystem.free⟩

/-- Value. The parameters are `h = c₁` and `t = -c₂`: those of the universal system. -/
theorem parameters : h = ringChernOne ∧ t = -ringChernTwo := by
  obtain ⟨φ, ψ, h₀, h₁, h₂, -, -, hπ, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  obtain ⟨e₀, e₁⟩ := FurtherTheory.map_parameters φ ψ hπ
    (h₂.trans EquivariantFrobeniusSystem.X_eq.symm)
  exact ⟨e₀.symm.trans h₀, e₁.symm.trans h₁⟩

/-- Value. The comultiplication of the system is that of the source:
`Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)` and `Δ X = X ⊗ X + t (1 ⊗ 1)`. -/
theorem comul_values :
    Coalgebra.comul (R := EquivariantPointRing) (1 : EquivariantFrobeniusSystem.carrier) =
        1 ⊗ₜ toSystem EquivariantFrobeniusSystem.X + toSystem EquivariantFrobeniusSystem.X ⊗ₜ 1 -
          ringChernOne • ((1 : EquivariantFrobeniusSystem.carrier) ⊗ₜ[EquivariantPointRing]
            (1 : EquivariantFrobeniusSystem.carrier)) ∧
      Coalgebra.comul (R := EquivariantPointRing) (toSystem EquivariantFrobeniusSystem.X) =
        toSystem EquivariantFrobeniusSystem.X ⊗ₜ toSystem EquivariantFrobeniusSystem.X +
          (-ringChernTwo) • ((1 : EquivariantFrobeniusSystem.carrier) ⊗ₜ[EquivariantPointRing]
            (1 : EquivariantFrobeniusSystem.carrier)) := by
  obtain ⟨e, he⟩ := FurtherTheory.exists_rankTwoFrobenius_iso
  let f : (rankTwoFrobenius h t).carrier →ₐc[EquivariantPointRing]
    EquivariantFrobeniusSystem.carrier := e.hom
  let L : QuadraticAlgebra EquivariantPointRing t h →ₗ[EquivariantPointRing]
    EquivariantFrobeniusSystem.carrier := f.toCoalgHom.toLinearMap
  have hc : ∀ a, Coalgebra.comul (R := EquivariantPointRing) (L a) =
      TensorProduct.map L L (rankTwoComul h t a) := fun a =>
    (CoalgHomClass.map_comp_comul_apply (A := (rankTwoFrobenius h t).carrier) f a).symm
  have one : L 1 = 1 := map_one f
  have hX : L ω = toSystem EquivariantFrobeniusSystem.X := he
  have h1 := hc 1
  have h2 := hc ω
  rw [rankTwoComul_one] at h1
  rw [rankTwoComul_omega] at h2
  simp only [map_add, map_sub, map_smul, TensorProduct.map_tmul, one, hX] at h1 h2
  rw [← parameters.1, ← parameters.2]
  exact ⟨h1, h2⟩

/-- The system is the rank two algebra of `c₁` and `-c₂`, by an isomorphism that takes the
generator to the class of the quotient bundle. -/
theorem exists_systemIso :
    ∃ e : rankTwoFrobenius ringChernOne (-ringChernTwo) ≅ EquivariantFrobeniusSystem,
      e.hom (ω : QuadraticAlgebra EquivariantPointRing (-ringChernTwo) ringChernOne) =
        EquivariantFrobeniusSystem.X := by
  rw [← parameters.1, ← parameters.2]
  exact FurtherTheory.exists_rankTwoFrobenius_iso

/-- The same map read on the quadratic algebra: bijective, with the generator going to `X`, and
compatible with counit and comultiplication. -/
theorem exists_systemMap :
    ∃ F : QuadraticAlgebra EquivariantPointRing (-ringChernTwo) ringChernOne →ₐ[EquivariantPointRing]
        EquivariantFrobeniusSystem.carrier,
      Function.Bijective F ∧ F ω = toSystem EquivariantFrobeniusSystem.X ∧
      (∀ a, Coalgebra.counit (R := EquivariantPointRing) (F a) =
        rankTwoCounit ringChernOne (-ringChernTwo) a) ∧
      ∀ a, Coalgebra.comul (R := EquivariantPointRing) (F a) =
        TensorProduct.map F.toLinearMap F.toLinearMap
          (rankTwoComul ringChernOne (-ringChernTwo) a) := by
  obtain ⟨e, he⟩ := exists_systemIso
  let f : (rankTwoFrobenius ringChernOne (-ringChernTwo)).carrier →ₐc[EquivariantPointRing]
    EquivariantFrobeniusSystem.carrier := e.hom
  exact ⟨(f : (rankTwoFrobenius ringChernOne (-ringChernTwo)).carrier →ₐ[EquivariantPointRing]
      EquivariantFrobeniusSystem.carrier), FrobeniusAlgebra.bialgHom_bijective f, he,
    CoalgHomClass.counit_comp_apply f, fun a => (CoalgHomClass.map_comp_comul_apply
      (A := (rankTwoFrobenius ringChernOne (-ringChernTwo)).carrier) f a).symm⟩

/-- Value. `ε 1 = 0`, `ε X = 1`, `ε X² = h` and `ε X³ = h² + t`, for `h = c₁` and `t = -c₂`. -/
theorem counit_values :
    Coalgebra.counit (R := EquivariantPointRing) (1 : EquivariantFrobeniusSystem.carrier) = 0 ∧
      Coalgebra.counit (R := EquivariantPointRing) (toSystem EquivariantFrobeniusSystem.X) = 1 ∧
      Coalgebra.counit (R := EquivariantPointRing)
        (toSystem EquivariantFrobeniusSystem.X * toSystem EquivariantFrobeniusSystem.X) =
          ringChernOne ∧
      Coalgebra.counit (R := EquivariantPointRing)
        (toSystem EquivariantFrobeniusSystem.X * toSystem EquivariantFrobeniusSystem.X *
          toSystem EquivariantFrobeniusSystem.X) = ringChernOne ^ 2 - ringChernTwo := by
  obtain ⟨F, -, hX, hε, -⟩ := exists_systemMap
  rw [← hX, ← map_one F, ← map_mul F, ← map_mul F, hε, hε, hε, hε]
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [rankTwoCounit]
  ring

/-- Property. The counit lowers the degree by two. -/
theorem counit_degree (n : ℕ) (x : singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)) :
    Coalgebra.counit (R := EquivariantPointRing) (toSystem (DirectSum.of (fun k =>
      singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k)
        (n + 2) x)) ∈ equivariantPointGrading n := by
  obtain ⟨-, ψ, -, hψ⟩ := isFibreIntegration_equivariantIntegration
  obtain ⟨b, c, hc, -, e⟩ := hψ n x
  exact mem_equivariantPointGrading_iff.2 ⟨_, e⟩

/-- Value. For `Y = h - X` one has `X + Y = h` and `X Y = -t`: the two roots have the elementary
symmetric functions `c₁` and `c₂`. -/
theorem roots :
    let X := toSystem EquivariantFrobeniusSystem.X
    let Y := algebraMap EquivariantPointRing EquivariantFrobeniusSystem.carrier ringChernOne - X
    X + Y = algebraMap EquivariantPointRing EquivariantFrobeniusSystem.carrier ringChernOne ∧
      X * Y = algebraMap EquivariantPointRing EquivariantFrobeniusSystem.carrier ringChernTwo := by
  refine ⟨add_sub_cancel _ _, ?_⟩
  obtain ⟨F, -, hX, -⟩ := exists_systemMap
  rw [← hX, ← F.commutes, ← F.commutes, ← map_sub, ← map_mul]
  exact congrArg F (QuadraticAlgebra.ext (by simp) (by simp))

/-- In the rank two algebra the handle element `m (Δ 1)` is `2 X - h`. -/
theorem rankTwo_handle {R : Type} [CommRing R] (a b : R) :
    LinearMap.mul' R (QuadraticAlgebra R b a) (rankTwoComul a b 1) = ⟨-a, 2⟩ := by
  rw [rankTwoComul_one]
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [one_add_one_eq_two]

/-- A map of algebras that is compatible with comultiplications takes the handle element to the
handle element. -/
theorem map_handle {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (F : A →ₐ[R] B) (w : TensorProduct R A A) :
    LinearMap.mul' R B (TensorProduct.map F.toLinearMap F.toLinearMap w) =
      F (LinearMap.mul' R A w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Value. The handle element `z = m (Δ 1)` has `z² = h² + 4 t = c₁² - 4 c₂`, and the torus
`ε z` evaluates to `2`. -/
theorem handle_element :
    let z : EquivariantFrobeniusSystem.carrier :=
      LinearMap.mul' EquivariantPointRing _ (Coalgebra.comul (R := EquivariantPointRing) 1)
    z * z = algebraMap EquivariantPointRing EquivariantFrobeniusSystem.carrier
        (ringChernOne ^ 2 - 4 * ringChernTwo) ∧
      Coalgebra.counit (R := EquivariantPointRing) z = 2 := by
  intro z
  obtain ⟨F, -, -, hε, hΔ⟩ := exists_systemMap
  have hz : z = F ⟨-ringChernOne, 2⟩ := by
    show LinearMap.mul' _ _ _ = _
    rw [← map_one F, hΔ, map_handle, rankTwo_handle]
  refine ⟨?_, ?_⟩
  · rw [hz, ← map_mul, ← F.commutes]
    refine congrArg F (QuadraticAlgebra.ext ?_ ?_) <;> simp [pow_two] <;> ring
  · rw [hz, hε]
    rfl

/-- Uniqueness. Isomorphic rank two parameters have the discriminant `c₁² - 4 c₂` of the
system. -/
theorem discriminant_eq_of_iso {a b : EquivariantPointRing}
    (i : rankTwoFrobenius a b ≅ EquivariantFrobeniusSystem) :
    a ^ 2 + 4 * b = ringChernOne ^ 2 - 4 * ringChernTwo := by
  let f : (rankTwoFrobenius a b).carrier →ₐc[EquivariantPointRing]
    EquivariantFrobeniusSystem.carrier := i.hom
  let G : QuadraticAlgebra EquivariantPointRing b a →ₐ[EquivariantPointRing]
    EquivariantFrobeniusSystem.carrier := (f : (rankTwoFrobenius a b).carrier →ₐ[EquivariantPointRing]
      EquivariantFrobeniusSystem.carrier)
  have hG : ∀ x, Coalgebra.comul (R := EquivariantPointRing) (G x) =
      TensorProduct.map G.toLinearMap G.toLinearMap (rankTwoComul a b x) := fun x =>
    (CoalgHomClass.map_comp_comul_apply (A := (rankTwoFrobenius a b).carrier) f x).symm
  have hinj : Function.Injective G := FrobeniusAlgebra.bialgHom_injective f
  have h1 := handle_element.1
  rw [← map_one G, hG, map_handle, rankTwo_handle, ← map_mul, ← G.commutes] at h1
  have h3 := congrArg QuadraticAlgebra.re (hinj h1)
  simp [pow_two] at h3
  linear_combination h3

/-- Non-examples. The system is none of the systems `F₁`, `F₃`, `F₇` with the scalars extended to
`R_G`, nor the one with the other sign of `t`; and `h ≠ -h`, so it is not its own dual in the
basis `1`, `X`. -/
theorem not_nonempty_iso_specialisations :
    IsEmpty (rankTwoFrobenius (0 : EquivariantPointRing) 0 ≅ EquivariantFrobeniusSystem) ∧
      IsEmpty (rankTwoFrobenius 0 (-ringChernTwo) ≅ EquivariantFrobeniusSystem) ∧
      IsEmpty (rankTwoFrobenius ringChernOne 0 ≅ EquivariantFrobeniusSystem) ∧
      IsEmpty (rankTwoFrobenius ringChernOne ringChernTwo ≅ EquivariantFrobeniusSystem) ∧
      -ringChernOne ≠ ringChernOne := by
  obtain ⟨φ, ψ, h₀, h₁, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  have h₂ : φ (-MvPolynomial.X 1) = ringChernTwo := by rw [map_neg, h₁, neg_neg]
  have h₀' : φ (MvPolynomial.X 0) = ringChernOne := h₀
  have h₄ : φ 4 = 4 := map_ofNat φ 4
  have key : ∀ p, φ p = ringChernOne ^ 2 - 4 * ringChernTwo →
      p = MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 1 := fun p hp => φ.injective (by
    rw [hp, ← h₀', ← h₂]
    simp [sub_eq_add_neg, h₄])
  refine ⟨⟨fun i => ?_⟩, ⟨fun i => ?_⟩, ⟨fun i => ?_⟩, ⟨fun i => ?_⟩, fun e => ?_⟩
  · have := congrArg (MvPolynomial.eval ![1, 0]) (key 0 (by simpa using discriminant_eq_of_iso i))
    simp at this
  · have := congrArg (MvPolynomial.eval ![1, 0]) (key (4 * MvPolynomial.X 1)
      (by rw [← discriminant_eq_of_iso i, ← h₂]; simp [h₄]))
    simp at this
  · have := congrArg (MvPolynomial.eval ![0, 1]) (key (MvPolynomial.X 0 ^ 2)
      (by rw [← discriminant_eq_of_iso i, ← h₀']; simp))
    simp at this
  · have := congrArg (MvPolynomial.eval ![0, 1])
      (key (MvPolynomial.X 0 ^ 2 - 4 * MvPolynomial.X 1)
        (by rw [← discriminant_eq_of_iso i, ← h₀', ← h₂]; simp [sub_eq_add_neg, h₄]))
    simp at this
  · have := congrArg (MvPolynomial.eval ![1, 0])
      (φ.injective (show φ (-MvPolynomial.X 0) = φ (MvPolynomial.X 0) by rwa [map_neg, h₀']))
    simp at this

/-- Property. Along every homomorphism `θ` from `R_G` the base change of the system is the rank
two algebra of `θ c₁` and `-θ c₂`, with `1 ⊗ X` as generator. -/
theorem exists_baseChangeIso {S : Type} [CommRing S] (θ : EquivariantPointRing →+* S) (a b : S)
    (ha : θ ringChernOne = a) (hb : -θ ringChernTwo = b) :
    letI := θ.toAlgebra
    ∃ i : EquivariantFrobeniusSystem.baseChange θ ≅ rankTwoFrobenius a b,
      i.hom ((1 : S) ⊗ₜ[EquivariantPointRing] toSystem EquivariantFrobeniusSystem.X) =
        (ω : QuadraticAlgebra S b a) := by
  rw [← map_neg θ] at hb
  subst ha hb
  let := θ.toAlgebra
  obtain ⟨e, he⟩ := exists_systemIso
  let f : (rankTwoFrobenius ringChernOne (-ringChernTwo)).carrier →ₐc[EquivariantPointRing]
    EquivariantFrobeniusSystem.carrier := e.hom
  let E := (AlgEquiv.ofBijective
    (f : (rankTwoFrobenius ringChernOne (-ringChernTwo)).carrier →ₐ[EquivariantPointRing]
      EquivariantFrobeniusSystem.carrier) (FrobeniusAlgebra.bialgHom_bijective f)).symm
  let G : (EquivariantFrobeniusSystem.baseChange θ).carrier ≃ₐ[S]
      ((rankTwoFrobenius ringChernOne (-ringChernTwo)).baseChange θ).carrier :=
    Algebra.TensorProduct.congr AlgEquiv.refl E
  let G' : S ⊗[EquivariantPointRing] EquivariantFrobeniusSystem.carrier ≃ₐ[S]
      S ⊗[EquivariantPointRing] (rankTwoFrobenius ringChernOne (-ringChernTwo)).carrier :=
    Algebra.TensorProduct.congr AlgEquiv.refl E
  let ε₁ : S ⊗[EquivariantPointRing] EquivariantFrobeniusSystem.carrier →ₗ[S] S :=
    Coalgebra.counit (R := S) (A := (EquivariantFrobeniusSystem.baseChange θ).carrier)
  let ε₂ : S ⊗[EquivariantPointRing] (rankTwoFrobenius ringChernOne (-ringChernTwo)).carrier →ₗ[S] S :=
    Coalgebra.counit (R := S)
      (A := ((rankTwoFrobenius ringChernOne (-ringChernTwo)).baseChange θ).carrier)
  have hG : ε₂ ∘ₗ G'.toLinearMap = ε₁ := TensorProduct.AlgebraTensorModule.ext fun s x => by
    show ε₂ (s ⊗ₜ[EquivariantPointRing] E x) = ε₁ (s ⊗ₜ[EquivariantPointRing] x)
    refine (CommFrobAlgCat.BaseChangeSanity.counit_baseChange θ _ s (E x)).trans
      (Eq.trans ?_ (CommFrobAlgCat.BaseChangeSanity.counit_baseChange θ _ s x).symm)
    refine congrArg (fun r => s * θ r) ?_
    obtain ⟨y, rfl⟩ := (FrobeniusAlgebra.bialgHom_bijective f).2 x
    exact (congrArg _ (E.apply_symm_apply y)).trans (CoalgHomClass.counit_comp_apply f y).symm
  obtain ⟨i, hi⟩ := CommFrobAlgCat.BaseChangeSanity.exists_iso_of_algEquiv G
    fun a => LinearMap.congr_fun hG a
  obtain ⟨j, hj⟩ := CommFrobAlgCat.BaseChangeSanity.exists_baseChange_rankTwo_iso θ
    ringChernOne (-ringChernTwo)
  refine ⟨i.trans j, ?_⟩
  show j.hom (i.hom _) = _
  refine (congrArg (fun x => j.hom x) (hi _)).trans ?_
  refine (congrArg (fun x => j.hom ((1 : S) ⊗ₜ[EquivariantPointRing] x)) ?_).trans hj
  exact (congrArg E he.symm).trans (E.apply_symm_apply _)

/-- Killing one of two variables gives the quotient by it. -/
theorem ker_eval₂Hom_zero (v : Fin 2 → Polynomial ℤ) (j k : Fin 2) (hjk : ∀ i, i = j ∨ i = k)
    (hj : v j = 0) (hk : v k = Polynomial.X) :
    let ev := MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ) v
    Function.Surjective ev ∧ RingHom.ker ev = Ideal.span {MvPolynomial.X j} := by
  intro ev
  let ι : Polynomial ℤ →+* MvPolynomial (Fin 2) ℤ :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)
  have hι : ev.comp ι = RingHom.id _ :=
    Polynomial.ringHom_ext (fun r => by simp [ev, ι]) (by simp [ev, ι, hk])
  refine ⟨fun p => ⟨ι p, RingHom.congr_fun hι p⟩, le_antisymm (fun p hp => ?_) ?_⟩
  · have e : (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X j})).comp (ι.comp ev) =
        Ideal.Quotient.mk _ :=
      MvPolynomial.ringHom_ext (fun r => by simp [ev, ι]) fun i => by
        obtain rfl | rfl := hjk i
        · simp [ev, hj, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
        · simp [ev, ι, hk]
    have := RingHom.congr_fun e p
    simp only [RingHom.comp_apply, RingHom.mem_ker.1 hp, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    show ev (MvPolynomial.X j) = 0
    simp [ev, hj]

/-- Give-back. The quotient by the ideal `(h)` is the system `F₃` over `ℤ[t]`, with `X² = t`. -/
theorem exists_quotient_F3 :
    ∃ θ : EquivariantPointRing →+* Polynomial ℤ, Function.Surjective θ ∧
      RingHom.ker θ = Ideal.span {ringChernOne} ∧ θ (-ringChernTwo) = Polynomial.X ∧
      letI := θ.toAlgebra
      ∃ i : EquivariantFrobeniusSystem.baseChange θ ≅
          rankTwoFrobenius (0 : Polynomial ℤ) Polynomial.X,
        i.hom ((1 : Polynomial ℤ) ⊗ₜ[EquivariantPointRing]
            toSystem EquivariantFrobeniusSystem.X) =
          (ω : QuadraticAlgebra (Polynomial ℤ) Polynomial.X 0) := by
  obtain ⟨φ, ψ, h₀, h₁, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  obtain ⟨hs, hker⟩ := ker_eval₂Hom_zero ![0, Polynomial.X] 0 1 (by decide) rfl rfl
  let θ := (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]).comp φ.symm.toRingHom
  have e₀ : θ ringChernOne = 0 := by simp [θ, ringChernOne, ← h₀]
  have e₁ : θ (-ringChernTwo) = Polynomial.X := by simp [θ, ringChernTwo, ← h₁]
  refine ⟨θ, hs.comp φ.symm.surjective, ?_, e₁, ?_⟩
  · rw [← RingHom.comap_ker, hker, show ringChernOne = φ (MvPolynomial.X 0) from h₀.symm]
    exact (Ideal.comap_symm φ).trans (by simp [Ideal.map_span])
  · exact exists_baseChangeIso θ _ _ e₀ (by rw [← e₁, map_neg])

/-- Give-back. The quotient by the ideal `(t)` is the system `F₇` of the circle group over `ℤ[h]`,
with `X² = h X`; modulo `2` it is Bar-Natan's system `F₆`. -/
theorem exists_quotient_F7 :
    ∃ θ : EquivariantPointRing →+* Polynomial ℤ, Function.Surjective θ ∧
      RingHom.ker θ = Ideal.span {ringChernTwo} ∧ θ ringChernOne = Polynomial.X ∧
      (letI := θ.toAlgebra
      ∃ i : EquivariantFrobeniusSystem.baseChange θ ≅
          rankTwoFrobenius (Polynomial.X : Polynomial ℤ) 0,
        i.hom ((1 : Polynomial ℤ) ⊗ₜ[EquivariantPointRing]
            toSystem EquivariantFrobeniusSystem.X) =
          (ω : QuadraticAlgebra (Polynomial ℤ) 0 Polynomial.X)) ∧
      Nonempty (EquivariantFrobeniusSystem.baseChange
          ((Polynomial.mapRingHom (Int.castRingHom (ZMod 2))).comp θ) ≅
        rankTwoFrobenius (Polynomial.X : Polynomial (ZMod 2)) 0) := by
  obtain ⟨φ, ψ, h₀, h₁, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  obtain ⟨hs, hker⟩ := ker_eval₂Hom_zero ![Polynomial.X, 0] 1 0 (by decide) rfl rfl
  let θ := (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]).comp φ.symm.toRingHom
  have h₂ : φ (-MvPolynomial.X 1) = ringChernTwo := by rw [map_neg, h₁, neg_neg]
  have e₀ : θ ringChernOne = Polynomial.X := by simp [θ, ringChernOne, ← h₀]
  have e₁ : θ ringChernTwo = 0 := by simp [θ, ← h₂]
  refine ⟨θ, hs.comp φ.symm.surjective, ?_, e₀, ?_, ?_⟩
  · rw [← RingHom.comap_ker, hker, ← h₂, map_neg, Ideal.span_singleton_neg]
    exact (Ideal.comap_symm φ).trans (by simp [Ideal.map_span])
  · exact exists_baseChangeIso θ _ _ e₀ (by rw [e₁, neg_zero])
  · let := ((Polynomial.mapRingHom (Int.castRingHom (ZMod 2))).comp θ).toAlgebra
    exact ⟨(exists_baseChangeIso ((Polynomial.mapRingHom (Int.castRingHom (ZMod 2))).comp θ) _ _
      (by simp [e₀]) (by simp [e₁])).choose⟩

/-- A system with such a map from the quadratic algebra of `a`, `b` has as dual that of `-a`,
`b`. -/
theorem exists_dual_of_map {R : Type} [CommRing R] (a b : R) (G : CommFrobAlgCat.{0, 0} R)
    (F : QuadraticAlgebra R b a →ₐ[R] G.carrier) (hF : Function.Bijective F)
    (hε : ∀ x, Coalgebra.counit (R := R) (F x) = rankTwoCounit a b x)
    (hΔ : ∀ x, Coalgebra.comul (R := R) (F x) =
      TensorProduct.map F.toLinearMap F.toLinearMap (rankTwoComul a b x)) :
    ∃ P : QuadraticAlgebra R b (-a) →ₗ[R] G.carrier →ₗ[R] R,
      Function.Bijective P ∧ P ω (F ω) = 0 ∧ P ω 1 = 1 ∧
      P 1 = Coalgebra.counit ∧ (∀ c, P c 1 = rankTwoCounit (-a) b c) ∧
      (∀ c d x, P (c * d) x = LinearMap.mul' R R
        (TensorProduct.map (P c) (P d) (Coalgebra.comul (R := R) x))) ∧
      ∀ c x y, P c (x * y) = LinearMap.mul' R R
        (TensorProduct.map (P.flip x) (P.flip y) (rankTwoComul (-a) b c)) := by
  let E := LinearEquiv.ofBijective F.toLinearMap hF
  obtain ⟨hb, h1, h2, h3, h4⟩ := RankTwoFrobeniusSanity.frobenius_dual a b
  let D := RankTwoFrobeniusSanity.dualPairing a b
  let P := E.symm.dualMap.toLinearMap ∘ₗ D
  have hP : ∀ c y, P c (F y) = D c y := fun c y => congrArg (D c) (E.symm_apply_apply y)
  refine ⟨P, E.symm.dualMap.bijective.comp hb, ?_, ?_,
    LinearMap.ext fun x => ?_, fun c => ?_, fun c d x => ?_, fun c x y => ?_⟩
  · rw [hP]
    simp [D, RankTwoFrobeniusSanity.dualPairing]
  · rw [← map_one F, hP]
    simp [D, RankTwoFrobeniusSanity.dualPairing]
  · obtain ⟨x, rfl⟩ := hF.2 x
    exact (hP 1 x).trans ((h1 x).trans (hε x).symm)
  · rw [← map_one F, hP]
    exact h2 c
  · obtain ⟨x, rfl⟩ := hF.2 x
    rw [hP, hΔ, TensorProduct.map_map,
      show (P c ∘ₗ F.toLinearMap) = D c from LinearMap.ext (hP c),
      show (P d ∘ₗ F.toLinearMap) = D d from LinearMap.ext (hP d)]
    exact h3 c d x
  · obtain ⟨x, rfl⟩ := hF.2 x
    obtain ⟨y, rfl⟩ := hF.2 y
    rw [← map_mul, hP, show P.flip (F x) = D.flip x from LinearMap.ext fun z => hP z x,
      show P.flip (F y) = D.flip y from LinearMap.ext fun z => hP z y]
    exact h4 c x y

/-- Property. The dual of the system is the system with `-h` in place of `h`: a bijective pairing
under which unit, product, counit and comultiplication of each are counit, comultiplication, unit
and product of the other; the dual generator is zero on `X` and one on `1`. -/
theorem exists_dual :
    ∃ P : QuadraticAlgebra EquivariantPointRing (-ringChernTwo) (-ringChernOne) →ₗ[EquivariantPointRing]
        EquivariantFrobeniusSystem.carrier →ₗ[EquivariantPointRing] EquivariantPointRing,
      Function.Bijective P ∧
      P ω (toSystem EquivariantFrobeniusSystem.X) = 0 ∧ P ω 1 = 1 ∧
      P 1 = Coalgebra.counit ∧
      (∀ a, P a 1 = rankTwoCounit (-ringChernOne) (-ringChernTwo) a) ∧
      (∀ a b x, P (a * b) x = LinearMap.mul' EquivariantPointRing EquivariantPointRing
        (TensorProduct.map (P a) (P b) (Coalgebra.comul (R := EquivariantPointRing) x))) ∧
      ∀ a x y, P a (x * y) = LinearMap.mul' EquivariantPointRing EquivariantPointRing
        (TensorProduct.map (P.flip x) (P.flip y)
          (rankTwoComul (-ringChernOne) (-ringChernTwo) a)) := by
  obtain ⟨F, hF, hX, hε, hΔ⟩ := exists_systemMap
  rw [← hX]
  exact exists_dual_of_map ringChernOne (-ringChernTwo) EquivariantFrobeniusSystem F hF hε hΔ

/-- Property. A base change with `ψ (2 h) = 0` is the system of `-ψ h` and `ψ t` with the same
generator, so it equals its dual. -/
theorem exists_baseChangeIso_dual {S : Type} [CommRing S] (ψ : EquivariantPointRing →+* S)
    (hψ : ψ (2 * ringChernOne) = 0) :
    letI := ψ.toAlgebra
    ∃ i : EquivariantFrobeniusSystem.baseChange ψ ≅
        rankTwoFrobenius (ψ (-ringChernOne)) (ψ (-ringChernTwo)),
      i.hom ((1 : S) ⊗ₜ[EquivariantPointRing] toSystem EquivariantFrobeniusSystem.X) =
        (ω : QuadraticAlgebra S (ψ (-ringChernTwo)) (ψ (-ringChernOne))) :=
  exists_baseChangeIso ψ _ _ (by
    rw [two_mul, map_add] at hψ
    rw [map_neg]
    linear_combination hψ) (map_neg ψ _).symm

/-- Uniqueness. There is one Frobenius coalgebra on `A_G` with integration as counit. -/
theorem coalgebra_unique (C : Coalgebra EquivariantPointRing EquivariantLineRing)
    (hε : C.counit = equivariantCounit) (hC : @FrobeniusAlgebra _ _ _ _ _ C) :
    C = equivariantCoalgebra :=
  existsUnique_equivariantCoalgebra.unique ⟨hε, hC⟩
    ⟨rfl, frobeniusAlgebra_equivariantCoalgebra⟩

/-- Give-back. The ring `A_G` is `R_G[X]/(X² - hX - t)`: the pull-back is the inclusion, `X` the
generator and integration the counit. -/
theorem exists_totalEquiv :
    ∃ Ψ : QuadraticAlgebra EquivariantPointRing t h ≃+* EquivariantLineRing,
      (∀ r, Ψ (algebraMap _ _ r) = linePullback r) ∧ Ψ ω = EquivariantFrobeniusSystem.X ∧
      ∀ a, equivariantIntegration (Ψ a) = rankTwoCounit h t a :=
  FurtherTheory.exists_totalEquiv

/-- Value. The counit takes `1` to `0`, as in the source's `ε (1) = 0`. -/
theorem integration_one : equivariantIntegration 1 = 0 :=
  isFibreIntegration_equivariantIntegration.1 0 Nat.zero_lt_two _

/-- Value. The counit takes `X` to `1`, as in the source's `ε (X) = 1`. -/
theorem integration_X : equivariantIntegration EquivariantFrobeniusSystem.X = 1 := by
  simpa using FurtherTheory.apply_add isFibreIntegration_equivariantIntegration
    isQuotientChernClass_quotientClass 0 1

/-- `H^*(BU(2); ℤ)` is not the zero ring. -/
theorem nontrivial_pointRing : Nontrivial EquivariantPointRing := by
  obtain ⟨φ, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  exact φ.toEquiv.symm.nontrivial

/-- Non-example. The negative of `X` does not integrate to `1`. -/
theorem integration_neg_X : equivariantIntegration (-EquivariantFrobeniusSystem.X) ≠ 1 := by
  obtain ⟨φ, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  rw [map_neg, integration_X]
  intro h
  have h' : φ (-1) = φ 1 := by rw [map_neg, map_one]; exact h
  exact absurd (congrArg (MvPolynomial.coeff 0) (φ.injective h')) (by simp)

/-- Value. The grading of `R_G` is by cohomological degree: `c₁` has degree `2` and not `4`. -/
theorem chernOne_mem_grading :
    ringChernOne ∈ equivariantPointGrading 2 ∧ ringChernOne ∉ equivariantPointGrading 4 := by
  refine ⟨mem_equivariantPointGrading_iff.2 ⟨_, rfl⟩, fun h => ?_⟩
  have h0 : ringChernOne ≠ 0 := fun e => by
    obtain ⟨φ, ψ, h₀, -⟩ := exists_equivariant_ringEquiv
      (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
      map_borelProjection_chernTwo_eq_cup
    exact MvPolynomial.X_ne_zero 0 (φ.injective ((h₀.trans e).trans (map_zero φ).symm))
  exact absurd (DirectSum.degree_eq_of_mem_mem equivariantPointGrading
    (mem_equivariantPointGrading_iff.2 ⟨_, rfl⟩ : ringChernOne ∈ equivariantPointGrading (2 : ℕ))
    h h0) (by decide)

/-- Independence. Every class `x` of degree `2` that integrates to `1` has coordinates `h'`, `t'`
of its square, of degrees `2` and `4`, whose complex has the link homology of the system, linearly
over `R_G` and with the bidegrees. -/
theorem exists_linkHomologyEquiv_of_presentation
    (x : singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2)
    (hx : equivariantIntegration (ringClass x) = 1) (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (i : ℤ) :
    ∃ (h' t' : EquivariantPointRing) (hh' : h' ∈ equivariantPointGrading 2)
      (ht' : t' ∈ equivariantPointGrading 4),
      ringClass x * ringClass x = linePullback t' + linePullback h' * ringClass x ∧
      ∃ E : linkHomology D o σ hσ i ≃ₗ[EquivariantPointRing]
          (rankTwoComplex h' t' D o σ hσ).homology i,
        ∀ j y, y ∈ linkHomologyPart D o σ hσ i j ↔
          E y ∈ rankTwoHomologyPart h' t' equivariantPointGrading hh' ht' D o σ hσ i j := by
  obtain ⟨⟨a, c⟩, hac⟩ := EquivariantFrobeniusSystem.free.2 (ringClass x)
  replace hac : linePullback a + linePullback c * EquivariantFrobeniusSystem.X = ringClass x := hac
  have hc : c = 1 := (FurtherTheory.apply_add isFibreIntegration_equivariantIntegration
    isQuotientChernClass_quotientClass a c).symm.trans
      ((congrArg _ hac).trans hx)
  subst hc
  have ha : a ∈ equivariantPointGrading 2 := by
    have hd := of_apply_pullback_add_mul (q := quotientClass) a 1 0
    rw [hac] at hd
    replace hd : ringClass x = _ := (congrArg ringClass (DirectSum.of_eq_same 2 x).symm).trans hd
    rw [← hac] at hd
    exact mem_equivariantPointGrading_iff.2 ⟨_, (Prod.ext_iff.1 (EquivariantFrobeniusSystem.free.1
      (a₁ := (a, _)) (a₂ := (_, _)) hd)).1⟩
  obtain ⟨E, hE⟩ := RankTwo.exists_homologyEquiv_shift equivariantPointGrading h t ha
    (h' := h + 2 * a) (t' := t - h * a - a ^ 2) rfl rfl o hσ i
  have hh' : h + 2 * a ∈ equivariantPointGrading 2 :=
    add_mem h_mem (by rw [two_mul]; exact add_mem ha ha)
  have ht' : t - h * a - a ^ 2 ∈ equivariantPointGrading 4 :=
    sub_mem (sub_mem t_mem (SetLike.mul_mem_graded (A := equivariantPointGrading) h_mem ha))
      (pow_two a ▸ SetLike.mul_mem_graded (A := equivariantPointGrading) ha ha)
  refine ⟨_, _, hh', ht', ?_, E, fun j y => hE h_mem t_mem hh' ht' j y⟩
  let _ : CommRing EquivariantLineRing := equivariantLineCommRing
  rw [← hac]
  simp only [map_one, one_mul, map_sub, map_add, map_mul, map_pow, map_ofNat]
  linear_combination EquivariantFrobeniusSystem.X_mul_X

/-- Existence. Every diagram has a sign assignment, Khovanov's, so it has a link homology. -/
theorem exists_isSignAssignment (D : PD) :
    ∃ σ : D.State → D.Crossing → ℤ, IsSignAssignment D σ :=
  ⟨edgeSign, SignAssignmentSanity.isSignAssignment_edgeSign D⟩

/-- Independence. Two sign assignments give isomorphic link homology, linearly over `R_G` and with
the bidegrees. -/
theorem exists_linkHomologyEquiv_signs (D : PD) (o : D.Orientation)
    (σ σ' : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D σ')
    (i : ℤ) :
    ∃ E : linkHomology D o σ hσ i ≃ₗ[EquivariantPointRing] linkHomology D o σ' hσ' i,
      ∀ j, (linkHomologyPart D o σ hσ i j).map E.toLinearMap.toAddMonoidHom =
        linkHomologyPart D o σ' hσ' i j := by
  obtain ⟨e⟩ := RankTwo.nonempty_rankTwoGradedComplexIso_of_signs equivariantPointGrading
    h_mem t_mem o hσ hσ'
  exact RankTwo.exists_homologyEquiv_map_part equivariantPointGrading _ _ (HomotopyEquiv.ofIso e) i

open scoped Manifold in
attribute [local instance 2000] chartedSpaceSelf in
/-- Invariance. Diagrams of isotopic oriented links have isomorphic link homology, linearly over
`R_G` and with the bidegrees. -/
theorem exists_linkHomologyEquiv_isotopic {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsotopicB L')
    (D D' : PD) (o : D.Orientation) (o' : D'.Orientation) (hD : D.IsDiagramOf o L)
    (hD' : D'.IsDiagramOf o' L') (σ : D.State → D.Crossing → ℤ)
    (σ' : D'.State → D'.Crossing → ℤ) (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D' σ')
    (i : ℤ) :
    ∃ E : linkHomology D o σ hσ i ≃ₗ[EquivariantPointRing] linkHomology D' o' σ' hσ' i,
      ∀ j, (linkHomologyPart D o σ hσ i j).map E.toLinearMap.toAddMonoidHom =
        linkHomologyPart D' o' σ' hσ' i j := by
  obtain ⟨P', hP', K', hK', hPK'⟩ := hD'
  have hD'L : D'.IsDiagramOf o' L := ⟨P', hP', K', hL.trans hK', hPK'⟩
  obtain ⟨q⟩ := RankTwo.nonempty_homotopyEquiv_of_planarChain (𝒜 := equivariantPointGrading)
    h_mem t_mem hσ hσ' (hD.planarChain hD'L)
  exact RankTwo.exists_homologyEquiv_map_part equivariantPointGrading _ _ q i

/-- Property. The link homology is bigraded: it is the direct sum of its parts. -/
theorem isInternal_linkHomologyPart (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (i : ℤ) :
    DirectSum.IsInternal fun j : ℤ => linkHomologyPart D o σ hσ i j :=
  RankTwo.isInternal_rankTwoHomologyPart equivariantPointGrading h_mem t_mem D o σ hσ i

/-- Give-back. Setting `h = t = 0`, the base change to the source's `F₁`, turns the complex into
one with Khovanov homology. -/
theorem exists_baseChange_khovanov :
    ∃ θ : EquivariantPointRing →+* ℤ, θ h = 0 ∧ θ t = 0 ∧
      ∀ (D : PD) (o : D.Orientation) (i : ℤ),
        Nonempty ((((ModuleCat.extendScalars θ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (rankTwoComplex h t D o edgeSign
              (signs D))).homology i ≃ₗ[ℤ]
          DirectSum ℤ fun j => homology ℤ D o i j) := by
  obtain ⟨φ, ψ, -, -, h₂, -, -, hπ, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  obtain ⟨e₀, e₁⟩ := FurtherTheory.map_parameters φ ψ hπ
    (h₂.trans EquivariantFrobeniusSystem.X_eq.symm)
  let θ : EquivariantPointRing →+* ℤ :=
    (MvPolynomial.eval₂Hom (RingHom.id ℤ) ![0, 0]).comp φ.symm.toRingHom
  have t0 : θ h = 0 := by simp [θ, ← e₀]
  have t1 : θ t = 0 := by simp [θ, ← e₁]
  refine ⟨θ, t0, t1, fun D o i => ?_⟩
  obtain ⟨e⟩ := RankTwoComplexSanity.extendScalars_iso θ h t D o edgeSign
    (signs D)
  rw [t0, t1] at e
  obtain ⟨k⟩ := (RankTwoComplexSanity.homology_zero_zero_and_zero_one (R := ℤ) D o i).1
  exact ⟨(((HomologicalComplex.homologyFunctor (ModuleCat ℤ) _ i).mapIso e).toLinearEquiv).trans k⟩

/-- Give-back. Setting `h = 0` and `t = 1` over the rationals gives Lee homology in every place, so
the total dimension is `2 ^ m` for a link of `m` components. -/
theorem exists_baseChange_lee :
    ∃ θ : EquivariantPointRing →+* ℚ, θ h = 0 ∧ θ t = 1 ∧
      ∀ (D : PD) (o : D.Orientation),
        (∀ i, Nonempty ((((ModuleCat.extendScalars θ).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (rankTwoComplex h t D o edgeSign
              (signs D))).homology i ≃ₗ[ℚ]
          leeHomologyDegree D o i)) ∧
        Module.finrank ℚ (⨁ i : ℤ, ((((ModuleCat.extendScalars θ).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (rankTwoComplex h t D o edgeSign
              (signs D))).homology i : Type)) =
          2 ^ D.numComponentsB := by
  obtain ⟨φ, ψ, -, -, h₂, -, -, hπ, -⟩ := exists_equivariant_ringEquiv
    (bijective_evenEval_chern bijective_aeval_detEuler) bijective_evenEval_projectiveLine
    map_borelProjection_chernTwo_eq_cup
  obtain ⟨e₀, e₁⟩ := FurtherTheory.map_parameters φ ψ hπ
    (h₂.trans EquivariantFrobeniusSystem.X_eq.symm)
  let θ : EquivariantPointRing →+* ℚ :=
    (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![0, 1]).comp φ.symm.toRingHom
  have t0 : θ h = 0 := by simp [θ, ← e₀]
  have t1 : θ t = 1 := by simp [θ, ← e₁]
  refine ⟨θ, t0, t1, fun D o => ?_⟩
  have key : ∀ i, Nonempty ((((ModuleCat.extendScalars θ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (rankTwoComplex h t D o edgeSign
        (signs D))).homology i ≃ₗ[ℚ]
      leeHomologyDegree D o i) := fun i => by
    obtain ⟨e⟩ := RankTwoComplexSanity.extendScalars_iso θ h t D o edgeSign
      (signs D)
    rw [t0, t1] at e
    obtain ⟨k⟩ := (RankTwoComplexSanity.homology_zero_zero_and_zero_one (R := ℚ) D o i).2
    exact ⟨(((HomologicalComplex.homologyFunctor (ModuleCat ℚ) _ i).mapIso e).toLinearEquiv).trans k⟩
  refine ⟨key, ?_⟩
  refine ((DFinsupp.mapRange.linearEquiv fun i => (key i).some).finrank_eq).trans ?_
  rw [
    ← finrank_lee_homology_of_isPlanar D.isPlanar leeMulCoeff leeComulCoeff (by decide) (by decide)
      _ (fun _ _ => rfl)]
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap (leeHomologyDegree D o))
    (isInternal_leeHomologyDegree D o)).finrank_eq

open Diagram.Example BasicSanity in
/-- Value. For the round circle the class of `1` has the quantum degree `-1` and not `1`. -/
theorem linkHomologyPart_unknot
    (z : (rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot)).cycles 0)
    (hz : ((rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
      edgeSign (signs unknot)).iCycles 0).hom z =
        fun v => if v.1 = mk unknot (st0 1) [] [] then 1 else 0) :
    ((rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
        edgeSign (signs unknot)).homologyπ 0).hom z ∈
      linkHomologyPart unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) 0 (-1) ∧
    ((rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
        edgeSign (signs unknot)).homologyπ 0).hom z ∉
      linkHomologyPart unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) 0 1 := by
  have := nontrivial_pointRing
  exact RankTwoComplexSanity.homologyPart_unknot equivariantPointGrading h t h_mem t_mem z
    hz

open Diagram.Example BasicSanity in
/-- Value. For the round circle some class of the link homology in place `0` has the quantum
degree `-1` and not `1`. -/
theorem exists_linkHomologyPart_unknot :
    ∃ x : linkHomology unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) 0,
      x ∈ linkHomologyPart unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) 0 (-1) ∧
        x ∉ linkHomologyPart unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) 0 1 := by
  obtain ⟨z, hz⟩ := RankTwoComplexSanity.exists_cycle_unknot h t
  exact ⟨_, linkHomologyPart_unknot z hz⟩

open Diagram.Example BasicSanity in
/-- Value. The homology of the round circle in place `0` is `A_G`, as a module over `R_G`, graded
as `A_G{-1}`: a class has quantum degree `j` exactly when it is `π^* a + π^* b X` with `a` of
degree `j + 1` and `b` of degree `j - 1`; so `1` stands in degree `-1` and `X` in degree `1`. -/
theorem linkHomology_unknot :
    ∃ η : linkHomology unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) 0 ≃+
        EquivariantLineRing,
      (∀ r x, η (r • x) = linePullback r * η x) ∧
      (∀ j x, x ∈ linkHomologyPart unknot (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) 0 j ↔
        ∃ a ∈ equivariantPointGrading (j + 1), ∃ b ∈ equivariantPointGrading (j - 1),
          η x = linePullback a + linePullback b * EquivariantFrobeniusSystem.X) := by
  obtain ⟨e, he⟩ := RankTwoComplexSanity.exists_homologyEquiv_noCrossing (h := h) (t := t)
    (D := unknot) (unlinkOrientation 1 fun _ => true) edgeSign (signs unknot) equivariantPointGrading rfl
  let v : Bool → EnhancedState unknot := fun b => mk unknot (st0 1) [] (if b then [loop] else [])
  have hv : Function.Bijective v := by decide
  have hdeg : ∀ b, rankTwoDegree unknot (unlinkOrientation 1 fun _ => true) (v b) =
      if b then 1 else -1 := by decide
  let p : (EnhancedState unknot → EquivariantPointRing) ≃+
      EquivariantPointRing × EquivariantPointRing :=
    { toFun := fun f => (f (v false), f (v true))
      invFun := fun q s => if (Equiv.ofBijective v hv).symm s then q.2 else q.1
      left_inv := fun f => funext fun s => by
        obtain ⟨b, rfl⟩ := hv.2 s
        cases b <;> simp
      right_inv := fun q => by simp
      map_add' := fun f g => rfl }
  let g : EquivariantPointRing × EquivariantPointRing →+ EquivariantLineRing :=
    AddMonoidHom.mk' (fun q => linePullback q.1 + linePullback q.2 * EquivariantFrobeniusSystem.X) fun q q' => by
      rw [Prod.fst_add, Prod.snd_add, map_add, map_add, add_mul, add_add_add_comm]
  refine ⟨(e.toAddEquiv.trans p).trans (AddEquiv.ofBijective g EquivariantFrobeniusSystem.free), fun r x => ?_,
    fun j x => ?_⟩
  · show linePullback (e (r • x) (v false)) + linePullback (e (r • x) (v true)) * EquivariantFrobeniusSystem.X =
      linePullback r * (linePullback (e x (v false)) + linePullback (e x (v true)) * EquivariantFrobeniusSystem.X)
    rw [map_smul e r x, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
    rfl
  · refine (he h_mem t_mem j x).trans ⟨fun h => ?_, ?_⟩
    · refine ⟨e x (v false), ?_, e x (v true), ?_, rfl⟩
      · simpa [hdeg] using h (v false)
      · simpa [hdeg] using h (v true)
    · rintro ⟨a, ha, b, hb, hab⟩ s
      have hp : (e x (v false), e x (v true)) = (a, b) := EquivariantFrobeniusSystem.free.1 hab
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      obtain ⟨c, rfl⟩ := hv.2 s
      cases c
      · simpa [hdeg] using ha
      · simpa [hdeg] using hb

open Diagram.Example BasicSanity TensorProduct in
/-- Value. The homology of the unlink of two circles in place `0` is `A ⊗ A` over `R_G`, for
`A = R_G[X]/(X² - hX - t)`, which is `A_G` by `exists_totalEquiv`. -/
theorem linkHomology_unlink_two :
    Nonempty (linkHomology (unlink 2) (unlinkOrientation 2 fun _ => true) edgeSign (signs (unlink 2)) 0
      ≃ₗ[EquivariantPointRing]
        (QuadraticAlgebra EquivariantPointRing t h ⊗[EquivariantPointRing]
          QuadraticAlgebra EquivariantPointRing t h)) := by
  obtain ⟨e, -⟩ := RankTwoComplexSanity.exists_homologyEquiv_noCrossing (h := h) (t := t)
    (D := unlink 2) (unlinkOrientation 2 fun _ => true) edgeSign (signs (unlink 2)) equivariantPointGrading rfl
  let v : Fin 2 × Fin 2 → EnhancedState (unlink 2) := fun q => mk (unlink 2) (st0 2) []
    ((if q.1 = 1 then [(0 : Fin 2)] else []) ++ if q.2 = 1 then [(1 : Fin 2)] else [])
  have hv : Function.Bijective v := by decide
  exact ⟨e.trans ((LinearEquiv.funCongrLeft EquivariantPointRing EquivariantPointRing
    (Equiv.ofBijective v hv)).trans ((QuadraticAlgebra.basis t h).tensorProduct
      (QuadraticAlgebra.basis t h)).equivFun.symm)⟩

open Diagram.Example BasicSanity in
/-- Value. For the curl with one positive crossing the homology in place `1` is zero, and in place
`0` the two cycles `X ⊗ 1 - 1 ⊗ X` and `X ⊗ X - h (1 ⊗ X) - t (1 ⊗ 1)`, with the parameters of
the system, give classes of the degrees `-1` and `1` of the circle. -/
theorem linkHomology_kink :
    Subsingleton (linkHomology kink kinkOrientation edgeSign (signs kink) 1) ∧
      ∃ (z : Bool → (rankTwoComplex h t kink kinkOrientation edgeSign (signs kink)).cycles 0)
        (x : Bool → linkHomology kink kinkOrientation edgeSign (signs kink) 0),
        ((rankTwoComplex h t kink kinkOrientation edgeSign (signs kink)).iCycles 0).hom (z true) =
          (fun v => if v.1 = mk kink (kst false) [kd 0, kd 2] [] then 1
            else if v.1 = mk kink (kst false) [kd 2] [] then -h
            else if v.1 = mk kink (kst false) [] [] then -t else 0) ∧
        (∀ b, x b = ((rankTwoComplex h t kink kinkOrientation edgeSign (signs kink)).homologyπ 0).hom
          (z b)) ∧
        ∀ b j, x b ∈ linkHomologyPart kink kinkOrientation edgeSign (signs kink) 0 j ↔
          j = if b then 1 else -1 := by
  have := nontrivial_pointRing
  obtain ⟨h1, z, -, hz, hj⟩ := RankTwoComplexSanity.homology_kink equivariantPointGrading h t
    h_mem t_mem
  exact ⟨h1, z, _, hz, fun b => rfl, hj⟩

open Diagram.Example BasicSanity in
/-- Value. For the curl with one negative crossing the homology in place `-1` is zero, and in
place `0` there is a class that is not zero and has the degree `-1` of the class of `1` of the
circle, and no other: the shift is `2 n₋ - n₊`. -/
theorem linkHomology_kinkNeg :
    Subsingleton (linkHomology kinkNeg kinkNegOrientation edgeSign (signs kinkNeg) (-1)) ∧
      ∃ x : linkHomology kinkNeg kinkNegOrientation edgeSign (signs kinkNeg) 0,
        x ≠ 0 ∧ ∀ j, x ∈ linkHomologyPart kinkNeg kinkNegOrientation edgeSign (signs kinkNeg) 0 j ↔
          j = -1 := by
  have := nontrivial_pointRing
  exact RankTwoComplexSanity.homology_kinkNeg equivariantPointGrading h t h_mem t_mem

open Diagram.Example BasicSanity in
/-- Value. The link homology of the Hopf link with two positive crossings is zero in the place `-2`
and not in the place `2`, where the class of `1 ⊗ 1` survives. -/
theorem linkHomology_hopf :
    Subsingleton (linkHomology hopf hopfOrientation edgeSign (signs hopf) (-2)) ∧
      Nontrivial (linkHomology hopf hopfOrientation edgeSign (signs hopf) 2) := by
  set K := rankTwoComplex h t hopf hopfOrientation edgeSign (signs hopf)
  have hn : (Finset.univ.filter fun c : Fin hopf.numCrossings =>
      hopf.sign hopfOrientation c = -1).card = 0 := by decide
  constructor
  · have h0 : ∀ x : K.homology (-2), x = 0 := fun x => by
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (-2))).1 inferInstance x
      rw [show z = 0 from (ModuleCat.mono_iff_injective (K.iCycles (-2))).1 inferInstance
        (funext fun v => absurd v.2 fun e => by
          simp only [EnhancedState.height] at e
          omega), map_zero]
    exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  obtain ⟨θ, hh, ht, -⟩ := exists_baseChange_khovanov
  let top : {x : EnhancedState hopf // x.height = 1 + 1 + (Finset.univ.filter fun c :
      Fin hopf.numCrossings => hopf.sign hopfOrientation c = -1).card} :=
    ⟨mk hopf (hst true true) [] [], by decide⟩
  have hd : K.d 2 3 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun v => absurd v.2 ?_)
    have h2 : v.1.height ≤ 2 := by
      simp only [EnhancedState.height]
      exact_mod_cast (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 2))
    omega
  have : IsIso (K.iCycles 2) := K.isIso_iCycles 2 3 (by simp) hd
  let z : K.cycles 2 := (inv (K.iCycles 2)).hom (fun v => if v.1 = top.1 then 1 else 0)
  have hz : (K.iCycles 2).hom z = fun v => if v.1 = top.1 then 1 else 0 := by
    show (inv (K.iCycles 2) ≫ K.iCycles 2).hom _ = _
    rw [IsIso.inv_hom_id]
    rfl
  refine ⟨(K.homologyπ 2).hom z, 0, fun e => ?_⟩
  obtain ⟨y, hy : (K.toCycles 1 2).hom y = z⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (K.toCycles 1 2) (K.homologyπ 2)
      (K.toCycles_comp_homologyπ 1 2)) (K.homologyIsCokernel 1 2 (by simp))) z e
  have hi : (K.d 1 (1 + 1)).hom y = fun v => if v.1 = top.1 then 1 else 0 := by
    refine Eq.trans ?_ hz
    rw [← hy]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i 1 2)) y).symm
  have h1 := congrArg θ (congrFun hi top)
  rw [if_pos rfl, map_one] at h1
  have hkey : ∀ x : EnhancedState hopf, x.height = 1 → θ (rankTwoIncidence h t hopf edgeSign
      (SignAssignmentSanity.isSignAssignment_edgeSign _) x top.1) = 0 := fun x hx => by
    have h0 : ∀ x : EnhancedState hopf, x.height = 1 → rankTwoIncidence (0 : ℤ) 0 hopf edgeSign
        (SignAssignmentSanity.isSignAssignment_edgeSign _) x
          (mk hopf (hst true true) [] []) = 0 := by decide +kernel
    rw [RankTwoCubeSanity.incidence_map, hh, ht]
    exact h0 x hx
  have hd' : (K.d 1 (1 + 1)).hom y = Matrix.vecMul y (Matrix.of
      fun (x : {x : EnhancedState hopf // x.height = 1 + (Finset.univ.filter fun c :
          Fin hopf.numCrossings => hopf.sign hopfOrientation c = -1).card})
        (w : {w : EnhancedState hopf // w.height = 1 + 1 + (Finset.univ.filter fun c :
          Fin hopf.numCrossings => hopf.sign hopfOrientation c = -1).card}) =>
        rankTwoIncidence h t hopf edgeSign
            (SignAssignmentSanity.isSignAssignment_edgeSign _) x.1 w.1) :=
    congrArg (fun φ : K.X 1 ⟶ K.X (1 + 1) => φ.hom y) (CochainComplex.of_d _ _ 1)
  rw [hd'] at h1
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul] at h1
  refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun x _ => ?_))
  show θ (y x) * θ (rankTwoIncidence h t hopf edgeSign
    (SignAssignmentSanity.isSignAssignment_edgeSign _) x.1 top.1) = 0
  rw [hkey x.1 (by rw [x.2, hn]; rfl), mul_zero]

end EquivariantSystemSanity

end KhovanovB
