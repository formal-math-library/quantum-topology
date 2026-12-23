import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Canon.AlgebraicGeometry.Adic.PreAdicYoneda
import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions.Witt
import Canon.AlgebraicGeometry.FarguesFontaine.PhiAlgebra
import Canon.AlgebraicGeometry.Perfectoid.SpaceOverFq
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# The curves of the affinoid perfectoid spaces

An affinoid perfectoid space `S = Spa(R, R⁺)` over a perfect field `k` of characteristic `p` is
given by the pair `(R, R⁺)` over `(k, k)`. This file gives the category of these pairs, and the
functor that takes a pair to the functions `𝒪(Y_S)` on the covering space of its Fargues–Fontaine
curve.

## Main definitions

* `ComplementaryLemmas.PerfectoidPair p k`: the pairs `(R, R⁺)`.
* `ComplementaryLemmas.AffinoidPerfectoid p k`: the affinoid perfectoid spaces over `k`.
* `ComplementaryLemmas.PerfectoidPair.functions`: the functor `(R, R⁺) ↦ 𝒪(Y_S)`.
-/

noncomputable section

open CategoryTheory Topology

namespace ComplementaryLemmas

/-- The discrete pair `(k, k)`. -/
def discretePair (k : Type) [CommRing k] : CompleteHuberPair.{0} :=
  letI : TopologicalSpace k := ⊥
  haveI : DiscreteTopology k := ⟨rfl⟩
  { carrier := k
    pair := .ofDiscrete k
    t2Space := inferInstance
    complete := fun F _ hF => by
      obtain ⟨S, hS, h⟩ := hF {0} ((isOpen_discrete _).mem_nhds rfl)
      obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hS
      refine ⟨a, ?_⟩
      rw [nhds_discrete, Filter.le_pure_iff]
      exact Filter.mem_of_superset hS fun x hx => sub_eq_zero.1 (h x hx a ha) }

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]

/-- The pairs `(R, R⁺)` over `(k, k)` with `R` perfectoid of characteristic `p`. Their adic spectra
are the affinoid perfectoid spaces over `k`. -/
abbrev PerfectoidPair := ObjectProperty.FullSubcategory fun P : Under (discretePair k) =>
  ∃ _ : Algebra (ZMod p) P.right.carrier, IsPerfectoidTateAlgebra (ZMod p) P.right.carrier

/-- The affinoid perfectoid spaces `Spa(R, R⁺)` over `k`. -/
abbrev AffinoidPerfectoid := (PerfectoidPair p k)ᵒᵖ

namespace PerfectoidPair

variable {p k} (P : PerfectoidPair p k)

/-- The ring `R`. -/
abbrev ring : Type := P.obj.right.carrier

/-- The ring `R⁺`. -/
abbrev plus : Type := P.obj.right.pair.plus

/-- The adic spectrum of the pair is a geometric point: `R` is an algebraically closed field and
`R⁺` is a valuation ring. -/
def IsGeometricPoint : Prop :=
  (∃ h : IsField P.ring, @IsAlgClosed P.ring h.toField) ∧ PreValuationRing P.plus

instance : Algebra k P.plus :=
  (P.obj.hom.toRingHom.codRestrict P.obj.right.pair.plus fun a =>
    P.obj.hom.map_plus a trivial).toAlgebra

instance : PerfectRing P.plus p := by
  obtain ⟨_, h⟩ := P.property
  have hb := h.bijective_frobenius
  rw [ringChar.eq (ZMod p) p] at hb
  refine ⟨⟨fun x y h => Subtype.ext (hb.1 (congrArg Subtype.val h :)), fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := hb.2 (y : P.ring)
  obtain ⟨z, hz⟩ := (isIntegrallyClosedIn_iff.1 P.obj.right.pair.isRingOfIntegralElements.2.1).2
    (x := x) ⟨Polynomial.X ^ p - Polynomial.C y,
      Polynomial.monic_X_pow_sub_C y (Fact.out : p.Prime).ne_zero, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        exact sub_eq_zero.2 hx⟩
  exact ⟨z, Subtype.ext ((congrArg (· ^ p) hz).trans hx)⟩

theorem exists_isPseudoUniformizer : ∃ ϖ : P.plus, IsPseudoUniformizer (ϖ : P.ring) := by
  obtain ⟨_, h⟩ := P.property
  obtain ⟨ϖ, hu, hn⟩ := h.isTateRing.2
  obtain ⟨n, h₀, h⟩ := ((Filter.eventually_gt_atTop 0).and (hn.eventually
    (P.obj.right.pair.isRingOfIntegralElements.1.mem_nhds P.obj.right.pair.plus.zero_mem))).exists
  refine ⟨⟨ϖ ^ n, h⟩, hu.pow n, ?_⟩
  simp only [IsTopologicallyNilpotent, ← pow_mul]
  exact hn.comp (Filter.tendsto_id.const_mul_atTop' h₀)

/-- A pseudo-uniformizer in `R⁺`. The functions on `Y_S` do not depend on its choice. -/
def uniformizer : P.plus := P.exists_isPseudoUniformizer.choose

theorem isPseudoUniformizer_uniformizer : IsPseudoUniformizer (P.uniformizer : P.ring) :=
  P.exists_isPseudoUniformizer.choose_spec

variable {P} {Q : PerfectoidPair p k}

theorem exists_dvd_pow {ϖ ϖ' : P.plus} (h : IsPseudoUniformizer (ϖ : P.ring))
    (h' : IsPseudoUniformizer (ϖ' : P.ring)) : ∃ n, ϖ ∣ ϖ' ^ n := by
  obtain ⟨u, hu⟩ := h.1
  have := P.obj.right.pair.isHuberRing.toIsTopologicalRing
  have ht := Filter.Tendsto.const_mul (↑u⁻¹ : P.ring) h'.2
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (P.obj.right.pair.isRingOfIntegralElements.1.mem_nhds
    P.obj.right.pair.plus.zero_mem)).exists
  refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
  rw [Subring.coe_mul, ← hu, Units.mul_inv_cancel_left]
  rfl

/-- Two pseudo-uniformizers in `R⁺` have the same zeros. -/
theorem sameZeros {ϖ ϖ' : P.plus} (h : IsPseudoUniformizer (ϖ : P.ring))
    (h' : IsPseudoUniformizer (ϖ' : P.ring)) : SameZeros ϖ ϖ' :=
  ⟨exists_dvd_pow h h', exists_dvd_pow h' h⟩

/-- The map `R⁺ → R'⁺` of a map of pairs. -/
def plusMap (f : P ⟶ Q) : P.plus →ₐ[k] Q.plus where
  __ := (f.hom.right.toRingHom.comp P.obj.right.pair.plus.subtype).codRestrict
    Q.obj.right.pair.plus fun a => f.hom.right.map_plus a a.2
  commutes' c := Subtype.ext (RingHom.congr_fun
    (congrArg CompleteHuberPair.Hom.toRingHom (Under.w f.hom)) c)

theorem sameZeros_plusMap (f : P ⟶ Q) : SameZeros (plusMap f P.uniformizer) Q.uniformizer :=
  sameZeros
    ⟨P.isPseudoUniformizer_uniformizer.1.map f.hom.right.toRingHom,
      P.isPseudoUniformizer_uniformizer.2.map f.hom.right.continuous⟩
    Q.isPseudoUniformizer_uniformizer

variable (p k) in
/-- The functions `𝒪(Y_S)` on the covering space of the Fargues–Fontaine curve over
`S = Spa(R, R⁺)`, with their Frobenius. -/
def functions [CharP k p] [PerfectRing k p] : PerfectoidPair p k ⥤
    PhiAlgebra.{0, 0} (WittVector.FractionRing.frobeniusFixedField p k) where
  obj P :=
    { ring := CurveFunctions p P.uniformizer
      frob := CurveFunctions.frobeniusAlgEquiv P.uniformizer k }
  map f := ⟨CurveFunctions.mapAlgHom (plusMap f) (sameZeros_plusMap f),
    CurveFunctions.frobenius_map _ _⟩
  map_id P := PhiAlgebra.Hom.ext (AlgHom.ext fun x =>
    RingHom.congr_fun (CurveFunctions.map_id rfl (sameZeros_plusMap (𝟙 P))) x)
  map_comp f g := PhiAlgebra.Hom.ext (AlgHom.ext fun x =>
    (RingHom.congr_fun (CurveFunctions.map_comp rfl (sameZeros_plusMap f) (sameZeros_plusMap g)
      (sameZeros_plusMap (f ≫ g))) x).symm)

end PerfectoidPair

end ComplementaryLemmas
