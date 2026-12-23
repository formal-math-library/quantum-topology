import Canon.DerivedGeometry.CoordinateSystem
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Basic

/-!
# Tests for local coordinates

The variables are coordinates on affine space.  The square of the variable is none on the line, but
it is one on the punctured line, which it covers twice; two functions are too many for the line, and
the dual numbers have no coordinates.  On a smooth algebra functions are coordinates exactly when
they define an étale map to affine space, and exactly when they have dual vector fields that span
all vector fields; they are coordinates near a point as soon as their differentials form a basis of
the cotangent space there.
-/

noncomputable section

open KaehlerDifferential TensorProduct

namespace DerivedGeometry.CoordinateSystemTests

/-! ### Values -/

/-- The variables are coordinates on affine space over any ring. -/
theorem exists_coord_eq_X (k ι : Type*) [CommRing k] :
    ∃ c : CoordinateSystem k (MvPolynomial ι k) ι, c.coord = MvPolynomial.X :=
  ⟨⟨MvPolynomial.X, mvPolynomialBasis k ι, fun i => mvPolynomialBasis_apply k ι i⟩, rfl⟩

/-- The square of the variable is no coordinate on the line. -/
theorem not_exists_coord_eq_sq (k : Type*) [Field k] :
    ¬ ∃ c : CoordinateSystem k (Polynomial k) Unit, c.coord () = Polynomial.X ^ 2 := by
  rintro ⟨c, hc⟩
  let d := (Polynomial.derivative' (R := k)).liftKaehlerDifferential
  have hd : ∀ f, d (D k _ f) = Polynomial.derivative f :=
    Derivation.liftKaehlerDifferential_comp_D _
  have h := congrArg d (c.basis.sum_repr (D k (Polynomial k) Polynomial.X))
  rw [Fintype.sum_unique, map_smul, hd, c.basis_apply, show default = () from rfl, hc, hd] at h
  simpa using congrArg (Polynomial.eval 0) h

open LaurentPolynomial in
/-- Where the variable and `2` are invertible its square is a coordinate, though it generates only
the even functions. -/
theorem exists_coord_eq_sq_puncturedLine (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ c : CoordinateSystem k k[T;T⁻¹] Unit, c.coord () = T 2 := by
  have : IsScalarTower k (Polynomial k) k[T;T⁻¹] :=
    .of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
  let b := ((Module.Basis.singleton Unit (Polynomial k)).map
    (polynomialEquiv k).symm).ofIsLocalizedModule k[T;T⁻¹] (Submonoid.powers Polynomial.X)
      (map k k (Polynomial k) k[T;T⁻¹])
  have hb : ∀ i, b i = D k k[T;T⁻¹] (T 1) := fun i => by
    rw [Module.Basis.ofIsLocalizedModule_apply]
    simp [← Polynomial.toLaurent_X, ← algebraMap_eq_toLaurent]
  have hu : IsUnit (2 * T 1 : k[T;T⁻¹]) := by
    refine IsUnit.mul ?_ (isUnit_T 1)
    exact map_ofNat (algebraMap k k[T;T⁻¹]) 2 ▸ (IsUnit.mk0 (2 : k) h2).map (algebraMap k k[T;T⁻¹])
  refine ⟨⟨fun _ => T 2, b.isUnitSMul (w := fun _ => 2 * T 1) fun _ => hu, fun i => ?_⟩, rfl⟩
  rw [Module.Basis.isUnitSMul_apply, hb, show (T 2 : k[T;T⁻¹]) = T 1 * T 1 from by
    rw [← T_add]; rfl, Derivation.leibniz, two_mul, add_smul]

/-- The line has no two coordinates. -/
theorem isEmpty_line_fin_two (k : Type*) [Field k] :
    IsEmpty (CoordinateSystem k (Polynomial k) (Fin 2)) := by
  refine ⟨fun c => ?_⟩
  have h := Module.finrank_eq_card_basis c.basis
  rw [(polynomialEquiv k).finrank_eq, Module.finrank_self] at h
  simp at h

/-- If the differential of one element generates all differentials and is killed by a nonzero
element, there are no coordinates but the empty family. -/
theorem isEmpty_index {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (c : CoordinateSystem k A ι) {e s : A} (hs : s ≠ 0) (he : s • D k A e = 0)
    (hD : ∀ a, ∃ b : A, D k A a = b • D k A e) : IsEmpty ι := by
  refine ⟨fun i => hs ?_⟩
  obtain ⟨b, hb⟩ := hD (c.coord i)
  have h : s • c.basis i = 0 := by rw [c.basis_apply, hb, smul_comm, he, smul_zero]
  simpa using congrArg (fun z => c.basis.repr z i) h

open DualNumber TrivSqZeroExt in
/-- The dual numbers, a singular scheme, have no coordinates. -/
theorem isEmpty_dualNumber (k ι : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    IsEmpty (CoordinateSystem k k[ε] ι) := by
  refine ⟨fun c => ?_⟩
  have hι : IsEmpty ι := by
    refine isEmpty_index c (e := ε) (s := ε) (fun h => by simpa using congrArg snd h) ?_ fun a =>
      ⟨algebraMap k k[ε] a.snd, ?_⟩
    · have h := (D k k[ε]).leibniz ε ε
      rw [eps_mul_eps, map_zero, ← two_smul k[ε]] at h
      have hu : IsUnit (2 : k[ε]) :=
        map_ofNat (algebraMap k k[ε]) 2 ▸ (IsUnit.mk0 (2 : k) h2).map (algebraMap k k[ε])
      exact hu.smul_eq_zero.1 h.symm
    · have ha : a = algebraMap k k[ε] a.fst + algebraMap k k[ε] a.snd * ε := by
        ext <;> simp [algebraMap_eq_inl]
      conv_lhs => rw [ha, map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz,
        Derivation.map_algebraMap, smul_zero, add_zero]
  let d : Derivation k k[ε] k[ε] := Derivation.mk' ((inrHom k k).comp (sndHom k k)) fun a b => by
    ext <;> simp [mul_comm, add_comm]
  have h0 : D k k[ε] ε = 0 := c.basis.repr.injective (Subsingleton.elim _ _)
  have h1 : d ε = 0 := by rw [← d.liftKaehlerDifferential_comp_D, h0, map_zero]
  simpa [d] using congrArg snd h1

/-! ### Coordinates on smooth algebras -/

/-- On a formally smooth algebra, functions are coordinates exactly when the map to affine space
that they define is formally étale. -/
theorem exists_coord_eq_iff_formallyEtale {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.FormallySmooth k A] (f : ι → A) :
    (∃ c : CoordinateSystem k A ι, c.coord = f) ↔
      (MvPolynomial.aeval f : MvPolynomial ι k →ₐ[k] A).toRingHom.FormallyEtale := by
  let _ : Algebra (MvPolynomial ι k) A := (MvPolynomial.aeval f).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) A :=
    .of_algebraMap_eq fun r => ((MvPolynomial.aeval f).commutes r).symm
  have hX : ∀ i, algebraMap (MvPolynomial ι k) A (MvPolynomial.X i) = f i :=
    fun i => MvPolynomial.aeval_X f i
  let b := (mvPolynomialBasis k ι).baseChange A
  have hb : ∀ i, mapBaseChange k (MvPolynomial ι k) A (b i) = D k A (f i) := fun i => by
    simp [b, hX]
  constructor
  · rintro ⟨c, rfl⟩
    have e : mapBaseChange k (MvPolynomial ι k) A =
        (b.equiv c.basis (Equiv.refl ι)).toLinearMap :=
      b.ext fun i => by
        rw [hb, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, c.basis_apply]
    have hbij : Function.Bijective (mapBaseChange k (MvPolynomial ι k) A) :=
      e ▸ (b.equiv c.basis (Equiv.refl ι)).bijective
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x y => ?_⟩⟩
    · have hz : ∀ z : Ω[A⁄MvPolynomial ι k], z = 0 := fun z => by
        obtain ⟨w, rfl⟩ := map_surjective k (MvPolynomial ι k) A z
        exact (exact_mapBaseChange_map k (MvPolynomial ι k) A w).2 (hbij.2 w)
      rw [hz x, hz y]
    · have hz : ∀ z : Algebra.H1Cotangent (MvPolynomial ι k) A, z = 0 := fun z => by
        have h0 : Algebra.H1Cotangent.δ k (MvPolynomial ι k) A z = 0 :=
          hbij.1 (((Algebra.H1Cotangent.exact_δ_mapBaseChange k (MvPolynomial ι k) A _).2
            ⟨z, rfl⟩).trans (map_zero _).symm)
        obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k (MvPolynomial ι k) A z).1 h0
        rw [Subsingleton.elim w 0, map_zero]
      rw [hz x, hz y]
  · intro h
    have : Algebra.FormallyEtale (MvPolynomial ι k) A := h
    exact ⟨⟨f, b.map (tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) A), hb⟩, rfl⟩

/-- On a formally smooth algebra, functions are coordinates exactly when they have dual vector
fields that span all vector fields. -/
theorem exists_coord_eq_iff_exists_dual {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.FormallySmooth k A] [Fintype ι] [DecidableEq ι] (f : ι → A) :
    (∃ c : CoordinateSystem k A ι, c.coord = f) ↔
      ∃ v : ι → Derivation k A A, (∀ i j, v i (f j) = if i = j then 1 else 0) ∧
        ∀ d : Derivation k A A, d = ∑ i, d (f i) • v i := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => (c.basis.coord i).compDer (D k A), fun i j => ?_, fun d => ?_⟩
    · change c.basis.repr (D k A (c.coord j)) i = _
      rw [← c.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · refine Derivation.ext fun a => ?_
      have h := congrArg d.liftKaehlerDifferential (c.basis.sum_repr (D k A a))
      simp only [map_sum, map_smul, c.basis_apply, Derivation.liftKaehlerDifferential_comp_D] at h
      rw [← h]
      change _ = Derivation.coeFnAddMonoidHom
        (∑ i, d (c.coord i) • (c.basis.coord i).compDer (D k A)) a
      simp [Derivation.coeFnAddMonoidHom, mul_comm]
  · rintro ⟨v, hvf, hd⟩
    let w := fun i => (v i).liftKaehlerDifferential
    have hw : ∀ i a, w i (D k A a) = v i a := fun i => Derivation.liftKaehlerDifferential_comp_D _
    have hl : ∀ l : Ω[A⁄k] →ₗ[A] A, l = ∑ i, l (D k A (f i)) • w i := fun l => by
      refine Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => ?_)
      have h := congrArg (fun d => Derivation.coeFnAddMonoidHom d a) (hd (l.compDer (D k A)))
      simpa [Derivation.coeFnAddMonoidHom, hw] using h
    have hspan : ∀ ω : Ω[A⁄k], ω = ∑ i, w i ω • D k A (f i) := fun ω => by
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff A]
      intro l
      rw [map_sub, sub_eq_zero, map_sum]
      conv_lhs => rw [hl l]
      simp [mul_comm]
    have hli : LinearIndependent A fun i => D k A (f i) := by
      refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
      simpa [hw, hvf] using congrArg (w i) hg
    refine ⟨⟨f, .mk hli fun ω _ => ?_, fun i => Module.Basis.mk_apply _ _ i⟩, rfl⟩
    rw [hspan ω]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Functions on a smooth algebra whose differentials form a basis of the cotangent space at a
point are coordinates near that point. -/
theorem exists_coord_eq_away {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (p : Ideal A) [p.IsPrime] (f : ι → A)
    (b : Module.Basis ι p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄k]))
    (hb : ∀ i, b i = 1 ⊗ₜ D k A (f i)) :
    ∃ g ∉ p, ∃ c : CoordinateSystem k (Localization.Away g) ι,
      ∀ i, c.coord i = algebraMap A _ (f i) := by
  have : Finite ι := Module.Finite.finite_basis b
  let e : (ι →₀ A) →ₗ[A] Ω[A⁄k] := Finsupp.linearCombination A fun i => D k A (f i)
  let l₁ := Finsupp.mapRange.linearMap (α := ι) (Algebra.linearMap A (Localization.AtPrime p))
  let l₂ := TensorProduct.mk A (Localization.AtPrime p) Ω[A⁄k] 1
  have he : Function.Bijective (IsLocalizedModule.map p.primeCompl l₁ l₂ e) := by
    rw [IsLocalizedModule.map_linearCombination, LinearMap.coe_restrictScalars]
    apply Module.IsLocalRing.linearCombination_bijective_of_flat
    rw [← (AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p) p.ResidueField
      p.ResidueField Ω[A⁄k]).comp_bijective]
    convert! b.repr.symm.bijective
    refine funext fun r => Finsupp.induction_linear r (by simp) (by simp +contextual) fun i a => ?_
    simp [hb, l₂]
  obtain ⟨g, hg, h⟩ := Module.FinitePresentation.exists_notMem_bijective e p l₁ l₂ he
  let B := Localization.Away g
  let m₁ := Finsupp.mapRange.linearMap (α := ι) (Algebra.linearMap A B)
  let m₂ : Ω[A⁄k] →ₗ[A] Ω[B⁄k] := map k k A B
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective m₁ m₂] at h
  let e' : (ι →₀ B) →ₗ[B] Ω[B⁄k] :=
    IsLocalizedModule.mapExtendScalars (Submonoid.powers g) m₁ m₂ B e
  refine ⟨g, hg, ⟨_, .ofRepr (LinearEquiv.ofBijective e' h).symm, fun i => ?_⟩, fun i => rfl⟩
  change IsLocalizedModule.map (Submonoid.powers g) m₁ m₂ e (Finsupp.single i 1) = _
  rw [IsLocalizedModule.map_linearCombination]
  simp [m₂, B]

end DerivedGeometry.CoordinateSystemTests

end
