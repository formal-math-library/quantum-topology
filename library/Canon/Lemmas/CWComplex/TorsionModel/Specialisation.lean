/-
Lemmas only: torsions of coverings under specialisations of the coefficients.
-/
import Canon.Lemmas.CWComplex.TorsionModel.Map
import Canon.Lemmas.CWComplex.TorsionModel.Unique
import Canon.Lemmas.Torsion.Specialisation

/-!
# Torsions of coverings under specialisations

Let a torsion of a covering along `κ ∘ π`, `π : ℤ[G] → Λ`, be non-zero.  It is `κ a / κ b` for
elements of `Λ`, and the torsion along every other `ι ∘ π` with `ι b ≠ 0` is `ι a / ι b`.  So a
Milnor torsion `x / s` gives the torsion along every homomorphism outside one hypersurface.

## Main results

* `Topology.RelCWComplex.IsModelTorsion.exists_fraction`: the fraction.
* `Topology.CWComplex.IsMilnorTorsion.exists_ne_zero_forall_isModelTorsion`: the Milnor torsion.
-/

open CategoryTheory AlgebraicTopology

universe u

namespace Topology.RelCWComplex.IsModelTorsion

variable {F G : Type u} [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {K : Type u} [Field K]

/-- A space with a torsion along one homomorphism has torsions along all. -/
theorem exists_along {φ : MonoidAlgebra ℤ G →+* K} {τ : K} (h : IsModelTorsion F φ τ)
    {L : Type u} [Field L] (φ' : MonoidAlgebra ℤ G →+* L) : ∃ τ', IsModelTorsion F φ' τ' := by
  obtain ⟨P, N, b, g, -, hi, hs, hm, -⟩ := h
  exact ⟨_, P, N, b, g, 1, hi, hs, hm, rfl⟩

/-- **A non-zero torsion is a fraction which specialises.** -/
theorem exists_fraction {Λ : Type u} [CommRing Λ] (π : MonoidAlgebra ℤ G →+* Λ) (κ : Λ →+* K)
    {τ : K} (h : IsModelTorsion F (κ.comp π) τ) (hτ : τ ≠ 0) :
    ∃ a b : Λ, κ b ≠ 0 ∧ τ * κ b = κ a ∧ ∀ {L : Type u} [Field L] (ι : Λ →+* L), ι b ≠ 0 →
      ∃ τ', IsModelTorsion F (ι.comp π) τ' ∧ τ' * ι b = ι a := by
  obtain ⟨P, N, c, g, ε, hi, hs, ⟨m, hm⟩, rfl⟩ := h
  let M := fun i => (Torsion.basisMatrix P c i).map π
  have hM : ∀ i, M i * M (i + 1) = 0 := fun i => by
    simp only [M, ← Matrix.map_mul, Torsion.basisMatrix_mul P c i,
      Matrix.map_zero _ (map_zero π)]
  have key : ∀ {L : Type u} [Field L] (ι : Λ →+* L),
      ((ExtendScalars.complex (ι.comp π) P).Acyclic ↔ (Torsion.matrixComplex
        (fun i => (M i).map ι) (Torsion.map_mul_map_eq_zero ι hM)).Acyclic) ∧
      Torsion.acyclicTorsion (ExtendScalars.complex (ι.comp π) P)
          (fun i => ExtendScalars.basis (ι.comp π) (c i)) =
        Torsion.acyclicTorsion (Torsion.matrixComplex (fun i => (M i).map ι)
          (Torsion.map_mul_map_eq_zero ι hM))
          (Torsion.matrixBasis _ _ fun _ => Equiv.refl _) := fun {L} _ ι => by
    have h := Torsion.acyclicTorsion_extendScalars_eq_matrixComplex (ι.comp π) P c m hm
    have hcongr : ∀ A A' : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) L, A = A' → ∀ hA hA',
        ((Torsion.matrixComplex A hA).Acyclic ↔ (Torsion.matrixComplex A' hA').Acyclic) ∧
        Torsion.acyclicTorsion (Torsion.matrixComplex A hA)
            (Torsion.matrixBasis A hA fun _ => Equiv.refl _) =
          Torsion.acyclicTorsion (Torsion.matrixComplex A' hA')
            (Torsion.matrixBasis A' hA' fun _ => Equiv.refl _) := by
      rintro A _ rfl hA hA'
      exact ⟨Iff.rfl, rfl⟩
    have h' := hcongr (fun i => (Torsion.basisMatrix P c i).map (ι.comp π))
      (fun i => (M i).map ι) (funext fun i => Matrix.ext fun p q => rfl)
      (Torsion.map_mul_map_eq_zero _ (Torsion.basisMatrix_mul P c))
      (Torsion.map_mul_map_eq_zero ι hM)
    exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  have hC : (ExtendScalars.complex (κ.comp π) P).Acyclic := by
    by_contra hC
    exact hτ ((congrArg (_ * ·) (Torsion.acyclicTorsion_of_not_acyclic _ hC)).trans (mul_zero _))
  obtain ⟨a, b, hb, hab⟩ :=
    Torsion.exists_fraction_acyclicTorsion M hM m hm κ ((key κ).1.1 hC)
  refine ⟨(ε : ℤ) * a, b, hb, ?_, fun {L} _ ι hι => ?_⟩
  · erw [mul_assoc, (key κ).2, (hab κ hb).2, map_mul, map_intCast]
  · refine ⟨_, ⟨P, N, c, g, ε, hi, hs, ⟨m, hm⟩, rfl⟩, ?_⟩
    erw [mul_assoc, (key ι).2, (hab ι hι).2, map_mul, map_intCast]

/-- **A torsion `x / s` up to a factor `u` specialises**, outside the zero set of one `d ≠ 0`. -/
theorem exists_ne_zero_forall_mul_eq {Λ : Type u} [CommRing Λ] [Nontrivial Λ]
    (π : MonoidAlgebra ℤ G →+* Λ) (α : Λ →+* K) (hα : Function.Injective α) {τ₀ : K}
    (h : IsModelTorsion F (α.comp π) τ₀) {u s x : Λ} (hx : α u * τ₀ * α s = α x) :
    ∃ d : Λ, d ≠ 0 ∧ ∀ {L : Type u} [Field L] (κ : Λ →+* L), κ d ≠ 0 →
      ∃ τ', IsModelTorsion F (κ.comp π) τ' ∧ κ u * τ' * κ s = κ x := by
  rcases eq_or_ne τ₀ 0 with rfl | h0
  · obtain rfl : x = 0 := hα (by rw [← hx, mul_zero, zero_mul, map_zero])
    refine ⟨1, one_ne_zero, fun {L} _ κ _ => ?_⟩
    obtain ⟨τ', hτ'⟩ := h.exists_along (κ.comp π)
    refine ⟨τ', hτ', ?_⟩
    rcases eq_or_ne τ' 0 with rfl | h'
    · simp
    exfalso
    obtain ⟨a, b, hb, hab, hall⟩ := hτ'.exists_fraction π κ h'
    obtain ⟨τ₁, hτ₁, hab₁⟩ := hall α fun hb0 =>
      hb (by rw [hα (hb0.trans (map_zero α).symm), map_zero])
    obtain ⟨v, hv⟩ := exists_unit_eq π α h hτ₁
    rw [(mul_eq_zero.1 hv.symm).resolve_left (v.isUnit.map α).ne_zero, zero_mul] at hab₁
    rw [hα (hab₁.symm.trans (map_zero α).symm), map_zero] at hab
    exact hb ((mul_eq_zero.1 hab).resolve_left h')
  · obtain ⟨a, b, hb, hab, hall⟩ := h.exists_fraction π α h0
    refine ⟨b, fun hb0 => hb (by rw [hb0, map_zero]), fun {L} _ κ hκ => ?_⟩
    obtain ⟨τ', hτ', hab'⟩ := hall κ hκ
    refine ⟨τ', hτ', mul_right_cancel₀ hκ ?_⟩
    have hkey : u * a * s = x * b := hα (by
      rw [map_mul, map_mul, map_mul, ← hab, ← hx]
      ring)
    have := congrArg κ hkey
    rw [map_mul, map_mul, map_mul, ← hab'] at this
    linear_combination this

end Topology.RelCWComplex.IsModelTorsion

namespace Topology.CWComplex.IsMilnorTorsion

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]

/-- **A Milnor torsion `x / s` specialises**: outside the zero set of one `d ≠ 0` the maximal
abelian covering has, along `κ`, a torsion which times `κ s` is `κ x` up to a sign and an element
of `H`. -/
theorem exists_ne_zero_forall_isModelTorsion
    {E : Type u} [TopologicalSpace E] [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] [ContinuousConstSMul (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {τ} (hτ : IsMilnorTorsion (X := X) τ)
    {s x : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))}
    (hx : τ * algebraMap _ (FractionRing _) s = algebraMap _ (FractionRing _) x) :
    ∃ d, d ≠ 0 ∧ ∀ {K : Type u} [Field K] (κ : MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) →+* K), κ d ≠ 0 →
      ∃ (ε : ℤˣ) (h : (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) (τ' : K),
        IsModelTorsion E (κ.comp (MonoidAlgebra.mapDomainRingHom ℤ
          (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (AddCommGroup.torsion _))))) τ' ∧
        ((ε : ℤ) : K) * κ (MonoidAlgebra.of ℤ _ h) * τ' * κ s = κ x := by
  let Λ := MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
  obtain ⟨τ₀, -, hmodel⟩ := IsMilnorTorsion.exists_isModelTorsion hp
  obtain ⟨ε, h, heq⟩ := exists_eq_mul_of_isModelTorsion hp hτ hmodel
  have hu : algebraMap Λ (FractionRing Λ) (((ε : ℤ) : Λ) * MonoidAlgebra.of ℤ _ h) * τ₀ *
      algebraMap Λ (FractionRing Λ) s = algebraMap Λ (FractionRing Λ) x := by
    refine Eq.trans (congrArg (· * _) ?_) hx
    refine Eq.trans ?_ heq.symm
    rw [map_mul, map_intCast]
  have hmodel' : IsModelTorsion E ((algebraMap Λ (FractionRing Λ)).comp
      (MonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.toMultiplicative
        (QuotientAddGroup.mk' (AddCommGroup.torsion _))))) τ₀ := hmodel
  obtain ⟨d, hd, hall⟩ := hmodel'.exists_ne_zero_forall_mul_eq (Λ := Λ) _
    (algebraMap Λ (FractionRing Λ)) (IsFractionRing.injective Λ (FractionRing Λ)) hu
  refine ⟨d, hd, fun {K} _ κ hκ => ?_⟩
  obtain ⟨τ', hτ', he⟩ := hall κ hκ
  rw [map_mul, map_intCast] at he
  exact ⟨ε, h, τ', hτ', he⟩

end Topology.CWComplex.IsMilnorTorsion
