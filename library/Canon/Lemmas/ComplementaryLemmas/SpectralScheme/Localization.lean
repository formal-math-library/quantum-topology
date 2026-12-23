import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.OrdinaryRings
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.PowerSeries
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localisations of ring spectra

A map `A → B` of ring spectra that inverts an element `q` of `π₀A` is flat, and on underlying
schemes it is an open immersion. Monoid algebras give examples: if the monoid `M'` comes from `M` by
inverting an element `q`, then `R[M']` comes from `R[M]` by inverting `q`.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.Inverts`: maps of ring spectra that invert an element.

## Main results

* `ComplementaryLemmas.SpectralScheme.Inverts.isFlatMap`
* `ComplementaryLemmas.SpectralScheme.Inverts.isOpenImmersion`
* `ComplementaryLemmas.SpectralScheme.inverts_of_isMonoidAlgebra`
-/

open CategoryTheory DirectSum FurtherNotions FurtherTheory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

section Algebra

variable {S T N P : Type*} [CommRing S] [CommRing T] [AddCommGroup N] [Module S N] [AddCommGroup P]
  [Module T P] {f : S →+* T} {q : S}

/-- An injective homomorphism of rings is the localisation at `q` if it makes `q` invertible and
each element is a quotient by a power of `q`. -/
theorem isLocalization_away (hq : IsUnit (f q)) (hf : Function.Injective f)
    (h : ∀ y, ∃ (n : ℕ) (x : S), f q ^ n * y = f x) :
    letI := f.toAlgebra
    IsLocalization.Away q T := by
  let _ := f.toAlgebra
  refine (isLocalization_iff _ _).2 ⟨fun ⟨_, n, hn⟩ => ?_, fun y => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · obtain rfl := hn
    exact (congrArg IsUnit (map_pow f q n)).mpr (hq.pow n)
  · obtain ⟨n, x, hx⟩ := h y
    exact ⟨⟨x, q ^ n, n, rfl⟩, (mul_comm _ _).trans
      ((congrArg (· * y) (map_pow f q n)).trans hx)⟩
  · rw [hf hxy]

/-- The sum of two quotients by powers of `q` is one. -/
theorem exists_pow_smul_add {g : N →+ P} (hg : ∀ (s : S) (x : N), g (s • x) = f s • g x) {y y' : P}
    (h : ∃ (n : ℕ) (x : N), f q ^ n • y = g x) (h' : ∃ (n : ℕ) (x : N), f q ^ n • y' = g x) :
    ∃ (n : ℕ) (x : N), f q ^ n • (y + y') = g x := by
  obtain ⟨n, x, hx⟩ := h
  obtain ⟨m, x', hx'⟩ := h'
  refine ⟨m + n, q ^ m • x + q ^ n • x', ?_⟩
  rw [map_add, hg, hg, map_pow, map_pow, ← hx, ← hx', smul_smul, smul_smul, ← pow_add, ← pow_add,
    smul_add, add_comm n m]

/-- Under the same conditions on modules, the target is the extension of scalars of the source. -/
theorem extendsScalars_of_away (hT : letI := f.toAlgebra; IsLocalization.Away q T) {g : N →+ P}
    (hg : ∀ (s : S) (x : N), g (s • x) = f s • g x) (hg' : Function.Injective g)
    (h : ∀ y, ∃ (n : ℕ) (x : N), f q ^ n • y = g x) : ExtendsScalars f g := by
  let _ := f.toAlgebra
  have hT' : IsLocalization (.powers q) T := hT
  let _ : Module S P := Module.compHom P f
  have : IsScalarTower S T P := ⟨fun s t y => mul_smul (f s) t y⟩
  let g' : N →ₗ[S] P := { g with map_smul' := hg }
  refine (isBaseChange_iff g').1 ((isLocalizedModule_iff_isBaseChange (.powers q) T g').1
    ⟨fun s => ?_, fun y => ?_, fun {x y} hxy => ⟨1, congrArg _ (hg' hxy)⟩⟩)
  · rw [← (Algebra.lsmul S (A := T) S P).commutes]
    exact (IsLocalization.map_units T s).map _
  · obtain ⟨n, x, hx⟩ := h y
    exact ⟨⟨x, q ^ n, n, rfl⟩, (congrArg (· • y) (map_pow f q n)).trans hx⟩

end Algebra

variable {A B R : CommutativeRingSpectrum}

/-- The map `φ : A → B` of ring spectra inverts the element `q` of `π₀A`, which is no zero divisor:
the homotopy groups of `B` consist of the quotients of elements of those of `A` by powers of `q`. -/
structure Inverts (φ : A ⟶ B) (q : HomotopyPiece A.obj 0) : Prop where
  isUnit : IsUnit (pi0Map φ q)
  injective (k : ℤ) : Function.Injective (homotopyPieceMap φ k)
  exists_smul_eq {k : ℤ} (y : HomotopyPiece B.obj k) :
    ∃ (n : ℕ) (x : HomotopyPiece A.obj k), pi0Map φ q ^ n • y = homotopyPieceMap φ k x

namespace Inverts

variable {φ : A ⟶ B} {q : HomotopyPiece A.obj 0} (h : Inverts φ q)

include h

/-- A map that inverts an element is flat. -/
theorem isFlatMap : IsFlatMap φ := by
  have h0 := isLocalization_away h.isUnit (h.injective 0) h.exists_smul_eq
  refine (isFlatMap_iff φ).2 ⟨?_, fun k => extendsScalars_of_away h0 (homotopyPieceMap_smul φ)
    (h.injective k) h.exists_smul_eq⟩
  let _ := (pi0Map φ).toAlgebra
  exact IsLocalization.flat (HomotopyPiece B.obj 0) (.powers q)

/-- A map that inverts an element is an open immersion on underlying schemes. -/
theorem isOpenImmersion : IsOpenImmersion (Spec.map (FurtherNotions.homotopyRing.map φ)) := by
  have hφ (x : HomotopyRing A) := pi0Map_pi0Equiv φ x
  have h0 := isLocalization_away (f := HomotopyRing.map φ) (q := (pi0Equiv A).symm q) ?_ ?_ ?_
  · let _ := (HomotopyRing.map φ).toAlgebra
    exact IsOpenImmersion.of_isLocalization (S := HomotopyRing B) ((pi0Equiv A).symm q)
  · rw [← MulEquiv.isUnit_map (pi0Equiv B), ← hφ, RingEquiv.apply_symm_apply]
    exact h.isUnit
  · exact fun x y hxy => (pi0Equiv A).injective
      (h.injective 0 ((hφ x).trans ((congrArg _ hxy).trans (hφ y).symm)))
  · intro y
    obtain ⟨n, x, hx⟩ := h.exists_smul_eq (pi0Equiv B y)
    refine ⟨n, (pi0Equiv A).symm x, (pi0Equiv B).injective ?_⟩
    rw [map_mul, map_pow, ← hφ, ← hφ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact hx

end Inverts

section MonoidAlgebra

variable {M M' : Type*} [CommMonoid M] [CommMonoid M'] {φ : R ⟶ A} {ψ : A ⟶ B} {ι : M →* M'}
  {χ : M →* strictPoints.obj A} {χ' : M' →* strictPoints.obj B}

theorem monoidSum_add {k : ℤ} (a b : M →₀ HomotopyPiece R.obj k) :
    monoidSum φ χ k (a + b) = monoidSum φ χ k a + monoidSum φ χ k b :=
  Finsupp.sum_add_index' (fun _ => (congrArg _ (map_zero _)).trans (smul_zero _))
    fun _ x y => (congrArg _ (map_add _ x y)).trans (smul_add _ _ _)

variable (hχ : ∀ m, (strictPoints.map ψ).hom (χ m) = χ' (ι m))

include hχ

theorem homotopyPieceMap_pointClass_smul (m : M) {k : ℤ} (x : HomotopyPiece R.obj k) :
    homotopyPieceMap ψ k (pointClass (χ m) • homotopyPieceMap φ k x) =
      pointClass (χ' (ι m)) • homotopyPieceMap (φ ≫ ψ) k x := by
  rw [homotopyPieceMap_smul, homotopyPieceMap_pointClass, hχ, homotopyPieceMap_comp]

/-- The map `R[M] → R[M']` sends sums of elements of `M` to the same sums. -/
theorem homotopyPieceMap_monoidSum (k : ℤ) (a : M →₀ HomotopyPiece R.obj k) :
    homotopyPieceMap ψ k (monoidSum φ χ k a) = monoidSum (φ ≫ ψ) χ' k (a.mapDomain ι) := by
  refine (map_finsuppSum _ _ _).trans (Eq.trans (Finsupp.sum_congr fun m _ =>
    homotopyPieceMap_pointClass_smul hχ m _) (Finsupp.sum_mapDomain_index ?_ ?_).symm)
  · exact fun m => (congrArg _ (map_zero _)).trans (smul_zero _)
  · exact fun m x y => (congrArg _ (map_add _ x y)).trans (smul_add _ _ _)

/-- If the monoid `M'` comes from `M` by inverting `q`, then the monoid algebra `R[M']` comes from
`R[M]` by inverting `q`. -/
theorem inverts_of_isMonoidAlgebra (h : IsMonoidAlgebra φ χ) (h' : IsMonoidAlgebra (φ ≫ ψ) χ')
    (hι : Function.Injective ι) {q : M} (hq : IsUnit (ι q))
    (hM : ∀ m', ∃ (n : ℕ) (m : M), ι q ^ n * m' = ι m) : Inverts ψ (pointClass (χ q)) := by
  have hp : pi0Map ψ (pointClass (χ q)) = pointClass (χ' (ι q)) :=
    (homotopyPieceMap_pointClass ψ _).trans (congrArg _ (hχ q))
  refine ⟨?_, fun k => ?_, fun {k} y => ?_⟩
  · obtain ⟨m, hm⟩ := hq.exists_right_inv
    refine .of_mul_eq_one (pointClass (χ' m)) ?_
    rw [hp, ← pointClass_mul, ← map_mul, hm, map_one, pointClass_one]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := (h k).2 x
    rw [homotopyPieceMap_monoidSum hχ] at hx
    have ha : a.mapDomain ι = 0 := (h' k).1 hx
    rw [Finsupp.mapDomain_injective hι (ha.trans Finsupp.mapDomain_zero.symm)]
    rfl
  · obtain ⟨a, rfl⟩ := (h' k).2 y
    induction a using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, (smul_zero _).trans (map_zero _).symm⟩
    | add a b ha hb =>
      rw [monoidSum_add]
      exact exists_pow_smul_add (homotopyPieceMap_smul ψ) ha hb
    | single m' x =>
      obtain ⟨n, m, hm⟩ := hM m'
      have hx : monoidSum (φ ≫ ψ) χ' k (.single m' x) =
          pointClass (χ' m') • homotopyPieceMap (φ ≫ ψ) k x :=
        Finsupp.sum_single_index ((congrArg _ (map_zero _)).trans (smul_zero _))
      refine ⟨n, pointClass (χ m) • homotopyPieceMap φ k x, ?_⟩
      rw [homotopyPieceMap_pointClass_smul hχ, hx, hp, ← hm, map_mul, map_pow, pointClass_mul,
        pointClass_pow, mul_smul]

end MonoidAlgebra

end ComplementaryLemmas.SpectralScheme
