import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Free
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent

open EInfinityRingSpace

open scoped Topology unitInterval

namespace HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Free

variable (P : Operad.EInfinityPair.{0})

/-- Points of a discrete space joined by a path are equal. -/
theorem eq_of_joined_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- The candidate carrier: the polynomial ring `ℤ[t]`, discrete, as an `E∞` ring space. -/
noncomputable abbrev polyRingSpace : EInfinityRingSpace P := ofCommRing P (Polynomial ℤ)

/-- `π₀ ℤ[t] = ℤ[t]`: the discrete `E∞` ring space `ℤ[t]` is grouplike. -/
noncomputable def polyPi0Ring : (polyRingSpace P).Pi0Ring where
  ring := CommRingCat.of (Polynomial ℤ)
  equiv :=
    { toFun := fun x => ZerothHomotopy.mk (show (polyRingSpace P).carrier from x)
      invFun := ZerothHomotopy.lift (fun x => (show Polynomial ℤ from x)) fun _ _ h => by
        have : DiscreteTopology (polyRingSpace P).carrier := ⟨rfl⟩
        exact eq_of_joined_discrete (X := (polyRingSpace P).carrier) ⟨h⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by induction x; rfl }
  map_add x y := congrArg (ZerothHomotopy.mk (X := (polyRingSpace P).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : Polynomial ℤ) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (polyRingSpace P).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : Polynomial ℤ) = ∏ i, ![x, y] i)

/-- For a discrete ring `R` and `r ∈ R`, the `E∞` map `ℤ[t] → R` with `t ↦ r`. -/
noncomputable def evalHom (R : Type) [CommRing R] (r : R) :
    Hom (polyRingSpace P) (ofCommRing P R) where
  toContinuousMap :=
    ⟨fun p => (Polynomial.eval₂RingHom (Int.castRingHom R) r (show Polynomial ℤ from p) : R),
      by
        have : DiscreteTopology (polyRingSpace P).carrier := ⟨rfl⟩
        exact continuous_of_discreteTopology⟩
  isHom_add := by
    intro _ _ y
    change Polynomial.eval₂RingHom (Int.castRingHom R) r (∑ i, (y i : Polynomial ℤ)) =
      ∑ i, Polynomial.eval₂RingHom (Int.castRingHom R) r (y i)
    exact map_sum _ _ _
  isHom_mul := by
    intro _ _ y
    change Polynomial.eval₂RingHom (Int.castRingHom R) r (∏ i, (y i : Polynomial ℤ)) =
      ∏ i, Polynomial.eval₂RingHom (Int.castRingHom R) r (y i)
    exact map_prod _ _ _

/-- `evalHom R r` carries the generator `t` to `r`. -/
theorem evalHom_gen (R : Type) [CommRing R] (r : R) :
    (evalHom P R r).toContinuousMap (show (polyRingSpace P).carrier from Polynomial.X) =
      (show (ofCommRing P R).carrier from r) :=
  Polynomial.eval₂_X (Int.castRingHom R) r

/-- A discrete `E∞` ring space `R` has `π₀ = R` as a ring. -/
noncomputable def discretePi0Ring (R : Type) [CommRing R] : (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv :=
    { toFun := fun x => ZerothHomotopy.mk (show (ofCommRing P R).carrier from x)
      invFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h => by
        have : DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩
        exact eq_of_joined_discrete (X := (ofCommRing P R).carrier) ⟨h⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by induction x; rfl }
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : R) = ∏ i, ![x, y] i)

/-- The higher homotopy groups of a discrete space are trivial. -/
theorem subsingleton_homotopyGroup_discrete {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    (n : ℕ) (x : X) : Subsingleton (π_ (n + 1) X x) := by
  have key : ∀ γ : GenLoop (Fin (n + 1)) X x, γ = GenLoop.const := fun γ =>
    GenLoop.ext _ _ fun y => by
      rw [GenLoop.const_apply]
      refine (PreconnectedSpace.constant inferInstance (γ : C(I^(Fin (n + 1)), X)).continuous
        (x := y) (y := fun _ => 0)).trans ?_
      exact GenLoop.boundary _ _ ⟨0, Or.inl rfl⟩
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i a b
  rw [key a, key b]

/-- The zero `R.ring`-module as the (trivial) `πₙ₊₁` of a discrete `E∞` ring space. -/
noncomputable def discreteHomotopyModule (R : Type) [CommRing R] (n : ℕ) :
    (ofCommRing P R).HomotopyModule (discretePi0Ring P R) n :=
  letI : DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩
  letI := subsingleton_homotopyGroup_discrete (X := (ofCommRing P R).carrier) n
    (ofCommRing P R).zero
  letI : Unique (π_ (n + 1) (ofCommRing P R).carrier (ofCommRing P R).zero) :=
    uniqueOfSubsingleton default
  { mod := ModuleCat.of R PUnit
    equiv := Equiv.ofUnique _ _
    map_add := fun _ _ => Subsingleton.elim _ _
    map_smul := fun _ _ _ _ _ => Subsingleton.elim _ _ }

instance (R : Type) [CommRing R] (n : ℕ) :
    Subsingleton (discreteHomotopyModule P R n).mod :=
  inferInstanceAs (Subsingleton PUnit)

/-- The `E∞` map of discrete rings induced by a ring map. -/
noncomputable def ringHomHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Hom (ofCommRing P R) (ofCommRing P S) where
  toContinuousMap :=
    ⟨fun p => (f (show R from p) : S), by
      have : DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩
      exact continuous_of_discreteTopology⟩
  isHom_add := by
    intro _ _ y
    change f (∑ i, (y i : R)) = ∑ i, f (y i)
    exact map_sum _ _ _
  isHom_mul := by
    intro _ _ y
    change f (∏ i, (y i : R)) = ∏ i, f (y i)
    exact map_prod _ _ _

/-- The discrete Laurent ring `ℤ[t^{±1}]` as an `E∞` ring space. -/
noncomputable abbrev laurentRingSpace : EInfinityRingSpace P :=
  ofCommRing P (LaurentPolynomial ℤ)

/-- `ℤ[t] → ℤ[t^{±1}]` is a localization structure at `[t]` (characterisation (1)): `π₀` is
`IsLocalization.Away X` (Mathlib's `LaurentPolynomial.isLocalization`), and the higher homotopy
groups vanish on both sides. -/
noncomputable def laurentLocalizationStructure :
    (ringHomHom P (Polynomial.toLaurent (R := ℤ))).LocalizationStructure
      (ZerothHomotopy.mk (show (polyRingSpace P).carrier from Polynomial.X)) where
  inverts := by
    intro a ha
    have : DiscreteTopology (polyRingSpace P).carrier := ⟨rfl⟩
    have hX : a = (Polynomial.X : Polynomial ℤ) :=
      eq_of_joined_discrete (X := (polyRingSpace P).carrier) (Quotient.exact ha)
    subst hX
    refine ⟨ZerothHomotopy.mk (X := (laurentRingSpace P).carrier) (LaurentPolynomial.T (-1)), ?_⟩
    refine ((discretePi0Ring P (LaurentPolynomial ℤ)).map_mul
      (Polynomial.toLaurent Polynomial.X) (LaurentPolynomial.T (-1))).symm.trans ?_
    refine congrArg (ZerothHomotopy.mk (X := (laurentRingSpace P).carrier)) ?_
    have h : (Polynomial.toLaurent Polynomial.X * LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        = ∏ i : Fin 0, (Fin.elim0 i : LaurentPolynomial ℤ) := by
      rw [Polynomial.toLaurent_X, ← LaurentPolynomial.T_add]
      simp
    exact h
  R := discretePi0Ring P (Polynomial ℤ)
  S := discretePi0Ring P (LaurentPolynomial ℤ)
  φ := CommRingCat.ofHom Polynomial.toLaurent
  φ_mk _ := rfl
  isLocalization := LaurentPolynomial.isLocalization
  M := discreteHomotopyModule P (Polynomial ℤ)
  N := discreteHomotopyModule P (LaurentPolynomial ℤ)
  homotopyMap _ := 0
  homotopyMap_mk n _ _ _ := by
    have : DiscreteTopology (laurentRingSpace P).carrier := ⟨rfl⟩
    have := subsingleton_homotopyGroup_discrete (X := (laurentRingSpace P).carrier) n
      (laurentRingSpace P).zero
    exact Subsingleton.elim (α := π_ (n + 1) (laurentRingSpace P).carrier _) _ _
  isLocalizedModule n := by
    have : Subsingleton (discreteHomotopyModule P (LaurentPolynomial ℤ) n).mod := inferInstance
    have : Subsingleton (discreteHomotopyModule P (Polynomial ℤ) n).mod := inferInstance
    constructor
    · intro _
      exact isUnit_iff_exists.2 ⟨1,
        LinearMap.ext fun _ =>
          Subsingleton.elim (α := (discreteHomotopyModule P (LaurentPolynomial ℤ) n).mod) _ _,
        LinearMap.ext fun _ =>
          Subsingleton.elim (α := (discreteHomotopyModule P (LaurentPolynomial ℤ) n).mod) _ _⟩
    · intro _
      exact ⟨⟨PUnit.unit, 1⟩,
        Subsingleton.elim (α := (discreteHomotopyModule P (LaurentPolynomial ℤ) n).mod) _ _⟩
    · intro _ _ _
      exact ⟨1, Subsingleton.elim (α := (discreteHomotopyModule P (Polynomial ℤ) n).mod) _ _⟩

/-- The discrete shadow `ℤ[t] → ℤ[t^{±1}]` as a localization of `E∞` rings at `[t]`. -/
noncomputable def laurentLocalization :
    (polyRingSpace P).Localization
      (ZerothHomotopy.mk (show (polyRingSpace P).carrier from Polynomial.X)) where
  obj := laurentRingSpace P
  map := ringHomHom P Polynomial.toLaurent
  isLocalization := ⟨laurentLocalizationStructure P⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Free
