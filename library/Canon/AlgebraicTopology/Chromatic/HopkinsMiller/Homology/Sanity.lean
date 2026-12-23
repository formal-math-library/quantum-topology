import Canon.AlgebraicTopology.Chromatic.HopkinsMiller.Homology
import Canon.AlgebraicTopology.Spectrum.Orthogonal.RingSmashProduct.Sanity
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Central
import Canon.Lemmas.ComplementaryLemmas.RingSmash.FreeRing

/-!
# Tests for the homology of ring spectra

The homology of the sphere is `E_*S = E_*`, and the homology of the zero ring is zero.  For a
commutative ring spectrum `E` the map `E_*E → E_*` is a homomorphism of rings; if `E` has no
homotopy groups of odd degree, then `E_*Y` is an algebra over the commutative ring `E_*`.
-/

namespace ComplementaryLemmas.CAlgebraHomology

open CategoryTheory DirectSum FurtherTheory FurtherNotions
open ComplementaryLemmas.OrthogonalPairing
open ComplementaryLemmas.OrthogonalSmash (ringHom_ext suspension)

noncomputable section

variable {E Y Y' : OrthogonalRing}

/-- `E_*S = E_*` for the sphere `S`. -/
theorem unit_sphere (hE : HasConvenientLevels E.toMatrixGroupSpectrum)
    (a : ⨁ k, HomotopyPiece E k) : unit (RingSmashProduct.rightUnit hE) a = a :=
  (homotopyRingHom_apply (𝟙 E) a).trans (homotopySumMap_id a)

/-- The homotopy groups of a ring spectrum with `1 = 0` are zero. -/
theorem subsingleton_of_unit_eq_base {R : OrthogonalRing} (h : R.ι = R.base 0) :
    Subsingleton (⨁ k, HomotopyPiece R k) := by
  have h0 (n : ℕ) : Subsingleton (R.X n) := ⟨fun x y => by
    have h1 (x : R.X n) : x = R.base n := by
      rw [← (R.μ_unit n x).2, h]
      exact (R.μ_base n 0 n rfl x (R.base 0)).2
    rw [h1 x, h1 y]⟩
  have h1 (k : ℤ) (x : HomotopyPiece R k) : x = 0 := by
    obtain ⟨d, n, hd, hn, p, rfl⟩ := HomotopyPiece.exists_ofLoop x
    have h2 := HomotopyPiece.ofLoop_transAt hd hn ⟨0, by omega⟩ p p
    have h3 : GenLoop.transAt ⟨0, by omega⟩ p p = p := GenLoop.ext _ _ fun t => (h0 n).elim _ _
    rw [h3] at h2
    exact left_eq_add.1 h2
  have h2 (k : ℤ) : Subsingleton (HomotopyPiece R k) := ⟨fun x y => (h1 k x).trans (h1 k y).symm⟩
  exact ⟨fun x y => DFinsupp.ext fun k => (h2 k).elim _ _⟩

/-- The homology of the zero ring is zero. -/
theorem subsingleton_of_zero (P : RingSmashProduct E Y) (h : Y.ι = Y.base 0) :
    Subsingleton (CAlgebraHomology P) :=
  subsingleton_of_unit_eq_base (P.inr.f_ι.symm.trans ((congrArg (P.inr.f 0) h).trans
    (P.inr.f_base 0)))

/-- For a commutative ring spectrum `E` the map `E_*E → E_*` is **multiplicative**. -/
theorem augmentation_mul (Q : RingSmashProduct E E)
    (hE : HasConvenientLevels E.toMatrixGroupSpectrum) (hc : IsCommutativeRing E)
    (a b : CAlgebraHomology Q) :
    augmentation Q hE (a * b) = augmentation Q hE a * augmentation Q hE b := by
  let φ : Q.ring ⟶ E := Q.lift hE (f := 𝟙 E) (g := 𝟙 E) hc
  have h : φ.toHom = Q.fold hE (𝟙 E) := (Q.universal _ hE (productPairing (𝟙 E) (𝟙 E))).unique
    (Q.lift_mul hE (f := 𝟙 E) (g := 𝟙 E) hc) (Q.fold_mul hE (𝟙 E))
  have h1 (a) : augmentation Q hE a = homotopyRingHom φ a := by
    rw [homotopyRingHom_apply, h, augmentation]
  rw [h1, h1, h1, map_mul]

/-- `E_*(gf) = E_*g E_*f`. -/
theorem map_comp {Y'' : OrthogonalRing} (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y')
    (P'' : RingSmashProduct E Y'') (f : Y ⟶ Y') (g : Y' ⟶ Y'') (a : CAlgebraHomology P) :
    map P P'' (f ≫ g) a = map P' P'' g (map P P' f a) := by
  have h : P.map P'' (f ≫ g) = P.map P' f ≫ P'.map P'' g := by
    have h1 := (P.universal _ P''.convenient (productPairing P''.inl (f ≫ g ≫ P''.inr))).unique
      (y₁ := (P.map P'' (f ≫ g)).toHom) (y₂ := (P.map P' f ≫ P'.map P'' g).toHom)
      (P.map_mul P'' (f ≫ g)) fun n m k h x y =>
        (congrArg ((P'.map P'' g).f k) (P.map_mul P' f n m k h x y)).trans
          (P'.map_mul P'' g n m k h x (f.f m y))
    exact ringHom_ext fun n x => congrArg (fun φ => φ.f n x) h1
  rw [map, map, map, h, homotopyRingHom_comp]

section NaturalMap

variable (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y') (Q : RingSmashProduct E E)
  (hE : HasConvenientLevels E.toMatrixGroupSpectrum)
  (hQ : ∀ a b, augmentation Q hE (a * b) = augmentation Q hE a * augmentation Q hE b)

/-- The class of a map `f : Y → E` goes to `E_*Y → E_*E → E_*`. -/
theorem toGradedAlgHom_mk (f : Y ⟶ E) (a : CAlgebraHomology P) :
    (toGradedAlgHom P Q hE hQ (.mk f)).1 a = augmentation Q hE (map P Q f a) :=
  rfl

/-- The natural map is natural in `Y`. -/
theorem toGradedAlgHom_comp (g : Y' ⟶ Y) (f : Y ⟶ E) (a : CAlgebraHomology P') :
    (toGradedAlgHom P' Q hE hQ (.mk (g ≫ f))).1 a =
      (toGradedAlgHom P Q hE hQ (.mk f)).1 (map P' P g a) :=
  congrArg (augmentation Q hE) (map_comp P' P Q g f a)

end NaturalMap

section Algebra

/-- If a commutative ring spectrum `E` has no homotopy groups of odd degree, then `E_*` is central
in `E_*Y`. -/
theorem unit_mul_comm (hE : IsCommutativeRing E)
    (hodd : ∀ k, Odd k → Subsingleton (HomotopyPiece E k)) (P : RingSmashProduct E Y)
    (a : ⨁ k, HomotopyPiece E k) (b : CAlgebraHomology P) : unit P a * b = b * unit P a :=
  P.homotopyRingHom_mul_comm hE hodd a b

/-- Then `E_*` is commutative. -/
theorem coefficients_mul_comm (hE : IsCommutativeRing E)
    (hodd : ∀ k, Odd k → Subsingleton (HomotopyPiece E k))
    (h : HasConvenientLevels E.toMatrixGroupSpectrum) (a b : ⨁ k, HomotopyPiece E k) :
    a * b = b * a := by
  have := unit_mul_comm hE hodd (RingSmashProduct.rightUnit h) a b
  rwa [unit_sphere] at this

/-- If `E_*` is commutative and central in `E_*Y`, then the homomorphisms over `E_*` are the
homomorphisms of graded `E_*`-algebras. -/
def gradedAlgHomEquiv (hE : ∀ a b : ⨁ k, HomotopyPiece E k, a * b = b * a)
    (P : RingSmashProduct E Y) (hP : ∀ a b, unit P a * b = b * unit P a) :
    letI := coefficients hE
    letI := algebra hE P hP
    GradedAlgHom P ≃ {φ : CAlgebraHomology P →ₐ[⨁ k, HomotopyPiece E k] ⨁ k, HomotopyPiece E k //
      ∀ k x, ∃ y, φ (of (HomotopyPiece P.ring) k x) = of (HomotopyPiece E) k y} :=
  letI := coefficients hE
  letI := algebra hE P hP
  { toFun := fun φ => ⟨{ φ.1 with commutes' := φ.2.1 }, φ.2.2⟩
    invFun := fun φ => ⟨φ.1, φ.1.commutes, φ.2⟩ }

end Algebra

section TensorAlgebra

variable {X : OrthogonalSpectrum.{0}} {k l : ℤ}

/-- Example: the ring spectrum of the free monoid on a set `A` is free on `Σ^∞ A₊`. -/
def freeMonoidRing (A : Type) [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace (FreeMonoid A)] [DiscreteTopology (FreeMonoid A)] :
    FreeRingSpectrum (suspension A) where
  ring := discreteMonoidRing (FreeMonoid A)
  convenient := hasConvenientLevels_discreteMonoidRing _
  ι := freeInclusion A
  universal _ _ φ := existsUnique_freeMonoid A φ

variable (S : OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum X) (F : FreeRingSpectrum X)
  (P : RingSmashProduct E F.ring)

/-- The map `E_*X → E_*F` takes the class of `a ∧ x` to the product of the images of the classes
`a ∈ E_*` and `x ∈ π_*X`. -/
theorem inclusion_pairing (a : HomotopyPiece E k) (x : X.naiveHomotopyGroup l) :
    inclusion S F P (of (fun k => (S.spectrum.naiveHomotopyGroup k : Type)) (k + l)
      (homotopyPairing S.ι k l a x)) = unit P (of _ k a) *
        homotopyRingHom P.inr (of (HomotopyPiece F.ring) l (naiveMap F.ι l x)) := by
  have h : S.ι.postcomp (P.extend S F.ι) = (productPairing P.inl P.inr).precomp (𝟙 _) F.ι :=
    OrthogonalSmash.bimorphism_ext (funext fun n => funext fun m => funext fun k => funext fun h =>
      funext fun x => funext fun y => P.extend_map S F.ι n m k h x y)
  refine (DirectSum.map_of _ _ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (homotopyRingHom_of P.inl a)
    (homotopyRingHom_of P.inr (naiveMap F.ι l x))).symm)
  refine Eq.trans (congrArg (of (HomotopyPiece P.ring) (k + l)) ?_) (of_mul_of _ _).symm
  refine (naiveMap_homotopyPairing S.ι (P.extend S F.ι) a x).trans ?_
  rw [h]
  refine (homotopyPairing_precomp _ (𝟙 _) F.ι a x).trans ?_
  exact (congrArg (homotopyPairing _ k l · _) (naiveMap_id a)).trans
    (homotopyPairing_productPairing P.inl P.inr a _)

/-- `α_X` extends the map `E_*X → E_*F`. -/
theorem tensorAlgebraMap_ι (hE : ∀ a b : ⨁ k, HomotopyPiece E k, a * b = b * a)
    (hP : ∀ a b, unit P a * b = b * unit P a) (x : SpectrumHomology S) :
    letI := coefficients hE
    tensorAlgebraMap S F P hE hP (TensorAlgebra.ι _ x) = inclusion S F P x :=
  letI := coefficients hE
  letI := algebra hE P hP
  TensorAlgebra.lift_ι_apply _ x

end TensorAlgebra

end

end ComplementaryLemmas.CAlgebraHomology
