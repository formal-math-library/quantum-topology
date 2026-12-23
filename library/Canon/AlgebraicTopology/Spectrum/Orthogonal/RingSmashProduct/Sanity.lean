import Canon.AlgebraicTopology.Spectrum.Orthogonal.RingSmashProduct
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.RingProduct
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Generators
import Canon.Lemmas.ComplementaryLemmas.RingSmash.MonoidRing
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Unit

/-!
# Tests for smash products of ring spectra

The smash product of two ring spectra exists and is unique, and its spectrum is their smash product
as spectra.
Examples: `E ∧ S = E` for the sphere `S`, and `S[M] ∧ S[N] = S[M × N]` for monoid rings.
-/

namespace ComplementaryLemmas.RingSmashProduct

open CategoryTheory FurtherTheory OrthogonalSpectrum FurtherNotions
open ComplementaryLemmas.OrthogonalSmash (ringHom_ext)

noncomputable section

variable {E Y : OrthogonalRing}

/-- The spectrum `E ∧ Y` is a smash product of the spectra `E` and `Y`. -/
def toSmashProduct (P : RingSmashProduct E Y) :
    OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum :=
  smashProductOfUniversal P.convenient P.inl P.inr P.universal

/-- The smash product of two ring spectra is **unique**. -/
theorem exists_iso (P P' : RingSmashProduct E Y) :
    ∃ e : P.ring ≅ P'.ring, P.inl ≫ e.hom = P'.inl ∧ P.inr ≫ e.hom = P'.inr := by
  let φ : P.ring ⟶ P'.ring := extendMul P.convenient P.inl P.inr P.commuting P.universal
    P'.convenient P'.inl P'.inr P'.commuting
  let ψ : P'.ring ⟶ P.ring := extendMul P'.convenient P'.inl P'.inr P'.commuting P'.universal
    P.convenient P.inl P.inr P.commuting
  have hφ : ∀ n m k h x y, φ.f k (P.ring.μ n m k h (P.inl.f n x) (P.inr.f m y)) =
      P'.ring.μ n m k h (P'.inl.f n x) (P'.inr.f m y) :=
    fun n m k h x y => extendMul_mul _ _ _ _ _ _ _ _ _ n m k h x y
  have hψ : ∀ n m k h x y, ψ.f k (P'.ring.μ n m k h (P'.inl.f n x) (P'.inr.f m y)) =
      P.ring.μ n m k h (P.inl.f n x) (P.inr.f m y) :=
    fun n m k h x y => extendMul_mul _ _ _ _ _ _ _ _ _ n m k h x y
  have h1 : (φ ≫ ψ).toHom = 𝟙 P.ring.toMatrixGroupSpectrum :=
    (P.universal _ P.convenient (productPairing P.inl P.inr)).unique
      (fun n m k h x y => (congrArg (ψ.f k) (hφ n m k h x y)).trans (hψ n m k h x y))
      fun _ _ _ _ _ _ => rfl
  have h2 : (ψ ≫ φ).toHom = 𝟙 P'.ring.toMatrixGroupSpectrum :=
    (P'.universal _ P'.convenient (productPairing P'.inl P'.inr)).unique
      (fun n m k h x y => (congrArg (φ.f k) (hψ n m k h x y)).trans (hφ n m k h x y))
      fun _ _ _ _ _ _ => rfl
  refine ⟨⟨φ, ψ, ringHom_ext fun n x => congrArg (fun f => f.f n x) h1,
    ringHom_ext fun n x => congrArg (fun f => f.f n x) h2⟩, ringHom_ext fun n x => ?_,
    ringHom_ext fun n y => ?_⟩
  · have := hφ n 0 n rfl x Y.ι
    rwa [P.inr.f_ι, P'.inr.f_ι, (P.ring.μ_unit n _).2, (P'.ring.μ_unit n _).2] at this
  · have := hφ 0 n n (Nat.zero_add n) E.ι y
    rwa [P.inl.f_ι, P'.inl.f_ι, (P.ring.μ_unit n _).1, (P'.ring.μ_unit n _).1] at this

/-- Every two ring spectra with compactly generated weak Hausdorff levels **have a smash product**.
-/
def ofConvenient (hE : HasConvenientLevels E.toMatrixGroupSpectrum)
    (hY : HasConvenientLevels Y.toMatrixGroupSpectrum) : RingSmashProduct E Y where
  ring := OrthogonalSmash.smashRing E Y
  convenient := OrthogonalSmash.hasConvenientLevels_smash _ _
  inl := OrthogonalSmash.smashInl Y hE
  inr := OrthogonalSmash.smashInr E hY
  commuting := OrthogonalSmash.smashInl_mul_smashInr_comm hE hY
  universal _ hZ b := OrthogonalSmash.existsUnique_smashRing_hom hE hY hZ b

/-- Example: `E ∧ S = E` for the sphere `S`. -/
def rightUnit (hE : HasConvenientLevels E.toMatrixGroupSpectrum) :
    RingSmashProduct E sphereOrthogonalRing where
  ring := E
  convenient := hE
  inl := 𝟙 E
  inr := ringSpectrumUnit E
  commuting _ _ _ h h' x v := mul_unit_comm E h h' x v
  universal _ _ b := existsUnique_unit hE b

/-- Example: `S ∧ S = S`. -/
def sphere : RingSmashProduct sphereOrthogonalRing sphereOrthogonalRing :=
  rightUnit hasConvenientLevels_sphere

/-- Example: `S[M] ∧ S[N] = S[M × N]` for discrete monoids `M` and `N`. -/
def monoidRings (M N : Type) [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N]
    [DiscreteTopology M] [DiscreteTopology N] :
    RingSmashProduct (discreteMonoidRing M) (discreteMonoidRing N) where
  ring := discreteMonoidRing (M × N)
  convenient := hasConvenientLevels_discreteMonoidRing _
  inl := monoidRingMap (MonoidHom.inl M N)
  inr := monoidRingMap (MonoidHom.inr M N)
  commuting n m k h h' := Quot.ind fun x => Quot.ind fun y => congrArg (Quot.mk _)
    (Prod.ext (sphereOrthogonalRing_comm n m k h h' x.1 y.1) (by
      obtain ⟨_, a | a⟩ := x <;> obtain ⟨_, b | b⟩ := y
      exacts [congrArg Sum.inl (Prod.ext ((mul_one a).trans (one_mul a).symm)
        ((one_mul b).trans (mul_one b).symm)), rfl, rfl, rfl]))
  universal Z _ b := existsUnique_monoidRing _ _ (Equiv.refl _) (fun a b => by simp) Z b

end

end ComplementaryLemmas.RingSmashProduct
