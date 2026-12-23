import Canon.AlgebraicTopology.Spectrum.Orthogonal.HomotopyKanExtension
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Linear
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# The homology of ring spectra

Let `E` be a ring spectrum. The `E`-homology `E_*Y = π_*(E ∧ Y)` of a ring spectrum `Y` is a graded
ring with a homomorphism from `E_* = π_*E`. If `E_*` is commutative and central in `E_*Y`, this is
an algebra over `E_*`.

A map `f : Y → E` of ring spectra gives the homomorphism `E_*Y → E_*E → E_*` over `E_*`, which
depends on the homotopy class of `f` only. For the free ring spectrum `F` on a spectrum `X` the map
`E_*X → E_*F` extends to a homomorphism from the tensor algebra of `E_*X`.

## Main definitions

* `ComplementaryLemmas.CAlgebraHomology`: the graded ring `E_*Y`.
* `ComplementaryLemmas.CAlgebraHomology.toGradedAlgHom`: the natural map from the homotopy classes of maps
  `Y → E` to the homomorphisms `E_*Y → E_*` over `E_*`.
* `ComplementaryLemmas.CAlgebraHomology.tensorAlgebraMap`: the homomorphism `T(E_*X) → E_*F`.
-/

open CategoryTheory DirectSum FurtherTheory FurtherNotions
open ComplementaryLemmas.OrthogonalPairing

noncomputable section

namespace ComplementaryLemmas

variable {E Y Y' : OrthogonalRing} {X : OrthogonalSpectrum.{0}}

/-- The **`E`-homology** `E_*Y = π_*(E ∧ Y)` of a ring spectrum `Y`. It is a graded ring, since
`E ∧ Y` is a ring spectrum.

The ring spectra are strictly associative orthogonal ones, in place of the algebras over an operad
in the source.
The smash product is that of the orthogonal spectra themselves. It agrees with the one of the stable
homotopy category, which the source uses, if `E` or `Y` is flat, for example cofibrant. For other
`E` and `Y` the homology can change under equivalences.
See more: Rezk, Notes on the Hopkins–Miller theorem, §16, unnumbered.
Catalogue: ht-con-e-algebra-structure-on-e-y-and-the-natural-map-0-c-alg-y-e-h. -/
abbrev CAlgebraHomology (P : RingSmashProduct E Y) : Type := ⨁ k, HomotopyPiece P.ring k

namespace CAlgebraHomology

/-- The homomorphism `E_* → E_*Y`. -/
def unit (P : RingSmashProduct E Y) : (⨁ k, HomotopyPiece E k) →+* CAlgebraHomology P :=
  homotopyRingHom P.inl

/-- The homomorphism `E_*f : E_*Y → E_*Y'` of a map `f : Y → Y'` of ring spectra. -/
def map (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y') (f : Y ⟶ Y') :
    CAlgebraHomology P →+* CAlgebraHomology P' :=
  homotopyRingHom (P.map P' f)

theorem map_unit (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y') (f : Y ⟶ Y')
    (a : ⨁ k, HomotopyPiece E k) : map P P' f (unit P a) = unit P' a := by
  rw [map, unit, unit, ← P.inl_comp_map P' f, homotopyRingHom_comp]

section NaturalMap

variable (P : RingSmashProduct E Y) (Q : RingSmashProduct E E)
  (hE : HasConvenientLevels E.toMatrixGroupSpectrum)

/-- The map `E_*E → E_*` that the product `E ∧ E → E` induces. -/
def augmentation : CAlgebraHomology Q →+ ⨁ k, HomotopyPiece E k :=
  homotopySumMap (Q.fold hE (𝟙 E))

theorem augmentation_unit (a : ⨁ k, HomotopyPiece E k) : augmentation Q hE (unit Q a) = a := by
  rw [augmentation, unit, homotopyRingHom_apply, ← homotopySumMap_comp, Q.inl_comp_fold,
    homotopySumMap_id]

theorem augmentation_map (f : Y ⟶ E) (a : CAlgebraHomology P) :
    augmentation Q hE (map P Q f a) = homotopySumMap (P.fold hE f) a := by
  rw [augmentation, map, homotopyRingHom_apply, ← homotopySumMap_comp, P.map_comp_fold]

/-- The homomorphisms `φ : E_*Y → E_*` of graded rings over `E_*`. -/
def GradedAlgHom : Type :=
  {φ : CAlgebraHomology P →+* ⨁ k, HomotopyPiece E k //
    (∀ a, φ (unit P a) = a) ∧ ∀ k x, ∃ y, φ (of _ k x) = of _ k y}

/-- The **natural map** `π₀ Hom(Y, E) → Hom_{E_*}(E_*Y, E_*)`: the homotopy class of a map `f` of
ring spectra goes to `E_*Y → E_*E → E_*`, the composite of `E_*f` and the map that the product of
`E` induces. This map has to be multiplicative, as it is for a commutative ring spectrum `E`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §16, unnumbered.
Catalogue: ht-con-e-algebra-structure-on-e-y-and-the-natural-map-0-c-alg-y-e-h. -/
def toGradedAlgHom
    (hQ : ∀ a b, augmentation Q hE (a * b) = augmentation Q hE a * augmentation Q hE b) :
    ZerothHomotopy (Y ⟶ E) → GradedAlgHom P :=
  ZerothHomotopy.lift (fun f =>
    ⟨({ augmentation Q hE with
        map_one' := (congrArg _ (map_one (unit Q)).symm).trans (augmentation_unit Q hE 1)
        map_mul' := hQ } : CAlgebraHomology Q →+* _).comp (map P Q f),
      fun a => (congrArg (augmentation Q hE) (map_unit P Q f a)).trans (augmentation_unit Q hE a),
      fun k x => ⟨_, (augmentation_map P Q hE f _).trans (homotopySumMap_of _ x)⟩⟩)
    fun f g p => Subtype.ext (RingHom.ext fun a => by
      have h := fun k => P.naiveMap_fold_eq hE p (fun n K q => by
        have h : Continuous fun t => (⟨(p t).f n, ((p t).continuous_f n).continuousGeneratedBy⟩ :
            MapSpace (Y.X n) (E.X n)) :=
          (continuous_apply n).comp (continuous_induced_dom.comp p.continuous)
        exact (MapSpace.continuous_iff.1 h q).comp continuous_swap) k
      rw [p.source, p.target] at h
      refine (augmentation_map P Q hE f a).trans (Eq.trans ?_ (augmentation_map P Q hE g a).symm)
      exact congrArg (fun φ => DirectSum.map φ a) (funext h))

end NaturalMap

/-- The ring `E_*`, if it is commutative. -/
abbrev coefficients (hE : ∀ a b : ⨁ k, HomotopyPiece E k, a * b = b * a) :
    CommRing (⨁ k, HomotopyPiece E k) :=
  { (inferInstance : Ring (⨁ k, HomotopyPiece E k)) with mul_comm := hE }

/-- The `E_*`-algebra `E_*Y`, if `E_*` is commutative and central in it. -/
abbrev algebra (hE : ∀ a b : ⨁ k, HomotopyPiece E k, a * b = b * a) (P : RingSmashProduct E Y)
    (hP : ∀ a b, unit P a * b = b * unit P a) :
    letI := coefficients hE
    Algebra (⨁ k, HomotopyPiece E k) (CAlgebraHomology P) :=
  letI := coefficients hE
  (unit P).toAlgebra' hP

end CAlgebraHomology

/-- The `E`-homology `E_*X = π_*(E ∧ X)` of a spectrum `X`. As for ring spectra, the smash product
is that of orthogonal spectra, which is right up to homotopy if `E` or `X` is flat. -/
def SpectrumHomology (S : OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum X) : Type :=
  ⨁ k, S.spectrum.naiveHomotopyGroup k

namespace SpectrumHomology

variable (S : OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum X)

instance : AddCommGroup (SpectrumHomology S) :=
  inferInstanceAs (AddCommGroup (⨁ k, S.spectrum.naiveHomotopyGroup k))

/-- `E_*X` is a module over `E_*`, since `E` acts on `E ∧ X`. -/
instance : Module (⨁ k, HomotopyPiece E k) (SpectrumHomology S) :=
  letI := homotopyModule (smashAction S) (smashAction_mul S) (smashAction_one S)
  inferInstanceAs (Module (⨁ k, HomotopyPiece E k) (⨁ k, S.spectrum.naiveHomotopyGroup k))

end SpectrumHomology

/-- A free ring spectrum on a spectrum `X`. -/
structure FreeRingSpectrum (X : OrthogonalSpectrum.{0}) where
  ring : OrthogonalRing
  convenient : HasConvenientLevels ring.toMatrixGroupSpectrum
  /-- The map `X → F`. -/
  ι : X ⟶ ring.toMatrixGroupSpectrum
  universal : ∀ R : OrthogonalRing, HasConvenientLevels R.toMatrixGroupSpectrum →
    ∀ f : X ⟶ R.toMatrixGroupSpectrum, ∃! g : ring ⟶ R, ι ≫ g.toHom = f

namespace CAlgebraHomology

variable (S : OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum X) (F : FreeRingSpectrum X)
  (P : RingSmashProduct E F.ring)

/-- The map `E_*X → E_*F` that the map from `X` to the free ring spectrum `F` induces. -/
def inclusion : SpectrumHomology S →+ CAlgebraHomology P :=
  DirectSum.map (naiveMap (P.extend S F.ι))

theorem inclusion_smul (a : ⨁ k, HomotopyPiece E k) (x : SpectrumHomology S) :
    inclusion S F P (a • x) = unit P a * inclusion S F P x := by
  induction a using DirectSum.induction_on with
  | zero => rw [zero_smul, map_zero, map_zero, zero_mul]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_mul]
  | of k a =>
    let : Gmodule (HomotopyPiece E) fun k => S.spectrum.naiveHomotopyGroup k :=
      homotopyModule (smashAction S) (smashAction_mul S) (smashAction_one S)
    have h : (inclusion S F P).comp (DistribSMul.toAddMonoidHom _ (of _ k a)) =
        (AddMonoidHom.mulLeft (unit P (of _ k a))).comp (inclusion S F P) :=
      DirectSum.addHom_ext fun l y => by
        refine (congrArg (inclusion S F P) (Gmodule.of_smul_of (HomotopyPiece E)
          (fun k => (S.spectrum.naiveHomotopyGroup k : Type)) a y)).trans ?_
        refine (DirectSum.map_of _ _ _).trans ?_
        refine (congrArg (of (HomotopyPiece P.ring) (k + l))
          (P.naiveMap_extend_smul S F.ι a y)).trans ?_
        refine (of_mul_of _ _).symm.trans ?_
        exact congrArg₂ (· * ·) (homotopyRingHom_of P.inl a).symm (DirectSum.map_of _ _ _).symm
    exact DFunLike.congr_fun h x

/-- The homomorphism `α_X : T(E_*X) → E_*F` from the tensor algebra of `E_*X`, for the free ring
spectrum `F` on a spectrum `X`: it extends the map `E_*X → E_*F`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §16, unnumbered.
Catalogue: ht-con-the-algebra-map-x-t-e-x-e-cx. -/
def tensorAlgebraMap (hE : ∀ a b : ⨁ k, HomotopyPiece E k, a * b = b * a)
    (hP : ∀ a b, unit P a * b = b * unit P a) :
    letI := coefficients hE
    letI := algebra hE P hP
    TensorAlgebra (⨁ k, HomotopyPiece E k) (SpectrumHomology S) →ₐ[⨁ k, HomotopyPiece E k]
      CAlgebraHomology P :=
  letI := coefficients hE
  letI := algebra hE P hP
  TensorAlgebra.lift _ { inclusion S F P with map_smul' := inclusion_smul S F P }

end CAlgebraHomology

end ComplementaryLemmas
