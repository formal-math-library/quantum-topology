import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.LocalSystemFamily
import Canon.LanglandsStatement.PointFamily
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.SatakeTheory.CanonicalSquareRoot

/-!
# Functors compatible with Hecke functors and the vacuum coefficient

For a Satake functor, bundles with Hecke functors and local systems with evaluation both give
families over the operad of Hecke actions.  A functor from half-twisted crystals on the stack of
bundles to sheaves on local systems is a Langlands functor when it underlies a map of these
families and its global sections are the vacuum coefficient, linearly over complexes.  Such a map
agrees with the colours only up to natural equivalence over the operators.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

variable {A B P R L C Γ Q : SSet.{u + 1}}

/-- The tuples with no colour of the factorisation part whose module has no labels. -/
def IsWithoutPoints (o : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) : Prop :=
  (o.obj 0).points.index.card = 0 ∧ (o.obj 0).size = 0

/-- The part of a family over the objects with no colour of the factorisation part and a module
without labels. -/
def withoutPoints (q : A ⟶ nerve HeckeActionOperad.{u + 1}) : A.Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | IsWithoutPoints (q.app _ x)}

/-- The module without labels, as a vertex. -/
abbrev moduleVertex : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ (HeckeActionOperad.moduleObject 0)

variable (q : A ⟶ nerve HeckeActionOperad.{u + 1}) (qB : B ⟶ nerve HeckeActionOperad.{u + 1})

/-- A map of families over the operad that carries the values of the operations to their values
and preserves colimits over every tuple. -/
def IsHeckeMap (Φ : A ⟶ B) : Prop :=
  ∃ h : Φ ≫ qB = q,
    PreservesLocallyCoCartesianEdges q qB Φ ∧
      ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ h s)

/-- Such a map lies over the operad. -/
theorem IsHeckeMap.proj {Φ : A ⟶ B} (h : IsHeckeMap q qB Φ) : Φ ≫ qB = q :=
  h.choose

/-- `F` carries the objects of `D` along the edge `f`: a transformation with locally coCartesian
components over `f` goes from their inclusion to `F`. -/
def IsTransportAlong {D : SSet.{u + 1}} (i : D ⟶ A)
    {t : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌} (f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌)
    (F : D ⟶ fibre q t) : Prop :=
  ∃ h : D ⊗ Δ[1] ⟶ A, h ≫ q = snd D Δ[1] ≫ SSet.yonedaEquiv.symm f ∧
    (∀ x : D _⦋0⦌, IsLocallyCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) ∧
    SSet.ι₀ ≫ h = i ∧ SSet.ι₁ ≫ h = F ≫ (fibre q t).ι

/-- The Hecke functor of the colours that satisfy `U` is pullback along the projection: with such
a colour fixed, the values along the Hecke map and along the projection are naturally
equivalent. -/
def IsUnitalAt (colours : A ⟶ R) (U : ℕ → R _⦋0⦌ → Prop) : Prop :=
  ∀ (n : ℕ) (v : R _⦋0⦌), U n v →
    let s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
      ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n)
    let i := (fibre ((fibre q s).ι ≫ colours) v).ι ≫ (fibre q s).ι
    ∃ F F' : (fibre ((fibre q s).ι ≫ colours) v : SSet.{u + 1}) ⟶
        fibre q (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject (n + 1))),
      IsTransportAlong q i (ComposableArrows.mk₁ (HeckeActionOperad.heckeMap n)) F ∧
      IsTransportAlong q i (ComposableArrows.mk₁ (HeckeActionOperad.projectionMap n)) F' ∧
      AreNaturallyEquivalent F F'

/-- Every object over a tuple with a colour or a scalar has a value along each operation into a
module alone: a locally coCartesian edge over that operation that starts at it. -/
def HasActionValues : Prop :=
  ∀ (x : A _⦋0⦌) (f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌) (m : ℕ),
    (∀ j, q.app _ x ≠ ComposableArrows.mk₀ (HeckeActionOperad.moduleObject j)) →
    (nerve HeckeActionOperad.{u + 1}).δ 1 f = q.app _ x →
    (nerve HeckeActionOperad.{u + 1}).δ 0 f =
      ComposableArrows.mk₀ (HeckeActionOperad.moduleObject m) →
    ∃ e : A _⦋1⦌, A.δ 1 e = x ∧ q.app _ e = f ∧ IsLocallyCoCartesianEdge q e

variable {k : Type u} [Field k] [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}
  (η : classifyingPoints k Hd ⟶ BG.obj)

/-- The colour is given by the trivial representation. -/
def IsTrivialColour (n : ℕ) (v : (representationFamily X BG) _⦋0⦌) : Prop :=
  ∃ V : PowerRepresentation k Hd (n + 1), Module.finrank k V.carrier = 1 ∧
    (∀ i v, V.coact i v = v ⊗ₜ[k] 1) ∧ IsGivenByRepresentation X η n V v

/-- The family of the automorphic side over the sources of the Satake functor: the objects of the
family with a chosen preimage of their colours under `S`. -/
abbrev satakeDomain (colours : A ⟶ Q) (S : R ⟶ Q) : SSet.{u + 1} :=
  pullback colours S

/-- `c` underlies a map of the two families that is the identity on complexes and, up to natural
equivalence over the operators, on representations; the values of Hecke functors and of scalars
exist, and the Hecke functor of the trivial representation is pullback along the projection.
So it is linear over complexes and carries Hecke functors to tensor products with evaluations,
compatibly with diagonals, with iteration and with exterior products. -/
def IntertwinesHecke {coloursA : A ⟶ Q} (qA : A ⟶ nerve HeckeActionOperad.{u + 1})
    (scalarsA : A ⟶ C) (coloursB : B ⟶ representationFamily X BG) (scalarsB : B ⟶ C)
    {S : representationFamily X BG ⟶ Q}
    (includeA : P ⟶ fibre qA moduleVertex) (includeB : L ⟶ fibre qB moduleVertex)
    (Φ : satakeDomain coloursA S ⟶ B)
    (e : P ⟶ fibre (pullback.fst coloursA S ≫ qA) moduleVertex) (c : P ⟶ L) : Prop :=
  ∃ h : IsHeckeMap (pullback.fst coloursA S ≫ qA) qB Φ,
    AreNaturallyEquivalentOver (representationFamily.proj X BG) (Φ ≫ coloursB)
      (pullback.snd coloursA S) ∧
    Φ ≫ scalarsB = pullback.fst coloursA S ≫ scalarsA ∧
    HasActionValues (pullback.fst coloursA S ≫ qA) ∧
    IsUnitalAt (pullback.fst coloursA S ≫ qA) (pullback.snd coloursA S) (IsTrivialColour X η) ∧
    e ≫ (fibre _ moduleVertex).ι ≫ pullback.fst coloursA S =
        includeA ≫ (fibre qA moduleVertex).ι ∧
      AreNaturallyEquivalent (e ≫ fibreMap Φ h.proj moduleVertex) (c ≫ includeB)

/-- Global sections of the values of `Φ` on the objects without points are `d`, linearly over
complexes: a map of families to the complexes, the identity on scalars, is right adjoint to the
pullback from the point there and is `d` over the module alone. -/
def HasSections (qP : Γ ⟶ nerve HeckeActionOperad.{u + 1}) (toB : Γ ⟶ B) (scalarsB : B ⟶ C)
    (qM : A ⟶ nerve HeckeActionOperad.{u + 1}) (scalarsM : A ⟶ C) (Φ : A ⟶ B)
    (e : P ⟶ fibre qM moduleVertex) (includeP : L ⟶ fibre qP moduleVertex) (d : P ⟶ L) : Prop :=
  ∃ (G : (withoutPoints qM : SSet.{u + 1}) ⟶ Γ) (hG : G ≫ qP = (withoutPoints qM).ι ≫ qM)
    (e' : P ⟶ fibre ((withoutPoints qM).ι ≫ qM) moduleVertex),
    PreservesLocallyCoCartesianEdges ((withoutPoints qM).ι ≫ qM) qP G ∧
    G ≫ toB ≫ scalarsB = (withoutPoints qM).ι ≫ scalarsM ∧
    IsRightAdjointOn toB ((withoutPoints qM).ι ≫ Φ) G ∧
    e' ≫ (fibre _ moduleVertex).ι ≫ (withoutPoints qM).ι = e ≫ (fibre qM moduleVertex).ι ∧
    AreNaturallyEquivalent (e' ≫ fibreMap G hG moduleVertex) (d ≫ includeP)

section

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  (η : classifyingPoints k Hd ⟶ BG.obj) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- The automorphic family with the representations whose values by `S` are its colours. -/
abbrev satakeFamily : SSet.{u + 1} :=
  satakeDomain (globalAutomorphicFamily.keepColours χ hχ) S

/-- It lies over the operators of Hecke actions. -/
abbrev satakeFamily.proj : satakeFamily hχ S ⟶ nerve HeckeActionOperad.{u + 1} :=
  pullback.fst _ _ ≫ globalAutomorphicFamily.proj χ hχ

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  (η : classifyingPoints k Hd ⟶ BG.obj) {L : StackLine (bunStack X (hopfGroup k H))}
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- **The coarse Langlands functor** of a connected reductive group `G = Spec H` on a smooth
projective curve: the functor `coarse` from half-twisted crystals on the stack of `G`-bundles to
quasi-coherent sheaves on the stack of local systems of the Langlands dual group `Ǧ = Spec Hd` that
is right adjoint to `E ↦ E ⋆ A`, the spectral action on the vacuum Poincaré object `A`
(`LanglandsStatement.isLanglandsFunctor_iff_isLeftAdjoint`).  Every smooth projective curve has one,
for any two dual groups (`LanglandsStatement.exists_isLanglandsFunctor`), and there are curves of
every genus (`LanglandsStatement.exists_isLanglandsFunctor_curveGenus`).  It is unique
(`LanglandsStatement.IsLanglandsFunctor.areNaturallyEquivalent`), and for every identification of
the ratios of the determinant line with relative determinants there is one
(`LanglandsStatement.exists_isLanglandsFunctor_of_isDetRatio`).  The object `A` exists
(`LanglandsStatement.exists_isPoincareObject`), and the functor `E ↦ E ⋆ A` is unique and sends the
structure sheaf to `A` (`LanglandsStatement.IsSpectralAction.areNaturallyEquivalent`,
`LanglandsStatement.IsSpectralAction.exists_isInvertibleEdge`).

Convention: wider than source: S, coeff, L, Hd, BG are arguments; QCoh values as coarse functor, no IndCoh lift; Rep(Ǧ)_Ran-linearity, compatibilities: one map of Hecke-operad families, identity on complexes, colours up to equivalence; actions valued, unit by projection; some relative-det ratio compares twists

The definition characterises this functor: it intertwines the Hecke functors of the Satake functor
`S` with tensor products with the evaluations, and global sections after it are the vacuum
coefficient `coeff`, linearly over complexes.
The groups are dual for pinnings `P` and `Pd`, for which `S` is a Satake functor, and `coeff` is the
vacuum coefficient for `P` and a square root of the canonical bundle.

Global sections after `coarse` are linear over complexes; that they are `coeff` is asked as
functors, which is enough, as this fixes `coarse`
(`LanglandsStatement.IsLanglandsFunctor.areNaturallyEquivalent`). The condition at the unit is on
the source alone: the map then respects it (`LanglandsStatement.IntertwinesHecke.exists_unit`), as
it respects iteration.  Compatibilities with diagonals, iteration and exterior products are those of
the map of families, and actions have values; the twists are compared by some ratio of the line that
identifies relative determinants, and then by every such ratio
(`LanglandsStatement.isLanglandsFunctor_iff_of_isDetRatio`).

Linearity over quasi-coherent sheaves on local systems is linearity over the representations of `Ǧ`
over the Ran space, of which they are a localisation: the second paper of the series states both
properties in this form in section 18.1.  The lift to ind-coherent sheaves is another functor.

See more: glc-i-construction-functor p.13 ; glc-i-construction-functor p.14 -/
def IsLanglandsFunctor
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k))
    (coarse : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)) : Prop :=
  (HopfAlgebra.IsReductive k H ∧ ConnectedSpace (PrimeSpectrum H)) ∧
    (HopfAlgebra.IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd)) ∧
    IsClassifyingStack k Hd η ∧ IsDetLine L ∧
    (∃ (Λ : Type u) (_ : AddCommGroup Λ) (_ : Module.Free ℤ Λ) (_ : Module.Finite ℤ Λ)
      (P : HopfAlgebra.Pinning k H Λ) (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ))
      (θ : SatakeTheory.CanonicalSquareRoot X.hom),
      P.IsDual Pd ∧ IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S ∧
        SatakeTheory.CoarseFunctor.IsVacuumCoefficient P θ.lineBundle.obj coeff) ∧
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (Φ : satakeFamily hχ S ⟶ spectralFamily X BG)
      (e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex),
      IntertwinesHecke (spectralFamily.proj X BG) X η (globalAutomorphicFamily.proj χ hχ)
          (globalAutomorphicFamily.keepScalars χ hχ) (spectralFamily.keepColours X BG)
          (spectralFamily.keepScalars X BG) (globalAutomorphicFamily.fromBunSheaves χ hχ)
          (spectralFamily.fromSheaves X BG) Φ e coarse ∧
        HasSections (pointFamily.proj k) (pointFamily.toLocalSystems X BG)
          (spectralFamily.keepScalars X BG) (satakeFamily.proj hχ S)
          (pullback.fst _ _ ≫ globalAutomorphicFamily.keepScalars χ hχ) Φ e
          (pointFamily.fromComplexes k) coeff

end

end LanglandsStatement

end
