import Canon.ClassicalLanglands.DModule.OrderFiltration
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# The cotangent bundle of a smooth scheme in characteristic zero

Over an affine open `U` of a smooth scheme in characteristic zero `gr D_X(U)` is the symmetric
algebra of the vector fields on `U`, so that `Spec gr D_X(U)` is the cotangent bundle of `U`.
The cotangent bundle is the scheme over `X` glued from these charts, the relative spectrum of the
quasi-coherent algebra `gr D_X`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

theorem restrictSymbols_self (U : X.left.Opens) :
    restrictSymbols X (le_refl U) = RingHom.id (SymbolRing X U) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (Polynomial.ext fun _ => Polynomial.coeff_map _ _)))

theorem restrictSymbols_comp {U U' U'' : X.left.Opens} (h : U' ≤ U) (h' : U'' ≤ U') :
    (restrictSymbols X h').comp (restrictSymbols X h) = restrictSymbols X (h'.trans h) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (Polynomial.map_map _ _ _)))

theorem functionSymbol_restrict {U U' : X.left.Opens} (h : U' ≤ U) :
    (functionSymbol X U').comp (X.left.presheaf.map (homOfLE h).op).hom =
      (restrictSymbols X h).comp (functionSymbol X U) :=
  RingHom.ext fun a => congrArg (Ideal.Quotient.mk _) (Subtype.ext
    ((congrArg Polynomial.C (Subtype.ext (funext fun V => congrArg (Algebra.lsmul k k _)
      (restrictSections_restrictSections X h V.2 a)))).trans
        (Polynomial.map_C (restrictOperators X h).toRingHom).symm))

open Scheme.AffineZariskiSite in
/-- The graded rings `gr D_X(U)` of the affine opens `U`, with restriction to basic opens. -/
def symbolPresheaf : X.left.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (SymbolRing X U.unop.toOpens)
  map i := CommRingCat.ofHom (restrictSymbols X (toOpens_mono i.unop.le))
  map_id U := congrArg CommRingCat.ofHom (restrictSymbols_self X U.unop.toOpens)
  map_comp i j := congrArg CommRingCat.ofHom
    (restrictSymbols_comp X (toOpens_mono i.unop.le) (toOpens_mono j.unop.le)).symm

open Scheme.AffineZariskiSite in
/-- Functions on the affine opens as symbols of degree zero, which make `gr D_X` an algebra over
the functions. -/
def functionSymbols :
    (toOpensFunctor X.left).op ⋙ X.left.presheaf ⟶ symbolPresheaf X where
  app U := CommRingCat.ofHom (functionSymbol X U.unop.toOpens)
  naturality _ _ i := congrArg CommRingCat.ofHom
    (functionSymbol_restrict X (toOpens_mono i.unop.le))

/-- The chart `Spec gr D_X(U)` over an affine open `U`, with its map `Spec gr D_X(U) → U ⊆ X`. -/
def cotangentChartBase (U : X.left.affineOpens) :
    Spec (CommRingCat.of (SymbolRing X U.1)) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) ≫ U.2.fromSpec

open Scheme.AffineZariskiSite in
open scoped Classical in
/-- The scheme over `X` glued from the charts `Spec gr D_X(U)`, together with the charts. They glue
if `gr D_X` is quasi-coherent, that is `gr D_X(D(f)) = gr D_X(U)[1/f]` for every function `f` on an
affine open `U`; otherwise `X` is taken, with the maps of the charts to `X`. -/
def cotangentGluing : Σ T : Over X.left,
    ∀ U : X.left.affineOpens, Over.mk (cotangentChartBase X U) ⟶ T :=
  if h : (functionSymbols X).Coequifibered then
    ⟨Over.mk (relativeGluingData h).toBase, fun U =>
      Over.homMk ((relativeGluingData h).cover.f U) ((relativeGluingData h).ι_toBase U)⟩
  else ⟨Over.mk (𝟙 X.left), fun U => Over.homMk (cotangentChartBase X U)⟩

/-- The cotangent bundle `T*X` of a smooth scheme over a field of characteristic zero: the relative
spectrum of `gr D_X`, the scheme glued from the charts `Spec gr D_X(U)`, `U` affine open.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Theorem 2.21;
Remark 3.20

Convention: it is defined for every scheme over a commutative ring and is the cotangent bundle only for smooth schemes in characteristic zero, where `gr D_X ≅ Sym T_X`; where `gr D_X` is not quasi-coherent, which never happens for those, its value is `X`. -/
def cotangentBundle : Scheme.{u} :=
  (cotangentGluing X).1.left

/-- The chart of the cotangent bundle over an affine open, as a map of schemes. -/
def cotangentChartHom (U : X.left.affineOpens) :
    Spec (CommRingCat.of (SymbolRing X U.1)) ⟶ cotangentBundle X :=
  ((cotangentGluing X).2 U).left

/-- The chart of the cotangent bundle over an affine open, on points. -/
def cotangentChart (U : X.left.affineOpens) :
    TopCat.of (PrimeSpectrum (SymbolRing X U.1)) ⟶ (cotangentBundle X).carrier :=
  (cotangentChartHom X U).base

/-- The projection `T*X → X`. Like `cotangentBundle` it is defined for every scheme over a
commutative ring; it is the usual projection for smooth schemes in characteristic zero.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Remark 3.20

Convention: where `gr D_X` is not quasi-coherent, so that `cotangentBundle X` is `X`, it is the identity. -/
def cotangentProjection : cotangentBundle X ⟶ X.left :=
  (cotangentGluing X).1.hom

end ClassicalLanglands
