/-
Colours that are complexes, and their satellites formed term by term.
-/
import Canon.FoamCategories.Kirby.BandSum.Complexes
import Canon.FoamCategories.Kirby.ColouredExtension
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.Pi

/-!
# Colours that are complexes

A colour may be a bounded complex over the annular Bar-Natan category, or a filtered colimit of
such complexes.  A functor of tuples of shifted tensor powers that is linear in each variable,
such as the satellite functor of a framed tangle, is applied to a tuple of complexes term by
term: in degree `n` this gives the formal sum of its values at the terms of total degree `n`,
with the differentials of the complexes under the rule of signs of the tensor product.

## Main definitions

* `FoamCat.ComplexColour.inDegreeZero`: an annular object as a complex in degree zero.
* `FoamCat.IsTermwiseExtension`: a functor applied to complexes term by term.
* `FoamCat.IsIndExtension`: a functor extended objectwise to ind-objects, in each variable.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Limits

/-- An object of the annular category as a complex of colours in degree zero.

See more: hrw-kirby-color-khovanov p.69 -/
def ComplexColour.inDegreeZero (k : Type) [CommRing k] :
    AnnularBarNatan k ⥤ ComplexColour k :=
  ObjectProperty.lift _
    (HomologicalComplex.single (AnnularBarNatan k) (ComplexShape.up ℤ) 0 ⋙
      HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ))
    fun M => (Set.finite_singleton (0 : ℤ)).subset fun p hp =>
      not_not.1 fun h => hp (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M p h)

variable {k : Type} [CommRing k] {r : ℕ}

/-- A place in the tuple of complexes `X` of total degree `n`: for each complex a degree in which
it is nonzero and one of the tensor powers summed there, the degrees adding up to `n`. -/
abbrev TermIndex (X : Fin r → ComplexColour k) (n : ℤ) : Type :=
  {z : ∀ j, Σ p : {p : ℤ // ¬ IsZero ((X j).obj.as.X p)}, ((X j).obj.as.X p).ι //
    ∑ j, ((z j).1 : ℤ) = n}

/-- There are finitely many places of each degree. -/
instance TermIndex.fintype (X : Fin r → ComplexColour k) (n : ℤ) : Fintype (TermIndex X n) :=
  haveI (j : Fin r) : Finite {p : ℤ // ¬ IsZero ((X j).obj.as.X p)} := (X j).property.to_subtype
  Fintype.ofFinite _

/-- The tuple of tensor powers at a place. -/
def termTuple {X : Fin r → ComplexColour k} {n : ℤ} (z : TermIndex X n) :
    Fin r → ShiftedDottedTL k :=
  fun j => ((X j).obj.as.X (z.1 j).1).X (z.1 j).2

variable {E : Type*} [Category E] [Preadditive E]

/-- The term of total degree `n`: the formal sum of the values of `Φ` at the places of that
degree. -/
def termObj (Φ : (Fin r → ShiftedDottedTL k) ⥤ E) (X : Fin r → ComplexColour k) (n : ℤ) :
    Mat_ E where
  ι := TermIndex X n
  X z := Φ.obj (termTuple z)

/-- The identity entry between two places in the factor `j`. -/
def termUnit {X : Fin r → ComplexColour k} {n m : ℤ} (z : TermIndex X n) (w : TermIndex X m)
    (j : Fin r) : termTuple z j ⟶ termTuple w j :=
  letI := Classical.decEq (Σ p : {p : ℤ // ¬ IsZero ((X j).obj.as.X p)}, ((X j).obj.as.X p).ι)
  if h : z.1 j = w.1 j then
    eqToHom (congrArg (fun y : (Σ p : {p : ℤ // ¬ IsZero ((X j).obj.as.X p)},
      ((X j).obj.as.X p).ι) => ((X j).obj.as.X y.1).X y.2) h)
  else 0

/-- The differential out of the term of degree `n`: the differential of the `i`th complex with
the identities of the others, summed over `i` with the sign of the degrees before the `i`th. -/
def termDiff (Φ : (Fin r → ShiftedDottedTL k) ⥤ E) (X : Fin r → ComplexColour k) (n : ℤ) :
    termObj Φ X n ⟶ termObj Φ X (n + 1) := fun z w =>
  ∑ i, ((∑ j with j < i, ((z.1 j).1 : ℤ)).negOnePow : ℤ) • Φ.map (fun j =>
    if j = i then ((X j).obj.as.d (z.1 j).1 (w.1 j).1) (z.1 j).2 (w.1 j).2 else termUnit z w j)

/-- The map that a tuple of chain maps `f` gives on the terms of degree `n`. -/
def termMap (Φ : (Fin r → ShiftedDottedTL k) ⥤ E) {X Y : Fin r → ComplexColour k}
    (f : ∀ j, (X j).obj.as ⟶ (Y j).obj.as) (n : ℤ) : termObj Φ X n ⟶ termObj Φ Y n := fun z w =>
  Φ.map fun j => if h : ((z.1 j).1 : ℤ) = (w.1 j).1 then
    ((f j).f (z.1 j).1 ≫ eqToHom (congrArg (Y j).obj.as.X h)) (z.1 j).2 (w.1 j).2 else 0

/-- **`Θ` applies `Φ` to complexes term by term**: it sends a tuple of bounded complexes over the
annular category to a complex that has in each degree `n` the formal sum of the values of `Φ` at
the tuples of terms of total degree `n`, with the differentials of the complexes put in one
variable at a time under the rule of signs, and a tuple of chain maps to the class of the chain
map with the values of `Φ` at their entries.

See more: hrw-kirby-color-khovanov p.69
See more: hrw-kirby-color-khovanov p.67
Convention: `Φ` is meant linear in each variable: an extension forces additivity (nontrivial `k`), scalars enter no composite; several complexes give the total complex, signs in component order; values are complexes of formal sums over the target, as in the source, not totalised (needs a chain-level lift). -/
def IsTermwiseExtension (Φ : (Fin r → ShiftedDottedTL k) ⥤ E)
    (Θ : (Fin r → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E)) : Prop :=
  ∃ (C : (Fin r → ComplexColour k) → CochainComplex (Mat_ E) ℤ)
    (hC : ∀ X n, (C X).X n = termObj Φ X n)
    (e : ∀ X, (Θ.obj X).obj ≅ (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).obj (C X)),
    (∀ X n, eqToHom (hC X n).symm ≫ (C X).d n (n + 1) ≫ eqToHom (hC X (n + 1)) =
      termDiff Φ X n) ∧
    ∀ X Y (f : ∀ j, (X j).obj.as ⟶ (Y j).obj.as), ∃ g : C X ⟶ C Y,
      (∀ n, eqToHom (hC X n).symm ≫ g.f n ≫ eqToHom (hC Y n) = termMap Φ f n) ∧
      (Θ.map (fun j => ObjectProperty.homMk
          ((HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map (f j)) :
            X ⟶ Y)).hom =
        (e X).hom ≫ (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).map g ≫ (e Y).inv

/-- **`Ψ` extends `Θ` objectwise to ind-objects**: in each variable, the others being fixed, it
preserves filtered colimits, and on tuples of objects it is naturally isomorphic to `Θ`.

See more: hrw-kirby-color-khovanov p.14
See more: hrw-kirby-color-khovanov p.68
Convention: p.14's extension for the target `Ind D`, which has all filtered colimits, of `Θ` followed by the inclusion: satellites have only formal colimits, so values are ind-objects. It is a property, as it is determined only up to natural isomorphism; the source uses one symbol for both. -/
structure IsIndExtension {C D : Type*} [Category.{0} C] [Category.{0} D] (Θ : (Fin r → C) ⥤ D)
    (Ψ : (Fin r → Ind C) ⥤ Ind D) : Prop where
  /-- Filtered colimits are preserved in each variable. -/
  preservesFilteredColimits : ∀ (i : Fin r) (X : {j : Fin r // j ≠ i} → Ind C),
    PreservesFilteredColimitsOfSize.{0, 0} (Prod.sectR X (Ind C) ⋙ colourInsert i ⋙ Ψ)
  /-- On tuples of objects it is the given functor. -/
  restriction : Nonempty (Functor.pi (fun _ : Fin r => Ind.yoneda (C := C)) ⋙ Ψ ≅ Θ ⋙ Ind.yoneda)

end FoamCat

end
