/-
Khovanov homology of cables of framed links as a functor, and the homology coloured by the Kirby
colour.
-/
import Canon.FoamCategories.Kirby.AnnularCobordism
import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Knot.TubeParallelField
import Canon.Lemmas.Knot.TubeTransfer
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.GradedObject

/-!
# Kirby-coloured Khovanov homology

A functorial link homology, given as a lasagna algebra `A` with the gradings of `gl₂`, and a tube of
a link in space give a functor from tuples of shifted tensor powers of the essential circle to
bigraded vector spaces: a tuple goes to the homology of the cable with these numbers of parallels,
seen in the 3-sphere and framed by the tube, a cup and a cap to the maps of the annuli born and
dying between neighbouring parallels, a dot to half the map of a handle on a parallel.  Extended to
colours and evaluated at the Kirby colour on every component, it is the Kirby-coloured homology of
the framed link; for the algebra `A` of functorial `gl₂` Khovanov–Rozansky homology
(`FoamCat.IsFoamKhRAlgebra`) it is the Kirby-coloured Khovanov homology.

The degrees are those of the homology of the framed cable, raised in `q` by the shifts.  They change
with the orientations of the components, by an overall shift for each parity class, so the
definitions take an optional regrading of each class, zero unless given.

## Main definitions

* `FoamCat.KirbyColour.framedCable T m`: the alternating cable in the 3-sphere, framed by the tube.
* `FoamCat.KirbyColour.MultilinearFunctor k n`: a functor of tuples that is linear in each variable.
* `FoamCat.KirbyColour.IsCablingFunctor A T Φ`: `Φ` is the homology of the cables along `T`.
* `FoamCat.KirbyColour.IsKirbyColouredKhR A L H L₁`: `H` is the Kirby-coloured homology of `L`,
  the components in `L₁` (none by default) keeping one strand.
* `FoamCat.KirbyColour.IsKhovanovCablingFunctor`, `FoamCat.KirbyColour.IsColouredKhR`: the cabling
  functor of `gl₂` Khovanov–Rozansky homology and the homology of a coloured link.
* `FoamCat.KirbyColour.ActsByCobordisms A T Φ`: all surfaces of a generator have the same map.
* `FoamCat.KirbyColour.IsKirbySatelliteKhR`: the homology `Kh(L₁ ∪ L₂^ω)`.
* `FoamCat.KirbyColour.IsRenormalizedKirbyKhR`: the same in renormalized degrees, which do not see
  orientations (`FoamCat.KirbyColour.orientationShift`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff Matrix
open Lasagna (copyRadius)

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The alternating cable of a tubed link of space as a framed oriented link of the 3-sphere: its
parallels carried over by inverse stereographic projection, each framed by the image of the vector
`I` of the disc of the tube, so parallel to its component and framed like it. It does not depend on
the numbering of the parallels: `Checks.framedCable_eq_of_numbering`. -/
def framedCable (T : Knot.Tube L) (m : Fin n → ℕ) : Lasagna.SphereLink where
  tangents := {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨(alternatingCable T m).toSphere i t,
    a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((alternatingCable T m).toSphere i) t (1 : ℝ)⟩}
  framing := {v | ∃ i t, v = T.toSphere.parallelField
    (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2) Complex.I
    ((Fintype.equivFin (Parallel m)).symm i).1
    (parallelSign ((Fintype.equivFin (Parallel m)).symm i).2 * t)}
  exists_parametrization' := by
    refine ⟨_, (alternatingCable T m).toSphere, fun i t => T.toSphere.parallelField
      (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2) Complex.I
      ((Fintype.equivFin (Parallel m)).symm i).1
      (parallelSign ((Fintype.equivFin (Parallel m)).symm i).2 * t), fun i => ?_, fun i t => ?_,
      fun _ _ => rfl, fun i t c => T.toSphere.parallelField_ne Complex.I_ne_zero _ _ _ t c,
      rfl, rfl⟩
    · exact (T.toSphere.contMDiff_parallelField _ _ _).comp
        (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id))
    · have h := T.toSphere.periodic_parallelField
        (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2) Complex.I
        ((Fintype.equivFin (Parallel m)).symm i).1
      rcases neg_one_pow_eq_or ℝ (((Fintype.equivFin (Parallel m)).symm i).2 : ℕ) with hd | hd <;>
        simp only [parallelSign, hd]
      · rw [one_mul, one_mul]; exact h t
      · rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]; exact h.sub_eq _

/-- The bidegree of the homology of the framed cable that lies over the bidegree `p` after the
shifts `t` and the regrading `d` of the parity class of `m`. -/
def cableDegree (t : Fin n → ℤ) (m : Fin n → ℕ) (p : ℤ × ℤ)
    (d : (Fin n → ZMod 2) → ℤ × ℤ := 0) : ℤ × ℤ :=
  let p' := p - d fun i => (m i : ZMod 2)
  (p'.1, p'.2 - ∑ i, t i)

variable {k : Type} [Field k] [CharZero k]

/-- The tuple of shifted tensor powers `q^(t i) c^(m i)`. -/
abbrev powers (k : Type) [CommRing k] (t : Fin n → ℤ) (m : Fin n → ℕ) :
    Fin n → ShiftedDottedTL k :=
  fun l => ShiftedDottedTL.obj k (t l) (m l)

/-- A cup with `j` strands on its left in the `i`-th factor, the identity in the others. -/
def cupAt (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j ≤ m i) :
    powers k t m ⟶ powers k t (addPair m i) :=
  fun l => if h : l = i then
      ShiftedDottedTL.gen .cup j (m l - j) (by subst h; simp [DottedTLGen.dom]; omega)
        (by subst h; simp [DottedTLGen.cod, addPair]; omega) (sub_self _).symm
    else eqToHom (by simp [powers, addPair, h])

/-- A cap with `j` of the remaining strands on its left in the `i`-th factor, the identity in the
others. -/
def capAt (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j ≤ m i) :
    powers k t (addPair m i) ⟶ powers k t m :=
  fun l => if h : l = i then
      ShiftedDottedTL.gen .cap j (m l - j) (by subst h; simp [DottedTLGen.dom, addPair]; omega)
        (by subst h; simp [DottedTLGen.cod]; omega) (sub_self _).symm
    else eqToHom (by simp [powers, addPair, h])

/-- A dot on the strand `a`, with the shift of its factor lowered by `2`. -/
def dotAt (t : Fin n → ℤ) (m : Fin n → ℕ) (a : Parallel m) :
    powers k t m ⟶ powers k (t - Pi.single a.1 2) m :=
  fun l => if h : l = a.1 then
      ShiftedDottedTL.gen .dot a.2 (m l - 1 - a.2)
        (by subst h; simp [DottedTLGen.dom]; omega) (by subst h; simp [DottedTLGen.cod]; omega)
        (by subst h; simp [DottedTLGen.degree])
    else eqToHom (by simp [powers, h])

/-- **A functor of `n` variables that is linear in each**: a functor from tuples of shifted tensor
powers of the essential circle to bigraded vector spaces which, all variables but one being
fixed, is linear on morphisms.  It has one extension, up to isomorphism, to a functor of tuples of
objects of the annular Bar-Natan category that is linear in each variable
(`FoamCat.KirbyColour.MultilinearFunctor.exists_annularExtension`), and every such functor restricts
to one of these (`FoamCat.KirbyColour.MultilinearFunctor.exists_eq_annularRestriction`).

See more: hrw-kirby-color-khovanov p.67
Convention: multilinearity on shifted tensor powers; the annular Bar-Natan category consists of their formal finite sums, to which such a functor extends uniquely up to isomorphism. -/
structure MultilinearFunctor (k : Type) [CommRing k] (n : ℕ) where
  /-- The functor of tuples. -/
  toFunctor : (Fin n → ShiftedDottedTL k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)
  /-- Linearity in each variable. -/
  map_smul_add : ∀ (i : Fin n) (X : {j : Fin n // j ≠ i} → ShiftedDottedTL k)
    {A B : ShiftedDottedTL k} (c : k) (f g : A ⟶ B) (p : ℤ × ℤ),
    (Prod.sectR X _ ⋙ colourInsert i ⋙ toFunctor).map (c • f + g) p =
      c • (Prod.sectR X _ ⋙ colourInsert i ⋙ toFunctor).map f p +
        (Prod.sectR X _ ⋙ colourInsert i ⋙ toFunctor).map g p

/-- The shell diagram `E` takes the class `x` of bidegree `p` to the class `y` of bidegree `q`. -/
def IsShellImage {A : Lasagna.Theory.{0} k 2} {K K' : Lasagna.SphereLink}
    (E : Lasagna.Diagram (fun _ : Unit => K) K') {p q : ℤ × ℤ} (x : A.space K p)
    (y : A.space K' q) : Prop :=
  DirectSum.of (fun r => A.space K' r) (E.surface.degree 2 fun _ => p)
      (A.evaluate E (fun _ => p) fun _ => x) =
    DirectSum.of (fun r => A.space K' r) q y

/-- The isomorphisms `η` of the values of `Φ` with homologies of the framed cables, in bidegrees
`D`, take each cup and cap to the map of a shell over an annulus born or dying between neighbouring
parallels, and twice each dot to that of a shell over a handled cylinder. -/
def IsCableIso (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L) (Φ : MultilinearFunctor k n)
    {D : (Fin n → ℤ) → (Fin n → ℕ) → ℤ × ℤ → ℤ × ℤ}
    (η : ∀ (t : Fin n → ℤ) (m : Fin n → ℕ) (p : ℤ × ℤ),
      Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (D t m p)) : Prop :=
  (∀ t m i j, ∀ hj : j ≤ m i, ∃ S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i)),
      IsPairBirth T m i j S ∧ E.IsShellOver S ∧ ∀ p x, IsShellImage E (η t m p x)
        (η t (addPair m i) p ((Φ.toFunctor.map (cupAt t m i j hj) p).hom x))) ∧
  (∀ t m i j, ∀ hj : j ≤ m i, ∃ S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T m),
      IsPairDeath T m i j S ∧ E.IsShellOver S ∧ ∀ p x, IsShellImage E (η t (addPair m i) p x)
        (η t m p ((Φ.toFunctor.map (capAt t m i j hj) p).hom x))) ∧
  ∀ t m a, ∃ S, ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      IsHandledCylinder T m a S ∧ E.IsShellOver S ∧ ∀ p x, IsShellImage E (η t m p x)
        ((2 : k) • η (t - Pi.single a.1 2) m p ((Φ.toFunctor.map (dotAt t m a) p).hom x))

/-- **Khovanov homology of the cables of a framed link** over a field of characteristic zero, as
the multilinear functor `Φ` of tuples of objects of the annular Bar-Natan category, for a
functorial link homology `A` with the gradings of `gl₂`, such as `KhR₂`
(`FoamCat.IsFoamKhRAlgebra`): it takes the tuple `q^(t i) c^(m i)` to the homology of the framed
cable with `m i` alternately oriented parallels of the `i`-th component, raised in `q` by `∑ t i`,
a cup or cap to the map of the annulus born or dying between the neighbouring parallels, and twice
a dot to the map of a handle on its parallel, the cobordisms being put in a shell of the 4-ball.
A regrading `d`, zero unless given, is added to the degrees, one value for each parity class of
`m`, which all these maps preserve.  For functorial `gl₂` Khovanov–Rozansky homology there is such a
functor along every tube (`FoamCat.KirbyColour.exists_isCablingFunctor_isKhRTwo`), and it is unique
up to isomorphism (`KhovanovStudies.nonempty_natIso_of_isCablingFunctor`).

See more: hrw-kirby-color-khovanov p.67
See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.71
Convention: `Kh` is generalised to any theory `A`, the source's being functorial Khovanov homology (any fix, p.67); degrees of framed cables, `(h,q)` is their `(h, q-∑t)`; `d`, zero unless given, adds a shift per parity class; a generator goes to one such surface's map, independence not assumed; powers left to right. -/
structure IsCablingFunctor [CharZero k] (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L)
    (Φ : MultilinearFunctor k n) (d : (Fin n → ZMod 2) → ℤ × ℤ := 0) : Prop where
  /-- The values are the homologies of the cables, the generators acting by cobordism maps. -/
  exists_cableIso : ∃ η : ∀ (t : Fin n → ℤ) (m : Fin n → ℕ) (p : ℤ × ℤ),
      Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (cableDegree t m p d),
    IsCableIso A T Φ η

/-- The bidegree of the homology of the framed cable that lies over the bidegree `p` after the
shifts `t`, which raise the quantum degree. -/
abbrev shiftedDegree (t : Fin n → ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, p.2 - ∑ i, t i)

/-- **Cabling in Khovanov homology**: along the tube `T`, `Φ` is the functor of a framed oriented
link on tuples of shifted tensor powers of the essential circle, for a fix `A` of functorial `gl₂`
Khovanov–Rozansky homology over a field of characteristic zero.  The annular Bar-Natan category
consists of the finite sums of these powers, to which `Φ` extends by additivity.  It takes
`q^(t i) c^(m i)` to the homology of the framed cable with `m i` alternately oriented parallels of
the `i`-th component, raised in `q` by `∑ t i`, cups and caps to the maps of annuli born and dying
between neighbouring parallels and twice a dot to the map of a handle on its parallel.  Every
surface that represents a generator gives the value of the generator, not only one
(`FoamCat.KirbyColour.IsKhovanovCablingFunctor.actsByCobordisms`).

Convention: `Kh` is functorial `gl₂` foam homology, the fix that p.67 prefers (the choice plays no role there), its maps fitting together as a theory's; degrees are those of framed cables, so `(h, q)` is their `(h, q - ∑ t)`; given on tensor powers, not their sums; a generator goes to the map of one such surface; powers run left to right.

There is a fix `A` (`StatementNotions.exists_isFoamKhRAlgebra_of_one_le`).  Along every tube there is
such a functor (`FoamCat.KirbyColour.exists_isKhovanovCablingFunctor`), and only one up to
isomorphism, whichever fix is taken
(`FoamCat.KirbyColour.IsKhovanovCablingFunctor.nonempty_natIso`).

See more: hrw-kirby-color-khovanov p.67
See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.71 -/
structure IsKhovanovCablingFunctor [CharZero k] (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L)
    (Φ : MultilinearFunctor k n) : Prop where
  /-- The link homology is functorial `gl₂` Khovanov–Rozansky homology. -/
  isFoamKhRAlgebra : IsFoamKhRAlgebra A
  /-- The values are the homologies of the cables, the generators acting by cobordism maps. -/
  exists_cableIso : ∃ η : ∀ (t : Fin n → ℤ) (m : Fin n → ℕ) (p : ℤ × ℤ),
      Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (shiftedDegree t p),
    IsCableIso A T Φ η

/-- `H` is the value of the multilinear functor `Φ`, extended to colours, at the tuple that has one
strand in the places of `L₁` and the Kirby colour in the others, bidegree by bidegree. -/
def IsKirbyValue (Φ : MultilinearFunctor k n) (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k))
    (L₁ : Finset (Fin n) := ∅) : Prop :=
  ∃ Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
    IsColourExtension Φ.toFunctor Ψ ∧ ∀ p, Nonempty (H p ≅ Ψ.obj (fun i =>
      if i ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k) p)

/-- **The Kirby-coloured Khovanov homology** `Kh(L₁ ∪ L₂^ω)` of a framed oriented link of the
3-sphere, split into the components in `L₁`, which carry one strand, and the others, which carry
the Kirby colour, for a functorial theory `A` such as `KhR₂`, is the bigraded space `H`: for a
tubed link in space that is isotopic to `L` and framed like it, the homology of cables, extended to
a functor from colours to bigraded spaces, has the value `H` at this tuple of colours, bidegree by
bidegree.  For functorial `gl₂` Khovanov–Rozansky homology every framed link has such an `H`
(`FoamCat.KirbyColour.exists_isKirbyColouredKhR`), and any two are isomorphic
(`FoamCat.KirbyColour.nonempty_iso_of_isKirbyColouredKhR`).  In closed form it is, in each bidegree,
the product over the parities of the components, odd on `L₁`, of the colimits of the homologies of
the cables with one strand on `L₁`, symmetrised elsewhere
(`FoamCat.KirbyColour.isKirbyColouredKhR_iff_sublink`).  Without a sublink `L₁` it is `Kh(L^ω)`.
With a regrading `d` the summand of each parity of the colours is shifted by its value.

Convention: framed degrees, regraded by `d` per parity (`IsCablingFunctor`), zero unless given; so reversing a component may shift a summand; `L₁` is empty unless given; a relation, as tube and functor are chosen, independence not assumed; `S³ = ℝ³ ∪ {∞}` stereographically; `A` generalises `Kh`. 

The Kirby-coloured Khovanov homology of the unknot of framing `0` has rank two in each of the
bidegrees `(0, 0)`, `(0, -2)`, `(0, -4)` and so on, and is zero in the others
(`FoamCat.KirbyColour.IsKirbyColouredKhR.finrank_unknot`).

See more: hrw-kirby-color-khovanov p.5
See more: hrw-kirby-color-khovanov p.68 -/
def IsKirbyColouredKhR (A : Lasagna.Theory.{0} k 2)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) (L₁ : Finset (Fin n) := ∅)
    (d : (Fin n → ZMod 2) → ℤ × ℤ := 0) : Prop :=
  ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K),
    K.toSphere.IsotopicB L.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i) ∧
    ∃ Φ : MultilinearFunctor k n, IsCablingFunctor A T Φ d ∧ IsKirbyValue Φ H L₁

/-- Every shell over every cobordism in `P` takes the class `x` to the class `y`. -/
def IsImageUnder {A : Lasagna.Theory.{0} k 2} {K K' : Lasagna.SphereLink} {m m' : ℕ}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {C' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (P : Knot.LinkCobordism C C' → Prop)
    {p q : ℤ × ℤ} (x : A.space K p) (y : A.space K' q) : Prop :=
  ∀ S, P S → ∀ E : Lasagna.Diagram (fun _ : Unit => K) K', E.IsShellOver S → IsShellImage E x y

/-- **The generators act by their cobordisms**: for isomorphisms `η` of the values of `Φ` with the
homologies of the framed cables every annulus born or dying between neighbouring parallels has the
map of the cup or cap, and every handle on a parallel has twice the map of the dot, whichever
surface and shell represent them. -/
def ActsByCobordisms (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L)
    (Φ : MultilinearFunctor k n) : Prop :=
  ∃ η : ∀ (t : Fin n → ℤ) (m : Fin n → ℕ) (p : ℤ × ℤ),
      Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (p.1, p.2 - ∑ i, t i),
    (∀ t m i j, ∀ hj : j ≤ m i, ∀ p x, IsImageUnder (IsPairBirth T m i j) (η t m p x)
      (η t (addPair m i) p ((Φ.toFunctor.map (cupAt t m i j hj) p).hom x))) ∧
    (∀ t m i j, ∀ hj : j ≤ m i, ∀ p x, IsImageUnder (IsPairDeath T m i j)
      (η t (addPair m i) p x) (η t m p ((Φ.toFunctor.map (capAt t m i j hj) p).hom x))) ∧
    ∀ t m a p x, let y := η (t - Pi.single a.1 2) m p ((Φ.toFunctor.map (dotAt t m a) p).hom x)
      IsImageUnder (IsHandledCylinder T m a) (η t m p x) (y + y)

/-- **The Khovanov homology of a coloured framed oriented link** of the 3-sphere, with the colour
`X i` on the `i`-th component, is the bigraded space `H`: for a tubed link of space isotopic to
`L` and framed like it, the cabling functor of `gl₂` Khovanov–Rozansky homology, extended to
colours, has the value `H` at `X`, bidegree by bidegree.  That homology is a functor on link
cobordisms, so each generator acts on the cables by the map of any surface that represents it; this
fixes the cabling functor, and with it `H`, up to isomorphism.  With the Kirby colour on every
component it is the Kirby-coloured Khovanov homology `Kh(L^ω)`.

Convention: degrees of framed cables, as for `IsKhovanovCablingFunctor`; a relation, `H` being unique up to isomorphism, whatever tube, functor and extension give it; `A` is the foam fix of functoriality that p.67 prefers; `S³ = ℝ³ ∪ {∞}` stereographically; generators act by all surfaces that represent them. 

Every framed link has such an `H` in every colour (`FoamCat.KirbyColour.exists_isColouredKhR`), and
any two are isomorphic, whichever fix `A` of Khovanov homology each is taken from
(`FoamCat.KirbyColour.nonempty_iso_of_isColouredKhR`).  So `H` is the value at `X` of every cabling
functor, extended to colours, along any tube that presents `L` with its framing
(`FoamCat.KirbyColour.isColouredKhR_iff_forall_nonempty_iso`).  With powers of the core as colours
`H` is the homology of the framed cable (`FoamCat.KirbyColour.isColouredKhR_powers_iff`).

See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.5 -/
def IsColouredKhR (A : Lasagna.Theory.{0} k 2)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (X : Fin n → AnnularColour k) (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) : Prop :=
  ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K),
    K.toSphere.IsotopicB L.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i) ∧
    ∃ (Φ : MultilinearFunctor k n)
      (Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)),
      IsKhovanovCablingFunctor A T Φ ∧ ActsByCobordisms A T Φ ∧
        IsColourExtension Φ.toFunctor Ψ ∧ ∀ p, Nonempty (H p ≅ Ψ.obj X p)

/-- **The shift from oriented to renormalized degrees** for the cables of class `x` of a framed
link, `x i` being the number of parallels along the `i`-th component less the number against it:
`(w/2, -w/2)`, where `w = xᵀ M x` is the framing number of such a cable
(`KhovanovStudies.KirbyShift.orientationShift_eq_framingNumber`), `M` being the framed linking matrix.
Isotopic framed links have the same shifts for corresponding classes
(`KhovanovStudies.KirbyShift.exists_orientationShift_eq`).  Unless `x` is given it is `1`, the link
with its own orientation, and the shift is half its framing number `w(L)`.  The homology in the
degrees so shifted, which may be half-integers, is independent of the orientations.  This is proved
for every framed link and its alternating cables:
`FoamCat.KirbyColour.nonempty_iso_of_orientationShift`.

See more: ren-willis-khovanov-homology-exotic p.45
See more: ren-willis-khovanov-homology-exotic p.16
See more: ren-willis-khovanov-homology-exotic p.19
See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.71
Convention: the shift alone in p.45's renormalized homology: `(h, q)` of a framed oriented link of framing number `w` becomes `(h + w/2, q - w/2)`, half-integers in `ℚ × ℚ`; here `w = xᵀ M x`, the framing number of a cable of class `x` and its square on p.19; `x = 1`, the link, unless given: p.45's shift. -/
def orientationShift
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x : Fin n → ℤ := 1) : ℚ × ℚ :=
  let w : ℤ := x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x)
  (w / 2, -(w / 2))

/-- The parities `a` of the numbers of parallels of a satellite in which the components in `L₁`
keep one strand: odd on `L₁`, free elsewhere. -/
def IsSublinkParity (L₁ : Finset (Fin n)) (a : Fin n → Fin 2) : Prop :=
  ∀ l ∈ L₁, a l = 1

/-- The labels of the summand of parity `a` of a satellite: on the sublink `L₁` the generator,
which is one strand, and on each other component the part of the Kirby colour with its parity. -/
def sublinkLabels (k : Type) [Field k] [CharZero k] (L₁ : Finset (Fin n)) (a : Fin n → Fin 2) :
    Fin n → AnnularColour k :=
  L₁.piecewise (fun _ => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1))
    fun l => kirbyColourPart k (a l).val

/-- `H` is the sum of the spaces `G a` over the parities `a` of the numbers of parallels, odd on
`L₁`, each in renormalized degrees: half the framing number of the cables of class `a` is added to
`h` and taken from `q`. -/
def IsRenormalizedSum
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k))
    (H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)) (L₁ : Finset (Fin n)) : Prop :=
  ∀ P : ℚ × ℚ, Nonempty (H P ≃ₗ[k]
    ((i : {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity L₁ i.1 ∧
      Prod.map Int.cast Int.cast i.2 + orientationShift L (fun l => ((i.1 l).val : ℤ)) = P}) →
        G i.1.1 i.1.2))

/-- **The Kirby-coloured Khovanov homology `Kh(L₁ ∪ L₂^ω)`** of a framed oriented link of the
3-sphere, split into the components in `L₁`, which carry one strand, and the others, which carry
the Kirby colour `ω`, is the bigraded space `H`: the value `Kh_L(c, …, c, ω, …, ω)` at these colours
of the cabling functor of the link.  Without a sublink `L₁` it is `Kh(L^ω)`.  Khovanov homology is
that of `A`, which `IsColouredKhR` demands to be functorial `gl₂` foam homology.  Every tube that
presents the link and every cabling functor along it give the same `H`
(`FoamCat.KirbyColour.isKirbySatelliteKhR_iff_forall_nonempty_iso`).  `H` is the colimit of the
homologies of the cables (`FoamCat.KirbyColour.isKirbySatelliteKhR_iff_colimit`).

Convention: degrees of framed cables (`IsColouredKhR`), as on hrw p.5; a relation, `H` being unique up to isomorphism; `L₁` is empty unless given, its components may stand anywhere; each parity summand moves on reversing or sliding (p.68, p.71): p.6's invariance needs Ren–Willis p.45's `IsRenormalizedKirbyKhR`. In full: degrees of framed cables (`IsColouredKhR`), as in hrw p.5, in which each parity summand moves on reversing or sliding (p.68, p.71); p.6's invariance needs Ren–Willis p.45's renormalization, which is `IsRenormalizedKirbyKhR`; a relation, `H` being unique up to isomorphism; `L₁`, whose components may stand anywhere among the others, is empty unless given, for the handlebody alone.

See more: ren-willis-khovanov-homology-exotic p.45
See more: hrw-kirby-color-khovanov p.5
See more: hrw-kirby-color-khovanov p.71
See more: ren-willis-khovanov-homology-exotic p.16
See more: hrw-kirby-color-khovanov p.68 -/
def IsKirbySatelliteKhR (A : Lasagna.Theory.{0} k 2)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) (L₁ : Finset (Fin n) := ∅) : Prop :=
  IsColouredKhR A L (fun i =>
    if i ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k) H

/-- **The renormalized homology `KhR₂(L₁ ∪ L₂(ω))`** of the satellite of a framed link with one
strand on the components in `L₁` and the Kirby colour `ω = ω₀ ⊕ ω₁` on the others, graded by pairs
of half-integers: the sum over the parities `a` of the numbers of parallels, odd on `L₁`, of the
homology of `L` coloured by one strand on `L₁` and the halves `ω_(a l)` elsewhere, moved by half
the framing number of these cables.  If `L₁` is everything, it is that of the link itself.  It does
not depend on the orientation of the link (`FoamCat.KirbyColour.nonempty_equiv_of_isotopicB`).  `H`
is unique up to isomorphism (`FoamCat.KirbyColour.nonempty_equiv_of_isRenormalizedKirbyKhR`).

Convention: a difference from the sources, as we read them: p.45 renormalizes links only, `(h, q)` becoming `(h + w/2, q - w/2)` for the framing number `w`; moving each parity summand of the satellite by its cables' `w/2` is the library's own, since p.6's invariance, as we formalise it, fails in oriented degrees (unknot of framing 1: the odd summand moves by `(1/2, -1/2)`). `A` is `KhR₂`, as `IsColouredKhR` asks; half-integers in `ℚ`, zero elsewhere; a relation, `H` unique up to isomorphism; `L₁ = ∅` unless given. In full: p.45's renormalized homology: framed `KhR₂`, its `q` already lowered by the writhe `w` (p.15), and `(h, q)` becomes `(h + w/2, q - w/2)`; for the cables in the satellite, which hrw p.6 does not say; half-integers in `ℚ`, zero elsewhere; a relation, `H` unique up to isomorphism; `L₁` is empty unless given.

See more: ren-willis-khovanov-homology-exotic p.45
See more: hrw-kirby-color-khovanov p.6
See more: ren-willis-khovanov-homology-exotic p.19 -/
def IsRenormalizedKirbyKhR (A : Lasagna.Theory.{0} k 2)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)) (L₁ : Finset (Fin n) := ∅) : Prop :=
  ∃ G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
    (∀ a, IsColouredKhR A L (sublinkLabels k L₁ a) (G a)) ∧ IsRenormalizedSum L G H L₁

end FoamCat.KirbyColour

end
