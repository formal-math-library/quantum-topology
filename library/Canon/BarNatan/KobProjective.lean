/-
The categories `Kob/±h(k)` of formal complexes of smoothings with degree shifts, with the chain
maps taken up to homotopy and up to sign, and the degrees of their homogeneous morphisms.
-/
import Canon.BarNatan.CobordismDegree
import Canon.BarNatan.Projectivization
import Canon.Lemmas.BarNatan.BracketHom
import Mathlib.CategoryTheory.InducedCategory

/-!
# The graded categories `Kob/±h(k)`

The category `Cob³/l(B_k)` is graded by the degree of the cobordisms, and its objects may be
given formal degree shifts: `O{m}` is the smoothing `O` with the integer `m`.  The shifts do not
change the morphisms, which from `O₁{m₁}` to `O₂{m₂}` are the morphisms from `O₁` to `O₂` of
`Cob³/l`; they change the degrees: a cobordism `C` is of degree `deg C + m₂ - m₁` as a morphism
from `O₁{m₁}` to `O₂{m₂}`.  The formal complexes over the formal direct sums of such shifted
smoothings, with the chain maps up to homotopy, make up `Kob/h`, and its projectivization, in
which every morphism is identified with its negative, is `Kob/±h`: `BarNatan.KobPH k`.  The
morphisms of `Kob/±h` that are classes of homogeneous chain maps between complexes with
differentials of degree `0` have a degree:
`BarNatan.KobPH.IsHomogeneous`.

The Khovanov complex of a tangle diagram is built over `BarNatan.ShiftedSmoothing k`, the
category with the same objects `O{m}` and with the morphisms of degree `0` only; here all the
morphisms are kept, as the cans of `Kob/±h` are of all degrees.

## Main definitions

* `BarNatan.GradedSmoothing k`: the smoothings with a degree shift `O{m}`
  (`BarNatan.GradedSmoothing.mk O m`) and all the morphisms of `Cob³/l` between them, a
  preadditive category; `BarNatan.GradedSmoothing.homMk C m m'` is the class of the cobordism
  `C` as a morphism from `O{m}` to `O'{m'}`.
* `BarNatan.GradedSmoothing.homogeneous`: the morphisms from `O₁{m₁}` to `O₂{m₂}` that are
  homogeneous of a given degree.
* `BarNatan.KobPH k`: the category `Kob/±h(k)`; `BarNatan.KobPH.ofKom k` sends a chain map to
  its class up to homotopy and sign.
* `BarNatan.KobPH.HasDegreeZeroDifferential`: the differentials of a formal complex have degree
  `0`, as they must for the chain maps to and from it to be graded.
* `BarNatan.KobPH.IsHomogeneous`: a morphism of `Kob/±h(k)` is homogeneous of degree `d`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

noncomputable section

/-- The smoothings with `k` boundary points together with a formal degree shift, the pair
`(O, m)` standing for `O{m}`, with all the morphisms of `Cob³/l` between them: a morphism from
`O₁{m₁}` to `O₂{m₂}` is a morphism from `O₁` to `O₂` of `Cob³/l`, whatever the shifts. -/
def GradedSmoothing (k : ℕ) : Type 1 :=
  InducedCategory (Cob3l k) fun X : Smoothing k × ℤ => Cob3l.of X.1
deriving Category, Preadditive

end

namespace GradedSmoothing

/-- The shifted smoothing `O{m}`. -/
def mk (O : Smoothing k) (m : ℤ) : GradedSmoothing k :=
  (O, m)

/-- The smoothing `O` of the shifted smoothing `O{m}`. -/
def smoothing (X : GradedSmoothing k) : Smoothing k :=
  X.1

/-- The shift `m` of the shifted smoothing `O{m}`. -/
def shift (X : GradedSmoothing k) : ℤ :=
  X.2

/-- The class of a cobordism from `O` to `O'` modulo the local relations, as a morphism from
`O{m}` to `O'{m'}`. -/
noncomputable def homMk {O O' : Smoothing k} (C : Cobordism O O') (m m' : ℤ) :
    mk O m ⟶ mk O' m' :=
  InducedCategory.homMk (Cob3l.homMk C)

/-- The morphisms from `O₁{m₁}` to `O₂{m₂}` that are homogeneous of degree `d`: the integral
combinations of the classes of the cobordisms `C` from `O₁` to `O₂` with
`deg C + m₂ - m₁ = d`. -/
noncomputable def homogeneous (X Y : GradedSmoothing k) (d : ℤ) : AddSubgroup (X ⟶ Y) :=
  AddSubgroup.closure {f | ∃ C : Cobordism X.smoothing Y.smoothing,
    C.deg + Y.shift - X.shift = d ∧ f = homMk C X.shift Y.shift}

end GradedSmoothing

/-- The category `Kob/±h(k)`, the projectivization of `Kob/h(k)`, for a set `B_k` of `k` points
on the boundary circle.  An object is an object of `Kob/h(k)`, a formal complex: a complex of
finite length whose terms are formal direct sums of smoothings with boundary `B_k` and a degree
shift, `O{m}`, and whose differentials are matrices of formal `ℤ`-linear combinations of
cobordisms, taken modulo the local relations `S`, `T` and `4Tu`.  A morphism, a can with such
complexes as its top and its bottom, is a morphism of `Kob/h(k)`, a chain map up to chain
homotopy, taken up to sign: every morphism `f` of `Kob/h(k)` is identified with `-f`.  The
morphisms between two objects form a set, without addition.

Convention: the category of the cans with `k` vertical lines, for one `k`: the can compositions along planar arc diagrams, which make these categories a canopoly, are not part of it; shifts enter only the degree of a can, `BarNatan.KobPH.IsHomogeneous`; the cobordisms are the un-embedded ones of Section 11.3.

See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.32 -/
noncomputable def KobPH (k : ℕ) : Cat.{0, 1} :=
  Cat.of (Projectivization (KomH (Mat_ (GradedSmoothing k))))

/-- The functor from the formal complexes of shifted smoothings and their chain maps to
`Kob/±h(k)`: it is the identity on the complexes and sends a chain map to its class up to
homotopy and up to sign. -/
noncomputable def KobPH.ofKom (k : ℕ) : Kom (Mat_ (GradedSmoothing k)) ⥤ KobPH k :=
  KomH.quotient _ ⋙ Projectivization.functor _

/-- A formal complex has differentials of degree `0` when every entry of each of its differentials
is homogeneous of degree `0` for the shifts of the two summands that it joins. -/
def KobPH.HasDegreeZeroDifferential (K : Kom (Mat_ (GradedSmoothing k))) : Prop :=
  ∀ (r : ℤ) (a : (K.obj.X r).ι) (b : (K.obj.X (r + 1)).ι),
    K.obj.d r (r + 1) a b ∈
      GradedSmoothing.homogeneous ((K.obj.X r).X a) ((K.obj.X (r + 1)).X b) 0

/-- The morphism `φ` of `Kob/±h(k)` between two formal complexes, a can, is homogeneous of
degree `d`: the differentials of both complexes have degree `0`, and `φ` is the class `{f, -f}`
of a chain map `f`, taken up to homotopy, that is homogeneous of degree `d`.  A chain map is
homogeneous of degree `d` when every entry of each of its matrices is: the entry from a summand
`O₁{m₁}` to a summand `O₂{m₂}` is a combination of cobordisms `C` with `deg C + m₂ - m₁ = d`.
A chain map and its negative are homogeneous of the same degrees, so that the degree does not
depend on the sign.

Convention: the degree is a relation between cans and integers. Chain maps up to homotopy are graded only between complexes with degree-zero differentials, so a can with another top or bottom has no degree; with such a top and bottom the zero can is homogeneous of every degree, any other of at most one.

See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.26 -/
def KobPH.IsHomogeneous {K L : Kom (Mat_ (GradedSmoothing k))}
    (φ : (KobPH.ofKom k).obj K ⟶ (KobPH.ofKom k).obj L) (d : ℤ) : Prop :=
  (KobPH.HasDegreeZeroDifferential K ∧ KobPH.HasDegreeZeroDifferential L) ∧
    ∃ f : K ⟶ L, (∀ (r : ℤ) (a : (K.obj.X r).ι) (b : (L.obj.X r).ι),
      f.hom.f r a b ∈ GradedSmoothing.homogeneous ((K.obj.X r).X a) ((L.obj.X r).X b) d) ∧
      (KobPH.ofKom k).map f = φ

end BarNatan
