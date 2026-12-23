/-
The HOMFLY skein algebras of oriented tangles, after Aiston and Morton, Idempotents of Hecke
algebras of type A, section 2.
-/
import Canon.Hecke.Algebra
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.Semisimple.HandlePower
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The HOMFLY skein algebras of oriented tangles

The oriented tangles that lead from a row of `n` points below to a row of `n` points above form a
monoid: the product puts one tangle above the other.  The arcs may be knotted and there may be
closed curves.  The linear combinations of these tangles with coefficients in a commutative ring,
modulo the framed HOMFLY relations, form the skein algebra.  Straight strands added on the right
give a tower of these algebras.

## Main definitions

* `MixedLemmas.Homfly.SkeinRelation`: the framed HOMFLY relations.
* `MixedLemmas.Homfly.TangleAlgebra R x v z n`: the skein algebra of oriented `n`-tangles.
* `MixedLemmas.Homfly.TangleAlgebra.ofTangle`, `MixedLemmas.Homfly.TangleAlgebra.ofBraid`: the classes
  of tangles and of braids.
* `MixedLemmas.Homfly.TangleAlgebra.incl`: the algebra map that adds straight strands.
* `MixedLemmas.Homfly.IsStandardIso`: an isomorphism onto the Hecke algebra is the standard one.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace MixedLemmas.Homfly

/-- The upward point. -/
abbrev up : FT := FT.of [false]

/-- The row of `n` upward points. -/
abbrev upRow (n : ℕ) : FT := BraidRep.tensorPow up n

variable {R : Type w} [CommRing R]

/-- The oriented `n`-tangle that shows `c` in a box, as a linear combination with one term.  The
strands `p` pass the box on the left and the strands `q` on the right; the part of the tangle below
them is `f`, the part above them is `g`. -/
def placed {n : ℕ} {p q X Y : FT} (f : upRow n ⟶ p ⊗ X ⊗ q) (c : X ⟶ Y)
    (g : p ⊗ Y ⊗ q ⟶ upRow n) : MonoidAlgebra R (End (upRow n)) :=
  MonoidAlgebra.of R (End (upRow n)) (f ≫ p ◁ c ▷ q ≫ g)

/-- The framed HOMFLY relations between linear combinations of oriented `n`-tangles that differ in
one box.  There they show

* a positive crossing, a negative crossing and their oriented smoothing, with
  `x⁻¹ L₊ - x L₋ = z L₀`;
* a positive kink and a straight strand, the first being `x v⁻¹` times the second;
* a trivial circle and nothing, with `z (D ⊔ O) = (v⁻¹ - v) D`.

By `MixedLemmas.Homfly.forall_skeinRelation_iff` they amount to the relations of the source between
oriented diagrams in the rectangle, up to the second and the third Reidemeister move.

Convention: strands run upwards, where the source has them run downwards; a kink is a full positive turn of the ribbon; the relation of the circle is cleared of the denominator `z` and holds beside every tangle, the empty one included.

See more: aiston-morton-idempotents-hecke p.4
See more: aiston-morton-idempotents-hecke p.3 -/
inductive SkeinRelation (x v : Rˣ) (z : R) (n : ℕ) :
    MonoidAlgebra R (End (upRow n)) → MonoidAlgebra R (End (upRow n)) → Prop
  | crossing {p q : FT} (f : upRow n ⟶ p ⊗ (up ⊗ up) ⊗ q) (g : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow n) :
      SkeinRelation x v z n
        ((↑x⁻¹ : R) • placed f (β_ up up).hom g - (x : R) • placed f (β_ up up).inv g)
        (z • placed f (𝟙 (up ⊗ up)) g)
  | kink {p q : FT} (f : upRow n ⟶ p ⊗ up ⊗ q) (g : p ⊗ up ⊗ q ⟶ upRow n) :
      SkeinRelation x v z n (placed f (FT.twist.hom.app up) g)
        (((x : R) * (↑v⁻¹ : R)) • placed f (𝟙 up) g)
  | circle {p q : FT} (f : upRow n ⟶ p ⊗ FT.of [] ⊗ q) (g : p ⊗ FT.of [] ⊗ q ⟶ upRow n) :
      SkeinRelation x v z n (z • placed f Homfly.circle g)
        (((↑v⁻¹ : R) - v) • placed f (𝟙 (FT.of [])) g)

variable (R) in
/-- The HOMFLY skein algebra of oriented `n`-tangles over the commutative ring `R`, with the
parameters `x`, `v` and `z`.  By `MixedLemmas.Homfly.exists_diagramClass` it is the skein of oriented
diagrams in the rectangle, up to the second and the third Reidemeister move, modulo the relations of
the source.  Its elements are the linear combinations, with coefficients in `R`, of isotopy classes
of framed oriented tangles in which `n` arcs lead from a row of `n` points below to a row of `n`
points above and any number of closed curves may occur, modulo the local relations
`MixedLemmas.Homfly.SkeinRelation`:

* `x⁻¹ L₊ - x L₋ = z L₀` for a positive crossing, a negative crossing and the oriented smoothing,
* a positive kink is `x v⁻¹` times the straight strand,
* `z` times a trivial circle is `v⁻¹ - v` times the rest, also when the rest is empty.

The product `a * b` is the tangle `a` put above `b`.  For `v = x` and an invertible `z` framings
have no influence: with `t = x⁻¹` this is the algebra of unframed oriented tangles modulo
`t L₊ - t⁻¹ L₋ = z L₀`.  The source has the ring `Λ` of `Homfly.IsCoefficientRing`, in which a
trivial circle has the value `(v⁻¹ - v) / z`.

Convention: all arcs run upwards, in the source downwards; reversing all strands changes no relation. Framed tangles up to isotopy stand for diagrams up to the second and third Reidemeister moves; the ring is any commutative ring and `z` any element, where the source has `Λ` and an invertible `z`.

For unframed tangles a trivial circle has the value `(t - t⁻¹) / z`:
`MixedLemmas.Homfly.exists_unframedDiagramClass`.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4 -/
def TangleAlgebra (x v : Rˣ) (z : R) (n : ℕ) : Type w :=
  RingQuot (SkeinRelation x v z n)
deriving Ring, Algebra R

namespace TangleAlgebra

variable (x v : Rˣ) (z : R)

/-- The class of an oriented `n`-tangle in the skein algebra, as a homomorphism of monoids. -/
def ofTangle {n : ℕ} : End (upRow n) →* TangleAlgebra R x v z n :=
  (RingQuot.mkAlgHom R _).toMonoidHom.comp (MonoidAlgebra.of R (End (upRow n)))

/-- The class of a braid in the skein algebra of tangles, as a homomorphism of monoids from the
braid group: the Artin generator `σ i` goes to the positive crossing of the strands `i` and
`i + 1`. -/
def ofBraid {n : ℕ} : Braid.BraidGroup n →* TangleAlgebra R x v z n :=
  (ofTangle x v z).comp ((Aut.toEnd (upRow n)).comp (BraidRep.rep up n))

/-- An oriented `n`-tangle with one straight strand on its right. -/
def strandBeside (n : ℕ) : End (upRow n) →* End (upRow (n + 1)) :=
  (Semisimple.tensorPowSuccIso up n).symm.conj.toMonoidHom.comp ((tensorRight up).mapEnd (upRow n))

variable {x v z} in
/-- Related combinations of tangles stay related when each of their tangles gets a straight strand
on its right. -/
theorem skeinRelation_strandBeside {n : ℕ} {a b : MonoidAlgebra R (End (upRow n))}
    (h : SkeinRelation x v z n a b) :
    SkeinRelation x v z (n + 1) (MonoidAlgebra.mapDomainAlgHom R R (strandBeside n) a)
      (MonoidAlgebra.mapDomainAlgHom R R (strandBeside n) b) := by
  let e := Semisimple.tensorPowSuccIso up n
  have key {p q X Y : FT} (f : upRow n ⟶ p ⊗ X ⊗ q) (c : X ⟶ Y) (g : p ⊗ Y ⊗ q ⟶ upRow n) :
      MonoidAlgebra.mapDomainAlgHom R R (strandBeside n) (placed f c g) =
        placed (e.hom ≫ f ▷ up ≫ (α_ p (X ⊗ q) up).hom ≫ p ◁ (α_ X q up).hom) c
          (p ◁ (α_ Y q up).inv ≫ (α_ p (Y ⊗ q) up).inv ≫ g ▷ up ≫ e.inv) := by
    refine (MonoidAlgebra.mapDomain_single ..).trans (congrArg (MonoidAlgebra.of R _) ?_)
    change e.hom ≫ (f ≫ p ◁ c ▷ q ≫ g) ▷ up ≫ e.inv = _
    simp
  rcases h with ⟨f, g⟩ | ⟨f, g⟩ | ⟨f, g⟩ <;> simp only [map_sub, map_smul, key]
  · exact .crossing _ _
  · exact .kink _ _
  · exact .circle _ _

/-- The algebra map that places one straight strand on the right of every tangle. -/
def addStrand (n : ℕ) : TangleAlgebra R x v z n →ₐ[R] TangleAlgebra R x v z (n + 1) :=
  RingQuot.liftAlgHom R ⟨(RingQuot.mkAlgHom R _).comp
    (MonoidAlgebra.mapDomainAlgHom R R (strandBeside n)),
      fun _ _ h => RingQuot.mkAlgHom_rel R (skeinRelation_strandBeside h)⟩

/-- The map from the skein algebra of `m`-tangles to the skein algebra of `n`-tangles, `n ≥ m`,
that places `n - m` straight strands on the right of every tangle, one after the other. Over a field
it is the map that adds straight strands to braids, read in the skein algebras of braids
(`MixedLemmas.tangleAlgebraEquiv_incl`). For invertible `z` it is injective, an inclusion as in the
source (`MixedLemmas.injective_tangleAlgebra_incl`). It sends each braid generator to the braid
generator with the same index (`MixedLemmas.incl_ofBraid_σ`).

Convention: the new strands come after the last strand, so every braid generator keeps its index; the source writes this map as an inclusion.

See more: andersen-ueno-rt-from-cft p.15 -/
def incl {m n : ℕ} (h : m ≤ n) : TangleAlgebra R x v z m →ₐ[R] TangleAlgebra R x v z n :=
  Nat.leRecOn h (fun {k} f => (addStrand x v z k).comp f) (AlgHom.id R (TangleAlgebra R x v z m))

/-- Adding no strand is the identity. -/
theorem incl_self (n : ℕ) : incl x v z (le_refl n) = AlgHom.id R (TangleAlgebra R x v z n) :=
  Nat.leRecOn_self _

/-- One more strand is added after the others. -/
theorem incl_succ {m n : ℕ} (h : m ≤ n) :
    incl x v z (Nat.le_succ_of_le h) = (addStrand x v z n).comp (incl x v z h) :=
  Nat.leRecOn_succ h _

instance instDirectedSystem :
    DirectedSystem (TangleAlgebra R x v z) (fun _ _ h => ⇑(incl x v z h)) where
  map_self n y := by rw [incl_self]; rfl
  map_map k j i hij hjk y := by
    induction hjk with
    | refl => rw [incl_self]; rfl
    | step h ih =>
      rw [incl_succ x v z h, incl_succ x v z (hij.trans h), AlgHom.comp_apply, ih]
      rfl

end TangleAlgebra

/-- `IsStandardIso s φ` says that the algebra isomorphism `φ` from the skein algebra of oriented
`n`-tangles with parameters `x`, `v`, `z` onto the Hecke algebra on `n` strands with quadratic
relation `g ^ 2 = (q - 1) g + q` is the standard one for the square root `s` of `q`: the element `s`
is invertible, the parameters satisfy `z = s - s⁻¹` and `q = s ^ 2`, and `φ` sends the positive
crossing `σ i` of the strands `i` and `i + 1` to `x s⁻¹ g_i`, where `g_i = T i`. Over every ring in
which `z = s - s⁻¹` is invertible, there is exactly one standard isomorphism:
`Published3.Links.Homfly.existsUnique_isStandardIso`. Over a field it goes through the skein
category: `Published3.Links.Homfly.isStandardIso_iff`.

See more: aiston-morton-idempotents-hecke p.5 -/
def IsStandardIso {x v : Rˣ} {z q : R} {n : ℕ} (s : R)
    (φ : TangleAlgebra R x v z n ≃ₐ[R] HeckeAlgebraB R (q - 1) q n) : Prop :=
  ∃ u : Rˣ, (u : R) = s ∧ z = s - ↑u⁻¹ ∧ q = s ^ 2 ∧ ∀ i : Fin (n - 1),
    φ (TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)) =
      ((x : R) * ↑u⁻¹) • HeckeAlgebraB.T (q - 1) q i

end MixedLemmas.Homfly

end
