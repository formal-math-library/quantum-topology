import Canon.Algebra.Superalgebra.CentralSimple
import Canon.AltlandZirnbauer.SymmetryClass
import Canon.AlgebraicTopology.KTheory.Reduced
import Canon.KTheory.CliffordTwisting
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Twisted equivariant K-theory after Freed and Moore

Twistings of an action groupoid by antiunitary and parity signs, an extension and a scalar action
of a normal part, twisted bundles, graded ones among them with an action of a bundle of graded
algebras, and their K-group in Karoubi's presentation by pairs of gradations.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory

/-- The data of a twisting: a group acting on a space, homomorphisms `φ` (antilinearity) and `c`
(parity) to the signs, a `φ`-twisted extension by the circle, and a normal subgroup that acts
trivially on the space, with a lift to the extension whose action on the fibre over `x` is
prescribed to be multiplication by a phase `scalar n x`.  The group is discrete, so that compact
groups of positive dimension are left out, and over a compact Hausdorff space the K-groups of such
data are those of the source, defined by Fredholm operators, if the subgroup has finite index, as
the translations of a crystal have (`FurtherNotions.FredholmK.existsUnique_addEquiv`).  The twisted
bundles and the K-group are those of a twisting of the quotient groupoid in the sense of Freed and
Moore (`KTheory.exists_karoubiK_addEquiv_groupoidTwist`).

See more: Freed–Moore, Twisted equivariant matter, Section 10
Convention: the twistings τ + ν of that section, special cases of Definition 7.1: one extension of the group for all points, no further cocycle depending on the point; the subgroup acting trivially contributes the phases of its lifts, which are not descended to the quotient groupoid.
-/
structure EquivariantTwist where
  /-- The space. -/
  space : Type
  /-- Its topology. -/
  [topology : TopologicalSpace space]
  /-- The group. -/
  sym : Type
  /-- Its group structure. -/
  [group : Group sym]
  /-- The sign `φ`: `-1` on the elements that act antilinearly. -/
  antilinearSign : sym →* ℤˣ
  /-- The sign `c`: `-1` on the elements that act oddly. -/
  paritySign : sym →* ℤˣ
  /-- The extension. -/
  extension : TwistedExtension antilinearSign
  /-- The action on the space. -/
  act : sym → C(space, space)
  /-- The unit acts as the identity. -/
  act_one : ∀ x, act 1 x = x
  /-- The action is multiplicative. -/
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  /-- The subgroup whose lifts act by prescribed phases. -/
  kernel : Subgroup sym
  /-- It acts trivially on the space. -/
  act_kernel : ∀ n ∈ kernel, ∀ x, act n x = x
  /-- Its lift to the extension. -/
  lift : kernel →* extension.carrier
  /-- The lift is a section. -/
  rightHom_lift : ∀ n, extension.ext.rightHom (lift n) = n
  /-- The phases. -/
  scalar : kernel → C(space, Circle)
  /-- The phases are multiplicative. -/
  scalar_mul : ∀ m n x, scalar (m * n) x = scalar m x * scalar n x
  /-- The subgroup is normal. -/
  normal : kernel.Normal
  /-- `φ` is trivial on it. -/
  antilinearSign_kernel : ∀ n ∈ kernel, antilinearSign n = 1
  /-- `c` is trivial on it. -/
  paritySign_kernel : ∀ n ∈ kernel, paritySign n = 1
  /-- Conjugation respects the lift. -/
  conj_lift : ∀ (e : extension.carrier) (n : kernel),
    e * lift n * e⁻¹ = lift ⟨extension.ext.rightHom e * n * (extension.ext.rightHom e)⁻¹,
      normal.conj_mem n n.2 (extension.ext.rightHom e)⟩
  /-- The phases are compatible with the action: conjugated by `g` and moved by `g`, a phase is
  acted on by `φ g`. -/
  scalar_conj : ∀ (g : sym) (n : kernel) (x : space),
    scalar ⟨g * n * g⁻¹, normal.conj_mem n n.2 g⟩ (act g x) =
      signAct (antilinearSign g) (scalar n x)

instance (τ : EquivariantTwist) : TopologicalSpace τ.space := τ.topology

instance (τ : EquivariantTwist) : Group τ.sym := τ.group

/-- A sign acting on a complex number: the identity for `1`, conjugation for `-1`. -/
def signConj (s : ℤˣ) : ℂ →+* ℂ := if s = 1 then RingHom.id ℂ else starRingEnd ℂ

/-- A `(φ, τ, c)`-twisted bundle without grading: a complex vector bundle of finite rank with a
lift of the action to the extended group, an element over `g` being linear if `φ g = 1` and
conjugate-linear if `φ g = -1`, the circle acting by scalars and the distinguished lifts by their
phases. These are the twisted bundles of Freed and Moore on the quotient groupoid, where each arrow
has a line (`KTheory.TwistedBundle.exists_equiv_groupoidTwist`). The map from the fibre over `x` to
the fibre over `g x` is indexed by the equality `y = g x` that names the target.

See more: Freed–Moore, Twisted equivariant matter, Definition 7.23
-/
structure TwistedBundle (τ : EquivariantTwist) where
  /-- The underlying bundle. -/
  bundle : ComplexVectorBundle τ.space
  /-- The action of an element of the extended group, linear if `φ` of its image is `1` and
  conjugate-linear if it is `-1`. -/
  op : ∀ (e : τ.extension.carrier) {x y : τ.space},
    y = τ.act (τ.extension.ext.rightHom e) x →
      (bundle.E x →ₛₗ[signConj (τ.antilinearSign (τ.extension.ext.rightHom e))] bundle.E y)
  /-- The action is multiplicative. -/
  op_mul : ∀ (e e' : τ.extension.carrier) {x y z : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e') x)
    (h' : z = τ.act (τ.extension.ext.rightHom e) y)
    (h'' : z = τ.act (τ.extension.ext.rightHom (e * e')) x) (v : bundle.E x),
    op (e * e') h'' v = op e h' (op e' h v)
  /-- The circle acts by scalars. -/
  op_inl : ∀ (z : Circle) {x : τ.space}
    (h : x = τ.act (τ.extension.ext.rightHom (τ.extension.ext.inl z)) x) (v : bundle.E x),
    op (τ.extension.ext.inl z) h v = (z : ℂ) • v
  /-- The distinguished lifts act by their phases. -/
  op_lift : ∀ (n : τ.kernel) {x : τ.space}
    (h : x = τ.act (τ.extension.ext.rightHom (τ.lift n)) x) (v : bundle.E x),
    op (τ.lift n) h v = (τ.scalar n x : ℂ) • v
  /-- Each element acts continuously on the total space. -/
  continuous_op : ∀ e : τ.extension.carrier, Continuous fun p : TotalSpace ℂ bundle.E =>
    (⟨τ.act (τ.extension.ext.rightHom e) p.proj, op e rfl p.snd⟩ : TotalSpace ℂ bundle.E)

namespace TwistedBundle

variable {τ : EquivariantTwist}

/-- A gradation: a continuous fibrewise linear involution that each element over `g` preserves or
negates according to `c g`. These are the gradations of the twisted bundles on the quotient groupoid
(`KTheory.TwistedBundle.exists_equiv_groupoidTwist`). A gradation is the same as a splitting of the
bundle into an even and an odd vector bundle, which the elements with `c = 1` preserve and those
with `c = -1` exchange (`KTheory.TwistedBundle.exists_gradation_iff`).

See more: Gomi, Freed–Moore K-theory, Section 4
-/
structure Gradation (E : TwistedBundle τ) where
  /-- The involution on each fibre. -/
  toFun : ∀ x, E.bundle.E x →ₗ[ℂ] E.bundle.E x
  /-- It is an involution. -/
  toFun_toFun : ∀ x v, toFun x (toFun x v) = v
  /-- It is continuous. -/
  continuous_toFun : Continuous fun p : TotalSpace ℂ E.bundle.E =>
    (⟨p.proj, toFun p.proj p.snd⟩ : TotalSpace ℂ E.bundle.E)
  /-- It has the parity `c` with respect to the action. -/
  op_toFun : ∀ (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x),
    E.op e h (toFun x v) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • toFun y (E.op e h v)

/-- Multiplication by a number is continuous on the total space. -/
theorem continuous_const_smul (E : TwistedBundle τ) (a : ℂ) :
    Continuous fun p : TotalSpace ℂ E.bundle.E =>
      (⟨p.proj, a • p.snd⟩ : TotalSpace ℂ E.bundle.E) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, h₁, -, c, c'⟩ := E.bundle.locallyTrivial p.proj
  refine ContinuousOn.continuousAt ?_ ((hU.preimage E.bundle.continuous_proj).mem_nhds hx)
  refine (c'.comp (c.fst.prodMk (c.snd.const_smul a)) fun q hq =>
    ⟨hq, Set.mem_univ _⟩).congr fun q hq => ?_
  simp [map_smul, h₁ _ hq]

/-- The opposite gradation, which exchanges the even and the odd vectors. -/
instance {E : TwistedBundle τ} : Neg E.Gradation where
  neg η :=
    { toFun := fun x => -η.toFun x
      toFun_toFun := fun x v => by simp [η.toFun_toFun]
      continuous_toFun := ((E.continuous_const_smul (-1)).comp η.continuous_toFun).congr
        fun p => by simp
      op_toFun := fun e {x y} h v => by simp [η.op_toFun] }

/-- Fibrewise linear isomorphisms `f` present `E` as the sum of `F` and `F'`: they are continuous
with continuous inverse into the Whitney sum and carry the action to the two actions. -/
def IsSumMap (E F F' : TwistedBundle τ)
    (f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x × F'.bundle.E x) : Prop :=
  Continuous (fun p : TotalSpace ℂ E.bundle.E =>
      (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ (F.bundle.whitneySum F'.bundle).E)) ∧
    Continuous (fun p : TotalSpace ℂ (F.bundle.whitneySum F'.bundle).E =>
      (⟨p.proj, (f p.proj).symm p.snd⟩ : TotalSpace ℂ E.bundle.E)) ∧
    ∀ (e : τ.extension.carrier) {x y : τ.space}
      (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x),
      f y (E.op e h v) = (F.op e h (f x v).1, F'.op e h (f x v).2)

end TwistedBundle

/-- A twisting by a bundle of algebras, after Donovan and Karoubi, on the action groupoid of a
twisting: a bundle of central simple `ℤ/2`-graded complex algebras on the space, as the complex
Clifford algebras of a real vector bundle are, with an action of the group on it that covers the
action on the space, by isomorphisms of graded rings, linear or antilinear by `φ`.  The subgroup
whose lifts act on twisted bundles by phases acts trivially.  For the group with one element it is a
bundle of central simple graded algebras and nothing more
(`Supplements.AlgebraClasses.eq_ofBundle`); the Clifford algebras of a virtual Euclidean bundle
are one, and its modules are the graded Clifford modules
(`KTheory.AlgebraTwist.exists_iff_clifford_action`).  A bundle of algebras that consists of all
endomorphisms of a graded module is trivial as a twisting: its group of classes is the untwisted one
(`Supplements.AlgebraClasses.exists_classes_equiv`).

See more: standard textbooks
See more: fht-consistent-orientation-moduli p.8
Convention: the algebras are any central simple graded ones, as for Donovan and Karoubi, not only the Clifford algebras of a real vector bundle; a group acts on them, and for the group with one element that says nothing.
-/
structure AlgebraTwist (τ : EquivariantTwist) extends GradedAlgebraBundle τ.space where
  /-- The algebras are central simple as graded algebras. -/
  isCentralSimple : ∀ x, BrauerWall.IsCentralSimple (fiber x).grading
  /-- The action of `g`, from the algebra over `x` to the algebra over `y = g x`. -/
  act : ∀ (g : τ.sym) {x y : τ.space}, y = τ.act g x → (fiber x).carrier →+* (fiber y).carrier
  /-- It is linear if `φ g = 1` and conjugate-linear if `φ g = -1`. -/
  act_smul : ∀ (g : τ.sym) {x y : τ.space} (h : y = τ.act g x) (z : ℂ) (a : (fiber x).carrier),
    act g h (z • a) = signConj (τ.antilinearSign g) z • act g h a
  /-- It keeps the degree. -/
  act_mem : ∀ (g : τ.sym) {x y : τ.space} (h : y = τ.act g x) (i : ZMod 2),
    ∀ a ∈ (fiber x).grading i, act g h a ∈ (fiber y).grading i
  /-- It is multiplicative in `g`. -/
  act_mul : ∀ (g k : τ.sym) {x y z : τ.space} (h : y = τ.act k x) (h' : z = τ.act g y)
    (h'' : z = τ.act (g * k) x) (a : (fiber x).carrier), act (g * k) h'' a = act g h' (act k h a)
  /-- The distinguished subgroup, and so the unit, acts trivially. -/
  act_kernel : ∀ n ∈ τ.kernel, ∀ {x : τ.space} (h : x = τ.act n x) (a : (fiber x).carrier),
    act n h a = a
  /-- Each element acts continuously in the trivialisations. -/
  continuous_act : ∀ (g : τ.sym) (c c' : Chart) (a : (model c).carrier)
    (f : (model c').carrier →ₗ[ℂ] ℂ),
    Continuous fun s : {s : τ.space // s ∈ dom c ∧ τ.act g s ∈ dom c'} =>
      f (triv c' _ s.2.2 (act g rfl ((triv c _ s.2.1).symm a)))

namespace AlgebraTwist

/-- The trivial bundle of algebras `M × ℂ` on a space `M`, on which an element `g` of the group acts
by the identity or by conjugation, according to `φ g`. The scalars of every bundle of algebras form
this one (`KTheory.AlgebraTwist.act_algebraMap`), and its graded modules are the twisted bundles
with a gradation (`KTheory.GradedTwistedBundle.bijective_gradation`). The bundles of algebras
`End(W)`, which are also called trivial, have the same group of classes of graded modules, if no
group acts: `Supplements.AlgebraClasses.exists_equiv_of_isTensor`.

See more: standard textbooks
See more: fht-consistent-orientation-moduli p.8
Convention: this is the bundle `M × ℂ` itself; the page also calls trivial the bundles Morita equivalent to it, those of the form `End(W)`.
-/
def trivial (τ : EquivariantTwist) : AlgebraTwist τ where
  fiber _ := { carrier := ℂ, grading := TenfoldWay.pureEvenGrading ℂ ℂ }
  Chart := Unit
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  exists_mem_dom _ := ⟨(), Set.mem_univ _⟩
  model _ := { carrier := ℂ, grading := TenfoldWay.pureEvenGrading ℂ ℂ }
  finite_model _ := inferInstanceAs (Module.Finite ℂ ℂ)
  triv _ _ _ := AlgEquiv.refl
  map_grading _ _ _ _ := Submodule.map_id _
  continuous_transition _ _ _ _ := continuous_const
  isCentralSimple _ := BrauerWall.isCentralSimple_pureEven
  act g _ _ _ := signConj (τ.antilinearSign g)
  act_smul g _ _ _ z a := map_mul (signConj (τ.antilinearSign g)) z a
  act_mem g _ _ _ i a ha := by
    by_cases hi : i = 0
    · simp [TenfoldWay.pureEvenGrading, hi]
    · simp only [TenfoldWay.pureEvenGrading, hi, if_false, Submodule.mem_bot] at ha ⊢
      exact (congrArg (signConj (τ.antilinearSign g)) ha).trans (map_zero _)
  act_mul g k _ _ _ _ _ _ a := by
    change signConj _ a = signConj _ (signConj _ a)
    rw [map_mul]
    rcases Int.units_eq_one_or (τ.antilinearSign g) with h | h <;>
      rcases Int.units_eq_one_or (τ.antilinearSign k) with h' | h' <;> simp [signConj, h, h']
  act_kernel n hn _ _ a := by
    change signConj _ a = a
    simp [signConj, τ.antilinearSign_kernel n hn]
  continuous_act _ _ _ _ _ := continuous_const

/-- A structure of module over a bundle of graded algebras on a vector bundle with a gradation: the
algebra over each point acts on the fibre, compatibly with the degrees, and continuously.  For the
group with one element these are the continuous graded actions of the bundle of algebras on the
vector bundle (`KTheory.AlgebraTwist.exists_iff_graded_action`).  The group has no part in it: that
its actions on the algebras and on the bundle agree is a law of `GradedTwistedBundle`, whose objects
are the equivariant modules.

See more: standard textbooks
See more: fht-consistent-orientation-moduli p.9
Convention: the vector bundle is graded and the module structure respects the degrees.
-/
structure ModuleStructure {τ : EquivariantTwist} (A : AlgebraTwist τ) {E : TwistedBundle τ}
    (γ : E.Gradation) where
  /-- The action of the algebra over a point on the fibre. -/
  smul : ∀ x, (A.fiber x).carrier →ₐ[ℂ] Module.End ℂ (E.bundle.E x)
  /-- Even elements commute with the gradation and odd ones anticommute. -/
  toFun_smul : ∀ x (i : ZMod 2), ∀ a ∈ (A.fiber x).grading i, ∀ v : E.bundle.E x,
    γ.toFun x (smul x a v) = (-1 : ℂ) ^ i.val • smul x a (γ.toFun x v)
  /-- The action is continuous in the trivialisations of the bundle of algebras. -/
  continuous_smul : ∀ (c : A.Chart) (a : (A.model c).carrier),
    Continuous fun p : {p : TotalSpace ℂ E.bundle.E // p.proj ∈ A.dom c} =>
      (⟨p.1.proj, smul _ ((A.triv c _ p.2).symm a) p.1.snd⟩ : TotalSpace ℂ E.bundle.E)

/-- Over the trivial bundle of algebras the module structure is multiplication by scalars. -/
def ModuleStructure.scalars {τ : EquivariantTwist} {E : TwistedBundle τ} (γ : E.Gradation) :
    (trivial τ).ModuleStructure γ where
  smul _ := Algebra.ofId ℂ _
  toFun_smul x i (a : ℂ) ha v := by
    change γ.toFun x (a • v) = _ • a • γ.toFun x v
    by_cases hi : i = 0
    · simp [hi]
    · have ha : a ∈ TenfoldWay.pureEvenGrading ℂ ℂ i := ha
      simp [show a = 0 by simpa [TenfoldWay.pureEvenGrading, hi] using ha]
  continuous_smul _ (a : ℂ) := (E.continuous_const_smul a).comp continuous_subtype_val

end AlgebraTwist

/-- A `ℤ/2`-graded vector bundle on the groupoid of a group acting on a space, twisted by
`(φ, τ, c)` and by a bundle `A` of graded algebras: a complex vector bundle with a lift of the
action to the extended group, linear or antilinear by `φ`, a gradation that this action keeps or
reverses by `c`, and a structure of graded `A`-module compatible with it.

Convention: an odd element of the group meets the algebras without a Koszul sign, which their action can absorb; Moore and Segal extend the group by the functions on the space, here it is extended by the circle, their case of a cocycle that does not depend on the point.

For the group with one element it is a graded vector bundle with a continuous graded action of the
algebras (`KTheory.AlgebraTwist.exists_iff_graded_action`), the bundle of Donovan and Karoubi, and
for the Clifford algebras of a virtual Euclidean bundle a graded Clifford module
(`KTheory.AlgebraTwist.exists_iff_clifford_action`).  For the trivial bundle of algebras it is a
graded vector bundle with an action of the extended group on its total space
(`KTheory.GroupAlgebra.exists_iff_action`), the twisted bundle of Freed and Moore on an action
groupoid (`KTheory.TwistedBundle.exists_equiv_groupoidTwist`); where the group acts linearly and
fixes the points it is a bundle of graded modules over the twisted group algebra
(`KTheory.GroupAlgebra.exists_graded_of_algebra`, `KTheory.GroupAlgebra.exists_algebra_of_graded`),
for the group of order two with nontrivial `c` a Clifford algebra on one generator.

See more: fht-consistent-orientation-moduli p.9
See more: Freed–Moore, Twisted equivariant matter, Definition 7.23; moore-segal-dbranes-ktheory-2d-tft p.68; moore-segal-dbranes-ktheory-2d-tft p.55 -/
structure GradedTwistedBundle (τ : EquivariantTwist) (A : AlgebraTwist τ) extends
    TwistedBundle τ where
  /-- The gradation. -/
  grading : toTwistedBundle.Gradation
  /-- The structure of graded module over the bundle of algebras. -/
  moduleStructure : A.ModuleStructure grading
  /-- An element over `g` acts on the product of `a` and `v` through its action on both. -/
  op_smul : ∀ (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x) (a : (A.fiber x).carrier) (v : bundle.E x),
    op e h (moduleStructure.smul x a v) = moduleStructure.smul y (A.act _ h a) (op e h v)

/-- A Karoubi triple: a twisted bundle with two gradations.  It represents the difference class of
the two, its class in `KaroubiK`.  Karoubi's group is the quotient of the triples by those with
homotopic gradations (`KTheory.KaroubiK.mk_eq_mk_iff`).

See more: Gomi, Freed–Moore K-theory, Section 4
Convention: the equivariant form of a difference object in degree zero: both gradations live on one twisted bundle, and the elements with c = -1 anticommute with both, as shared Clifford generators would; no further generators are carried; pairs are equivalent when they are equal in KaroubiK.
-/
structure GradationTriple (τ : EquivariantTwist) where
  /-- The twisted bundle. -/
  toTwistedBundle : TwistedBundle τ
  /-- The first gradation. -/
  first : toTwistedBundle.Gradation
  /-- The second gradation. -/
  second : toTwistedBundle.Gradation

namespace GradedTwistedBundle

variable {τ : EquivariantTwist}

/-- A twisted bundle with a gradation is a graded twisted bundle for the trivial bundle of
algebras. -/
abbrev ofGradation {E : TwistedBundle τ} (γ : E.Gradation) :
    GradedTwistedBundle τ (.trivial τ) where
  toTwistedBundle := E
  grading := γ
  moduleStructure := .scalars γ
  op_smul e _ _ h a v := (E.op e h).map_smulₛₗ a v

/-- `P` is a direct sum of `Q` and `R`, with the gradations and the actions of the algebras.
Equivalently, there are inclusions and projections, maps of graded modules that commute with the
group, with the relations of a direct sum
(`Supplements.AlgebraClasses.isDirectSum_iff_equivariant_maps`). Any two have a direct sum, and it
is unique up to isomorphism (`KTheory.GradedTwistedBundle.exists_isDirectSum_iff`).

See more: standard textbooks
-/
def IsDirectSum {A : AlgebraTwist τ} (P Q R : GradedTwistedBundle τ A) : Prop :=
  ∃ f : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ]
      Q.toTwistedBundle.bundle.E x × R.toTwistedBundle.bundle.E x,
    P.toTwistedBundle.IsSumMap Q.toTwistedBundle R.toTwistedBundle f ∧
    (∀ x v, f x (P.grading.toFun x v) =
      (Q.grading.toFun x (f x v).1, R.grading.toFun x (f x v).2)) ∧
    ∀ x a v, f x (P.moduleStructure.smul x a v) =
      (Q.moduleStructure.smul x a (f x v).1, R.moduleStructure.smul x a (f x v).2)

end GradedTwistedBundle

namespace GradationTriple

variable {τ : EquivariantTwist}

/-- `P` is a direct sum of `Q` and `R`, with both gradations. Equivalently, `P` is isomorphic to the
sum of `Q` and `R` (`KTheory.GradationTriple.isDirectSum_iff_iso`).

See more: standard textbooks
-/
def IsDirectSum (P Q R : GradationTriple τ) : Prop :=
  ∃ f : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ]
      Q.toTwistedBundle.bundle.E x × R.toTwistedBundle.bundle.E x,
    P.toTwistedBundle.IsSumMap Q.toTwistedBundle R.toTwistedBundle f ∧
    (∀ x v, f x (P.first.toFun x v) = (Q.first.toFun x (f x v).1, R.first.toFun x (f x v).2)) ∧
    ∀ x v, f x (P.second.toFun x v) = (Q.second.toFun x (f x v).1, R.second.toFun x (f x v).2)

/-- The two gradations of a triple are homotopic: a continuous path of gradations of the bundle
leads from the first to the second. Two triples have the same class in Karoubi's group if and only
if their difference is homotopic in this sense after the addition of a gradation
(`KTheory.KaroubiK.mk_eq_mk_iff_homotopic`).

See more: standard textbooks
Convention: gradations are flattened Hamiltonians, of square one, and need not be self-adjoint; over a space with a group action they are equivariant families, and so is the path.
-/
def Homotopic (P : GradationTriple τ) : Prop :=
  ∃ a : unitInterval → P.toTwistedBundle.Gradation,
    Continuous (fun p : unitInterval × TotalSpace ℂ P.toTwistedBundle.bundle.E =>
      (⟨p.2.proj, (a p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
    a 0 = P.first ∧ a 1 = P.second

end GradationTriple

/-- The relations of Karoubi's group: direct sums are sums, and a triple with homotopic gradations
is zero. -/
def karoubiRelations (τ : EquivariantTwist) : AddSubgroup (FreeAbelianGroup (GradationTriple τ)) :=
  AddSubgroup.closure
    ({a | ∃ P Q R : GradationTriple τ, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R} ∪
      {a | ∃ P : GradationTriple τ, P.Homotopic ∧ a = .of P})

/-- Twisted equivariant K-theory of degree zero, `^φK^{(τ,c)}(X//G)`, in Karoubi's presentation:
triples of a twisted bundle and two gradations, added by direct sum, a triple with homotopic
gradations being zero.  As in the source this is the quotient of the monoid of triples by those with
homotopic gradations: every element is the class of a triple (`KTheory.KaroubiK.exists_mk_eq`), and
two triples have the same class exactly if they become isomorphic after triples with homotopic
gradations are added to both (`KTheory.KaroubiK.mk_eq_mk_iff`).  Over a compact Hausdorff space,
with a distinguished subgroup of finite index, it is the group of equivariant families of odd
Fredholm operators, for every twisting.  The isomorphism with the group of families of Fredholm
operators is `FurtherNotions.FredholmK.existsUnique_addEquiv`.  In the same case, if no element of the
group is odd, it is the Grothendieck group of twisted bundles (`KTheory.KaroubiK.existsUnique_hom`),
so complex K-theory for the trivial group (`KTheory.KaroubiK.exists_addEquiv_complexKTheory`).

See more: Gomi, Freed–Moore K-theory, Section 4
Convention: Gomi's group of degree zero: the twist replaces Kitaev's Clifford generators, so the ten classes at a point give all degrees of the real and complex groups; one definition for every space and group; it agrees with the Fredholm model for compact Hausdorff spaces and finite quotient groups.
-/
def KaroubiK (τ : EquivariantTwist) : Type 1 :=
  FreeAbelianGroup (GradationTriple τ) ⧸ karoubiRelations τ

instance (τ : EquivariantTwist) : AddCommGroup (KaroubiK τ) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (GradationTriple τ) ⧸ karoubiRelations τ))

/-- The class of a triple. The triples `(a, b)` and `(a', b')` have one class if and only if
`a + b' + y` and `b + a' + y` are homotopic for some gradation `y`
(`KTheory.KaroubiK.mk_eq_mk_iff_homotopic`).

See more: standard textbooks
-/
def KaroubiK.mk {τ : EquivariantTwist} (P : GradationTriple τ) : KaroubiK τ :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

/-- The class of a graded twisted bundle in twisted K-theory: that of the triple of its gradation
and the opposite one.  Over a compact Hausdorff space, if `τ.kernel` has finite index, it is the
class of the families of Fredholm operators whose kernel is this bundle
(`KTheory.KaroubiK.exists_addEquiv_ofGraded`).  If moreover no element of the group is odd, it is
the class of the even part minus the class of the odd part (`KTheory.KaroubiK.ofGraded_eq_sub`).

See more: standard textbooks
-/
def KaroubiK.ofGraded {τ : EquivariantTwist} (P : GradedTwistedBundle τ (.trivial τ)) :
    KaroubiK τ :=
  .mk { toTwistedBundle := P.toTwistedBundle, first := P.grading, second := -P.grading }

end KTheory

end
