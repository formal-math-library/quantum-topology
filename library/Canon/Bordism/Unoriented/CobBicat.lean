/-
The unoriented bordism bicategory, constructed from gluings of bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.CobBicat

/-!
# The bordism bicategory

The closed manifolds of dimension `m`, the bordisms between them and the classes of bordisms
with corners between those form a bicategory, the bordism bicategory of dimension `m + 2`.

## Main definitions

* `Unoriented.CobBicat m`: the type of objects, a copy of the closed manifolds of dimension `m`.
* `Unoriented.CobBicat.homCategory X Y`: the category of the bordisms from `X` to `Y` and the
  classes of bordisms between them, under vertical composition.
* `Unoriented.BordismB.IsSqueezeIn W p`, `Unoriented.BordismB.IsSqueezeOut W p`: the isomorphism
  `p` pushes a cylinder glued to an end of `W` into the collar of this end, along the collar
  lines; `Unoriented.BordismB.squeezeIn W`, `Unoriented.BordismB.squeezeOut W`: one such.
* `Unoriented.BordismB.IsReassociation W₁ W₂ W₃ p`: the isomorphism `p` between the two
  bracketings of a triple gluing respects the three pieces;
  `Unoriented.BordismB.reassociation W₁ W₂ W₃`: the one which does.
* `Unoriented.CobBicat.bicategory`: the bicategory.  Bordisms compose by gluing along the
  collars which they carry, classes compose vertically and horizontally by gluing, identities
  are cylinders, and the associativity and unit constraints are classes of mapping cylinders.

## Main results

* `Unoriented.BordismB.IsSqueezeIn.ofDiffeo_eq`, `Unoriented.BordismB.IsSqueezeOut.ofDiffeo_eq`:
  all squeezes have the same class of mapping cylinders, so that the unit constraints do not
  depend on the squeeze.
* `Unoriented.BordismB.IsReassociation.eq`: only one isomorphism between the two bracketings
  respects the three pieces.
-/

open scoped Manifold ContDiff
open CategoryTheory

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The isomorphism `p`, from the gluing of the cylinder over the incoming end `M` of `W` and
`W` onto `W`, *squeezes the cylinder into the incoming collar*: it carries the collar line
`t ↦ W.inCollar (t, x)` of every point `x` of `M` into itself, it fixes the points of `W` off
the part of the collar below some height `T`, and it carries the segment `[0, 1] × {x}` of the
cylinder into the collar line of `x`. -/
def IsSqueezeIn (W : BordismB M N) (p : CollarDiffeo (glue (cylinder M) W) W) : Prop :=
  ∃ (σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
    (β : Set.Icc (0 : ℝ) 1 → EuclideanHalfSpace 1) (T : ℝ),
    (∀ (s : Set.Icc (0 : ℝ) 1) (x : M.carrier),
      p (glueL (cylinder M) W (s, x)) = W.inCollar (β s, x)) ∧
    (∀ t x, p (glueR (cylinder M) W (W.inCollar (t, x))) = W.inCollar (σ t, x)) ∧
    ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < T} → p (glueR (cylinder M) W w) = w

/-- The isomorphism `p`, from the gluing of `W` and the cylinder over the outgoing end `N` of
`W` onto `W`, *squeezes the cylinder into the outgoing collar*: it carries the collar line
`t ↦ W.outCollar (t, y)` of every point `y` of `N` into itself, it fixes the points of `W` off
the part of the collar below some height `T`, and it carries the segment `[0, 1] × {y}` of the
cylinder into the collar line of `y`. -/
def IsSqueezeOut (W : BordismB M N) (p : CollarDiffeo (glue W (cylinder N)) W) : Prop :=
  ∃ (σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
    (β : Set.Icc (0 : ℝ) 1 → EuclideanHalfSpace 1) (T : ℝ),
    (∀ (s : Set.Icc (0 : ℝ) 1) (y : N.carrier),
      p (glueR W (cylinder N) (s, y)) = W.outCollar (β s, y)) ∧
    (∀ t y, p (glueL W (cylinder N) (W.outCollar (t, y))) = W.outCollar (σ t, y)) ∧
    ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < T} → p (glueL W (cylinder N) w) = w

/-- Two squeezes into the incoming collar have the same class of mapping cylinders. -/
theorem IsSqueezeIn.ofDiffeo_eq {W : BordismB M N} {p p' : CollarDiffeo (glue (cylinder M) W) W}
    (h : IsSqueezeIn W p) (h' : IsSqueezeIn W p') : Class.ofDiffeo p = Class.ofDiffeo p' := by
  obtain ⟨σ, β, T, h₁, h₂, h₃⟩ := h
  obtain ⟨σ', β', T', h₁', h₂', h₃'⟩ := h'
  exact Class.ofDiffeo_eq_of_squeezeIn (isGluing_glueL_glueR (cylinder M) W).range_union
    (cylinderDiffeomorph M).surjective _ _ (fun c => h₁' c.1 c.2) h₂' h₃' (fun c => h₁ c.1 c.2)
    h₂ h₃

/-- Two squeezes into the outgoing collar have the same class of mapping cylinders. -/
theorem IsSqueezeOut.ofDiffeo_eq {W : BordismB M N}
    {p p' : CollarDiffeo (glue W (cylinder N)) W} (h : IsSqueezeOut W p)
    (h' : IsSqueezeOut W p') : Class.ofDiffeo p = Class.ofDiffeo p' := by
  obtain ⟨σ, β, T, h₁, h₂, h₃⟩ := h
  obtain ⟨σ', β', T', h₁', h₂', h₃'⟩ := h'
  exact Class.ofDiffeo_eq_of_squeezeOut (isGluing_glueL_glueR W (cylinder N)).range_union
    (cylinderDiffeomorph N).surjective _ _ (fun c => h₁' c.1 c.2) h₂' h₃' (fun c => h₁ c.1 c.2)
    h₂ h₃

/-- A cylinder glued to the incoming end can be squeezed into the incoming collar, in only one
way up to the class of the mapping cylinder. -/
theorem exists_isSqueezeIn (W : BordismB M N) :
    ∃ p, IsSqueezeIn W p ∧ ∀ q, IsSqueezeIn W q → Class.ofDiffeo q = Class.ofDiffeo p := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_leftUnitDiffeo_form W one_pos
  have hp : IsSqueezeIn W (leftUnitDiffeo W 1 one_pos) :=
    ⟨σ, β, 1, fun s x => h₁ (s, x), h₂, h₃⟩
  exact ⟨_, hp, fun q hq => hq.ofDiffeo_eq hp⟩

/-- A cylinder glued to the outgoing end can be squeezed into the outgoing collar, in only one
way up to the class of the mapping cylinder. -/
theorem exists_isSqueezeOut (W : BordismB M N) :
    ∃ p, IsSqueezeOut W p ∧ ∀ q, IsSqueezeOut W q → Class.ofDiffeo q = Class.ofDiffeo p := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_rightUnitDiffeo_form W one_pos
  have hp : IsSqueezeOut W (rightUnitDiffeo W 1 one_pos) :=
    ⟨σ, β, 1, fun s y => h₁ (s, y), h₂, h₃⟩
  exact ⟨_, hp, fun q hq => hq.ofDiffeo_eq hp⟩

/-- A squeeze of the cylinder glued to the incoming end of `W` into the incoming collar; all
squeezes there have the class of this one. -/
def squeezeIn (W : BordismB M N) : CollarDiffeo (glue (cylinder M) W) W :=
  Classical.choose (exists_isSqueezeIn W)

/-- A squeeze of the cylinder glued to the outgoing end of `W` into the outgoing collar; all
squeezes there have the class of this one. -/
def squeezeOut (W : BordismB M N) : CollarDiffeo (glue W (cylinder N)) W :=
  Classical.choose (exists_isSqueezeOut W)

theorem isSqueezeIn_squeezeIn (W : BordismB M N) : IsSqueezeIn W (squeezeIn W) :=
  (Classical.choose_spec (exists_isSqueezeIn W)).1

theorem isSqueezeOut_squeezeOut (W : BordismB M N) : IsSqueezeOut W (squeezeOut W) :=
  (Classical.choose_spec (exists_isSqueezeOut W)).1

/-- The class of the chosen squeeze is the class of the squeeze of any width. -/
theorem ofDiffeo_squeezeIn (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    Class.ofDiffeo (squeezeIn W) = Class.ofDiffeo (leftUnitDiffeo W δ hδ) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_leftUnitDiffeo_form W hδ
  exact (isSqueezeIn_squeezeIn W).ofDiffeo_eq ⟨σ, β, δ, fun s x => h₁ (s, x), h₂, h₃⟩

/-- The class of the chosen squeeze is the class of the squeeze of any width. -/
theorem ofDiffeo_squeezeOut (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    Class.ofDiffeo (squeezeOut W) = Class.ofDiffeo (rightUnitDiffeo W δ hδ) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_rightUnitDiffeo_form W hδ
  exact (isSqueezeOut_squeezeOut W).ofDiffeo_eq ⟨σ, β, δ, fun s y => h₁ (s, y), h₂, h₃⟩

/-- Whiskering on the left by a cylinder is conjugation by the class of the squeezes. -/
theorem hglue_id_cylinder_left {S T : BordismB M N} (η : Class S T) :
    Class.hglue (Class.id (cylinder M)) η =
      Class.vcomp (Class.ofDiffeo (squeezeIn S))
        (Class.vcomp η (Class.ofDiffeo (squeezeIn T).symm)) := by
  have e := Class.hcomp_id_vcomp_leftUnitDiffeo η one_pos
  rw [← ofDiffeo_squeezeIn, ← ofDiffeo_squeezeIn] at e
  exact Class.eq_vcomp_vcomp_ofDiffeo_symm e

/-- Whiskering on the right by a cylinder is conjugation by the class of the squeezes. -/
theorem hglue_id_cylinder_right {S T : BordismB M N} (η : Class S T) :
    Class.hglue η (Class.id (cylinder N)) =
      Class.vcomp (Class.ofDiffeo (squeezeOut S))
        (Class.vcomp η (Class.ofDiffeo (squeezeOut T).symm)) := by
  have e := Class.hcomp_id_vcomp_rightUnitDiffeo η one_pos
  rw [← ofDiffeo_squeezeOut, ← ofDiffeo_squeezeOut] at e
  exact Class.eq_vcomp_vcomp_ofDiffeo_symm e

variable {P Q : ClosedManifold m}

/-- The isomorphism `p` between the two bracketings of the gluing of three bordisms *respects
the three pieces*: it carries each point of `W₁`, of `W₂` and of `W₃` in the gluing of the
gluing of `W₁` and `W₂` with `W₃` to the same point in the gluing of `W₁` with the gluing of
`W₂` and `W₃`. -/
def IsReassociation (W₁ : BordismB M N) (W₂ : BordismB N P) (W₃ : BordismB P Q)
    (p : CollarDiffeo (glue (glue W₁ W₂) W₃) (glue W₁ (glue W₂ W₃))) : Prop :=
  (∀ w, p (glueL (glue W₁ W₂) W₃ (glueL W₁ W₂ w)) = glueL W₁ (glue W₂ W₃) w) ∧
    (∀ w, p (glueL (glue W₁ W₂) W₃ (glueR W₁ W₂ w)) =
      glueR W₁ (glue W₂ W₃) (glueL W₂ W₃ w)) ∧
    ∀ w, p (glueR (glue W₁ W₂) W₃ w) = glueR W₁ (glue W₂ W₃) (glueR W₂ W₃ w)

/-- Two isomorphisms between the two bracketings which respect the three pieces are equal: the
three pieces cover the gluing. -/
theorem IsReassociation.eq {W₁ : BordismB M N} {W₂ : BordismB N P} {W₃ : BordismB P Q}
    {p p' : CollarDiffeo (glue (glue W₁ W₂) W₃) (glue W₁ (glue W₂ W₃))}
    (h : IsReassociation W₁ W₂ W₃ p) (h' : IsReassociation W₁ W₂ W₃ p') : p = p' := by
  refine CollarDiffeo.ext fun x => ?_
  rcases glue_cases (glue W₁ W₂) W₃ x with ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rcases glue_cases W₁ W₂ v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [h.1, h'.1]
    · rw [h.2.1, h'.2.1]
  · rw [h.2.2, h'.2.2]

/-- The two bracketings of the gluing of three bordisms are isomorphic by one and only one
isomorphism which respects the three pieces. -/
theorem existsUnique_isReassociation (W₁ : BordismB M N) (W₂ : BordismB N P)
    (W₃ : BordismB P Q) : ∃! p, IsReassociation W₁ W₂ W₃ p :=
  ⟨assocDiffeo W₁ W₂ W₃,
    ⟨assocDiffeo_left W₁ W₂ W₃, assocDiffeo_middle W₁ W₂ W₃, assocDiffeo_right W₁ W₂ W₃⟩,
    fun _ h => h.eq
      ⟨assocDiffeo_left W₁ W₂ W₃, assocDiffeo_middle W₁ W₂ W₃, assocDiffeo_right W₁ W₂ W₃⟩⟩

/-- The isomorphism between the two bracketings of the gluing of three bordisms which respects
the three pieces. -/
def reassociation (W₁ : BordismB M N) (W₂ : BordismB N P) (W₃ : BordismB P Q) :
    CollarDiffeo (glue (glue W₁ W₂) W₃) (glue W₁ (glue W₂ W₃)) :=
  Classical.choose (existsUnique_isReassociation W₁ W₂ W₃)

theorem isReassociation_reassociation (W₁ : BordismB M N) (W₂ : BordismB N P)
    (W₃ : BordismB P Q) : IsReassociation W₁ W₂ W₃ (reassociation W₁ W₂ W₃) :=
  (Classical.choose_spec (existsUnique_isReassociation W₁ W₂ W₃)).1

theorem reassociation_eq (W₁ : BordismB M N) (W₂ : BordismB N P) (W₃ : BordismB P Q) :
    reassociation W₁ W₂ W₃ = assocDiffeo W₁ W₂ W₃ :=
  (isReassociation_reassociation W₁ W₂ W₃).eq
    ⟨assocDiffeo_left W₁ W₂ W₃, assocDiffeo_middle W₁ W₂ W₃, assocDiffeo_right W₁ W₂ W₃⟩

/-- Whiskering on the left by a glued bordism is whiskering twice, up to the classes of the
isomorphisms between the two bracketings. -/
theorem hglue_id_glue_reassociation (f : BordismB M N) (g : BordismB N P) {h h' : BordismB P Q}
    (η : Class h h') :
    Class.hglue (Class.id (glue f g)) η = Class.vcomp (Class.ofDiffeo (reassociation f g h))
      (Class.vcomp (Class.hglue (Class.id f) (Class.hglue (Class.id g) η))
        (Class.ofDiffeo (reassociation f g h').symm)) := by
  rw [reassociation_eq, reassociation_eq]
  exact Class.hglue_id_glue f g η

/-- Whiskering on the right by a glued bordism is whiskering twice, up to the classes of the
isomorphisms between the two bracketings. -/
theorem hglue_glue_id_reassociation {f f' : BordismB M N} (η : Class f f') (g : BordismB N P)
    (h : BordismB P Q) :
    Class.hglue η (Class.id (glue g h)) = Class.vcomp (Class.ofDiffeo (reassociation f g h).symm)
      (Class.vcomp (Class.hglue (Class.hglue η (Class.id g)) (Class.id h))
        (Class.ofDiffeo (reassociation f' g h))) := by
  rw [reassociation_eq, reassociation_eq]
  exact Class.hglue_glue_id η g h

/-- Whiskering on the two sides commutes, up to the classes of the isomorphisms between the two
bracketings. -/
theorem hglue_hglue_id_id_reassociation (f : BordismB M N) {g g' : BordismB N P}
    (η : Class g g') (h : BordismB P Q) :
    Class.hglue (Class.hglue (Class.id f) η) (Class.id h) =
      Class.vcomp (Class.ofDiffeo (reassociation f g h))
        (Class.vcomp (Class.hglue (Class.id f) (Class.hglue η (Class.id h)))
          (Class.ofDiffeo (reassociation f g' h).symm)) := by
  rw [reassociation_eq, reassociation_eq]
  exact Class.hglue_hglue_id_id f η h

/-- The pentagon of the classes of the isomorphisms between the bracketings. -/
theorem pentagon_reassociation {R : ClosedManifold m} (f : BordismB M N) (g : BordismB N P)
    (h : BordismB P Q) (i : BordismB Q R) :
    Class.vcomp (Class.hglue (Class.ofDiffeo (reassociation f g h)) (Class.id i))
        (Class.vcomp (Class.ofDiffeo (reassociation f (glue g h) i))
          (Class.hglue (Class.id f) (Class.ofDiffeo (reassociation g h i)))) =
      Class.vcomp (Class.ofDiffeo (reassociation (glue f g) h i))
        (Class.ofDiffeo (reassociation f g (glue h i))) := by
  rw [reassociation_eq, reassociation_eq, reassociation_eq, reassociation_eq, reassociation_eq]
  exact Class.pentagon_hglue f g h i

/-- The triangle identity for the classes of the squeezes. -/
theorem triangle_squeeze (S : BordismB M N) (S' : BordismB N P) :
    Class.vcomp (Class.ofDiffeo (reassociation S (cylinder N) S'))
        (Class.hglue (Class.id S) (Class.ofDiffeo (squeezeIn S'))) =
      Class.hglue (Class.ofDiffeo (squeezeOut S)) (Class.id S') := by
  have e := Class.triangle S S'
  rw [← ofDiffeo_squeezeIn, ← ofDiffeo_squeezeOut] at e
  rw [reassociation_eq]
  exact e

end BordismB

/-- The objects of the bordism bicategory of dimension `m + 2`: the closed manifolds of
dimension `m`. -/
@[implicit_reducible]
def CobBicat (m : ℕ) : Type 1 :=
  ClosedManifold m

namespace CobBicat

variable {m : ℕ}

/-- The 1-morphisms are the bordisms, the identities are the cylinders, and the composition is
the gluing. -/
instance (priority := low) categoryStruct : CategoryStruct.{1} (CobBicat m) where
  Hom X Y := BordismB X Y
  id X := cylinder X
  comp f g := glue f g

/-- The category of the bordisms from `X` to `Y`: its objects are the bordisms from `X` to `Y`,
themselves and not classes of them, its morphisms are the classes of bordisms with corners
between two such bordisms, composed by vertical gluing, and the identity of a bordism is the
class of the cylinder over it.  The composite of two classes is the one class which is their
vertical composite for every identification of two stacked segments with one: there is exactly
one (`Unoriented.BordismB.TwoBordism.Class.existsUnique_vcomp`), so it depends on no choice.

See more: schommer-pries-thesis-2d-extended-tqft p.209
Convention: `η ≫ θ` is `η` below `θ`, the source's `θ ∘ η`; the two stacked segments at the sides are identified with one segment, and the composite is the same class for every such identification. -/
instance homCategory (X Y : CobBicat m) : Category.{1} (X ⟶ Y) where
  Hom f g := TwoBordism.Class f g
  id f := Class.id f
  comp η θ := Class.vcomp η θ
  id_comp := Class.id_vcomp
  comp_id := Class.vcomp_id
  assoc := Class.vcomp_assoc

/-- **The bordism bicategory** of dimension `m + 2`.  Its objects are the closed manifolds of
dimension `m`, its 1-morphisms are the bordisms between them, themselves and not classes of
them, and its 2-morphisms are the classes of bordisms with corners between bordisms.  The
composite of two bordisms is their gluing along the common end, by the collars which the
bordisms carry; the identity of an object is its cylinder.  Classes compose vertically by
gluing along the common bordism and horizontally by gluing along the cylinder over the common
object; a whiskering is the horizontal composite with the class of a cylinder.  The associator
is the class of the mapping cylinder of the isomorphism between the two iterated gluings which
respects the three pieces, and the unitors are the classes of the mapping cylinders of the
isomorphisms which squeeze a glued cylinder into the collar of the bordism.

See more: schommer-pries-thesis-2d-extended-tqft p.209
See more: schommer-pries-thesis-2d-extended-tqft p.210
See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: a bordism carries its collars as data, so no collars are chosen here; `f ≫ g` is the source's `g ∘ f`; the dimension of the 2-morphisms is `m + 2`. -/
instance bicategory : Bicategory.{1, 1} (CobBicat m) where
  homCategory := homCategory
  whiskerLeft f _ _ η := Class.hglue (Class.id f) η
  whiskerRight η h := Class.hglue η (Class.id h)
  associator f g h :=
    ⟨Class.ofDiffeo (reassociation f g h), Class.ofDiffeo (reassociation f g h).symm,
      Class.vcomp_ofDiffeo_symm _, Class.vcomp_ofDiffeo_symm' _⟩
  leftUnitor f :=
    ⟨Class.ofDiffeo (squeezeIn f), Class.ofDiffeo (squeezeIn f).symm,
      Class.vcomp_ofDiffeo_symm _, Class.vcomp_ofDiffeo_symm' _⟩
  rightUnitor f :=
    ⟨Class.ofDiffeo (squeezeOut f), Class.ofDiffeo (squeezeOut f).symm,
      Class.vcomp_ofDiffeo_symm _, Class.vcomp_ofDiffeo_symm' _⟩
  whiskerLeft_id _ _ := Class.hglue_id_id _ _
  whiskerLeft_comp f _ _ _ η θ := Class.hglue_id_vcomp f η θ
  id_whiskerLeft η := hglue_id_cylinder_left η
  comp_whiskerLeft f g _ _ η := hglue_id_glue_reassociation f g η
  id_whiskerRight _ _ := Class.hglue_id_id _ _
  comp_whiskerRight η θ i := Class.hglue_vcomp_id η θ i
  whiskerRight_id η := hglue_id_cylinder_right η
  whiskerRight_comp η g h := hglue_glue_id_reassociation η g h
  whisker_assoc f _ _ η h := hglue_hglue_id_id_reassociation f η h
  whisker_exchange η θ := Class.hglue_exchange η θ
  pentagon f g h i := pentagon_reassociation f g h i
  triangle f g := triangle_squeeze f g

end CobBicat

end

end Unoriented
