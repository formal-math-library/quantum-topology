/-
The category of embedded cobordisms modulo the local relations.
-/
import Canon.BarNatan.EmbeddedSphereRelation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The category `Cob³/l(B)` of embedded cobordisms modulo the local relations

The morphisms of `BarNatan.EmbeddedCob3 B` are surfaces in the solid cylinder up to isotopy.  Made
pre-additive, they are taken modulo three relations.

* `S`: a surface with a closed sphere among its components is zero.
* `T`: a closed torus among the components of a surface may be left out for a factor of two.
* `4Tu`: four surfaces agree outside a ball, in which each of them consists of two discs and a tube.

## Main definitions

* `RefinedNotions.EmbeddedCob3.torusRel`, `RefinedNotions.EmbeddedCob3.fourTubeRel`: the relations `T` and
  `4Tu`; the relation `S` is `BarNatan.EmbeddedCob3.sphereRel`.
* `RefinedNotions.EmbeddedCob3l B`: the category, with `EmbeddedCob3l.of` and `EmbeddedCob3l.homMk`.
-/

open CategoryTheory Set Metric Complex BarNatan
open scoped ContDiff

noncomputable section

namespace RefinedNotions

namespace EmbeddedCob3

open BarNatan.EmbeddedCob3 CylinderCobordism

variable {B : Set ℂ}

/-- The relation `T` in `Cob³(B)`: a closed torus among the components of a surface may be removed,
if the rest of the surface is multiplied by two. -/
def torusRel {S S' : EmbeddedCob3 B} (f g : freeOf S ⟶ freeOf S') : Prop :=
  f - g ∈ AddSubgroup.closure {x | ∃ (C : Set (ℂ × ℝ)) (p : ℂ × ℝ)
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C)
    (hC' : IsCobordism B (curve S') (curve S) (C \ connectedComponentIn C p))
    (hv' : IsVertical (C \ connectedComponentIn C p)),
      connectedComponentIn C p ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      Nonempty (connectedComponentIn C p ≃ₜ UnitAddCircle × UnitAddCircle) ∧
      x = freeMk (homMk C hC hv) - (2 : ℤ) • freeMk (homMk _ hC' hv')}

/-- Two discs and a tube.  In the space of the points `(x + i y, t)` the set `|x y| = 1` consists of
four sheets, one over each quadrant of the plane, which meet the ball of radius `4` in four discs.
Here the sheets over the first and the second quadrant are joined by a tube, which lies near the
point `(2 i, 0)` between them. -/
def tubeAndDiscs : Set (ℂ × ℝ) :=
  {q | (q.1.re * q.1.im) ^ 2 = 1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)}

/-- The relation `4Tu` in `Cob³(B)`.  Let a surface meet a ball in the four discs of the sheets
`|x y| = 1`, and let `C k` be the surface with a tube between the discs over the quadrants `k + 1`
and `k + 2`, modulo `4`, in their place.  Then `C 0 + C 2 = C 1 + C 3`.  The ball is given by a
smooth parametrisation `e` of an open part of the inside of the cylinder. -/
def fourTubeRel {S S' : EmbeddedCob3 B} (f g : freeOf S ⟶ freeOf S') : Prop :=
  f - g ∈ AddSubgroup.closure {x | ∃ (C : Fin 4 → Set (ℂ × ℝ)) (e : ℂ × ℝ → ℂ × ℝ)
    (hC : ∀ k, IsCobordism B (curve S') (curve S) (C k)) (hv : ∀ k, IsVertical (C k)),
      (ContDiff ℝ ∞ e ∧ e.Injective ∧ (∀ q, Function.Bijective (fderiv ℝ e q)) ∧
        range e ⊆ interior solidCylinder) ∧
      (∀ k, ∀ q ∈ closedBall 0 4, e (I ^ (k : ℕ) * q.1, q.2) ∈ C k ↔ q ∈ tubeAndDiscs) ∧
      (∀ k, C k \ e '' closedBall 0 4 = C 0 \ e '' closedBall 0 4) ∧
      x = freeMk (homMk (C 0) (hC 0) (hv 0)) + freeMk (homMk (C 2) (hC 2) (hv 2)) -
        (freeMk (homMk (C 1) (hC 1) (hv 1)) + freeMk (homMk (C 3) (hC 3) (hv 3)))}

/-- Two formal combinations of embedded cobordisms are related by the local relations when their
difference is a sum of composites `a ≫ (x - x') ≫ b`, or their negatives, where `x` and `x'` are
related by `S`, by `T` or by `4Tu`. -/
def localRel (B : Set ℂ) : HomRel (Free ℤ (EmbeddedCob3 B)) := fun X Y f g =>
  f - g ∈ AddSubgroup.closure {y | ∃ (S S' : EmbeddedCob3 B) (a : X ⟶ freeOf S)
    (x x' : freeOf S ⟶ freeOf S') (b : freeOf S' ⟶ Y),
      (sphereRel x x' ∨ torusRel x x' ∨ fourTubeRel x x') ∧ y = a ≫ (x - x') ≫ b}

instance localRel.instCongruence : Congruence (localRel B) where
  equivalence :=
    { refl := fun f => by
        simp only [localRel, sub_self]
        exact zero_mem _
      symm := fun {f g} h => by
        have := neg_mem h
        rwa [neg_sub] at this
      trans := fun {f g h} h₁ h₂ => by
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  comp_left := fun {X Y Z} f g g' h => by
    simp only [localRel] at h ⊢
    rw [← Preadditive.comp_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => f ≫ y ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨S, S', a, x, x', b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨S, S', f ≫ a, x, x', b, hx, by rw [Category.assoc]⟩
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.comp_add]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.comp_neg]
      exact neg_mem hy
  comp_right := fun {X Y Z} f f' g h => by
    simp only [localRel] at h ⊢
    rw [← Preadditive.sub_comp]
    refine AddSubgroup.closure_induction (p := fun y _ => y ≫ g ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨S, S', a, x, x', b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨S, S', a, x, x', b ≫ g, hx, by simp only [Category.assoc]⟩
    · rw [Limits.zero_comp]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.add_comp]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.neg_comp]
      exact neg_mem hy

/-- Sums of related combinations are related. -/
theorem localRel_add ⦃X Y : Free ℤ (EmbeddedCob3 B)⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : localRel B f₁ f₂) (hg : localRel B g₁ g₂) : localRel B (f₁ + g₁) (f₂ + g₂) := by
  have := add_mem hf hg
  rwa [sub_add_sub_comm] at this

instance localRel.instPreadditive : Preadditive (CategoryTheory.Quotient (localRel B)) :=
  Quotient.preadditive (localRel B) localRel_add

end EmbeddedCob3

/-- **The category `Cob³/l(B)`** of embedded cobordisms modulo the local relations.  The objects are
the smoothings with boundary `B`, curves in the disc.  The morphisms are the formal integral
combinations of cobordisms in the cylinder over the disc, up to isotopy, modulo three relations,
which may be applied to any part of a stack.

* `S`: a surface is zero if a closed sphere is one of its components.
* `T`: a component that is a closed torus may be removed for a factor of two.
* `4Tu`: let a surface meet a ball in four discs around one region, with the numbers `1`, `2`, `4`,
  `3` in turn, and let `C i j` be the surface with a tube between the discs `i` and `j` in their
  place; then `C 1 2 + C 3 4 = C 1 3 + C 2 4`.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.14
Convention: the disc is the closed unit disc, and isotopies are those of `EmbeddedCob3`; the ball with its four discs is a standard one, and every ball with four discs around one region is this one up to isotopy. -/
def EmbeddedCob3l (B : Set ℂ) : Type := CategoryTheory.Quotient (EmbeddedCob3.localRel B)
deriving Category, Preadditive

namespace EmbeddedCob3l

open EmbeddedCob3 BarNatan.EmbeddedCob3

variable {B : Set ℂ}

/-- The functor that takes a formal combination of embedded cobordisms modulo the local
relations. -/
def quotient (B : Set ℂ) : Free ℤ (EmbeddedCob3 B) ⥤ EmbeddedCob3l B :=
  CategoryTheory.Quotient.functor (localRel B)

/-- Taking combinations modulo the local relations is additive. -/
instance quotient_additive (B : Set ℂ) : (quotient B).Additive :=
  CategoryTheory.Quotient.functor_additive (localRel B) localRel_add

/-- A smoothing as an object of `Cob³/l(B)`. -/
def of (S : EmbeddedCob3 B) : EmbeddedCob3l B :=
  (quotient B).obj (freeOf S)

/-- A cobordism as a morphism of `Cob³/l(B)`. -/
def homMk {S S' : EmbeddedCob3 B} (f : S ⟶ S') : of S ⟶ of S' :=
  (quotient B).map (freeMk f)

/-- Cobordisms are composed by stacking. -/
theorem homMk_comp {S S' S'' : EmbeddedCob3 B} (f : S ⟶ S') (g : S' ⟶ S'') :
    homMk f ≫ homMk g = homMk (f ≫ g) :=
  ((quotient B).map_comp _ _).symm.trans
    (congrArg (quotient B).map ((Free.embedding ℤ (EmbeddedCob3 B)).map_comp f g).symm)

/-- Combinations that are related by `S`, `T` or `4Tu` are the same morphism. -/
theorem quotient_map_eq {S S' : EmbeddedCob3 B} {x x' : freeOf S ⟶ freeOf S'}
    (h : sphereRel x x' ∨ torusRel x x' ∨ fourTubeRel x x') :
    (quotient B).map x = (quotient B).map x' :=
  CategoryTheory.Quotient.sound (localRel B)
    (AddSubgroup.subset_closure ⟨S, S', 𝟙 _, x, x', 𝟙 _, h, by simp⟩)

end EmbeddedCob3l

end RefinedNotions
