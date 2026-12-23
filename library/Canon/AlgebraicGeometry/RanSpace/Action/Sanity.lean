import Canon.AlgebraicGeometry.RanSpace.Action
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Finsupp.Basic

universe u

open CategoryTheory

namespace AlgebraicGeometry.RanSpaceActionSanity

/-- Degenerate: the Ran space of the empty set is empty (`Ran` is non-unital: no empty
configuration).
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
theorem isEmpty_ranPoints_pempty : IsEmpty (RanPoints PEmpty.{u + 1}) :=
  ⟨fun x => x.2.2.elim fun a _ => a.elim⟩

/-- The Ran space of a point is a point.
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
theorem subsingleton_ranPoints_punit : Subsingleton (RanPoints PUnit.{u + 1}) :=
  ⟨fun x y => Subtype.ext <| Set.ext fun a => by
    obtain ⟨b, hb⟩ := x.2.2
    obtain ⟨c, hc⟩ := y.2.2
    cases a; cases b; cases c
    exact iff_of_true hb hc⟩

/-- The product of the configurations `{0}` and `{1}` is their union `{0, 1}`.
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
theorem singleton_mul_singleton :
    ((RanPoints.singleton 0 * RanPoints.singleton 1 : RanPoints ℕ) : Set ℕ) = {0, 1} :=
  show ({0} ∪ {1} : Set ℕ) = {0, 1} from Set.singleton_union

section Grassmannian
variable {C : Type*} [Category C] {X : C ⥤ Type u} (Gr : RanRestrictionData X)

/-- `enlarge g y` depends on `y` only. -/
theorem enlarge_congr {R : C} (g : Gr.total.obj R) {y z : RanPoints (X.obj R)} (e : y = z)
    (h : Gr.point g ≤ y) (h' : Gr.point g ≤ z) : Gr.enlarge g y h = Gr.enlarge g z h' := by
  subst e; rfl

/-- Characterisation: `act (x, (y, E, β))` lies over `x ∪ y`.
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
theorem point_act {R : C} (x : RanPoints (X.obj R)) (g : Gr.total.obj R) :
    Gr.point (Gr.act.app R (x, g)) = x * Gr.point g :=
  Gr.point_enlarge g (x * Gr.point g) Set.subset_union_right

/-- Characterisation: `act` is an action of the semigroup `Ran`,
`act (x, act (y, g)) = act (x ∪ y, g)`.
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
theorem act_act {R : C} (x y : RanPoints (X.obj R)) (g : Gr.total.obj R) :
    Gr.act.app R (x, Gr.act.app R (y, g)) = Gr.act.app R (x * y, g) := by
  have e : x * Gr.point (Gr.act.app R (y, g)) = x * y * Gr.point g := by
    rw [point_act, mul_assoc]
  exact (Gr.enlarge_enlarge g (y * Gr.point g) (x * Gr.point (Gr.act.app R (y, g)))
    Set.subset_union_right Set.subset_union_right (e ▸ Set.subset_union_right)).trans
    (enlarge_congr Gr g e _ _)

/-- Characterisation: acting by the points `x` of `(x, E, β)` itself does nothing
(`β|_{X_R − Γ_x} = β`).
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
theorem act_point_self {R : C} (g : Gr.total.obj R) : Gr.act.app R (Gr.point g, g) = g :=
  (enlarge_congr Gr g (y := Gr.point g * Gr.point g) (z := Gr.point g)
    (Subtype.ext (Set.union_self _)) Set.subset_union_right le_rfl).trans
    (Gr.enlarge_self g le_rfl)

variable (X) in
/-- The Ran Grassmannian of the trivial group: `E` is trivial and `β` unique, so
`Gr_Ran = Ran`, and restriction of `β` only changes the set of points. -/
def trivialGrassmannian : RanRestrictionData X where
  total := ranSpace X ⋙ forget Semigrp
  point g := g
  point_map _ _ := rfl
  enlarge _ y _ := y
  point_enlarge _ _ _ := rfl
  enlarge_self _ _ := rfl
  enlarge_enlarge _ _ _ _ _ _ := rfl
  map_enlarge _ _ _ _ _ := rfl

/-- Test (trivial group): on `Gr_Ran = Ran` the action map is the union,
`act (x, y) = x ∪ y`.
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
theorem trivialGrassmannian_act {R : C} (x y : RanPoints (X.obj R)) :
    ((trivialGrassmannian X).act.app R (x, y) : RanPoints (X.obj R)) = x * y :=
  rfl

end Grassmannian

/-- Characterisation: `Ran(T)` is a commutative semigroup under union, so the pointwise union of
two image maps is again a semigroup map, `(map f * map g)(x) = f(x) ∪ g(x)`. Catches a union
structure declared as a mere `Semigroup` (the pointwise product of semigroup maps needs a
commutative target).
Catalogue: rt-con-semigroup-structure-ran-space-union-points. -/
theorem map_mul_map_apply {T T' : Type u} (f g : T → T') (x : RanPoints T) :
    (((RanPoints.map f * RanPoints.map g) x : RanPoints T') : Set T') =
      f '' (x : Set T) ∪ g '' (x : Set T) :=
  rfl

namespace GmPrep

/-- The divisors supported on a configuration: `(x, D)` with `x` a finite non-empty subset of
`T` and `D = Σ_a n_a [a]` an integral divisor with support in `x`. -/
abbrev DivPoints (T : Type u) : Type u :=
  {p : RanPoints T × (T →₀ ℤ) // (p.2.support : Set T) ⊆ p.1.1}

namespace DivPoints

variable {T T' T'' : Type u}

/-- The support of `mapDomain f D` lies in the image of the support of `D`. -/
theorem support_mapDomain_subset (f : T → T') (D : T →₀ ℤ) :
    ((Finsupp.mapDomain f D).support : Set T') ⊆ f '' (D.support : Set T) := by
  classical
  intro b hb
  have := Finsupp.mapDomain_support (f := f) (s := D) hb
  simpa using this

/-- Base change `(x, Σ n_a [a]) ↦ (f x, Σ n_a [f a])`. -/
noncomputable def map (f : T → T') (p : DivPoints T) : DivPoints T' :=
  ⟨(RanPoints.map f p.1.1, Finsupp.mapDomain f p.1.2),
    (support_mapDomain_subset f p.1.2).trans (Set.image_mono p.2)⟩

theorem map_id (p : DivPoints T) : map id p = p :=
  Subtype.ext (Prod.ext (Subtype.ext (Set.image_id _)) Finsupp.mapDomain_id)

theorem map_comp (f : T → T') (g : T' → T'') (p : DivPoints T) :
    map (g ∘ f) p = map g (map f p) :=
  Subtype.ext (Prod.ext (Subtype.ext (Set.image_comp g f _)) Finsupp.mapDomain_comp)

end DivPoints

section
variable {C : Type*} [Category C] (X : C ⥤ Type u)

/-- The prestack `R ↦ {(x, D)}` of divisors supported on `R`-points of `Ran X`. -/
noncomputable def divTotal : C ⥤ Type u where
  obj R := DivPoints (X.obj R)
  map f := TypeCat.ofHom (DivPoints.map (X.map f))
  map_id R := ConcreteCategory.hom_ext _ _ fun p => by
    change DivPoints.map (X.map (𝟙 R)) p = p
    rw [X.map_id]
    exact DivPoints.map_id p
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => by
    change DivPoints.map (X.map (f ≫ g)) p = DivPoints.map (X.map g) (DivPoints.map (X.map f) p)
    rw [X.map_comp]
    exact DivPoints.map_comp (X.map f) (X.map g) p

/-- The lattice part of `Gr_{𝔾_m,Ran}` over a prestack `X`: the pairs `(x, D)` with `D`
supported on `x`; `point (x, D) = x`, and enlarging `x ⊆ y` restricts the trivialisation,
keeping `D`. -/
noncomputable def gmLatticeGrassmannian : RanRestrictionData X where
  total := divTotal X
  point g := g.1.1
  point_map _ _ := rfl
  enlarge g y h := ⟨(y, g.1.2), g.2.trans h⟩
  point_enlarge _ _ _ := rfl
  enlarge_self _ _ := rfl
  enlarge_enlarge _ _ _ _ _ _ := rfl
  map_enlarge _ _ _ _ _ := rfl

end

/-- The affine line `𝔸¹_ℤ` as a prestack on test rings: `R ↦ R`. -/
abbrev affineLine : CommRingCat.{0} ⥤ Type := forget CommRingCat

end GmPrep

/-- Witness: the lattice part of the Beilinson–Drinfeld Grassmannian `Gr_{𝔾_m,Ran}` of the
affine line `𝔸¹_ℤ` (Zhu, §3.3, Def. 3.3.2, for `G = 𝔾_m`): `(x, Σ n_a [a])` over
`x ∈ Ran(𝔸¹)(R)`, mapping to `(x, O(Σ n_a Γ_a), 1)`; enlargement restricts the trivialisation.
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
noncomputable def gmPrepWitness : RanRestrictionData GmPrep.affineLine :=
  GmPrep.gmLatticeGrassmannian GmPrep.affineLine

/-- Non-degeneracy: over the configuration `{0}` of `𝔸¹(ℤ)` the divisors `0` and `[0]` give two
distinct points of `gmPrepWitness.total`, so the witness is not `Ran` itself.
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
theorem gmPrepWitness_fibre_nontrivial :
    ∃ g g' : gmPrepWitness.total.obj (CommRingCat.of ℤ),
      gmPrepWitness.point g = gmPrepWitness.point g' ∧ g ≠ g' := by
  refine ⟨⟨(RanPoints.singleton (0 : ℤ), 0), by simp⟩,
    ⟨(RanPoints.singleton (0 : ℤ), Finsupp.single 0 1), ?_⟩, rfl, fun h => ?_⟩
  · intro a ha
    have : a = 0 := by simpa using ha
    exact this
  · have := congrArg (fun g : GmPrep.DivPoints ℤ => g.1.2 0) h
    simp at this

end AlgebraicGeometry.RanSpaceActionSanity
