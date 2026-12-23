/-
The decorated spheres with the base point `(0, 0, -1)`, given by their marked points and class.
-/
import Canon.Lemmas.CGP.PairLoop
import Canon.Lemmas.CGP.TwoPointSphere

/-!
# Decorated spheres given by their marked points and their class

The decorated spheres of the source are the sphere `S²` with the zero Lagrangian subspace and
the base point `(0, 0, -1)`, a finite set of marked points and a class.  Two of them are equal
when they have the same marked points and the same class; this file states this, and identifies
the polar class of the poles with the anchored classes of two or three points of the great
circle `y = 0`.

## Main definitions and results

* `CGP.markedSphere M hfin hinj hbase c hc`: the decorated sphere with the marked points `M` and
  the class `c`; `CGP.markedSphere_congr`: it is determined by `M` and `c`.
* `CGP.sphereMark_congr`: a marked point of the great circle is determined by its place.
* `CGP.topBasedSphere V d hV`: the sphere with two marked points of one colour and the base
  point `(0, 0, 1)`.
* `CGP.anchoredClass_two_eq_polarClass`, `CGP.anchoredClass_three_eq_polarClass`: the anchored
  class of the points `(-1, 0, 0)`, `(1, 0, 0)`, and that of the points `(-1, 0, 0)`,
  `(0, 0, 1)`, `(1, 0, 0)` with the value `0` at the middle point, are polar classes;
  `CGP.heq_polarClass_anchoredClass_two`, `CGP.heq_polarClass_anchoredClass_three`: the same for
  two equal sets of points.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

variable {r : ℕ}

/-- The decorated sphere with the base point `(0, 0, -1)` and the zero Lagrangian subspace whose
marked points are the points of `M` and whose class is `c`. -/
def markedSphere (M : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))) (hfin : M.Finite)
    (hinj : Set.InjOn MarkedPoint.pt M) (hbase : bottomPole ∉ MarkedPoint.pt '' M)
    (c : relativeCohomology ℤ ↥(MarkedPoint.pt '' M)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range fun _ : Fin 1 => bottomPole) 1)
    (hc : ∀ p ∈ M, ∃ (y : ↥(MarkedPoint.pt '' M)ᶜ) (γ : Path y y),
      IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) (MarkedPoint.pt '' M) p.pt γ ∧
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ c =
          if p.positive then -p.degree else p.degree) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => bottomPole
  existsUnique_base x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun j _ => Subsingleton.elim j 0⟩
  marks := M
  finite_marks := hfin
  injOn_pt := hinj
  base_notMem := fun _ => hbase
  cohomologyClass := c
  exists_loop := hc

/-- Decorated spheres with the same marked points and the same class are equal. -/
theorem markedSphere_congr {M M' : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))}
    (hM : M = M') {hfin : M.Finite} {hfin' : M'.Finite} {hinj : Set.InjOn MarkedPoint.pt M}
    {hinj' : Set.InjOn MarkedPoint.pt M'} {hbase : bottomPole ∉ MarkedPoint.pt '' M}
    {hbase' : bottomPole ∉ MarkedPoint.pt '' M'}
    {c : relativeCohomology ℤ ↥(MarkedPoint.pt '' M)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range fun _ : Fin 1 => bottomPole) 1}
    {c' : relativeCohomology ℤ ↥(MarkedPoint.pt '' M')ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range fun _ : Fin 1 => bottomPole) 1} (hcc : HEq c c') {hc} {hc'} :
    markedSphere M hfin hinj hbase c hc = markedSphere M' hfin' hinj' hbase' c' hc' := by
  subst hM
  obtain rfl := eq_of_heq hcc
  rfl

/-- A marked point of the great circle `y = 0` is determined by its place, sign, colour and
degree. -/
theorem sphereMark_congr {x x' : (ClosedOrientedManifold.sphere 2).carrier} (h : x = x')
    (hx : x.1 1 = 0) (hx' : x'.1 1 = 0) (ε : Bool) (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    sphereMark r x hx ε V d hV = sphereMark r x' hx' ε V d hV := by
  subst h
  rfl

/-- The two-point sphere with the base point `(0, 0, 1)`: the positive point `(-1, 0, 0)` and
the negative point `(1, 0, 0)`, both coloured by the module `V`, homogeneous of degree `d`, and
framed by the vector `(0, 1, 0)`, with the zero Lagrangian subspace and the polar class of value
`d` relative to the point `(0, 0, 1)`. -/
def topBasedSphere (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => topPole
  existsUnique_base := fun x =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
      fun j _ => Subsingleton.elim _ _⟩
  marks := twoPointMarks V d hV
  finite_marks := (Set.finite_singleton _).insert _
  injOn_pt := (twoPointSphere V d hV).injOn_pt
  base_notMem := by
    rintro - ⟨x, (rfl | rfl), h⟩
    · exact topPole_ne_leftPole h.symm
    · exact topPole_ne_rightPole h.symm
  cohomologyClass := polarClass _ (rightPole_mem_twoPointMarks V d hV)
    (leftPole_mem_twoPointMarks V d hV) _ (subsingleton_preimage_range_const topPole) d
  exists_loop := by
    rintro p (rfl | rfl)
    · exact exists_loop_polarClass_left _ _ _ _ d (((Set.finite_singleton _).insert _).image _)
    · exact exists_loop_polarClass_right _ _ _ _ d (((Set.finite_singleton _).insert _).image _)

section Class

universe v

variable {A : Type v} [AddCommGroup A] {P : Set (ClosedOrientedManifold.sphere 2).carrier}
  (hR : rightPole ∈ P) (hL : leftPole ∈ P) (T : Set ↥Pᶜ) (hT : T.Subsingleton)

/-- The anchored class of the two poles `(-1, 0, 0)`, `(1, 0, 0)` is the polar class of the
value given at the second. -/
theorem anchoredClass_two_eq_polarClass
    {p : Fin 2 → (ClosedOrientedManifold.sphere 2).carrier} (hp : p = ![leftPole, rightPole])
    (h1 : ∀ k, (p k).1 1 = 0) (hinj : Function.Injective p) (hP : ∀ k, p k ∈ P)
    (t : Fin 2 → A) :
    anchoredClass P p h1 hinj hP T hT t = polarClass P hR hL T hT (t 1) := by
  subst hp
  rw [anchoredClass, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, dite_true, zero_add, one_ne_zero, dite_false]
  exact pairClass_leftPole_rightPole _ _ _ hR hL

/-- The anchored class of the three points `(-1, 0, 0)`, `(0, 0, 1)`, `(1, 0, 0)` with the value
`0` at the middle point is the polar class of the value given at the third. -/
theorem anchoredClass_three_eq_polarClass
    {p : Fin 3 → (ClosedOrientedManifold.sphere 2).carrier}
    (hp : p = ![leftPole, topPole, rightPole])
    (h1 : ∀ k, (p k).1 1 = 0) (hinj : Function.Injective p) (hP : ∀ k, p k ∈ P)
    (t : Fin 3 → A) (ht : t 1 = 0) :
    anchoredClass P p h1 hinj hP T hT t = polarClass P hR hL T hT (t 2) := by
  subst hp
  rw [anchoredClass, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, dite_true, zero_add, one_ne_zero,
    dite_false, OfNat.ofNat_ne_zero]
  rw [ht, pairClass_zero, zero_add]
  exact pairClass_leftPole_rightPole _ _ _ hR hL

/-- The polar class of the poles and the anchored class of the two poles, in the complements
of two equal sets. -/
theorem heq_polarClass_anchoredClass_two {P' : Set (ClosedOrientedManifold.sphere 2).carrier}
    (h : P = P') (B : Set (ClosedOrientedManifold.sphere 2).carrier)
    (hT : (Subtype.val ⁻¹' B : Set ↥Pᶜ).Subsingleton)
    (hT' : (Subtype.val ⁻¹' B : Set ↥P'ᶜ).Subsingleton)
    {p : Fin 2 → (ClosedOrientedManifold.sphere 2).carrier} (hp : p = ![leftPole, rightPole])
    (h1 : ∀ k, (p k).1 1 = 0) (hinj : Function.Injective p) (hP : ∀ k, p k ∈ P')
    (t : Fin 2 → A) (a : A) (ht : t 1 = a) :
    HEq (polarClass P hR hL (Subtype.val ⁻¹' B) hT a)
      (anchoredClass P' p h1 hinj hP (Subtype.val ⁻¹' B) hT' t) := by
  subst h
  subst ht
  exact heq_of_eq (anchoredClass_two_eq_polarClass hR hL _ hT hp h1 hinj hP t).symm

/-- The polar class of the poles and the anchored class of the points `(-1, 0, 0)`,
`(0, 0, 1)`, `(1, 0, 0)` with the value `0` at the middle point, in the complements of two equal
sets. -/
theorem heq_polarClass_anchoredClass_three {P' : Set (ClosedOrientedManifold.sphere 2).carrier}
    (h : P = P') (B : Set (ClosedOrientedManifold.sphere 2).carrier)
    (hT : (Subtype.val ⁻¹' B : Set ↥Pᶜ).Subsingleton)
    (hT' : (Subtype.val ⁻¹' B : Set ↥P'ᶜ).Subsingleton)
    {p : Fin 3 → (ClosedOrientedManifold.sphere 2).carrier}
    (hp : p = ![leftPole, topPole, rightPole])
    (h1 : ∀ k, (p k).1 1 = 0) (hinj : Function.Injective p) (hP : ∀ k, p k ∈ P')
    (t : Fin 3 → A) (ht1 : t 1 = 0) (a : A) (ht : t 2 = a) :
    HEq (polarClass P hR hL (Subtype.val ⁻¹' B) hT a)
      (anchoredClass P' p h1 hinj hP (Subtype.val ⁻¹' B) hT' t) := by
  subst h
  subst ht
  exact heq_of_eq (anchoredClass_three_eq_polarClass hR hL _ hT hp h1 hinj hP t ht1).symm

/-- The anchored class of no points is zero: the zero class and the anchored class of an empty
family, in the complements of two equal sets. -/
theorem heq_zero_anchoredClass {P' : Set (ClosedOrientedManifold.sphere 2).carrier}
    (h : P = P') (B : Set (ClosedOrientedManifold.sphere 2).carrier)
    (hT' : (Subtype.val ⁻¹' B : Set ↥P'ᶜ).Subsingleton) {n : ℕ} (hn : n = 0)
    (p : Fin n → (ClosedOrientedManifold.sphere 2).carrier)
    (h1 : ∀ k, (p k).1 1 = 0) (hinj : Function.Injective p) (hP : ∀ k, p k ∈ P')
    (t : Fin n → A) :
    HEq (0 : relativeCohomology ℤ ↥Pᶜ A (Subtype.val ⁻¹' B) 1)
      (anchoredClass P' p h1 hinj hP (Subtype.val ⁻¹' B) hT' t) := by
  subst h
  subst hn
  exact heq_of_eq (Finset.sum_of_isEmpty _).symm

end Class

end CGP
