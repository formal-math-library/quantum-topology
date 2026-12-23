/-
The wedge of spheres `BoxMap.Wedge X (k + 1)` is the reduced suspension of `BoxMap.Wedge X k`.
-/
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.RelativeCohomology.Spheres

/-!
# Wedges of spheres as iterated suspensions

The wedge `BoxMap.Wedge X k` is the quotient of the disjoint union of unit boxes `[0, 1]^k`, one
for every `x ∈ X`, and an added point, in which the boundaries of the boxes and the added point
are one point.  The last coordinate of a box of dimension `k + 1` is the coordinate of a
suspension: the wedge of dimension `k + 1` is homeomorphic to the reduced suspension of the wedge
of dimension `k`, by a homeomorphism that keeps the base points.  The wedge of dimension `0` is
the discrete space `X` with one more point.  Hence the wedge of dimension `k` is the `k`-fold
reduced suspension of a discrete space, and its cohomology relative to the base point follows
from the suspension isomorphism.

## Main definitions

* `BoxMap.Wedge.pointed X k`: the wedge as a pointed space.
* `BoxMap.Wedge.suspensionHomeomorph X k`: the homeomorphism from the reduced suspension of
  `BoxMap.Wedge X k` to `BoxMap.Wedge X (k + 1)`.

## Main results

* `BoxMap.Wedge.suspensionHomeomorph_mk`, `BoxMap.Wedge.suspensionHomeomorph_pt`: its values.
* `BoxMap.Wedge.nonempty_basedHomotopyEquiv_iteratedSuspension`: the wedge of dimension `k` is
  homotopy equivalent, as a pointed space, to the `k`-fold reduced suspension of the wedge of
  dimension `0`.
* `BoxMap.Wedge.discreteTopology_zero`: the wedge of dimension `0` is discrete.
* `BoxMap.Wedge.nonempty_basedHomotopyEquiv_zero_bool`: the wedge of one sphere of dimension `0`
  is the space of the two truth values.
* `BoxMap.Wedge.nonempty_relativeCohomology_linearEquiv_of_unique`,
  `BoxMap.Wedge.subsingleton_relativeCohomology_of_unique`: the cohomology of one sphere.
* `BoxMap.Wedge.subsingleton_of_isEmpty`, `BoxMap.Wedge.nonempty_basedHomotopyEquiv_of_isEmpty`:
  the wedge of no sphere is a point.
-/

universe u v w

open unitInterval

namespace BoxMap

namespace Wedge

variable {X : Type u} {k : ℕ}

/-- The wedge `⋁_{x ∈ X} S^k` as a pointed space, with the image of the boundaries of the boxes
as its base point. -/
def pointed (X : Type u) (k : ℕ) : PointedTopCat.{u} :=
  PointedTopCat.of (Wedge X k) base

/-- The map from the boxes of dimension `k + 1` and the added point to the reduced suspension of
the wedge of dimension `k`: the last coordinate of a box is the coordinate of the suspension. -/
def toSuspensionAux (X : Type u) (k : ℕ) :
    (Σ _ : X, Fin (k + 1) → I) ⊕ PUnit.{u + 1} → (PointedTopCat.suspension.obj (pointed X k)).right
  | Sum.inl q => Quot.mk _ (mk q.1 (Fin.init q.2), q.2 (Fin.last k))
  | Sum.inr _ => (PointedTopCat.suspension.obj (pointed X k)).pt

/-- A boundary point of a box, and the added point, go to the base point of the reduced suspension.
-/
theorem toSuspensionAux_eq_pt (a : (Σ _ : X, Fin (k + 1) → I) ⊕ PUnit.{u + 1})
    (ha : Collapsed a) :
    toSuspensionAux X k a = (PointedTopCat.suspension.obj (pointed X k)).pt := by
  rcases a with ⟨x, p⟩ | _
  · refine (PointedTopCat.suspension_mk_eq_pt_iff (pointed X k) _).2 ?_
    obtain ⟨j, hj⟩ := ha
    induction j using Fin.lastCases with
    | last => exact Or.inr hj
    | cast j => exact Or.inl (mk_eq_base x ⟨j, hj⟩)
  · rfl

/-- The map from the boxes of dimension `k + 1` and the added point to the reduced suspension is
continuous. -/
theorem continuous_toSuspensionAux : Continuous (toSuspensionAux X k) := by
  refine continuous_sum_dom.2 ⟨continuous_sigma fun x => ?_, continuous_const⟩
  refine continuous_quot_mk.comp (Continuous.prodMk ?_ (continuous_apply (Fin.last k)))
  exact (continuous_mk x).comp (continuous_pi fun j => continuous_apply j.castSucc)

/-- The map from the wedge of dimension `k + 1` to the reduced suspension of the wedge of
dimension `k`. -/
def toSuspension (X : Type u) (k : ℕ) :
    Wedge X (k + 1) → (PointedTopCat.suspension.obj (pointed X k)).right :=
  Quot.lift (toSuspensionAux X k) fun a b hab =>
    (toSuspensionAux_eq_pt a hab.1).trans (toSuspensionAux_eq_pt b hab.2).symm

/-- The map from the wedge of dimension `k + 1` to the reduced suspension of the wedge of dimension
`k` is continuous. -/
theorem continuous_toSuspension : Continuous (toSuspension X k) :=
  continuous_quot_lift _ continuous_toSuspensionAux

/-- The map from the cylinder over the boxes of dimension `k` and the added point to the wedge of
dimension `k + 1`: the coordinate of the cylinder is the last coordinate of the box. -/
def ofCylinderAux (X : Type u) (k : ℕ) :
    ((Σ _ : X, Fin k → I) ⊕ PUnit.{u + 1}) × I → Wedge X (k + 1)
  | (Sum.inl q, s) => mk q.1 (Fin.snoc q.2 s)
  | (Sum.inr _, _) => base

/-- A point of the cylinder goes to the base point of the wedge when its first entry is a boundary
point of a box or the added point, or its coordinate of the cylinder is `0` or `1`. -/
theorem ofCylinderAux_eq_base (a : (Σ _ : X, Fin k → I) ⊕ PUnit.{u + 1}) (s : I)
    (h : Collapsed a ∨ s = 0 ∨ s = 1) : ofCylinderAux X k (a, s) = base := by
  rcases a with ⟨x, p⟩ | _
  · refine mk_eq_base x ?_
    rcases h with ⟨j, hj⟩ | hs
    · exact ⟨j.castSucc, by simpa using hj⟩
    · exact ⟨Fin.last k, by simpa using hs⟩
  · rfl

/-- The map from the cylinder over the boxes of dimension `k` and the added point to the wedge of
dimension `k + 1` is continuous. -/
theorem continuous_ofCylinderAux : Continuous (ofCylinderAux X k) := by
  rw [← (Homeomorph.sumProdDistrib (X := Σ _ : X, Fin k → I) (Y := PUnit.{u + 1})
    (Z := I)).symm.comp_continuous_iff']
  refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
  rw [← (Homeomorph.sigmaProdDistrib (X := fun _ : X => Fin k → I) (Y := I)).symm.comp_continuous_iff']
  refine continuous_sigma fun x => ?_
  exact (continuous_mk x).comp (Continuous.finSnoc continuous_fst continuous_snd)

/-- The map from the cylinder over the wedge of dimension `k` to the wedge of dimension
`k + 1`. -/
def ofCylinder (X : Type u) (k : ℕ) : Wedge X k × I → Wedge X (k + 1) := fun z =>
  Quot.lift (fun a => ofCylinderAux X k (a, z.2)) (fun a b hab =>
    (ofCylinderAux_eq_base a z.2 (Or.inl hab.1)).trans
      (ofCylinderAux_eq_base b z.2 (Or.inl hab.2)).symm) z.1

/-- The map from the cylinder over the wedge of dimension `k` to the wedge of dimension `k + 1` is
continuous. -/
theorem continuous_ofCylinder : Continuous (ofCylinder X k) :=
  (isQuotientMap_quot_mk (r := fun a b : (Σ _ : X, Fin k → I) ⊕ PUnit.{u + 1} =>
    Collapsed a ∧ Collapsed b)).continuous_lift_prod_left continuous_ofCylinderAux

/-- The point of the cylinder over the point with coordinates `p` in the box of `x`, at the height
`s`, goes to the point of the box of `x` with the coordinates `p` followed by `s`. -/
theorem ofCylinder_mk (x : X) (p : Fin k → I) (s : I) :
    ofCylinder X k (mk x p, s) = mk x (Fin.snoc p s) :=
  rfl

/-- The points of the cylinder over the base point go to the base point. -/
theorem ofCylinder_base (s : I) : ofCylinder X k (base, s) = base :=
  rfl

/-- The points of the cylinder that are collapsed in the reduced suspension go to the base point of
the wedge. -/
theorem ofCylinder_eq_base (z : Wedge X k × I)
    (hz : PointedTopCat.SuspensionCollapsed (pointed X k).pt z) : ofCylinder X k z = base := by
  obtain ⟨w, s⟩ := z
  induction w using Quot.ind with
  | mk a =>
    refine ofCylinderAux_eq_base a s ?_
    rcases hz with h | h
    · rcases a with ⟨x, p⟩ | _
      · exact Or.inl ((mk_eq_base_iff x p).1 h)
      · exact Or.inl trivial
    · exact Or.inr h

/-- The map from the reduced suspension of the wedge of dimension `k` to the wedge of dimension
`k + 1`. -/
def ofSuspension (X : Type u) (k : ℕ) :
    (PointedTopCat.suspension.obj (pointed X k)).right → Wedge X (k + 1) :=
  Quot.lift (ofCylinder X k) fun p q hpq =>
    (ofCylinder_eq_base p hpq.1).trans (ofCylinder_eq_base q hpq.2).symm

/-- The map to the wedge of dimension `k + 1` from the reduced suspension of the wedge of dimension
`k` is continuous. -/
theorem continuous_ofSuspension : Continuous (ofSuspension X k) :=
  continuous_quot_lift _ continuous_ofCylinder

/-- Going from the wedge of dimension `k + 1` to the reduced suspension and back is the identity. -/
theorem ofSuspension_toSuspension (z : Wedge X (k + 1)) :
    ofSuspension X k (toSuspension X k z) = z := by
  induction z using Quot.ind with
  | mk a =>
    rcases a with ⟨x, p⟩ | _
    · exact congrArg (mk x) (Fin.snoc_init_self p)
    · rfl

/-- Going from the reduced suspension to the wedge of dimension `k + 1` and back is the identity. -/
theorem toSuspension_ofSuspension (z : (PointedTopCat.suspension.obj (pointed X k)).right) :
    toSuspension X k (ofSuspension X k z) = z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨w, s⟩ := p
    induction w using Quot.ind with
    | mk a =>
      rcases a with ⟨x, p⟩ | _
      · change (Quot.mk _ (mk x (Fin.init (Fin.snoc (α := fun _ => I) p s)),
          Fin.snoc (α := fun _ => I) p s (Fin.last k)) :
            (PointedTopCat.suspension.obj (pointed X k)).right) = Quot.mk _ (mk x p, s)
        rw [Fin.init_snoc, Fin.snoc_last]
        rfl
      · exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

/-- **The wedge of spheres of dimension `k + 1` is the reduced suspension of the wedge of spheres
of dimension `k`**: the homeomorphism that sends the point `[[x, p], s]` of the suspension to the
point `[x, (p, s)]` of the wedge. -/
def suspensionHomeomorph (X : Type u) (k : ℕ) :
    (PointedTopCat.suspension.obj (pointed X k)).right ≃ₜ Wedge X (k + 1) where
  toFun := ofSuspension X k
  invFun := toSuspension X k
  left_inv := toSuspension_ofSuspension
  right_inv := ofSuspension_toSuspension
  continuous_toFun := continuous_ofSuspension
  continuous_invFun := continuous_toSuspension

/-- The homeomorphism sends the point `[[x, p], s]` of the suspension to the point of the box
`B_x` of dimension `k + 1` with the coordinates `p` followed by `s`. -/
theorem suspensionHomeomorph_mk (x : X) (p : Fin k → I) (s : I) :
    suspensionHomeomorph X k (Quot.mk _ (mk x p, s)) = mk x (Fin.snoc p s) :=
  rfl

/-- The homeomorphism keeps the base points. -/
theorem suspensionHomeomorph_pt :
    suspensionHomeomorph X k (PointedTopCat.suspension.obj (pointed X k)).pt = base :=
  rfl

end Wedge

end BoxMap

/-- A homeomorphism that keeps the base points is a homotopy equivalence of pointed spaces. -/
theorem ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (h : e x₀ = y₀) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv x₀ y₀) := by
  have hl : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩ = ContinuousMap.id X :=
    ContinuousMap.ext fun x => e.symm_apply_apply x
  have hr : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => e.apply_symm_apply y
  refine ⟨⟨⟨⟨e, e.continuous⟩, h⟩, ⟨⟨e.symm, e.symm.continuous⟩, ?_⟩, ?_, ?_⟩⟩
  · change e.symm y₀ = x₀
    rw [← h, e.symm_apply_apply]
  · change ContinuousMap.HomotopicWith _ _ _
    rw [hl]
    exact ContinuousMap.HomotopicWith.refl _ fun _ hx => hx
  · change ContinuousMap.HomotopicWith _ _ _
    rw [hr]
    exact ContinuousMap.HomotopicWith.refl _ fun _ hx => hx

namespace BoxMap

namespace Wedge

variable {X : Type u} {k : ℕ}

/-- **The wedge of spheres of dimension `k` is the `k`-fold reduced suspension of the wedge of
spheres of dimension `0`**, up to a homotopy equivalence of pointed spaces. -/
theorem nonempty_basedHomotopyEquiv_iteratedSuspension (X : Type u) (k : ℕ) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv
      ((PointedTopCat.iteratedSuspension k).obj (pointed X 0)).pt (base : Wedge X k)) := by
  induction k with
  | zero => exact ContinuousMap.nonempty_basedHomotopyEquiv_refl _
  | succ k ih =>
    have h₁ : Nonempty (ContinuousMap.BasedHomotopyEquiv
        (PointedTopCat.suspension.obj ((PointedTopCat.iteratedSuspension k).obj (pointed X 0))).pt
        (PointedTopCat.suspension.obj (pointed X k)).pt) :=
      PointedTopCat.nonempty_basedHomotopyEquiv_suspension
        (X := (PointedTopCat.iteratedSuspension k).obj (pointed X 0)) (Y := pointed X k) ih
    exact ContinuousMap.nonempty_basedHomotopyEquiv_trans h₁
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph (suspensionHomeomorph X k)
        suspensionHomeomorph_pt)

/-- The wedge of spheres of dimension `0` is a discrete space. -/
instance discreteTopology_zero (X : Type u) : DiscreteTopology (Wedge X 0) := by
  refine discreteTopology_iff_forall_isOpen.2 fun s => ?_
  exact (isQuotientMap_quot_mk (r := fun a b : (Σ _ : X, Fin 0 → I) ⊕ PUnit.{u + 1} =>
    Collapsed a ∧ Collapsed b)).isOpen_preimage.1 (isOpen_discrete _)

/-- In dimension `0` no point of a box is the base point. -/
theorem mk_zero_ne_base (x : X) (p : Fin 0 → I) : mk x p ≠ (base : Wedge X 0) := fun h =>
  ((mk_eq_base_iff x p).1 h).elim fun j _ => j.elim0

/-- The wedge of one sphere of dimension `0` has two points. -/
theorem eq_base_or_eq_mk_zero [Unique X] (z : Wedge X 0) :
    z = base ∨ z = mk default fun j => j.elim0 := by
  induction z using Wedge.ind with
  | hbase => exact Or.inl rfl
  | hmk x p =>
    refine Or.inr ?_
    rw [Unique.eq_default x]
    exact congrArg (mk default) (funext fun j => j.elim0)

/-- The wedge of one sphere of dimension `0` is the space of the two truth values, with the
base point sent to `true`. -/
def equivBool (X : Type u) [Unique X] : Wedge X 0 ≃ Bool where
  toFun z := (equivOption z).isNone
  invFun b := if b then base else mk default fun j => j.elim0
  left_inv z := by
    rcases eq_base_or_eq_mk_zero z with rfl | rfl <;> rfl
  right_inv b := by
    cases b <;> rfl

/-- The wedge of one sphere of dimension `0` is homotopy equivalent, as a pointed space, to the
two truth values with the base point `true`; indeed it is homeomorphic to it. -/
theorem nonempty_basedHomotopyEquiv_zero_bool (X : Type u) [Unique X] :
    Nonempty (ContinuousMap.BasedHomotopyEquiv (base : Wedge X 0) true) :=
  ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph (equivBool X).toHomeomorphOfDiscrete rfl

/-- The wedge of no sphere is a point. -/
theorem subsingleton_of_isEmpty (X : Type u) [IsEmpty X] (k : ℕ) : Subsingleton (Wedge X k) :=
  ⟨fun z z' => by
    induction z using Wedge.ind with
    | hmk x p => exact isEmptyElim x
    | hbase =>
      induction z' using Wedge.ind with
      | hmk x p => exact isEmptyElim x
      | hbase => rfl⟩

/-- Two wedges of no sphere are homotopy equivalent as pointed spaces: both are points. -/
theorem nonempty_basedHomotopyEquiv_of_isEmpty (X : Type u) (Y : Type v) [IsEmpty X] [IsEmpty Y]
    (k l : ℕ) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv (base : Wedge X k) (base : Wedge Y l)) := by
  have hX := subsingleton_of_isEmpty X k
  have hY := subsingleton_of_isEmpty Y l
  let uX : Unique (Wedge X k) := uniqueOfSubsingleton base
  let uY : Unique (Wedge Y l) := uniqueOfSubsingleton base
  exact ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
    (Homeomorph.homeomorphOfUnique (Wedge X k) (Wedge Y l)) (Subsingleton.elim _ _)

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

open AlgebraicTopology

/-- **The cohomology of a sphere in its dimension.**  The cohomology of the wedge of one sphere
of dimension `k`, relative to its base point, is the coefficient module in degree `k`. -/
theorem nonempty_relativeCohomology_linearEquiv_of_unique (X : Type u) [Unique X] (k : ℕ) :
    Nonempty (relativeCohomology R (Wedge X k) A {(base : Wedge X k)} k ≃ₗ[R] A) := by
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := R) (A := A)
    (nonempty_basedHomotopyEquiv_iteratedSuspension X k) k
  have : DiscreteTopology (pointed X 0).right := discreteTopology_zero X
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_two_points R A
    (pointed X 0) (b := mk default fun j => j.elim0) (mk_zero_ne_base _ _).symm
    eq_base_or_eq_mk_zero k
  exact ⟨e.trans e'⟩

/-- **The cohomology of a sphere outside its dimension.**  The cohomology of the wedge of one
sphere of dimension `k`, relative to its base point, vanishes in every degree other than `k`. -/
theorem subsingleton_relativeCohomology_of_unique (X : Type u) [Unique X] {k m : ℕ} (h : m ≠ k) :
    Subsingleton (relativeCohomology R (Wedge X k) A {(base : Wedge X k)} m) := by
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := R) (A := A)
    (nonempty_basedHomotopyEquiv_iteratedSuspension X k) m
  have : DiscreteTopology (pointed X 0).right := discreteTopology_zero X
  have := relativeCohomology.subsingleton_iteratedSuspension_of_two_points R A
    (pointed X 0) (b := mk default fun j => j.elim0) eq_base_or_eq_mk_zero h
  exact e.toEquiv.subsingleton

/-- The cohomology of the wedge of no sphere, relative to its base point, vanishes. -/
theorem subsingleton_relativeCohomology_of_isEmpty (X : Type u) [IsEmpty X] (k m : ℕ) :
    Subsingleton (relativeCohomology R (Wedge X k) A {(base : Wedge X k)} m) :=
  haveI := subsingleton_of_isEmpty X k
  relativeCohomology.subsingleton_of_forall_mem R A (fun z => Subsingleton.elim z base) m

end Wedge

end BoxMap
