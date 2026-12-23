import Canon.Geometry.Manifold.FlatConnection.Correspondence
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for the correspondence of flat connections induced by a surface

The action of the gauge group and the restriction to the boundary circles, on the standard
surfaces: the disc, the cylinder, the pair of pants in both directions, the surfaces with one
boundary circle, the sphere; then surfaces with several components and the empty surface; the
independence of the choice of paths and of the order of the boundary circles; and instances at the
circle group and at the symmetric group on three letters, which are compact Lie groups.
-/

namespace FlatConnection.CorrespondenceSanity

open scoped commutatorElement Manifold
open Equiv

variable {G : Type*} [Group G]

section Gauge

variable {ι : Type*} [DecidableEq ι] (g : ι → ℕ) {p q : ℕ} (cin : Fin p → ι) (cout : Fin q → ι)

/-- The gauge transformations act on the holonomy data, the trivial one as the identity and a
product as the composite, and the restriction to the boundary intertwines this action with the
conjugation by the values at the base points of the circles. -/
theorem smul_boundaryRestriction (k k' : (ι → G) × (Fin p → G) × (Fin q → G))
    (x : SurfaceHolonomy G g cin cout) :
    (1 : (ι → G) × (Fin p → G) × (Fin q → G)) • x = x ∧ (k * k') • x = k • k' • x ∧
      boundaryRestriction G g cin cout (k • x) =
        ConjAct.toConjAct k.2 • boundaryRestriction G g cin cout x :=
  ⟨one_smul _ x, mul_smul k k' x, map_smulₛₗ (boundaryRestriction G g cin cout) k x⟩

/-- Equivariance, spelled out: a gauge transformation conjugates the holonomy of each boundary
circle by its value at the base point of that circle; its values at the base points of the
components do not matter. -/
theorem boundaryRestriction_smul (k : (ι → G) × (Fin p → G) × (Fin q → G))
    (x : SurfaceHolonomy G g cin cout) :
    (∀ j, (boundaryRestriction G g cin cout (k • x)).1 j =
        k.2.1 j * (boundaryRestriction G g cin cout x).1 j * (k.2.1 j)⁻¹) ∧
      ∀ j, (boundaryRestriction G g cin cout (k • x)).2 j =
        k.2.2 j * (boundaryRestriction G g cin cout x).2 j * (k.2.2 j)⁻¹ := by
  have h := map_smulₛₗ (boundaryRestriction G g cin cout) k x
  exact ⟨fun j => congrFun (congrArg Prod.fst h) j, fun j => congrFun (congrArg Prod.snd h) j⟩

/-- A gauge transformation that is trivial at the base points of the boundary circles does not
change the restriction to the boundary. -/
theorem boundaryRestriction_smul_of_eq_one (k : ι → G) (x : SurfaceHolonomy G g cin cout) :
    boundaryRestriction G g cin cout ((k, (1 : Fin p → G), (1 : Fin q → G)) • x) =
      boundaryRestriction G g cin cout x := by
  obtain ⟨h₁, h₂⟩ := boundaryRestriction_smul g cin cout (k, 1, 1) x
  exact Prod.ext (funext fun j => by simpa using h₁ j) (funext fun j => by simpa using h₂ j)

/-- Gauge fixing: the gauge transformation whose value at the base point of each circle is the
transport to that circle, and which is trivial at the base points of the components, makes every
transport trivial; the boundary holonomies of the result are its loops around the circles.  This
recovers the presentation with a single base point on each component. -/
theorem transport_smul_eq_one (x : SurfaceHolonomy G g cin cout) :
    (((1 : ι → G), x.transportIn, x.transportOut) • x).transportIn = 1 ∧
      (((1 : ι → G), x.transportIn, x.transportOut) • x).transportOut = 1 ∧
      boundaryRestriction G g cin cout (((1 : ι → G), x.transportIn, x.transportOut) • x) =
        (x.incoming, x.outgoing) := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, ?_⟩
  · simp [SurfaceHolonomy.smul_transportIn]
  · simp [SurfaceHolonomy.smul_transportOut]
  · obtain ⟨h₁, h₂⟩ := boundaryRestriction_smul g cin cout
      ((1 : ι → G), x.transportIn, x.transportOut) x
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · rw [h₁ j]
      simp [boundaryRestriction_apply, mul_assoc]
    · rw [h₂ j]
      simp [boundaryRestriction_apply, mul_assoc]

/-- A gauge transformation with the same value `a` at every base point conjugates every boundary
holonomy by `a`: with a single base point the group `G` acts by simultaneous conjugation. -/
theorem boundaryRestriction_const_smul (a : G) (x : SurfaceHolonomy G g cin cout) :
    boundaryRestriction G g cin cout
        (((fun _ => a : ι → G), (fun _ => a : Fin p → G), (fun _ => a : Fin q → G)) • x) =
      (fun j => a * (boundaryRestriction G g cin cout x).1 j * a⁻¹,
        fun j => a * (boundaryRestriction G g cin cout x).2 j * a⁻¹) := by
  obtain ⟨h₁, h₂⟩ := boundaryRestriction_smul g cin cout
    ((fun _ => a : ι → G), (fun _ => a : Fin p → G), (fun _ => a : Fin q → G)) x
  exact Prod.ext (funext h₁) (funext h₂)

end Gauge

section Connected

/-- On a connected surface every boundary circle lies on the one component, and the relation is
`∏ ⁅aᵢ, bᵢ⁆ * ∏ xⱼ⁻¹ * ∏ yⱼ = 1` over all handles, all incoming and all outgoing circles. -/
theorem componentRelator_connected (g : ℕ) {p q : ℕ} (h : Unit → Fin g → Fin 2 → G)
    (x : Fin p → G) (y : Fin q → G) :
    componentRelator (fun _ : Unit => g) (fun _ : Fin p => ()) (fun _ : Fin q => ()) h x y () =
      (List.ofFn fun i => ⁅h () i 0, h () i 1⁆).prod * (List.ofFn fun j => (x j)⁻¹).prod *
        (List.ofFn y).prod := by
  simp [componentRelator, List.ofFn_eq_map]

/-- The loop around the outgoing circle of a pair of pants is the product of the loops around
its incoming circles. -/
theorem outgoing_pants
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 2 => ()) (fun _ : Fin 1 => ())) :
    x.outgoing 0 = x.incoming 1 * x.incoming 0 := by
  have h := x.relation ()
  rw [componentRelator_connected] at h
  simp [List.ofFn_succ] at h
  rw [mul_assoc, inv_mul_eq_one, eq_inv_mul_iff_mul_eq] at h
  exact h.symm

end Connected

section Disc

/-- The disc with outgoing boundary: the loop around the boundary is trivial, and so is the
holonomy of the boundary circle. -/
theorem outgoing_disc
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 0 => ()) (fun _ : Fin 1 => ())) :
    x.outgoing 0 = 1 ∧ (boundaryRestriction G _ _ _ x).2 0 = 1 := by
  have h := x.relation ()
  rw [componentRelator_connected] at h
  simp [List.ofFn_succ] at h
  exact ⟨h, by simp [boundaryRestriction_apply, h]⟩

/-- The disc with incoming boundary: the holonomy of the boundary circle is trivial. -/
theorem incoming_disc
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 1 => ()) (fun _ : Fin 0 => ())) :
    x.incoming 0 = 1 ∧ (boundaryRestriction G _ _ _ x).1 0 = 1 := by
  have h := x.relation ()
  rw [componentRelator_connected] at h
  simp [List.ofFn_succ] at h
  exact ⟨h, by simp [boundaryRestriction_apply, h]⟩

end Disc

section Cylinder

/-- The cylinder: the two boundary loops agree, and the holonomy of the outgoing circle is the
conjugate of that of the incoming circle by the transport from one base point to the other. -/
theorem outgoing_cylinder
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 1 => ()) (fun _ : Fin 1 => ())) :
    x.outgoing 0 = x.incoming 0 ∧
      (boundaryRestriction G _ _ _ x).2 0 =
        ((x.transportIn 0)⁻¹ * x.transportOut 0)⁻¹ * (boundaryRestriction G _ _ _ x).1 0 *
          ((x.transportIn 0)⁻¹ * x.transportOut 0) := by
  have h := x.relation ()
  rw [componentRelator_connected] at h
  simp [List.ofFn_succ] at h
  have h' : x.outgoing 0 = x.incoming 0 := (inv_mul_eq_one.1 h).symm
  exact ⟨h', by simp [boundaryRestriction_apply, h', mul_assoc]⟩

/-- The cylinder induces the identity correspondence: every holonomy `h` of the incoming circle
occurs, with every conjugate `s⁻¹ * h * s` of it on the outgoing circle. -/
theorem exists_cylinder (h s : G) :
    ∃ x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 1 => ()) (fun _ : Fin 1 => ()),
      boundaryRestriction G _ _ _ x = (fun _ => h, fun _ => s⁻¹ * h * s) :=
  ⟨SurfaceHolonomy.mk (handle := fun _ i => i.elim0) (incoming := fun _ => h)
      (outgoing := fun _ => h) (transportIn := fun _ => 1) (transportOut := fun _ => s)
      (relation := fun _ => by rw [componentRelator_connected]; simp [List.ofFn_succ]),
    by simp [boundaryRestriction_apply]⟩

/-- The choice of the path to the outgoing circle of a cylinder is immaterial: another path
differs by a loop, a power of the generating loop; the transport is multiplied by that power, and
the restriction to the boundary is the same. -/
theorem exists_wind_cylinder
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 1 => ()) (fun _ : Fin 1 => ()))
    (n : ℤ) :
    ∃ x' : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 1 => ()) (fun _ : Fin 1 => ()),
      x'.transportOut 0 = x.incoming 0 ^ n * x.transportOut 0 ∧
        boundaryRestriction G _ _ _ x' = boundaryRestriction G _ _ _ x :=
  ⟨SurfaceHolonomy.mk (handle := x.handle) (incoming := x.incoming) (outgoing := x.outgoing)
      (transportIn := x.transportIn) (transportOut := fun j => x.incoming 0 ^ n * x.transportOut j)
      (relation := x.relation),
    rfl, by
      refine Prod.ext rfl (funext fun j => ?_)
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have h := (outgoing_cylinder x).1
      simp only [boundaryRestriction_apply, SurfaceHolonomy.outgoing_mk,
        SurfaceHolonomy.transportOut_mk, h, mul_inv_rev, mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, ← zpow_neg, ← zpow_add_one, ← zpow_add]
      simp⟩

end Cylinder

section Pants

/-- The pair of pants with two incoming circles and one outgoing circle: the holonomy of the
outgoing circle, carried back to the base point of the surface, is the product of those of the
incoming circles. -/
theorem boundaryRestriction_pants
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 2 => ()) (fun _ : Fin 1 => ())) :
    x.transportOut 0 * (boundaryRestriction G _ _ _ x).2 0 * (x.transportOut 0)⁻¹ =
      x.transportIn 1 * (boundaryRestriction G _ _ _ x).1 1 * (x.transportIn 1)⁻¹ *
        (x.transportIn 0 * (boundaryRestriction G _ _ _ x).1 0 * (x.transportIn 0)⁻¹) := by
  simp [boundaryRestriction_apply, outgoing_pants x, mul_assoc]

/-- The pair of pants induces the multiplication of `G`: every pair `(a, b)` of holonomies of the
incoming circles occurs, with the product `b * a` on the outgoing circle. -/
theorem exists_pants (a b : G) :
    ∃ x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 2 => ()) (fun _ : Fin 1 => ()),
      boundaryRestriction G _ _ _ x = (![a, b], ![b * a]) :=
  ⟨SurfaceHolonomy.mk (handle := fun _ i => i.elim0) (incoming := ![a, b])
      (outgoing := ![b * a]) (transportIn := fun _ => 1) (transportOut := fun _ => 1)
      (relation := fun _ => by
        rw [componentRelator_connected]; simp [List.ofFn_succ, mul_assoc]),
    by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · fin_cases j <;> simp [boundaryRestriction_apply]
      · fin_cases j; simp [boundaryRestriction_apply]⟩

/-- The pair of pants with one incoming circle and two outgoing circles: the holonomy of the
incoming circle, carried back to the base point of the surface, is the product of those of the
outgoing circles. -/
theorem boundaryRestriction_copants
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 1 => ()) (fun _ : Fin 2 => ())) :
    x.transportIn 0 * (boundaryRestriction G _ _ _ x).1 0 * (x.transportIn 0)⁻¹ =
      x.transportOut 0 * (boundaryRestriction G _ _ _ x).2 0 * (x.transportOut 0)⁻¹ *
        (x.transportOut 1 * (boundaryRestriction G _ _ _ x).2 1 * (x.transportOut 1)⁻¹) := by
  have h := x.relation ()
  rw [componentRelator_connected] at h
  simp [List.ofFn_succ] at h
  simp [boundaryRestriction_apply, inv_mul_eq_one.1 h, mul_assoc]

/-- The order of the two incoming circles of a pair of pants is immaterial: exchanging them, with
the second loop carried across the first, gives holonomy data with the two incoming holonomies
exchanged and the same outgoing holonomy. -/
theorem exists_swap_pants
    (x : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 2 => ()) (fun _ : Fin 1 => ())) :
    ∃ x' : SurfaceHolonomy G (fun _ : Unit => 0) (fun _ : Fin 2 => ()) (fun _ : Fin 1 => ()),
      (boundaryRestriction G _ _ _ x').1 0 = (boundaryRestriction G _ _ _ x).1 1 ∧
        (boundaryRestriction G _ _ _ x').1 1 = (boundaryRestriction G _ _ _ x).1 0 ∧
        (boundaryRestriction G _ _ _ x').2 = (boundaryRestriction G _ _ _ x).2 :=
  ⟨SurfaceHolonomy.mk (handle := x.handle)
      (incoming := ![x.incoming 1, x.incoming 1 * x.incoming 0 * (x.incoming 1)⁻¹])
      (outgoing := x.outgoing) (transportIn := ![x.transportIn 1, x.incoming 1 * x.transportIn 0])
      (transportOut := x.transportOut)
      (relation := fun _ => by
        rw [componentRelator_connected]
        have h := outgoing_pants x
        simp [List.ofFn_succ, mul_assoc, h]),
    by simp [boundaryRestriction_apply], by simp [boundaryRestriction_apply, mul_assoc], rfl⟩

end Pants

section OneBoundaryCircle

/-- The torus with one outgoing boundary circle: the holonomy of the boundary circle, carried
back to the base point of the surface, is the inverse of the commutator of the two handle
loops. -/
theorem boundaryRestriction_oneHoledTorus
    (x : SurfaceHolonomy G (fun _ : Unit => 1) (fun _ : Fin 0 => ()) (fun _ : Fin 1 => ())) :
    x.transportOut 0 * (boundaryRestriction G _ _ _ x).2 0 * (x.transportOut 0)⁻¹ =
      ⁅x.handle () 0 0, x.handle () 0 1⁆⁻¹ := by
  have h := x.relation ()
  rw [componentRelator_connected] at h
  simp [List.ofFn_succ] at h
  rw [boundaryRestriction_apply, ← eq_inv_of_mul_eq_one_right h]
  group

/-- The surface of genus `g` with one outgoing boundary circle: the holonomy of the boundary
circle, carried back to the base point, is the inverse of the value of the surface relator
`FlatConnection.surfaceWord g` on the handle loops. -/
theorem boundaryRestriction_oneHoled (g : ℕ)
    (x : SurfaceHolonomy G (fun _ : Unit => g) (fun _ : Fin 0 => ()) (fun _ : Fin 1 => ())) :
    x.transportOut 0 * (boundaryRestriction G _ _ _ x).2 0 * (x.transportOut 0)⁻¹ =
      (FreeGroup.lift (fun z : Fin g × Fin 2 => x.handle () z.1 z.2)
        (FreeGroup.mk (surfaceWord g)))⁻¹ := by
  have key : FreeGroup.lift (fun z : Fin g × Fin 2 => x.handle () z.1 z.2)
      (FreeGroup.mk (surfaceWord g)) =
      ((List.finRange g).map fun i => ⁅x.handle () i 0, x.handle () i 1⁆).prod := by
    rw [FreeGroup.lift_mk, surfaceWord]
    induction List.finRange g with
    | nil => rfl
    | cons i l ih => simp [ih, commutatorElement_def, mul_assoc]
  have h := x.relation ()
  rw [componentRelator_connected, List.ofFn_eq_map, ← key] at h
  simp only [List.ofFn_zero, List.prod_nil, mul_one, List.ofFn_succ, List.prod_cons] at h
  rw [boundaryRestriction_apply, ← eq_inv_of_mul_eq_one_right h]
  group

end OneBoundaryCircle

section Closed

/-- The sphere has exactly one flat connection up to the choices: the restriction to its empty
boundary is a bijection onto the one-point type. -/
theorem bijective_boundaryRestriction_sphere :
    Function.Bijective
      (boundaryRestriction G (fun _ : Unit => 0) (fun _ : Fin 0 => ()) (fun _ : Fin 0 => ())) := by
  refine ⟨fun x y _ => ?_, fun y => ⟨SurfaceHolonomy.mk (handle := fun _ i => i.elim0)
    (incoming := fun j => j.elim0) (outgoing := fun j => j.elim0)
    (transportIn := fun j => j.elim0) (transportOut := fun j => j.elim0)
    (relation := fun _ => by rw [componentRelator_connected]; simp), Subsingleton.elim _ _⟩⟩
  ext c i
  · exact i.elim0
  all_goals exact Fin.elim0 ‹_›

/-- The closed torus has more: the restriction to its empty boundary is not injective as soon as
`G` has two elements, since both `(1, 1)` and `(a, 1)` are pairs of commuting handle loops. -/
theorem not_injective_boundaryRestriction_torus (a : G) (ha : a ≠ 1) :
    ¬ Function.Injective
      (boundaryRestriction G (fun _ : Unit => 1) (fun _ : Fin 0 => ()) (fun _ : Fin 0 => ())) := by
  intro hinj
  have h := hinj (a₁ := SurfaceHolonomy.mk (handle := fun _ _ => ![a, 1])
    (incoming := fun j => j.elim0) (outgoing := fun j => j.elim0)
    (transportIn := fun j => j.elim0) (transportOut := fun j => j.elim0)
    (relation := fun _ => by rw [componentRelator_connected]; simp [List.ofFn_succ]))
    (a₂ := SurfaceHolonomy.mk (handle := fun _ _ => ![1, 1])
    (incoming := fun j => j.elim0) (outgoing := fun j => j.elim0)
    (transportIn := fun j => j.elim0) (transportOut := fun j => j.elim0)
    (relation := fun _ => by rw [componentRelator_connected]; simp [List.ofFn_succ]))
    (Subsingleton.elim _ _)
  have h' := congrArg (fun x => SurfaceHolonomy.handle x () 0 0) h
  exact ha (by simpa using h')

end Closed

section Components

/-- Two discs, one with incoming and one with outgoing boundary: each boundary holonomy is
trivial by itself, whereas on the cylinder, which is connected, the two are only conjugate. -/
theorem boundaryRestriction_twoDiscs
    (x : SurfaceHolonomy G (fun _ : Fin 2 => 0) (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)) :
    (boundaryRestriction G _ _ _ x).1 0 = 1 ∧ (boundaryRestriction G _ _ _ x).2 0 = 1 := by
  have h₀ := x.relation 0
  have h₁ := x.relation 1
  simp [componentRelator, List.finRange_succ] at h₀ h₁
  simp [boundaryRestriction_apply, h₀, h₁]

/-- A closed torus together with a torus with one outgoing boundary circle: the handle loops of
the closed component commute, and the boundary holonomy is the inverse commutator of the handle
loops of the other component; the loops of different components are not related. -/
theorem boundaryRestriction_torus_sum_oneHoledTorus
    (x : SurfaceHolonomy G (fun _ : Fin 2 => 1) (fun j : Fin 0 => j.elim0) (fun _ : Fin 1 => 1)) :
    Commute (x.handle 0 0 0) (x.handle 0 0 1) ∧
      x.transportOut 0 * (boundaryRestriction G _ _ _ x).2 0 * (x.transportOut 0)⁻¹ =
        ⁅x.handle 1 0 0, x.handle 1 0 1⁆⁻¹ := by
  have h₀ := x.relation 0
  have h₁ := x.relation 1
  simp [componentRelator, List.finRange_succ, List.ofFn_succ] at h₀ h₁
  refine ⟨commutatorElement_eq_one_iff_commute.1 h₀, ?_⟩
  rw [boundaryRestriction_apply, ← eq_inv_of_mul_eq_one_right h₁]
  group

/-- Two cylinders: on each of the two components the holonomy of the outgoing circle is the
conjugate of that of the incoming circle by the transport between their base points. -/
theorem boundaryRestriction_twoCylinders
    (x : SurfaceHolonomy G (fun _ : Fin 2 => 0) (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2))
    (j : Fin 2) :
    (boundaryRestriction G _ _ _ x).2 j =
      ((x.transportIn j)⁻¹ * x.transportOut j)⁻¹ * (boundaryRestriction G _ _ _ x).1 j *
        ((x.transportIn j)⁻¹ * x.transportOut j) := by
  have h := x.relation j
  have h' : x.outgoing j = x.incoming j := by
    fin_cases j <;> simp [componentRelator, List.finRange_succ] at h <;>
      exact (inv_mul_eq_one.1 h).symm
  simp [boundaryRestriction_apply, h', mul_assoc]

/-- Two cylinders induce the identity correspondence on pairs: the holonomies on the two
components are independent of each other. -/
theorem exists_twoCylinders (a b : G) :
    ∃ x : SurfaceHolonomy G (fun _ : Fin 2 => 0) (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2),
      boundaryRestriction G _ _ _ x = (![a, b], ![a, b]) :=
  ⟨SurfaceHolonomy.mk (handle := fun _ i => i.elim0) (incoming := ![a, b]) (outgoing := ![a, b])
      (transportIn := fun _ => 1) (transportOut := fun _ => 1)
      (relation := fun c => by fin_cases c <;> simp [componentRelator, List.finRange_succ]),
    by simp [boundaryRestriction_apply]⟩

/-- The components matter: on the connected surface of genus zero with two incoming and two
outgoing circles the holonomy of the first outgoing circle need not be conjugate to that of the
first incoming circle, as it is on two cylinders. -/
theorem exists_fourHoledSphere_not_isConj :
    ∃ x : SurfaceHolonomy (Perm (Fin 3)) (fun _ : Unit => 0) (fun _ : Fin 2 => ())
        (fun _ : Fin 2 => ()),
      ¬ IsConj ((boundaryRestriction (Perm (Fin 3)) _ _ _ x).1 0)
        ((boundaryRestriction (Perm (Fin 3)) _ _ _ x).2 0) :=
  ⟨SurfaceHolonomy.mk (handle := fun _ i => i.elim0) (incoming := ![swap 0 1, 1])
      (outgoing := ![1, swap 0 1]) (transportIn := fun _ => 1) (transportOut := fun _ => 1)
      (relation := fun _ => by rw [componentRelator_connected]; simp [List.ofFn_succ]),
    by simp [boundaryRestriction_apply, isConj_iff]⟩

/-- The empty surface has exactly one holonomy datum: it induces the trivial correspondence, the
restriction being a bijection onto the one-point type. -/
theorem bijective_boundaryRestriction_empty :
    Function.Bijective (boundaryRestriction G (fun _ : Empty => 0) (fun j : Fin 0 => j.elim0)
      (fun j : Fin 0 => j.elim0)) := by
  refine ⟨fun x y _ => ?_, fun y => ⟨SurfaceHolonomy.mk (handle := fun c => c.elim)
    (incoming := fun j => j.elim0) (outgoing := fun j => j.elim0)
    (transportIn := fun j => j.elim0) (transportOut := fun j => j.elim0)
    (relation := fun c => c.elim), Subsingleton.elim _ _⟩⟩
  ext c
  · exact c.elim
  all_goals exact Fin.elim0 ‹_›

end Components

section Instances

/-- At the circle group, a compact Lie group: the pair of pants sends the holonomies of its two
incoming circles to their product, whatever the transports. -/
theorem boundaryRestriction_pants_circle
    (x : SurfaceHolonomy Circle (fun _ : Unit => 0) (fun _ : Fin 2 => ()) (fun _ : Fin 1 => ())) :
    CompactSpace Circle ∧ LieGroup (𝓡 1) ⊤ Circle ∧
      (boundaryRestriction Circle _ _ _ x).2 0 =
        (boundaryRestriction Circle _ _ _ x).1 0 * (boundaryRestriction Circle _ _ _ x).1 1 := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  simp [boundaryRestriction_apply, outgoing_pants x, mul_comm]

/-- At the symmetric group on three letters, a compact Lie group of dimension zero: the torus
with one hole has a flat connection whose boundary holonomy is a three-cycle. -/
theorem exists_oneHoledTorus_perm :
    ∃ x : SurfaceHolonomy (Perm (Fin 3)) (fun _ : Unit => 1) (fun _ : Fin 0 => ())
        (fun _ : Fin 1 => ()),
      (boundaryRestriction (Perm (Fin 3)) _ _ _ x).2 0 = swap 1 2 * swap 0 1 :=
  ⟨SurfaceHolonomy.mk (handle := fun _ _ => ![swap 1 2, swap 0 1])
      (incoming := fun j => j.elim0) (outgoing := fun _ => swap 1 2 * swap 0 1)
      (transportIn := fun j => j.elim0) (transportOut := fun _ => 1)
      (relation := fun _ => by
        rw [componentRelator_connected]
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        decide),
    by simp [boundaryRestriction_apply]⟩

/-- Non-example: the boundary holonomy of a surface with one boundary circle is a product of
commutators up to conjugation and inversion, so it is an even permutation; a transposition is
never the boundary holonomy, in any genus. -/
theorem boundaryRestriction_oneHoled_ne_swap (g : ℕ)
    (x : SurfaceHolonomy (Perm (Fin 3)) (fun _ : Unit => g) (fun _ : Fin 0 => ())
      (fun _ : Fin 1 => ())) :
    (boundaryRestriction (Perm (Fin 3)) _ _ _ x).2 0 ≠ swap 0 1 := by
  have h := x.relation ()
  rw [componentRelator_connected] at h
  simp only [List.ofFn_zero, List.prod_nil, mul_one, List.ofFn_succ, List.prod_cons] at h
  have hs := congrArg Perm.sign h
  rw [map_mul, map_list_prod, List.map_ofFn, map_one] at hs
  have hcomm : (List.ofFn ((Perm.sign : Perm (Fin 3) →* ℤˣ) ∘ fun i =>
      ⁅x.handle () i 0, x.handle () i 1⁆)).prod = 1 := by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    have key : ∀ a b : ℤˣ, a * b * a⁻¹ * b⁻¹ = 1 := by decide
    simp only [Function.comp_apply, commutatorElement_def, map_mul, map_inv, key]
  rw [hcomm, one_mul] at hs
  intro hx
  rw [boundaryRestriction_apply] at hx
  have hs' := congrArg Perm.sign hx
  simp only [map_mul, map_inv, hs, mul_one, inv_mul_cancel,
    Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)] at hs'
  exact absurd hs' (by decide)

end Instances

end FlatConnection.CorrespondenceSanity
