import Canon.CobordismSingularities.Structured.FreeBoundaryAction
import Canon.CobordismSingularities.Structured.OrthogonalSing
import Canon.CobordismSingularities.Structured.Suspension
import Canon.Lemmas.HigherCat.MonoidalFunAction

/-!
# The spaces of framed theories with values in a looping, with the action of the orthogonal group

Let `k + (d + 1) = n` and `C` be a `Γ`-object of `n`-uple simplicial spaces.  A framed theory of
dimension `d + 1` with values in the `k`-fold looping of `C` at the unit is a homotopy coherent map
to `C` out of the product of the framed bordisms with the cube of the looped directions, at the
unit on the boundary of the cube, and one with free boundary is such a map out of that product of
the bordisms with free boundary.  The groups `O(d + 1)` and `O(d)` act on the two through the
framings, compatibly along the inclusion of `O(d)` as the matrices fixing the inward direction.

## Main definitions

* `CobordismSingularities.framedLoopTheories k d e C`: the `O(d + 1)`-space of the framed theories.
* `CobordismSingularities.boundaryLoopTheories k d e C`: the `O(d)`-space of those with free boundary.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord

namespace CobordismSingularities

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n)

/-- The suspension of the framed bordisms, with an action of a group `G` through the framings. -/
noncomputable abbrev framedSuspensionOf {G : SSet.{0}} [GrpObj G]
    (A : SegalGamma ⥤ (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G :=
  cubeProductUnitOnBoundaryMod G k e (Functor.uncurry.obj A)

/-- The suspension of the framed bordisms with the action of `O(d)`. -/
noncomputable abbrev framedSuspension :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing d) :=
  framedSuspensionOf k d e (framedBlockMod d)

/-- The suspension of the bordisms with free boundary with the action of `O(d)`. -/
noncomputable abbrev boundarySuspension :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing d) :=
  cubeProductUnitOnBoundaryMod (orthogonalSing d) k e (Functor.uncurry.obj (halfIntervalEndMod d))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The homotopy coherent maps to `C` out of a diagram `F` with an action of `O(d)`, with the
action of `O(d)` by `(g • Z) M = Z (g⁻¹ • M)`. -/
noncomputable def theoriesWithAction
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing d)) :
    Mod SSet.{0} (orthogonalSing d) :=
  letI : ∀ x, ModObj (orthogonalSing d) ((F ⋙ Mod.forget _).obj x) := fun x => (F.obj x).mod
  haveI : ∀ x y (f : x ⟶ y), IsModHom (orthogonalSing d) ((F ⋙ Mod.forget _).map f) :=
    fun _ _ f => (F.map f).isModHom
  letI := coherentNat.modObj (orthogonalSing d) (F ⋙ Mod.forget _) (Functor.uncurry.obj C)
  ⟨coherentNat (F ⋙ Mod.forget _) (Functor.uncurry.obj C)⟩

/-- The space of framed theories of dimension `d + 1 = n - k` with values in the `k`-fold looping
at the unit of a `Γ`-object `C` of `n`-uple simplicial spaces, with its action of `O(d + 1)`: the
homotopy coherent maps to `C` out of the product of the framed bordisms with the `k`-cube, at the
unit on its boundary, on which the group acts through the framings by `(g • Z) M = Z (g⁻¹ • M)`.
Theories with free boundary see this action along the subgroup `O(d)` of the matrices that fix the
inward vector, the last.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: framed (d+1)-theories in Ω^k C with p.44's action of O(d+1); O(d) ⊆ O(d+1) fixes the last vector (k: source's k−1); written adjointly out of bordisms × k-cube, boundary at the unit; C any Γ-object, a default: the derived space where its levels are Kan, as for symmetric monoidal complete C. -/
noncomputable def framedLoopTheories : Mod SSet.{0} (orthogonalSing (d + 1)) :=
  theoriesWithAction (d + 1) C (framedSuspensionOf k d e (PBordFrGamma.mod (d + 1) (d + 1)))

/-- The space of framed theories of dimension `d + 1 = n - k` with free boundary and values in
the `k`-fold looping at the unit of `C`, with its action of `O(d)`: the homotopy coherent maps to
`C` out of the product with the `k`-cube, at the unit on its boundary, of the framed bordisms with
a collared free boundary, on which the group acts through the framings of both strata.  It is the
`O(d)`-space that stands for the arrows out of the unit as `framedLoopTheories` stands for the
objects: evaluation at the half-interval is `evalLoopHalfInterval`, and restriction to empty free
boundary, `loopTheoriesRestriction`, commutes with the actions.  The group `O(d)` acts as `O(d + 1)`
does on objects, and the arrows into other objects reduce to those out of the unit (Remark 4.3.14).
For `C` with duals that evaluation is an equivariant weak equivalence to the 1-morphisms out of the
unit with their action of `O(d)`: `FurtherNotions.BoundaryLoopTheories.exists_arrowAction`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: free-boundary theories of Example 4.3.22 (p.104: framed) in Ω^k C (k: source's k−1), adjointly as for F; O(d) acts through framings, inward vector fixed; stands for the arrows 1 → h, equal to them for C with duals by theorem, not by definition; C any Γ-object, a default: derived if levels Kan. -/
noncomputable def boundaryLoopTheories : Mod SSet.{0} (orthogonalSing d) :=
  theoriesWithAction d C (boundarySuspension k d e)

/-- `O(d)` acts on the values of the suspension of the framed bordisms. -/
noncomputable instance framedSuspensionModObj (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj (orthogonalSing d) ((framedSuspension k d e ⋙ Mod.forget _).obj x) :=
  ((framedSuspension k d e).obj x).mod

/-- The structure maps of the suspension of the framed bordisms are equivariant. -/
instance isModHom_framedSuspension (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y) :
    IsModHom (orthogonalSing d) ((framedSuspension k d e ⋙ Mod.forget _).map f) :=
  ((framedSuspension k d e).map f).isModHom

/-- `O(d)` acts on the values of the suspension of the bordisms with free boundary. -/
noncomputable instance boundarySuspensionModObj (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj (orthogonalSing d) ((boundarySuspension k d e ⋙ Mod.forget _).obj x) :=
  ((boundarySuspension k d e).obj x).mod

/-- The structure maps of the suspension of the bordisms with free boundary are equivariant. -/
instance isModHom_boundarySuspension (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (f : x ⟶ y) :
    IsModHom (orthogonalSing d) ((boundarySuspension k d e ⋙ Mod.forget _).map f) :=
  ((boundarySuspension k d e).map f).isModHom

/-- `O(d)` acts on the framed theories through the matrices that fix the last vector. -/
noncomputable instance framedLoopTheoriesModObj :
    ModObj (orthogonalSing d) (framedLoopTheories k d e C).X :=
  (theoriesWithAction d C (framedSuspension k d e)).mod

end CobordismSingularities
