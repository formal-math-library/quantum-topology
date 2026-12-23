import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOver

/-!
# The comparison of frames and fields over a part of the base

For an invariant map `π : P → X` a class of a point and vectors has a point of the base.  The map
from orbits of framed bordisms and points to bordisms with fields of classes keeps the part over
any subset of the base; the induction over a CW structure is about the locality of these parts.

## Main definitions

* `CobordismLow.classBase π hπ`: the point of the base of a class.
* `CobordismLow.valuesOver π hπ S`: the bordisms with classes over `S`.
* `CobordismLow.overMap π hπ S`: the comparison over `S`.

## Main results

* `CobordismLow.isLocal_overMap_union`: the parts over two subsets give their union.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set Canon.Bordism

noncomputable section

namespace CobordismLow

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (π : C(P, X))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)

/-- The point of the base of a class of a point and vectors. -/
def classBase : C((structureClassType n P).Value, X) where
  toFun := Quotient.lift (fun z ↦ π z.1) fun _ _ ⟨g, h, _⟩ ↦ (hπ g _).symm.trans (congrArg π h)
  continuous_toFun := (π.continuous.comp continuous_fst).quotient_lift _

/-- Linear maps keep the point of the base. -/
theorem classBase_map (L : Ambient n →ₗ[ℝ] Ambient n) (v : (structureClassType n P).Value) :
    classBase π hπ ((structureClassType n P).map L v) = classBase π hπ v := by
  induction v using Quotient.inductionOn
  rfl

/-- The bordisms with fields all of whose classes lie over a subset of the base. -/
def valuesOver (S : Set X) : Local.Sub (Opens.fieldBord (structureClassType n P)) :=
  Opens.valueSub (structureClassType n P) fun v ↦ classBase π hπ v ∈ S

/-- The bordisms over a smaller subset are fewer. -/
theorem valuesOver_mono {S T : Set X} (h : S ⊆ T) : valuesOver π hπ S ≤ valuesOver π hπ T :=
  fun _ _ _ hσ p ↦ h (hσ p)

/-- The bordisms over an intersection lie over both subsets. -/
theorem valuesOver_inter (S T : Set X) :
    valuesOver π hπ (S ∩ T) = Local.Sub.inter (valuesOver π hπ S) (valuesOver π hπ T) :=
  le_antisymm (fun _ _ z h ↦ ⟨valuesOver_mono π hπ inter_subset_left z h,
    valuesOver_mono π hπ inter_subset_right z h⟩) fun _ _ _ h p ↦ ⟨h.1 p, h.2 p⟩

/-- The comparison sends orbits over a subset to bordisms over it. -/
theorem mapsInto_frameFieldMap (S : Set X) :
    Local.Sub.MapsInto (frameFieldMap (n := n) P) (pointOrbitsOver π (extSub S))
      (valuesOver π hπ S) := by
  rintro d l _ ⟨x, u, rfl, hu⟩ p
  exact hu (stdToExt p.1.2)

/-- The comparison of frames and fields over a subset of the base. -/
def overMap (S : Set X) :
    (pointOrbitsOver (n := n) π (extSub S)).toDiagram ⟶ (valuesOver π hπ S).toDiagram :=
  Local.Sub.restrictMap (frameFieldMap P) _ _ (mapsInto_frameFieldMap π hπ S)

/-- **Two parts.** The comparison is local over `S ∪ T` as a map of unions when it is so over
`S`, over `T` and over their intersection. -/
theorem isLocal_overMap_union (S T : Set X) (hS : Local.IsLocal (overMap π hπ S))
    (hT : Local.IsLocal (overMap π hπ T)) (hST : Local.IsLocal (overMap π hπ (S ∩ T))) :
    Local.IsLocal (Local.Sub.restrictMap (frameFieldMap P)
      (Local.Sub.union (pointOrbitsOver π (extSub S)) (pointOrbitsOver π (extSub T)))
      (Local.Sub.union (valuesOver π hπ S) (valuesOver π hπ T))
      fun z h ↦ h.imp (mapsInto_frameFieldMap π hπ S z) (mapsInto_frameFieldMap π hπ T z)) := by
  have e : pointOrbitsOver (n := n) π (extSub (S ∩ T)) =
      Local.Sub.inter (pointOrbitsOver π (extSub S)) (pointOrbitsOver π (extSub T)) := by
    rw [extSub_inter, pointOrbitsOver_inf hπ]
  refine Local.Sub.isLocal_restrictMap_union _ _ _ hS hT ?_
  have key : ∀ (a : Local.Sub (pointOrbits (n := n) P))
      (b : Local.Sub (Opens.fieldBord (structureClassType n P)))
      (h : Local.Sub.MapsInto (frameFieldMap P) a b) {a' b'}
      (h' : Local.Sub.MapsInto (frameFieldMap P) a' b'), a = a' → b = b' →
      Local.IsLocal (Local.Sub.restrictMap (frameFieldMap P) a b h) →
      Local.IsLocal (Local.Sub.restrictMap (frameFieldMap P) a' b' h') := by
    rintro a b h a' b' h' rfl rfl hl
    exact hl
  exact key _ _ _ _ e (valuesOver_inter π hπ S T) hST

end CobordismLow
