import Canon.CobordismLow.Structured.Proofs.Assembly.OverBase
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Orbits
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.OrbitsOver

/-!
# The comparison for a class of labelled bordisms over parts of the base

For a principal bundle `π : P → X` the orbits of a class of labelled bordisms and points over a
subset of `X` map to the bordisms with classes which satisfy the condition and lie over the
subset.  The locality of these comparisons glues along two open sets, given excision on the
bordisms with classes, and passes to the whole base from a family absorbing the compact sets.

## Main definitions

* `CobordismProgram.labelBase π`: the base point of a point and a label.
* `CobordismProgram.classesOverSub hC hπ S`: the bordisms with classes over a subset.
* `CobordismProgram.labelledOrbitsOver`, `classOverMap`: the comparison over a subset.

## Main results

* `CobordismProgram.isLocal_classOverMap_cover`: gluing.
* `CobordismProgram.isLocal_classWholeMap_of_family`: the whole base.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismGeneral
open CobordismLow.Opens (fieldBord valueSub)

noncomputable section

namespace CobordismProgram

attribute [local instance] labelledModObj labelledIsModHom

variable {n : ℕ} {L P X : Type} [TopologicalSpace L] [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]

variable (L) in
/-- The point of the base under a point and a label. -/
def labelBase (π : C(P, X)) : C(P × L, X) :=
  π.comp ⟨Prod.fst, continuous_fst⟩

variable {π : C(P, X)} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] in
include hπ in
/-- It is invariant. -/
theorem labelBase_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : P × L) :
    labelBase L π (g • z) = labelBase L π z :=
  hπ g z.1

variable {R : FrameCondition n L} (hR : IsRotationStable R)
  (hF : Tower.IsPointProperty (frameProperty R))
  (hC : Tower.IsPointProperty (classProperty (P := P) R))

/-- The bordisms with classes satisfying the condition and lying over a subset of the base. -/
def classesOverSub (S : Set X) : Local.Sub (fieldBord (labelledClassType (n := n) P L)) :=
  Local.Sub.inter (Tower.pointSub hC) (valuesOver (labelBase L π) (labelBase_smul hπ) S)

/-- Fewer lie over a smaller subset. -/
theorem classesOverSub_mono {S T : Set X} (h : S ⊆ T) :
    classesOverSub hπ hC S ≤ classesOverSub hπ hC T :=
  fun _ _ z hz ↦ ⟨hz.1, valuesOver_mono _ _ h z hz.2⟩

/-- Lying over an intersection is lying over both subsets. -/
theorem classesOverSub_inter (S T : Set X) :
    classesOverSub hπ hC (S ∩ T) =
      Local.Sub.inter (classesOverSub hπ hC S) (classesOverSub hπ hC T) :=
  le_antisymm (fun _ _ z h ↦ ⟨classesOverSub_mono hπ hC inter_subset_left z h,
    classesOverSub_mono hπ hC inter_subset_right z h⟩)
    fun _ _ _ h ↦ ⟨h.1.1, fun p ↦ ⟨h.1.2 p, h.2.2 p⟩⟩

/-- Those over two traces lie over the traced set. -/
theorem classesOverSub_cover_le (U V T : Set X) :
    Local.Sub.union (classesOverSub hπ hC (U ∩ T)) (classesOverSub hπ hC (V ∩ T)) ≤
      classesOverSub hπ hC T :=
  fun _ _ z h ↦ h.elim (classesOverSub_mono hπ hC inter_subset_right z)
    (classesOverSub_mono hπ hC inter_subset_right z)

variable (π) in
/-- The orbits of the class and points over a subcomplex of the simplices of the base. -/
def labelledOrbitsOver (T : (extComplex X).Subcomplex) : Local.Sub (labelledOrbits P hR hF) :=
  letI := frameSubModObj hR hF
  haveI := frameSubIsModHom hR hF
  orbitsOver (Tower.pointSub hF).toDiagram π T

/-- The orbits over a smaller subset are fewer. -/
theorem labelledOrbitsOver_mono {S T : Set X} (h : S ⊆ T) :
    labelledOrbitsOver π hR hF (extSub S) ≤ labelledOrbitsOver π hR hF (extSub T) := by
  rintro d l _ ⟨x, u, rfl, hu⟩
  exact ⟨x, u, rfl, fun s ↦ h (hu s)⟩

include hπ in
/-- The orbits over an intersection lie over both subsets. -/
theorem labelledOrbitsOver_inter (S T : Set X) :
    labelledOrbitsOver π hR hF (extSub (S ∩ T)) = Local.Sub.inter
      (labelledOrbitsOver π hR hF (extSub S)) (labelledOrbitsOver π hR hF (extSub T)) := by
  let _ := frameSubModObj hR hF
  have := frameSubIsModHom hR hF
  rw [extSub_inter]
  exact orbitsOver_inf _ hπ _ _

/-- The comparison keeps the part over a subset. -/
theorem mapsInto_labelledFieldMap (S : Set X) :
    Local.Sub.MapsInto (labelledFieldMap P hR hF) (labelledOrbitsOver π hR hF (extSub S))
      (classesOverSub hπ hC S) := by
  rintro d l _ ⟨x, u, rfl, hu⟩
  exact ⟨mem_pointSub_labelledFieldMap P hR hF hC _, fun p ↦ hu (stdToExt p.1.2)⟩

/-- The comparison over a subset of the base. -/
def classOverMap (S : Set X) :
    (labelledOrbitsOver π hR hF (extSub S)).toDiagram ⟶ (classesOverSub hπ hC S).toDiagram :=
  Local.Sub.restrictMap (labelledFieldMap P hR hF) _ _ (mapsInto_labelledFieldMap hπ hR hF hC S)

/-- **Two parts.** The comparison is local over the union of two parts when it is so over each
and over their intersection. -/
theorem isLocal_classOverMap_union (S T : Set X) (hS : Local.IsLocal (classOverMap hπ hR hF hC S))
    (hT : Local.IsLocal (classOverMap hπ hR hF hC T))
    (hST : Local.IsLocal (classOverMap hπ hR hF hC (S ∩ T))) :
    Local.IsLocal (Local.Sub.restrictMap (labelledFieldMap P hR hF)
      (Local.Sub.union (labelledOrbitsOver π hR hF (extSub S))
        (labelledOrbitsOver π hR hF (extSub T)))
      (Local.Sub.union (classesOverSub hπ hC S) (classesOverSub hπ hC T))
      fun z h ↦ h.imp (mapsInto_labelledFieldMap hπ hR hF hC S z)
        (mapsInto_labelledFieldMap hπ hR hF hC T z)) := by
  have e := labelledOrbitsOver_inter hπ hR hF S T
  refine Local.Sub.isLocal_restrictMap_union _ _ _ hS hT ?_
  have key : ∀ (a : Local.Sub (labelledOrbits P hR hF))
      (b : Local.Sub (fieldBord (labelledClassType (n := n) P L)))
      (h : Local.Sub.MapsInto (labelledFieldMap P hR hF) a b) {a' b'}
      (h' : Local.Sub.MapsInto (labelledFieldMap P hR hF) a' b'), a = a' → b = b' →
      Local.IsLocal (Local.Sub.restrictMap (labelledFieldMap P hR hF) a b h) →
      Local.IsLocal (Local.Sub.restrictMap (labelledFieldMap P hR hF) a' b' h') := by
    rintro a b h a' b' h' rfl rfl hl
    exact hl
  exact key _ _ _ _ e (classesOverSub_inter hπ hC S T) hST

/-- **Gluing over two open sets.** The comparison is local over `T` when it is over the traces of
two open sets covering `T` and of their intersection, and excision holds for the bordisms. -/
theorem isLocal_classOverMap_cover (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V) (hT : T ⊆ U ∪ V)
    (hUT : Local.IsLocal (classOverMap hπ hR hF hC (U ∩ T)))
    (hVT : Local.IsLocal (classOverMap hπ hR hF hC (V ∩ T)))
    (hUVT : Local.IsLocal (classOverMap hπ hR hF hC (U ∩ V ∩ T)))
    (hex : Local.IsLocal (Local.Sub.homOfLE (classesOverSub_cover_le hπ hC U V T))) :
    Local.IsLocal (classOverMap hπ hR hF hC T) := by
  let _ := frameSubModObj hR hF
  have := frameSubIsModHom hR hF
  have hle : Local.Sub.union (labelledOrbitsOver π hR hF (extSub (U ∩ T)))
      (labelledOrbitsOver π hR hF (extSub (V ∩ T))) ≤ labelledOrbitsOver π hR hF (extSub T) :=
    fun _ _ z hz ↦ hz.elim (labelledOrbitsOver_mono hR hF inter_subset_right z)
      (labelledOrbitsOver_mono hR hF inter_subset_right z)
  rw [Set.inter_inter_distrib_right] at hUVT
  exact Local.Sub.isLocal_restrictMap_of_homOfLE (labelledFieldMap P hR hF) hle
    (classesOverSub_cover_le hπ hC U V T) _ (mapsInto_labelledFieldMap hπ hR hF hC T)
    (isLocal_orbitsOver_cover (Tower.pointSub hF).toDiagram h hU hV hT hle) hex
    (isLocal_classOverMap_union hπ hR hF hC _ _ hUT hVT hUVT)

/-- **The whole base.** The comparison is local when it is local over the members of a
well-founded family closed under intersections which absorbs the compact sets and the bordisms
over the members include locally in all those satisfying the condition. -/
theorem isLocal_classWholeMap_of_family
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    {ι : Type} [SemilatticeInf ι] [WellFoundedLT ι] [Nonempty ι] (W : ι → Set X)
    (hmono : Monotone W) (hinf : ∀ K K', W K ∩ W K' ⊆ W (K ⊓ K')) (hdir : Directed (· ⊆ ·) W)
    (hcompact : ∀ C : Set X, IsCompact C → ∃ K, C ⊆ W K)
    (hloc : ∀ K, Local.IsLocal (classOverMap hπ hR hF hC (W K)))
    (hle : Local.Sub.iUnion (fun K ↦ classesOverSub hπ hC (W K)) ≤ Tower.pointSub hC)
    (hfields : Local.IsLocal (Local.Sub.homOfLE hle)) :
    Local.IsLocal (classWholeMap hR hF hC) := by
  let _ := frameSubModObj hR hF
  have := frameSubIsModHom hR hF
  have hab : Local.Sub.MapsInto (labelledFieldMap P hR hF)
      (Local.Sub.iUnion fun K ↦ labelledOrbitsOver π hR hF (extSub (W K)))
      (Local.Sub.iUnion fun K ↦ classesOverSub hπ hC (W K)) := fun z ⟨K, hK⟩ ↦
    ⟨K, mapsInto_labelledFieldMap hπ hR hF hC _ z hK⟩
  have hu := Local.Sub.isLocal_restrictMap_of_family (φ := labelledFieldMap P hR hF)
    (s := fun K ↦ labelledOrbitsOver π hR hF (extSub (W K)))
    (t := fun K ↦ classesOverSub hπ hC (W K))
    (fun _ _ hK ↦ labelledOrbitsOver_mono hR hF (hmono hK))
    (fun _ _ hK ↦ classesOverSub_mono hπ hC (hmono hK))
    (fun K K' ↦ by
      rw [← labelledOrbitsOver_inter hπ hR hF]
      exact labelledOrbitsOver_mono hR hF (hinf K K'))
    (fun K K' ↦ by
      rw [← classesOverSub_inter]
      exact classesOverSub_mono hπ hC (hinf K K'))
    (fun K ↦ mapsInto_labelledFieldMap hπ hR hF hC (W K)) hloc hab
    (fun K _ _ z hz ↦ ⟨K, hz⟩) (fun K _ _ z hz ↦ ⟨K, hz⟩) (fun _ hz ↦ hz) fun _ hz ↦ hz
  exact Local.IsLocal.of_square (u := (Local.Sub.iUnion fun K ↦
    labelledOrbitsOver π hR hF (extSub (W K))).ι) (v := Local.Sub.homOfLE hle) rfl
    (isLocal_orbitsOver_exhaust (Tower.pointSub hF).toDiagram h W hdir hcompact) hfields hu

end CobordismProgram
