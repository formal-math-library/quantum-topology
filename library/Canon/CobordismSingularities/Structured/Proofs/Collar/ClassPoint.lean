import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPairing

/-!
# Class configurations over the orthogonal group

The classes over the group itself are the values of configurations.  Under this a class
configuration is a configuration, its slice over the unit being the strata; when rotations
commute with the cones every configuration comes from one, so the two subdiagrams are isomorphic,
also without wall.

## Main definitions

* `CobordismSingularities.Collar.classValueMap`: the value of a class over the group.
* `CobordismSingularities.Collar.classPointMap`, `classLowerPointMap`: the maps of diagrams.

## Main results

* `CobordismSingularities.Collar.isConfig_mapValue_classValueMap`: class configurations give
  configurations.
* `CobordismSingularities.Collar.isIso_classPointMap`, `isIso_classLowerPointMap`: isomorphisms.
-/

open CategoryTheory MonoidalCategory Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord fieldBordMap fieldBordMap_injective value mapValue)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} (X : SingularityShape n (k + 1))

/-- The value of a class over the group. -/
def classValueMap :
    C((classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value, (configType X).Value) :=
  ⟨classPointHomeomorph, classPointHomeomorph.continuous⟩

variable {X}

/-- All values of configurations are admissible. -/
theorem isAdmissible_classValueMap (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (x : (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value)
    (_ : (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).IsAdmissible W x) :
    (configType X).IsAdmissible W (classValueMap X x) :=
  trivial

/-- The value of the class of `(v, g)` is `g⁻¹ v`. -/
theorem classValueMap_classMk (v : ConfigValue X)
    (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) :
    classValueMap X (classMk v g) = pointRotate g⁻¹ v :=
  rfl

/-- A class over the group is that of its value and the unit. -/
theorem classMk_classValueMap
    (x : (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value) :
    classMk (classValueMap X x) 1 = x :=
  classPointHomeomorph.symm_apply_apply x

/-- A class over the group has the representative `(v, 1)` exactly when its value is `v`. -/
theorem eq_classMk_one_iff
    {x : (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value} {v : ConfigValue X} :
    x = classMk v 1 ↔ classValueMap X x = v :=
  ⟨fun h ↦ by rw [h, classValueMap_classMk, inv_one, pointRotate_one],
    fun h ↦ by rw [← h, classMk_classValueMap]⟩

/-- A class over the group has the codimension of its value. -/
theorem codim_classValueMap
    (x : (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value) :
    codim (classValueMap X x : ConfigValue X) = classCodim x := by
  conv_rhs => rw [← classMk_classValueMap x]
  rfl

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily
    (fieldStructure (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))) m K a}
  {h : ∀ p : σ.family.total, (configType X).IsAdmissible (verticalTangent σ.family.total p.1)
    (classValueMap X (value σ p))}

/-- The strata of the values are the slice over the unit. -/
theorem strata_mapValue_classValueMap (β : Fin m) :
    strata (mapValue (classValueMap X) σ h) β = classSlice σ β 1 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, eq_classMk_one_iff.2 rfl, rfl⟩
  · rintro ⟨p, hp, hv, he⟩
    have hv' : classValueMap X (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = z.2 :=
      eq_classMk_one_iff.1 hv
    refine ⟨p, hp, ?_⟩
    show z = (((foldedCoord p.1.1 (classValueMap X (value σ ⟨p, _⟩)), p.1.2), p.2),
      classValueMap X (value σ ⟨p, _⟩))
    rw [hv']
    exact Prod.ext he rfl

/-- **Class configurations over the group give configurations.** -/
theorem isConfig_mapValue_classValueMap (hσ : IsClassConfig σ) :
    IsConfig (mapValue (classValueMap X) σ h) := by
  intro β
  have hx : ∀ p : σ.family.total, value σ p =
      classMk (classValueMap X (value σ p)) 1 := fun p ↦ (classMk_classValueMap _).symm
  refine ⟨⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp ↦ ?_⟩,
    fun p hp hpos ↦ (hσ β).frame p hp _ 1 (hx p) hpos, fun i q₀ hq₀ ↦ ?_⟩
  · exact (congrArg (fun c ↦ IsStandIn n c p.1.1.1) (codim_classValueMap (value σ p))).mpr
      ((hσ β).standIn p hp)
  · obtain ⟨h', he⟩ := (hσ β).invariant p hp _ 1 (hx p) y hy hfold
    exact ⟨h', congrArg (classValueMap X) he⟩
  · exact (congrArg (fun c ↦ ∀ q ∉ stratumCoords (k + 1) c, coordPart n p.1.1.1 q = 0)
      (codim_classValueMap (value σ p))).mpr ((hσ β).support p hp)
  · obtain ⟨O, hO, hq, r, hr, hiff⟩ := (hσ β).collar i q₀ hq₀
    refine ⟨O, hO, hq, r, hr, fun z hzO hzi hzr ↦ ?_⟩
    rw [strata_mapValue_classValueMap]
    exact hiff (z.1, (z.2, 1)) hzO hzi hzr

/-- Class configurations over the group give configurations. -/
theorem mapsInto_classValueMap :
    Local.Sub.MapsInto (fieldBordMap (classValueMap X) isAdmissible_classValueMap)
      (classConfigSub X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (configSub X) :=
  fun {_ _} _ hz ↦ isConfig_mapValue_classValueMap hz

/-- Class configurations over the group without wall give configurations without wall. -/
theorem mapsInto_classValueMap_lower :
    Local.Sub.MapsInto (fieldBordMap (classValueMap X) isAdmissible_classValueMap)
      (classLowerSub X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (lowerSub (X := X)) :=
  fun {_ _} _ hz ↦ ⟨isConfig_mapValue_classValueMap hz.1, fun p ↦
    (codim_classValueMap _).trans_le (hz.2 p)⟩

variable (X)

/-- The map of class configurations over the group to configurations. -/
def classPointMap : (classConfigSub X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).toDiagram ⟶
    (configSub X).toDiagram :=
  Local.Sub.restrictMap (fieldBordMap (classValueMap X) isAdmissible_classValueMap) _ _
    mapsInto_classValueMap

/-- The map of class configurations over the group without wall to those configurations. -/
def classLowerPointMap :
    (classLowerSub X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).toDiagram ⟶
      (lowerSub (X := X)).toDiagram :=
  Local.Sub.restrictMap (fieldBordMap (classValueMap X) isAdmissible_classValueMap) _ _
    mapsInto_classValueMap_lower

variable {X} (hX : IsRotationStable X)

/-- The value of the class of a value and the unit is that value. -/
theorem mapValue_classValueMap_pairField_one
    (τ : StructuredFamily (fieldStructure (configType X)) m K a) :
    mapValue (classValueMap X)
        (pairField (classPairMap X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
          isAdmissible_classPairMap (ContinuousMap.const _ 1) τ) (fun _ ↦ trivial) = τ :=
  StructuredFamily.eq_of_value_eq rfl fun p _ hp' ↦
    (classValueMap_classMk (value τ ⟨p, hp'⟩) 1).trans
      ((congrArg (pointRotate · (value τ ⟨p, hp'⟩)) inv_one).trans (pointRotate_one _))

/-- The map of values is injective. -/
theorem classValueMap_injective : Function.Injective (classValueMap X) :=
  classPointHomeomorph.injective

include hX in
/-- **Class configurations over the group are configurations.** -/
theorem isIso_classPointMap : IsIso (classPointMap X) := by
  have hd : ∀ d, IsIso ((classPointMap X).app d) := fun d ↦ by
    have hL : ∀ L, IsIso (((classPointMap X).app d).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun z z' e ↦ Subtype.ext ?_, fun w ↦ ?_⟩
      · exact fieldBordMap_injective _ isAdmissible_classValueMap classValueMap_injective
          (congrArg Subtype.val e)
      · refine ⟨⟨_, isClassConfig_pairField hX (ContinuousMap.const _ 1) w.2⟩, Subtype.ext ?_⟩
        exact mapValue_classValueMap_pairField_one _
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

include hX in
/-- **Class configurations over the group without wall are those configurations.** -/
theorem isIso_classLowerPointMap : IsIso (classLowerPointMap X) := by
  have hd : ∀ d, IsIso ((classLowerPointMap X).app d) := fun d ↦ by
    have hL : ∀ L, IsIso (((classLowerPointMap X).app d).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun z z' e ↦ Subtype.ext ?_, fun w ↦ ?_⟩
      · exact fieldBordMap_injective _ isAdmissible_classValueMap classValueMap_injective
          (congrArg Subtype.val e)
      · refine ⟨⟨_, isClassConfig_pairField hX (ContinuousMap.const _ 1) w.2.1, w.2.2⟩,
          Subtype.ext ?_⟩
        exact mapValue_classValueMap_pairField_one _
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismSingularities.Collar
