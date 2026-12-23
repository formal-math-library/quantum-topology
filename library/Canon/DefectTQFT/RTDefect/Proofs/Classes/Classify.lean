/-
The classes of the components of allowed surfaces and cobordisms and the colours drawn in them.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Colours
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Ideal
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RealisedPattern
import Canon.Lemmas.FieldTheoryResults.RTDefect.LabelFunctions

/-!
# The classes of the components of allowed surfaces and cobordisms

With allowed labels only, all regions and walls of one component have categories in one class,
so the class is a locally constant function on the manifold.  The walls drawn in a class are the
essential walls of that class, coloured in its representative.

## Main definitions and results

* `FieldTheoryResults.RTDefect.allowedLabels`, `FieldTheoryResults.RTDefect.labelClass`: the set of allowed labels
  and the class of a label.
* `FieldTheoryResults.RTDefect.surfaceClass`, `FieldTheoryResults.RTDefect.cobordismClass`: the classes on allowed
  surfaces and cobordisms, equal at the ends.
* `FieldTheoryResults.RTDefect.classColour`: the colours drawn in a class.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe w v

namespace FieldTheoryResults.RTDefect

section Forced

variable {X : Type*} [TopologicalSpace X] {ι : Type w}

/-- A locally constant function with values of the form `some (some r)`, as the function `r`. -/
def forcedValue (f : LocallyConstant X (Option (Option ι))) (h : ∀ x, ∃ r, f x = some (some r)) :
    LocallyConstant X ι where
  toFun x := (h x).choose
  isLocallyConstant := IsLocallyConstant.desc _ (fun r => some (some r))
    (by
      convert f.isLocallyConstant using 1
      exact funext fun x => ((h x).choose_spec).symm)
    ((Option.some_injective _).comp (Option.some_injective _))

/-- The forced value is the value. -/
theorem some_forcedValue (f : LocallyConstant X (Option (Option ι)))
    (h : ∀ x, ∃ r, f x = some (some r)) (x : X) : f x = some (some (forcedValue f h x)) :=
  (h x).choose_spec

end Forced

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The allowed labels of strata. -/
def allowedLabels : (Σ i, (rtDefectData P E).Label i) → Prop := fun x => IsAllowed P E x.1 x.2

variable {P E} in
/-- Allowed complexes have no strata below the walls. -/
theorem hasNoLowerStrata_of_usesOnly {c : ℕ} {K : StratifiedComplex (rtDefectData P E).Label c}
    (h : UsesOnly (allowedLabels P E) K) : HasNoLowerStrata K := by
  rintro s ⟨i, y⟩ hs
  have := h s _ hs
  fin_cases i
  exacts [this.elim, this.elim, le_rfl, Fin.le_last _]

/-- The class of a region or of the first region of a wall. -/
def labelClass : (Σ i, (rtDefectData P E).Label i) → Option ι
  | ⟨2, W⟩ => some (classRep hθ (W : WallLabel P).source)
  | ⟨3, r⟩ => some (classRep hθ (r : ι))
  | _ => none

variable {P E} in
/-- The two regions of an allowed wall have one class. -/
theorem classRep_target_eq {W : WallLabel P} (h : IsAllowedWall P W) :
    classRep hθ W.target = classRep hθ W.source := by
  rcases h with ⟨i, _, A, _, _, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rfl
  · exact ((classRep_eq_iff hθ).2 hij).symm

variable {P E}

/-- An allowed label has a class. -/
theorem exists_labelClass_eq {x : Σ i, (rtDefectData P E).Label i} (h : allowedLabels P E x) :
    ∃ r, labelClass hθ P E x = some r := by
  obtain ⟨i, y⟩ := x
  fin_cases i
  exacts [h.elim, h.elim, ⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The class is constant on an allowed wall and its regions. -/
theorem isSideConstant_labelClass {c : ℕ} {K : StratifiedComplex (rtDefectData P E).Label c}
    (h : UsesOnly (allowedLabels P E) K) : IsSideConstant (labelClass hθ P E) K :=
  fun s (W : WallLabel P) hs => ⟨W.source, W.target, rfl, rfl,
    congrArg some (classRep_target_eq hθ (h s _ hs))⟩

variable {S S' : DefectSurface (rtDefectData P E)}

/-- The class is constant along incidences in an allowed surface. -/
theorem agreesOnFaces_surface (hS : UsesOnly (allowedLabels P E) S.shape.complex) :
    AgreesOnFaces (labelClass hθ P E) S.shape.complex :=
  agreesOnFaces_obj S.shape (hasNoLowerStrata_of_usesOnly hS) (isSideConstant_labelClass hθ hS)

/-- The class is constant along incidences in the collared complex of an allowed cobordism. -/
theorem agreesOnFaces_cobordism {M : DefectCobordism S S'}
    (hM : UsesOnly (allowedLabels P E) M.shape.complex) :
    AgreesOnFaces (labelClass hθ P E) M.shape.collaredBordism.complex := by
  have hc : UsesOnly (allowedLabels P E) M.shape.collaredBordism.complex :=
    (usesOnly_collared_iff M.shape.hasEnds).2 hM
  exact agreesOnFaces_collared M.shape
    (agreesOnFaces_surface hθ (usesOnly_ends M.shape.hasEnds hM).1)
    (agreesOnFaces_surface hθ (usesOnly_ends M.shape.hasEnds hM).2)
    (hasNoLowerStrata_of_usesOnly hc) (isSideConstant_labelClass hθ hc)

/-- At every point of an allowed complex there is a class. -/
theorem exists_map_labelClass_eq {c : ℕ} {K : StratifiedComplex (rtDefectData P E).Label c}
    (h : UsesOnly (allowedLabels P E) K) (z : K.Space) :
    ∃ r, (K.labelAt z).map (labelClass hθ P E) = some (some r) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 z.2.2.2.1)
  obtain ⟨r, hr⟩ := exists_labelClass_eq hθ (h _ x hx)
  exact ⟨r, by rw [labelAt, hx, Option.map_some, hr]⟩

/-- **The classes on an allowed surface.** -/
def surfaceClass (hS : UsesOnly (allowedLabels P E) S.shape.complex) :
    LocallyConstant S.toExtendedSurface.surface.carrier ι :=
  forcedValue (surfaceValue S (agreesOnFaces_surface hθ hS)) fun _ =>
    exists_map_labelClass_eq hθ hS _

/-- **The classes on an allowed cobordism.** -/
def cobordismClass {M : DefectCobordism S S'}
    (hM : UsesOnly (allowedLabels P E) M.shape.complex) :
    LocallyConstant M.toExtendedBordismB.toBordismB.carrier ι :=
  forcedValue (cobordismValue M (agreesOnFaces_cobordism hθ hM)) fun _ =>
    exists_map_labelClass_eq hθ hM _

/-- The class at a point of a surface is that of its label. -/
theorem labelClass_labelAt (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    {x : S.toExtendedSurface.surface.carrier} {l : Σ i, (rtDefectData P E).Label i}
    (h : S.shape.complex.labelAt ((surfaceSpace S).symm x) = some l) :
    labelClass hθ P E l = some (surfaceClass hθ hS x) := by
  have e : Option.map (labelClass hθ P E)
      (S.shape.complex.labelAt ((surfaceSpace S).symm x)) =
        some (some (surfaceClass hθ hS x)) :=
    some_forcedValue (surfaceValue S (agreesOnFaces_surface hθ hS)) _ x
  rw [h] at e
  exact Option.some_injective _ e

variable {M : DefectCobordism S S'}

/-- The class at a point of a cobordism is that of its label. -/
theorem labelClass_labelAt_cobordism (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    {x : M.toExtendedBordismB.toBordismB.carrier} {l : Σ i, (rtDefectData P E).Label i}
    (h : M.shape.complex.labelAt ((bordismSpace M).symm x) = some l) :
    labelClass hθ P E l = some (cobordismClass hθ hM x) := by
  have e : Option.map (labelClass hθ P E)
      (M.shape.complex.labelAt ((bordismSpace M).symm x)) =
        some (some (cobordismClass hθ hM x)) :=
    some_forcedValue (cobordismValue M (agreesOnFaces_cobordism hθ hM)) _ x
  rw [h] at e
  exact Option.some_injective _ e

/-- On the incoming end the classes are those of the surface. -/
theorem cobordismClass_inEnd (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (x : S.toExtendedSurface.surface.carrier) :
    cobordismClass hθ hM (M.toExtendedBordismB.toBordismB.inEnd x) = surfaceClass hθ hS x := by
  refine Option.some_injective _ (Option.some_injective _ ?_)
  exact (some_forcedValue _ _ _).symm.trans
    ((cobordismValue_inEnd M _ (agreesOnFaces_surface hθ hS) x).trans (some_forcedValue _ _ _))

/-- On the outgoing end the classes are those of the surface. -/
theorem cobordismClass_outEnd (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hS' : UsesOnly (allowedLabels P E) S'.shape.complex)
    (x : S'.toExtendedSurface.surface.carrier) :
    cobordismClass hθ hM (M.toExtendedBordismB.toBordismB.outEnd x) =
      surfaceClass hθ hS' x := by
  refine Option.some_injective _ (Option.some_injective _ ?_)
  exact (some_forcedValue _ _ _).symm.trans
    ((cobordismValue_outEnd M _ (agreesOnFaces_surface hθ hS') x).trans (some_forcedValue _ _ _))

/-- Where only the region of the category `i` occurs, the class is that of `i`. -/
theorem surfaceClass_eq_of_isBulk {i : ι} (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (h : S.IsBulk (bulkLabel P E i)) (x : S.toExtendedSurface.surface.carrier) :
    surfaceClass hθ hS x = classRep hθ i := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
    (mem_faces.1 ((surfaceSpace S).symm x).2.2.2.1)
  have e := labelClass_labelAt hθ hS hl
  rw [h _ _ hl] at e
  exact (Option.some_injective _ e).symm

variable (P E) in
open Classical in
/-- **The colours drawn in the class `r`:** those of the essential walls of that class. -/
def classColour (r : ι) (W : (rtDefectData P E).Label 2) : Option (WallAlgebra (θ r)) :=
  if h : IsEssentialWall P (W : WallLabel P) ∧
      IsRibbonEquivalent k (θ (W : WallLabel P).source) (θ r) then
    some (wallColour hθ r (W : WallLabel P) h.1 h.2)
  else none

/-- Walls that are not essential are drawn in no class. -/
theorem classColour_eq_none {r : ι} {W : WallLabel P} (h : ¬ IsEssentialWall P W) :
    classColour hθ P E r W = none := by
  unfold classColour
  exact dif_neg fun he => h he.1

end FieldTheoryResults.RTDefect

end
