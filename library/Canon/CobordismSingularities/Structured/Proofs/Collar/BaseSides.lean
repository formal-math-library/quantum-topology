import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseExcision
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedSplit
import Canon.CobordismSingularities.Structured.Proofs.Collar.OrbitInvariance
import Canon.CobordismSingularities.Structured.Proofs.Collar.SummandEquiv
import Canon.CobordismSingularities.Structured.Proofs.Descent.Exhaust
import Canon.CobordismSingularities.Structured.Proofs.Descent.Orbits

/-!
# Orbits and classes over the two sides of a clopen part of the base

A clopen part of the base of a bundle of frames splits the simplices of a space over the frames,
and a class of fields over the base which glues over two open sets into its members on the two
sides.  So a local map out of the orbits with the frames into the class, keeping the subsets of the
base, is an equivalence for every target on each side.

## Main definitions

* `CobordismSingularities.Collar.clopenSide B₁ b`: the part or its complement.
* `CobordismSingularities.Collar.sideSimplices v π B₁ b`: the simplices over a side.
* `CobordismSingularities.Collar.sideMap`: the map of the orbits over a side into the class there.

## Main results

* `CobordismSingularities.Collar.isLocal_sigmaDesc_overBase`: the class splits.
* `CobordismSingularities.Collar.isEquivFor_sideMap`: the maps are equivalences.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Descent (orbits orbitsOver valuesIn)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

variable {B : Type} [TopologicalSpace B] (B₁ : Set B)

/-- A part of the base, or its complement. -/
def clopenSide (b : Bool) : Set B :=
  {x | x ∈ B₁ ↔ b = true}

section Classes

variable {n : ℕ} {D : FieldType n} (base : C(D.Value, B)) (Z : Local.Sub (fieldBord D))

/-- The members on a side are members. -/
theorem overBase_clopenSide_le (b : Bool) : overBase base Z (clopenSide B₁ b) ≤ Z :=
  Local.Sub.inter_le_left _ _

/-- **The class splits.** When the members glue over the part and its complement, the class is
locally the disjoint union of its members on the two sides. -/
theorem isLocal_sigmaDesc_overBase (hempty : (valueSub D fun _ ↦ False) ≤ Z)
    (hcover : Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le base Z (clopenSide B₁ true) (clopenSide B₁ false) univ))) :
    Local.IsLocal (Local.sigmaDesc fun b ↦
      Local.Sub.homOfLE (overBase_clopenSide_le B₁ base Z b)) := by
  let A : Bool → Local.Sub (fieldBord D) := fun b ↦ overBase base Z (clopenSide B₁ b)
  have hinter : Local.Sub.inter (A true) (A false) = valueSub D fun _ ↦ False :=
    Local.Sub.ext fun z ↦
      ⟨fun h p ↦ Bool.false_ne_true ((h.2.2 p).1 ((h.1.2 p).2 rfl)),
        fun h ↦ ⟨⟨hempty z h, fun p ↦ (h p).elim⟩, hempty z h, fun p ↦ (h p).elim⟩⟩
  have hA : Local.IsLocal (Local.Sub.empty (Local.Sub.inter (A true) (A false)).toDiagram).ι := by
    rw [hinter]
    exact isLocal_empty_valueSub_false D
  have hle : Local.Sub.union (A true) (A false) ≤ Z :=
    fun _ _ _ h ↦ h.elim (fun h ↦ h.1) fun h ↦ h.1
  have hu : Local.IsLocal (Local.Sub.homOfLE hle) := by
    refine isLocal_homOfLE_congr hle ?_ ?_ hcover
    · simp only [inter_univ, A]
    · exact le_antisymm (fun _ _ _ h ↦ h.1) fun _ _ _ h ↦ ⟨h, fun _ ↦ mem_univ _⟩
  have e : Local.sigmaDesc (fun b ↦ Local.Sub.homOfLE (overBase_clopenSide_le B₁ base Z b)) =
      Local.sigmaDesc (fun b ↦ Local.Sub.homOfLE (le_union_pair A b)) ≫ Local.Sub.homOfLE hle :=
    (cancel_mono Z.ι).1 rfl
  rw [e]
  exact (isLocal_sigmaDesc_union A hA).comp hu

end Classes

variable {d : ℕ} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P] (π : C(P, B))
  {S : SSet.{0}} [ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) S] (v : S ⟶ extComplex P)

/-- Being on the side of a clopen part. -/
def sideIndex (hB : IsClopen B₁) : C(B, Bool) :=
  ⟨B₁.boolIndicator, (continuous_boolIndicator_iff_isClopen B₁).2 hB⟩

variable {B₁} (hB : IsClopen B₁)

/-- The simplices over a side. -/
abbrev sideSimplices (b : Bool) : S.Subcomplex :=
  basePart (v ≫ extSing.map π) (sideIndex B₁ hB) b

omit [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) S] in
/-- The frames of a simplex over a side lie there. -/
theorem mem_clopenSide_of_mem_sideSimplices {b : Bool} {c : SimplexCategoryᵒᵖ} {s : S.obj c}
    (hs : s ∈ (sideSimplices π v hB b).obj c) (x : ExtSimplex c.unop.len) :
    π ((show C(ExtSimplex c.unop.len, P) from v.app c s) x) ∈ clopenSide B₁ b := by
  let y := π ((show C(ExtSimplex c.unop.len, P) from v.app c s) x)
  have h : B₁.boolIndicator y = b := hs x
  show y ∈ B₁ ↔ b = true
  rw [← h]
  exact B₁.mem_iff_boolIndicator y

variable [IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) v]
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) u, π (g • u) = π u)

include hπ in
/-- The projection of the simplices is invariant. -/
theorem sideProjection_smul (c : SimplexCategoryᵒᵖ)
    (g : (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)).obj c) (s : S.obj c) :
    (v ≫ extSing.map π).app c (smulApp (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) S g s) =
      (v ≫ extSing.map π).app c s := by
  show (extSing.map π).app c (v.app c _) = (extSing.map π).app c (v.app c s)
  rw [CobordismLow.app_smulApp v g s]
  exact ContinuousMap.ext fun x ↦ hπ _ _

/-- The action on the simplices over a side. -/
abbrev sideModObj (b : Bool) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (sideSimplices π v hB b : SSet.{0}) :=
  (isStable_basePart (v ≫ extSing.map π) (sideIndex B₁ hB) (sideProjection_smul π v hπ) b).modObj

/-- The inclusion of the simplices over a side is equivariant. -/
theorem sideIsModHom (b : Bool) :
    letI := sideModObj π v hB hπ b
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (sideSimplices π v hB b).ι :=
  (isStable_basePart (v ≫ extSing.map π) (sideIndex B₁ hB)
    (sideProjection_smul π v hπ) b).isModHom_ι

variable {n : ℕ} {F : Local.Diagram n}
  [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index n) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]

/-- The orbits over a side. -/
abbrev sideOrbits (F : Local.Diagram n)
    [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
    [∀ (i j : Local.Index n) (f : i ⟶ j),
      IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)] (b : Bool) :
    Local.Diagram n :=
  letI := sideModObj π v hB hπ b
  PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) F
    (sideSimplices π v hB b : SSet.{0})

/-- The orbits over a side, in all orbits. -/
def sideIncl (b : Bool) : sideOrbits π v hB hπ F b ⟶
    PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) F S :=
  letI := sideModObj π v hB hπ b
  haveI := sideIsModHom π v hB hπ b
  haveI := fun i ↦ isModHom_id_app (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F := F) i
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (𝟙 F)
    (sideSimplices π v hB b).ι

/-- The orbits with the frames of the simplices. -/
def frameOrbits : PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) F S ⟶
    orbits (d := d) F P :=
  haveI := fun i ↦ isModHom_id_app (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F := F) i
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (𝟙 F) v

variable {D : FieldType n} {base : C(D.Value, B)} {Z : Local.Sub (fieldBord D)}
  {φ : orbits (d := d) F P ⟶ Z.toDiagram}
  (hmaps : ∀ T, Local.Sub.MapsInto φ (orbitsOver F π (extSub T)) (valuesIn base Z T))

/-- **The map over a side**: pairs over it go to the members of the class over it. -/
def sideMap (b : Bool) : sideOrbits π v hB hπ F b ⟶
    (overBase base Z (clopenSide B₁ b)).toDiagram :=
  Local.Sub.lift (sideIncl π v hB hπ b ≫ frameOrbits v ≫ φ ≫ Z.ι) _ fun {i l} z ↦ by
    induction z using Quot.ind with
    | _ z =>
      exact ⟨((φ.app i).app l _).2, hmaps (clopenSide B₁ b) _ ⟨z.1, v.app l z.2.1, rfl,
        mem_clopenSide_of_mem_sideSimplices π v hB z.2.2⟩⟩

/-- The map over a side is the map out of all orbits. -/
theorem sideMap_homOfLE (b : Bool) :
    sideMap π v hB hπ hmaps b ≫ Local.Sub.homOfLE (overBase_clopenSide_le B₁ base Z b) =
      sideIncl π v hB hπ b ≫ frameOrbits v ≫ φ :=
  (cancel_mono Z.ι).1 rfl

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Equivalences on the sides.** -/
theorem isEquivFor_sideMap (hC : Local.IsTarget C)
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)
    (hv : HigherCat.IsWeakEquivalence v)
    (hφ : Local.IsLocal φ) (hempty : (valueSub D fun _ ↦ False) ≤ Z)
    (hcover : Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le base Z (clopenSide B₁ true) (clopenSide B₁ false) univ))) (b : Bool) :
    IsEquivFor C (sideMap π v hB h.map_smul hmaps b) := by
  let _ := sideModObj π v hB h.map_smul
  have := sideIsModHom π v hB h.map_smul
  have := fun i ↦ isModHom_id_app (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F := F) i
  have hfr : Local.IsLocal (frameOrbits (F := F) v) :=
    isLocal_pairOrbitMap_extSing (𝟙 F) v h (Local.isLocal_of_isIso _) hv
  exact isEquivFor_summandOrbitMap hC (fun b ↦ (sideSimplices π v hB b).ι)
    (basePart_bijective _ _) (fun b ↦ Local.Sub.homOfLE (overBase_clopenSide_le B₁ base Z b))
    (.of_isLocal (isLocal_sigmaDesc_overBase B₁ base Z hempty hcover) hC)
    (φ := frameOrbits v ≫ φ) ((IsEquivFor.of_isLocal hfr hC).comp (.of_isLocal hφ hC))
    (sideMap π v hB h.map_smul hmaps) (sideMap_homOfLE π v hB h.map_smul hmaps) b

end CobordismSingularities.Collar

end
