/-
Records put together in two stages.
-/
import Canon.Lemmas.BarNatan.Assembly.Record

/-!
# Records put together in two stages

Let a record be put together from records `V i` in the holes of `D`, and each `V i` from records in
the holes of `E i`.  Then it is put together from these records in the holes of the diagram obtained
by placing the `E i` into the holes of `D`.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.Assembly.assoc`: putting together in two stages.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s}

namespace Assembly

variable {V : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
  (A : D.Assembly V U)

/-- The region at an end of the disk is that of `D`. -/
theorem region_end (q : Fin s.length) :
    U.region (Sum.inl q) = A.outerRegion (D.region (Sum.inl q)) := by
  rw [U.region_eq_rightLeft, D.region_eq_rightLeft, U.start_outer, ← A.outer_end,
    A.rightLeft_outer]
  show _ = A.outerRegion (if s.get q = true then _ else _)
  split <;> rfl

theorem rim_eq (o : Option (Fin s.length)) : U.rim o = A.outerRegion (D.outerRim o) := by
  cases o with
  | none => exact A.base_none
  | some p => exact A.region_end _

end Assembly

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}

section Subst

variable (D) (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i))
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι')

/-- The regions of the result of placing the `E i` into the holes of `D` are those of `D` and of the
`E i`, identified along the seams. -/
theorem isGlued_glue : IsGlued D.holeRim
    (fun x => (⟨x.1, (E x.1).outerRim x.2⟩ : Σ i, Fin (E i).regions))
    (fun a => glue D E (Sum.inl a)) fun b => glue D E (Sum.inr b) := by
  refine .of_forall_bool (PlanarArcCode.glue_surjective _ _) (fun ⟨i, o⟩ => ?_)
    fun k hk a b => PlanarArcCode.apply_eq_of_glue_eq _ _ k (fun i p => hk ⟨i, some p⟩)
      fun i => hk ⟨i, none⟩
  cases o with
  | none => exact PlanarArcCode.glue_base D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) i
  | some p => exact PlanarArcCode.glue_seam D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) i p

theorem holeRim_substCode (x : Σ c, Option (Fin (ts (τ.symm c).1 (τ.symm c).2).length)) :
    (substCode D E τ).holeRim x =
      glue D E (Sum.inr ⟨(τ.symm x.1).1, (E (τ.symm x.1).1).holeRim ⟨(τ.symm x.1).2, x.2⟩⟩) := by
  obtain ⟨c, _ | p⟩ := x <;> rfl

theorem substCodeJoint_inner_thru (x : Σ c, Fin (ts (τ.symm c).1 (τ.symm c).2).length) :
    (substCodeJoint D E τ).inner ⟨(τ.symm x.1).1, Curves.thru (Sum.inr ⟨(τ.symm x.1).2, x.2⟩)⟩ =
      Curves.thru (Sum.inr x) :=
  (substCodeJoint D E τ).curveAt_inc (Sum.inr x)

end Subst

section Assoc

variable {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {P : ∀ x : Σ i, κ i, OrientedTangleDiagram (ts x.1 x.2)}
  {V : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
  (A : D.Assembly V U) (B : ∀ i, (E i).Assembly (fun j => P ⟨i, j⟩) (V i))

/-- The curves of a record put together in two stages. -/
theorem Assembly.exists_strand {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι') :
    ∃ f : (substCode D E τ).Strand → U.Strand,
      (∀ c, f ((substCodeJoint D E τ).outer c) = A.outer c) ∧
      (∀ y, f ((substCodeJoint D E τ).inner y) = A.inner ⟨y.1, (B y.1).outer y.2⟩) ∧
      IsGlued (fun x : Σ i, Σ j, Fin (ts i j).length =>
          (substCodeJoint D E τ).inner ⟨x.1, Curves.thru (Sum.inr x.2)⟩)
        (fun x => (⟨x.1, x.2.1, Curves.thru (Sum.inl x.2.2)⟩ : Σ i, Σ j, (P ⟨i, j⟩).Strand)) f
        fun y => A.inner ⟨y.1, (B y.1).inner y.2⟩ := by
  have h := A.isGlued
  rw [show (fun x : Σ i, Fin (ss i).length => (⟨x.1, Curves.thru (Sum.inl x.2)⟩ :
      Σ i, (V i).Strand)) = fun x => ⟨x.1, (B x.1).outer (Curves.thru (Sum.inl x.2))⟩ from
    funext fun x => congrArg (Sigma.mk x.1) ((B x.1).outer_end x.2).symm] at h
  exact IsGlued.assoc (fun i => (B i).isGlued) h (substCodeJoint D E τ).isGlued

/-- The regions of a record put together in two stages. -/
theorem Assembly.exists_region :
    ∃ f : GluedRegion D E → Fin U.regions,
      (∀ a, f (glue D E (Sum.inl a)) = A.outerRegion a) ∧
      (∀ b, f (glue D E (Sum.inr b)) = A.innerRegion ⟨b.1, (B b.1).outerRegion b.2⟩) ∧
      IsGlued (fun x : Σ i, Σ j, Option (Fin (ts i j).length) =>
          glue D E (Sum.inr ⟨x.1, (E x.1).holeRim x.2⟩))
        (fun x => (⟨x.1, x.2.1, (P ⟨x.1, x.2.1⟩).rim x.2.2⟩ : Σ i, Σ j, Fin (P ⟨i, j⟩).regions)) f
        fun y => A.innerRegion ⟨y.1, (B y.1).innerRegion y.2⟩ := by
  have h := A.isGlued_region
  rw [show (fun x : Σ i, Option (Fin (ss i).length) => (⟨x.1, (V x.1).rim x.2⟩ :
      Σ i, Fin (V i).regions)) = fun x => ⟨x.1, (B x.1).outerRegion ((E x.1).outerRim x.2)⟩ from
    funext fun x => congrArg (Sigma.mk x.1) ((B x.1).rim_eq x.2)] at h
  exact IsGlued.assoc (fun i => (B i).isGlued_region) h (isGlued_glue D E)

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι')

/-- Families over the holes of the `E i`, with these holes named along `τ`. -/
def sigmaReindex (β : (Σ i, κ i) → Type) : (Σ c, β (τ.symm c)) ≃ Σ i, Σ j, β ⟨i, j⟩ :=
  (Equiv.sigmaCongrLeft τ.symm).trans (Equiv.sigmaAssoc fun i j => β ⟨i, j⟩)

/-- **A record put together in two stages** is put together from the inner records in the holes of
the result of placing the `E i` into the holes of `D`. -/
noncomputable def Assembly.assoc : (substCode D E τ).Assembly (fun c => P (τ.symm c)) U where
  cross := (sigmaReindex τ fun x => Fin (P x).numCrossings).trans
    ((Equiv.sigmaCongrRight fun i => (B i).cross).trans A.cross)
  outer := (A.exists_strand B τ).choose
  inner y := A.inner ⟨(τ.symm y.1).1, (B _).inner ⟨(τ.symm y.1).2, y.2⟩⟩
  outerRegion := (A.exists_region B).choose
  innerRegion y := A.innerRegion ⟨(τ.symm y.1).1, (B _).innerRegion ⟨(τ.symm y.1).2, y.2⟩⟩
  oddOver_cross x := (A.oddOver_cross _).trans ((B _).oddOver_cross _)
  start_cross x p := (A.start_cross _ p).trans ((B _).start_cross _ p)
  isGlued := (A.exists_strand B τ).choose_spec.2.2.rename
    (sigmaReindex τ fun x => Fin (ts x.1 x.2).length).surjective
    (sigmaReindex τ fun x => (P x).Strand).bijective
    (fun x => (substCodeJoint_inner_thru D E τ x).symm) fun _ => rfl
  outer_end q := by
    rw [← A.outer_end, ← (A.exists_strand B τ).choose_spec.1]
    exact congrArg _ ((substCodeJoint D E τ).curveAt_inc (Sum.inl q)).symm
  inner_dart c x p := (congrArg (fun y => A.inner ⟨(τ.symm c).1, y⟩)
    ((B _).inner_dart (τ.symm c).2 x p)).trans (A.inner_dart _ _ p)
  isGlued_region := (A.exists_region B).choose_spec.2.2.rename
    (sigmaReindex τ fun x => Option (Fin (ts x.1 x.2).length)).surjective
    (sigmaReindex τ fun x => Fin (P x).regions).bijective
    (fun x => holeRim_substCode D E τ x) fun _ => rfl
  base_none := A.base_none.trans ((A.exists_region B).choose_spec.1 _).symm
  rightLeft_outer c := by
    have h1 := (A.exists_region B).choose_spec.1
    have h2 := (A.exists_region B).choose_spec.2.1
    rcases (substCodeJoint D E τ).isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
    · rw [(A.exists_strand B τ).choose_spec.1, A.rightLeft_outer, rightLeft_substCode_outer]
      exact Prod.ext (h1 _).symm (h1 _).symm
    · rw [(A.exists_strand B τ).choose_spec.2.1, A.rightLeft_inner, (B i).rightLeft_outer,
        rightLeft_substCode_inner]
      exact Prod.ext (h2 ⟨i, _⟩).symm (h2 ⟨i, _⟩).symm
  rightLeft_inner c y := by
    rw [A.rightLeft_inner, (B _).rightLeft_inner]
    rfl

theorem Assembly.assoc_outer_outer (c : D.Strand) :
    (A.assoc B τ).outer ((substCodeJoint D E τ).outer c) = A.outer c :=
  (A.exists_strand B τ).choose_spec.1 c

theorem Assembly.assoc_outer_inner (i : ι) (c : (E i).Strand) :
    (A.assoc B τ).outer ((substCodeJoint D E τ).inner ⟨i, c⟩) = A.inner ⟨i, (B i).outer c⟩ :=
  (A.exists_strand B τ).choose_spec.2.1 ⟨i, c⟩

end Assoc

end OrientedPlanarArcCode

end BarNatan
