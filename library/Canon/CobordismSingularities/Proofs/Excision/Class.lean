import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue

/-!
# Excision inside a class of families which is not hereditary

Encodings of configurations of strata form a class of bordisms with fields which is kept by
pullbacks, trimmings and insertions of regular cuts and is glued over horns, but which need not
contain the clopen parts of its members.  Inside such a class a hereditary subdiagram still
includes locally in the stages over it.  With margins of the stages, the members of the class all
of whose points of parameters have trimmings in the last stage form Kan complexes, and they are all
members of the class up to weak equivalence as soon as deformations into them exist inside the
class.

## Main definitions

* `CobordismSingularities.Excision.IsExcisionClass Z`: the closure properties.
* `CobordismSingularities.Excision.robustWithin T Z`: the robust families in the class.

## Main results

* `CobordismSingularities.Excision.isLocal_le_stageTower_within`: the tower inside the class.
* `CobordismSingularities.Excision.isLocal_inter_le_of_deformations`: locality in the class.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Cuts (CutChain)

variable {n : ℕ} {D : FieldType n}

/-- A class of families kept by pullbacks, trimmings and insertions of regular cuts, decided near
each parameter and glued over horns. -/
structure IsExcisionClass (Z : Local.Sub (fieldBord D)) : Prop where
  /-- Pullbacks along maps of parameters stay in the class. -/
  pull : ∀ {d : Local.Index n} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    {x : ((fieldBord D).obj d) _⦋l⦌}, Z.Mem x → Z.Mem ((Stage.fieldPullbacks D).pull u x)
  /-- Trimmings stay in the class. -/
  trim : Tower.IsTrimClosed Z
  /-- Regular cuts placed among the intervals may be made intervals. -/
  insert : ∀ {Y : Local.Sub (fieldBord D)} {i : Fin n} {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord D).obj d).obj L} {T : CutChain}
    (h : (Stage.validMarking Y i).Holds σ T), Z.Mem σ → Z.Mem (Stage.insertFam h)
  /-- The class is decided near each parameter. -/
  local_parameter : Tower.IsLocalInParameter Z
  /-- A pullback along a map into faces lying in the class is in it. -/
  horn : ∀ {d : Local.Index n} {l : ℕ}
    (ρ : C(Canon.TopologicalSimplex (l + 1), Canon.TopologicalSimplex (l + 1)))
    (x : ((fieldBord D).obj d) _⦋l + 1⦌),
    (∀ s, ∃ j, Z.Mem (((fieldBord D).obj d).map (SimplexCategory.δ j).op x) ∧
      ∃ t, ρ s = Canon.TopologicalSimplex.map (SimplexCategory.δ j) t) →
    Z.Mem ((Stage.fieldPullbacks D).pull ρ x)

variable {Z : Local.Sub (fieldBord D)}

/-- The levels of the class are Kan complexes. -/
theorem IsExcisionClass.kanComplex (hZ : IsExcisionClass Z) (d : Local.Index n) :
    SSet.KanComplex (Z.set d : SSet.{0}) := by
  have : SSet.KanComplex ((fieldBord D).obj d) :=
    Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
  let P := Stage.fieldPullbacks D
  exact Stage.kanComplex_of_pullback (Z.set d) P.pull
    (fun ρ x j hj ↦ by rw [← P.pull_map, P.pull_pull, hj, P.pull_map])
    fun ρ x hρ ↦ hZ.horn ρ x hρ

section Stage

variable (Y : Local.Sub (fieldBord D)) (i : Fin n) (Z : Local.Sub (fieldBord D))

/-- The valid chains on families in the class. -/
def validWithin : Local.StableMarking (fieldBord D) CutChain where
  Holds σ T := (Stage.validMarking Y i).Holds σ T ∧ Z.Mem σ
  pull f _ _ h := ⟨(Stage.validMarking Y i).pull f h.1, Z.mem_map f h.2⟩
  map f _ _ _ h := ⟨(Stage.validMarking Y i).map f h.1, Z.mem_app f h.2⟩

/-- The valid chains whose neighbouring intervals span slabs, on families in the class. -/
def slabWithin : Local.Marking (fieldBord D) CutChain where
  Holds σ T := (Stage.slabMarking Y i).Holds σ T ∧ Z.Mem σ
  pull f _ _ h := ⟨(Stage.slabMarking Y i).pull f h.1, Z.mem_map f h.2⟩

variable {Y i Z} (hZ : IsExcisionClass Z)

/-- Insertion of valid chains inside the class. -/
def insertionWithin : Local.InsertionSystem (slabWithin Y i Z) (validWithin Y i Z) where
  holds h := ⟨h.1.1, h.2⟩
  idx h := (Stage.insertionSystem Y i).idx h.1
  fam h := Stage.insertFam h.1
  source h := ⟨(Stage.insertionSystem Y i).source h.1, hZ.insert h.1 h.2⟩
  delete h := (Stage.insertionSystem Y i).delete h.1
  map_delete h := (Stage.insertionSystem Y i).map_delete h.1
  hom u e h h' hS := (Stage.insertionSystem Y i).hom u e h.1 h'.1 hS
  map_hom u e h h' hS := (Stage.insertionSystem Y i).map_hom u e h.1 h'.1 hS
  hom_delete u e h h' hS := (Stage.insertionSystem Y i).hom_delete u e h.1 h'.1 hS
  hom_id e h := (Stage.insertionSystem Y i).hom_id e h.1
  hom_comp u e v e' e'' h h' h'' hS hS' :=
    (Stage.insertionSystem Y i).hom_comp u e v e' e'' h.1 h'.1 h''.1 hS hS'

include hZ in
/-- The families of the class with valid chains near each parameter are those of the stage. -/
theorem locallyMarked_validWithin :
    Local.locallyMarked (validWithin Y i Z) (Stage.fieldPullbacks D) =
      Local.Sub.inter (Stage.nextStage Y i) Z := by
  refine Local.Sub.ext fun {d L} σ ↦ ⟨fun h ↦ ⟨fun x ↦ ?_, ?_⟩, fun h x ↦ ?_⟩
  · obtain ⟨T, O, hO, hx, hT⟩ := h x
    exact ⟨T, O, hO, hx, fun u hu ↦ (hT u hu).1⟩
  · refine hZ.local_parameter (l := L.unop.len) σ fun x ↦ ?_
    obtain ⟨T, O, hO, hx, hT⟩ := h x
    exact ⟨O, hO, hx, fun u hu ↦ (hT u hu).2⟩
  · obtain ⟨T, O, hO, hx, hT⟩ := h.1 x
    exact ⟨T, O, hO, hx, fun u hu ↦ ⟨hT u hu, hZ.pull (l := L.unop.len) u h.2⟩⟩

include hZ in
/-- **Stage locality inside the class.** -/
theorem isLocal_le_nextStage_within (hY : Stage.IsHereditary Y i)
    (hle : Local.Sub.inter Y Z ≤ Local.Sub.inter (Stage.nextStage Y i) Z) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  revert hle
  rw [← locallyMarked_validWithin hZ]
  intro hle
  refine Local.isLocal_le_locallyMarked (insertionWithin hZ) (Stage.fieldPullbacks D)
    (Local.Sub.inter Y Z) Cuts.CutChain.empty (fun T ↦ Finset.empty_subset T.cuts)
    (fun h ↦ ⟨Stage.slabMarking_empty hY h.1, h.2⟩) (fun L x ↦ ?_)
    (fun {d a b} u {_ T} h ↦ ⟨Stage.validMarking_pull u h.1, hZ.pull u h.2⟩)
    fun {d a} σ T hT ↦ ?_
  · obtain ⟨⟨r, k⟩, σ, T, hσ⟩ := x
    exact Local.isLocal_of_unitIntervals (r := r) (k := k.unop) _ i
      (fun f g h₁ h₂ h₃ h₄ h ↦
        ⟨hY.isSpanMonotone σ f g h₁ h₂ h₃ h₄ h.1, Z.mem_app f hσ.2⟩)
      fun f hf ↦ ⟨Stage.mem_of_slabMarking hσ.1 f hf, Z.mem_app f hσ.2⟩
  · let σ' : StructuredFamily (fieldStructure D) _ _ ⦋a⦌ := σ
    have key := Cuts.isContractible_nerve_valid (Reg := Cuts.IsRegularCut σ'.family i)
      (I := σ'.family.intervals i) (fun _ hq _ _ hq₂ ↦ hq.mono le_rfl hq₂)
      (Stage.isSpanMonotone_slabCondition (Y := Y) (i₀ := i) σ') ⟨T, hT.1⟩
    have e : {T' | Cuts.IsValid (Cuts.IsRegularCut σ'.family i) (Stage.slabCondition Y i σ')
        (σ'.family.intervals i) T'} = {T' | (validWithin Y i Z).Holds σ T'} :=
      Set.ext fun T' ↦ ⟨fun h ↦ ⟨h, hT.2⟩, And.left⟩
    rw [e] at key
    exact key

include hZ in
/-- **The tower inside the class.** -/
theorem isLocal_le_stageTower_within (hY : Stage.IsHereditary Y 0) (j : ℕ) (hj : j ≤ n)
    (hle : Local.Sub.inter Y Z ≤ Local.Sub.inter (Stage.stageTower Y j) Z) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  induction j with
  | zero =>
    have : IsIso (Local.Sub.homOfLE hle) :=
      inferInstanceAs (IsIso (CategoryStruct.id (Local.Sub.inter Y Z).toDiagram))
    exact Local.isLocal_of_isIso _
  | succ j ih =>
    revert hle
    rw [Stage.stageTower_succ hj]
    intro hle
    have hj' := Nat.le_of_succ_le hj
    have hs := Stage.isHereditary_stageTower hY j hj'
    have hle₁ : Local.Sub.inter Y Z ≤ Local.Sub.inter (Stage.stageTower Y j) Z :=
      fun _ _ _ h ↦ ⟨Stage.le_stageTower hY j hj' _ h.1, h.2⟩
    have hle₂ : Local.Sub.inter (Stage.stageTower Y j) Z ≤
        Local.Sub.inter (Stage.nextStage (Stage.stageTower Y j) ⟨j, hj⟩) Z :=
      fun _ _ _ h ↦ ⟨Stage.le_nextStage (i := ⟨j, hj⟩) hs _ h.1, h.2⟩
    have h := (ih hj' hle₁).comp (isLocal_le_nextStage_within (i := ⟨j, hj⟩) hZ hs hle₂)
    rw [Local.Sub.homOfLE_comp] at h
    exact h

end Stage

variable (T : Local.Sub (fieldBord D)) (Z : Local.Sub (fieldBord D))

/-- The robust families inside the class. -/
abbrev robustWithin : Local.Sub (fieldBord D) := Local.Sub.inter (Tower.robustUnion T) Z

variable {T Z}

/-- The robust families of order zero in the class include locally in all robust ones in it. -/
theorem isLocal_robust_zero_le_within (hZ : IsExcisionClass Z)
    (hle : Local.Sub.inter (Tower.robust T 0) Z ≤ robustWithin T Z) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  let R : ℕ → Local.Sub (fieldBord D) := fun j ↦ Local.Sub.inter (Tower.robust T j) Z
  have hR : ∀ j, Tower.IsTrimClosed (R j) := fun j {_ _} r _ h ↦
    ⟨Tower.isTrimClosed_robust T j r h.1, hZ.trim r h.2⟩
  have hsucc : ∀ j, R j ≤ R (j + 1) := fun j _ _ _ h ↦
    ⟨Tower.robust_le_succ T j _ h.1, h.2⟩
  have key := Local.Sub.isLocal_of_chain R hsucc fun j ↦
    (Tower.isLocal_halve (hR j)).of_comp_comp (α := Local.Sub.homOfLE (hsucc j))
      (β := Tower.halve (R (j + 1)) (R j) fun h ↦
        ⟨Tower.mem_robust_halve h.1, hZ.trim _ h.2⟩)
      (Tower.isLocal_halve (hR (j + 1)))
  revert hle
  have e : robustWithin T Z = Local.Sub.iUnion R := Local.Sub.ext fun _ ↦
    ⟨fun ⟨⟨j, h⟩, hx⟩ ↦ ⟨j, h, hx⟩, fun ⟨j, h, hx⟩ ↦ ⟨⟨j, h⟩, hx⟩⟩
  rw [e]
  exact fun _ ↦ key

variable {Y : Local.Sub (fieldBord D)}

/-- **Robust families of the last stage.** A hereditary subdiagram with margins for windows
includes, inside the class, locally in the robust families of the last stage over it. -/
theorem isLocal_le_robustWithin (hZ : IsExcisionClass Z) (hY : Stage.IsHereditary Y 0)
    (hYloc : Tower.IsLocalInParameter Y) (hYmargin : Tower.HasWindowMargin Y)
    (hle : Local.Sub.inter Y Z ≤ robustWithin (Stage.stageTower Y n) Z) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  let T := Stage.stageTower Y n
  let A := Local.Sub.inter T Z
  have hT := Stage.isHereditary_stageTower hY n le_rfl
  have hY₀ : Tower.IsTrimClosed (Local.Sub.inter Y Z) := fun r x h ↦
    ⟨Tower.isTrimClosed_of_isHereditary hY r h.1, hZ.trim r h.2⟩
  have hY₀pull : ∀ {d : Local.Index n} {l l' : ℕ}
      (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
      {x : ((fieldBord D).obj d) _⦋l⦌}, (Local.Sub.inter Y Z).Mem x →
        (Local.Sub.inter Y Z).Mem ((Stage.fieldPullbacks D).pull u x) := fun {_ _ _} u {_} h ↦
    ⟨Tower.mem_pull_of_isHereditary hY u h.1, hZ.pull u h.2⟩
  have hA : Local.Sub.inter Y Z ≤ A := fun _ _ _ h ↦
    ⟨Stage.le_stageTower hY n le_rfl _ h.1, h.2⟩
  have hunion := Tower.isLocal_le_robustUnion hA hY₀ hY₀pull
    (fun {_ _ _} u {_} h ↦ ⟨Tower.mem_pull_of_isHereditary hT u h.1, hZ.pull u h.2⟩)
    (fun {_ _} r {_} hr h ↦ ⟨Tower.mem_trim_of_hasMargin (Tower.mem_pull_of_isHereditary hT)
      (Stage.isLocalInParameter_stageTower_of D hYloc n)
      (Tower.hasMargin_stageTower_of_windowMargin hYmargin) r hr h.1, hZ.trim r h.2⟩)
    (isLocal_le_stageTower_within hZ hY n le_rfl hA)
  have hzero : Local.IsLocal (Local.Sub.homOfLE (Tower.le_robust_zero hA hY₀ hY₀pull)) := by
    refine (Tower.isLocal_robust_zero_le A).of_comp_right ?_
    rw [Local.Sub.homOfLE_comp]
    exact hunion
  have e : Tower.robust A 0 ≤ Local.Sub.inter (Tower.robust T 0) Z := fun _ _ x h ↦
    ⟨fun u r hr ↦ (h u r hr).1, (Tower.robust_zero_le A x h).2⟩
  have e' : Local.Sub.inter (Tower.robust T 0) Z ≤ Tower.robust A 0 := fun _ L x h {_} u r hr ↦
    ⟨h.1 u r hr, hZ.trim (d := _) r (hZ.pull (l := L.unop.len) u h.2)⟩
  have heq : Tower.robust A 0 = Local.Sub.inter (Tower.robust T 0) Z := le_antisymm e e'
  have h₁ : ∀ h : Local.Sub.inter Y Z ≤ Local.Sub.inter (Tower.robust T 0) Z,
      Local.IsLocal (Local.Sub.homOfLE h) := by
    rw [← heq]
    exact fun _ ↦ hzero
  have h₀ : Local.Sub.inter Y Z ≤ Local.Sub.inter (Tower.robust T 0) Z := fun _ _ x h ↦
    e x (Tower.le_robust_zero hA hY₀ hY₀pull _ h)
  have h₀' : Local.Sub.inter (Tower.robust T 0) Z ≤ robustWithin T Z :=
    fun _ _ _ h ↦ ⟨⟨0, h.1⟩, h.2⟩
  exact Local.Sub.homOfLE_comp h₀ h₀' ▸ (h₁ h₀).comp (isLocal_robust_zero_le_within hZ h₀')

/-- Membership in the robust families of the class, at single parameters. -/
theorem mem_robustWithin_iff (hloc : Tower.IsLocalInParameter T) (hmargin : Tower.HasMargin T)
    {d : Local.Index n} {l : ℕ} {x : ((fieldBord D).obj d) _⦋l⦌} :
    (robustWithin T Z).Mem x ↔ Z.Mem x ∧ ∀ s, Tower.IsTrimmable T ((Stage.fieldPullbacks D).pull
      (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x) :=
  ⟨fun h ↦ ⟨h.2, (Tower.mem_robustUnion_iff hloc hmargin).1 h.1⟩,
    fun h ↦ ⟨(Tower.mem_robustUnion_iff hloc hmargin).2 h.2, h.1⟩⟩

/-- The robust families of the class form Kan complexes, with margins. -/
theorem kanComplex_robustWithin (hZ : IsExcisionClass Z) (hloc : Tower.IsLocalInParameter T)
    (hmargin : Tower.HasMargin T) (d : Local.Index n) :
    SSet.KanComplex ((robustWithin T Z).set d : SSet.{0}) := by
  have : SSet.KanComplex ((fieldBord D).obj d) :=
    Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
  let P := Stage.fieldPullbacks D
  refine Stage.kanComplex_of_pullback ((robustWithin T Z).set d) P.pull
    (fun ρ x j hj ↦ by rw [← P.pull_map, P.pull_pull, hj, P.pull_map]) fun ρ x hρ ↦ ?_
  refine ⟨(Tower.mem_robustUnion_iff hloc hmargin).2 fun s ↦ ?_,
    hZ.horn ρ x fun s ↦ let ⟨j, hj, ht⟩ := hρ s; ⟨j, hj.2, ht⟩⟩
  obtain ⟨j, hj, t, ht⟩ := hρ s
  have h := (Tower.mem_robustUnion_iff hloc hmargin).1 hj.1 t
  rw [← P.pull_map, P.pull_pull] at h
  rw [P.pull_pull, ρ.comp_const, ht]
  rwa [ContinuousMap.comp_const] at h

/-- **Locality in the class.** Let a hereditary subdiagram, decided near each parameter, have
margins for windows.  If each member of the class whose boundary parameters have trimmings in the
last stage over it deforms inside the class, relative to the boundary, to one all whose parameters
have, then inside the class it includes locally in all members of the class. -/
theorem isLocal_inter_le_of_deformations (hZ : IsExcisionClass Z) (hY : Stage.IsHereditary Y 0)
    (hYloc : Tower.IsLocalInParameter Y) (hYmargin : Tower.HasWindowMargin Y)
    (hdeform : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), Z.Mem x →
      (∀ s : Canon.TopologicalSimplex l, (∃ i, s i = 0) →
        Tower.IsTrimmable (Stage.stageTower Y n) ((Stage.fieldPullbacks D).pull
          (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x)) →
      ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, unitInterval × Canon.TopologicalSimplex l) →
          ((fieldBord D).obj d) _⦋a⦌,
        (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(Canon.TopologicalSimplex a',
            unitInterval × Canon.TopologicalSimplex l)),
          ((fieldBord D).obj d).map α.op (Φ w) =
            Φ (w.comp (Canon.TopologicalSimplex.map α))) ∧
        (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
          Φ ((ContinuousMap.const _ (0 : unitInterval)).prodMk u) =
            (Stage.fieldPullbacks D).pull u x) ∧
        (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, unitInterval × Canon.TopologicalSimplex l)),
          Z.Mem (Φ w)) ∧
        ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, unitInterval × Canon.TopologicalSimplex l)),
          (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → ∀ t,
            Tower.IsTrimmable (Stage.stageTower Y n) ((Stage.fieldPullbacks D).pull
              (ContinuousMap.const (Canon.TopologicalSimplex 0) t) (Φ w))) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right Y Z)) := by
  let T := Stage.stageTower Y n
  have hTloc : Tower.IsLocalInParameter T := Stage.isLocalInParameter_stageTower_of D hYloc n
  have hTmargin : Tower.HasMargin T := Tower.hasMargin_stageTower_of_windowMargin hYmargin
  have hle : Local.Sub.inter Y Z ≤ robustWithin T Z := fun _ _ _ h ↦
    ⟨Tower.le_robustUnion (Stage.le_stageTower hY n le_rfl)
      (Tower.isTrimClosed_of_isHereditary hY) (Tower.mem_pull_of_isHereditary hY) _ h.1, h.2⟩
  have hRZ : robustWithin T Z ≤ Z := Local.Sub.inter_le_right _ _
  have hlevel : Local.IsLocal (Local.Sub.homOfLE hRZ) := Local.isLocal_of_levelwise fun d ↦ by
    have := kanComplex_robustWithin hZ hTloc hTmargin d
    have := hZ.kanComplex d
    refine (Stage.fieldPullbacks D).isWeakEquivalence_homOfLE_of_deformations hRZ hZ.pull
      fun {l} x hx hbdry ↦ ?_
    obtain ⟨Φ, hmap, hzero, hmem, hend⟩ := hdeform x hx fun s hs ↦
      Tower.isTrimmable_atParam_of_boundary hTloc hTmargin x
        (fun α hα ↦ (hbdry α hα).1) hs
    exact ⟨Φ, hmap, hzero, hmem, fun w hw ↦
      (mem_robustWithin_iff hTloc hTmargin).2 ⟨hmem w, hend w hw⟩⟩
  have h := (isLocal_le_robustWithin hZ hY hYloc hYmargin hle).comp hlevel
  rw [Local.Sub.homOfLE_comp] at h
  exact h

end CobordismSingularities.Excision
