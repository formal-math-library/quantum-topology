import Canon.CobordismLow.Structured.Proofs.Assembly.Compact
import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowUnique
import Canon.CobordismSingularities.Structured.Proofs.Excision.Glued

/-!
# Families with classes in compact sets

The classes of frames of a family need not lie in a compact set, but those of a trimmed one do,
since it continues beyond its closed box.  So a map of collar families to their shadows is local
when it is local on the families whose classes of frames lie in compact sets, which again form
classes for excision: on these identifications have only to be found over compact sets of
classes.

## Main definitions

* `CobordismSingularities.Collar.compactValuesSub R`: values related to points of a compact set.
* `CobordismSingularities.Collar.classFrameClass X`, `collarFrameRel X`: the classes of frames.
* `CobordismSingularities.Collar.compactForget`: a map to shadows on compact classes.

## Main results

* `CobordismSingularities.Collar.isExcisionClass_compactValuesSub_inter`: classes for excision.
* `CobordismSingularities.Collar.isLocal_compactValuesSub_inter`: compact classes suffice.
* `CobordismSingularities.Collar.isLocal_of_compactForget`: the reduction for maps to shadows.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullPoint)
open CobordismLow.Tower (IsTrimClosed halve isLocal_halve halfScale)
open CobordismSingularities.Excision (IsExcisionClass IsRestrictionClosed IsPartRestriction
  isPartRestriction_pullField isPartRestriction_trim isPartRestriction_insertFam)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep mkValue forgetCollar
  collarType IsGlued)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

section General

variable {n : ℕ} {D : FieldType n} {Y : Type} [TopologicalSpace Y] (R : D.Value → Y → Prop)

/-- The families whose values are related to points of one compact set only. -/
def compactValuesSub : Local.Sub (fieldBord D) :=
  Local.Sub.iUnion fun L : {L : Set Y // IsCompact L} ↦
    Opens.valueSub D fun v ↦ ∀ y, R v y → y ∈ L.1

/-- Compact values are kept by restrictions. -/
theorem isRestrictionClosed_compactValuesSub : IsRestrictionClosed (compactValuesSub R) := by
  rintro d d' L L' σ τ c φ h ⟨K, hK⟩
  refine ⟨K, fun p ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨-, γ, -, hγ⟩ := (h.part β p.1).1 hβ
  let σ' : StructuredFamily (fieldStructure D) _ _ L.unop := σ
  rw [h.value_eq p.1 p.2 (σ'.family.mem_total_of_mem_part hγ)]
  exact hK _

/-- Compact values are glued over closed covers: finitely many of the parts suffice. -/
theorem isGlued_compactValuesSub : IsGlued (compactValuesSub R) := by
  classical
  intro d l l' u x ι e v _ hmem hcov
  choose J hJ using hcov
  choose K hK using hmem
  have hne : ∀ s, u ⁻¹' {t | t ∈ range u → ∃ j ∈ J s, t ∈ range (v j)} ∈ nhds s :=
    fun s ↦ u.continuous.continuousAt.preimage_mem_nhds (hJ s)
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover _ fun s _ ↦ hne s
  refine ⟨⟨⋃ j ∈ F.biUnion J, (K j).1,
    (F.biUnion J).isCompact_biUnion fun j _ ↦ (K j).2⟩, fun p y hy ↦ ?_⟩
  obtain ⟨s, hs, ht⟩ := mem_iUnion₂.1 (hF (mem_univ p.1.2))
  obtain ⟨j, hj, w, hw⟩ := ht ⟨p.1.2, rfl⟩
  refine mem_iUnion₂.2 ⟨j, Finset.mem_biUnion.2 ⟨s, hs, hj⟩, ?_⟩
  let x' : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (pullPoint u x'.family p).2
  have hp : ((p.1.1, w) : Point n (e j)) ∈
      (DimensionOne.pullField (a := ⦋e j⦌) (b := ⦋l⦌) (v j) x').family.total := by
    refine mem_iUnion.2 ⟨β, ?_⟩
    show ((p.1.1, v j w) : Point n l) ∈ x'.family.part β
    rw [hw]
    exact hβ
  refine hK j ⟨_, hp⟩ y ?_
  show R (value x' (pullPoint (a := ⦋e j⦌) (b := ⦋l⦌) (v j) x'.family ⟨_, hp⟩)) y
  rwa [show pullPoint (a := ⦋e j⦌) (b := ⦋l⦌) (v j) x'.family ⟨_, hp⟩ =
    pullPoint (a := ⦋l'⦌) (b := ⦋l⦌) u x'.family p from Subtype.ext (Prod.ext rfl hw)]

variable {R} {Z C : Local.Sub (fieldBord D)}

/-- A class for excision cut down by a glued class kept by restrictions is one. -/
theorem isExcisionClass_inter_of_glued (hZ : IsExcisionClass Z) (hg : IsGlued C)
    (hr : IsRestrictionClosed C) : IsExcisionClass (Local.Sub.inter C Z) where
  pull u _ h := ⟨hr _ _ _ _ (isPartRestriction_pullField _ u) h.1, hZ.pull u h.2⟩
  trim r _ h := ⟨hr _ _ _ _ (isPartRestriction_trim r _) h.1, hZ.trim r h.2⟩
  insert h hσ := ⟨hr _ _ _ _ (isPartRestriction_insertFam h) hσ.1, hZ.insert h hσ.2⟩
  local_parameter x h := ⟨hg.localParameter x fun s ↦
      let ⟨O, hO, hs, hu⟩ := h s; ⟨O, hO, hs, fun u hu' ↦ (hu u hu').1⟩,
    hZ.local_parameter x fun s ↦
      let ⟨O, hO, hs, hu⟩ := h s; ⟨O, hO, hs, fun u hu' ↦ (hu u hu').2⟩⟩
  horn ρ x h := ⟨hg.horn ρ x fun s ↦ let ⟨j, hj, ht⟩ := h s; ⟨j, hj.1, ht⟩,
    hZ.horn ρ x fun s ↦ let ⟨j, hj, ht⟩ := h s; ⟨j, hj.2, ht⟩⟩

/-- The members with compact values of a class for excision form one. -/
theorem isExcisionClass_compactValuesSub_inter (hZ : IsExcisionClass Z) :
    IsExcisionClass (Local.Sub.inter (compactValuesSub R) Z) :=
  isExcisionClass_inter_of_glued hZ (isGlued_compactValuesSub R)
    (isRestrictionClosed_compactValuesSub R)

/-- **Compact values suffice**: when halved members of a class kept by trimmings have compact
values, those which have them include locally in the class. -/
theorem isLocal_compactValuesSub_inter (hZ : IsTrimClosed Z)
    (h : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj L},
      Z.Mem x → (compactValuesSub R).Mem (Tower.trim (halfScale L.unop.len) x)) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (compactValuesSub R) Z)) :=
  Local.IsLocal.of_comp_comp
    (β := halve Z (Local.Sub.inter (compactValuesSub R) Z) fun hx ↦ ⟨h hx, hZ _ hx⟩)
    (isLocal_halve (V := Local.Sub.inter (compactValuesSub R) Z) fun r _ hx ↦
      ⟨isRestrictionClosed_compactValuesSub R _ _ _ _ (isPartRestriction_trim r _) hx.1,
        hZ r hx.2⟩)
    (isLocal_halve hZ)

/-- The images under a continuous map of the values of a halved family lie in a compact set. -/
theorem mem_compactValuesSub_halve (f : C(D.Value, Y)) {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord D).obj d).obj L) :
    (compactValuesSub fun v y ↦ f v = y).Mem (Tower.trim (halfScale L.unop.len) x) := by
  have ht : Tower.IsTame (Tower.trim (halfScale L.unop.len) x) :=
    ⟨x, halfScale _, fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num, rfl⟩
  obtain ⟨K, hK, hx⟩ := ht.exists_isCompact_value f
  exact ⟨⟨K, hK⟩, fun p _ e ↦ e ▸ hx p⟩

end General

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The class of frames of a class over the frames of the deepest bundle. -/
def classFrameClass :
    C((classType (pointShape n k) (X.Frame (Fin.last k).succ)).Value, FrameClass X) :=
  classPointBase ⟨Quotient.mk _, continuous_quotient_mk'⟩ fun g _ ↦ Quotient.sound ⟨g, rfl⟩

/-- The classes of frames of a value of collar families: that of the deepest stratum and the
recorded one. -/
def collarFrameRel (v : (collarType X).Value) (b : FrameClass X) : Prop :=
  ∃ r : StratumRep X (Fin.last k).succ,
    (v.1 = mkValue (Fin.last k).succ r ∨ v.2.get = some (Quotient.mk _ r)) ∧
      Quotient.mk _ r.frame = b

variable {X} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}

/-- A collar family has the classes of frames of its shadow. -/
theorem IsShadow.forall_frameClass_iff (h : IsShadow σ τ) (L : Set (FrameClass X)) :
    (∀ p b, classFrameClass X (value σ p) = b → b ∈ L) ↔
      ∀ p b, collarFrameRel X (value τ p) b → b ∈ L := by
  constructor
  · rintro hσ p b ⟨r, hr, rfl⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    suffices ∃ c z, z ∈ movedLift σ β c ∧ z.2.2 = r.frame by
      obtain ⟨c, z, ⟨zS, ⟨q, hq, hv, -⟩, -, -, hz⟩, hzr⟩ := this
      refine hσ ⟨q, σ.family.mem_total_of_mem_part hq⟩ _ ?_
      rw [hv, ← hzr, hz]
      rfl
    rcases hr with hr | hr
    · exact ⟨k + 1, _, (h.top β).symm.subset
        (show (((Structured.Excision.foldedCoord p.1.1.1 (value (forgetCollar τ) p), p.1.1.2),
          p.1.2), collarFrameClass r) ∈ topShadow τ β from
            ⟨r, rfl, p.1, hβ, Prod.ext rfl hr.symm⟩), rfl⟩
    · exact ⟨k, _, (h.collar β).symm.subset
        (show (Excision.collarPoint k p.1, collarFrameClass r) ∈ collarShadow τ β from
          ⟨p.1, hβ, r, hr, rfl, rfl⟩), rfl⟩
  · rintro hτ p _ rfl
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨v, u, hv, hz⟩ := exists_mem_liftStrata hβ
    have hm := fun c (hc : Excision.codim v = c) ↦
      (show ((_, (moveFrame k v.2, u)) : _ × _) ∈ movedLift σ β c from
        ⟨_, hz, hc, rfl, rfl⟩)
    rw [show value σ p = classMk v u from hv]
    rcases codim_pointShape v with hc | hc
    · obtain ⟨q, hq, r, hr, he, -⟩ := (h.collar β).subset (hm k hc)
      exact hτ ⟨q, τ.family.mem_total_of_mem_part hq⟩ _
        ⟨r, Or.inr hr, congrArg (Quotient.mk _) (congrArg Prod.snd he)⟩
    · obtain ⟨r, he, q, hq, hr⟩ := (h.top β).subset (hm (k + 1) hc)
      exact hτ ⟨q, τ.family.mem_total_of_mem_part hq⟩ _
        ⟨r, Or.inl (congrArg Prod.snd hr).symm, congrArg (Quotient.mk _) (congrArg Prod.snd he)⟩

/-- A collar family has classes in a compact set when its shadow has. -/
theorem IsShadow.mem_compactValuesSub_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d).obj L}
    {x : ((fieldBord (collarType X)).obj d).obj L}
    (h : IsShadow (y : StructuredFamily _ _ _ L.unop) (x : StructuredFamily _ _ _ L.unop)) :
    (compactValuesSub fun v b ↦ classFrameClass X v = b).Mem y ↔
      (compactValuesSub (collarFrameRel X)).Mem x :=
  exists_congr fun K ↦ h.forall_frameClass_iff K.1

/-- Trimmings keep shadows. -/
theorem IsShadow.trim (h : IsShadow σ τ) (r : Tower.Scale a.len) :
    IsShadow (Tower.trim r σ) (Tower.trim r τ) := by
  refine h.of_pullback _ _ (ContinuousMap.id _) (fun γ ↦ {γ})
    (congrArg (Tower.trimGrid r) h.intervals_eq) (fun γ p ↦ ?_) (fun p _ ↦ rfl) (fun γ p ↦ ?_)
    fun p _ ↦ rfl <;>
  simp only [Finset.mem_singleton, exists_eq_left, ContinuousMap.id_apply] <;>
  exact Tower.mem_trim_part_iff

variable {W : Local.Sub (fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ)))}
  {E : Local.Sub (fieldBord (collarType X))} (F : E.toDiagram ⟶ W.toDiagram)
  (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : (E.set d : SSet.{0}).obj L),
    IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _) (x.1 : StructuredFamily _ _ _ _))

/-- A map to shadows on the families with classes in compact sets. -/
def compactForget :
    (Local.Sub.inter (compactValuesSub (collarFrameRel X)) E).toDiagram ⟶
      (Local.Sub.inter (compactValuesSub fun v b ↦ classFrameClass X v = b) W).toDiagram :=
  Local.Sub.lift (Local.Sub.homOfLE (Local.Sub.inter_le_right _ E) ≫ F ≫ W.ι) _
    fun {d L} z ↦ ⟨(hF _).mem_compactValuesSub_iff.2 z.2.1,
      ((F.app d).app L ⟨z.1, z.2.2⟩).2⟩

/-- On compact classes a map to shadows gives shadows. -/
theorem isShadow_compactForget {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((Local.Sub.inter (compactValuesSub (collarFrameRel X)) E).set d : SSet.{0}).obj L) :
    IsShadow ((((compactForget F hF).app d).app L x).1 : StructuredFamily _ _ _ _)
      (x.1 : StructuredFamily _ _ _ _) :=
  hF ⟨x.1, x.2.2⟩

/-- **Compact classes suffice for maps to shadows.** -/
theorem isLocal_of_compactForget (hE : IsTrimClosed E) (hW : IsTrimClosed W)
    (h : Local.IsLocal (compactForget F hF)) : Local.IsLocal F := by
  refine Local.IsLocal.of_square (a := compactForget F hF) ?_
    (isLocal_compactValuesSub_inter hE fun {d L x} hx ↦
      ((hF ⟨x, hx⟩).trim (a := L.unop) (halfScale L.unop.len)).mem_compactValuesSub_iff.1
        (mem_compactValuesSub_halve (classFrameClass X) _))
    (isLocal_compactValuesSub_inter hW fun {d L x} _ ↦
      mem_compactValuesSub_halve (classFrameClass X) x) h
  rfl

end CobordismSingularities.Collar
