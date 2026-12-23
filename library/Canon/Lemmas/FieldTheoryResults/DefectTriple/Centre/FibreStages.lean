/-
The families under a family of a fibre by surjections that forget a point.
-/
import Canon.Lemmas.InfinityCat.KanExtension.Cells
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreInert

/-!
# Stages of a fibre of the lettered families

The stages of a fibre are the families that are small or have a bounded number of points.  Under
a family of a stage, the surjections to the earlier stage that forget a point reflect onto the
projections to proper parts: a morphism uses only some points (Lurie, *Higher algebra*, 3.1.3).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.LetterFibre.Stage`, `IsLower`, `mkBelow`.
* `LetterFibre.IsSurjHom`, `Kills`, `IsKillPart`, `KillCat`, `partBelow`.
* `LetterFibre.hasReflections_isPartObj`.
-/

universe u

open CategoryTheory Opposite InfinityCat InfinityCat.KanExtension InfinityCat.Reflective

noncomputable section

namespace FieldTheoryResults.DefectTriple.LetterFibre

variable {S : Letters.{u}} {x y z : LetterFibre S}

/-- Every point of the target has a preimage. -/
def IsSurjHom (f : x ⟶ y) : Prop :=
  ∀ t, fibreList f t ≠ []

/-- Some point is forgotten. -/
def Kills (f : x ⟶ y) : Prop :=
  ∃ i, ∀ t, i ∉ fibreList f t

/-- An inert morphism is surjective. -/
theorem IsInertHom.isSurjHom {f : x ⟶ y} (hf : IsInertHom f) : IsSurjHom f := fun t => by
  obtain ⟨i, hi⟩ := hf t
  rw [hi]
  exact List.cons_ne_nil _ _

/-- A surjection does not enlarge a family. -/
theorem IsSurjHom.memberCount_le {f : x ⟶ y} (hf : IsSurjHom f) :
    memberCount y ≤ memberCount x := by
  rw [← card_pts, ← card_pts]
  refine Fintype.card_le_of_injective (fun t => (fibreList f t).head (hf t)) fun t t' e => ?_
  dsimp only at e
  exact eq_of_mem_fibreList f (e ▸ List.head_mem (hf t)) (List.head_mem (hf t'))

/-- A surjection that forgets a point makes a family smaller. -/
theorem IsSurjHom.memberCount_lt {f : x ⟶ y} (hf : IsSurjHom f) (hk : Kills f) :
    memberCount y < memberCount x := by
  obtain ⟨i, hi⟩ := hk
  rw [← card_pts, ← card_pts]
  exact Fintype.card_lt_of_injective_of_notMem (fun t => (fibreList f t).head (hf t))
    (fun t t' e => by
      dsimp only at e
      exact eq_of_mem_fibreList f (e ▸ List.head_mem (hf t)) (List.head_mem (hf t')))
    (b := i) fun ⟨t, ht⟩ => hi t (ht ▸ List.head_mem (hf t))

/-- A part of a small family is small. -/
theorem IsSmallFibre.part (h : IsSmallFibre x) (p : Pts x → Prop) :
    IsSmallFibre (LetterFibre.part x p) := fun _ _ hij =>
  (partEquiv x p).injective (Subtype.ext (h _ _ hij))

variable (S) in
/-- The stage `p`: small families and those with at most `p` points. -/
abbrev InStage (p : ℕ) : ObjectProperty (LetterFibre S) :=
  fun x => IsSmallFibre x ∨ memberCount x ≤ p

variable (S) in
/-- The category of the stage `p`. -/
abbrev Stage (p : ℕ) : Type u :=
  (InStage S p).FullSubcategory

/-- The previous stage, in the opposite category. -/
abbrev IsLower (p : ℕ) : (Stage S p)ᵒᵖ → Prop :=
  fun o => IsSmallFibre o.unop.obj ∨ memberCount o.unop.obj < p

variable {p : ℕ}

/-- The objects of the previous stage under a family. -/
abbrev StageBelow (b : Stage S p) : Type u :=
  Below (IsLower p) (op b)

/-- An arrow to the previous stage, as an object under its source. -/
def mkBelow (b : Stage S p) {a : LetterFibre S} (ha : IsSmallFibre a ∨ memberCount a < p)
    (g : b.obj ⟶ a) : StageBelow b :=
  CostructuredArrow.mk (Y := (⟨op ⟨a, ha.imp_right le_of_lt⟩, ha⟩ :
    ObjectProperty.FullSubcategory (IsLower (S := S) p))) (ObjectProperty.homMk g).op

variable {b : Stage S p}

/-- The target of an object under a family. -/
abbrev target (e : StageBelow b) : LetterFibre S :=
  e.left.obj.unop.obj

/-- The arrow of an object under a family. -/
abbrev arrow (e : StageBelow b) : b.obj ⟶ target e :=
  e.hom.unop.hom

/-- The target of an object under a family is in the previous stage. -/
theorem target_mem (e : StageBelow b) : IsSmallFibre (target e) ∨ memberCount (target e) < p :=
  e.left.property

/-- An arrow between objects under a family. -/
def belowHom {e e' : StageBelow b} (h : target e' ⟶ target e) (w : arrow e' ≫ h = arrow e) :
    e ⟶ e' :=
  CostructuredArrow.homMk (ObjectProperty.homMk (ObjectProperty.homMk h).op)
    (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ w))

/-- The arrow of the category of an arrow between objects under a family. -/
abbrev belowArrow {e e' : StageBelow b} (k : e ⟶ e') : target e' ⟶ target e :=
  k.left.hom.unop.hom

/-- Its triangle. -/
theorem belowArrow_comm {e e' : StageBelow b} (k : e ⟶ e') : arrow e' ≫ belowArrow k = arrow e :=
  congrArg (fun φ : op e.left.obj.unop ⟶ op b => φ.unop.hom) (CostructuredArrow.w k)

/-- An arrow between objects under a family is determined by that of the category. -/
theorem belowHom_ext {e e' : StageBelow b} {k k' : e ⟶ e'} (h : belowArrow k = belowArrow k') :
    k = k' :=
  CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
    (ObjectProperty.hom_ext _ h)))

/-- The surjections that forget a point. -/
abbrev IsKillPart (b : Stage S p) : ObjectProperty (StageBelow b) :=
  fun e => IsSurjHom (arrow e) ∧ Kills (arrow e)

/-- The category of surjections that forget a point. -/
abbrev KillCat (b : Stage S p) : Type u :=
  (IsKillPart b).FullSubcategory

/-- A proper part of a family of a stage is in the previous one. -/
theorem part_mem (b : Stage S p) {pr : Pts b.obj → Prop} (h : ∃ i, ¬ pr i) :
    IsSmallFibre (part b.obj pr) ∨ memberCount (part b.obj pr) < p := by
  refine b.property.imp (fun hs => hs.part pr) fun hb => lt_of_lt_of_le ?_ hb
  obtain ⟨i, hi⟩ := h
  refine (isInertHom_toPart b.obj pr).isSurjHom.memberCount_lt ⟨i, fun j hj => hi ?_⟩
  exact List.mem_singleton.1 hj ▸ (partEquiv b.obj pr j).2

/-- The projection to a proper part, as an object under a family. -/
abbrev partBelow (b : Stage S p) (pr : Pts b.obj → Prop) (h : ∃ i, ¬ pr i) : StageBelow b :=
  mkBelow b (part_mem b h) (toPart b.obj pr)

/-- It is a surjection that forgets a point. -/
theorem isKillPart_partBelow (b : Stage S p) (pr : Pts b.obj → Prop) (h : ∃ i, ¬ pr i) :
    IsKillPart b (partBelow b pr h) := by
  refine ⟨(isInertHom_toPart b.obj pr).isSurjHom, h.imp fun i hi j hj => hi ?_⟩
  exact List.mem_singleton.1 hj ▸ (partEquiv b.obj pr j).2

/-- The projections to proper parts. -/
abbrev IsPartObj (b : Stage S p) : ObjectProperty (KillCat b) :=
  fun e => ∃ pr h, e.obj = partBelow b pr h

/-- The points of a member of a list of a composite occur in one of the first morphism. -/
theorem exists_mem_of_mem_comp (f : x ⟶ y) (g : y ⟶ z) {i : Pts x} {t : Pts z}
    (h : i ∈ fibreList (f ≫ g) t) : ∃ s, i ∈ fibreList f s := by
  rw [fibreList_comp, List.mem_flatMap] at h
  exact h.imp fun _ hs => hs.2

/-- The projection to a part is epimorphic. -/
theorem toPart_cancel {pr : Pts x → Prop} {g g' : part x pr ⟶ y}
    (h : toPart x pr ≫ g = toPart x pr ≫ g') : g = g' :=
  (existsUnique_fac_toPart (toPart x pr ≫ g') fun t i hi => by
    obtain ⟨j, hj⟩ := exists_mem_of_mem_comp _ _ hi
    exact List.mem_singleton.1 hj ▸ (partEquiv x pr j).2).unique h rfl

/-- **The surjections that forget a point reflect onto the projections to proper parts.** -/
theorem hasReflections_isPartObj (b : Stage S p) : HasReflections (IsPartObj b) := by
  intro e _
  obtain ⟨hsurj, hkill⟩ := e.property
  let pr : Pts b.obj → Prop := fun i => ∃ t, i ∈ fibreList (arrow e.obj) t
  have hpr : ∃ i, ¬ pr i := hkill.imp fun i hi ⟨t, ht⟩ => hi t ht
  obtain ⟨h, hh, huniq⟩ := existsUnique_fac_toPart (p := pr) (arrow e.obj) fun t i hi => ⟨t, hi⟩
  let z : KillCat b := ⟨partBelow b pr hpr, isKillPart_partBelow b pr hpr⟩
  refine ⟨z, ObjectProperty.homMk (belowHom (e' := z.obj) h hh), ⟨⟨pr, hpr, rfl⟩,
    fun {e'} he' k => ?_⟩⟩
  obtain ⟨⟨e', hk'⟩, pr', hpr', rfl⟩ : ∃ e'' : KillCat b, ∃ pr' hpr',
      (⟨partBelow b pr' hpr', isKillPart_partBelow b pr' hpr'⟩ : KillCat b) = e' := by
    obtain ⟨pr', hpr', he⟩ := he'
    exact ⟨e', pr', hpr', ObjectProperty.FullSubcategory.ext he.symm⟩
  have hk : toPart b.obj pr' ≫ belowArrow k.hom = arrow e.obj := belowArrow_comm k.hom
  obtain ⟨m, hm, hmu⟩ := existsUnique_fac_toPart (p := pr') (toPart b.obj pr) fun t i hi => by
    obtain ⟨s, hs⟩ : pr i := List.mem_singleton.1 hi ▸ (partEquiv b.obj pr t).2
    obtain ⟨j, hj⟩ := exists_mem_of_mem_comp _ _ (hk.symm ▸ hs :
      i ∈ fibreList (toPart b.obj pr' ≫ belowArrow k.hom) s)
    exact List.mem_singleton.1 hj ▸ (partEquiv b.obj pr' j).2
  refine ⟨ObjectProperty.homMk (belowHom (e := z.obj) (e' := partBelow b pr' hpr') m hm), ?_,
    fun n _ => ?_⟩
  · refine ObjectProperty.hom_ext _ (belowHom_ext ?_)
    refine toPart_cancel (Eq.trans ?_ hk.symm)
    change toPart b.obj pr' ≫ m ≫ h = arrow e.obj
    rw [← Category.assoc, hm, hh]
  · exact ObjectProperty.hom_ext _ (belowHom_ext (hmu _ (belowArrow_comm n.hom)))

end FieldTheoryResults.DefectTriple.LetterFibre

end
