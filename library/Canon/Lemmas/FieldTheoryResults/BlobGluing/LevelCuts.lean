/-
Cuts of cylinders and of lower parts at a level.
-/
import Canon.Lemmas.FieldTheoryResults.BlobGluing.CutShape
import Canon.BlobComplex.BoundaryFields

/-!
# Cuts at a level

A cylinder cut at a level, and the part of a collared gluing below a level cut at a lower one,
are cuts with product sides.  So the pieces of a split field with standard boundary values have
standard boundary values, with one label on the level.

## Main definitions

* `FieldTheoryResults.BlobGluing.topShape`, `FieldTheoryResults.BlobGluing.bottomShape`: the ends of a cylinder.
* `FieldTheoryResults.BlobGluing.lowerShape`: the end of a lower part.
* `FieldTheoryResults.BlobGluing.cylinderCut`, `FieldTheoryResults.BlobGluing.lowerCut`: the cuts.

## Main results

* `FieldTheoryResults.BlobGluing.exists_bd_of_glue_cylinder`: the pieces of a split cylinder field.
* `FieldTheoryResults.BlobGluing.exists_bd_of_glue_lower`: the pieces of a split field on a lower part.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {k : ℕ}

/-- A cylinder seen from its top. -/
def topShape (Y : Manifold k) {s t : ℝ} (h : s < t) : EndShape (Y.cylinder h) Y Y h where
  parts := ⟨Y.cylinderParts h, Y.continuous_cylinderParts h⟩
  near := ⟨t, right_mem_Icc.2 h.le⟩
  far := ⟨s, left_mem_Icc.2 h.le⟩
  ends := Or.inl ⟨rfl, rfl⟩
  corner := Homeomorph.refl _
  surjective := Y.cylinderParts_surjective h
  inl_injective := by
    rintro (y | y) (z | z) he <;> have he := congrArg Subtype.val he
    · exact congrArg Sum.inl (congrArg Prod.fst he)
    · exact (h.ne (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
    · exact (h.ne' (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
    · exact congrArg Sum.inr (congrArg Prod.fst he)
  side_injective _ _ e := Prod.ext (Subtype.ext (congrArg Prod.fst (congrArg Subtype.val e)))
    (Prod.ext_iff.1 (congrArg Subtype.val e)).2
  outer_eq_side_iff a q := by
    constructor
    · intro e
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
      exact ⟨h₂.symm, h₁⟩
    · rintro ⟨hq, rfl⟩
      exact Subtype.ext (Prod.ext rfl hq.symm)
  end_eq_side_iff a q := by
    constructor
    · intro e
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
      exact ⟨h₂.symm, h₁⟩
    · rintro ⟨hq, rfl⟩
      exact Subtype.ext (Prod.ext rfl hq.symm)

/-- A cylinder seen from its bottom. -/
def bottomShape (Y : Manifold k) {s t : ℝ} (h : s < t) : EndShape (Y.cylinder h) Y Y h where
  parts := (topShape Y h).parts.comp
    ⟨Sum.map Sum.swap id, continuous_sum_swap.sumMap continuous_id⟩
  near := ⟨s, left_mem_Icc.2 h.le⟩
  far := ⟨t, right_mem_Icc.2 h.le⟩
  ends := Or.inr ⟨rfl, rfl⟩
  corner := Homeomorph.refl _
  surjective := (topShape Y h).surjective.comp
    (Sum.map_surjective.2 ⟨Sum.swap_rightInverse.surjective, Function.surjective_id⟩)
  inl_injective := (topShape Y h).inl_injective.comp Sum.swap_leftInverse.injective
  side_injective := (topShape Y h).side_injective
  outer_eq_side_iff := (topShape Y h).end_eq_side_iff
  end_eq_side_iff := (topShape Y h).outer_eq_side_iff

/-- A cylinder cut at a level. -/
def cylinderCut (Y : Manifold k) {r s t : ℝ} (h : r < s) (h' : s < t) :
    CutShape (Y.cylinderGlue h h') Y Y h h' where
  left := topShape Y h
  right := bottomShape Y h'
  fst_eq _ := rfl
  snd_eq _ := rfl
  parts := Y.cylinderParts (h.trans h')
  surjective := Y.cylinderParts_surjective _
  parts_inl _ := rfl
  parts_inr _ := rfl
  parts_side_left _ := rfl
  parts_side_right _ := rfl

variable {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p')

/-- A lower part seen from its top. -/
def lowerShape {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    EndShape (X.lower h0 h1) Y p.rest h0 where
  parts := ⟨X.lowerParts h0 h1, X.continuous_lowerParts h0 h1⟩
  near := ⟨t, right_mem_Icc.2 h0.le⟩
  far := ⟨0, left_mem_Icc.2 h0.le⟩
  ends := Or.inl ⟨rfl, rfl⟩
  corner := p.seamHomeo
  surjective := X.lowerParts_surjective h0 h1
  inl_injective := X.lowerParts_inl_injective h0 h1
  side_injective a b e := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (X.collarIncl_injective h0 h1 (congrArg Subtype.val e))
    exact Prod.ext (Subtype.ext h₁) h₂
  outer_eq_side_iff a q := by
    constructor
    · intro e
      obtain ⟨h₁, h₂⟩ := (X.leftIncl_eq_collarIncl_iff h0 h1 _ _).1 (congrArg Subtype.val e)
      refine ⟨Subtype.ext h₂, p.restIncl_injective ?_⟩
      exact (Subtype.ext h₁.symm).trans (BoundaryPart.restIncl_seamHomeo_apply p q.1).symm
    · rintro ⟨hq, rfl⟩
      refine Subtype.ext ((X.leftIncl_eq_collarIncl_iff h0 h1 _ _).2
        ⟨congrArg Subtype.val (BoundaryPart.restIncl_seamHomeo_apply p q.1).symm, ?_⟩)
      exact congrArg Subtype.val hq
  end_eq_side_iff y q := by
    constructor
    · intro e
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (X.collarIncl_injective h0 h1 (congrArg Subtype.val e))
      exact ⟨h₂.symm, h₁⟩
    · rintro ⟨hq, rfl⟩
      exact Subtype.ext (congrArg (X.collarIncl h0 h1) (Prod.ext rfl hq.symm))

/-- A lower part cut at a lower level. -/
def lowerCut {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1) :
    CutShape (X.lowerGlue hr h hs) p.rest Y hr h where
  left := lowerShape X hr (h.trans hs)
  right := bottomShape Y h
  fst_eq _ := rfl
  snd_eq _ := rfl
  parts := X.lowerParts (hr.trans h) hs
  surjective := X.lowerParts_surjective _ _
  parts_inl _ := rfl
  parts_inr _ := rfl
  parts_side_left _ := rfl
  parts_side_right _ := rfl

section Values

variable {N : ℕ} (S : SystemOfFields N)

/-- The identification inside the boundary carries the value of a restricting field. -/
theorem cornerValue_seamHomeo : ∀ {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) {d : S.BoundaryValue Y} {c : S.Field p.rest}, p.Restricts d c →
      CornerValue S p.seamHomeo d c
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, h => h

/-- A field on `Y` with boundary value `d` has it on its rim. -/
theorem cornerValue_refl : ∀ {k : ℕ} (Y : Manifold k) {d : S.BoundaryValue Y} {a : S.Field Y},
    S.HasBoundary a d → CornerValue S (Homeomorph.refl ↥Y.rim) d a
  | 0, _, _, _, _ => trivial
  | _ + 1, Y, d, _, h => (S.map_refl Y.boundary d).trans h.symm

end Values

variable {n : ℕ} (S : SystemOfFields (n + 1))

/-- The standard boundary value of a cylinder has the form of a cut. -/
theorem hasValue_cylinderField {Y : Manifold n} {r s t : ℝ} (h : r < s) (h' : s < t)
    {d : S.BoundaryValue Y} (a b : S.EndField Y d) :
    (cylinderCut Y h h').HasValue S n.le_succ d a.1 b.1
      (S.cylinderField Y d (h.trans h') a b) :=
  ⟨cornerValue_refl S Y a.2, cornerValue_refl S Y b.2, S.assembles_cylinderField Y d _ a b⟩

/-- The ends of a cylinder in the other order. -/
theorem eq_cylinderField_of_bottom {Y : Manifold n} {s t : ℝ} (h : s < t)
    {d : S.BoundaryValue Y} (a b : S.EndField Y d) {z : S.Field (Y.cylinder h).boundary}
    (H : S.Assembles (bottomShape Y h).parts
      (S.sumEquiv _ _ (S.sumEquiv Y Y (b.1, a.1), S.sideField Y n.le_succ d h)) z) :
    z = S.cylinderField Y d h a b := by
  refine H.unique ?_
  have h₁ := SystemOfFields.Assembles.homeo (S := S)
    (Manifold.sumMap (Manifold.swap Y Y) (Homeomorph.refl (Y.side h)))
    (S.sumEquiv _ _ (S.sumEquiv Y Y (b.1, a.1), S.sideField Y n.le_succ d h))
  rw [show S.map (Manifold.sumMap (Manifold.swap Y Y) (Homeomorph.refl (Y.side h))) _ =
      S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h) from
    (S.map_sumEquiv _ _ _ _).trans (congrArg _ (Prod.ext (S.map_sumComm Y Y b.1 a.1)
      (S.map_refl _ _)))] at h₁
  refine (h₁.comp (S.assembles_cylinderField Y d h a b)).congr_map fun u => ?_
  rcases u with (u | u) | u <;> rfl

/-- The pieces of a split cylinder field with standard boundary value have standard boundary
values. -/
theorem exists_bd_of_glue_cylinder {Y : Manifold n} {r s t : ℝ} (h : r < s) (h' : s < t)
    {d : S.BoundaryValue Y} {a b : S.EndField Y d} {x : S.Field (Y.cylinder h)}
    {y : S.Field (Y.cylinder h')} {w : S.Field (Y.cylinder (h.trans h'))}
    (hw : S.bd w = S.cylinderField Y d (h.trans h') a b)
    (hxy : S.glue (Y.cylinderGlue h h') (S.sumEquiv _ _ (x, y)) = some w) :
    ∃ e, S.bd x = S.cylinderField Y d h a e ∧ S.bd y = S.cylinderField Y d h' e b := by
  obtain ⟨e, he, hx, hy⟩ := (cylinderCut Y h h').exists_bd_of_glue S
    (hw.symm ▸ hasValue_cylinderField S h h' a b) hxy
  exact ⟨⟨e, he⟩, S.eq_cylinderField hx, eq_cylinderField_of_bottom S h' ⟨e, he⟩ b hy⟩

variable {M M' : Manifold (n + 1)} {Y : Manifold n} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p') {d : S.BoundaryValue Y}
  {c : S.Field p.rest} (hc : p.Restricts d c)

/-- The standard boundary value of a lower part has the form of a cut. -/
theorem hasValue_lowerField {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1)
    (b : S.EndField Y d) :
    (lowerCut X hr h hs).HasValue S n.le_succ d c b.1 (S.lowerField X hc (hr.trans h) hs b) :=
  ⟨cornerValue_seamHomeo S p hc, cornerValue_refl S Y b.2,
    S.assembles_lowerField X hc (hr.trans h) hs b⟩

/-- The pieces of a split field on a lower part with standard boundary value have standard
boundary values. -/
theorem exists_bd_of_glue_lower {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1)
    {b : S.EndField Y d} {x : S.Field (X.lower hr (h.trans hs))} {y : S.Field (Y.cylinder h)}
    {w : S.Field (X.lower (hr.trans h) hs)}
    (hw : S.bd w = S.lowerField X hc (hr.trans h) hs b)
    (hxy : S.glue (X.lowerGlue hr h hs) (S.sumEquiv _ _ (x, y)) = some w) :
    ∃ e, S.bd x = S.lowerField X hc hr (h.trans hs) e ∧ S.bd y = S.cylinderField Y d h e b := by
  obtain ⟨e, he, hx, hy⟩ := (lowerCut X hr h hs).exists_bd_of_glue S
    (hw.symm ▸ hasValue_lowerField S X hc hr h hs b) hxy
  exact ⟨⟨e, he⟩, hx.unique (S.assembles_lowerField X hc hr (h.trans hs) ⟨e, he⟩),
    eq_cylinderField_of_bottom S h ⟨e, he⟩ b hy⟩

end FieldTheoryResults.BlobGluing

end
