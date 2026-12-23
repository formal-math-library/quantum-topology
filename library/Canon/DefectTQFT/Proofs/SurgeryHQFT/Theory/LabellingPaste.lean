/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndProduct
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingData

/-!
# Labellings of carried and pasted systems

A homeomorphism carries a labelling with its dual data.  Labellings of two pieces that agree
across the seam label the pasted system, and its dual data are the data of the pieces, pasted.

## Main definitions

* `DefectTQFT.SurgeryHQFT.Labelling.map`: the labelling carried by a homeomorphism.
* `DefectTQFT.SurgeryHQFT.Labelling.paste`: the labelling of a pasted system.

## Main results

* `DefectTQFT.SurgeryHQFT.Labelling.data_map`, `DefectTQFT.SurgeryHQFT.Labelling.data_paste`:
  their dual data.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w' v u

noncomputable section

namespace DefectTQFT

/-- Dual data with the same objects and the same coupons are equal. -/
theorem TetraSystem.DualData.eq_of_arrow_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {d d' : T.DualData C}
    (ho : d.obj = d'.obj) (hc : ∀ t, Arrow.mk (d.coupon t) = Arrow.mk (d'.coupon t)) : d = d' := by
  obtain ⟨o, m, f⟩ := d
  obtain ⟨o', m', f'⟩ := d'
  obtain rfl : o = o' := ho
  obtain rfl : f = f' := funext fun t => by
    have e := Arrow.mk_injective _ _ (hc t)
    exact e
  rfl

namespace SurgeryHQFT

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory) [PivotalCategoryB C] (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y)
  {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B : Set W} {B₁ : Set W₁} {B₂ : Set W₂} {T : TetraSystem W B} {T₁ : TetraSystem W₁ B₁}
  {T₂ : TetraSystem W₂ B₂}

/-- The labelling carried by a homeomorphism. -/
def Labelling.map (L : Labelling G T) (h : W ≃ₜ W₁) (hB : h '' B = B₁) :
    Labelling G (T.map h hB) where
  deg := L.deg
  trans := L.trans
  agree := L.agree

/-- A carried labelling has the carried data. -/
theorem Labelling.data_map (L : Labelling G T) (h : W ≃ₜ W₁) (hB : h '' B = B₁) :
    (L.map h hB).data c N hN = (L.data c N hN).map h hB :=
  rfl

/-- The coupons depend only on the degrees and the orientation. -/
theorem arrow_tetraCoupon_congr {g g' : Fin 4 → Fin 4 → G}
    {hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d}
    {hg' : ∀ a b d, a < b → b < d → g' a d = g' a b * g' b d} {p p' : Bool} (e : g = g')
    (e' : p = p') :
    Arrow.mk (tetraCoupon c N hN g hg p) = Arrow.mk (tetraCoupon c N hN g' hg' p') := by
  subst e e'
  rfl

variable {j₁ : C(W₁, W)} {j₂ : C(W₂, W)}

/-- Two labellings **agree across the seam** when faces that meet have the same degrees. -/
def Labelling.AgreeAcross (L₁ : Labelling G T₁) (L₂ : Labelling G T₂) (j₁ : W₁ → W)
    (j₂ : W₂ → W) : Prop :=
  ∀ a b, TetraSystem.IsSeamPair T₁ T₂ j₁ j₂ a b → ∀ i l : Fin 3, i < l →
    L₁.deg a.1 (a.2.succAbove i) (a.2.succAbove l) =
      L₂.deg b.1 (b.2.succAbove i) (b.2.succAbove l)

/-- **The labelling of a pasted system.** -/
def Labelling.paste (h : TetraSystem.CanPaste T₁ T₂ j₁ j₂ B) (L₁ : Labelling G T₁)
    (L₂ : Labelling G T₂) (hL : L₁.AgreeAcross L₂ j₁ j₂) : Labelling G h.paste where
  deg := Fin.addCases L₁.deg L₂.deg
  trans t := Fin.addCases (motive := fun t => ∀ a b d : Fin 4, a < b → b < d →
      Fin.addCases (motive := fun _ => Fin 4 → Fin 4 → G) L₁.deg L₂.deg t a d =
        Fin.addCases (motive := fun _ => Fin 4 → Fin 4 → G) L₁.deg L₂.deg t a b *
          Fin.addCases (motive := fun _ => Fin 4 → Fin 4 → G) L₁.deg L₂.deg t b d)
    (fun t => by simpa using L₁.trans t) (fun t => by simpa using L₂.trans t) t
  agree e e' he := by
    rcases TetraSystem.CanPaste.left_or_right e with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases (h.pasteMate_left a e').1 he with ⟨a', ha, rfl⟩ | ⟨b, hb, rfl⟩
      · simpa [TetraSystem.CanPaste.left] using L₁.agree a a' ha
      · simpa [TetraSystem.CanPaste.left, TetraSystem.CanPaste.right] using hL a b hb
    · rcases (h.pasteMate_right b e').1 he with ⟨b', hb, rfl⟩ | ⟨a, ha, rfl⟩
      · simpa [TetraSystem.CanPaste.right] using L₂.agree b b' hb
      · simpa [TetraSystem.CanPaste.left, TetraSystem.CanPaste.right] using
          fun i l hil => (hL a b ha i l hil).symm

/-- Labellings that agree across the seam colour paired faces alike. -/
theorem Labelling.AgreeAcross.obj_eq {L₁ : Labelling G T₁} {L₂ : Labelling G T₂}
    (hL : L₁.AgreeAcross L₂ j₁ j₂) (a : Fin T₁.card × Fin 4) (b : Fin T₂.card × Fin 4)
    (hab : TetraSystem.IsSeamPair T₁ T₂ j₁ j₂ a b) :
    (L₁.data c N hN).obj a = (L₂.data c N hN).obj b := by
  simp only [Labelling.data, faceColour]
  exact triangleColour_congr c (hL a b hab 0 1 (by decide)) (hL a b hab 1 2 (by decide))
    (hL a b hab 0 2 (by decide)) _ _

/-- **The data of a pasted labelling** are the data of the pieces, pasted. -/
theorem Labelling.data_paste (h : TetraSystem.CanPaste T₁ T₂ j₁ j₂ B) (L₁ : Labelling G T₁)
    (L₂ : Labelling G T₂) (hL : L₁.AgreeAcross L₂ j₁ j₂) :
    (L₁.paste h L₂ hL).data c N hN =
      TetraSystem.DualData.paste h (L₁.data c N hN) (L₂.data c N hN) (hL.obj_eq c N hN) := by
  have ho : ∀ e, ((L₁.paste h L₂ hL).data c N hN).obj e =
      (TetraSystem.DualData.paste h (L₁.data c N hN) (L₂.data c N hN) (hL.obj_eq c N hN)).obj e :=
    fun e => by
      rcases TetraSystem.CanPaste.left_or_right e with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · refine Eq.trans ?_ (TetraSystem.DualData.obj_paste_left h _ _ (hL.obj_eq c N hN) a).symm
        simp [Labelling.data, Labelling.paste, TetraSystem.CanPaste.left]
      · refine Eq.trans ?_ (TetraSystem.DualData.obj_paste_right h _ _ (hL.obj_eq c N hN) b).symm
        simp [Labelling.data, Labelling.paste, TetraSystem.CanPaste.right]
  refine TetraSystem.DualData.eq_of_arrow_eq (funext ho) fun t => ?_
  induction t using Fin.addCases with
  | left t =>
    refine Eq.trans ?_ (TetraSystem.DualData.coupon_paste_left h (L₁.data c N hN)
      (L₂.data c N hN) (hL.obj_eq c N hN) t).symm
    exact arrow_tetraCoupon_congr c N hN (hg := (L₁.paste h L₂ hL).trans _) (hg' := L₁.trans t)
      (p := h.paste.positive _) (Fin.addCases_left (motive := fun _ => Fin 4 → Fin 4 → G) t)
      (Fin.addCases_left (motive := fun _ => Bool) t)
  | right t =>
    refine Eq.trans ?_ (TetraSystem.DualData.coupon_paste_right h (L₁.data c N hN)
      (L₂.data c N hN) (hL.obj_eq c N hN) t).symm
    exact arrow_tetraCoupon_congr c N hN (hg := (L₁.paste h L₂ hL).trans _) (hg' := L₂.trans t)
      (p := h.paste.positive _) (Fin.addCases_right (motive := fun _ => Fin 4 → Fin 4 → G) t)
      (Fin.addCases_right (motive := fun _ => Bool) t)

end SurgeryHQFT

end DefectTQFT

end
