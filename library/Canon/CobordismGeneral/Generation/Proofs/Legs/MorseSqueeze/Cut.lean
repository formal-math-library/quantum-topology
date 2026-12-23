import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Regular

/-!
# Squeezed families of a slot

In a step with one new point in each member which contains with a family all its pieces, cutting a
family to other intervals keeps it new, with the same slot, as soon as the new points stay in the
box, in their slots.  The squeeze about the centres does this.  So it deforms a map into the new
families of a slot within these families.

## Main definitions

* `CobordismGeneral.Generation.IsCentredStep.morseSqueezeSlotSweep`: the squeeze within a slot.
* `CobordismGeneral.Generation.IsCentredStep.morseSqueezeMap`: the squeezed map.

## Main results

* `CobordismGeneral.Generation.IsCentredStep.regrid_mem_slotPart`: cut families keep their slot.
* `CobordismGeneral.Generation.IsCentredStep.isHomotopic_morseSqueezeMap`: the squeezed map is
  homotopic to the map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord)
open Local (Index Sub boundary part)
open Sites (Sweep IsRegridding regrid isPiece_regrid mem_total_regridFamily_iff)

namespace IsCentredStep

variable {n : ℕ} {D : FieldType (n + 1)} {G₀ : Tower.PointProperty D}
  {hG₀ : Tower.IsPointProperty G₀} {W : Sub (fieldBord D)} (h : IsCentredStep hG₀ W)
  (hher : Stage.IsHereditary W 0) {d : Index (n + 1)}
  (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)
include h hher

/-- **Cut families keep their slot** when their new points stay in the box, in their slots. -/
theorem regrid_mem_slotPart {L : SimplexCategoryᵒᵖ}
    (z : (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t : SSet.{0}).obj L)
    {b : ℕ} {c : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len)}
    {J : IntervalGrid (fun i ↦ (d.2.unop i).len) b}
    (hw : IsRegridding (a := ⦋b⦌) (z.1.1 : StructuredFamily (fieldStructure D) _ _ _) c J)
    (hkeep : ∀ (e : Ambient (n + 1)) (s : Canon.TopologicalSimplex b),
      IsNewPoint G₀ L z.1.1 (e, c s) → (e.2, s) ∈ J.box ∧
        ∀ r, Sites.slot (J r) (e.2 r) s =
          Sites.slot ((family z.1.1).intervals r) (e.2 r) (c s)) :
    ∃ hmem : (regrid hw : ((fieldBord D).obj d).obj (op ⦋b⦌)) ∈
        (Sub.newPart (W := W) h.mem_of_simplicial d).obj _,
      (⟨_, hmem⟩ : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj _) ∈
        (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t).obj _ := by
  obtain ⟨⟨z, hz⟩, hzt⟩ := z
  obtain ⟨p, hp, hpt⟩ := (h.mem_slotPart_iff t ⟨z, hz⟩).1 hzt
  obtain ⟨c₀, -, hc₀⟩ := h.exists_centre hz.1 hp
  set s : Canon.TopologicalSimplex b := stdSimplex.vertex 0
  have hnew : IsNewPoint G₀ L z (c₀ (c s), c s) := (hc₀ _).2 rfl
  obtain ⟨hbox, hslot⟩ := hkeep _ s hnew
  have hW : W.Mem (regrid hw : ((fieldBord D).obj d).obj (op ⦋b⦌)) :=
    hher _ _ _ (isPiece_regrid hw) hz.1
  have hq : ((c₀ (c s), s) : Point (n + 1) b) ∈
      (regrid hw : StructuredFamily (fieldStructure D) _ _ _).family.total :=
    (mem_total_regridFamily_iff hw).2 ⟨hbox, hnew.1⟩
  have hqnew : IsNewPoint G₀ (op ⦋b⦌) (regrid hw : ((fieldBord D).obj d).obj (op ⦋b⦌))
      (c₀ (c s), s) :=
    ⟨hq, mt (hG₀.congr (Tower.isAlikeAt_of_isPiece (isPiece_regrid hw) ⟨_, hq⟩)).1 hnew.2⟩
  have hmem : (regrid hw : ((fieldBord D).obj d).obj (op ⦋b⦌)) ∈
      (Sub.newPart (W := W) h.mem_of_simplicial d).obj _ :=
    ⟨hW, fun hold ↦ (mem_pointSub_iff hG₀ _).1 hold _ hqnew⟩
  refine ⟨hmem, (h.mem_slotPart_iff t ⟨_, hmem⟩).2 ⟨⟨_, hq⟩, hqnew, ?_⟩⟩
  have hzp : slotAt z ⟨_, hnew.1⟩ = t.1 :=
    ((h.isSiteMarking d).slotAt_eq hz hnew hp).trans hpt
  obtain ⟨hpart, hslots⟩ := (slotAt_eq_iff t z ⟨_, hnew.1⟩).1 hzp
  exact (slotAt_eq_iff t _ ⟨_, hq⟩).2 ⟨⟨hbox, hpart⟩, fun r ↦ (hslot r).trans (hslots r)⟩

/-! ### The squeeze within a slot -/

variable (hcrit : ∀ {L : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
    {p : Point (n + 1) L.unop.len}, W.Mem z → IsNewPoint G₀ L z p →
      IsCentre (z : StructuredFamily (fieldStructure D) _ _ _) p.1 p.2)
  {K : SSet.{0}}
  (π : K ⟶ (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t : SSet.{0}))
  (p : ℕ)
  (c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    C(Canon.TopologicalSimplex L.unop.len, Ambient (n + 1)))
  (β α : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (hβ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, β x s ∈ Ioc (0 : ℝ) 1)
  (hα : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, α x s ∈ Ioc (0 : ℝ) 1)
  (hc : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) (q : Point (n + 1) L.unop.len),
    IsCentre ((π.app L x).1.1 : StructuredFamily (fieldStructure D) _ _ _) q.1 q.2 ↔
      q.1 = c x q.2)
  (hcnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    c (K.map f x) s = c x (Canon.TopologicalSimplex.map f.unop s))
  (hβnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    β (K.map f x) s = β x (Canon.TopologicalSimplex.map f.unop s))
  (hαnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    α (K.map f x) s = α x (Canon.TopologicalSimplex.map f.unop s))
  (hfold : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s,
    HasNarrowFold ((π.app L x).1.1 : StructuredFamily (fieldStructure D) _ _ _) s p
      (pointTimes (c x) s) (α x s) (β x s))

/-- A map into the new families of a slot, as one into all families. -/
abbrev slotFamilies : K ⟶ (fieldBord D).obj d :=
  π ≫ (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t).ι ≫
    (Sub.newPart (W := W) h.mem_of_simplicial d).ι

include hcrit in
/-- The values of the squeeze lie in the slot. -/
theorem morseSqueezeSweep_mem {L : SimplexCategoryᵒᵖ} (x : K.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    ∃ hmem : (morseSqueezeSweep (h.slotFamilies t π) p c β α hβ hα hc hcnat hβnat hαnat
        hfold).value x w ∈ (Sub.newPart (W := W) h.mem_of_simplicial d).obj _,
      (⟨_, hmem⟩ : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj _) ∈
        (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t).obj _ :=
  h.regrid_mem_slotPart hher t (π.app L x) _ fun e s he ↦ by
    obtain rfl : e = c x (w s).1 := (hc x (e, (w s).1)).1 (hcrit (π.app L x).1.2.1 he)
    exact ⟨(MovingGrid.mem_box_grid _ _).2 (mem_span_morseSqueezeGrid (hc x) (w s)),
      fun r ↦ slot_morseSqueezeGrid w r s⟩

/-- **The squeeze within a slot.** -/
def morseSqueezeSlotSweep :
    Sweep K (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t : SSet.{0}) :=
  ((morseSqueezeSweep (h.slotFamilies t π) p c β α hβ hα hc hcnat hβnat hαnat hfold).lift _
    fun _ x _ w ↦ (h.morseSqueezeSweep_mem hher t hcrit π p c β α hβ hα hc hcnat hβnat hαnat
      hfold x w).choose).lift _
    fun _ x _ w ↦ (h.morseSqueezeSweep_mem hher t hcrit π p c β α hβ hα hc hcnat hβnat hαnat
      hfold x w).choose_spec

/-- The squeezed map into the slot. -/
def morseSqueezeMap :
    K ⟶ (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t : SSet.{0}) :=
  (h.morseSqueezeSlotSweep hher t hcrit π p c β α hβ hα hc hcnat hβnat hαnat hfold).finish

/-- **The squeezed map is homotopic to the map.** -/
theorem isHomotopic_morseSqueezeMap :
    Canon.IsHomotopic π
      (h.morseSqueezeMap hher t hcrit π p c β α hβ hα hc hcnat hβnat hαnat hfold) :=
  (h.morseSqueezeSlotSweep hher t hcrit π p c β α hβ hα hc hcnat hβnat hαnat
      hfold).isHomotopic_finish
    fun _ x ↦ Subtype.ext (Subtype.ext
      (morseSqueezeSweep_zero (h.slotFamilies t π) p c β α hβ hα hc hcnat hβnat hαnat hfold x))

end IsCentredStep

end CobordismGeneral.Generation
