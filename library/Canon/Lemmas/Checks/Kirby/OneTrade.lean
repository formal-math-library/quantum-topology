/-
Front boundary equivalence follows from one trade and one blow-up.
-/
import Canon.Lemmas.Kirby.TradeCalculus

/-!
# One trade and one blow-up generate front boundary equivalence

A dotted unknot around several strands reduces to one around a single strand by slides and a
cancellation, and two unknots of opposite framings are deleted by slides and a trade.  So the
2-deformations, the trade around one strand and the blow-up of framing `1` generate all of front
boundary equivalence.

## Main definitions

* `Checks.OneTrade.Generated`: the equivalence relation that these moves generate.

## Main results

* `Checks.OneTrade.frontBoundaryEquiv_iff_generated`.
-/

open Kirby KirbyDiagram

namespace Checks.OneTrade

/-- The least equivalence relation, compatible with stacking and juxtaposition, that contains the
2-deformations, the trade of a dotted unknot around one strand and the deletion of a separate
unknot of framing `1`. -/
inductive Generated : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b → Prop
  | deformation {a b : ℕ} {f g : KirbyDiagram a b} : TwoDeformation f g → Generated f g
  | symm {a b : ℕ} {f g : KirbyDiagram a b} : Generated f g → Generated g f
  | trans {a b : ℕ} {f g h : KirbyDiagram a b} : Generated f g → Generated g h → Generated f h
  | comp_congr {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c} :
      Generated f f' → Generated g g' → Generated (f.comp g) (f'.comp g')
  | tensor_congr {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d} :
      Generated f f' → Generated g g' → Generated (f.tensor g) (f'.tensor g')
  | trade : Generated (ring 1) (meridianCircle 1)
  | blowUp : Generated (framedUnknot true) (KirbyDiagram.id 0)

/-- The generated relation passes into larger diagrams. -/
theorem Generated.fill {a b : ℕ} {f g : KirbyDiagram a b} (h : Generated f g) {A B : ℕ}
    (T : Context a b A B) : Generated (T.fill f) (T.fill g) := by
  induction T with
  | hole => exact h
  | compBelow u T ih => exact .comp_congr (.deformation (.refl u)) ih
  | compAbove T u ih => exact .comp_congr ih (.deformation (.refl u))
  | tensorLeft u T ih => exact .tensor_congr (.deformation (.refl u)) ih
  | tensorRight T u ih => exact .tensor_congr ih (.deformation (.refl u))

/-- The trade around any number of strands follows from the one around a single strand. -/
theorem Generated.trade_all (n : ℕ) : Generated (ring n) (meridianCircle n) := by
  obtain ⟨P, h, h'⟩ := Context.exists_fill_one n
  exact (Generated.deformation h).symm.trans ((Generated.trade.fill P).trans (.deformation h'))

/-- The blow-up of framing `-1` follows from the one of framing `1` and a trade. -/
theorem Generated.blowUp_neg : Generated (framedUnknot false) (KirbyDiagram.id 0) := by
  obtain ⟨n, P, h, h'⟩ := HandlebodyCat.exists_trade_framedUnknots
  have e : Generated ((framedUnknot true).tensor (framedUnknot false)) (KirbyDiagram.id 0) :=
    (Generated.deformation h).trans (((Generated.trade_all n).symm.fill P).trans (.deformation h'))
  have d : TwoDeformation ((KirbyDiagram.id 0).tensor (framedUnknot false)) (framedUnknot false) :=
    (TwoDeformation.comp_id _).symm.trans
      ((TwoDeformation.zero_tensor _).trans (TwoDeformation.id_comp _))
  have c : Generated ((KirbyDiagram.id 0).tensor (framedUnknot false))
      ((framedUnknot true).tensor (framedUnknot false)) :=
    .tensor_congr Generated.blowUp.symm (.deformation (.refl _))
  exact (Generated.deformation d).symm.trans (c.trans e)

/-- One trade and one blow-up generate front boundary equivalence. -/
theorem frontBoundaryEquiv_iff_generated {a b : ℕ} {f g : KirbyDiagram a b} :
    FrontBoundaryEquiv f g ↔ Generated f g := by
  constructor
  · intro h
    induction h with
    | deformation h => exact .deformation h
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp_congr _ _ ih ih' => exact ih.comp_congr ih'
    | tensor_congr _ _ ih ih' => exact ih.tensor_congr ih'
    | trade n => exact .trade_all n
    | blowUp p =>
      cases p
      · exact .blowUp_neg
      · exact .blowUp
  · intro h
    induction h with
    | deformation h => exact .deformation h
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp_congr _ _ ih ih' => exact ih.comp_congr ih'
    | tensor_congr _ _ ih ih' => exact ih.tensor_congr ih'
    | trade => exact .trade 1
    | blowUp => exact .blowUp true

end Checks.OneTrade
