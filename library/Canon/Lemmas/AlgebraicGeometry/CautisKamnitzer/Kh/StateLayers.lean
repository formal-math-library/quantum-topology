/-
The marked basis of the value of the layers of a state of a diagram.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.MarkedResolution
import Canon.Lemmas.Diagram.LayerModels

/-!
# The layers of a state

A state of a diagram without ends is a word of layers read from the top down: maxima, minima and
the two resolutions of the crossings.  For functors and dots on layers with the relations of the
dots next to a layer at models, the operators at the ends of the diagram are constant on the
circles of the state, so with as many dimensions as labellings the value at a model has a basis of
labellings on which the operators of the arcs act as markings.

## Main definitions

* `CautisKamnitzer.StateLayers.stateWord`
* `CautisKamnitzer.StateLayers.endDot`

## Main results

* `CautisKamnitzer.StateLayers.exists_marked_basis`
-/

open CategoryTheory

namespace CautisKamnitzer.StateLayers

open Diagram Diagram.Layered Diagram.Sliced FoamCat FlatResolution

/-- The layer of a piece at the place `i`, read downwards, a crossing being smoothed by `s`. -/
def layerStep (i : ℕ) (s : Bool) : Piece Bool PEmpty.{1} → LayerStep
  | .inl f => f.elim
  | .inr (.inl _) => .inl (false, i)
  | .inr (.inr (.inl _)) => .inl (true, i)
  | .inr (.inr (.inr (_, _, over))) => .inr ((decide (s = over), s), i)

/-- The layers of a state from the top down. -/
def stateWord : List TangleLayer → (ℕ → Bool) → List LayerStep
  | [], _ => []
  | l :: ls, σ => stateWord ls σ ++ [layerStep l.1.length (σ (crossings ls)) l.2.1]

theorem length_stateWord : ∀ (ls : List TangleLayer) (σ : ℕ → Bool),
    (stateWord ls σ).length = ls.length
  | [], _ => rfl
  | l :: ls, σ => by simp [stateWord, length_stateWord ls σ]

theorem stateWord_append : ∀ (P Q : List TangleLayer) (σ : ℕ → Bool),
    stateWord (P ++ Q) σ = stateWord Q σ ++ stateWord P fun n => σ (n + crossings Q)
  | [], _, _ => (List.append_nil _).symm
  | l :: P, Q, σ => by
    simp only [List.cons_append, stateWord, stateWord_append P Q σ, List.append_assoc]
    simp [crossings, List.countP_append]

/-- The layer of a piece starts from its upper ends and leads to its lower ends. -/
theorem afterLayer_layerStep (l : TangleLayer) (s : Bool) :
    afterLayer (layerStep l.1.length s l.2.1) (l.cod Bool.not PEmpty.elim).length =
      (l.dom Bool.not PEmpty.elim).length ∧
    ∀ R, IsLayerPath R (l.dom Bool.not PEmpty.elim).length →
      IsLayerPath (layerStep l.1.length s l.2.1 :: R) (l.cod Bool.not PEmpty.elim).length := by
  have h : afterLayer (layerStep l.1.length s l.2.1) (l.cod Bool.not PEmpty.elim).length =
      (l.dom Bool.not PEmpty.elim).length := by
    obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    all_goals
      simp [layerStep, afterLayer, FlatWord.afterStep, Layer.dom, Layer.cod, Piece.dom, Piece.cod]
    all_goals omega
  refine ⟨h, fun R hR => ?_⟩
  have hR' : IsLayerPath R (afterLayer (layerStep l.1.length s l.2.1)
      (l.cod Bool.not PEmpty.elim).length) := h.symm ▸ hR
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals
    refine ⟨?_, hR'⟩
    simp [FlatWord.afterStep, FlatWord.IsPath, Layer.cod, Piece.cod]

/-- The rest of layers that fit together fit together. -/
theorem isLayerPath_drop : ∀ {P R : List LayerStep} {n : ℕ}, IsLayerPath (P ++ R) n →
    IsLayerPath R (lastRow afterLayer P n)
  | [], _, _, h => h
  | _ :: P, _, _, h => isLayerPath_drop (P := P) (IsLayerPath.tail h)

theorem lastRow_append : ∀ (P R : List LayerStep) (n : ℕ),
    lastRow afterLayer (P ++ R) n = lastRow afterLayer R (lastRow afterLayer P n)
  | [], _, _ => rfl
  | _ :: P, R, _ => lastRow_append P R _

/-- The layers of a state lead from the top ends to the bottom ends. -/
theorem lastRow_stateWord : ∀ {ls : List TangleLayer} {u v : List Bool} (σ : ℕ → Bool),
    IsTanglePath u ls v → lastRow afterLayer (stateWord ls σ) v.length = u.length
  | [], _, _, _, h => (congrArg List.length h).symm
  | l :: ls, _, v, σ, h => by
    obtain ⟨rfl, h⟩ := h
    rw [stateWord, lastRow_append, lastRow_stateWord σ h]
    exact (afterLayer_layerStep l _).1

/-- The layers of a state fit together. -/
theorem isLayerPath_stateWord : ∀ {ls : List TangleLayer} {u v : List Bool} (σ : ℕ → Bool),
    IsTanglePath u ls v → ∀ R, IsLayerPath R u.length →
      IsLayerPath (stateWord ls σ ++ R) v.length
  | [], _, _, _, h, R, hR => congrArg List.length h ▸ hR
  | l :: ls, _, v, σ, h, R, hR => by
    obtain ⟨rfl, h⟩ := h
    simpa [stateWord] using isLayerPath_stateWord σ h _ ((afterLayer_layerStep l _).2 R hR)

universe w v v' u

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  (F : LayerFunctors.{w, v, v'} K C) (Base : C 0 → Prop)

/-- The place of a layer. -/
abbrev place : LayerStep → ℕ := Sum.elim Prod.snd Prod.snd

/-- The ends of a layer above (`true`) and below it, as read downwards. -/
def layerEnds : LayerStep → Bool → ℕ
  | .inl (b, _), side => if b = side then 2 else 0
  | .inr _, _ => 2

/-- The relations of the dots next to a layer, at models. -/
structure HasRelations : Prop where
  /-- A strand on the left. -/
  left {s n a} {B : List LayerStep} {X : C n} : F.IsModel Base n X → IsLayerPath (s :: B) n →
    a < place s → F.dotEnd (s :: B) X (B.length + 1, a) = F.dotEnd (s :: B) X (B.length, a)
  /-- A strand on the right. -/
  right {s n a} {B : List LayerStep} {X : C n} : F.IsModel Base n X → IsLayerPath (s :: B) n →
    place s + layerEnds s true + a < n →
      F.dotEnd (s :: B) X (B.length + 1, place s + layerEnds s true + a) =
        F.dotEnd (s :: B) X (B.length, place s + layerEnds s false + a)
  /-- The pair of a layer that turns back, above it. -/
  upper {s n} {B : List LayerStep} {X : C n} : F.IsModel Base n X → IsLayerPath (s :: B) n →
    (s = .inl (true, place s) ∨ ∃ h, s = .inr ((true, h), place s)) →
      F.dotEnd (s :: B) X (B.length + 1, place s) = F.dotEnd (s :: B) X (B.length + 1, place s + 1)
  /-- The pair of a layer that turns back, below it. -/
  lower {s n} {B : List LayerStep} {X : C n} : F.IsModel Base n X → IsLayerPath (s :: B) n →
    (s = .inl (false, place s) ∨ ∃ h, s = .inr ((true, h), place s)) →
      F.dotEnd (s :: B) X (B.length, place s) = F.dotEnd (s :: B) X (B.length, place s + 1)
  /-- The two strands of a vertical resolution. -/
  still {i n a h} {B : List LayerStep} {X : C n} : F.IsModel Base n X →
    IsLayerPath (.inr ((false, h), i) :: B) n → a < 2 →
      F.dotEnd (.inr ((false, h), i) :: B) X (B.length + 1, i + a) =
        F.dotEnd (.inr ((false, h), i) :: B) X (B.length, i + a)

variable {F Base} {D : TangleDiagram [] []}

/-- The operator of a point of a line of the diagram in a state. -/
def endDot (F : LayerFunctors.{w, v, v'} K C) (D : TangleDiagram [] []) (σ : ℕ → Bool) (X : C 0)
    (p : ℕ × ℕ) : Module.End K ((F.along (stateWord D.1 σ) 0).obj X) :=
  F.dotEnd (stateWord D.1 σ) X (D.1.length - p.1, p.2)

/-- The operators are constant along the smoothed pieces. -/
theorem isConstantAlong_endDot (hc : F.IsCompatible) (hM : F.HasModels Base)
    (hR : HasRelations F Base) {X : C 0} (hX : F.IsModel Base 0 X) (σ : ℕ → Bool) :
    IsConstantAlong D.toSliced σ (endDot F D σ X) := by
  refine isConstantAlong_of_pad fun j hj => ?_
  obtain ⟨P, l, S, hD, rfl, hrow, hcr⟩ := exists_layer_of_lt hj
  have hpath : IsTanglePath [] (P ++ l :: S) [] := hD ▸ D.2
  have hS : IsTanglePath (l.cod Bool.not PEmpty.elim) S [] := isTanglePath_after hpath
  set s := layerStep l.1.length (σ (crossings S)) l.2.1 with hs
  set B := stateWord P fun n => σ (n + crossings (l :: S))
  have hW : stateWord D.1 σ = stateWord S σ ++ s :: B := by
    rw [hD, stateWord_append]
    simp [stateWord, B, hs]
  have hA : IsLayerPath (stateWord S σ ++ s :: B) 0 := by
    have := isLayerPath_stateWord σ D.2 [] rfl
    rwa [List.append_nil, hW] at this
  have hk : lastRow afterLayer (stateWord S σ) 0 = (l.cod Bool.not PEmpty.elim).length :=
    lastRow_stateWord σ hS
  have hsB : IsLayerPath (s :: B) (l.cod Bool.not PEmpty.elim).length := hk ▸ isLayerPath_drop hA
  have hlen : B.length = P.length := length_stateWord _ _
  have hline : ∀ a, endDot F D σ X (S.length, a) =
      F.dotEnd (stateWord D.1 σ) X (B.length + 1, a) ∧ endDot F D σ X (S.length + 1, a) =
      F.dotEnd (stateWord D.1 σ) X (B.length, a) := fun a => by
    have h : D.1.length = P.length + 1 + S.length := by rw [hD]; simp; omega
    constructor <;> rw [endDot, h, hlen] <;> congr 2 <;> omega
  -- a relation next to the layer holds in the state
  have key : ∀ {p q : ℕ × ℕ}, p.1 ≤ B.length + 1 → q.1 ≤ B.length + 1 →
      (∀ Y, F.IsModel Base (l.cod Bool.not PEmpty.elim).length Y →
        F.dotEnd (s :: B) Y p = F.dotEnd (s :: B) Y q) →
      F.dotEnd (stateWord D.1 σ) X p = F.dotEnd (stateWord D.1 σ) X q := fun hp hq h =>
    hW ▸ LayerFunctors.dotEnd_eq hc hM hA hX hp hq fun Y hY => by
      revert Y
      rw [hk]
      exact h
  refine ⟨l.1.length, l.2.2.length, elementaryPiece l.2.1, by simpa [layerRow, pad] using hrow, ?_⟩
  rw [hcr]
  simp only [linePoint]
  have hplace : place s = l.1.length := by
    obtain ⟨p, f | y | y | ⟨y, z, over⟩, q⟩ := l
    · exact f.elim
    all_goals rfl
  have hends : ∀ side, layerEnds s side = (elementaryPiece l.2.1).ends side := fun side => by
    obtain ⟨p, f | y | y | ⟨y, z, over⟩, q⟩ := l
    · exact f.elim
    all_goals simp [hs, layerStep, layerEnds, elementaryPiece, Elementary.ends]
    all_goals first
      | (cases side <;> simp)
      | (cases over <;> simp)
  have hcod : (l.cod Bool.not PEmpty.elim).length =
      l.1.length + (elementaryPiece l.2.1).ends true + l.2.2.length := by
    obtain ⟨p, f | y | y | ⟨y, z, over⟩, q⟩ := l
    · exact f.elim
    all_goals simp [Layer.cod, Piece.cod, elementaryPiece, Elementary.ends]
    all_goals first
      | omega
      | (cases over <;> simp <;> omega)
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun ⟨side, loc⟩ hl => ?_⟩
  · rw [(hline a).1, (hline a).2]
    exact key le_rfl (Nat.le_succ _) fun Y hY => hR.left hY hsB (hplace ▸ ha)
  · rw [(hline _).1, (hline _).2]
    refine key le_rfl (Nat.le_succ _) fun Y hY => ?_
    rw [← hends, ← hends, ← hplace]
    exact hR.right hY hsB (by rw [hplace, hends, hcod]; omega)
  · obtain ⟨p, f | y | y | ⟨y, z, over⟩, q⟩ := l
    · exact f.elim
    all_goals dsimp only at hline hl ⊢
    · -- a maximum
      have hs' : s = .inl (false, p.length) := rfl
      rw [hs'] at hsB key
      have h := key (p := (B.length, p.length)) (q := (B.length, p.length + 1)) (Nat.le_succ _)
        (Nat.le_succ _) fun Y hY => hR.lower hY hsB (Or.inl rfl)
      cases side <;> simp [elementaryPiece, Elementary.ends] at hl
      interval_cases loc <;>
        simp [elementaryPiece, smoothThrough, Elementary.through, (hline _).2, h]
    · -- a minimum
      have hs' : s = .inl (true, p.length) := rfl
      rw [hs'] at hsB key
      have h := key (p := (B.length + 1, p.length)) (q := (B.length + 1, p.length + 1)) le_rfl
        le_rfl fun Y hY => hR.upper hY hsB (Or.inl rfl)
      cases side <;> simp [elementaryPiece, Elementary.ends] at hl
      interval_cases loc <;>
        simp [elementaryPiece, smoothThrough, Elementary.through, (hline _).1, h]
    · -- a crossing
      have hl : loc < 2 := by cases over <;> simpa [elementaryPiece, Elementary.ends] using hl
      by_cases hso : σ (crossings S) = over
      · have hs' : s = .inr ((true, σ (crossings S)), p.length) := by simp [hs, layerStep, hso]
        rw [hs'] at hsB key
        have h₁ := key (p := (B.length + 1, p.length)) (q := (B.length + 1, p.length + 1)) le_rfl
          le_rfl fun Y hY => hR.upper hY hsB (Or.inr ⟨_, rfl⟩)
        have h₀ := key (p := (B.length, p.length)) (q := (B.length, p.length + 1))
          (Nat.le_succ _) (Nat.le_succ _) fun Y hY => hR.lower hY hsB (Or.inr ⟨_, rfl⟩)
        rw [hso]
        cases over <;> cases side <;> interval_cases loc <;>
          simp [elementaryPiece, smoothThrough, (hline _).1, (hline _).2, h₀, h₁]
      · have hs' : s = .inr ((false, σ (crossings S)), p.length) := by simp [hs, layerStep, hso]
        rw [hs'] at hsB key
        have hv₀ := key (p := (B.length + 1, p.length + 0)) (q := (B.length, p.length + 0)) le_rfl
          (Nat.le_succ _) fun Y hY => hR.still hY hsB two_pos
        have hv₁ := key (p := (B.length + 1, p.length + 1)) (q := (B.length, p.length + 1)) le_rfl
          (Nat.le_succ _) fun Y hY => hR.still hY hsB one_lt_two
        simp only [Nat.add_zero] at hv₀
        rw [show σ (crossings S) = !over by cases over <;> simpa using hso]
        cases over <;> cases side <;> interval_cases loc <;>
          simp [elementaryPiece, smoothThrough, (hline _).1, (hline _).2, hv₀, hv₁]

/-- Each place of a line of a state is an end of the diagram. -/
theorem exists_end_of_place {σ : ℕ → Bool} {t a : ℕ}
    (h : StepFunctors.IsPlace afterLayer (stateWord D.1 σ) 0 (t, a)) :
    ∃ g, IsEnd D.toSliced g ∧ (D.1.length - (linePoint g).1, (linePoint g).2) = (t, a) := by
  obtain ⟨P₀, S₀, he, hS₀, ha⟩ := h
  simp only at hS₀ ha
  have hlen := congrArg List.length he
  rw [length_stateWord, List.length_append, hS₀] at hlen
  have hPpos : P₀ ≠ [] := fun h0 => by
    subst h0
    exact Nat.not_lt_zero _ ha
  have hj : P₀.length - 1 < D.toSliced.length := by
    have := List.length_pos_iff.2 hPpos
    simp [TangleDiagram.toSliced]
    omega
  obtain ⟨P, l, S, hD, hS, hrow, -⟩ := exists_layer_of_lt hj
  have hW : stateWord D.1 σ =
      stateWord (l :: S) σ ++ stateWord P fun n => σ (n + crossings (l :: S)) := by
    rw [hD, stateWord_append]
  rw [hW] at he
  obtain ⟨rfl, -⟩ := List.append_inj he (by
    rw [length_stateWord, List.length_cons, hS]
    have := List.length_pos_iff.2 hPpos
    omega)
  have hpath : IsTanglePath [] (P ++ l :: S) [] := hD ▸ D.2
  have hk : lastRow afterLayer (stateWord (l :: S) σ) ([] : List Bool).length =
      (l.dom Bool.not PEmpty.elim).length :=
    lastRow_stateWord σ ⟨rfl, isTanglePath_after hpath⟩
  rw [List.length_nil] at hk
  rw [hk] at ha
  rw [length_stateWord, List.length_cons] at hlen
  refine ⟨(S.length, false, a), ?_, by simp [linePoint]; omega⟩
  show a < simpleEnds (layer D.toSliced S.length) false
  rw [layer_eq_of_getElem? (hS ▸ hrow), (simpleEnds_layerRow l).2]
  exact ha

/-- An end of the diagram is a place of a line of each state. -/
theorem isPlace_of_end {σ : ℕ → Bool} {g : ℕ × Bool × ℕ} (hg : IsEnd D.toSliced g) :
    StepFunctors.IsPlace afterLayer (stateWord D.1 σ) 0
      (D.1.length - (linePoint g).1, (linePoint g).2) := by
  obtain ⟨j, side, a⟩ := g
  obtain ⟨P, l, S, hD, rfl, hrow, -⟩ := exists_layer_of_lt (lt_length_of_lt_simpleEnds hg)
  have ha : a < simpleEnds (layerRow l) side := layer_eq_of_getElem? hrow ▸ hg
  have hpath : IsTanglePath [] (P ++ l :: S) [] := hD ▸ D.2
  have hS : IsTanglePath (l.cod Bool.not PEmpty.elim) S [] := isTanglePath_after hpath
  cases side
  · refine ⟨stateWord (l :: S) σ, stateWord P fun n => σ (n + crossings (l :: S)), ?_, ?_, ?_⟩
    · rw [hD, stateWord_append]
    · rw [length_stateWord]
      simp [linePoint, hD]
    · rw [(simpleEnds_layerRow l).2] at ha
      exact lt_of_lt_of_eq ha (lastRow_stateWord σ (ls := l :: S) (v := []) ⟨rfl, hS⟩).symm
  · refine ⟨stateWord S σ, stateWord (P ++ [l]) fun n => σ (n + crossings S), ?_, ?_, ?_⟩
    · rw [hD, show P ++ l :: S = (P ++ [l]) ++ S by simp, stateWord_append]
    · rw [length_stateWord]
      simp [linePoint, hD]
      omega
    · rw [(simpleEnds_layerRow l).1] at ha
      exact lt_of_lt_of_eq ha (lastRow_stateWord σ hS).symm

/-- **The marked basis of a state of a diagram.** -/
theorem exists_marked_basis {K : Type w} [Field K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
    {F : LayerFunctors.{w, v, v'} K C} {Base : C 0 → Prop} (hc : F.IsCompatible)
    (hM : F.HasModels Base) (hR : HasRelations F Base) {X : C 0} (hX : F.IsModel Base 0 X)
    (st : (toPD D.toSliced).State) (pt : (toPD D.toSliced).Edge → ℕ × ℕ)
    (hpt : ∀ e, ∃ g, IsEnd D.toSliced g ∧ IsArcAt D.toSliced g e ∧ pt e = linePoint g)
    (hdim : Module.finrank K ((F.along (stateWord D.1 (stateBit st)) 0).obj X) =
      2 ^ Fintype.card ((toPD D.toSliced).Circle st)) :
    ∃ b : Module.Basis ((toPD D.toSliced).Circle st → Bool) K
        ((F.along (stateWord D.1 (stateBit st)) 0).obj X),
      KhovanovB.CubeCommutes.ActsByMarking ((toPD D.toSliced).circleOf st)
        (fun e => endDot F D (stateBit st) X (pt e)) b := by
  have hw : IsSliced D.toSliced 0 0 := isSliced_map_layerRow D.2
  have hA : IsLayerPath (stateWord D.1 (stateBit st)) 0 := by
    simpa using isLayerPath_stateWord (stateBit st) D.2 [] rfl
  obtain ⟨g, hg, hsq⟩ := LayerFunctors.exists_generator hc hM hA hX
  have hplace : ∀ e, StepFunctors.IsPlace afterLayer (stateWord D.1 (stateBit st)) 0
      (D.1.length - (pt e).1, (pt e).2) := fun e => by
    obtain ⟨g', hg', -, he⟩ := hpt e
    rw [he]
    exact isPlace_of_end hg'
  have hconst := isConstantAlong_endDot (D := D) hc hM hR hX (stateBit st)
  obtain ⟨b, -, hb⟩ := KhovanovB.CubeCommutes.exists_labelling_basis
    ((toPD D.toSliced).circleOf_surjective st) (fun e => endDot F D (stateBit st) X (pt e))
    (fun e => hsq _ (hplace e)) (fun e e' => congrArg ModuleCat.Hom.hom
      (hc.dotAt_comm _ 0 _ _ (pt e').2 (pt e).2 (hplace e').le_length (hplace e).le_length X))
    (fun e e' h => by
      obtain ⟨g₁, hg₁, hge, he⟩ := hpt e
      obtain ⟨g₂, hg₂, hge', he'⟩ := hpt e'
      simp only [he, he']
      exact hge.eq_of_constant hw rfl hconst hg₁ hg₂ hge' h)
    g (fun S hgS hS => hg S hgS fun ⟨t, a⟩ hp v hv => by
      obtain ⟨g₁, hg₁, he₁⟩ := exists_end_of_place hp
      obtain ⟨e, he⟩ := exists_isArcAt hw rfl hg₁
      obtain ⟨g₂, hg₂, hge, he₂⟩ := hpt e
      rw [← he₁]
      show endDot F D (stateBit st) X (linePoint g₁) v ∈ S
      rw [he.eq_of_constant hw rfl hconst hg₁ hg₂ hge rfl, ← he₂]
      exact hS e v hv) hdim
  exact ⟨b, hb⟩

end CautisKamnitzer.StateLayers
