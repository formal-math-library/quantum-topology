/-
The twist of the formal bracket by a labelling of the pieces of a code.
-/
import Canon.Bridge.Proofs.BarNatan.CircleFlip
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseComposite

/-!
# The twist of a bracket by a labelling of the pieces

For a labelling `δ` of the pieces of a code, the twist acts on the smoothing at a state by the
flips of the labelled circles, with the sign of half the excess of the state over the empty one:
the excess counts the labelled `1`-smoothed crossings and the labelled circles, and all states
have one parity of it.  This is an involution of the bracket; it exchanges the maps of the two
readings of a step that a code does not tell apart.

## Main definitions

* `Canon.LinkHomology.twistEntry`, `Canon.LinkHomology.twistHom`: the twist;
* `Canon.LinkHomology.CommutesWithTwist`: the naturality of one entry.

## Main results

* `Canon.LinkHomology.twistHom_false`, `Canon.LinkHomology.twistHom_comp`: it is additive in `δ`;
* `Canon.LinkHomology.commutesWithTwist_ofCobordism`: a cobordism that keeps the labels commutes
  with the twists up to the sign given by its labelled Euler characteristic.
-/

noncomputable section

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram
open _root_.BarNatan (flipCircles flipCircles_comp flipCircles_empty colouredPieces
  ofCobordism_comp_flipCircles even_colouredPieces)

variable {D D' : LinkDiagram} (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (δ δ₂ : MarkedPoint D.toUnorientedDiagram → Bool)
  (δ' : MarkedPoint D'.toUnorientedDiagram → Bool)

/-- The circles of a state with a labelled point. -/
def twistCircles (B : Finset (Fin D.numCrossings)) : Finset (stateSmoothing hD B).Circle :=
  (Finset.univ.filter fun p => δ p = true).image (closedCircleOf hD B)

/-- The labels of the circles below and above a surface between two states. -/
def twistColour (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    Atom (stateSmoothing hD B) (stateSmoothing hD' B') → Bool :=
  Sum.elim (fun C => decide (C ∈ twistCircles hD δ B))
    (Sum.elim (fun C => decide (C ∈ twistCircles hD' δ' B')) fun i => i.elim0)

/-- The labelled `1`-smoothed crossings and the labelled circles of a state. -/
def excess (B : Finset (Fin D.numCrossings)) : ℤ :=
  (B.filter fun c => δ (.inl (c, 0)) = true).card + (twistCircles hD δ B).card

/-- The sign of the twist at a state. -/
def twistSign (B : Finset (Fin D.numCrossings)) : ℤ :=
  (((excess hD δ B - excess hD δ ∅) / 2).negOnePow : ℤ)

/-- The twist at a state: the signed flip of the labelled circles. -/
def twistEntry (B : Finset (Fin D.numCrossings)) : StateHom ℤ hD hD B B :=
  twistSign hD δ B • flipCircles (stateSmoothing hD B) (twistCircles hD δ B)

/-- The label of a place. -/
def placeLabel : (VirtualTangleDiagram.ofLinkDiagram D).Place → Bool :=
  Sum.elim (fun x => δ (.inl x)) fun i => i.elim0

variable {δ δ₂ δ'}

/-- All slots at a crossing have the label of the first. -/
theorem label_slot (hδ : D.IsPieceLabelling δ) (c : Fin D.numCrossings) (i : Fin 4) :
    δ (.inl (c, i)) = δ (.inl (c, 0)) := by
  have h : ∀ j : Fin 4, δ (.inl (c, j + 1)) = δ (.inl (c, j)) := fun j => hδ.turn (c, j)
  fin_cases i
  · rfl
  · exact h 0
  · exact (h 1).trans (h 0)
  · exact (h 2).trans ((h 1).trans (h 0))

/-- The places connected in a state have one label. -/
theorem stateSetoid_le_placeLabel (hδ : D.IsPieceLabelling δ)
    (B : Finset (Fin D.numCrossings)) :
    (VirtualTangleDiagram.ofLinkDiagram D).stateSetoid B ≤ Setoid.ker (placeLabel δ) := by
  refine Setoid.eqvGen_le ?_
  rintro (x | i) v (rfl | rfl)
  · exact (hδ.edge x).symm
  · exact (label_slot hδ x.1 x.2).trans (label_slot hδ x.1 _).symm
  all_goals exact i.elim0

/-- The points of one circle have one label. -/
theorem label_eq_of_circle (hδ : D.IsPieceLabelling δ) {B : Finset (Fin D.numCrossings)}
    {p q : MarkedPoint D.toUnorientedDiagram}
    (h : closedCircleOf hD B p = closedCircleOf hD B q) : δ p = δ q := by
  rcases p with x | k <;> rcases q with y | l
  · exact stateSetoid_le_placeLabel hδ B
      (((VirtualTangleDiagram.ofLinkDiagram D).mem_stateClass_iff B).1
        ((closedCircleOf_inl_eq_iff hD x y).1 h))
  · nomatch h
  · nomatch h
  · exact congrArg (fun k => δ (.inr k)) (Sum.inr_injective h)

/-- A circle is labelled when its points are. -/
theorem mem_twistCircles (hδ : D.IsPieceLabelling δ) {B : Finset (Fin D.numCrossings)}
    (p : MarkedPoint D.toUnorientedDiagram) :
    closedCircleOf hD B p ∈ twistCircles hD δ B ↔ δ p = true := by
  constructor
  · intro h
    obtain ⟨q, hq, h⟩ := Finset.mem_image.1 h
    exact (label_eq_of_circle hD hδ h).symm.trans (Finset.mem_filter.1 hq).2
  · exact fun h => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ p, h⟩)

/-- The circles that a colouring of a surface selects below. -/
theorem filter_twistColour_source (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    (Finset.univ.filter fun l => twistColour hD hD' δ δ' B B' (.inl l) = true) =
      twistCircles hD δ B := by
  ext l; simp [twistColour]

/-- The circles that a colouring of a surface selects above. -/
theorem filter_twistColour_target (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    (Finset.univ.filter fun l => twistColour hD hD' δ δ' B B' (.inr (.inl l)) = true) =
      twistCircles hD' δ' B' := by
  ext l; simp [twistColour]

section Saddle

variable {B B' : Finset (Fin D.numCrossings)} (hδ : D.IsPieceLabelling δ)

/-- The label of a piece between two states. -/
def pieceLabel (δ : MarkedPoint D.toUnorientedDiagram → Bool) :
    Finset (VirtualTangleDiagram.ofLinkDiagram D).Place ⊕ Fin D.numFreeCircles → Bool :=
  Sum.elim (fun C => decide (∃ x ∈ C, placeLabel δ x = true)) fun k => δ (.inr k)

include hδ in
/-- The piece through a point has its label. -/
theorem pieceLabel_closedPiece (p : MarkedPoint D.toUnorientedDiagram) :
    pieceLabel δ (closedPiece (C := (VirtualTangleDiagram.ofLinkDiagram
      D).toUnorientedVirtualTangleDiagram) B B' p) = true ↔ δ p = true := by
  rcases p with x | k
  · refine decide_eq_true_iff.trans ?_
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨z, hz, hyz⟩ := mem_sweepClass.1 hy
      obtain rfl := Finset.mem_singleton.1 hz
      exact ((sup_le (stateSetoid_le_placeLabel hδ B) (stateSetoid_le_placeLabel hδ B')) hyz).trans
          h
    · intro h
      exact ⟨.inl x, mem_sweepClass.2 ⟨_, Finset.mem_singleton_self _, Setoid.refl' _ _⟩, h⟩
  · exact Iff.rfl

include hδ in
/-- An atom between two states has the label of its piece. -/
theorem twistColour_iff_pieceLabel
    (a : Atom (stateSmoothing hD B) (stateSmoothing hD B')) :
    twistColour hD hD δ δ B B' a = true ↔ pieceLabel δ (atomPiece hD B B' a) = true := by
  rcases a with C | C | i
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    have e : atomPiece hD B B' (.inl (closedCircleOf hD B p)) = closedPiece B B' p := by
      rcases p with y | c
      exacts [congrArg Sum.inl (sweepClass_closureUnder (.inl rfl) _), rfl]
    rw [e]
    exact (decide_eq_true_iff.trans (mem_twistCircles hD hδ p)).trans
      (pieceLabel_closedPiece hδ p).symm
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    have e : atomPiece hD B B' (.inr (.inl (closedCircleOf hD B' p))) = closedPiece B B' p := by
      rcases p with y | c
      exacts [congrArg Sum.inl (sweepClass_closureUnder (.inr rfl) _), rfl]
    rw [e]
    exact (decide_eq_true_iff.trans (mem_twistCircles hD hδ p)).trans
      (pieceLabel_closedPiece hδ p).symm
  · exact i.elim0

include hδ in
/-- The components of a saddle keep the labels. -/
theorem twistColour_stateSaddle (h : B ⋖ B') :
    ∀ p ∈ (stateSaddle hD h).components, ∀ a ∈ p.boundary, ∀ b ∈ p.boundary,
      twistColour hD hD δ δ B B' a = twistColour hD hD δ δ B B' b := by
  intro p hp a ha b hb
  rw [Bool.eq_iff_iff, twistColour_iff_pieceLabel hD hδ, twistColour_iff_pieceLabel hD hδ,
    (atomPiece_eq_of_mem hD hp ha).1 hb]

include hδ in
/-- The labelled part of a saddle has Euler characteristic minus one when its crossing is
labelled, and zero otherwise. -/
theorem degree_colouredPieces_stateSaddle {c : Fin D.numCrossings} (hc : c ∉ B) :
    ((colouredPieces (stateSaddle hD (Finset.covBy_insert hc)).components
        (twistColour hD hD δ δ B (insert c B))).map ComponentData.degree).sum =
      -(if δ (.inl (c, 0)) = true then 1 else 0) := by
  have h : B ⋖ insert c B := Finset.covBy_insert hc
  set P : Finset (VirtualTangleDiagram.ofLinkDiagram D).Place ⊕ Fin D.numFreeCircles :=
    Sum.inl ((VirtualTangleDiagram.ofLinkDiagram D).sweepClass B (insert c B) {Sum.inl (c, 0)})
  set s : Finset (Finset (VirtualTangleDiagram.ofLinkDiagram D).Place ⊕ Fin D.numFreeCircles) :=
    Finset.univ.image (atomPiece hD B (insert c B))
  set mk : Finset (VirtualTangleDiagram.ofLinkDiagram D).Place ⊕ Fin D.numFreeCircles →
      ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD (insert c B))) := fun R =>
    { boundary := {z | atomPiece hD B (insert c B) z = R}
      degree := Sum.elim (fun C => -(({d ∈ insert c B \ B | Sum.inl (d, 0) ∈ C}).card : ℤ))
        (fun _ => 0) R
      dots := 0 }
  have hPs : P ∈ s :=
    Finset.mem_image.2 ⟨_, Finset.mem_univ _, atomPiece_stateAtom_target hD (Sum.inl (c, 0))⟩
  have hd : insert c B \ B = {c} := Finset.insert_sdiff_cancel hc
  have hsel : ∀ R ∈ s.val, (∃ a ∈ (mk R).boundary,
      twistColour hD hD δ δ B (insert c B) a = true) ↔ pieceLabel δ R = true := by
    intro R hR
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hR
    constructor
    · rintro ⟨b, hb, h⟩
      exact (Finset.mem_filter.1 hb).2 ▸ (twistColour_iff_pieceLabel hD hδ b).1 h
    · exact fun h => ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩,
        (twistColour_iff_pieceLabel hD hδ a).2 h⟩
  have hdeg : ∀ R ∈ s, (mk R).degree = -(if P = R then 1 else 0) := by
    intro R hR
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hR
    refine (card_changed_on_piece hD _ ⟨a, ha⟩).trans ?_
    rw [hd, Finset.filter_singleton]
    split_ifs <;> rfl
  have hlab : pieceLabel δ P = true ↔ δ (.inl (c, 0)) = true :=
    pieceLabel_closedPiece (B := B) (B' := insert c B) hδ (.inl (c, 0))
  change (((s.val.map mk).filter fun p => ∃ a ∈ p.boundary,
    twistColour hD hD δ δ B (insert c B) a = true).map ComponentData.degree).sum = _
  rw [Multiset.filter_map, Multiset.map_map]
  refine (congrArg (fun m => (m.map (ComponentData.degree ∘ mk)).sum)
    (Multiset.filter_congr (q := fun R => pieceLabel δ R = true) hsel)).trans ?_
  show ∑ R ∈ s.filter (fun R => pieceLabel δ R = true), (mk R).degree = _
  rw [Finset.sum_congr rfl fun R hR => hdeg R (Finset.mem_filter.1 hR).1,
    Finset.sum_neg_distrib, Finset.sum_ite_eq]
  refine congrArg Neg.neg (if_congr ?_ rfl rfl)
  exact Finset.mem_filter.trans ((and_iff_right hPs).trans hlab)

include hδ in
/-- All states have one parity of the excess. -/
theorem even_excess_sub (B : Finset (Fin D.numCrossings)) :
    Even (excess hD δ B - excess hD δ ∅) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert c B hc ih =>
    have h := even_colouredPieces _ (isUndotted_stateSaddle hD (Finset.covBy_insert hc)) _
      (twistColour_stateSaddle hD hδ (Finset.covBy_insert hc))
    replace h : Even (-(if δ (.inl (c, 0)) = true then 1 else 0 : ℤ) +
        (twistCircles hD δ B).card - (twistCircles hD δ (insert c B)).card) := by
      have e₁ := congrArg Finset.card (filter_twistColour_source hD hD (δ := δ) (δ' := δ) B
        (insert c B))
      have e₂ := congrArg Finset.card (filter_twistColour_target hD hD (δ := δ) (δ' := δ) B
        (insert c B))
      exact (congrArg Even (congrArg₂ (· - ·) (congrArg₂ (· + ·)
        (degree_colouredPieces_stateSaddle hD hδ hc) (congrArg Nat.cast e₁))
        (congrArg Nat.cast e₂))).mp h
    have e : ((((insert c B).filter fun d => δ (.inl (d, 0)) = true).card : ℕ) : ℤ) =
        (B.filter fun d => δ (.inl (d, 0)) = true).card +
          (if δ (.inl (c, 0)) = true then 1 else 0) := by
      by_cases hl : δ (.inl (c, 0)) = true
      · rw [Finset.filter_insert, if_pos hl, if_pos hl,
          Finset.card_insert_of_notMem (by simp [hc])]
        simp
      · rw [Finset.filter_insert, if_neg hl, if_neg hl, add_zero]
    simp only [excess, e] at ih ⊢
    rw [Int.even_iff] at h ih ⊢
    omega

end Saddle

/-- An entry commutes with the twists up to the sign `σ`. -/
def CommutesWithTwist (σ : ℤ) {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (δ : MarkedPoint D.toUnorientedDiagram → Bool)
    (δ' : MarkedPoint D'.toUnorientedDiagram → Bool) (x : StateHom ℤ hD hD' B B') : Prop :=
  x ≫ twistEntry hD' δ' B' = σ • (twistEntry hD δ B ≫ x)

section Commutes

variable {hD hD'} {σ : ℤ} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {x y : StateHom ℤ hD hD' B B'}

/-- The zero entry commutes with the twists. -/
theorem commutesWithTwist_zero : CommutesWithTwist hD hD' σ δ δ' (0 : StateHom ℤ hD hD' B B') := by
  simp [CommutesWithTwist]

/-- Sums of entries that commute with the twists do. -/
theorem CommutesWithTwist.add (hx : CommutesWithTwist hD hD' σ δ δ' x)
    (hy : CommutesWithTwist hD hD' σ δ δ' y) : CommutesWithTwist hD hD' σ δ δ' (x + y) := by
  simp only [CommutesWithTwist, Preadditive.add_comp, Preadditive.comp_add] at hx hy ⊢
  rw [hx, hy, smul_add]

/-- Multiples of entries that commute with the twists do. -/
theorem CommutesWithTwist.zsmul (hx : CommutesWithTwist hD hD' σ δ δ' x) (n : ℤ) :
    CommutesWithTwist hD hD' σ δ δ' (n • x) := by
  simp only [CommutesWithTwist, Preadditive.zsmul_comp, Preadditive.comp_zsmul] at hx ⊢
  rw [hx, smul_comm]

/-- The negative of an entry that commutes with the twists does. -/
theorem CommutesWithTwist.neg (hx : CommutesWithTwist hD hD' σ δ δ' x) :
    CommutesWithTwist hD hD' σ δ δ' (-x) := by
  simpa using hx.zsmul (-1)

/-- Composites of entries that commute with the twists do, with the product of the signs. -/
theorem CommutesWithTwist.comp {E : LinkDiagram}
    {hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar}
    {ε : MarkedPoint E.toUnorientedDiagram → Bool} {τ : ℤ} {C : Finset (Fin E.numCrossings)}
    {z : StateHom ℤ hD' hE B' C} (hx : CommutesWithTwist hD hD' σ δ δ' x)
    (hz : CommutesWithTwist hD' hE τ δ' ε z) :
    CommutesWithTwist hD hE (σ * τ) δ ε (x ≫ z) := by
  simp only [CommutesWithTwist] at hx hz ⊢
  rw [Category.assoc, hz, Preadditive.comp_zsmul, ← Category.assoc, hx, Preadditive.zsmul_comp,
    smul_smul, Category.assoc, mul_comm]

end Commutes

/-- **Naturality of the twist at one cobordism**: if its components keep the labels, its labelled
Euler characteristic `d` with the labelled crossings gives the sign. -/
theorem commutesWithTwist_ofCobordism (hδ : D.IsPieceLabelling δ) (hδ' : D'.IsPieceLabelling δ')
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (f : Cobordism (stateSmoothing hD B) (stateSmoothing hD' B')) (hf : f.IsUndotted)
    (hcol : ∀ p ∈ f.components, ∀ a ∈ p.boundary, ∀ b ∈ p.boundary,
      twistColour hD hD' δ δ' B B' a = twistColour hD hD' δ δ' B B' b) (c : ℤ)
    (hc : ((colouredPieces f.components (twistColour hD hD' δ δ' B B')).map
        ComponentData.degree).sum + (B'.filter fun c => δ' (.inl (c, 0)) = true).card -
      (B.filter fun c => δ (.inl (c, 0)) = true).card = c) :
    CommutesWithTwist hD hD' (((c + excess hD δ ∅ - excess hD' δ' ∅) / 2).negOnePow : ℤ) δ δ'
      (UndottedCob.ofCobordism f hf) := by
  have e₁ := filter_twistColour_source hD hD' (δ := δ) (δ' := δ') B B'
  have e₂ := filter_twistColour_target hD hD' (δ := δ) (δ' := δ') B B'
  have hS := even_excess_sub hD hδ B
  have hT := even_excess_sub hD' hδ' B'
  set d := ((colouredPieces f.components (twistColour hD hD' δ δ' B B')).map
    ComponentData.degree).sum
  have he : Even (d + (twistCircles hD δ B).card - (twistCircles hD' δ' B').card) :=
    (congrArg₂ (fun (a : Finset (stateSmoothing hD B).Circle)
      (b : Finset (stateSmoothing hD' B').Circle) => Even (d + a.card - b.card)) e₁ e₂).mp
      (even_colouredPieces f hf _ hcol)
  have h : UndottedCob.ofCobordism f hf ≫
        flipCircles (stateSmoothing hD' B') (twistCircles hD' δ' B') =
      (((d + (twistCircles hD δ B).card - (twistCircles hD' δ' B').card) / 2).negOnePow : ℤ) •
        (flipCircles (stateSmoothing hD B) (twistCircles hD δ B) ≫
          (UndottedCob.ofCobordism f hf : StateHom ℤ hD hD' B B')) :=
    (congrArg₂ (fun (a : Finset (stateSmoothing hD B).Circle)
      (b : Finset (stateSmoothing hD' B').Circle) => UndottedCob.ofCobordism f hf ≫
        flipCircles (stateSmoothing hD' B') b =
      (((d + a.card - b.card) / 2).negOnePow : ℤ) •
        (flipCircles (stateSmoothing hD B) a ≫
          (UndottedCob.ofCobordism f hf : StateHom ℤ hD hD' B B'))) e₁ e₂).mp
      (ofCobordism_comp_flipCircles f hf _ hcol)
  simp only [CommutesWithTwist, twistEntry, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    smul_smul]
  refine (congrArg (_ • ·) h).trans ((smul_smul _ _ _).trans ?_)
  congr 1
  simp only [twistSign, excess, ← Units.val_mul, ← Int.negOnePow_add] at hS hT ⊢
  refine congrArg Units.val ?_
  rw [Int.negOnePow_eq_iff]
  rw [Int.even_iff] at he hS hT ⊢
  omega

/-- The edges of the cube commute with the twist. -/
theorem commutesWithTwist_edgeEntry (hδ : D.IsPieceLabelling δ)
    (B B' : Finset (Fin D.numCrossings)) :
    CommutesWithTwist hD hD 1 δ δ (edgeEntry ℤ hD B B') := by
  by_cases h : B ⋖ B'
  · obtain ⟨c, hc, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    have hs := commutesWithTwist_ofCobordism hD hD hδ hδ (stateSaddle hD h)
      (isUndotted_stateSaddle hD h) (twistColour_stateSaddle hD hδ h) 0 (by
        refine (congrArg (fun d : ℤ => d + _ - _)
          (degree_colouredPieces_stateSaddle hD hδ hc)).trans ?_
        by_cases hl : δ (.inl (c, 0)) = true
        · rw [Finset.filter_insert, if_pos hl, if_pos hl,
            Finset.card_insert_of_notMem (by simp [hc])]
          simp
        · rw [Finset.filter_insert, if_neg hl, if_neg hl]
          simp)
    simp only [zero_add, sub_self, Int.zero_ediv, Int.negOnePow_zero, Units.val_one] at hs
    have e : edgeEntry ℤ hD B (insert c B) = ((-1) ^ (B.filter fun d => d < c).card : ℤ) •
        (UndottedCob.ofCobordism (stateSaddle hD h) (isUndotted_stateSaddle hD h) :
          StateHom ℤ hD hD B (insert c B)) :=
      (edgeEntry_eq hD h (Finset.insert_sdiff_cancel hc)).trans (int_smul_eq_zsmul _ _ _)
    exact (congrArg (CommutesWithTwist hD hD 1 δ δ) e).mpr (hs.zsmul _)
  · rw [edgeEntry_of_not_covBy h]
    exact commutesWithTwist_zero

open scoped Classical in
/-- The twist, from each state to each: diagonal. -/
def twistMatrix (δ : MarkedPoint D.toUnorientedDiagram → Bool)
    (B B' : Finset (Fin D.numCrossings)) : StateHom ℤ hD hD B B' :=
  if h : B = B' then h ▸ twistEntry hD δ B else 0

/-- The twist commutes with the differential. -/
theorem twistMatrix_comm (hδ : D.IsPieceLabelling δ) (r : ℤ)
    (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    (C' : (VirtualTangleDiagram.ofLinkDiagram D).Layer (r + 1)) :
    ∑ B' : (VirtualTangleDiagram.ofLinkDiagram D).Layer r,
        twistMatrix hD δ (layerState B) (layerState B') ≫ edgeEntry ℤ hD B'.1 C'.1 =
      ∑ C : (VirtualTangleDiagram.ofLinkDiagram D).Layer (r + 1),
        edgeEntry ℤ hD B.1 C.1 ≫ twistMatrix hD δ (layerState C) (layerState C') := by
  rw [Finset.sum_eq_single B, Finset.sum_eq_single C']
  · simp only [twistMatrix]
    exact (commutesWithTwist_edgeEntry hD hδ B.1 C'.1 |>.trans (one_zsmul _)).symm
  · intro C _ hC
    rw [twistMatrix, dif_neg fun h => hC (Subtype.ext h), Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro B₁ _ hB
    rw [twistMatrix, dif_neg fun h => hB (Subtype.ext h.symm), Limits.zero_comp]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The twist** of the bracket by a labelling of the pieces. -/
def twistHom (δ : MarkedPoint D.toUnorientedDiagram → Bool) (hδ : D.IsPieceLabelling δ) :
    (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD :=
  (exists_hom_of_entries ℤ hD hD (twistMatrix hD δ) fun r B C' =>
    twistMatrix_comm hD hδ r B C').choose

/-- The entries of the twist. -/
theorem chainEntry_twistHom (hδ : D.IsPieceLabelling δ) (r : ℤ)
    (B B' : (VirtualTangleDiagram.ofLinkDiagram D).Layer r) :
    chainEntry ℤ hD hD (twistHom hD δ hδ) r B B' =
      twistMatrix hD δ (layerState B) (layerState B') :=
  (exists_hom_of_entries ℤ hD hD (twistMatrix hD δ) fun r B C' =>
    twistMatrix_comm hD hδ r B C').choose_spec r B B'

/-- The entries of a composite with the twist before. -/
theorem chainEntry_twistHom_comp (hδ : D.IsPieceLabelling δ)
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') (r : ℤ)
    (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r) :
    chainEntry ℤ hD hD' (twistHom hD δ hδ ≫ φ) r B B' =
      twistEntry hD δ (layerState B) ≫ chainEntry ℤ hD hD' φ r B B' := by
  refine (chainEntry_comp _ _ r B B').trans ?_
  rw [Finset.sum_eq_single B ?_ fun h => absurd (Finset.mem_univ _) h]
  · refine congrArg (· ≫ _) ?_
    exact (chainEntry_twistHom hD hδ r B B).trans (dif_pos rfl)
  · intro C _ hC
    refine (congrArg (· ≫ _) ((chainEntry_twistHom hD hδ r B C).trans
      (dif_neg fun h => hC (Subtype.ext h.symm)))).trans Limits.zero_comp

/-- The entries of a composite with the twist after. -/
theorem chainEntry_comp_twistHom (hδ' : D'.IsPieceLabelling δ')
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') (r : ℤ)
    (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r) :
    chainEntry ℤ hD hD' (φ ≫ twistHom hD' δ' hδ') r B B' =
      chainEntry ℤ hD hD' φ r B B' ≫ twistEntry hD' δ' (layerState B') := by
  refine (chainEntry_comp _ _ r B B').trans ?_
  rw [Finset.sum_eq_single B' ?_ fun h => absurd (Finset.mem_univ _) h]
  · refine congrArg (_ ≫ ·) ?_
    exact (chainEntry_twistHom hD' hδ' r B' B').trans (dif_pos rfl)
  · intro C _ hC
    refine (congrArg (_ ≫ ·) ((chainEntry_twistHom hD' hδ' r C B').trans
      (dif_neg fun h => hC (Subtype.ext h)))).trans Limits.comp_zero

/-- A chain map whose entries commute with the twists up to one sign commutes with them. -/
theorem comp_twistHom_of_entries (hδ : D.IsPieceLabelling δ) (hδ' : D'.IsPieceLabelling δ')
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') (σ : ℤ)
    (h : ∀ r B B', CommutesWithTwist hD hD' σ δ δ' (chainEntry ℤ hD hD' φ r B B')) :
    φ ≫ twistHom hD' δ' hδ' = σ • (twistHom hD δ hδ ≫ φ) := by
  refine eq_of_chainEntry_eq fun r B B' => ?_
  refine (chainEntry_comp_twistHom hD hD' hδ' φ r B B').trans ((h r B B').trans ?_)
  rw [← chainEntry_twistHom_comp hD hD' hδ φ r B B']
  rfl

/-- The twist by no label is the identity. -/
theorem twistHom_false (h : D.IsPieceLabelling fun _ => false) :
    twistHom hD (fun _ => false) h = 𝟙 _ := by
  classical
  refine eq_of_chainEntry_eq fun r B B' => (chainEntry_twistHom hD h r B B').trans ?_
  have e : ∀ S, twistCircles hD (fun _ => false) S = ∅ := fun S => by simp [twistCircles]
  show _ = (𝟙 _ : ((VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD).X r ⟶ _) B B'
  by_cases hB : B = B'
  · subst hB
    rw [Mat_.id_apply_self]
    simp [twistMatrix, twistEntry, twistSign, excess, e]
    rfl
  · rw [Mat_.id_apply_of_ne _ _ _ hB, twistMatrix, dif_neg fun h => hB (Subtype.ext h)]

/-- The circles labelled by one of two labellings only. -/
theorem twistCircles_xor (hδ : D.IsPieceLabelling δ) (hδ₂ : D.IsPieceLabelling δ₂)
    (h : D.IsPieceLabelling fun p => δ p ^^ δ₂ p) (B : Finset (Fin D.numCrossings)) :
    twistCircles hD (fun p => δ p ^^ δ₂ p) B =
      symmDiff (twistCircles hD δ B) (twistCircles hD δ₂ B) := by
  ext C
  obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
  rw [Finset.mem_symmDiff, mem_twistCircles hD h, mem_twistCircles hD hδ,
    mem_twistCircles hD hδ₂]
  cases δ p <;> cases δ₂ p <;> simp

/-- The circles labelled by two labellings. -/
theorem twistCircles_and (hδ : D.IsPieceLabelling δ) (hδ₂ : D.IsPieceLabelling δ₂)
    (h : D.IsPieceLabelling fun p => δ p && δ₂ p) (B : Finset (Fin D.numCrossings)) :
    twistCircles hD (fun p => δ p && δ₂ p) B = twistCircles hD δ B ∩ twistCircles hD δ₂ B := by
  ext C
  obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
  rw [Finset.mem_inter, mem_twistCircles hD h, mem_twistCircles hD hδ, mem_twistCircles hD hδ₂,
    Bool.and_eq_true]

/-- **The twists compose** by adding the labellings. -/
theorem twistHom_comp (hδ : D.IsPieceLabelling δ) (hδ₂ : D.IsPieceLabelling δ₂)
    (h : D.IsPieceLabelling fun p => δ p ^^ δ₂ p) :
    twistHom hD δ hδ ≫ twistHom hD δ₂ hδ₂ = twistHom hD (fun p => δ p ^^ δ₂ p) h := by
  classical
  have ha : D.IsPieceLabelling fun p => δ p && δ₂ p :=
    ⟨fun x => by simp [hδ.edge, hδ₂.edge], fun x => by simp [hδ.turn, hδ₂.turn]⟩
  refine eq_of_chainEntry_eq fun r B B' => ?_
  refine (chainEntry_twistHom_comp hD hD hδ _ r B B').trans ?_
  rw [chainEntry_twistHom, chainEntry_twistHom]
  by_cases hB : B = B'
  swap
  · rw [twistMatrix, dif_neg fun h => hB (Subtype.ext h), Limits.comp_zero, twistMatrix,
      dif_neg fun h => hB (Subtype.ext h)]
  subst hB
  set S := layerState B
  simp only [twistMatrix, dif_pos, twistEntry, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_smul, flipCircles_comp, twistCircles_xor hD hδ hδ₂ h]
  congr 1
  simp only [twistSign, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg Units.val ?_
  rw [Int.negOnePow_eq_iff]
  have h₁ := even_excess_sub hD hδ S
  have h₂ := even_excess_sub hD hδ₂ S
  have h₃ := even_excess_sub hD h S
  have h₄ := even_excess_sub hD ha S
  have key : ∀ T, excess hD δ T + excess hD δ₂ T =
      excess hD (fun p => δ p ^^ δ₂ p) T + 2 * excess hD (fun p => δ p && δ₂ p) T := by
    intro T
    have e₁ : ∀ {α : Type} [DecidableEq α] (A A' : Finset α),
        (A.card : ℤ) + A'.card = (symmDiff A A').card + 2 * (A ∩ A').card := by
      intro α _ A A'
      have := Finset.card_union_add_card_inter A A'
      have e : (symmDiff A A').card + (A ∩ A').card = (A ∪ A').card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext a; simp [Finset.mem_symmDiff]; tauto
        · rw [Finset.disjoint_left]
          intro a; simp [Finset.mem_symmDiff]; tauto
      push_cast [← Nat.cast_inj (R := ℤ)] at this e ⊢
      linarith
    have f₁ : T.filter (fun c => (δ (.inl (c, 0)) ^^ δ₂ (.inl (c, 0))) = true) =
        symmDiff (T.filter fun c => δ (.inl (c, 0)) = true)
          (T.filter fun c => δ₂ (.inl (c, 0)) = true) := by
      ext c
      simp only [Finset.mem_symmDiff, Finset.mem_filter]
      cases δ (.inl (c, 0)) <;> cases δ₂ (.inl (c, 0)) <;> simp
    have f₂ : T.filter (fun c => (δ (.inl (c, 0)) && δ₂ (.inl (c, 0))) = true) =
        (T.filter fun c => δ (.inl (c, 0)) = true) ∩
          (T.filter fun c => δ₂ (.inl (c, 0)) = true) := by
      ext c
      simp only [Finset.mem_inter, Finset.mem_filter, Bool.and_eq_true]
      tauto
    simp only [excess, twistCircles_xor hD hδ hδ₂ h, twistCircles_and hD hδ hδ₂ ha, f₁, f₂]
    linarith [e₁ (T.filter fun c => δ (.inl (c, 0)) = true)
      (T.filter fun c => δ₂ (.inl (c, 0)) = true),
      e₁ (twistCircles hD δ T) (twistCircles hD δ₂ T)]
  have k₀ := key ∅
  have k₁ := key S
  rw [Int.even_iff] at h₁ h₂ h₃ h₄ ⊢
  omega

end Canon.LinkHomology

end
