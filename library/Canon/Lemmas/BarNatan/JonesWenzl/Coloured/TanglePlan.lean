/-
Boxed cables of small tangle diagrams as products of boxes and crossings of cables.
-/
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableGridPlaces
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LayerPlan
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PlacedBoxes

/-!
# Boxed cables of diagrams drawn in layers

When a tangle diagram is drawn in layers, a box of every arc standing in a layer of its own, its
cable with projectors in the boxes is the product, in the monoid of stacks, of the crossings of
cables and of projectors on the bands.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.tanglePlan`: the drawing given by a list of crossings and arcs.
* `BarNatan.OrientedTangleDiagram.mk_boxedBracket`: the class of the boxed cable.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram

attribute [local instance] additive_mapMat

section Fits

variable {m r N w l : ℕ} (σ : Fin w ⊕ Fin l ≃ Fin N) {b₀ : ℕ}
  (hσ : ∀ i, (σ (Sum.inl i) : ℕ) = m * b₀ + i)

include hσ in
/-- A strand in the places of the old ones. -/
theorem exists_old_place (u : Fin N) (h₀ : m * b₀ ≤ u) (h₁ : (u : ℕ) < m * b₀ + w) :
    u = σ (Sum.inl ⟨u - m * b₀, by omega⟩) :=
  Fin.ext (by rw [hσ]; simp only; omega)

include hσ in
/-- A strand outside the places of the old ones runs straight. -/
theorem padArcs_straight (u : Fin N) (h : (u : ℕ) < m * b₀ ∨ m * b₀ + w ≤ u) :
    (padArcs σ σ).pair (Sum.inl (boundaryEquiv N N (Sum.inr u))) =
      Sum.inl (boundaryEquiv N N (Sum.inl u)) := by
  obtain ⟨i | t, rfl⟩ := σ.surjective u
  · rw [hσ] at h
    omega
  · exact padPair_new_top σ σ t

/-- A column outside a band. -/
theorem column_outside (hN : N = m * r) {b : Fin r} {t : Fin m}
  (h : (b : ℕ) < b₀ ∨ b₀ + 1 ≤ (b : ℕ)) :
    (LayerPlan.column hN (b, t) : ℕ) < m * b₀ ∨
      m * b₀ + m ≤ (LayerPlan.column hN (b, t) : ℕ) := by
  rw [LayerPlan.val_column]
  rcases h with h | h
  · have := Nat.mul_le_mul_left m (show (b : ℕ) + 1 ≤ b₀ from h)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at this
    omega

end Fits

section BoxFits

variable {m r N l : ℕ} (hN : N = m * r) (σ : Fin m ⊕ Fin l ≃ Fin N) (b₀ : Fin r)
  (hσ : ∀ i, (σ (Sum.inl i) : ℕ) = m * b₀ + i) (hp : m + m = 2 * m)

include hσ in
/-- A box among straight strands fits. -/
theorem fits_box : LayerPlan.Fits (q := 2) hN hp (padArcs σ σ)
    (fun b => if b = b₀ then some 0 else none) (fun b => if b = b₀ then some 1 else none) where
  straight b t h := by
    refine padArcs_straight σ hσ _ (column_outside hN ?_)
    have : (b : ℕ) ≠ b₀ := fun e => by simp [Fin.ext e] at h
    omega
  bottom b t u h := by
    obtain ⟨rfl, rfl⟩ : b = b₀ ∧ u = 0 := by
      by_cases hb : b = b₀ <;> simp [hb] at h
      exact ⟨hb, h.symm⟩
    have hv := LayerPlan.val_column hN b t
    rw [exists_old_place σ (b₀ := (b : ℕ)) hσ (LayerPlan.column hN (b, t)) (by omega) (by omega)]
    refine (padPair_old_bottom σ σ _).trans (congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_)))
    simp [boundaryEquiv, finProdFinEquiv]
    omega
  above b t v h := by
    obtain ⟨rfl, rfl⟩ : b = b₀ ∧ v = 1 := by
      by_cases hb : b = b₀ <;> simp [hb] at h
      exact ⟨hb, h.symm⟩
    have hv := LayerPlan.val_column hN b t
    rw [exists_old_place σ (b₀ := (b : ℕ)) hσ (LayerPlan.column hN (b, t)) (by omega) (by omega)]
    refine (padPair_old_top σ σ _).trans (congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_)))
    simp [boundaryEquiv, finProdFinEquiv, Fin.val_rev]
    omega
  loops := rfl

include hσ in
/-- A turned box among straight strands fits. -/
theorem fits_turnedBox : LayerPlan.Fits (q := 2) hN hp (turnHole (padArcs σ σ))
    (fun b => if b = b₀ then some 1 else none) (fun b => if b = b₀ then some 0 else none) where
  straight b t h := by
    have h' := (fits_box hN σ b₀ hσ hp).straight b t (by
      by_cases hb : b = b₀
      · simp [hb] at h
      · simp [hb])
    simp [turnHole, turnHoleEnd, h']
  bottom b t u h := by
    obtain ⟨rfl, rfl⟩ : b = b₀ ∧ u = 1 := by
      by_cases hb : b = b₀ <;> simp [hb] at h
      exact ⟨hb, h.symm⟩
    have h' := (fits_box hN σ b hσ hp).bottom b t 0 (by simp)
    simp only [turnHole, turnHoleEnd, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.refl_symm, Equiv.refl_apply, h', Sum.map_inr, Equiv.sigmaCongrRight_apply]
    refine congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_))
    rw [show Fin.cast hp.symm (finProdFinEquiv ((0 : Fin 2), t)) = t.castAdd m from
      Fin.ext (by simp [finProdFinEquiv]), finAddFlip_apply_castAdd]
    simp [finProdFinEquiv, Nat.add_comm]
  above b t v h := by
    obtain ⟨rfl, rfl⟩ : b = b₀ ∧ v = 0 := by
      by_cases hb : b = b₀ <;> simp [hb] at h
      exact ⟨hb, h.symm⟩
    have h' := (fits_box hN σ b hσ hp).above b t 1 (by simp)
    simp only [turnHole, turnHoleEnd, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.refl_symm, Equiv.refl_apply, h', Sum.map_inr, Equiv.sigmaCongrRight_apply]
    refine congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_))
    rw [show Fin.cast hp.symm (finProdFinEquiv ((1 : Fin 2), t.rev)) = t.rev.natAdd m from
      Fin.ext (by simp [finProdFinEquiv, Nat.add_comm]), finAddFlip_apply_natAdd]
    simp [finProdFinEquiv]
  loops := rfl

end BoxFits

section GridFits

variable {m r N l : ℕ} (hN : N = m * r) (σ : Fin (m + m) ⊕ Fin l ≃ Fin N) (b₀ : Fin (r - 1))
  (hσ : ∀ i, (σ (Sum.inl i) : ℕ) = m * b₀ + i) (hp : (m + m) + (m + m) = 4 * m)

include hσ in
/-- A grid among straight strands fits. -/
theorem fits_grid : LayerPlan.Fits (q := 4) hN hp (padArcs σ σ)
    (fun b : Fin r => if (b : ℕ) = b₀ then some 0 else if (b : ℕ) = b₀ + 1 then some 1 else none)
    (fun b : Fin r => if (b : ℕ) = b₀ then some 3 else if (b : ℕ) = b₀ + 1 then some 2 else none)
    where
  straight b t h := by
    have h1 : (b : ℕ) ≠ b₀ ∧ (b : ℕ) ≠ b₀ + 1 := by
      constructor <;> intro e <;> simp [e] at h
    refine padArcs_straight σ hσ _ ?_
    have := column_outside (b₀ := (b₀ : ℕ)) hN (b := b) (t := t) (by omega)
    have h2 := column_outside (b₀ := (b₀ : ℕ) + 1) hN (b := b) (t := t) (by omega)
    rw [Nat.mul_succ] at h2
    omega
  bottom b t u h := by
    have hv := LayerPlan.val_column hN b t
    by_cases h0 : (b : ℕ) = b₀
    · obtain rfl : u = 0 := by simpa [h0] using h.symm
      rw [h0] at hv
      rw [exists_old_place σ (b₀ := (b₀ : ℕ)) hσ (LayerPlan.column hN (b, t)) (by omega) (by omega)]
      refine (padPair_old_bottom σ σ _).trans
        (congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_)))
      simp [boundaryEquiv, finProdFinEquiv]
      omega
    · by_cases h1 : (b : ℕ) = b₀ + 1
      · obtain rfl : u = 1 := by simpa [h0, h1] using h.symm
        rw [h1, Nat.mul_succ] at hv
        rw [exists_old_place σ (b₀ := (b₀ : ℕ)) hσ (LayerPlan.column hN (b, t)) (by omega)
          (by omega)]
        refine (padPair_old_bottom σ σ _).trans
          (congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_)))
        simp [boundaryEquiv, finProdFinEquiv]
        omega
      · simp [h0, h1] at h
  above b t v h := by
    have hv := LayerPlan.val_column hN b t
    by_cases h0 : (b : ℕ) = b₀
    · obtain rfl : v = 3 := by simpa [h0] using h.symm
      rw [h0] at hv
      rw [exists_old_place σ (b₀ := (b₀ : ℕ)) hσ (LayerPlan.column hN (b, t)) (by omega) (by omega)]
      refine (padPair_old_top σ σ _).trans (congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_)))
      simp [boundaryEquiv, finProdFinEquiv, Fin.val_rev]
      omega
    · by_cases h1 : (b : ℕ) = b₀ + 1
      · obtain rfl : v = 2 := by simpa [h0, h1] using h.symm
        rw [h1, Nat.mul_succ] at hv
        rw [exists_old_place σ (b₀ := (b₀ : ℕ)) hσ (LayerPlan.column hN (b, t)) (by omega)
          (by omega)]
        refine (padPair_old_top σ σ _).trans (congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_)))
        simp [boundaryEquiv, finProdFinEquiv, Fin.val_rev]
        omega
      · simp [h0, h1] at h
  loops := rfl

end GridFits

/-- Renumbering the boundary before and after a cable. -/
theorem ArcDiagram.castOuter_cable {ι : Type} {ks ks' : ι → ℕ} {k k' N : ℕ} (m : ℕ)
    (h : ∀ i, ks' i = ks i * m) (hs : k = k') (hk : k * m = N) (hk' : k' * m = N)
    (G : ArcDiagram ι ks k) :
    ((G.castOuter hs).cable m h).castOuter hk' = (G.cable m h).castOuter hk := by
  subst hs
  rfl

/-- A transported complex is the complex. -/
theorem rec_heq_self {R : Type} [CommRing R] {a b : ℕ} (h : a = b)
    (X : CochainComplex (Mat_ (ShiftedDotted R a)) ℤ) :
    HEq (h ▸ X : CochainComplex (Mat_ (ShiftedDotted R b)) ℤ) X := by
  subst h
  exact HEq.rfl

/-- A projector on the band `b`. -/
def bandBox {R : Type} [CommRing R] {m r N : ℕ} (hN : N = m * r) (C : BddTangleComplex R m)
    (b : Fin r) : StackClass R N :=
  StackClass.boxAt (p := m * b) (l := m * (r - 1 - b))
    (show m * b + m + m * (r - 1 - b) = N by
      obtain ⟨b, hb⟩ := b
      obtain ⟨d, rfl⟩ : ∃ d, r = b + 1 + d := ⟨r - (b + 1), by omega⟩
      rw [hN, show b + 1 + d - 1 - b = d by omega]
      ring) C

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s) (r : ℕ)

/-- The box on the arc at a marked point. -/
def boxOn (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) : T.ArcBox :=
  if h : T.start x = true then
    toLex (Sum.inl ⟨TangleDiagram.pointEquiv _ _ x, by rw [Equiv.symm_apply_apply]; exact h⟩)
  else
    toLex (Sum.inl ⟨TangleDiagram.pointEquiv _ _ (T.arcs.pair x), by
      rw [Equiv.symm_apply_apply, T.start_pair]; simpa using h⟩)

/-- A layer: a crossing over the columns `b` and `b + 1`, or the box of the arc of which the given
point is the lower end, in the column `b`. -/
abbrev PlanLayer : Type :=
  Fin T.numCrossings × Fin (r - 1) ⊕ ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length × Fin r

variable {r}

/-- The hole of a layer. -/
def layerHole : T.PlanLayer r → Fin T.numCrossings ⊕ₗ T.ArcBox
  | Sum.inl c => toLex (Sum.inl c.1)
  | Sum.inr x => toLex (Sum.inr (T.boxOn x.1))

/-- The points of the hole of a layer at the bottom of the columns. -/
def layerBottom : ∀ l : T.PlanLayer r, Fin r →
    Option (Fin (cutSizes (fun _ => 4) (fun _ : T.ArcBox => 1) (T.layerHole l)))
  | Sum.inl c => fun b =>
    if (b : ℕ) = c.2 then some (0 : Fin 4) else if (b : ℕ) = c.2 + 1 then some (1 : Fin 4) else none
  | Sum.inr x => fun b =>
    if T.start x.1 = true then if b = x.2 then some (0 : Fin 2) else none
    else if b = x.2 then some (1 : Fin 2) else none

/-- The points of the hole of a layer at the top of the columns. -/
def layerAbove : ∀ l : T.PlanLayer r, Fin r →
    Option (Fin (cutSizes (fun _ => 4) (fun _ : T.ArcBox => 1) (T.layerHole l)))
  | Sum.inl c => fun b =>
    if (b : ℕ) = c.2 then some (3 : Fin 4) else if (b : ℕ) = c.2 + 1 then some (2 : Fin 4) else none
  | Sum.inr x => fun b =>
    if T.start x.1 = true then if b = x.2 then some (1 : Fin 2) else none
    else if b = x.2 then some (0 : Fin 2) else none

/-- The drawing with the given layers. -/
def tanglePlan {L : ℕ} (l : Fin L → T.PlanLayer r)
    (hl : Function.Bijective fun i => T.layerHole (l i)) :
    LayerPlan (Fin T.numCrossings ⊕ₗ T.ArcBox)
      (cutSizes (fun _ => 4) fun _ : T.ArcBox => 1) r L where
  hole := Equiv.ofBijective _ hl
  bot i := T.layerBottom (l i)
  top i := T.layerAbove (l i)

variable (R : Type) [CommRing R] {m N : ℕ}

/-- The number of points of the hole of a layer of the cable. -/
def layerSize (m : ℕ) : T.PlanLayer r → ℕ
  | Sum.inl _ => (m + m) + (m + m)
  | Sum.inr _ => m + m

/-- The layer in the cable has `m` times as many. -/
theorem layerSize_eq (m : ℕ) : ∀ l : T.PlanLayer r,
    T.layerSize m l = cutSizes (fun _ => 4) (fun _ : T.ArcBox => 1) (T.layerHole l) * m
  | Sum.inl _ => show (m + m) + (m + m) = 4 * m by omega
  | Sum.inr _ => show m + m = (1 + 1) * m by omega

variable (hN : N = m * r)

/-- The places of a crossing of cables over the bands `b`, `b + 1`. -/
def gridPlace (b : Fin (r - 1)) :
    Fin (m + m) ⊕ Fin (m * b + m * (r - 2 - b)) ≃ Fin N :=
  (bandSplit (m * b) (m + m) (m * (r - 2 - b))).trans (finCongr (by
    obtain ⟨b, hb⟩ := b
    obtain ⟨d, rfl⟩ : ∃ d, r = b + 2 + d := ⟨r - (b + 2), by omega⟩
    rw [hN, show b + 2 + d - 2 - b = d by omega]
    ring))

/-- The places of a box on the band `b`. -/
def boxPlace (b : Fin r) : Fin m ⊕ Fin (m * b + m * (r - 1 - b)) ≃ Fin N :=
  (bandSplit (m * b) m (m * (r - 1 - b))).trans (finCongr (by
    obtain ⟨b, hb⟩ := b
    obtain ⟨d, rfl⟩ : ∃ d, r = b + 1 + d := ⟨r - (b + 1), by omega⟩
    rw [hN, show b + 1 + d - 1 - b = d by omega]
    ring))

/-- The diagram of a layer of the cable. -/
def layerDiagram : ∀ l : T.PlanLayer r,
    ArcDiagram (Fin 1) (fun _ => T.layerSize m l) (N + N)
  | Sum.inl c => padArcs (gridPlace hN c.2) (gridPlace hN c.2)
  | Sum.inr x =>
    if T.start x.1 = true then padArcs (boxPlace hN x.2) (boxPlace hN x.2)
    else turnHole (padArcs (boxPlace hN x.2) (boxPlace hN x.2))

/-- The places of a crossing of cables can be drawn. -/
theorem isDrawable_gridPlace (b : Fin (r - 1)) :
    (padArcs (gridPlace hN b) (gridPlace hN b)).IsDrawable :=
  isDrawable_padArcs_finCongr _ (isDrawable_padArcs_bandSplit _ _ _)

/-- The places of a box can be drawn. -/
theorem isDrawable_boxPlace (b : Fin r) :
    (padArcs (boxPlace hN b) (boxPlace hN b)).IsDrawable :=
  isDrawable_padArcs_finCongr _ (isDrawable_padArcs_bandSplit _ _ _)

/-- The layers can be drawn. -/
theorem isDrawable_layerDiagram : ∀ l : T.PlanLayer r, (T.layerDiagram hN l).IsDrawable
  | Sum.inl c => isDrawable_gridPlace hN c.2
  | Sum.inr x => by
    by_cases h : T.start x.1 = true
    · simp only [layerDiagram, h]
      exact isDrawable_boxPlace hN x.2
    · simp only [layerDiagram, h]
      exact isDrawable_turnHole (isDrawable_boxPlace hN x.2)

/-- The layers fit. -/
theorem fits_layerDiagram : ∀ l : T.PlanLayer r, LayerPlan.Fits hN (T.layerSize_eq m l)
    (T.layerDiagram hN l) (T.layerBottom l) (T.layerAbove l)
  | Sum.inl c => fits_grid hN _ c.2 (fun i => by simp [gridPlace, bandSplit_inl]) _
  | Sum.inr x => by
    by_cases h : T.start x.1 = true
    · simp only [layerBottom, layerAbove, layerDiagram, h, if_true]
      exact fits_box hN (boxPlace hN x.2) x.2 (fun i => by simp [boxPlace, bandSplit_inl]) _
    · simp only [layerBottom, layerAbove, layerDiagram, h]
      exact fits_turnedBox hN (boxPlace hN x.2) x.2 (fun i => by simp [boxPlace, bandSplit_inl]) _

variable (C : BddTangleComplex R m)

/-- The contents of the hole of a layer of the cable. -/
def layerContent : ∀ l : T.PlanLayer r,
    CochainComplex (Mat_ (ShiftedDotted R (T.layerSize m l))) ℤ
  | Sum.inl c => gridBrackets R m (T.oddOver c.1)
  | Sum.inr _ => C.1

/-- The contents are bounded above. -/
theorem boundedAbove_layerContent : ∀ l : T.PlanLayer r, boundedAbove (T.layerContent R C l)
  | Sum.inl _ => boundedAbove_boundedAboveOperation _
      (isSlotAdditive_shiftedDotOp R _ ((isDrawable_gridArcs m).castOuter _)) (Or.inl rfl) _ _
  | Sum.inr _ => C.2

/-- A layer of the cable. -/
def layerSlot (l : T.PlanLayer r) : BddTangleComplex R N :=
  ⟨((oneHoleOp (R := R) (T.layerDiagram hN l)
    (T.isDrawable_layerDiagram hN l)).mapMat_.mapHomologicalComplex _).obj
      (T.layerContent R C l), boundedAbove_mapMat _ (T.boundedAbove_layerContent R C l)⟩

variable {R}

/-- The class of a layer. -/
def layerClass (hL : LetterMoves R N) : T.PlanLayer r → StackClass R N
  | Sum.inl c => shiftClass R N (-((m * m : ℤ) * signedShift (T.oddOver c.1))) *
      hL.cableUnit m c.2 (T.oddOver c.1)
  | Sum.inr x => bandBox hN C x.2

/-- A layer has the class of a crossing of cables or of a projector on a band. -/
theorem mk_layerSlot (hL : LetterMoves R N) (hC : C.IsProjectorLike) : ∀ l : T.PlanLayer r,
    StackClass.mk (T.layerSlot R hN C l) = T.layerClass hN C hL l
  | Sum.inl c => hL.mk_placedGrid _ (fun i => by simp [gridPlace, bandSplit_inl]) _
  | Sum.inr x => by
    have key : ∀ (P : ArcDiagram (Fin 1) (fun _ => m + m) (N + N)) (hP : P.IsDrawable),
        P = T.layerDiagram hN (Sum.inr x) →
        StackClass.mk (T.layerSlot R hN C (Sum.inr x)) = StackClass.mk (placedComplex P hP C) := by
      rintro P hP rfl
      rfl
    have hσ : ∀ i, (boxPlace hN x.2 (Sum.inl i) : ℕ) = m * x.2 + i := fun i => by
      simp [boxPlace, bandSplit_inl]
    dsimp only [layerClass, bandBox]
    by_cases h : T.start x.1 = true
    · rw [key _ (isDrawable_boxPlace hN x.2) (by simp [layerDiagram, h])]
      exact mk_placedComplex _ hσ _ C
    · rw [key _ (isDrawable_turnHole (isDrawable_boxPlace hN x.2)) (by simp [layerDiagram, h]),
        mk_placedComplex_turn _ hσ (isDrawable_boxPlace hN x.2)]
      exact StackClass.boxAt_congr _ (hC.turn.nonempty_homotopyEquiv hC)

omit [CommRing R] in
/-- Renumbering the boundary of the cable. -/
theorem castOuter_colouredArcs (hs : s.length = r + r) {M : ℕ} (hk : s.length * m = M)
    (hk' : (r + r) * m = M) :
    (((cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut).castOuter hs).cable m
      (T.colouredSizes_eq m)).castOuter hk' = (T.colouredArcs m).castOuter hk :=
  castOuter_cable m _ hs hk hk' _

/-- An operation of a renumbered diagram, up to renumbering. -/
theorem boundedAboveOperation_castOuter_heq {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
    {k k' : ℕ} (h : k = k') (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {D' : ArcDiagram ι ks k'} (hD' : D'.IsDrawable) (e : D' = D.castOuter h)
    (K : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (ks i))) ℤ) (hK : ∀ i, boundedAbove (K i)) :
    HEq (boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R _ hD)
        (Or.inl rfl) K hK)
      (boundedAboveOperation (D'.shiftedDotOp hD') (isSlotAdditive_shiftedDotOp R _ hD')
        (Or.inl rfl) K hK) := by
  subst h
  subst e
  exact HEq.rfl

/-- **The boxed cable of a diagram drawn in layers** is the product of its layers. -/
theorem mk_boxedBracket (hL : LetterMoves R N) (hC : C.IsProjectorLike) (hs : s.length = r + r)
    (hk : s.length * m = N + N) {L : ℕ} (l : Fin (L + 1) → T.PlanLayer r)
    (hl : Function.Bijective fun i => T.layerHole (l i))
    (hG : (T.tanglePlan l hl).Draws
      ((cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut).castOuter hs))
    {X : BddTangleComplex R N} (hX : HEq X.1 (T.boxedBracket R m C.1 C.2)) :
    StackClass.mk X = (List.ofFn fun i => T.layerClass hN C hL (l i)).prod := by
  have hKK' : ∀ i, HEq (T.layerContent R C (l i))
      (T.colouredSlots R m C.1 ((T.tanglePlan l hl).hole i)) := fun i => by
    show HEq (T.layerContent R C (l i)) (T.colouredSlots R m C.1 (T.layerHole (l i)))
    generalize l i = x
    rcases x with c | x
    · refine (heq_of_eq (gridBrackets_eq_cast R m _)).trans ?_
      show HEq _ (cabledCrossing R m (T.oddOver c.1))
      exact rec_heq_self (four_mul_eq_add m) _
    · exact HEq.rfl
  have hk' : (r + r) * m = N + N := hs ▸ hk
  have hD : ((((cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut).castOuter hs).cable m
      (T.colouredSizes_eq m)).castOuter hk').IsDrawable := by
    rw [T.castOuter_colouredArcs hs hk hk']
    exact (T.isDrawable_colouredArcs m).castOuter hk
  obtain ⟨e⟩ := (T.tanglePlan l hl).nonempty_iso_tower (T.colouredSizes_eq m) hN hk'
    (fun i => T.layerSize_eq m (l i)) (fun i => T.layerDiagram hN (l i))
    (fun i => T.fits_layerDiagram hN (l i)) hG
    (castOuter_loops hs _) (fun i => T.isDrawable_layerDiagram hN (l i)) hD
    (T.colouredSlots R m C.1) (T.boundedAbove_colouredSlots R m C.1 C.2)
    (fun i => T.layerContent R C (l i)) (fun i => T.boundedAbove_layerContent R C (l i)) hKK'
    L.succ_pos (isDrawable_towerArcs L)
  rw [← congrArg List.prod (congrArg List.ofFn (funext fun i => T.mk_layerSlot hN C hL hC (l i))),
    ← mk_tower L fun i => T.layerSlot R hN C (l i)]
  refine StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (eqToIso (eq_of_heq (hX.trans ?_)) ≪≫ e)⟩
  exact boundedAboveOperation_castOuter_heq hk _ _ hD (T.castOuter_colouredArcs hs hk hk') _ _

end OrientedTangleDiagram

end BarNatan
