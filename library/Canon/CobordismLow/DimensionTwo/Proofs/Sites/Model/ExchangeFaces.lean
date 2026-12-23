import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeMembers

/-!
# The faces of the strands of a saddle passing a cusp

The maps of labels relabel the strands.  The columns of the squares beside the cut are the columns
of the sheets, their sides on the side of the sign are the strands, and while the levels of a
square move to a single one it ends in a degenerate square.

## Main definitions

* `CobordismLow.Sites.Exchange.labelIndex`, `firstIndex`, `secondIndex`: the maps of indices.

## Main results

* `CobordismLow.Sites.Exchange.map_label_leftMember` and the like: relabellings.
* `CobordismLow.Sites.Exchange.map_first_leftSquare_zero`, `map_first_leftSquare_one`,
  `map_first_rightSquare_zero`, `map_first_rightSquare_one`, `map_first_totalMember`: the columns.
* `CobordismLow.Sites.Exchange.map_second_leftMember`, `map_second_leftSquare`,
  `map_second_rightSquare`: the sides on the side of the sign.
-/

open CategoryTheory Simplicial Opposite Set Function HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismLow.Sites.Exchange

/-- The map of indices of a map of labels. -/
abbrev labelIndex {m m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m') (K : Fin 2 → SimplexCategory) :
    Local.Index.mk m K ⟶ Local.Index.mk m' K :=
  (φ, (𝟙 K : K ⟶ K).op)

/-- The map of indices of an operator of the first direction. -/
abbrev firstIndex (m : ℕ) {a a' : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ) :
    Local.Index.mk m (cellIndex a b) ⟶ Local.Index.mk m (cellIndex a' b) :=
  Local.vertexIndex m ((cellIndexFunctor 1 2).map
    ((α, 𝟙 ⦋b⦌) : ((⦋a'⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))

/-- The map of indices of an operator of the second direction. -/
abbrev secondIndex (m a : ℕ) {b b' : ℕ} (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    Local.Index.mk m (cellIndex a b) ⟶ Local.Index.mk m (cellIndex a b') :=
  Local.vertexIndex m ((cellIndexFunctor 1 2).map
    ((𝟙 ⦋a⦌, β) : ((⦋a⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))

/-- Turning twice gives the sheets back. -/
theorem turnBand_turnBand : ∀ (j : Fin 2) (i : Fin 3), turnBand j (turnBand j i) = i := by
  decide

/-- The identity of labels keeps the labels. -/
theorem labelFun_id {m : ℕ} (β : Fin m) :
    labelFun (@CategoryStruct.id SegalGamma _ m) β = some β := by
  show (Bridge.toCanonGamma.map (@CategoryStruct.id SegalGamma _ m)).toFun β = some β
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The identity of labels keeps a label. -/
theorem bind_labelFun_id {m : ℕ} (x : Option (Fin m)) :
    x.bind (labelFun (@CategoryStruct.id SegalGamma _ m)) = x := by
  cases x
  · rfl
  · exact labelFun_id _

variable {v : Fin 2 → Fin 2 → ℝ} {hv : LinearIndependent ℝ v} {n a a' b b' m m' : ℕ} [NeZero m]
  [NeZero m']

section Labels

variable (φ : @Quiver.Hom SegalGamma _ m m') {f : Fin 3 → Option (Fin m)}
  {f' : Fin 3 → Option (Fin m')} (hf : ∀ i, f' i = (f i).bind (labelFun φ))
include hf

/-- Relabelled sheets far to the left. -/
theorem map_label_leftMember {s : C(Canon.TopologicalSimplex n, ℝ)} {hs : ∀ x, |s x| ≤ 1}
    {υ : C(Canon.TopologicalSimplex n, unitInterval)} {e : Fin (b + 1) →o Fin 2} :
    (Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex 0 b))).app (op ⦋n⦌)
        (leftMember hv s hs υ e f) = leftMember hv s hs υ e f' :=
  map_keptMember _ (isStrip_leftLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs)
    (isStrip_leftLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs) φ _ (fun _ _ _ ↦ ⟨rfl, rfl⟩) id
    fun _ _ _ h ↦ ⟨h, hf _⟩

/-- Relabelled sheets at the cut. -/
theorem map_label_middleMember {j : Fin 2} {υ : C(Canon.TopologicalSimplex n, unitInterval)}
    {e : Fin (b + 1) →o Fin 2} :
    (Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex 0 b))).app (op ⦋n⦌)
        (middleMember hv j υ e f) = middleMember hv j υ e f' :=
  map_keptMember _ (isStrip_middleLines (fun _ ↦ rfl) (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩)
    (isStrip_middleLines (fun _ ↦ rfl) (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩) φ _
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) id fun _ _ _ h ↦ ⟨h, hf _⟩

/-- The relabelled sheet far to the right. -/
theorem map_label_rightMember {s : C(Canon.TopologicalSimplex n, ℝ)} {hs : ∀ x, |s x| ≤ 1}
    {υ : C(Canon.TopologicalSimplex n, unitInterval)} {e : Fin (b + 1) →o Fin 2} :
    (Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex 0 b))).app (op ⦋n⦌)
        (rightMember hv s hs υ e f) = rightMember hv s hs υ e f' :=
  map_keptMember _ (isStrip_rightLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs)
    (isStrip_rightLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs) φ _ (fun _ _ _ ↦ ⟨rfl, rfl⟩) id
    fun _ _ _ h ↦ ⟨h, hf _⟩

/-- Relabelled strands. -/
theorem map_label_strandMember {j : Fin 2} {τ : C(Canon.TopologicalSimplex n, unitInterval)}
    {l l' : Fin (a + 1) →o Fin 3} {hl : ∀ i, l i ≤ 1 ∧ l' i ≤ 1} :
    (Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex a 0))).app (op ⦋n⦌)
        (strandMember hv j τ l l' hl f) = strandMember hv j τ l l' hl f' :=
  map_keptMember _ (isStrip_strand (fun _ ↦ rfl) (sideSign_eq j) hl fun _ ↦ rfl)
    (isStrip_strand (fun _ ↦ rfl) (sideSign_eq j) hl fun _ ↦ rfl) φ _
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) id fun _ _ _ h ↦ ⟨h, hf _⟩

/-- The relabelled square left of the cut. -/
theorem map_label_leftSquare {j : Fin 2} {υ : C(Canon.TopologicalSimplex n, unitInterval)}
    {l : Fin (a + 1) →o Fin 3} {hl : ∀ i, l i ≤ 1} {e : Fin (b + 1) →o Fin 2}
    {h : (∀ x, (υ x : ℝ) = 0) ∨ f 1 = none} {h' : (∀ x, (υ x : ℝ) = 0) ∨ f' 1 = none} :
    (Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex a b))).app (op ⦋n⦌)
        (leftSquare hv j υ l hl e f h) = leftSquare hv j υ l hl e f' h' :=
  map_keptMember _ (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩) φ _
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) id fun _ _ _ h ↦ ⟨h, hf _⟩

/-- The relabelled square right of the cut. -/
theorem map_label_rightSquare {j : Fin 2} {υ : C(Canon.TopologicalSimplex n, unitInterval)}
    {l : Fin (a + 1) →o Fin 3} {hl : ∀ i, 1 ≤ l i} {e : Fin (b + 1) →o Fin 2} :
    (Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex a b))).app (op ⦋n⦌)
        (rightSquare hv j υ l hl e f) = rightSquare hv j υ l hl e f' :=
  map_keptMember _ (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩) φ _
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) id fun _ _ _ h ↦ ⟨h, hf _⟩

end Labels

section First

variable (α : ⦋a'⦌ ⟶ ⦋a⦌) {j : Fin 2} {l : Fin (a + 1) →o Fin 3}
  {f f' : Fin 3 → Option (Fin m)}

/-- Strands over a smaller box. -/
theorem map_first_strandMember {τ τ' : C(Canon.TopologicalSimplex n, unitInterval)}
    {l' : Fin (a + 1) →o Fin 3} {hl : ∀ i, l i ≤ 1 ∧ l' i ≤ 1} {l₂ l₂' : Fin (a' + 1) →o Fin 3}
    {hl₂ : ∀ i, l₂ i ≤ 1 ∧ l₂' i ≤ 1}
    (he : ∀ i, l₂ i = l (α.toOrderHom i) ∧ l₂' i = l' (α.toOrderHom i))
    (hτ : τ' = τ ∨ ∀ i, l (α.toOrderHom i) = l' (α.toOrderHom i)) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α 0)).app (op ⦋n⦌)
        (strandMember hv j τ l l' hl f) = strandMember hv j τ' l₂ l₂' hl₂ f :=
  map_keptMember _ (isStrip_strand (fun _ ↦ rfl) (sideSign_eq j) hl fun _ ↦ rfl)
    (isStrip_strand (fun _ ↦ rfl) (sideSign_eq j) hl₂ fun _ ↦ rfl) (𝟙 _) _
    (strandGrid_map _ he hτ fun _ _ ↦ rfl) id
    fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩

/-- The last strand over a smaller box. -/
theorem map_first_lastMember {τ τ' : C(Canon.TopologicalSimplex n, unitInterval)}
    {l' : Fin (a + 1) →o Fin 3} {hl : ∀ i, 1 ≤ l i ∧ 1 ≤ l' i}
    {l₂ l₂' : Fin (a' + 1) →o Fin 3} {hl₂ : ∀ i, 1 ≤ l₂ i ∧ 1 ≤ l₂' i}
    {h : f 0 = none ∧ f 1 = none}
    (he : ∀ i, l₂ i = l (α.toOrderHom i) ∧ l₂' i = l' (α.toOrderHom i))
    (hτ : τ' = τ ∨ ∀ i, l (α.toOrderHom i) = l' (α.toOrderHom i)) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α 0)).app (op ⦋n⦌)
        (lastMember hv j τ l l' hl f h) = lastMember hv j τ' l₂ l₂' hl₂ f h :=
  map_keptMember _ (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) hl)
    (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) hl₂) (𝟙 _) _
    (strandGrid_map _ he hτ fun _ _ ↦ rfl) id
    fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩

variable {υ : C(Canon.TopologicalSimplex n, unitInterval)} {e : Fin (b + 1) →o Fin 2}

/-- Far to the left the column of the square left of the cut has the sheets. -/
theorem map_first_leftSquare_zero {hl : ∀ i, l i ≤ 1} {h : (∀ x, (υ x : ℝ) = 0) ∨ f 1 = none}
    {α : ⦋0⦌ ⟶ ⦋a⦌} (he : l (α.toOrderHom 0) = 0)
    (hf : ∀ i, f' i = f (min (turnBand j i) 1)) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (leftSquare hv j υ l hl e f h) =
      leftMember hv (sideSign n j) (abs_sideSign_le j) υ e f' := by
  refine map_keptMember _ (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_leftLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) (abs_sideSign_le j)) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun _ _ ↦ rfl)
    (fun i ↦ min (turnBand j i) 1) fun q hq i hqi ↦
      ⟨?_, (hf i).trans (bind_labelFun_id _).symm⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he.symm, he.symm⟩
  · obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 0) (b := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (abs_sideSign_le j) hq
    exact mem_band_cutLeft_of_left rfl
      (turn_mem_Ioo (abs_sideSign_le j _) hx ht (abs_sideSign_le j _)).2 hqi

/-- At the cut the column of the square left of it has the sheets. -/
theorem map_first_leftSquare_one {hl : ∀ i, l i ≤ 1} {h : (∀ x, (υ x : ℝ) = 0) ∨ f 1 = none}
    {α : ⦋0⦌ ⟶ ⦋a⦌} (he : l (α.toOrderHom 0) = 1) (hf : ∀ i, f' i = f (min i 1)) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (leftSquare hv j υ l hl e f h) = middleMember hv j υ e f' := by
  refine map_keptMember _ (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_middleLines (fun _ ↦ rfl) (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun _ _ ↦ rfl)
    (fun i ↦ min i 1) fun q hq i hqi ↦ ⟨?_, (hf i).trans (bind_labelFun_id _).symm⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he.symm, he.symm⟩
  · obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 1) (b := 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (abs_sideSign_le j) hq
    exact mem_band_cutLeft_of_turn (by norm_num)
      (turn_mem_Ioo (abs_sideSign_le j _) hx ht (abs_sideSign_le j _)).2 hqi

/-- At the cut the column of the square right of it has the sheets. -/
theorem map_first_rightSquare_zero {hl : ∀ i, 1 ≤ l i} {α : ⦋0⦌ ⟶ ⦋a⦌}
    (he : l (α.toOrderHom 0) = 1) (hf : ∀ i, f' i = f (max i 1)) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (rightSquare hv j υ l hl e f) = middleMember hv j υ e f' := by
  refine map_keptMember _ (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_middleLines (fun _ ↦ rfl) (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun _ _ ↦ rfl)
    (fun i ↦ max i 1) fun q hq i hqi ↦ ⟨?_, (hf i).trans (bind_labelFun_id _).symm⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he.symm, he.symm⟩
  · obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 1) (b := 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (abs_sideSign_le j) hq
    exact mem_band_cutRight_of_middle
      (turn_mem_Ioo (abs_sideSign_le j _) hx ht (abs_sideSign_le j _)).1 hqi

/-- Far to the right the column of the square right of the cut has one sheet. -/
theorem map_first_rightSquare_one {hl : ∀ i, 1 ≤ l i} {α : ⦋0⦌ ⟶ ⦋a⦌}
    (he : l (α.toOrderHom 0) = 2) (hf : f' 1 = f 2) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (rightSquare hv j υ l hl e f) =
      rightMember hv (sideSign n j) (abs_sideSign_le j) υ e f' := by
  refine map_keptMember _ (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_rightLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) (abs_sideSign_le j)) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun _ _ ↦ rfl)
    (fun _ ↦ 2) fun q hq i hqi ↦ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he.symm, he.symm⟩
  · obtain ⟨h₁, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 2) (b := 2) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (abs_sideSign_le j) hq
    obtain rfl : i = 1 := eq_of_mem_cutLine (by norm_num) hqi
      (mem_band_total (abs_sideSign_le j _) hx ht)
    exact ⟨mem_band_cutRight_of_right (sideSign_eq j _) (le_of_lt h₁) ht,
      hf.trans (bind_labelFun_id _).symm⟩

end First

section Total

variable (α : ⦋a'⦌ ⟶ ⦋a⦌) {s : C(Canon.TopologicalSimplex n, ℝ)} {hs : ∀ x, |s x| ≤ 1}
  {l : Fin (a + 1) →o Fin 3} {hl : ∀ x i, l i = 1 → s x = 1 ∨ s x = -1}
  {e : Fin (b + 1) →o Fin 2} {f f' : Fin 3 → Option (Fin m)}

/-- The whole member over fewer lines. -/
theorem map_first_totalMember {l₂ : Fin (a' + 1) →o Fin 3}
    {hl₂ : ∀ x i, l₂ i = 1 → s x = 1 ∨ s x = -1} (he : ∀ i, l₂ i = l (α.toOrderHom i)) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (totalMember hv s hs l hl e f) = totalMember hv s hs l₂ hl₂ e f :=
  map_keptMember _ (isStrip_total (fun _ ↦ rfl) hs) (isStrip_total (fun _ ↦ rfl) hs) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ⟨he i, he i⟩) (Or.inl rfl) fun _ _ ↦ rfl) id
    fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩

/-- The column of the whole member far to the left, all its sheets alike. -/
theorem map_first_totalMember_left {α : ⦋0⦌ ⟶ ⦋a⦌} (he : l (α.toOrderHom 0) = 0)
    (hf : ∀ i, f' i = f 1) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (totalMember hv s hs l hl e f) = leftMember hv s hs (atStart n) e f' := by
  refine map_keptMember _ (isStrip_total (fun _ ↦ rfl) hs)
    (isStrip_leftLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun _ _ ↦ rfl) (fun _ ↦ 1) fun q hq i _ ↦ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he.symm, he.symm⟩
  · obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 0) (b := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) hs hq
    exact ⟨mem_band_total (hs _) hx ht, (hf i).trans (bind_labelFun_id _).symm⟩

/-- The column of the whole member far to the right. -/
theorem map_first_totalMember_right {α : ⦋0⦌ ⟶ ⦋a⦌} (he : l (α.toOrderHom 0) = 2)
    (hf : ∀ i, f' i = f 1) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (totalMember hv s hs l hl e f) = rightMember hv s hs (atStart n) e f' := by
  refine map_keptMember _ (isStrip_total (fun _ ↦ rfl) hs)
    (isStrip_rightLines (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun _ _ ↦ rfl) (fun _ ↦ 1) fun q hq i _ ↦ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he.symm, he.symm⟩
  · obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 2) (b := 2) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) hs hq
    exact ⟨mem_band_total (hs _) hx ht, (hf i).trans (bind_labelFun_id _).symm⟩

variable {j : Fin 2} {ι : Fin (a + 1) →o Fin 3}

/-- The column of the whole member at the cut. -/
theorem map_first_totalMember_middle
    {hι : ∀ x i, ι i = 1 → sideSign n j x = 1 ∨ sideSign n j x = -1} {α : ⦋0⦌ ⟶ ⦋a⦌}
    (he : ι (α.toOrderHom 0) = 1) (hf : ∀ i, f' i = f 1) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (totalMember hv (sideSign n j) (abs_sideSign_le j) ι hι e f) =
      middleMember hv j (atStart n) e f' := by
  refine map_keptMember _ (isStrip_total (fun _ ↦ rfl) (abs_sideSign_le j))
    (isStrip_middleLines (fun _ ↦ rfl) (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun _ _ ↦ rfl) (fun _ ↦ 1) fun q hq i _ ↦ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he.symm, he.symm⟩
  · obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 1) (b := 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (abs_sideSign_le j) hq
    exact ⟨mem_band_total (abs_sideSign_le j _) hx ht, (hf i).trans (bind_labelFun_id _).symm⟩

/-- The part of the whole member left of the cut, all its sheets alike. -/
theorem map_first_totalMember_leftSquare
    {hι : ∀ x i, ι i = 1 → sideSign n j x = 1 ∨ sideSign n j x = -1}
    {l₂ : Fin (a' + 1) →o Fin 3} {hl₂ : ∀ i, l₂ i ≤ 1} (he : ∀ i, l₂ i = ι (α.toOrderHom i))
    (hf : ∀ i, f' i = f 1) {h : (∀ x, (atStart n x : ℝ) = 0) ∨ f' 1 = none} :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (totalMember hv (sideSign n j) (abs_sideSign_le j) ι hι e f) =
      leftSquare hv j (atStart n) l₂ hl₂ e f' h := by
  refine map_keptMember _ (isStrip_total (fun _ ↦ rfl) (abs_sideSign_le j))
    (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl₂ i, hl₂ i⟩) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ⟨he i, he i⟩) (Or.inl rfl) fun _ _ ↦ rfl) (fun _ ↦ 1)
    fun q hq i _ ↦ ?_
  obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 0) (b := 2)
    (fun _ ↦ ⟨Fin.zero_le _, Fin.le_last _⟩) (fun _ ↦ ⟨Fin.zero_le _, Fin.le_last _⟩)
    (abs_sideSign_le j) hq
  exact ⟨mem_band_total (abs_sideSign_le j _) hx ht, (hf i).trans (bind_labelFun_id _).symm⟩

/-- The part of the whole member right of the cut, all its sheets alike. -/
theorem map_first_totalMember_rightSquare
    {hι : ∀ x i, ι i = 1 → sideSign n j x = 1 ∨ sideSign n j x = -1}
    {l₂ : Fin (a' + 1) →o Fin 3} {hl₂ : ∀ i, 1 ≤ l₂ i} (he : ∀ i, l₂ i = ι (α.toOrderHom i))
    (hf : ∀ i, f' i = f 1) :
    (Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌)
        (totalMember hv (sideSign n j) (abs_sideSign_le j) ι hι e f) =
      rightSquare hv j (atStart n) l₂ hl₂ e f' := by
  refine map_keptMember _ (isStrip_total (fun _ ↦ rfl) (abs_sideSign_le j))
    (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl₂ i, hl₂ i⟩) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ⟨he i, he i⟩) (Or.inl rfl) fun _ _ ↦ rfl) (fun _ ↦ 1)
    fun q hq i _ ↦ ?_
  obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 0) (b := 2)
    (fun _ ↦ ⟨Fin.zero_le _, Fin.le_last _⟩) (fun _ ↦ ⟨Fin.zero_le _, Fin.le_last _⟩)
    (abs_sideSign_le j) hq
  exact ⟨mem_band_total (abs_sideSign_le j _) hx ht, (hf i).trans (bind_labelFun_id _).symm⟩

end Total

section Second

variable {j : Fin 2} {f f' : Fin 3 → Option (Fin m)}
  {e : Fin (b + 1) →o Fin 2}

variable {β : ⦋0⦌ ⟶ ⦋b⦌} {υ : C(Canon.TopologicalSimplex n, unitInterval)}

/-- On the side of the sign the end of a column far to the left is the end of the strands. -/
theorem map_second_leftMember (hside : e (β.toOrderHom 0) = sideLevel j)
    {l : Fin 1 →o Fin 3} {hl : ∀ i, l i ≤ 1 ∧ l i ≤ 1} (he : l 0 = 0)
    (hf : ∀ i, f' (turnBand j i) = f i) :
    (Generation.saddleSub.toDiagram.map (secondIndex m 0 β)).app (op ⦋n⦌)
        (leftMember hv (sideSign n j) (abs_sideSign_le j) υ e f) =
      strandMember hv j (atStart n) l l hl f' := by
  have hS := isStrip_leftLines (r := ContinuousMap.const (Canon.TopologicalSimplex n) (1 : ℝ))
    (s := sideSign n j) (τ := atStart n) (υ := υ) (k := fun d ↦ (cellIndex 0 b d).len)
    (l := OrderHom.const _ 0) (l' := OrderHom.const _ 0) (e := e) (fun _ ↦ rfl)
    (fun _ ↦ ⟨rfl, rfl⟩) (abs_sideSign_le j)
  refine map_keptMember _ hS
    (isStrip_strand (fun _ ↦ rfl) (sideSign_eq j) hl fun _ ↦ rfl) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun i p ↦ (centre_eq (Or.inl rfl)).trans
      (centre_eq (Or.inr ⟨j, ?_, rfl⟩)).symm) (turnBand j) fun q hq i hqi ↦ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he, he⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hside
  · have hl₀ : ∀ i, l i = 0 := fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact he
    obtain ⟨-, h₂, -, ht⟩ := mem_box (fun _ ↦ rfl) (a := 0) (b := 0)
      (fun i ↦ ⟨(hl₀ i).ge, (hl₀ i).le⟩) (fun i ↦ ⟨(hl₀ i).ge, (hl₀ i).le⟩) (abs_sideSign_le j) hq
    obtain ⟨i', hi'⟩ : ∃ i', q ∈ band (ContinuousMap.const _ 1) (-1 / 2) (1 / 2) i' := by
      refine exists_mem_cutLine ?_ ?_ <;> simp only [ContinuousMap.const_apply, one_mul] <;>
        intro h
      · exact not_le.2 ht (abs_time_half (abs_sideSign_le j _) (le_of_lt h₂) (Or.inr h))
      · exact not_le.2 ht (abs_time_half (abs_sideSign_le j _) (le_of_lt h₂) (Or.inl h))
    have hband := mem_band_strand_of_left (j := j) rfl (le_of_lt h₂)
      (turned_time_pos (fun _ ↦ rfl) (sideSign_eq j) hl (fun _ ↦ rfl) hq).1 hi'
    obtain rfl : i = turnBand j i' := eq_of_mem_cutLine (by norm_num) hqi hband
    have hinv' := turnBand_turnBand j i'
    exact ⟨hinv'.symm ▸ hi', by rw [hinv', hf, bind_labelFun_id]⟩

/-- On the side of the sign the end of a column at the cut is the end of the strands. -/
theorem map_second_middleMember (hside : e (β.toOrderHom 0) = sideLevel j)
    {l : Fin 1 →o Fin 3} {hl : ∀ i, l i ≤ 1 ∧ l i ≤ 1} (he : l 0 = 1)
    (hf : ∀ i, f' i = f i) :
    (Generation.saddleSub.toDiagram.map (secondIndex m 0 β)).app (op ⦋n⦌)
        (middleMember hv j υ e f) = strandMember hv j (atStart n) l l hl f' := by
  have hS := isStrip_middleLines (r := ContinuousMap.const (Canon.TopologicalSimplex n) (1 : ℝ))
    (s := sideSign n j) (τ := atStart n) (υ := υ) (k := fun d ↦ (cellIndex 0 b d).len)
    (l := OrderHom.const _ 1) (l' := OrderHom.const _ 1) (e := e) (fun _ ↦ rfl)
    (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩
  refine map_keptMember _ hS
    (isStrip_strand (fun _ ↦ rfl) (sideSign_eq j) hl fun _ ↦ rfl) (𝟙 _) _
    (strandGrid_map _ (fun i ↦ ?_) (Or.inl rfl) fun i p ↦ (centre_eq (Or.inl rfl)).trans
      (centre_eq (Or.inr ⟨j, ?_, rfl⟩)).symm) id fun q hq i hqi ↦ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨he, he⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hside
  · have hl₁ : ∀ i, l i = 1 := fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact he
    obtain ⟨h₁, h₂, -, ht⟩ := mem_box (fun _ ↦ rfl) (a := 1) (b := 1)
      (fun i ↦ ⟨(hl₁ i).ge, (hl₁ i).le⟩) (fun i ↦ ⟨(hl₁ i).ge, (hl₁ i).le⟩) (abs_sideSign_le j) hq
    obtain ⟨i', hi'⟩ : ∃ i', q ∈ band (sideSign n j) (-1 / 2) (-1 / 20) i' :=
      exists_mem_cutLine (turn_ne_half (sideSign_eq j _) (le_of_lt h₂) ht)
        (turn_ne_twentieth (sideSign_eq j _) (le_of_lt h₁) ht)
    have hband := mem_band_strand_of_middle (le_of_lt h₁)
      (turned_time_pos (fun _ ↦ rfl) (sideSign_eq j) hl (fun _ ↦ rfl) hq).1 hi'
    obtain rfl : i = i' := eq_of_mem_cutLine (by norm_num) hqi hband
    exact ⟨hi', (hf i).trans (bind_labelFun_id _).symm⟩

/-- The side of the square left of the cut on the side of the sign: the strands, the two of the
saddle alike. -/
theorem map_second_leftSquare {l : Fin (a + 1) →o Fin 3} {hl : ∀ i, l i ≤ 1}
    {h : (∀ x, (υ x : ℝ) = 0) ∨ f 1 = none} (hside : e (β.toOrderHom 0) = sideLevel j)
    (hf : ∀ i, f' i = f (min i 1)) :
    (Generation.saddleSub.toDiagram.map (secondIndex m a β)).app (op ⦋n⦌)
        (leftSquare hv j υ l hl e f h) =
      strandMember hv j (atStart n) l l (fun i ↦ ⟨hl i, hl i⟩) f' := by
  refine map_keptMember _ (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_strand (fun _ ↦ rfl) (sideSign_eq j) (fun i ↦ ⟨hl i, hl i⟩) fun _ ↦ rfl) (𝟙 _) _
    (strandGrid_map _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl) fun i p ↦ (centre_eq (Or.inl rfl)).trans
      (centre_eq (Or.inr ⟨j, ?_, rfl⟩)).symm) (fun i ↦ min i 1) fun q hq i hqi ↦ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hside
  · obtain ⟨-, -, hx, ht⟩ := mem_box (fun _ ↦ rfl) (a := 0) (b := 2)
      (fun _ ↦ ⟨Fin.zero_le _, Fin.le_last _⟩) (fun _ ↦ ⟨Fin.zero_le _, Fin.le_last _⟩)
      (abs_sideSign_le j) hq
    exact ⟨mem_band_cutLeft_of_turn (by norm_num)
      (turn_mem_Ioo (abs_sideSign_le j _) hx ht (abs_sideSign_le j _)).2 hqi,
      (hf i).trans (bind_labelFun_id _).symm⟩

/-- The side of the square right of the cut on the side of the sign, only the last sheet kept. -/
theorem map_second_rightSquare {l : Fin (a + 1) →o Fin 3} {hl : ∀ i, 1 ≤ l i}
    (hside : e (β.toOrderHom 0) = sideLevel j) {h : f 0 = none ∧ f 1 = none} :
    (Generation.saddleSub.toDiagram.map (secondIndex m a β)).app (op ⦋n⦌)
        (rightSquare hv j υ l hl e f) =
      lastMember hv j (atStart n) l l (fun i ↦ ⟨hl i, hl i⟩) f h := by
  refine map_keptMember _ (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩) (𝟙 _) _
    (strandGrid_map _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl) fun i p ↦ (centre_eq (Or.inl rfl)).trans
      (centre_eq (Or.inr ⟨j, ?_, rfl⟩)).symm) id fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact hside

/-- A degenerate square left of the cut, at the end of the way. -/
theorem map_second_leftSquare_end {l : Fin (a + 1) →o Fin 3} {hl : ∀ i, l i ≤ 1}
    {e₀ : Fin 1 →o Fin 2} {h : f 1 = none} (β : ⦋b⦌ ⟶ ⦋0⦌) :
    (Generation.saddleSub.toDiagram.map (secondIndex m a β)).app (op ⦋n⦌)
        (leftSquare hv j (atEnd n) l hl e₀ f (Or.inr h)) =
      leftSquare hv j (atEnd n) l hl e f (Or.inr h) :=
  map_keptMember _ (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_cutLeft (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩) (𝟙 _) _
    (strandGrid_map _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl) fun _ _ ↦ (centre_eq (Or.inl rfl)).trans
      (centre_eq (Or.inl rfl)).symm) id fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩

/-- A degenerate square right of the cut, at the end of the way. -/
theorem map_second_rightSquare_end {l : Fin (a + 1) →o Fin 3} {hl : ∀ i, 1 ≤ l i}
    {e₀ : Fin 1 →o Fin 2} (β : ⦋b⦌ ⟶ ⦋0⦌) :
    (Generation.saddleSub.toDiagram.map (secondIndex m a β)).app (op ⦋n⦌)
        (rightSquare hv j (atEnd n) l hl e₀ f) = rightSquare hv j (atEnd n) l hl e f :=
  map_keptMember _ (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩)
    (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩) (𝟙 _) _
    (strandGrid_map _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl) fun _ _ ↦ (centre_eq (Or.inl rfl)).trans
      (centre_eq (Or.inl rfl)).symm) id fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩

end Second

end CobordismLow.Sites.Exchange
