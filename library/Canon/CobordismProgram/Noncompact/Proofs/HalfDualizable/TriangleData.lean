import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.LabelledPins
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# Adjunction cells and the two triangle identities

In a pinned bisimplicial space an adjunction cell is a simplex with cells satisfying the two
triangle identities.  Adding alternating labels to the vertices, row by row, keeps adjunction
cells.

## Main results

* `CobordismProgram.Noncompact.exists_isTriangleData_of_isAdjunctionCell`,
  `exists_isTriangleData_of_unitCounitCellOf`
* `CobordismProgram.Noncompact.isAdjunctionCell_labelSection`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismProgram.Noncompact

/-- **An adjunction cell with a named unit and counit has the two triangle identities for
them.** -/
theorem exists_isTriangleData_of_unitCounitCellOf
    {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W) {ω : levelPoint W 4}
    {η₀ ε₀ : HoArrow (W _⦋1⦌)} (h : UnitCounitCellOf W ω η₀ ε₀) :
    ∃ (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
      (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
      (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)),
      hW.IsTriangleData a b η ε ∧ HoPoint.arrow η = η₀ ∧ HoPoint.arrow ε = ε₀ := by
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hTT', hT'T, hηs, hηt, hεs, hεt, hη',
    hε', ⟨C, hCs, hCt, hC₂, hC₀, hC₁⟩, ⟨D, hDs, hDt, hD₂, hD₀, hD₁⟩,
    ⟨A, hAs, hAt, hA₂, hA₀, hA₁⟩, ⟨B, hBs, hBt, hB₂, hB₀, hB₁⟩, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := h
  obtain ⟨t, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) T
    (p := ⟨triangleOf W ω 0 1 2⟩) (q := ⟨triangleOf W ω 2 3 4⟩) hTs hTt
  obtain ⟨t', rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) T'
    (p := ⟨triangleOf W ω 2 3 4⟩) (q := ⟨triangleOf W ω 0 1 2⟩) hTT'.endpoints.1.symm
    hT'T.endpoints.1
  have e₁ : t ≫ t' = 𝟙 _ := (HoPoint.isComposite_arrow_iff t t' (𝟙 _)).1 hTT'
  have e₂ : t' ≫ t = 𝟙 _ := (HoPoint.isComposite_arrow_iff t' t (𝟙 _)).1 hT'T
  have : IsIso t := ⟨t', e₁, e₂⟩
  let a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4) :=
    hW.face _ (IsPinned.levelMap_δ_zero ω (by decide) (by decide))
      (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) t
  let b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3) :=
    hW.face _ (IsPinned.levelMap_δ_two ω 0 1 2) (IsPinned.levelMap_δ_two ω 2 3 4) t
  let a' : hW.Cell (edgeOf W ω 3 4) (edgeOf W ω 1 2) :=
    hW.face _ (IsPinned.levelMap_δ_zero ω (by decide) (by decide))
      (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) t'
  let b' : hW.Cell (edgeOf W ω 2 3) (edgeOf W ω 0 1) :=
    hW.face _ (IsPinned.levelMap_δ_two ω 2 3 4) (IsPinned.levelMap_δ_two ω 0 1 2) t'
  have haa : a ≫ a' = 𝟙 _ := by rw [← hW.face_comp, e₁, hW.face_id]
  have hbb : b ≫ b' = 𝟙 _ := by rw [← hW.face_comp, e₁, hW.face_id]
  have ha : IsIso a := hW.isIso_face _ _ _ t
  have hb : IsIso b := hW.isIso_face _ _ _ t
  have ha' : a' = inv a := IsIso.eq_inv_of_hom_inv_id haa
  have hb' : b' = inv b := IsIso.eq_inv_of_hom_inv_id hbb
  obtain ⟨η, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) η₀
    (p := ⟨edgeOf W ω 1 1⟩) (q := ⟨edgeOf W ω 1 3⟩) hηs hηt
  obtain ⟨ε, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) ε₀
    (p := ⟨edgeOf W ω 0 2⟩) (q := ⟨edgeOf W ω 2 2⟩) hεs hεt
  refine ⟨a, b, ha, hb, η, ε, ?_, rfl, rfl⟩
  have hσ : (((HoPoint.arrow t').map (W.δ 0)).map (W.δ 1)).map (W.σ 0) =
      HoPoint.arrow (hW.sourceCell (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide) (by decide)
        (inv a)) := by
    rw [← ha', IsPinned.sourceCell, hW.arrow_degenerateCell, hW.arrow_face, hW.arrow_face]
    rfl
  obtain ⟨η', rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) η'
    (p := ⟨edgeOf W ω 3 3⟩) (q := ⟨edgeOf W ω 1 3⟩)
    (hη'.endpoints.2.1.trans (congrArg HoArrow.src hσ)) (hη'.endpoints.2.2.trans rfl)
  rw [hσ] at hη'
  have hη₁ := (HoPoint.isComposite_arrow_iff _ _ _).1 hη'
  have hε₁ : (HoPoint.arrow t').map (W.δ 1) = HoPoint.arrow (hW.hcomp (i := 2) (j := 3) (k := 4)
      (i' := 0) (j' := 1) (k' := 2) (by decide) (by decide) (by decide) (by decide) (inv b)
      (inv a)) := by
    rw [← hb', ← ha', hW.hcomp_eq_face t' rfl rfl, hW.arrow_face]
    rfl
  obtain ⟨ε', rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) ε'
    (p := ⟨edgeOf W ω 2 4⟩) (q := ⟨edgeOf W ω 2 2⟩)
    (hε'.endpoints.2.1.trans (congrArg HoArrow.src hε₁)) (hε'.endpoints.2.2.trans rfl)
  rw [hε₁] at hε'
  have hε₂ := (HoPoint.isComposite_arrow_iff _ _ _).1 hε'
  have whisker : ∀ {i j k i' j' k' : Fin 5} {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'}
      {hjk' : j' ≤ k'} {U : HoArrow (W _⦋2⦌)} {g : HoArrow (W _⦋1⦌)}
      (f₂ : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
      (f₀ : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')),
      U.src = triangleOf W ω i j k → U.tgt = triangleOf W ω i' j' k' →
      U.map (W.δ 2) = HoPoint.arrow f₂ → U.map (W.δ 0) = HoPoint.arrow f₀ →
      U.map (W.δ 1) = g → g = HoPoint.arrow (hW.hcomp hij hjk hij' hjk' f₂ f₀) := by
    intro i j k i' j' k' hij hjk hij' hjk' U g f₂ f₀ hs ht h₂ h₀ h₁
    obtain ⟨u, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) U
      (p := ⟨triangleOf W ω i j k⟩) (q := ⟨triangleOf W ω i' j' k'⟩) hs ht
    rw [hW.hcomp_eq_face u (HoPoint.arrow_injective ((hW.arrow_face _ _ _ u).trans h₂))
      (HoPoint.arrow_injective ((hW.arrow_face _ _ _ u).trans h₀)), hW.arrow_face]
    exact h₁.symm
  obtain rfl := whisker (hij := by decide) (hjk := by decide) (hij' := by decide)
    (hjk' := by decide) η' (𝟙 _) hAs hAt hA₂ hA₀ hA₁
  obtain rfl := whisker (hij := by decide) (hjk := by decide) (hij' := by decide)
    (hjk' := by decide) (𝟙 _) ε' hBs hBt hB₂ hB₀ hB₁
  obtain rfl := whisker (hij := by decide) (hjk := by decide) (hij' := by decide)
    (hjk' := by decide) (𝟙 _) η hCs hCt hC₂ hC₀ hC₁
  obtain rfl := whisker (hij := by decide) (hjk := by decide) (hij' := by decide)
    (hjk' := by decide) ε (𝟙 _) hDs hDt hD₂ hD₀ hD₁
  obtain ⟨z, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) z
    (p := ⟨edgeOf W ω 3 4⟩) (q := ⟨edgeOf W ω 1 2⟩) hz.endpoints.2.1 hz.endpoints.2.2
  obtain ⟨w, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) w
    (p := ⟨edgeOf W ω 0 1⟩) (q := ⟨edgeOf W ω 2 3⟩) hw.endpoints.2.1 hw.endpoints.2.2
  obtain rfl := (HoPoint.isComposite_arrow_iff _ _ _).1 hz
  obtain rfl := (HoPoint.isComposite_arrow_iff _ _ _).1 hw
  rw [← hη₁, ← hε₂] at hz'
  have hl : (HoPoint.arrow t).map (W.δ 0) = HoPoint.arrow a := (hW.arrow_face _ _ _ t).symm
  have hr : (HoPoint.arrow t').map (W.δ 2) = HoPoint.arrow (inv b) :=
    hb' ▸ (hW.arrow_face _ _ _ t').symm
  rw [hl] at hz'
  rw [hr] at hw'
  refine ⟨(HoPoint.isComposite_arrow_iff a _ (𝟙 _)).1 hz', ?_⟩
  have := (HoPoint.isComposite_arrow_iff _ (inv b) (𝟙 _)).1 hw'
  exact (cancel_mono (inv b)).1 (this.trans (IsIso.hom_inv_id b).symm)

/-- **An adjunction cell of a pinned space has the two triangle identities.** -/
theorem exists_isTriangleData_of_isAdjunctionCell
    {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W) {ω : levelPoint W 4}
    (h : AdmitsAdjoints.IsAdjunctionCell W ω) :
    ∃ (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
      (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
      (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)), hW.IsTriangleData a b η ε := by
  obtain ⟨η₀, ε₀, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 h
  obtain ⟨a, b, ha, hb, η, ε, hd, -, -⟩ := exists_isTriangleData_of_unitCounitCellOf hW h
  exact ⟨a, b, ha, hb, η, ε, hd⟩

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {L : Type u}

/-- **Alternating labels keep adjunction cells.** -/
theorem isAdjunctionCell_labelSection {ω : levelPoint (pinned Y) 4}
    (h : AdmitsAdjoints.IsAdjunctionCell (pinned Y) ω) (l : Fin 5 → L) (h₀ : l 0 = l 2)
    (h₁ : l 1 = l 3) (h₂ : l 2 = l 4) :
    AdmitsAdjoints.IsAdjunctionCell (labelledPins (pointOfPair Y L))
      (((labelSection (op ⦋4⦌) l).app (op ⦋0⦌)).app (op ⦋0⦌) ω) := by
  let P := labelledPins (pointOfPair Y L)
  let s (n : ℕ) (k : Fin (n + 1) → L) : (pinned Y) _⦋n⦌ ⟶ P _⦋n⦌ := labelSection (op ⦋n⦌) k
  have push : ∀ {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (n + 1) → L) (k' : Fin (m + 1) → L)
      (u : HoArrow ((pinned Y) _⦋n⦌)), (∀ v, k (θ.toOrderHom v) = k' v) →
      (u.map (s n k)).map (P.map θ.op) = (u.map ((pinned Y).map θ.op)).map (s m k') := by
    intro n m θ k k' u hk
    obtain rfl : k' = k ∘ θ.toOrderHom := funext fun v => (hk v).symm
    rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg (fun φ => u.map φ) (map_comp_labelSection θ.op k).symm
  have pt : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋4⦌) (k' : Fin (m + 1) → L), (∀ v, l (θ.toOrderHom v) = k' v) →
      levelMap θ (((s 4 l).app (op ⦋0⦌)).app (op ⦋0⦌) ω) =
        ((s m k').app (op ⦋0⦌)).app (op ⦋0⦌) (levelMap θ ω) := by
    intro m θ k' hk
    obtain rfl : k' = l ∘ θ.toOrderHom := funext fun v => (hk v).symm
    exact (congrArg (fun φ : (pinned Y) _⦋4⦌ ⟶ P _⦋m⦌ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (map_comp_labelSection θ.op l)).symm
  have tri : ∀ (i j q : Fin 5) (k : Fin 3 → L), i ≤ j → j ≤ q → l i = k 0 → l j = k 1 →
      l q = k 2 → ∀ x, x = triangleOf (pinned Y) ω i j q →
      ((s 2 k).app (op ⦋0⦌)).app (op ⦋0⦌) x =
        triangleOf P (((s 4 l).app (op ⦋0⦌)).app (op ⦋0⦌) ω) i j q := by
    intro i j q k hij hjq e₀ e₁ e₂ x hx
    rw [hx]
    refine (pt _ k fun v => ?_).symm
    match v with
    | (0 : Fin 3) => exact e₀
    | (1 : Fin 3) => exact (congrArg l (sup_of_le_right hij)).trans e₁
    | (2 : Fin 3) =>
      exact (congrArg l (sup_of_le_right ((sup_le (hij.trans hjq) hjq)))).trans e₂
  have edge : ∀ (i j : Fin 5) (k : Fin 2 → L), i ≤ j → l i = k 0 → l j = k 1 →
      ∀ x, x = edgeOf (pinned Y) ω i j →
      ((s 1 k).app (op ⦋0⦌)).app (op ⦋0⦌) x =
        edgeOf P (((s 4 l).app (op ⦋0⦌)).app (op ⦋0⦌) ω) i j := by
    intro i j k hij e₀ e₁ x hx
    rw [hx]
    refine (pt _ k fun v => ?_).symm
    match v with
    | (0 : Fin 2) => exact e₀
    | (1 : Fin 2) => exact (congrArg l (sup_of_le_right hij)).trans e₁
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, hTT', hT'T, hηs, hηt, hεs, hεt, hη',
    hε', ⟨C, hCs, hCt, hC₂, hC₀, hC₁⟩, ⟨D, hDs, hDt, hD₂, hD₀, hD₁⟩,
    ⟨A, hAs, hAt, hA₂, hA₀, hA₁⟩, ⟨B, hBs, hBt, hB₂, hB₀, hB₁⟩, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := h
  let u := l 1
  let v := l 2
  have hδ : ∀ {k : Fin 3 → L} (i : Fin 3) (k' : Fin 2 → L) (W : HoArrow ((pinned Y) _⦋2⦌)),
      (∀ q, k (i.succAbove q) = k' q) →
      (W.map (s 2 k)).map (P.δ i) = (W.map ((pinned Y).δ i)).map (s 1 k') :=
    fun i k' W e => push (SimplexCategory.δ i) _ k' W e
  have hid : ∀ (i j : Fin 5) (k : Fin 2 → L), i ≤ j → l i = k 0 → l j = k 1 →
      (HoArrow.id (edgeOf (pinned Y) ω i j)).map (s 1 k) =
        HoArrow.id (edgeOf P (((s 4 l).app (op ⦋0⦌)).app (op ⦋0⦌) ω) i j) :=
    fun i j k hij e₀ e₁ => (HoArrow.map_id_arrow _ _).trans
      (congrArg HoArrow.id (edge i j k hij e₀ e₁ _ rfl))
  refine ⟨T.map (s 2 ![v, u, v]), T'.map (s 2 ![v, u, v]), η.map (s 1 ![u, u]),
    ε.map (s 1 ![v, v]), η'.map (s 1 ![u, u]), ε'.map (s 1 ![v, v]), lη.map (s 1 ![u, v]),
    εl.map (s 1 ![u, v]), ηr.map (s 1 ![v, u]), rε.map (s 1 ![v, u]),
    (HoArrow.src_map _ _).trans (tri 0 1 2 _ (by decide) (by decide) h₀ rfl rfl _ hTs),
    (HoArrow.tgt_map _ _).trans (tri 2 3 4 _ (by decide) (by decide) rfl h₁.symm h₂.symm _ hTt),
    ?_, ?_,
    (HoArrow.src_map _ _).trans (edge 1 1 _ (by decide) rfl rfl _ hηs),
    (HoArrow.tgt_map _ _).trans (edge 1 3 _ (by decide) rfl h₁.symm _ hηt),
    (HoArrow.src_map _ _).trans (edge 0 2 _ (by decide) h₀ rfl _ hεs),
    (HoArrow.tgt_map _ _).trans (edge 2 2 _ (by decide) rfl rfl _ hεt), ?_, ?_,
    ⟨C.map (s 2 ![v, u, u]),
      (HoArrow.src_map _ _).trans (tri 0 1 1 _ (by decide) (by decide) h₀ rfl rfl _ hCs),
      (HoArrow.tgt_map _ _).trans (tri 0 1 3 _ (by decide) (by decide) h₀ rfl h₁.symm _ hCt),
      ?_, ?_, ?_⟩,
    ⟨D.map (s 2 ![v, v, u]),
      (HoArrow.src_map _ _).trans (tri 0 2 3 _ (by decide) (by decide) h₀ rfl h₁.symm _ hDs),
      (HoArrow.tgt_map _ _).trans (tri 2 2 3 _ (by decide) (by decide) rfl rfl h₁.symm _ hDt),
      ?_, ?_, ?_⟩,
    ⟨A.map (s 2 ![u, u, v]),
      (HoArrow.src_map _ _).trans (tri 3 3 4 _ (by decide) (by decide) h₁.symm h₁.symm h₂.symm
        _ hAs),
      (HoArrow.tgt_map _ _).trans (tri 1 3 4 _ (by decide) (by decide) rfl h₁.symm h₂.symm _ hAt),
      ?_, ?_, ?_⟩,
    ⟨B.map (s 2 ![u, v, v]),
      (HoArrow.src_map _ _).trans (tri 1 2 4 _ (by decide) (by decide) rfl rfl h₂.symm _ hBs),
      (HoArrow.tgt_map _ _).trans (tri 1 2 2 _ (by decide) (by decide) rfl rfl rfl _ hBt),
      ?_, ?_, ?_⟩,
    ⟨z.map (s 1 ![u, v]), hz.map _, ?_⟩, ⟨w.map (s 1 ![v, u]), hw.map _, ?_⟩⟩
  · rw [HoArrow.src_map, ← HoArrow.map_id_arrow]
    exact hTT'.map _
  · rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow]
    exact hT'T.map _
  · have e : (((T'.map (s 2 ![v, u, v])).map (P.δ 0)).map (P.δ 1)).map (P.σ 0) =
        (((T'.map ((pinned Y).δ 0)).map ((pinned Y).δ 1)).map ((pinned Y).σ 0)).map
          (s 1 ![u, u]) := by
      rw [hδ 0 ![u, v] _ (fun q => by fin_cases q <;> rfl)]
      refine (congrArg (fun t => t.map (P.σ 0))
        (push (SimplexCategory.δ (1 : Fin 2)) ![u, v] ![u] _ (fun q => by fin_cases q; rfl))).trans
        ?_
      exact push (SimplexCategory.σ (0 : Fin 1)) ![u] ![u, u] _ (fun q => by fin_cases q <;> rfl)
    rw [e]
    exact hη'.map _
  · rw [hδ 1 ![v, v] _ (fun q => by fin_cases q <;> rfl)]
    exact hε'.map _
  · rw [hδ 2 ![v, u] _ (fun q => by fin_cases q <;> rfl), hC₂, hid 0 1 _ (by decide) h₀ rfl]
  · rw [hδ 0 ![u, u] _ (fun q => by fin_cases q <;> rfl), hC₀]
  · rw [hδ 1 ![v, u] _ (fun q => by fin_cases q <;> rfl), hC₁]
  · rw [hδ 2 ![v, v] _ (fun q => by fin_cases q <;> rfl), hD₂]
  · rw [hδ 0 ![v, u] _ (fun q => by fin_cases q <;> rfl), hD₀,
      hid 2 3 _ (by decide) rfl h₁.symm]
  · rw [hδ 1 ![v, u] _ (fun q => by fin_cases q <;> rfl), hD₁]
  · rw [hδ 2 ![u, u] _ (fun q => by fin_cases q <;> rfl), hA₂]
  · rw [hδ 0 ![u, v] _ (fun q => by fin_cases q <;> rfl), hA₀,
      hid 3 4 _ (by decide) h₁.symm h₂.symm]
  · rw [hδ 1 ![u, v] _ (fun q => by fin_cases q <;> rfl), hA₁]
  · rw [hδ 2 ![u, v] _ (fun q => by fin_cases q <;> rfl), hB₂, hid 1 2 _ (by decide) rfl rfl]
  · rw [hδ 0 ![v, v] _ (fun q => by fin_cases q <;> rfl), hB₀]
  · rw [hδ 1 ![u, v] _ (fun q => by fin_cases q <;> rfl), hB₁]
  · rw [hδ 0 ![u, v] _ (fun q => by fin_cases q <;> rfl), ← hid 1 2 ![u, v] (by decide) rfl rfl]
    exact hz'.map _
  · rw [hδ 2 ![v, u] _ (fun q => by fin_cases q <;> rfl),
      ← hid 0 1 ![v, u] (by decide) h₀ rfl]
    exact hw'.map _

end CobordismProgram.Noncompact
