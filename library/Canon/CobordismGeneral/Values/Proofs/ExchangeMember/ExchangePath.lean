import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberPieces
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SheetEdges

/-!
# The path between the two members of the exchange

Along the parameter of the exchange, from `1` to `-1`, the three rows as one over the two ends of
the first direction, and the last column over all its vertices, are admissible parts of one sheet.
So they give edges between the wholes and between the last columns of the two members, and the
second edge lies over the last column of the first.

## Main results

* `CobordismGeneral.Exchange.exists_edges_wholes`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

/-- Edges with a common column keep it between equal ends. -/
theorem exists_edges_of_column {W W' : SimplicialObject (SimplicialObject SSet.{0})} (φ : W ⟶ W')
    {b : ℕ} {p p' q q' : ((W _⦋0⦌) _⦋b⦌) _⦋0⦌} {u u' r r' : ((W' _⦋1⦌) _⦋b⦌) _⦋0⦌}
    (e₃ : SSet.Edge p p') (e : SSet.Edge u u')
    (h : imageAt φ e₃.edge = faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) e.edge)
    (hp : p = q) (hp' : p' = q') (hu : u = r) (hu' : u' = r') :
    ∃ (Γ : SSet.Edge r r') (Γ₃ : SSet.Edge q q'), imageAt φ Γ₃.edge = columnAt 1 Γ.edge := by
  subst hp hp' hu hu'
  exact ⟨e, e₃, h⟩

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub (n := j + 2) (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)

/-- The parameter of the exchange along the interval, from `1` to `-1`. -/
def exchangeParameter : C(I, ℝ) :=
  ⟨fun t ↦ 1 - 2 * t, by fun_prop⟩

/-- The parameter of the exchange is at most one in absolute value. -/
theorem abs_exchangeParameter_le (t : I) : |exchangeParameter t| ≤ 1 :=
  abs_le.2 ⟨by simp only [exchangeParameter, ContinuousMap.coe_mk]; linarith [t.2.2],
    by simp only [exchangeParameter, ContinuousMap.coe_mk]; linarith [t.2.1]⟩

variable (hc B₀) in
/-- The sheet of the path of the exchange. -/
abbrev pathSheet : Sheet (exchangeObjects hc B₀) I 3 3 1 :=
  exchangeSheet hc B₀ exchangeRows exchangeParameter abs_exchangeParameter_le

/-- Parts of the path are admissible over the outer rows and the outer cuts, and over the last
row alone. -/
theorem isPiece_path (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0) :
    (pathSheet hc B₀).IsPiece (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌) ∧
      (pathSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋1⦌) := by
  have h03 : ∀ v : Fin 2, ¬(1 ≤ ((between (m := 3) 0 3).toOrderHom v : ℕ) ∧
      ((between (m := 3) 0 3).toOrderHom v : ℕ) ≤ 2) := by decide
  refine ⟨isPiece_exchangeSheet hB _ _ _ (fun w hw ↦ absurd hw (h03 w))
    (fun v hv ↦ absurd hv (h03 v)), isPiece_exchangeSheet hB _ _ _ (fun w hw ↦ ?_)
    fun v _ p ↦ isCutAt_levelFace (Or.inl fun _ ↦ le_rfl)⟩
  exact absurd hw.2 (by simp)

/-- The points of a part of the path at a parameter are those of the member there. -/
theorem point_pathSheet {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    (h : (pathSheet hc B₀).IsPiece f g k) (t : I) {ε : ℝ} (hε : |ε| ≤ 1)
    (ht : exchangeParameter t = ε) (h' : (memberSheet hc B₀ ε hε).IsPiece f g k)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object y (exchangeAbove (f.toOrderHom i : ℕ)) = mk i) :
    Sheet.point y h t hmk = Sheet.point y h' PUnit.unit hmk := by
  subst ht
  exact Sheet.point_eq_of_agree y h hmk h' (ContinuousMap.const PUnit.{1} t) PUnit.unit
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hmk

/-- **The path of the wholes.** Edges from the whole and from the last column of the member at
`1` to those of the member at `-1`, the second over the last column of the first. -/
theorem exists_edges_wholes (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)
    {mk : Fin 2 → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object y
      (exchangeAbove ((between (m := 3) 0 3).toOrderHom i : ℕ)) = mk i)
    {mk₃ : Fin 4 → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk₃ : ∀ i : Fin 4, (exchangeObjects hc B₀).object y (exchangeAbove i) = mk₃ i)
    (θ : (⟨3, mk₃⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) ⟶ ⟨1, mk⟩)
    (hθ : ChainShape.Hom.index θ = between (m := 3) 0 3)
    {h₁ : |(1 : ℝ)| ≤ 1} {h₂ : |(-1 : ℝ)| ≤ 1}
    (w : (memberSheet hc B₀ 1 h₁).IsPiece (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌))
    (w' : (memberSheet hc B₀ (-1) h₂).IsPiece (between (m := 3) 0 3) (between (m := 3) 0 3)
      (𝟙 ⦋1⦌))
    (v : (memberSheet hc B₀ 1 h₁).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋1⦌))
    (v' : (memberSheet hc B₀ (-1) h₂).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)
      (𝟙 ⦋1⦌)) :
    ∃ (Γ : SSet.Edge (Sheet.point y w PUnit.unit hmk) (Sheet.point y w' PUnit.unit hmk))
      (Γ₃ : SSet.Edge (Sheet.point y v PUnit.unit hmk₃) (Sheet.point y v' PUnit.unit hmk₃)),
      imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map θ) Γ₃.edge =
        columnAt 1 Γ.edge := by
  obtain ⟨hW, hV⟩ := isPiece_path (hc := hc) hB
  have e₀ : exchangeParameter 0 = 1 := by simp [exchangeParameter]
  have e₁ : exchangeParameter 1 = -1 := by norm_num [exchangeParameter]
  exact exists_edges_of_column ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map θ)
    (Sheet.pathEdge y hV hmk₃ (ContinuousMap.id I)) (Sheet.pathEdge y hW hmk (ContinuousMap.id I))
    (Sheet.imageAt_pathEdge_eq_faceAt y hW hmk hV hmk₃ θ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (by rw [Category.comp_id]; exact hθ) (by rw [SimplexCategory.const_comp]; rfl) _)
    (point_pathSheet y hV 0 h₁ e₀ v hmk₃) (point_pathSheet y hV 1 h₂ e₁ v' hmk₃)
    (point_pathSheet y hW 0 h₁ e₀ w hmk) (point_pathSheet y hW 1 h₂ e₁ w' hmk)

end CobordismGeneral.Exchange
