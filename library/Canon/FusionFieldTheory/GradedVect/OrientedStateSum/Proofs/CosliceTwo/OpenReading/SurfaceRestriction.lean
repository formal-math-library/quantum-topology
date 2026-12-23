/-
The cells of the surfaces of a restricted family.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.Surfaces

/-!
# Surfaces of a restricted family

The circles, edges, moves and cells of two vertices of the restriction of a family along a map of
simplices are those of the family at the images of the vertices.  So faces of surfaces have the
cells of the surfaces.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.circleObj_comap`, `edge_circleArr_comap`,
  `edge_sideArr_comap`: the objects and the edges.
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceCell_comap`: **the cells.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Transport

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- Composites of equal edges are equal. -/
theorem point_compArr_congr {a b c a' b' c' : MarkedBicat h} (ha : a = a') (hb : b = b')
    (hc : c = c') {f : MarkedArr h a b} {g : MarkedArr h b c} {f' : MarkedArr h a' b'}
    {g' : MarkedArr h b' c'} (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) :
    (compArr f g).point = (compArr f' g').point := by
  subst ha hb hc
  obtain rfl := MarkedArr.ext' hf
  obtain rfl := MarkedArr.ext' hg
  rfl

/-- Equal cells from equal points to equal units. -/
theorem eqToHom_comp_unitCell {N : ℕ} {ω ω' : levelPoint W N} (e : ω = ω') (i : Fin (N + 1))
    {a a' : MarkedBicat h} (ha : a = a') (hi : markAt σ ω i = a.mark)
    (hi' : markAt σ ω' i = a'.mark) :
    unitCell (h := h) ω i hi ≫
        eqToHom (congrArg (fun o : MarkedBicat h ↦ (idArr o).point) ha) =
      eqToHom (congrArg (fun t ↦ HoPoint.mk (edgeOf W t i i)) e) ≫ unitCell ω' i hi' := by
  subst e ha
  simp

/-- Cells of equal edges agree. -/
theorem edgeHom_transport {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {k k' : (Z _⦋1⦌) _⦋0⦌} (e : k = k') {p q p' q' : HoPoint hZ} (ep : p = p') (eq : q = q')
    (hp : edgeSource Z k = p.point) (hq : edgeTarget Z k = q.point)
    (hp' : edgeSource Z k' = p'.point) (hq' : edgeTarget Z k' = q'.point) :
    HoPoint.edgeHom k hp hq ≫ eqToHom eq = eqToHom ep ≫ HoPoint.edgeHom k' hp' hq' := by
  subst e ep eq
  simp

variable {P : Type} [Preorder P] {G G' : SimplexFamily W P} {a b o a' b' o' : MarkedBicat h}

/-- **Cells of squares of equal families with equal sides agree.** -/
theorem squareCell_transport (hG : G = G') (ha : a = a') (hb : b = b') (ho : o = o')
    {f : MarkedArr h a o} {t : MarkedArr h a b} {g : MarkedArr h b o} {f' : MarkedArr h a' o'}
    {t' : MarkedArr h a' b'} {g' : MarkedArr h b' o'} (hf : f.edge = f'.edge)
    (ht : t.edge = t'.edge) (hg : g.edge = g'.edge) {p q p' q' : P} (hpq : p ≤ q)
    (hqq' : q ≤ q') (hpp' : p ≤ p') (hp'q' : p' ≤ q')
    {α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point} {α' : (⟨G'.edge hpq⟩ : HoPoint _) ≅ f'.point}
    {τ : (⟨G.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point}
    {τ' : (⟨G'.edge hqq'⟩ : HoPoint _) ≅ (idArr o').point}
    {θ : (⟨G.edge hpp'⟩ : HoPoint _) ≅ t.point} {θ' : (⟨G'.edge hpp'⟩ : HoPoint _) ≅ t'.point}
    {β : (⟨G.edge hp'q'⟩ : HoPoint _) ≅ g.point} {β' : (⟨G'.edge hp'q'⟩ : HoPoint _) ≅ g'.point}
    (hα : α.hom ≫ eqToHom (congrArg HoPoint.mk hf) =
      eqToHom (congrArg (fun F ↦ HoPoint.mk (SimplexFamily.edge F hpq)) hG) ≫ α'.hom)
    (hτ : τ.hom ≫ eqToHom (congrArg (fun o : MarkedBicat h ↦ (idArr o).point) ho) =
      eqToHom (congrArg (fun F ↦ HoPoint.mk (SimplexFamily.edge F hqq')) hG) ≫ τ'.hom)
    (hθ : θ.hom ≫ eqToHom (congrArg HoPoint.mk ht) =
      eqToHom (congrArg (fun F ↦ HoPoint.mk (SimplexFamily.edge F hpp')) hG) ≫ θ'.hom)
    (hβ : β.hom ≫ eqToHom (congrArg HoPoint.mk hg) =
      eqToHom (congrArg (fun F ↦ HoPoint.mk (SimplexFamily.edge F hp'q')) hG) ≫ β'.hom) :
    G.squareCell hpq hqq' hpp' hp'q' α τ θ β ≫ eqToHom (point_compArr_congr ha hb ho ht hg) =
      eqToHom (congrArg HoPoint.mk hf) ≫ G'.squareCell hpq hqq' hpp' hp'q' α' τ' θ' β' := by
  subst hG ha hb ho
  obtain rfl := MarkedArr.ext' hf
  obtain rfl := MarkedArr.ext' ht
  obtain rfl := MarkedArr.ext' hg
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hα hτ hθ hβ ⊢
  obtain rfl := Iso.ext hα
  obtain rfl := Iso.ext hτ
  obtain rfl := Iso.ext hθ
  obtain rfl := Iso.ext hβ
  rfl

end Transport

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

namespace SquareValues

variable (V : SquareValues F Y) {hW : IsMarked (pinnedMark (stepSpace Y))} {M N : ℕ}
  (D : RectangleData F ⦋N⦌) (φ : ⦋M⦌ ⟶ ⦋N⦌)

/-- A constant vertex followed by a map. -/
theorem const_comp_hom {K : SimplexCategory} (i : Fin (M + 1)) :
    SimplexCategory.const K ⦋M⦌ i ≫ φ = SimplexCategory.const K ⦋N⦌ (φ.toOrderHom i) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- An edge followed by a map. -/
theorem mkOfLe_comp_hom (i j : Fin (M + 1)) (hij : i ≤ j) :
    SimplexCategory.mkOfLe i j hij ≫ φ =
      SimplexCategory.mkOfLe (φ.toOrderHom i) (φ.toOrderHom j) (φ.toOrderHom.monotone hij) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))

/-- **The circles of a restricted family.** -/
theorem circleObj_comap (i : Fin (M + 1)) :
    (V.circleObj (D.comap φ) i : MarkedBicat hW) = V.circleObj D (φ.toOrderHom i) :=
  congrArg MarkedBicat.mk (congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋0⦌)) _)
    (D.point_congr (const_comp_hom φ i) (const_comp_hom φ i) _ _))

/-- The last point of a restricted family. -/
theorem lastPoint_comap : V.lastPoint (D.comap φ) = V.lastPoint D :=
  V.rowPoint_last (D.comap φ) D _ _ _ _ _ _

/-- The last object of a restricted family. -/
theorem lastObj_comap : (V.lastObj (D.comap φ) : MarkedBicat hW) = V.lastObj D :=
  congrArg (fun t ↦ (⟨markAt (pinnedMark (stepSpace Y)) t 0⟩ : MarkedBicat hW))
    (V.lastPoint_comap D φ)

/-- The edge of a vertex of a restricted family. -/
theorem edge_circleArr_comap (f i : Fin (M + 1)) (hi : i ≤ f) :
    (V.circleArr (hW := hW) (D.comap φ) f i hi).edge =
      (V.circleArr (hW := hW) D (φ.toOrderHom f) (φ.toOrderHom i)
        (φ.toOrderHom.monotone hi)).edge :=
  (V.rowPoint_comap φ D _ _ _ _).trans
    (V.rowPoint_congr D rfl (const_comp_hom φ f) (const_comp_hom φ i) _ _)

/-- The edge between two vertices of a restricted family. -/
theorem edge_sideArr_comap (f i j : Fin (M + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    (V.sideArr (hW := hW) (D.comap φ) f i j hij hj).edge =
      (V.sideArr (hW := hW) D (φ.toOrderHom f) (φ.toOrderHom i) (φ.toOrderHom j)
        (φ.toOrderHom.monotone hij) (φ.toOrderHom.monotone hj)).edge :=
  (V.rowPoint_comap φ D _ _ _ _).trans
    (V.rowPoint_congr D rfl (const_comp_hom φ f) (mkOfLe_comp_hom φ i j hij) _ _)

/-- A cell of a rectangle of a restricted family is that of the image rectangle. -/
theorem rowCell_comap {K : ℕ} (c : ⦋K⦌ ⟶ ⦋1⦌) {f₀ f₁ : ⦋0⦌ ⟶ ⦋M⦌} (f : ⦋1⦌ ⟶ ⦋M⦌) (g : ⦋K⦌ ⟶ ⦋M⦌)
    (h : IsBelow f g) (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀)
    (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁) (h₀ : IsBelow f₀ g) (h₁ : IsBelow f₁ g)
    {f₀' f₁' : ⦋0⦌ ⟶ ⦋N⦌} {f' : ⦋1⦌ ⟶ ⦋N⦌} {g' : ⦋K⦌ ⟶ ⦋N⦌} (hf : f ≫ φ = f') (hg : g ≫ φ = g')
    (h' : IsBelow f' g') (e₀' : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f' = f₀')
    (e₁' : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f' = f₁') (h₀' : IsBelow f₀' g')
    (h₁' : IsBelow f₁' g')
    (d₀ : HoPoint.mk (hZ := hW.isPinned.segal K) (V.rowPoint (D.comap φ) c f₀ g h₀) =
      HoPoint.mk (V.rowPoint D c f₀' g' h₀'))
    (d₁ : HoPoint.mk (hZ := hW.isPinned.segal K) (V.rowPoint (D.comap φ) c f₁ g h₁) =
      HoPoint.mk (V.rowPoint D c f₁' g' h₁')) :
    V.rowCell (D.comap φ) hW c f g h e₀ e₁ h₀ h₁ ≫ eqToHom d₁ =
      eqToHom d₀ ≫ V.rowCell D hW c f' g' h' e₀' e₁' h₀' h₁' :=
  edgeHom_transport ((V.rowPoint_comap φ D c f g h).trans (V.rowPoint_congr D rfl hf hg _ _))
    d₀ d₁ _ _ _ _

/-- The move of the edge of a vertex of a restricted family. -/
theorem moveCircle_comap (f f' i : Fin (M + 1)) (hf : f ≤ f') (hi : i ≤ f) :
    V.moveCircle (hW := hW) (D.comap φ) f f' i hf hi ≫
        eqToHom (congrArg HoPoint.mk (V.edge_circleArr_comap D φ f' i (hi.trans hf))) =
      eqToHom (congrArg HoPoint.mk (V.edge_circleArr_comap D φ f i hi)) ≫
        V.moveCircle D (φ.toOrderHom f) (φ.toOrderHom f') (φ.toOrderHom i)
          (φ.toOrderHom.monotone hf) (φ.toOrderHom.monotone hi) :=
  V.rowCell_comap D φ _ _ _ _ _ _ _ _ (mkOfLe_comp_hom φ f f' hf) (const_comp_hom φ i) _ _ _ _ _ _ _

/-- The move of the edge between two vertices of a restricted family. -/
theorem moveSide_comap (f f' i j : Fin (M + 1)) (hf : f ≤ f') (hij : i ≤ j) (hj : j ≤ f) :
    V.moveSide (hW := hW) (D.comap φ) f f' i j hf hij hj ≫
        eqToHom (congrArg HoPoint.mk (V.edge_sideArr_comap D φ f' i j hij (hj.trans hf))) =
      eqToHom (congrArg HoPoint.mk (V.edge_sideArr_comap D φ f i j hij hj)) ≫
        V.moveSide D (φ.toOrderHom f) (φ.toOrderHom f') (φ.toOrderHom i) (φ.toOrderHom j)
          (φ.toOrderHom.monotone hf) (φ.toOrderHom.monotone hij) (φ.toOrderHom.monotone hj) :=
  V.rowCell_comap D φ _ _ _ _ _ _ _ _ (mkOfLe_comp_hom φ f f' hf) (mkOfLe_comp_hom φ i j hij)
    _ _ _ _ _ _ _

/-- The square of two vertices of a restricted family. -/
theorem columnSquare_comap (f i j : Fin (M + 1)) (hij : i ≤ j) (hjf : j ≤ f) :
    V.columnSquare (hW := hW) (D.comap φ) f (g₀ := SimplexCategory.mkOfLe i j hij)
        (mkOfLe_le hij hjf) (k := 0) (k' := 1) (by decide) rfl rfl hij hjf ≫
      eqToHom (point_compArr_congr (V.circleObj_comap D φ i) (V.circleObj_comap D φ j)
        (V.lastObj_comap D φ) (V.edge_sideArr_comap D φ f i j hij hjf)
        (V.edge_circleArr_comap D φ f j hjf)) =
    eqToHom (congrArg HoPoint.mk (V.edge_circleArr_comap D φ f i (hij.trans hjf))) ≫
      V.columnSquare D (φ.toOrderHom f)
        (g₀ := SimplexCategory.mkOfLe (φ.toOrderHom i) (φ.toOrderHom j)
          (φ.toOrderHom.monotone hij))
        (mkOfLe_le (φ.toOrderHom.monotone hij) (φ.toOrderHom.monotone hjf)) (k := 0) (k' := 1)
        (by decide) rfl rfl (φ.toOrderHom.monotone hij) (φ.toOrderHom.monotone hjf) := by
  unfold columnSquare
  refine squareCell_transport ?_ (V.circleObj_comap D φ i) (V.circleObj_comap D φ j)
    (V.lastObj_comap D φ) (V.edge_circleArr_comap D φ f i (hij.trans hjf))
    (V.edge_sideArr_comap D φ f i j hij hjf) (V.edge_circleArr_comap D φ f j hjf) _ _ _ _
    ?_ ?_ ?_ ?_
  · refine (fun {G G' : SimplexFamily (pinned (stepSpace Y)) (Fin 2 × Fin 2)}
      (e : G.simplex = G'.simplex) ↦ (by cases G; cases G'; subst e; rfl : G = G')) ?_
    funext K e
    refine (V.rowPoint_comap φ D _ _ _ _).trans (V.rowPoint_congr D rfl (const_comp_hom φ f) ?_ _ _)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (mkOfLe_comp_hom φ i j hij))
  · simp only [crossIso, eqToIso.hom]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  · simp only [sideCell, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]
    rw [eqToHom_comp_unitCell (V.lastPoint_comap D φ) 0 (V.lastObj_comap D φ) rfl rfl,
      eqToHom_trans_assoc, eqToHom_trans_assoc]
  · simp only [startIso, eqToIso.hom]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  · simp only [crossIso, eqToIso.hom]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

/-- **The cell of two vertices of a restricted family is that of the images.** -/
theorem surfaceCell_comap (i j : Fin (M + 1)) (hij : i ≤ j) :
    V.surfaceCell (hW := hW) (D.comap φ) i j hij ≫
        eqToHom (point_compArr_congr (V.circleObj_comap D φ i) (V.circleObj_comap D φ j)
          (V.lastObj_comap D φ) (V.edge_sideArr_comap D φ j i j hij le_rfl)
          (V.edge_circleArr_comap D φ j j le_rfl)) =
      eqToHom (congrArg HoPoint.mk (V.edge_circleArr_comap D φ i i le_rfl)) ≫
        V.surfaceCell D (φ.toOrderHom i) (φ.toOrderHom j) (φ.toOrderHom.monotone hij) := by
  unfold surfaceCell
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (V.columnSquare_comap D φ j i j hij le_rfl)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (V.moveCircle_comap D φ i j i hij le_rfl)).trans (Category.assoc _ _ _))))

end SquareValues

end FusionFieldTheory.CosliceTwo
