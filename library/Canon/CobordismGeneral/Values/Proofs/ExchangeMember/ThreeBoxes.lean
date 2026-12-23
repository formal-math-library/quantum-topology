import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares

/-!
# Three consecutive boxes

In a marked bisimplicial space a square over three consecutive edges gives four cells: those of
the three boxes and that of the whole.  The cell of the whole is the horizontal composite of the
cells of the boxes, up to invertible cells at the two ends.  So when the outer boxes are
invertible, two such squares in one component make their middle cells conjugate after whiskering.

In the exchange the three boxes are the rows of one family of handles; the middle box carries the
handle.

## Main results

* `CobordismGeneral.Exchange.exists_whisker_of_two`: two boxes of a square.
* `CobordismGeneral.Exchange.exists_whisker_of_three`: the whole as a composite of whiskerings.
* `CobordismGeneral.Exchange.nonempty_arrowIso_middle`: the whole as the middle cell, conjugated.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- The edge between two vertices of a simplex, by their numbers. -/
abbrev between {m : ℕ} (i j : Fin (m + 1)) (hij : i ≤ j := by decide) : ⦋1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkOfLe i j hij

/-- Images of squares compose. -/
theorem squareImage_squareImage {a c d : ℕ} {θ : ⦋c⦌ ⟶ ⦋a⦌} {φ : ⦋d⦌ ⟶ ⦋c⦌} {ψ : ⦋d⦌ ⟶ ⦋a⦌}
    (e : φ ≫ θ = ψ) (K : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌) :
    squareImage φ (squareImage θ K) = squareImage ψ K := by
  subst e
  simp only [squareImage, op_comp, Functor.map_comp]
  rfl

/-- The cell of a square between two named 1-morphisms. -/
abbrev squareCell {a b : MarkedBicat h} {l l' : a ⟶ b} (K : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hl : edgeSource (W _⦋1⦌) K = l.edge) (hl' : edgeTarget (W _⦋1⦌) K = l'.edge) : l ⟶ l' :=
  HoPoint.edgeHom (p := l.point) (q := l'.point) K hl hl'

/-- Two edges of a simplex with a common start have sources with one mark, and so for ends. -/
theorem markOf_levelMap_between {m : ℕ} {i j i' j' : Fin (m + 1)} (hij : i ≤ j) (hij' : i' ≤ j')
    (ω : levelPoint W m) :
    (i = i' → markOf σ (startOf (levelMap (between i j hij) ω)) =
      markOf σ (startOf (levelMap (between i' j' hij') ω))) ∧
    (j = j' → markOf σ (endOf (levelMap (between i j hij) ω)) =
      markOf σ (endOf (levelMap (between i' j' hij') ω))) := by
  constructor
  · rintro rfl
    exact congrArg (markOf σ) ((IsPinned.levelMap_levelMap
      (θ := between i j hij) (ψ := between i j' hij' |> fun t => SimplexCategory.δ 1 ≫ t)
      (by ext v; fin_cases v; rfl) ω).trans (IsPinned.levelMap_levelMap rfl ω).symm)
  · rintro rfl
    exact congrArg (markOf σ) ((IsPinned.levelMap_levelMap
      (θ := between i j hij) (ψ := between i' j hij' |> fun t => SimplexCategory.δ 0 ≫ t)
      (by ext v; fin_cases v; rfl) ω).trans (IsPinned.levelMap_levelMap rfl ω).symm)

variable {a b c d : MarkedBicat h}

/-- **Two consecutive boxes of a square.** The cell of a long box is the composite of the
whiskered cells of its two parts, up to invertible cells at the two ends. -/
theorem exists_whisker_of_two {m : ℕ} {θ : ⦋2⦌ ⟶ ⦋m⦌} {u v w : ⦋1⦌ ⟶ ⦋m⦌}
    (hu : SimplexCategory.δ (2 : Fin 3) ≫ θ = u) (hv : SimplexCategory.δ (0 : Fin 3) ≫ θ = v)
    (hw : SimplexCategory.δ (1 : Fin 3) ≫ θ = w) (K : ((W _⦋m⦌) _⦋1⦌) _⦋0⦌)
    {f f' : a ⟶ b} {g g' : b ⟶ c} {l l' : a ⟶ c}
    (hf : edgeSource _ (squareImage u K) = f.edge) (hf' : edgeTarget _ (squareImage u K) = f'.edge)
    (hg : edgeSource _ (squareImage v K) = g.edge) (hg' : edgeTarget _ (squareImage v K) = g'.edge)
    (hl : edgeSource _ (squareImage w K) = l.edge)
    (hl' : edgeTarget _ (squareImage w K) = l'.edge) :
    ∃ (i : l ≅ f ≫ g) (j : l' ≅ f' ≫ g'),
      squareCell _ hl hl' ≫ j.hom =
        i.hom ≫ squareCell _ hf hf' ▷ g ≫ f' ◁ squareCell _ hg hg' := by
  have eu := squareImage_squareImage hu K
  have ev := squareImage_squareImage hv K
  have ew := squareImage_squareImage hw K
  obtain ⟨i, j, e⟩ := exists_bracket_horCell_of_triangles (h := h) (squareImage θ K)
    (f := f) (f' := f') (g := g) (g' := g') (l := l) (l' := l')
    (eu ▸ hf) (eu ▸ hf') (ev ▸ hg) (ev ▸ hg') (ew ▸ hl) (ew ▸ hl')
  simp only [eu, ev, ew] at e
  have split : ∀ {p q r : MarkedBicat h} {u u' : p ⟶ q} {v v' : q ⟶ r} (φ : u ⟶ u')
      (ψ : v ⟶ v'), (horCell φ ψ : u ≫ v ⟶ u' ≫ v') = φ ▷ v ≫ u' ◁ ψ := fun φ ψ =>
    ((horCell_comp _ _ _ _).trans (congrArg₂ horCell (Category.comp_id _)
      (Category.id_comp _))).symm
  exact ⟨isoOfCell i, isoOfCell j, e.trans (congrArg (_ ≫ ·) (split _ _))⟩

/-- **Three consecutive boxes.** The cell of the whole is the horizontal composite of the cells
of the boxes, up to invertible cells at the two ends. -/
theorem exists_whisker_of_three (K : ((W _⦋3⦌) _⦋1⦌) _⦋0⦌) {f f' : a ⟶ b} {g g' : b ⟶ c}
    {k k' : c ⟶ d} {l l' : a ⟶ d}
    (hf : edgeSource _ (squareImage (between (m := 3) 0 1) K) = f.edge)
    (hf' : edgeTarget _ (squareImage (between (m := 3) 0 1) K) = f'.edge)
    (hg : edgeSource _ (squareImage (between (m := 3) 1 2) K) = g.edge)
    (hg' : edgeTarget _ (squareImage (between (m := 3) 1 2) K) = g'.edge)
    (hk : edgeSource _ (squareImage (between (m := 3) 2 3) K) = k.edge)
    (hk' : edgeTarget _ (squareImage (between (m := 3) 2 3) K) = k'.edge)
    (hl : edgeSource _ (squareImage (between (m := 3) 0 3) K) = l.edge)
    (hl' : edgeTarget _ (squareImage (between (m := 3) 0 3) K) = l'.edge) :
    ∃ (i : l ≅ f ≫ g ≫ k) (j : l' ≅ f' ≫ g' ≫ k'),
      squareCell _ hl hl' ≫ j.hom = i.hom ≫ squareCell _ hf hf' ▷ (g ≫ k) ≫
        f' ◁ (squareCell _ hg hg' ▷ k ≫ g' ◁ squareCell _ hk hk') := by
  let P := edgeSource (W _⦋3⦌) K
  let Q := edgeTarget (W _⦋3⦌) K
  have src : ∀ {i j : Fin 4} (hij : i ≤ j),
      edgeSource _ (squareImage (between i j hij) K) = levelMap (between i j hij) P :=
    fun hij => (edgeSource_squareImage _ K).1
  have tgt : ∀ {i j : Fin 4} (hij : i ≤ j),
      edgeTarget _ (squareImage (between i j hij) K) = levelMap (between i j hij) Q :=
    fun hij => (edgeSource_squareImage _ K).2
  -- the middle diagonals
  let m : b ⟶ d :=
    { edge := levelMap (between 1 3) P
      start_eq := ((markOf_levelMap_between (i' := 1) (j' := 2) (by decide) (by decide) P).1
          rfl).trans (((congrArg (fun e => markOf σ (startOf e)) ((src _).symm.trans hg))).trans
            g.start_eq)
      end_eq := ((markOf_levelMap_between (i' := 2) (j' := 3) (by decide) (by decide) P).2
          rfl).trans (((congrArg (fun e => markOf σ (endOf e)) ((src _).symm.trans hk))).trans
            k.end_eq) }
  let m' : b ⟶ d :=
    { edge := levelMap (between 1 3) Q
      start_eq := ((markOf_levelMap_between (i' := 1) (j' := 2) (by decide) (by decide) Q).1
          rfl).trans (((congrArg (fun e => markOf σ (startOf e)) ((tgt _).symm.trans hg'))).trans
            g'.start_eq)
      end_eq := ((markOf_levelMap_between (i' := 2) (j' := 3) (by decide) (by decide) Q).2
          rfl).trans (((congrArg (fun e => markOf σ (endOf e)) ((tgt _).symm.trans hk'))).trans
            k'.end_eq) }
  have hm : edgeSource _ (squareImage (between (m := 3) 1 3) K) = m.edge := src _
  have hm' : edgeTarget _ (squareImage (between (m := 3) 1 3) K) = m'.edge := tgt _
  -- the first box and the diagonal, then the last two boxes
  obtain ⟨i₁, j₁, h₁⟩ := exists_whisker_of_two (θ := SimplexCategory.δ (2 : Fin 4))
    (by ext v; fin_cases v <;> rfl) (by ext v; fin_cases v <;> rfl)
    (by ext v; fin_cases v <;> rfl) K hf hf' hm hm' hl hl'
  obtain ⟨i₂, j₂, h₂⟩ := exists_whisker_of_two (θ := SimplexCategory.δ (0 : Fin 4))
    (by ext v; fin_cases v <;> rfl) (by ext v; fin_cases v <;> rfl)
    (by ext v; fin_cases v <;> rfl) K hg hg' hk hk' hm hm'
  refine ⟨i₁ ≪≫ Bicategory.whiskerLeftIso f i₂, j₁ ≪≫ Bicategory.whiskerLeftIso f' j₂, ?_⟩
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
  rw [reassoc_of% h₁, ← Bicategory.whiskerLeft_comp, h₂, Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc]

/-- When the outer boxes are invertible the whole is the middle cell, whiskered and conjugated. -/
theorem nonempty_arrowIso_middle (K : ((W _⦋3⦌) _⦋1⦌) _⦋0⦌) {f f' : a ⟶ b} {g g' : b ⟶ c}
    {k k' : c ⟶ d} {l l' : a ⟶ d}
    (hf : edgeSource _ (squareImage (between (m := 3) 0 1) K) = f.edge)
    (hf' : edgeTarget _ (squareImage (between (m := 3) 0 1) K) = f'.edge)
    (hg : edgeSource _ (squareImage (between (m := 3) 1 2) K) = g.edge)
    (hg' : edgeTarget _ (squareImage (between (m := 3) 1 2) K) = g'.edge)
    (hk : edgeSource _ (squareImage (between (m := 3) 2 3) K) = k.edge)
    (hk' : edgeTarget _ (squareImage (between (m := 3) 2 3) K) = k'.edge)
    (hl : edgeSource _ (squareImage (between (m := 3) 0 3) K) = l.edge)
    (hl' : edgeTarget _ (squareImage (between (m := 3) 0 3) K) = l'.edge)
    [IsIso (squareCell _ hf hf')] [IsIso (squareCell _ hk hk')] :
    Nonempty (Arrow.mk (squareCell _ hl hl') ≅ Arrow.mk (f ◁ (squareCell _ hg hg' ▷ k))) := by
  obtain ⟨i, j, e⟩ := exists_whisker_of_three K hf hf' hg hg' hk hk' hl hl'
  let α : f ⟶ f' := squareCell _ hf hf'
  let χ : k ⟶ k' := squareCell _ hk hk'
  refine ⟨Arrow.isoMk i (j ≪≫
    (Bicategory.whiskerLeftIso f' (Bicategory.whiskerLeftIso g' (asIso χ))).symm ≪≫
      (Bicategory.whiskerRightIso (asIso α) (g' ≫ k)).symm) ?_⟩
  simp only [Arrow.mk_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_inv, asIso_inv]
  rw [reassoc_of% e, Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc]
  simp [α, χ]

end CobordismGeneral.Exchange
