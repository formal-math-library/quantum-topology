/-
The vectors and the step of a slab read through one row of four vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabVectors

/-!
# A slab read through one row

Compare the cut surfaces of the colours of a level, by cells between rows of four vertices, with
one row, that of the uncoloured level.  Then the vectors of all colours split along one
isomorphism into slab vectors, and a cell from this row to that of the next level which fixes
the outer parts is, along the same isomorphisms, whiskered by them.  So the vectors and the step
meet at one isomorphism.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.cutEndIso`: a row with an edge after it.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.paste_cutEndIso`: **pastings move along cells.**
* `FusionFieldTheory.CosliceTwo.SquareValues.cutMove_eq_cutEndIso`: **the row of a cut surface.**
* `FusionFieldTheory.Handles.Tower.map_comp_eq_slabVector`: **the vector of a colour.**
* `FusionFieldTheory.Handles.Tower.map_cell_eq_whiskered`: **the step.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart TensorCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory

/-- A pasting of three parts, moved along cells of the parts and of the whole. -/
theorem paste_of_cells {B : Type*} [Bicategory B] {a₀ a₁ a₂ a₃ o : B} {t t' : a₀ ⟶ a₃}
    {p p' : a₀ ⟶ a₁} {d d' : a₁ ⟶ a₂} {q q' : a₂ ⟶ a₃} {c : a₃ ⟶ o} {x : a₀ ⟶ o}
    {b₁ : a₁ ⟶ o} {b₂ : a₂ ⟶ o} (Y : t ≫ c ⟶ p ≫ d ≫ q ≫ c) (Y' : t' ≫ c ⟶ p' ≫ d' ≫ q' ≫ c)
    (u : t ⟶ t') (φ : p ⟶ p') (η : d ⟶ d') (ψ : q ⟶ q')
    (hu : u ▷ c ≫ Y' = Y ≫ φ ▷ (d ≫ q ≫ c) ≫ p' ◁ (η ▷ (q ≫ c) ≫ d' ◁ ψ ▷ c))
    (v : x ⟶ t ≫ c) (gp : x ⟶ p ≫ b₁) (γ : b₁ ⟶ d ≫ b₂) (g₃ : b₂ ⟶ q ≫ c)
    (h : v ≫ Y = gp ≫ p ◁ (γ ≫ d ◁ g₃)) :
    (v ≫ u ▷ c) ≫ Y' =
      (gp ≫ φ ▷ b₁) ≫ p' ◁ ((γ ≫ η ▷ b₂) ≫ d' ◁ (g₃ ≫ ψ ▷ c)) := by
  simp only [Category.assoc, hu, reassoc_of% h, whiskerLeft_comp, ← whisker_exchange_assoc]

namespace CosliceTwo.SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {P Q : Type} [Preorder P] [Preorder Q]
  (G : SimplexFamily W P) {a b c d o : MarkedBicat h} (c₃ : d ⟶ o) {p q r s : P} {t : a ⟶ d}
  {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d}

/-- The long side of four elements and an edge after it, as the composite of the three short
sides and the edge. -/
def cutEndIso (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point) : t ≫ c₃ ≅ f ≫ g ≫ k ≫ c₃ :=
  whiskerRightIso (G.cutIso hpq hqr hrs θ α β γ) c₃ ≪≫ α_ f (g ≫ k) c₃ ≪≫
    whiskerLeftIso f (α_ g k c₃)

/-- **A pasting in one row is a pasting in another**, along a cell between the rows. -/
theorem paste_cutEndIso {G' : SimplexFamily W P} (m : CellFamily h G G') {t' : a ⟶ d}
    {f' : a ⟶ b} {g' : b ⟶ c} {k' : c ⟶ d} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point)
    (θ' : (⟨G'.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint _) ≅ f'.point) (β' : (⟨G'.edge hqr⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨G'.edge hrs⟩ : HoPoint _) ≅ k'.point) (u : t ⟶ t') (φ : f ⟶ f') (η : g ⟶ g')
    (ψ : k ⟶ k') (hu : θ.hom ≫ u = m.at_ (hpq.trans (hqr.trans hrs)) ≫ θ'.hom)
    (hφ : α.hom ≫ φ = m.at_ hpq ≫ α'.hom) (hη : β.hom ≫ η = m.at_ hqr ≫ β'.hom)
    (hψ : γ.hom ≫ ψ = m.at_ hrs ≫ γ'.hom) {x : a ⟶ o} {b₁ : b ⟶ o} {b₂ : c ⟶ o}
    (v : x ⟶ t ≫ c₃) (gp : x ⟶ f ≫ b₁) (γc : b₁ ⟶ g ≫ b₂) (g₃ : b₂ ⟶ k ≫ c₃)
    (hv : v ≫ (G.cutEndIso c₃ hpq hqr hrs θ α β γ).hom = gp ≫ f ◁ (γc ≫ g ◁ g₃)) :
    (v ≫ u ▷ c₃) ≫ (G'.cutEndIso c₃ hpq hqr hrs θ' α' β' γ').hom =
      (gp ≫ φ ▷ b₁) ≫ f' ◁ ((γc ≫ η ▷ b₂) ≫ g' ◁ (g₃ ≫ ψ ▷ c₃)) :=
  paste_of_cells _ _ u φ η ψ
    (whiskerRight_comp_assoc c₃ _ _ u φ η ψ
      (G.cutIso_natural m hpq hqr hrs θ α β γ θ' α' β' γ' u φ η ψ hu hφ hη hψ)) v gp γc g₃ hv

/-- The composite of four elements of a subfamily is that of their images. -/
theorem cutIso_reindex {G' : SimplexFamily W Q} {e : Q →o P}
    (hG : ∀ N (l : Fin (N + 1) →o Q), G'.simplex N l = G.simplex N (e.comp l)) {p q r s : Q}
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (e.monotone (hpq.trans (hqr.trans hrs)))⟩ : HoPoint (h.isPinned.segal 1)) ≅
      t.point)
    (α : (⟨G.edge (e.monotone hpq)⟩ : HoPoint _) ≅ f.point)
    (β : (⟨G.edge (e.monotone hqr)⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge (e.monotone hrs)⟩ : HoPoint _) ≅ k.point) :
    (G'.cutIso hpq hqr hrs (reindexIso (h := h) G hG (hpq.trans (hqr.trans hrs)) θ)
        (reindexIso (h := h) G hG hpq α) (reindexIso (h := h) G hG hqr β)
        (reindexIso (h := h) G hG hrs γ)).hom =
      (G.cutIso (e.monotone hpq) (e.monotone hqr) (e.monotone hrs) θ α β γ).hom := by
  change (θ.inv ≫ eqToHom (congrArg HoPoint.mk
      (edge_reindex G hG (hpq.trans (hqr.trans hrs)))).symm) ≫
      G'.chainBracket hpq (hqr.trans hrs)
        (eqToHom (congrArg HoPoint.mk (edge_reindex G hG hpq)) ≫ α.hom)
        (G'.chainBracket hqr hrs (eqToHom (congrArg HoPoint.mk (edge_reindex G hG hqr)) ≫ β.hom)
          (eqToHom (congrArg HoPoint.mk (edge_reindex G hG hrs)) ≫ γ.hom)) =
    θ.inv ≫ G.chainBracket (e.monotone hpq) ((e.monotone hqr).trans (e.monotone hrs)) α.hom
      (G.chainBracket (e.monotone hqr) (e.monotone hrs) β.hom γ.hom)
  rw [chainBracket_reindex G hG hqr hrs β.hom γ.hom,
    chainBracket_reindex G hG hpq (hqr.trans hrs) α.hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end CosliceTwo.SimplexFamily

namespace CosliceTwo.SquareValues

open SimplexFamily

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  (D : RectangleData F ⦋N⦌) {hW : IsMarked (pinnedMark (stepSpace Y))}

/-- The row of the vertices of a surface, over the column of the last one. -/
def lastRow : levelPoint (pinned (stepSpace Y)) N :=
  V.rowPoint D (SimplexCategory.const ⦋N⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N))
    (𝟙 ⦋N⦌) (isBelow_vertexLe fun _ ↦ Fin.le_last _)

/-- The start of the interval in the family of the last vertex. -/
def startRow (N : ℕ) : Fin (N + 1) →o Fin 2 × Fin (N + 1) where
  toFun i := (0, i)
  monotone' _ _ h := ⟨le_rfl, h⟩

/-- The faces of the row are the start of the family of the last vertex. -/
theorem simplex_lastRow (M : ℕ) (l : Fin (M + 1) →o Fin (N + 1)) :
    (ofPoint (V.lastRow D)).simplex M l = (V.lastFamily D).simplex M ((startRow N).comp l) :=
  (V.levelMap_rowPoint D (SimplexCategory.mkHom l) _ _ _ _).trans (V.rowPoint_congr D
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))) rfl rfl _ _)

variable (i j l : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)
  [IsIso (V.moveSide (hW := hW) D l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)]
  [IsIso (V.moveSide (hW := hW) D j (Fin.last N) i j (hjl.trans (Fin.le_last l)) hij le_rfl)]

/-- **The isomorphism of a surface cut twice is that of the row of its vertices.** -/
theorem cutMove_eq_cutEndIso :
    (V.cutMove (hW := hW) D i j l (Fin.last N) hij hjl (Fin.le_last l)).hom =
      ((ofPoint (V.lastRow D)).cutEndIso (V.circleHom D hW (Fin.last N)) hij hjl (Fin.le_last l)
        (t := V.sideHom D hW (Fin.last N) i (Fin.last N) (Fin.le_last i) le_rfl)
        (f := V.sideHom D hW j i j hij le_rfl) (g := V.sideHom D hW l j l hjl le_rfl)
        (k := V.sideHom D hW (Fin.last N) l (Fin.last N) (Fin.le_last l) le_rfl)
        (reindexIso (h := hW) _ (V.simplex_lastRow D) (hij.trans (hjl.trans (Fin.le_last l)))
          (V.lastStartIso D i (Fin.last N) (Fin.le_last i)))
        (reindexIso (h := hW) _ (V.simplex_lastRow D) hij (V.lastStartIso D i j hij ≪≫
          (asIso (V.moveSide (hW := hW) D j (Fin.last N) i j (hjl.trans (Fin.le_last l)) hij
            le_rfl)).symm))
        (reindexIso (h := hW) _ (V.simplex_lastRow D) hjl (V.lastStartIso D j l hjl ≪≫
          (asIso (V.moveSide (hW := hW) D l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)).symm))
        (reindexIso (h := hW) _ (V.simplex_lastRow D) (Fin.le_last l)
          (V.lastStartIso D l (Fin.last N) (Fin.le_last l)))).hom := by
  refine (V.cutMove_eq D i j l hij hjl).trans ?_
  refine congrArg (fun T ↦ T ▷ _ ≫ _ ≫ _) ?_
  exact (cutIso_reindex (h := hW) (V.lastFamily D) (V.simplex_lastRow D) hij hjl (Fin.le_last l)
    _ _ _ _).symm

end CosliceTwo.SquareValues

namespace Handles.Tower

open CosliceTwo SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {hM : IsMarked σ} {P : Type} [Preorder P]
  {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q : FinBimodCat k C D}
  {a : Option (Fin 4) → MarkedBicat hM} (E : HomReading a (slabCats o Q))
  {c₃ : a (some 3) ⟶ a none} (u₃ : (E.hom (some 3) none).obj c₃ ≅ 𝟙 o)
  (G G' : SimplexFamily W P) {i₀ i₁ i₂ i₃ : P} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
  {t t' : a (some 0) ⟶ a (some 3)} {p p' : a (some 0) ⟶ a (some 1)}
  {d d' : a (some 1) ⟶ a (some 2)} {q q' : a (some 2) ⟶ a (some 3)}
  (θ : (⟨G.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t.point)
  (α : (⟨G.edge h₀₁⟩ : HoPoint _) ≅ p.point) (β : (⟨G.edge h₁₂⟩ : HoPoint _) ≅ d.point)
  (γ : (⟨G.edge h₂₃⟩ : HoPoint _) ≅ q.point)
  (θ' : (⟨G'.edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ : HoPoint (hM.isPinned.segal 1)) ≅ t'.point)
  (m : CellFamily hM G G')

/-- **The vector of a colour at the row of its level.** When the cell of the cut surface of a
colour is the pasting of those of its parts in its row, then, moved by a cell of rows to the row
of the level, its vector is, along the isomorphism of that row, a slab vector of the moved
parts. -/
theorem map_comp_eq_slabVector
    (α' : (⟨G'.edge h₀₁⟩ : HoPoint _) ≅ p'.point) (β' : (⟨G'.edge h₁₂⟩ : HoPoint _) ≅ d'.point)
    (γ' : (⟨G'.edge h₂₃⟩ : HoPoint _) ≅ q'.point) (u : t ⟶ t') (φ : p ⟶ p') (η : d ⟶ d')
    (ψ : q ⟶ q') (hu : θ.hom ≫ u = m.at_ (h₀₁.trans (h₁₂.trans h₂₃)) ≫ θ'.hom)
    (hφ : α.hom ≫ φ = m.at_ h₀₁ ≫ α'.hom) (hη : β.hom ≫ η = m.at_ h₁₂ ≫ β'.hom)
    (hψ : γ.hom ≫ ψ = m.at_ h₂₃ ≫ γ'.hom) {c₀ : a (some 0) ⟶ a none}
    {b₁ : a (some 1) ⟶ a none} {b₂ : a (some 2) ⟶ a none}
    (u₀ : 𝟙 o ⟶ (E.hom (some 0) none).obj c₀) (v : c₀ ⟶ t ≫ c₃) (gp : c₀ ⟶ p ≫ b₁)
    (γc : b₁ ⟶ d ≫ b₂) (g₃ : b₂ ⟶ q ≫ c₃)
    (hv : v ≫ (G.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ α β γ).hom = gp ≫ p ◁ (γc ≫ d ◁ g₃)) :
    ((u₀ ≫ (E.hom (some 0) none).map v ≫ (E.legIso u₃ t).hom) ≫ (ρ_ _).hom) ≫
        (E.hom (some 0) (some 3)).map u ≫
          (unitSlab (E.slabIso (i := some 0) (j := some 1) (l := some 2) (m := some 3) u₃
            (G'.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ' α' β' γ'))).hom =
      slabVector (u₀ ≫ (E.hom (some 0) none).map (gp ≫ φ ▷ b₁) ≫ (E.compIso p' b₁).inv)
        (((E.hom (some 2) none).map (g₃ ≫ ψ ▷ c₃) ≫ (E.legIso u₃ q').hom) ≫ (ρ_ _).hom)
        ((E.hom (some 1) none).map (γc ≫ η ▷ b₂) ≫ (E.compIso d' b₂).inv) := by
  rw [← comp_eq_slabVector_of_reading E u₀ u₃ _ _ _ _ (v ≫ u ▷ c₃)
    (G.paste_cutEndIso c₃ m h₀₁ h₁₂ h₂₃ θ α β γ θ' α' β' γ' u φ η ψ hu hφ hη hψ v gp γc g₃ hv)]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (u₀ ≫ ·)
    ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (E.legIso_natural u₃ u)).trans (Category.assoc _ _ _).symm))))).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ _) (Category.assoc u₀ _ _)))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (rightUnitor_naturality _).symm

/-- **The step at a slab**: a cell between the rows of two levels which fixes the outer parts is
read, along the isomorphisms of the two rows, as its middle part whiskered by the outer ones. -/
theorem map_cell_eq_whiskered (α' : (⟨G'.edge h₀₁⟩ : HoPoint _) ≅ p.point)
    (β' : (⟨G'.edge h₁₂⟩ : HoPoint _) ≅ d'.point) (γ' : (⟨G'.edge h₂₃⟩ : HoPoint _) ≅ q.point)
    (u : t ⟶ t') (η : d ⟶ d') (hu : θ.hom ≫ u = m.at_ (h₀₁.trans (h₁₂.trans h₂₃)) ≫ θ'.hom)
    (hα : α.hom = m.at_ h₀₁ ≫ α'.hom) (hη : β.hom ≫ η = m.at_ h₁₂ ≫ β'.hom)
    (hγ : γ.hom = m.at_ h₂₃ ≫ γ'.hom) :
    (E.hom (some 0) (some 3)).map u ≫
        (unitSlab (E.slabIso (i := some 0) (j := some 1) (l := some 2) (m := some 3) u₃
          (G'.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ' α' β' γ'))).hom =
      (unitSlab (E.slabIso (i := some 0) (j := some 1) (l := some 2) (m := some 3) u₃
          (G.cutEndIso c₃ h₀₁ h₁₂ h₂₃ θ α β γ))).hom ≫
        (E.hom (some 0) (some 1)).obj p ◁ (E.hom (some 1) (some 2)).map η ▷
          (E.hom (some 2) (some 3)).obj q :=
  map_step_of_reading E u₃ _ _ u η (G.whiskerRight_comp_cutIso m c₃ h₀₁ h₁₂ h₂₃ θ α β γ θ' α'
    β' γ' u η hu hα hη hγ)

end Handles.Tower

end FusionFieldTheory
