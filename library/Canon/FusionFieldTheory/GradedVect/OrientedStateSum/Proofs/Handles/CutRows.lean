/-
The isomorphism of a surface cut twice from the row of its four vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquareFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutSurfaces

/-!
# Cut surfaces and rows

The long side of four vertices in a family of simplices is the composite of the three short ones,
naturally in cells between families.  For the family over the column of the last vertex this is
the isomorphism of a surface cut twice.  So a cell between the rows of two cut surfaces is a cell
of their long sides which commutes with the two isomorphisms and the cells of the three parts.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.cutIso`: the long side as the composite.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.cutIso_natural`: **naturally in cells of families.**
* `FusionFieldTheory.CosliceTwo.SquareValues.cutMove_eq`: **cut surfaces from rows.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.whiskerRight_comp_cutIso`: **cells between rows.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

/-- A square of composites of three parts stays one after whiskering with a last 1-morphism. -/
theorem whiskerRight_comp_assoc {B : Type*} [Bicategory B] {a₀ a₁ a₂ a₃ o : B}
    {t t' : a₀ ⟶ a₃} {f f' : a₀ ⟶ a₁} {g g' : a₁ ⟶ a₂} {k k' : a₂ ⟶ a₃} (c : a₃ ⟶ o)
    (Y : t ⟶ f ≫ g ≫ k) (Y' : t' ⟶ f' ≫ g' ≫ k') (u : t ⟶ t') (φ : f ⟶ f') (η : g ⟶ g')
    (ψ : k ⟶ k') (h : u ≫ Y' = Y ≫ φ ▷ (g ≫ k) ≫ f' ◁ (η ▷ k ≫ g' ◁ ψ)) :
    u ▷ c ≫ Y' ▷ c ≫ (α_ f' (g' ≫ k') c).hom ≫ f' ◁ (α_ g' k' c).hom =
      (Y ▷ c ≫ (α_ f (g ≫ k) c).hom ≫ f ◁ (α_ g k c).hom) ≫
        φ ▷ (g ≫ k ≫ c) ≫ f' ◁ (η ▷ (k ≫ c) ≫ g' ◁ ψ ▷ c) := by
  rw [← comp_whiskerRight_assoc, h]
  bicategory

/-- A composite of three parts whiskered with a last 1-morphism, in two steps. -/
theorem whiskerRight_assoc_of_eq {B : Type*} [Bicategory B] {a₀ a₁ a₂ a₃ o : B} {t : a₀ ⟶ a₃}
    {t' : a₁ ⟶ a₃} {f : a₀ ⟶ a₁} {g : a₁ ⟶ a₂} {k : a₂ ⟶ a₃} (c : a₃ ⟶ o) {Y : t ⟶ f ≫ g ≫ k}
    {x : t ⟶ f ≫ t'} {y : t' ⟶ g ≫ k} (hY : Y = x ≫ f ◁ y) :
    (x ▷ c ≫ (α_ f t' c).hom) ≫ f ◁ (y ▷ c ≫ (α_ g k c).hom) =
      Y ▷ c ≫ (α_ f (g ≫ k) c).hom ≫ f ◁ (α_ g k c).hom := by
  subst hY
  bicategory

namespace CosliceTwo

namespace SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {P : Type} [Preorder P]
  (G : SimplexFamily W P) {a b c d : MarkedBicat h} {p q r s : P} {t : a ⟶ d} {f : a ⟶ b}
  {g : b ⟶ c} {k : c ⟶ d}

/-- The long side of four elements as the composite of the three short ones. -/
def cutIso (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point) : t ≅ f ≫ g ≫ k :=
  isoOfCell (f := t) (g := compArr f (compArr g k))
    (θ.symm ≪≫ G.chainIso hpq (hqr.trans hrs) α (G.chainIso hqr hrs β γ))

/-- **A cell between two families commutes with the composites of the long sides.** -/
theorem cutIso_natural {G' : SimplexFamily W P} (m : CellFamily h G G') {t' : a ⟶ d}
    {f' : a ⟶ b} {g' : b ⟶ c} {k' : c ⟶ d} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point)
    (θ' : (⟨G'.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint _) ≅ f'.point) (β' : (⟨G'.edge hqr⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨G'.edge hrs⟩ : HoPoint _) ≅ k'.point) (u : t.point ⟶ t'.point)
    (φ : f.point ⟶ f'.point) (η : g.point ⟶ g'.point) (ψ : k.point ⟶ k'.point)
    (hu : θ.hom ≫ u = m.at_ (hpq.trans (hqr.trans hrs)) ≫ θ'.hom)
    (hφ : α.hom ≫ φ = m.at_ hpq ≫ α'.hom) (hη : β.hom ≫ η = m.at_ hqr ≫ β'.hom)
    (hψ : γ.hom ≫ ψ = m.at_ hrs ≫ γ'.hom) :
    (u : t ⟶ t') ≫ (G'.cutIso hpq hqr hrs θ' α' β' γ').hom =
      (G.cutIso hpq hqr hrs θ α β γ).hom ≫
        (φ : f ⟶ f') ▷ (g ≫ k) ≫ f' ◁ ((η : g ⟶ g') ▷ k ≫ g' ◁ (ψ : k ⟶ k')) := by
  change u ≫ θ'.inv ≫ G'.chainBracket hpq (hqr.trans hrs) α'.hom
      (G'.chainBracket hqr hrs β'.hom γ'.hom) =
    (θ.inv ≫ G.chainBracket hpq (hqr.trans hrs) α.hom (G.chainBracket hqr hrs β.hom γ.hom)) ≫
      horCell φ (𝟙 _) ≫ horCell (𝟙 f'.point) (horCell η (𝟙 _) ≫ horCell (𝟙 g'.point) ψ)
  rw [horCell_comp, horCell_comp]
  simp only [Category.comp_id, Category.id_comp]
  rw [Category.assoc, chainBracket_horCell, chainBracket_horCell, hφ, hη, hψ,
    ← CellFamily.at_comp_chainBracket, ← CellFamily.at_comp_chainBracket]
  refine (cancel_epi θ.hom).1 ?_
  rw [reassoc_of% hu, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- **A cell between two families at the middle part**: when it fixes the outer parts, the cell of
the long sides whiskered with a last 1-morphism commutes with the composites and the whiskered
cell of the middle parts. -/
theorem whiskerRight_comp_cutIso {G' : SimplexFamily W P} (m : CellFamily h G G')
    {o : MarkedBicat h} (c₃ : d ⟶ o) {t' : a ⟶ d} {g' : b ⟶ c} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point)
    (θ' : (⟨G'.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint _) ≅ f.point) (β' : (⟨G'.edge hqr⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨G'.edge hrs⟩ : HoPoint _) ≅ k.point) (u : t ⟶ t') (η : g ⟶ g')
    (hu : θ.hom ≫ u = m.at_ (hpq.trans (hqr.trans hrs)) ≫ θ'.hom)
    (hα : α.hom = m.at_ hpq ≫ α'.hom) (hη : β.hom ≫ η = m.at_ hqr ≫ β'.hom)
    (hγ : γ.hom = m.at_ hrs ≫ γ'.hom) :
    u ▷ c₃ ≫ (G'.cutIso hpq hqr hrs θ' α' β' γ').hom ▷ c₃ ≫ (α_ f (g' ≫ k) c₃).hom ≫
        f ◁ (α_ g' k c₃).hom =
      ((G.cutIso hpq hqr hrs θ α β γ).hom ▷ c₃ ≫ (α_ f (g ≫ k) c₃).hom ≫
        f ◁ (α_ g k c₃).hom) ≫ f ◁ η ▷ (k ≫ c₃) := by
  refine (whiskerRight_comp_assoc c₃ _ _ u (𝟙 f) η (𝟙 k) (G.cutIso_natural m hpq hqr hrs θ α β γ
    θ' α' β' γ' u (𝟙 f.point) η (𝟙 k.point) hu ((Category.comp_id _).trans hα) hη
    ((Category.comp_id _).trans hγ))).trans (congrArg (_ ≫ ·) ?_)
  rw [id_whiskerRight, Category.id_comp, id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.comp_id]

/-- The composite of four elements in two steps, the two short first edges moved. -/
theorem cutIso_eq {f₀ : a ⟶ b} {g₀ : b ⟶ c} {t' : b ⟶ d} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f₀.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g₀.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point)
    (δ : (⟨G.edge (hqr.trans hrs)⟩ : HoPoint _) ≅ t'.point) (μ : f₀.point ≅ f.point)
    (ν : g₀.point ≅ g.point) :
    (G.cutIso hpq hqr hrs θ (α ≪≫ μ) (β ≪≫ ν) γ).hom =
      ((isoOfCell (f := t) (g := compArr f₀ t')
          (θ.symm ≪≫ G.chainIso hpq (hqr.trans hrs) α δ)).hom ≫
        (isoOfCell (f := f₀) (g := f) μ).hom ▷ t') ≫
      f ◁ ((isoOfCell (f := t') (g := compArr g₀ k)
          (δ.symm ≪≫ G.chainIso hqr hrs β γ)).hom ≫
        (isoOfCell (f := g₀) (g := g) ν).hom ▷ k) := by
  change θ.inv ≫ G.chainBracket hpq (hqr.trans hrs) (α.hom ≫ μ.hom)
      (G.chainBracket hqr hrs (β.hom ≫ ν.hom) γ.hom) =
    ((θ.inv ≫ G.chainBracket hpq (hqr.trans hrs) α.hom δ.hom) ≫ horCell μ.hom (𝟙 _)) ≫
      horCell (𝟙 f.point) ((δ.inv ≫ G.chainBracket hqr hrs β.hom γ.hom) ≫ horCell ν.hom (𝟙 _))
  simp only [Category.assoc, Category.comp_id, chainBracket_horCell, Iso.hom_inv_id_assoc]

/-- A bracket of identifications in a subfamily, read back at the long edge, is that of the
family. -/
theorem chainBracket_reindex_eqToHom {Q : Type} [Preorder Q] {G' : SimplexFamily W Q} {r : Q →o P}
    (hG : ∀ N (e : Fin (N + 1) →o Q), G'.simplex N e = G.simplex N (r.comp e))
    {a b c : MarkedBicat h} {t : MarkedArr h a c} {f : MarkedArr h a b} {g : MarkedArr h b c}
    {p q s : Q} {p' q' s' : P} (hp : r p = p') (hq : r q = q') (hs : r s = s') (hpq : p ≤ q)
    (hqs : q ≤ s) (hpq' : p' ≤ q') (hqs' : q' ≤ s')
    (e : t.point = HoPoint.mk (G'.edge (hpq.trans hqs)))
    (e' : t.point = HoPoint.mk (G.edge (hpq'.trans hqs')))
    (e₁ : HoPoint.mk (G'.edge hpq) = f.point) (e₂ : HoPoint.mk (G'.edge hqs) = g.point)
    (e₁' : HoPoint.mk (G.edge hpq') = f.point) (e₂' : HoPoint.mk (G.edge hqs') = g.point) :
    eqToHom e ≫ G'.chainBracket hpq hqs (eqToHom e₁) (eqToHom e₂) =
      eqToHom e' ≫ G.chainBracket hpq' hqs' (eqToHom e₁') (eqToHom e₂') := by
  subst hp hq hs
  have k := chainBracket_reindex G hG hpq hqs (eqToHom e₁') (eqToHom e₂')
  rw [eqToHom_trans, eqToHom_trans] at k
  rw [k, eqToHom_trans_assoc]

end SimplexFamily

namespace SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  (D : RectangleData F ⦋N⦌) {hW : IsMarked (pinnedMark (stepSpace Y))}

/-- The family over the column of the last vertex. -/
abbrev lastFamily : SimplexFamily (pinned (stepSpace Y)) (Fin 2 × Fin (N + 1)) :=
  V.vertexFamily D (Fin.last N) (g₀ := 𝟙 ⦋N⦌) fun _ ↦ Fin.le_last _

/-- An edge at the start of the interval in the family of the last vertex. -/
abbrev lastStartIso (i j : Fin (N + 1)) (hij : i ≤ j) :
    (⟨(V.lastFamily D).edge (⟨le_rfl, hij⟩ : ((0 : Fin 2), i) ≤ (0, j))⟩ :
        HoPoint (hW.isPinned.segal 1)) ≅
      (V.sideArr (hW := hW) D (Fin.last N) i j hij (Fin.le_last j)).point :=
  V.startIso (hW := hW) D (Fin.last N) (g₀ := 𝟙 ⦋N⦌) (fun _ ↦ Fin.le_last _)
    (k := i) (k' := j) ⟨le_rfl, hij⟩ rfl rfl hij (Fin.le_last j)

/-- The composite of two sides, read in the family of the last vertex. -/
theorem sideIsoComp_last (i j : Fin (N + 1)) (hij : i ≤ j) :
    V.sideIsoComp (hW := hW) D i j (Fin.last N) hij (Fin.le_last j) =
      (V.lastStartIso D i (Fin.last N) (Fin.le_last i)).symm ≪≫
        (V.lastFamily D).chainIso (p := ((0 : Fin 2), i)) (q := (0, j))
          (r := (0, Fin.last N)) ⟨le_rfl, hij⟩ ⟨le_rfl, Fin.le_last j⟩
          (V.lastStartIso (hW := hW) D i j hij)
          (V.lastStartIso (hW := hW) D j (Fin.last N) (Fin.le_last j)) := by
  refine Iso.ext ?_
  let g := SimplexCategory.mkOfLeComp i j (Fin.last N) hij (Fin.le_last j)
  change (V.startIso (hW := hW) D (Fin.last N) (g₀ := g)
        (mkOfLeComp_le hij (Fin.le_last j) le_rfl) (k := 0) (k' := 2) ⟨le_rfl, by decide⟩ rfl rfl
        (hij.trans (Fin.le_last j)) le_rfl).inv ≫
      (V.vertexFamily D (Fin.last N) (g₀ := g)
          (mkOfLeComp_le hij (Fin.le_last j) le_rfl)).chainBracket
        (p := ((0 : Fin 2), 0)) (q := (0, 1)) (r := (0, 2)) ⟨le_rfl, by decide⟩ ⟨le_rfl, by decide⟩
        (V.startIso (hW := hW) D (Fin.last N) (g₀ := g) _ _ rfl rfl hij (Fin.le_last j)).hom
        (V.startIso (hW := hW) D (Fin.last N) (g₀ := g) _ _ rfl rfl (Fin.le_last j) le_rfl).hom =
    (V.lastStartIso D i (Fin.last N) (Fin.le_last i)).inv ≫
      (V.lastFamily D).chainBracket (p := ((0 : Fin 2), i)) (q := (0, j))
        (r := (0, Fin.last N)) ⟨le_rfl, hij⟩ ⟨le_rfl, Fin.le_last j⟩
        (V.lastStartIso (hW := hW) D i j hij).hom
        (V.lastStartIso (hW := hW) D j (Fin.last N) (Fin.le_last j)).hom
  simp only [lastStartIso, startIso, eqToIso.hom, eqToIso.inv]
  apply SimplexFamily.chainBracket_reindex_eqToHom (h := hW) (V.lastFamily D)
    (G' := V.vertexFamily D (Fin.last N) (g₀ := g) (mkOfLeComp_le hij (Fin.le_last j) le_rfl))
    (r := OrderHom.prodMap .id g.toOrderHom)
    (fun M e ↦ V.rowPoint_congr D rfl rfl
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) _ _)
    (p := ((0 : Fin 2), (0 : Fin 3))) (q := (0, 1)) (s := (0, 2)) (p' := (0, i)) (q' := (0, j))
    (s' := (0, Fin.last N)) rfl rfl rfl ⟨le_rfl, by decide⟩ ⟨le_rfl, by decide⟩ _ _ _ _ _ _ _ _

variable (i j l : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)
  [IsIso (V.moveSide (hW := hW) D l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)]
  [IsIso (V.moveSide (hW := hW) D j (Fin.last N) i j (hjl.trans (Fin.le_last l)) hij le_rfl)]

/-- The long side of a surface cut twice as the composite of its three parts. -/
def cutComp :
    V.sideHom D hW (Fin.last N) i (Fin.last N) (hij.trans (hjl.trans (Fin.le_last l))) le_rfl ≅
      V.sideHom D hW j i j hij le_rfl ≫ V.sideHom D hW l j l hjl le_rfl ≫
        V.sideHom D hW (Fin.last N) l (Fin.last N) (Fin.le_last l) le_rfl :=
  (V.lastFamily D).cutIso (p := ((0 : Fin 2), i)) (q := (0, j)) (r := (0, l))
    (s := (0, Fin.last N)) ⟨le_rfl, hij⟩ ⟨le_rfl, hjl⟩ ⟨le_rfl, Fin.le_last l⟩
    (V.lastStartIso D i (Fin.last N) (hij.trans (hjl.trans (Fin.le_last l))))
    (V.lastStartIso D i j hij ≪≫
      (asIso (V.moveSide (hW := hW) D j (Fin.last N) i j (hjl.trans (Fin.le_last l)) hij
        le_rfl)).symm)
    (V.lastStartIso D j l hjl ≪≫
      (asIso (V.moveSide (hW := hW) D l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)).symm)
    (V.lastStartIso D l (Fin.last N) (Fin.le_last l))

/-- **The isomorphism of a surface cut twice comes from the row of its vertices.** -/
theorem cutMove_eq :
    (V.cutMove (hW := hW) D i j l (Fin.last N) hij hjl (Fin.le_last l)).hom =
      (V.cutComp D i j l hij hjl).hom ▷ V.circleHom D hW (Fin.last N) ≫ (α_ _ _ _).hom ≫
        V.sideHom D hW j i j hij le_rfl ◁ (α_ _ _ _).hom := by
  have key : ∀ (i j : Fin (N + 1)) (hij : i ≤ j) [IsIso (V.moveSide (hW := hW) D j (Fin.last N) i j
        (Fin.le_last j) hij le_rfl)],
      (V.triangleMove (hW := hW) D i j (Fin.last N) hij (Fin.le_last j)).hom =
        ((isoOfCell (f := V.sideArr D (Fin.last N) i (Fin.last N) (Fin.le_last i) le_rfl)
            (g := compArr (V.sideArr D (Fin.last N) i j hij (Fin.le_last j))
              (V.sideArr D (Fin.last N) j (Fin.last N) (Fin.le_last j) le_rfl))
            ((V.lastStartIso D i (Fin.last N) (Fin.le_last i)).symm ≪≫
              (V.lastFamily D).chainIso (p := ((0 : Fin 2), i)) (q := (0, j))
                (r := (0, Fin.last N)) ⟨le_rfl, hij⟩ ⟨le_rfl, Fin.le_last j⟩
                (V.lastStartIso (hW := hW) D i j hij)
                (V.lastStartIso (hW := hW) D j (Fin.last N) (Fin.le_last j)))).hom ≫
          (isoOfCell (f := V.sideArr D (Fin.last N) i j hij (Fin.le_last j))
            (g := V.sideArr D j i j hij le_rfl) (asIso (V.moveSide (hW := hW) D j (Fin.last N) i j
              (Fin.le_last j) hij le_rfl)).symm).hom ▷
            V.sideHom D hW (Fin.last N) j (Fin.last N) (Fin.le_last j) le_rfl) ▷
          V.circleHom D hW (Fin.last N) ≫ (α_ _ _ _).hom := fun i j hij _ => by
    rw [← V.sideIsoComp_last]
    rfl
  have hY := (V.lastFamily D).cutIso_eq (p := ((0 : Fin 2), i)) (q := (0, j)) (r := (0, l))
    (s := (0, Fin.last N)) (t := V.sideHom D hW (Fin.last N) i (Fin.last N) (Fin.le_last i) le_rfl)
    (f := V.sideHom D hW j i j hij le_rfl) (g := V.sideHom D hW l j l hjl le_rfl)
    (k := V.sideHom D hW (Fin.last N) l (Fin.last N) (Fin.le_last l) le_rfl)
    (f₀ := V.sideHom D hW (Fin.last N) i j hij (Fin.le_last j))
    (g₀ := V.sideHom D hW (Fin.last N) j l hjl (Fin.le_last l))
    (t' := V.sideHom D hW (Fin.last N) j (Fin.last N) (Fin.le_last j) le_rfl)
    ⟨le_rfl, hij⟩ ⟨le_rfl, hjl⟩ ⟨le_rfl, Fin.le_last l⟩
    (V.lastStartIso D i (Fin.last N) (Fin.le_last i)) (V.lastStartIso D i j hij)
    (V.lastStartIso D j l hjl) (V.lastStartIso D l (Fin.last N) (Fin.le_last l))
    (V.lastStartIso D j (Fin.last N) (Fin.le_last j))
    (asIso (V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl)).symm
    (asIso (V.moveSide (hW := hW) D l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)).symm
  rw [cutMove, Iso.trans_hom, whiskerLeftIso_hom, key i j hij, key j l hjl]
  exact whiskerRight_assoc_of_eq (V.circleHom D hW (Fin.last N)) hY

end SquareValues

end CosliceTwo

end FusionFieldTheory
