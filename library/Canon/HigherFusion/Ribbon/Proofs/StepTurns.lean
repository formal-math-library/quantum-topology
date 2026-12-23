import Canon.HigherFusion.Ribbon.Proofs.TurnPathPushed
import Canon.HigherFusion.Ribbon.Proofs.TurnSquares
import Canon.HigherFusion.Ribbon.Proofs.TwistedTurns
import Canon.HigherFusion.Ribbon.Proofs.CellMoves
import Canon.HigherFusion.Ribbon.Proofs.SectionRibbon
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps
import Canon.Lemmas.HigherFusion.Ribbon.SectionPostcomp

/-!
# Twists on the two sides of a step

The square of the turn of a gap only depends on the framed pictures.  Where the calculus holds it is
therefore natural in steps between sections that turn by twists, also when these are the twists of
two categories mapped into the one of the steps.

## Main definitions

* `HigherFusion.subBox J g`: a cell on some of the intervals of another.
* `HigherFusion.stepBox n`, `HigherFusion.levelBox n t`: a step of `n` gaps and its two ends.
* `HigherFusion.levelDefect θ w`: the failure of a twist to be multiplicative on an end.

## Main results

* `HigherFusion.step_twist_sq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace Conjugate

/-- A square carried along an isomorphism of its sides. -/
theorem transfer_sq {C : Type*} [Category C] {x y z w : C} {a q : x ⟶ x} {β : x ⟶ y}
    {q' : y ⟶ y} {p : y = z} {q'' : z ⟶ z} {L : w ≅ z} {R : w ⟶ w} (h : a ≫ a = q)
    (hβ : q ≫ β = β ≫ q') (hp : Conjugate q' q'') (hL : Conjugate (R ≫ L.hom) (L.hom ≫ q'')) :
    a ≫ a ≫ β ≫ eqToHom p ≫ L.inv = (β ≫ eqToHom p ≫ L.inv) ≫ R := by
  subst p
  obtain rfl := Conjugate.eq hp
  have hR : R = L.hom ≫ q' ≫ L.inv := by
    rw [← Category.assoc, ← Conjugate.eq hL, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc a a, h, hR]
  simp [reassoc_of% hβ]

end Conjugate

/-- A morphism followed by the inverse of the end of its factorisation. -/
theorem comp_cancel_of_eq {C : Type*} [Category C] {a a' b c d : C} {f : a ⟶ d} {g : a ⟶ a'}
    {g' : a' ⟶ b} {L : b ≅ c} {q : c = d} (h : f = g ≫ g' ≫ L.hom ≫ eqToHom q) :
    f ≫ eqToHom q.symm ≫ L.inv = g ≫ g' := by
  subst q h
  simp

/-- A square at an equal morphism. -/
theorem sq_congr {C : Type*} [Category C] {x z : C} {a : x ⟶ x} {k k' : x ⟶ z} {R : z ⟶ z}
    (hk : k = k') (h : a ≫ a ≫ k = k ≫ R) : a ≫ a ≫ k' = k' ≫ R :=
  hk ▸ h

/-- A functor keeps squares. -/
theorem map_sq {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {x z : C} {a : x ⟶ x}
    {k : x ⟶ z} {R : z ⟶ z} (h : a ≫ a ≫ k = k ≫ R) :
    G.map a ≫ G.map a ≫ G.map k = G.map k ≫ G.map R := by
  rw [← G.map_comp, ← G.map_comp, ← G.map_comp, h]

/-- An equation at one end of an isomorphism at the other. -/
theorem conj_move {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {x : D} {y z : C}
    {a : x ⟶ x} {k : x ⟶ F.obj z} {w : y ≅ z} {R : y ⟶ y} {b : x ⟶ F.obj y} {R' : z ⟶ z}
    (hb : b = k ≫ F.map w.inv) (h : a ≫ a ≫ b = b ≫ F.map R) (hR : R' = w.inv ≫ R ≫ w.hom) :
    a ≫ a ≫ k = k ≫ F.map R' := by
  subst hb hR
  have h' := congrArg (· ≫ F.map w.hom) h
  simpa [← Functor.map_comp] using h'

/-- The square of a natural automorphism carried along an isomorphism that is natural for it. -/
theorem conj_natIso_sq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (θ : 𝟭 C ≅ 𝟭 C)
    {p p' : C} {z : D} (v : p ⟶ p') [IsIso v] (e : F.obj p ≅ z) {a : F.obj p' ⟶ F.obj p'}
    (ha : a = F.map (θ.hom.app p')) {R : z ⟶ z}
    (h : a ≫ a ≫ F.map (inv v) ≫ e.hom = (F.map (inv v) ≫ e.hom) ≫ R) :
    e.inv ≫ F.map (θ.hom.app p ≫ θ.hom.app p) ≫ e.hom = R := by
  subst ha
  have hn : inv v ≫ θ.hom.app p ≫ θ.hom.app p = θ.hom.app p' ≫ θ.hom.app p' ≫ inv v := by
    have h₁ : inv v ≫ θ.hom.app p = θ.hom.app p' ≫ inv v := θ.hom.naturality (inv v)
    rw [reassoc_of% h₁, h₁]
  rw [Iso.inv_comp_eq, ← cancel_epi (F.map (inv v))]
  have h' := congrArg F.map hn
  simp only [Functor.id_obj, Functor.map_comp, Category.assoc] at h h' ⊢
  exact (reassoc_of% h') e.hom |>.trans h

/-- A cell on some of the intervals of another. -/
abbrev subBox (J : BoxCell) {k : Fin 3 → ℕ} (g : ∀ i, Fin (k i + 1) →o Fin (J.cell.len i + 1))
    (hg : ∀ i, Function.Injective (g i)) : BoxCell :=
  intervalsCell (fun i => (J.cell.I i).reindex (g i)) fun i =>
    IsSeparatedFamily.reindex (fun _ _ h s => J.cell.separated i h s) (g i) (hg i)

/-- It lies in the cell. -/
def subBoxOperator (J : BoxCell) {k : Fin 3 → ℕ}
    (g : ∀ i, Fin (k i + 1) →o Fin (J.cell.len i + 1)) (hg : ∀ i, Function.Injective (g i)) :
    subBox J g hg ⟶ J :=
  ⟨(OrderHom.id, g), fun i j s => by
    have e : ExtSimplex.map (OrderHom.id : Fin (J.cell.dim + 1) →o _) s = s := ExtSimplex.map_id s
    exact ⟨(congrArg ((J.cell.I i).a (g i j)) e).le, (congrArg ((J.cell.I i).b (g i j)) e).ge⟩⟩

/-- The indices of an end of a step. -/
def levelIndices (n : ℕ) (t : Fin 2) :
    ∀ i : Fin 3, Fin ((![n, 1, 0] : Fin 3 → ℕ) i + 1) →o Fin ((![n, 1, 1] : Fin 3 → ℕ) i + 1) :=
  Fin.cons OrderHom.id (Fin.cons OrderHom.id (Fin.cons (OrderHom.const (Fin 1) t) finZeroElim))

/-- They are distinct. -/
theorem levelIndices_injective (n : ℕ) (t : Fin 2) (i : Fin 3) :
    Function.Injective (levelIndices n t i) := by
  fin_cases i
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · exact fun a b _ => Subsingleton.elim (α := Fin 1) a b

/-- A step of `n` gaps. -/
abbrev stepBox (n : ℕ) : BoxCell :=
  Cell.standard ![n, 1, 1]

/-- A step of one gap has one gap. -/
theorem hasOneGap_stepBox : HasOneGap (stepBox 1) := fun i _ => by
  fin_cases i <;> rfl

/-- An end of it. -/
abbrev levelBox (n : ℕ) (t : Fin 2) : BoxCell :=
  subBox (stepBox n) (levelIndices n t) (levelIndices_injective n t)

/-- The end inside the step. -/
abbrev stepLevelOperator (n : ℕ) (t : Fin 2) : levelBox n t ⟶ stepBox n :=
  subBoxOperator (stepBox n) (levelIndices n t) (levelIndices_injective n t)

variable {E E₀ E₁ : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  [SmallCategory E₀] [MonoidalCategory E₀] [BraidedCategory E₀]
  [SmallCategory E₁] [MonoidalCategory E₁] [BraidedCategory E₁]

/-- The object of a grid on an end over the interval between two indices. -/
abbrev levelValue (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {n : ℕ}
    (t : Fin 2) {i j : Fin (n + 1)} (h : i ≤ j) :
    (cellGroupoids E).obj (op (levelBox n t)) ⥤ E :=
  gridDiagram.value (k := BoxCell.toIndex.op.obj (op (levelBox n t))) (0 : Fin 1) h
    (Fin.zero_le (1 : Fin 2))

/-- The morphism of a step over the interval between two indices. -/
abbrev stepHom {n : ℕ} (z : (cellGroupoids E).obj (op (stepBox n))) {i j : Fin (n + 1)}
    (h : i ≤ j) :
    (levelValue E 0 h).obj (((cellGroupoids E).map (stepLevelOperator n 0).op).toFunctor.obj z) ⟶
      (levelValue E 1 h).obj (((cellGroupoids E).map (stepLevelOperator n 1).op).toFunctor.obj z) :=
  gridDiagram.step z (0 : Fin 1) h (Fin.zero_le (1 : Fin 2))

/-- The failure of a twist to be multiplicative on an end of two gaps. -/
def levelDefect (θ : 𝟭 E ≅ 𝟭 E) {t : Fin 2} (w : (cellGroupoids E).obj (op (levelBox 2 t))) :
    (levelValue E t (Fin.zero_le (2 : Fin 3))).obj w ⟶
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj w :=
  let μ := ((Grid.row (Fin.zero_le (1 : Fin 2))).obj (w.of.obj (0 : Fin 1))).mul
    (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  θ.inv.app _ ≫ μ.inv ≫ (θ.hom.app _ ⊗ₘ θ.hom.app _) ≫ μ.hom

/-- A morphism of steps commutes with the morphisms of the steps. -/
theorem stepHom_natural {n : ℕ} {x y : (cellGroupoids E).obj (op (stepBox n))} (f : x ⟶ y)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    (levelValue E 0 h).map (((cellGroupoids E).map (stepLevelOperator n 0).op).toFunctor.map f) ≫
        stepHom y h =
      stepHom x h ≫
        (levelValue E 1 h).map
          (((cellGroupoids E).map (stepLevelOperator n 1).op).toFunctor.map f) :=
  (gridDiagram.step_naturality (k := BoxCell.toIndex.op.obj (op (stepBox n))) f (0 : Fin 1) h
    (Fin.zero_le (1 : Fin 2))).symm

/-- The value at the restriction of a picture to a point is an equivalence as the value at it. -/
theorem isEquivalence_eval_vertexOf {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}}
    {P : BoxCellᵒᵖ ⥤ Type} {e : BoxCell} (h : P.obj (op e)) (k : Fin (e.cell.dim + 1))
    [(PseudoSection.eval (P := P) (K := indexed M) h).IsEquivalence] :
    (PseudoSection.eval (P := P) (K := indexed M) (vertexOf h k)).IsEquivalence := by
  let r := (restrictOperator e.cell (OrderHom.const (Fin 1) k)).op
  have hr : ((indexed M).map r).toFunctor.IsEquivalence := by
    have hid : ∀ {C : Cat.{0, 0}} (F : C ⟶ C), F = 𝟙 C → F.toFunctor.IsEquivalence := by
      rintro C _ rfl
      exact inferInstanceAs (𝟭 C).IsEquivalence
    exact hid _ (M.map_id _)
  exact Functor.isEquivalence_of_iso (F := PseudoSection.eval h ⋙ ((indexed M).map r).toFunctor)
    (NatIso.ofComponents (fun φ => φ.iso r h) fun f => (f.naturality r h).symm)

section Transfer

open PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} {X Y : FramedPictureCell}
  {e e' : BoxCell}

/-- **The square of a turn carried to a framed section on a larger cell.** -/
theorem pictureTurning_sq_transfer
    {σ : PseudoSection (pictureSet (FramedPictureCell.incl.obj Y)) (indexed M)}
    {S : PseudoSection (framedSet X) (indexed M)} (g : Y ⟶ X) (u : e' ⟶ e) (he : HasOneGap e)
    (he' : HasOneGap e') (k : Fin (e'.cell.dim + 1))
    (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j)
    (x : (framedSet Y).obj (op (e'.param (OrderHom.const (Fin 1) k))))
    (y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k)))))
    (hxy : (framedMap g).app _ x = (framedSet X).map (restrictMap u
      (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k) OrderHom.id rfl).op y)
    (β : (framedShift Y).obj σ ⟶ (PseudoSection.precomp (framedMap g)).obj S) :
    let a := ((pictureTurning _).path σ he' k ((framedInclusion Y).app _ x)).hom
    a ≫ a ≫ β.app (d := op (e'.param (OrderHom.const (Fin 1) k))) x ≫
      eqToHom (S.paramVal_congr hxy) ≫
        (S.liftTo u (OrderHom.const (Fin 1) k) y).inv =
      (β.app (d := op (e'.param (OrderHom.const (Fin 1) k))) x ≫ eqToHom (S.paramVal_congr hxy) ≫
        (S.liftTo u (OrderHom.const (Fin 1) k) y).inv) ≫
          ((indexed M).map u.op).toFunctor.map (S.framedTurnSquare he (u.1.1 k) y) := by
  have hQ : ∀ {z z' : (framedSet X).obj (op (e'.param (OrderHom.const (Fin 1) k)))}, z = z' →
      Conjugate (S.framedTurnSquare he' k z) (S.framedTurnSquare he' k z') := by
    rintro z _ rfl
    exact Conjugate.refl _
  exact Conjugate.transfer_sq (σ.pictureTurning_sq he' k x) (framedTurnSquare_naturality β he' k x)
    ((framedTurnSquare_precomp g he' k x).trans (hQ hxy))
    (framedTurnSquare_map u he he' k hidx y)

end Transfer

/-- The first picture into a cell. -/
abbrev cellPicture (L : BoxCell) :
    (framedSet (BoxCell.toFramed.obj L)).obj
      (op (L.param (OrderHom.const (Fin 1) (0 : Fin (L.cell.dim + 1))))) :=
  vertexOf (ULift.up (𝟙 (op (BoxCell.toFramed.obj L)))) 0

/-- The pictures into the step of one gap at its points. -/
abbrev stepPicture (k : Fin ((stepBox 1).cell.dim + 1)) :
    (framedSet (BoxCell.toFramed.obj (stepBox 1))).obj
      (op ((stepBox 1).param (OrderHom.const (Fin 1) k))) :=
  vertexOf (P := framedSet (BoxCell.toFramed.obj (stepBox 1)))
    (ULift.up (𝟙 (op (BoxCell.toFramed.obj (stepBox 1))))) k

/-- An operator carries the picture of its source to the restriction of that of its target. -/
theorem framedMap_cellPicture {L J : BoxCell} (u : L ⟶ J) :
    (framedMap (BoxCell.toFramed.map u)).app _ (cellPicture L) =
      (framedSet (BoxCell.toFramed.obj J)).map (restrictMap u
        (OrderHom.const (Fin 1) (u.1.1 (0 : Fin (L.cell.dim + 1))))
        (OrderHom.const (Fin 1) (0 : Fin (L.cell.dim + 1))) OrderHom.id rfl).op
          (vertexOf (ULift.up (𝟙 (op (BoxCell.toFramed.obj J)))) (u.1.1 0)) := by
  refine (map_natTrans_app (framedMap (BoxCell.toFramed.map u)) _ _).symm.trans ?_
  refine Eq.trans ?_ (PseudoSection.vertexOf_map (P := framedSet (BoxCell.toFramed.obj J)) u
    (ULift.up (𝟙 (op (BoxCell.toFramed.obj J)))) 0).symm
  refine congrArg (fun q => vertexOf (P := framedSet (BoxCell.toFramed.obj J)) q 0) ?_
  exact ULift.ext _ _
    ((Category.comp_id (BoxCell.toFramed.map u).op).trans (Category.id_comp _).symm)

/-- A map of categories commutes with the object of a grid on an end. -/
theorem levelValue_map (F : E₀ ⥤ E) [F.Braided] {n : ℕ} (t : Fin 2) {i j : Fin (n + 1)}
    (h : i ≤ j) {a b : (cellGroupoids E₀).obj (op (levelBox n t))} (f : a ⟶ b) :
    (levelValue E t h).map (((gridDiagramMap F).app _).toFunctor.map f) =
      F.map ((levelValue E₀ t h).map f) :=
  rfl

/-- The turn of the gap of an end pushed along a map of categories is the image of the twist. -/
theorem levelValue_path_twist (F : E₀ ⥤ E) [F.Braided] {θ : 𝟭 E₀ ≅ 𝟭 E₀} {X : PictureCell}
    {φ : PseudoSection (pictureSet X) (cellGroupoids E₀)} (hφ : IsTwisted θ φ) (t : Fin 2)
    (x : (pictureSet X).obj (op ((levelBox 1 t).param (OrderHom.const (Fin 1) (0 : Fin 1))))) :
    (levelValue E t (Fin.zero_le (1 : Fin 2))).map ((pictureTurning X).path
        ((PseudoSection.postcomp (Functor.whiskerLeft BoxCell.toIndex.op (gridDiagramMap F))).obj φ)
        (e := levelBox 1 t) hasOneGap_intervalsCell (0 : Fin 1) x).hom =
      F.map (θ.hom.app ((levelValue E₀ t (Fin.zero_le (1 : Fin 2))).obj
        (PseudoSection.paramVal (M := gridDiagram E₀) φ (OrderHom.const (Fin 1) (0 : Fin 1))
          x))) := by
  let L := levelBox 1 t
  let η := gridDiagramMap F
  have hL : HasOneGap L := hasOneGap_intervalsCell
  have h₁ := (GapTurning.path_postcomp (pictureTurning X) η φ hL (0 : Fin 1) x).map
    (levelValue E t (Fin.zero_le (1 : Fin 2)))
  have h₂ : (levelValue E₀ t (Fin.zero_le (1 : Fin 2))).map
      ((pictureTurning X).path (M := gridDiagram E₀) φ hL (0 : Fin 1) x).hom =
      θ.hom.app _ := hφ.turnsAt (0 : Fin 1) x
  exact (Conjugate.eq h₁).trans ((levelValue_map F t _ _).trans (congrArg F.map h₂))

/-- The square of an automorphism of the image of an end that is the image of the twist, seen at
an isomorphic end. -/
theorem levelValue_conj_sq (F : E₀ ⥤ E) [F.Braided] (θ : 𝟭 E₀ ≅ 𝟭 E₀) {t : Fin 2}
    {a b : (cellGroupoids E₀).obj (op (levelBox 1 t))}
    {c : (cellGroupoids E).obj (op (levelBox 1 t))} (v : a ≅ b)
    (e : ((gridDiagramMap F).app _).toFunctor.obj a ≅ c)
    {f : ((gridDiagramMap F).app _).toFunctor.obj b ⟶ ((gridDiagramMap F).app _).toFunctor.obj b}
    {R : c ⟶ c} {i j : Fin 2} (h : i ≤ j)
    (hf : (levelValue E t h).map f = F.map (θ.hom.app ((levelValue E₀ t h).obj b)))
    (hR : f ≫ f ≫ ((gridDiagramMap F).app _).toFunctor.map v.inv ≫ e.hom =
      (((gridDiagramMap F).app _).toFunctor.map v.inv ≫ e.hom) ≫ R) :
    (levelValue E t h).map e.inv ≫
        F.map (θ.hom.app ((levelValue E₀ t h).obj a) ≫ θ.hom.app ((levelValue E₀ t h).obj a)) ≫
          (levelValue E t h).map e.hom =
      (levelValue E t h).map R := by
  have hv : (levelValue E₀ t h).map v.inv = inv ((levelValue E₀ t h).map v.hom) :=
    (IsIso.inv_eq_of_hom_inv_id (by rw [← Functor.map_comp, Iso.hom_inv_id]; simp)).symm
  refine conj_natIso_sq F θ ((levelValue E₀ t h).map v.hom) ((levelValue E t h).mapIso e) hf ?_
  have hi := ((levelValue E t h).map_comp (((gridDiagramMap F).app _).toFunctor.map v.inv)
    e.hom).trans (congrArg (· ≫ (levelValue E t h).map e.hom)
      ((levelValue_map F t h v.inv).trans (congrArg F.map hv)))
  exact sq_congr hi (map_sq (levelValue E t h) hR)

/-- The same for an end at which a section turns by a twist. -/
theorem levelValue_conj_twist (F : E₀ ⥤ E) [F.Braided] {θ : 𝟭 E₀ ≅ 𝟭 E₀} {X : PictureCell}
    {φ : PseudoSection (pictureSet X) (cellGroupoids E₀)} (hφ : IsTwisted θ φ) {t : Fin 2}
    {x : (pictureSet X).obj (op ((levelBox 1 t).param (OrderHom.const (Fin 1) (0 : Fin 1))))}
    {a : (cellGroupoids E₀).obj (op (levelBox 1 t))}
    {c : (cellGroupoids E).obj (op (levelBox 1 t))}
    (v : a ≅ PseudoSection.paramVal (M := gridDiagram E₀) φ (OrderHom.const (Fin 1) (0 : Fin 1)) x)
    (e : ((gridDiagramMap F).app _).toFunctor.obj a ≅ c) {R : c ⟶ c}
    (hR :
      let f := ((pictureTurning X).path
        ((PseudoSection.postcomp (Functor.whiskerLeft BoxCell.toIndex.op (gridDiagramMap F))).obj φ)
        (e := levelBox 1 t) hasOneGap_intervalsCell (0 : Fin 1) x).hom
      f ≫ f ≫ ((gridDiagramMap F).app _).toFunctor.map v.inv ≫ e.hom =
        (((gridDiagramMap F).app _).toFunctor.map v.inv ≫ e.hom) ≫ R) :
    let h : (0 : Fin 2) ≤ 1 := Fin.zero_le _
    (levelValue E t h).map e.inv ≫
        F.map (θ.hom.app ((levelValue E₀ t h).obj a) ≫ θ.hom.app ((levelValue E₀ t h).obj a)) ≫
          (levelValue E t h).map e.hom =
      (levelValue E t h).map R :=
  levelValue_conj_sq F θ v e _ (levelValue_path_twist F hφ t x) hR

variable (hc : ∀ J : BoxCell, HasCalculusAt (gridDelooping E) J)
  {F₀ : E₀ ⥤ E} [F₀.Braided] {F₁ : E₁ ⥤ E} [F₁.Braided] {θ₀ : 𝟭 E₀ ≅ 𝟭 E₀} {θ₁ : 𝟭 E₁ ≅ 𝟭 E₁}
include hc

/-- Twisted sections restricted to framed pictures fit a framed section on a step: their square
is that of the framed one. -/
theorem levelValue_conj_twist_sq {z : (cellGroupoids E).obj (op (stepBox 1))}
    {S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 1))) (indexed (gridDiagram E))}
    {k : Fin ((stepBox 1).cell.dim + 1)}
    (w : S.paramVal (OrderHom.const (Fin 1) k) (stepPicture k) ≅ z) {R : z ⟶ z}
    (hR : R = w.inv ≫ S.framedTurnSquare hasOneGap_stepBox k (stepPicture k) ≫ w.hom) (t : Fin 2)
    {θ : 𝟭 E₀ ≅ 𝟭 E₀} (ψ : TwistedSection θ (BoxCell.toPicture.obj (levelBox 1 t)))
    (e : ((gridDiagramMap F₀).app _).toFunctor.obj ((TwistedSection.value θ (𝟙 _)).obj ψ) ≅
      ((cellGroupoids E).map (stepLevelOperator 1 t).op).toFunctor.obj z) :
    let h : (0 : Fin 2) ≤ 1 := Fin.zero_le _
    let p := (levelValue E₀ t h).obj ((TwistedSection.value θ (𝟙 _)).obj ψ)
    (levelValue E t h).map e.inv ≫ F₀.map (θ.hom.app p ≫ θ.hom.app p) ≫
        (levelValue E t h).map e.hom =
      (levelValue E t h).map (((cellGroupoids E).map (stepLevelOperator 1 t).op).toFunctor.map R) :=
        by
  intro h p
  obtain rfl : k = (stepLevelOperator 1 t).1.1 (0 : Fin ((levelBox 1 t).cell.dim + 1)) :=
    Subsingleton.elim (α := Fin 1) _ _
  let L := levelBox 1 t
  let X := BoxCell.toFramed.obj L
  have hL : HasOneGap L := hasOneGap_intervalsCell
  let η := gridDiagramMap F₀
  let σ : PseudoSection (pictureSet (BoxCell.toPicture.obj L)) (indexed (gridDiagram E)) :=
    (PseudoSection.postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj ψ.obj
  let q : (framedSet X).obj (op L) := ULift.up (𝟙 (op X))
  let x := cellPicture L
  have hx : vertexOf ((framedInclusion X).app _ q) (0 : Fin 1) = (framedInclusion X).app _ x :=
    map_natTrans_app (framedInclusion X) _ q
  let v : (ψ.obj).val (M := gridDiagram E₀) ((framedInclusion X).app _ q) ≅
      PseudoSection.paramVal (M := gridDiagram E₀) ψ.obj (OrderHom.const (Fin 1) (0 : Fin 1))
        ((framedInclusion X).app _ x) :=
    PseudoSection.vertexLift (M := gridDiagram E₀) ψ.obj ((framedInclusion X).app _ q) 0 ≪≫
      eqToIso (PseudoSection.paramVal_congr (M := gridDiagram E₀) ψ.obj hx)
  let e' := (η.app _).toFunctor.mapIso v.symm ≪≫ e
  have := isEquivalence_eval_of_hasCalculusAt (hc L)
  have := isEquivalence_eval_vertexOf (M := gridDiagram E) (P := framedSet X) q 0
  let g := BoxCell.toFramed.map (stepLevelOperator 1 t)
  have hxy := framedMap_cellPicture (stepLevelOperator 1 t)
  obtain ⟨β, hβ⟩ := (PseudoSection.eval (K := indexed (gridDiagram E)) x).map_surjective
    (X := (framedShift X).obj σ) (Y := (PseudoSection.precomp (framedMap g)).obj S)
    (e'.hom ≫ ((cellGroupoids E).map (stepLevelOperator 1 t).op).toFunctor.map w.inv ≫
      (S.liftTo (stepLevelOperator 1 t) (OrderHom.const (Fin 1)
        (0 : Fin ((levelBox 1 t).cell.dim + 1)))
        (stepPicture _)).hom ≫
        eqToHom (S.paramVal_congr hxy).symm)
  have hr := comp_cancel_of_eq hβ
  have key := pictureTurning_sq_transfer g (stepLevelOperator 1 t) hasOneGap_stepBox hL
    (0 : Fin ((levelBox 1 t).cell.dim + 1))
    (fun i hi j => by fin_cases i <;> first | rfl | exact absurd rfl hi) x _ hxy β
  have key' := conj_move hr key hR
  exact levelValue_conj_twist F₀ ψ.property v e key'

/-- **The squares of twists are natural in steps.**  The ends of a step are the images of
sections that turn by twists. -/
theorem step_twist_sq (z : (cellGroupoids E).obj (op (stepBox 1)))
    (ψ₀ : TwistedSection θ₀ (BoxCell.toPicture.obj (levelBox 1 0)))
    (ψ₁ : TwistedSection θ₁ (BoxCell.toPicture.obj (levelBox 1 1)))
    (e₀ : ((gridDiagramMap F₀).app _).toFunctor.obj ((TwistedSection.value θ₀ (𝟙 _)).obj ψ₀) ≅
      ((cellGroupoids E).map (stepLevelOperator 1 0).op).toFunctor.obj z)
    (e₁ : ((gridDiagramMap F₁).app _).toFunctor.obj ((TwistedSection.value θ₁ (𝟙 _)).obj ψ₁) ≅
      ((cellGroupoids E).map (stepLevelOperator 1 1).op).toFunctor.obj z) :
    let h : (0 : Fin 2) ≤ 1 := Fin.zero_le _
    let p₀ := (levelValue E₀ 0 h).obj ((TwistedSection.value θ₀ (𝟙 _)).obj ψ₀)
    let p₁ := (levelValue E₁ 1 h).obj ((TwistedSection.value θ₁ (𝟙 _)).obj ψ₁)
    ((levelValue E 0 h).map e₀.inv ≫ F₀.map (θ₀.hom.app p₀ ≫ θ₀.hom.app p₀) ≫
        (levelValue E 0 h).map e₀.hom) ≫ stepHom z h =
      stepHom z h ≫ (levelValue E 1 h).map e₁.inv ≫ F₁.map (θ₁.hom.app p₁ ≫ θ₁.hom.app p₁) ≫
        (levelValue E 1 h).map e₁.hom := by
  intro h p₀ p₁
  let J := stepBox 1
  let q : (framedSet (BoxCell.toFramed.obj J)).obj (op J) := ULift.up (𝟙 _)
  have := isEquivalence_eval_of_hasCalculusAt (hc J)
  have hJ : (PseudoSection.eval (K := indexed (gridDiagram E)) (stepPicture 0)).IsEquivalence :=
    isEquivalence_eval_vertexOf (M := gridDiagram E) q 0
  have := hJ.essSurj
  obtain ⟨S, ⟨w⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := PseudoSection.eval (K := indexed (gridDiagram E))
      (stepPicture 0)) z
  obtain ⟨R, hR⟩ : ∃ R : z ⟶ z,
      R = w.inv ≫ S.framedTurnSquare hasOneGap_stepBox 0 (stepPicture 0) ≫ w.hom := ⟨_, rfl⟩
  have h₀ := levelValue_conj_twist_sq hc (S := S) w hR 0 ψ₀ e₀
  have h₁ := levelValue_conj_twist_sq hc (S := S) w hR 1 ψ₁ e₁
  refine (congrArg (· ≫ stepHom z h) h₀).trans (Eq.trans ?_ (congrArg (stepHom z h ≫ ·) h₁.symm))
  exact stepHom_natural R h

end HigherFusion

end
