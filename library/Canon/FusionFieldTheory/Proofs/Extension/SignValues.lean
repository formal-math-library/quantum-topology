/-
The values on a row cut at the middle of a sign, read at common boundaries.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting
import Canon.FusionFieldTheory.Proofs.Extension.RowValue
import Canon.FusionFieldTheory.Proofs.Extension.SignExchange

/-!
# The values of one sign

A row of the outer square of a sign is cut in two: a row which is the fold of a row of a pair and
a row beside a strand. When cells read the boundaries at the two ends of the first part as one
boundary of the pair, the value on the whole row, read at that boundary and at any boundary of
the last end, is the pasting of the fold of the value on the pair and of the value of the elbow,
after the comparison with the composite. So values on rows over curves give the values, and the
pasting equations, which the saddle relation asks for.

## Main results

* `FusionFieldTheory.Extension.edgeOf_row_of_faces`: the sides of a row of two folds.
* `FusionFieldTheory.Extension.foldValue_conj`: folds of values read at other boundaries.
* `FusionFieldTheory.Extension.conj_eq_pasting_foldValue`: **the values of one sign.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe w v t u

/-- A pasting read at isomorphic boundaries of the first and at any boundary of the last end. -/
theorem conj_pasting {B : Type t} [Bicategory.{w, v} B] {e T o : B} {F₀ F₁ P P' : e ⟶ T}
    {G G' : e ⟶ o} {l f : T ⟶ _} {g : T ⟶ o} (c : l ⟶ f ≫ g) (p₀ : P ⟶ F₀) (p₁ : F₁ ≅ P')
    (V : F₀ ≫ f ⟶ F₁) (A : F₁ ≫ g ⟶ G) (d : G ⟶ G') {Vl : F₀ ≫ l ⟶ G}
    (h : Vl = F₀ ◁ c ≫ (α_ F₀ f g).inv ≫ V ▷ g ≫ A) :
    p₀ ▷ l ≫ Vl ≫ d = P ◁ c ≫ (α_ P f g).inv ≫ (p₀ ▷ f ≫ V ≫ p₁.hom) ▷ g ≫
      p₁.inv ▷ g ≫ A ≫ d := by
  subst h
  simp only [Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc,
    Bicategory.associator_inv_naturality_left_assoc, ← Bicategory.comp_whiskerRight_assoc,
    ← Bicategory.comp_whiskerRight_assoc]
  simp

/-- Regrouping along a square. -/
private theorem regroup {K : Type*} [Category K] {A B C D B' E G H : K} {r : A ⟶ B} {x : B ⟶ B'}
    {n : B ⟶ C} {m : C ⟶ D} {n' : B' ⟶ D} {v : D ⟶ E} {a : E ⟶ G} {q : G ⟶ H}
    (h : x ≫ n' = n ≫ m) : r ≫ (n ≫ m ≫ v ≫ a) ≫ q = (r ≫ x) ≫ (n' ≫ v) ≫ a ≫ q := by
  simp [reassoc_of% h]

section Fold

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) (wP : TensorObj hC P z T)
  {F F₀ F₁ : ue.pair ⟶ wP.pair} {FT : e ⟶ T}
  (ρ : (labelHom hC gammaFold ue.fold_eq wP.fold_eq).obj F ≅ FT) {θ : wP.pair ⟶ wP.pair}

/-- The fold of a value over two labels read at one boundary of the pair is the fold of the value
read at the images of the cells. -/
theorem foldValue_conj (a₀ : F ⟶ F₀) (V : F₀ ≫ θ ⟶ F₁) (a₁ : F₁ ⟶ F) :
    foldValue ue wP F ρ (a₀ ▷ θ ≫ V ≫ a₁) =
      (ρ.inv ≫ (labelHom hC gammaFold ue.fold_eq wP.fold_eq).map a₀) ▷
          (labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ ≫
        ((labelHomCompNat hC gammaFold ue.fold_eq wP.fold_eq wP.fold_eq).inv.app (F₀, θ) ≫
          (labelHom hC gammaFold ue.fold_eq wP.fold_eq).map V) ≫
        (labelHom hC gammaFold ue.fold_eq wP.fold_eq).map a₁ ≫ ρ.hom := by
  let Φ := labelHom hC gammaFold ue.fold_eq wP.fold_eq
  let N := (labelHomCompNat hC gammaFold ue.fold_eq wP.fold_eq wP.fold_eq).inv
  let θ' := (labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ
  have nat := N.naturality (Prod.mkHom a₀ (𝟙 θ) : (F, θ) ⟶ (F₀, θ))
  simp [Bicategory.compFunctor] at nat
  have nat' : Φ.map a₀ ▷ θ' ≫ N.app (F₀, θ) = N.app (F, θ) ≫ Φ.map (a₀ ▷ θ) :=
    ((congrArg (· ≫ N.app (F₀, θ)) (Category.comp_id (Φ.map a₀ ▷ θ')).symm).trans nat).trans
      (congrArg (fun k ↦ N.app (F, θ) ≫ Φ.map k) (Category.comp_id (a₀ ▷ θ)))
  have hmap : Φ.map (a₀ ▷ θ ≫ V ≫ a₁) = Φ.map (a₀ ▷ θ) ≫ Φ.map V ≫ Φ.map a₁ :=
    (Φ.map_comp _ _).trans (congrArg (_ ≫ ·) (Φ.map_comp _ _))
  refine (congrArg (fun k ↦ ρ.inv ▷ θ' ≫ (N.app (F, θ) ≫ k) ≫ ρ.hom) hmap).trans ?_
  exact (regroup nat').trans
    (congrArg (· ≫ _) (Bicategory.comp_whiskerRight ρ.inv (Φ.map a₀) θ').symm)

end Fold

section Row

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e P z T o : LabelBicat hM oneLabel}

/-- The sides of a row of a square of triangles whose short faces are images of squares of pairs:
they are the images of the rows of the latter. -/
theorem edgeOf_row_of_faces {S : ((pinned (labelCells M 1) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {K₀ K₁ : ((pinned (labelCells M 2) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (h₀' : squareImage (SimplexCategory.δ (2 : Fin 3)) S = labelImage gammaFold K₀)
    (h₁' : squareImage (SimplexCategory.δ (0 : Fin 3)) S = labelImage gammaFold K₁)
    {x y x' y' : LabelBicat hM twoLabel} (hx : (labelMap hM gammaFold).obj x = T)
    (hy : (labelMap hM gammaFold).obj y = T) (hx' : (labelMap hM gammaFold).obj x' = T)
    (hy' : (labelMap hM gammaFold).obj y' = o) {θ θ' : x ⟶ y} {k k' : x' ⟶ y'}
    (hθ : edgeSource _ K₀ = θ.edge) (hθ' : edgeTarget _ K₀ = θ'.edge)
    (hk : edgeSource _ K₁ = k.edge) (hk' : edgeTarget _ K₁ = k'.edge) :
    (edgeOf _ (edgeSource _ S) 0 1 = ((labelHom hM gammaFold hx hy).obj θ).edge ∧
      edgeOf _ (edgeSource _ S) 1 2 = ((labelHom hM gammaFold hx' hy').obj k).edge) ∧
    edgeOf _ (edgeTarget _ S) 0 1 = ((labelHom hM gammaFold hx hy).obj θ').edge ∧
      edgeOf _ (edgeTarget _ S) 1 2 = ((labelHom hM gammaFold hx' hy').obj k').edge := by
  obtain ⟨⟨f₀, g₀, -⟩, f₁, g₁, -⟩ := edgeOf_of_rows S
  refine ⟨⟨f₀.trans ?_, g₀.trans ?_⟩, f₁.trans ?_, g₁.trans ?_⟩
  · exact (congrArg (edgeSource _) h₀').trans ((edgeSource_map _ K₀).trans
      ((congrArg _ hθ).trans (edge_labelHom _ _ hx hy θ).symm))
  · exact (congrArg (edgeSource _) h₁').trans ((edgeSource_map _ K₁).trans
      ((congrArg _ hk).trans (edge_labelHom _ _ hx' hy' k).symm))
  · exact (congrArg (edgeTarget _) h₀').trans ((edgeTarget_map _ K₀).trans
      ((congrArg _ hθ').trans (edge_labelHom _ _ hx hy θ').symm))
  · exact (congrArg (edgeTarget _) h₁').trans ((edgeTarget_map _ K₁).trans
      ((congrArg _ hk').trans (edge_labelHom _ _ hx' hy' k').symm))

variable (ue : TensorObj hM e e e) (wP : TensorObj hM P z T)
  {u₂ : levelPoint (pinned (labelCells M 2)) 0}

/-- **The values of one sign.** A row over a curve cut at three times has as first part the fold
of a row of a pair. With cells `a₀` from the boundary `F` of the pair to that at the first cut
and `a₁` back from that at the middle one, the value on the row read at `FT` and `fo` is the
pasting of the fold of the value on the pair, read at `F`, and of the value on the second part,
read at `FT` and `fo`. -/
theorem conj_eq_pasting_foldValue (hW : IsStrictBoundary φ W 1 h₀)
    (hu : imageAt (pinnedι _) (labelPin gammaFold u₂) = headValue h₀ 0)
    {κ : (F.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌} {Q : levelPoint (pinned (labelCells M 1)) 2}
    (hQ : mapPoint (pinnedι _) Q = (curveCells φ 1 2 0).app (op ⦋0⦌) κ)
    {κ₂ : (F.obj (lineIndex 2 ⦋1⦌)) _⦋0⦌}
    (hκ : labelCut gammaFold κ₂ = cutsAt (SimplexCategory.δ (2 : Fin 3)) κ)
    {θ : wP.pair ⟶ wP.pair} {g l : T ⟶ o}
    (hf : edgeOf _ Q 0 1 = ((labelHom hM gammaFold wP.fold_eq wP.fold_eq).obj θ).edge)
    (hg : edgeOf _ Q 1 2 = g.edge) (hl : edgeOf _ Q 0 2 = l.edge)
    {F₀ F₁ : ue.pair ⟶ wP.pair} {G : e ⟶ o} {Vθ : F₀ ≫ θ ⟶ F₁}
    (hVθ : IsRowValue W u₂ κ₂ Vθ)
    {Vg : (labelHom hM gammaFold ue.fold_eq wP.fold_eq).obj F₁ ≫ g ⟶ G}
    (hVg : IsRowValue W (labelPin gammaFold u₂) (cutsAt (SimplexCategory.δ (0 : Fin 3)) κ) Vg)
    {Vl : (labelHom hM gammaFold ue.fold_eq wP.fold_eq).obj F₀ ≫ l ⟶ G}
    (hVl : IsRowValue W (labelPin gammaFold u₂) (cutsAt (SimplexCategory.δ (1 : Fin 3)) κ) Vl)
    {Fp : ue.pair ⟶ wP.pair} {FT : e ⟶ T}
    (ρ : (labelHom hM gammaFold ue.fold_eq wP.fold_eq).obj Fp ≅ FT) {fo : e ⟶ o}
    (a₀ : Fp ⟶ F₀) (a₁ : F₁ ≅ Fp) (d : G ⟶ fo) :
    (ρ.inv ≫ (labelHom hM gammaFold ue.fold_eq wP.fold_eq).map a₀) ▷ l ≫ Vl ≫ d =
      FT ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ _ _ _).inv ≫
        foldValue ue wP Fp ρ (a₀ ▷ θ ≫ Vθ ≫ a₁.hom) ▷ g ≫
          ((labelHom hM gammaFold ue.fold_eq wP.fold_eq).mapIso a₁ ≪≫ ρ).inv ▷ g ≫ Vg ≫ d := by
  have hVf := hVθ.map_label gammaFold ue.fold_eq wP.fold_eq wP.fold_eq
  rw [hκ] at hVf
  rw [foldValue_conj ue wP ρ a₀ Vθ a₁.hom]
  exact conj_pasting _ _ ((labelHom hM gammaFold ue.fold_eq wP.fold_eq).mapIso a₁ ≪≫ ρ) _ _ d
    (IsRowValue.comp hW hu hQ hf hg hl hVf hVg hVl)

end Row

end FusionFieldTheory.Extension
