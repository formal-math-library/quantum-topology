/-
The values across a pinned square of members whose sides stand still.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle
import Canon.FusionFieldTheory.Proofs.Extension.RowRestrict
import Canon.FusionFieldTheory.Proofs.Extension.SquareValues

/-!
# Squares with still sides

Let shifted cells on curves come from ones on the curves read along a map, and let a pinned square
of members have constant pins on its columns, read curves standing still at one time on its lower
row and along its columns. Then the transports along its columns are identities and the value on
its lower row is the comparison with the identity, so two different arrows pass across it exactly
when they pass from the idle value to the value on its upper row across the square.

## Main results

* `FusionFieldTheory.Extension.RowMembers.IsTransport.eq_refl_of_still`: still columns.
* `FusionFieldTheory.Extension.RowMembers.hasSquareTwoCells_iff_idle`: **still squares.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex lineIndex lineMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- A constant map at an edge. -/
theorem const_app_one_apply {X Y : SSet.{0}} (y : Y _⦋0⦌) (x : X _⦋1⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋1⦌) x = Y.σ 0 y :=
  congrArg (fun α ↦ Y.map α y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

variable {F F' : Local.Diagram 1} {M : Local.Diagram 2}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M} {q : F ⟶ F'} {m a b n : ℕ}

/-- A degeneracy of a pinned box is the pinned box at the degeneracy. -/
theorem IsPinnedBox.σ {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌}
    (h : IsPinnedBox W K κ x) (e : Fin (n + 1)) :
    IsPinnedBox W (((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌).σ e K)
      ((F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))).σ e κ)
      (fun i ↦ ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ e (x i)) where
  image := (SSet.σ_naturality_apply _ e K).trans ((congrArg _ h.image).trans
    (SSet.σ_naturality_apply (boxValue W m a b) e κ).symm)
  column i := (SSet.σ_naturality_apply _ e K).trans ((congrArg _ (h.column i)).trans
    (SSet.σ_naturality_apply _ e (x i)).symm)

variable (hW₀ : Functor.whiskerLeft joinIndex q ≫ W₀ = W)
  {u x : levelPoint (pinned (labelCells M m)) 0}

namespace RowMembers

variable {φ : forgetLast ⋙ F ⟶ M} (D : RowMembers φ m)
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  (hW : IsStrictBoundary φ W m h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)) {hF : Canon.IsInjectivelyFibrant M}
  {e a' : LabelBicat hM m} {T : SSet.{0}}

include hW₀ in
/-- **Still columns.** The transport along a pinned column is the identity when it is joined to a
degenerate one through columns whose pins and curves at both ends stand still. -/
theorem IsTransport.eq_refl_of_still (col : T ⟶ D.Pins 0 1)
    {κ₀ : (F'.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
    (hκ : ∀ j, (col ≫ D.colEnd j ≫ D.curve 0) ≫ q.app _ = SSet.const κ₀)
    (hx : ∀ j, col ≫ D.colEnd j ≫ pullback.fst _ _ = SSet.const x)
    {t t₀ : T _⦋0⦌} (ht : SSet.π₀.mk t₀ = SSet.π₀.mk t) {x₀ : (D.Pins 0 0) _⦋0⦌}
    (ht₀ : col.app (op ⦋0⦌) t₀ =
      (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌) x₀)
    {P : e ⟶ a'} {ω : P ≅ P}
    (h : D.IsTransport hW hu hM hF (col.app (op ⦋0⦌) t) ω) : ω = Iso.refl P := by
  subst hW₀
  have hκ' : ∀ j {n : ℕ} (s : T _⦋n⦌), (q.app _).app (op ⦋n⦌) ((D.colEnd j ≫ D.curve 0).app
      (op ⦋n⦌) (col.app (op ⦋n⦌) s)) = (SSet.const κ₀ : T ⟶ _).app (op ⦋n⦌) s := fun j _ s ↦
    congrArg (fun k ↦ k.app (op ⦋_⦌) s) (hκ j)
  have hx' : ∀ j {n : ℕ} (s : T _⦋n⦌), (D.colEnd j ≫ pullback.fst _ _).app (op ⦋n⦌)
      (col.app (op ⦋n⦌) s) = (SSet.const x : T ⟶ _).app (op ⦋n⦌) s := fun j _ s ↦
    congrArg (fun k ↦ k.app (op ⦋_⦌) s) (hx j)
  have hP : IsBoundary W₀ u κ₀ x P.edge := by
    have e₀ : P.edge = (D.boundary hW hu).app (op ⦋0⦌)
        ((D.colEnd 0).app (op ⦋0⦌) (col.app (op ⦋0⦌) t)) :=
      (congrArg (fun a : HoArrow _ ↦ a.src) h).trans
        (point_pathMap_obj (hZ := (isMarked_label hM m).isPinned.segal 1) _ _)
    have hb : IsBoundary (Functor.whiskerLeft joinIndex q ≫ W₀) u
        ((D.curve 0).app (op ⦋0⦌) ((D.colEnd 0).app (op ⦋0⦌) (col.app (op ⦋0⦌) t)))
        ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌)
          ((D.colEnd 0).app (op ⦋0⦌) (col.app (op ⦋0⦌) t))) P.edge := by
      rw [e₀]
      have := D.isPinnedBox_boundary hW hu 0 ((D.colEnd 0).app (op ⦋0⦌) (col.app (op ⦋0⦌) t))
      rwa [show (SSet.const u : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) _ = u from SSet.const_app_vertex _ _]
        at this
    rw [isBoundary_whiskerLeft_iff q W₀] at hb
    rw [← SSet.const_app_vertex (Z := T) κ₀ t, ← hκ' 0 t, ← SSet.const_app_vertex (Z := T) x t,
      ← hx' 0 t]
    exact hb
  have bd : ∀ j (s : T _⦋0⦌), IsBoundary (Functor.whiskerLeft joinIndex q ≫ W₀) u
      ((D.colEnd j ≫ D.curve 0).app (op ⦋0⦌) (col.app (op ⦋0⦌) s))
      ((D.colEnd j ≫ pullback.fst _ _).app (op ⦋0⦌) (col.app (op ⦋0⦌) s)) P.edge := fun j s ↦ by
    rw [isBoundary_whiskerLeft_iff q W₀, imageCurve, hκ', hx', SSet.const_app_vertex,
      SSet.const_app_vertex]
    exact hP
  have step : ∀ (s s' : T _⦋0⦌), SSet.π₀Rel s s' → ∀ ω₁ ω₂ : P ≅ P,
      D.IsTransport hW hu hM hF (col.app (op ⦋0⦌) s) ω₁ →
      D.IsTransport hW hu hM hF (col.app (op ⦋0⦌) s') ω₂ → ω₁ = ω₂ := by
    rintro s s' ⟨γ⟩ ω₁ ω₂ h₁ h₂
    have hw : ∀ j, IsBoundaryIso (Functor.whiskerLeft joinIndex q ≫ W₀) u
        ((D.colEnd j ≫ D.curve 0).app (op ⦋1⦌) (col.app (op ⦋1⦌) γ.edge))
        ((D.colEnd j ≫ pullback.fst _ _).app (op ⦋1⦌) (col.app (op ⦋1⦌) γ.edge))
        (Iso.refl P) := fun j ↦ by
      refine ⟨((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).σ 0 P.edge, ?_, ?_⟩
      · refine (isPinnedBox_whiskerLeft_iff q W₀).2 ?_
        rw [hx']
        have := hP.σ 0
        refine ((cutsAt_imageCurve q (SimplexCategory.σ (0 : Fin 1))
          ((D.colEnd j ≫ D.curve 0).app (op ⦋1⦌) (col.app (op ⦋1⦌) γ.edge))).symm.trans
            (congrArg (cutsAt _) (hκ' j γ.edge))).symm ▸ ?_
        convert this using 1
        · exact (congrArg (cutsAt _) (const_app_one_apply κ₀ γ.edge)).trans
            (SSet.σ_naturality_apply _ 0 κ₀)
        · funext i
          fin_cases i
          · rfl
          · exact const_app_one_apply x γ.edge
      · rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const, pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
        exact HoPoint.arrow_id P.point
    have e := IsTransport.natural D hW hu hM (z := col.app (op ⦋1⦌) γ.edge)
      (by rwa [← SSet.δ_naturality_apply, γ.src_eq]) (by rwa [← SSet.δ_naturality_apply, γ.tgt_eq])
      (hw 0) (hw 1)
    rw [Iso.refl_hom, Category.id_comp, Category.comp_id] at e
    exact Iso.ext e.symm
  have key : ∀ s s', Relation.EqvGen SSet.π₀Rel s s' → ∀ ω₁ ω₂ : P ≅ P,
      D.IsTransport hW hu hM hF (col.app (op ⦋0⦌) s) ω₁ →
      D.IsTransport hW hu hM hF (col.app (op ⦋0⦌) s') ω₂ → ω₁ = ω₂ := by
    intro s s' hs
    induction hs with
    | rel s s' h => exact step s s' h
    | refl s => exact fun ω₁ ω₂ h₁ h₂ ↦ h₁.unique D hW hu hM h₂
    | symm s s' _ ih => exact fun ω₁ ω₂ h₁ h₂ ↦ (ih ω₂ ω₁ h₂ h₁).symm
    | trans s r s' _ _ ih₁ ih₂ =>
      intro ω₁ ω₂ h₁ h₂
      obtain ⟨ω₃, h₃⟩ := D.exists_isTransport hW hu hM hF _ (bd 0 r) (bd 1 r)
      exact (ih₁ ω₁ ω₃ h₁ h₃).trans (ih₂ ω₃ ω₂ h₃ h₂)
  obtain ⟨ω₀, hω₀⟩ := D.exists_isTransport hW hu hM hF _ (bd 0 t₀) (bd 1 t₀)
  refine (key _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 ht.symm) ω ω₀ h hω₀).trans ?_
  exact IsTransport.degenerate D hW hu hM (ht₀ ▸ hω₀)

end RowMembers

namespace RowMembers

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ Z}
  {φ : forgetLast ⋙ F ⟶ Z} (D : RowMembers φ 1)
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u x : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hF : Canon.IsInjectivelyFibrant Z)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

/-- **Still squares.** When the curves of the lower row and of the ends of both rows of a pinned
square of members stand still at one time, its lower row is idle and the transports along its
columns are identities, two different arrows pass across it exactly when they pass from the idle
value to the value on its upper row. -/
theorem hasSquareTwoCells_iff_idle (hW₀ : Functor.whiskerLeft joinIndex q ≫ W₀ = W)
    {c : (D.Pins 1 1) _⦋0⦌} {κ₀ : (F'.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌}
    (hlow : (q.app _).app (op ⦋0⦌) ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c) =
      cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)
    (hend : ∀ v, (q.app _).app (op ⦋0⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c)) = κ₀)
    {e a : LabelBicat hZ oneLabel} (hue : markOf (pinnedMark _) u = e.mark)
    (hstill : ∀ (v : Fin 2) (P : e ⟶ a) (ω : P ≅ P),
      D.IsTransport hW hu hZ hF ((D.squareColumn v).app (op ⦋0⦌) c) ω → ω = Iso.refl P)
    {f g : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = g.edge)
    (hfx : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (hgx : startOf g.edge = x ∧ endOf g.edge = x) {P : e ⟶ a} {V : P ≫ g ⟶ P}
    (hV : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c) V) :
    D.HasSquareTwoCells (hA := hA) hW hu hF hs ht c e ↔
      HasTwoCells hA hs ht (P ◁ (idleIso f hfx).hom ≫ (ρ_ P).hom)
        (P ◁ (HoPoint.edgeHom (p := f.point) (q := g.point)
          ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) hf hg : f ⟶ g) ≫ V) := by
  subst hW₀
  obtain ⟨S⟩ := D.exists_squareValues hW hu hF c hue
  rw [D.hasSquareTwoCells_iff hW hu hF hs ht S]
  obtain ⟨⟨mx⟩, ⟨my⟩, f', g', hf', hg', P₀, Q₀, P₁, Q₁, lo, up, hlo, hup, ω, η, hω, hη⟩ := S
  obtain ⟨ma⟩ := a
  obtain ⟨E, hs₁, ht₁⟩ := f'
  obtain ⟨E', hs₂, ht₂⟩ := f
  obtain rfl : E = E' := hf'.symm.trans hf
  obtain rfl : mx = ma := hs₁.symm.trans hs₂
  obtain rfl : my = mx := ht₁.symm.trans ht₂
  obtain ⟨G, hs₃, ht₃⟩ := g'
  obtain ⟨G', hs₄, ht₄⟩ := g
  obtain rfl : G = G' := hg'.symm.trans hg
  have hbP : ∀ {v : Fin 2} {a' : LabelBicat hZ oneLabel} {R : e ⟶ a'},
      IsBoundary (Functor.whiskerLeft joinIndex q ≫ W₀) u
        (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c)) x R.edge → IsBoundary W₀ u κ₀ x R.edge :=
    fun h ↦ hend _ ▸ (isBoundary_whiskerLeft_iff q W₀).1 h
  have hbQ : ∀ {v : Fin 2} {a' : LabelBicat hZ oneLabel} {R : e ⟶ a'},
      IsBoundary (Functor.whiskerLeft joinIndex q ≫ W₀) u
        (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c)) x R.edge → IsBoundary W₀ u κ₀ x R.edge :=
    fun h ↦ by
      have := (isBoundary_whiskerLeft_iff q W₀).1 h
      rwa [← cutsAt_imageCurve, imageCurve, hlow, cutsAt_cutsAt,
        Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), cutsAt_id] at this
  have hst : startOf E = x ∧ endOf E = x := by
    rw [show E = _ from hfx]
    exact ⟨(IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x),
      (IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x)⟩
  have hP := hV.isBoundary.1
  rw [hgx.1] at hP
  have b₀ := hlo.isBoundary
  rw [hst.1, hst.2] at b₀
  have b₁ := hup.isBoundary
  rw [hgx.1, hgx.2] at b₁
  obtain rfl : P₀ = P := (hbQ b₀.1).eq (hbP hP)
  obtain rfl : Q₀ = P₀ := (hbQ b₀.2).eq (hbP hP)
  obtain rfl : P₁ = Q₀ := (hbP b₁.1).eq (hbP hP)
  obtain rfl : Q₁ = P₁ := (hbP b₁.2).eq (hbP hP)
  obtain rfl : up = V := hup.unique hV
  obtain rfl := hstill 0 _ ω hω
  obtain rfl := hstill 1 _ η hη
  obtain ⟨h, hlo'⟩ := IsRowValue.idle (hR := hfx)
    (hlow ▸ (show IsRowValue W₀ u ((q.app _).app (op ⦋0⦌) _) lo from
      (isRowValue_whiskerLeft_iff q W₀).1 hlo))
  simp only [eqToHom_refl, Category.comp_id] at hlo'
  show HasTwoCells hA hs ht _ _ ↔ _
  simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id, Bicategory.id_whiskerRight,
    Category.id_comp, hlo']

end RowMembers

end FusionFieldTheory.Extension
