import Canon.DGGPR.StateSpace.Proofs.Forms.KindColours
import Canon.DGGPR.StateSpace.Proofs.Forms.KindConnected
import Canon.DGGPR.StateSpace.Proofs.Forms.KindGraph
import Canon.DGGPR.StateSpace.Proofs.Forms.WordColours

/-!
# The red cycles of a word turn blue one after the other

## Main definitions

* `DGGPR.turnedLabel`: the labels of the red cycles when some of them have turned blue.

## Main results

* `DGGPR.isTurn_kindGraph`: one red cycle of a word turns blue.
-/

open scoped Manifold ContDiff ZeroObject
open BordismB CategoryTheory CategoryTheory.Limits MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR
  DGGPR.StateSpace Canon.SpinTQFT
open LatticeConjectures.Skein (mapFigure mapFigure_image mapSpaceFigure)
open DefectTQFT.RT
open RibbonDiagramB (obj rowIso)

universe v u

noncomputable section

namespace DGGPR

open LabelColour
open Spanning (column columnFigure columnSlab)

/-- The labels of the red cycles: the first `m` have the label `G`, the next one and the later ones
have labels of their own. -/
def turnedLabel {C : Type u} (G : C) {g : ℕ} (m : ℕ) (Y : Fin 2 → C) (j : Fin (g + 1)) : C :=
  if (j : ℕ) < m then G else if (j : ℕ) = m then Y 0 else Y 1

/-- The labels when the next cycle has the label `G` too. -/
theorem turnedLabel_cons {C : Type u} (G : C) (g m : ℕ) (X : C) :
    turnedLabel G (g := g) m ![G, X] = turnedLabel G (m + 1) fun _ => X := by
  funext j
  rcases lt_trichotomy (j : ℕ) m with h | h | h
  · simp [turnedLabel, h, h.trans m.lt_succ_self]
  · simp [turnedLabel, h]
  · simp [turnedLabel, h.ne', h.not_gt, (Nat.succ_le_of_lt h).not_gt]

/-- The label of the next cycle. -/
theorem turnedLabel_self {C : Type u} (G : C) {g m : ℕ} (hm : m ≤ g) (Y : Fin 2 → C) :
    turnedLabel G m Y (Fin.ofNat (g + 1) m) = Y 0 := by
  simp [turnedLabel, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm)]

variable {C : Type u} [Category.{v} C]

/-- Families read twice. -/
theorem mapFigure_relabel {A B D : Type u} (s : B → A) (t : D → B) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure (Discrete A ⥤ C) X) :
    mapFigure (relabel t) (mapFigure (relabel s) T) = mapFigure (relabel fun d => s (t d)) T :=
  Prod.ext (image_image _ _ _) (image_image _ _ _)

/-- The colours of the red cycles at these labels. -/
theorem relabel_turnedLabel_red (G : C) {g m : ℕ} (hm : m ≤ g) (j : Fin (g + 1)) :
    (relabel (turnedLabel G m)).obj (red C j) = red C 0 ∧ j = Fin.ofNat (g + 1) m ∨
      ((relabel (turnedLabel G m)).obj (red C j) = red C 1 ∨
        (relabel (turnedLabel G m)).obj (red C j) = blue G) ∧ j ≠ Fin.ofNat (g + 1) m := by
  have hj : j = Fin.ofNat (g + 1) m ↔ (j : ℕ) = m := by
    rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm)]
  rcases lt_trichotomy (j : ℕ) m with h | h | h
  · exact .inr ⟨.inr (Discrete.functor_ext fun _ => if_pos h), fun h' => h.ne (hj.1 h')⟩
  · exact .inl ⟨Discrete.functor_ext fun _ => (if_neg h.not_lt).trans (if_pos h), hj.2 h⟩
  · exact .inr ⟨.inl (Discrete.functor_ext fun _ => (if_neg h.not_gt).trans (if_neg h.ne')),
      fun h' => h.ne' (hj.1 h')⟩

/-! ### Columns with other labels -/

variable [MonoidalCategory C] [RigidCategory C]

section

variable {J J' : Type} (t : (J' → C) → J → C) {L V : LabelColour J C} {L' V' : LabelColour J' C}
  (hL : (relabel t).obj L = L') (hV : (relabel t).obj V = V')

include hL hV

/-- A graph beside a strand in a column, with other labels. -/
theorem columnFigure_relabel
    {b : RibbonDiagramB (LabelColour J' C) (FreeMonoidalCategory.unit.tensor (.of (L', true)))
      ((cyclePair V').tensor (.of (L', true)))}
    {b' : RibbonDiagramB (LabelColour J C) (FreeMonoidalCategory.unit.tensor (.of (L, true)))
      ((cyclePair V).tensor (.of (L, true)))}
    (hb : b.figure = recolour (relabel t).obj (relabel t).mapArrow.obj b'.figure) :
    columnFigure b = mapSpaceFigure (relabel t) (columnFigure b') := by
  subst hL hV
  exact recolour_columnFigure (X := FreeMonoidalCategory.unit.tensor (.of (L, true)))
    (Y := (cyclePair V).tensor (.of (L, true))) hb

/-- A little arc with other labels. -/
theorem columnFigure_littleArc_relabel : columnFigure (littleArc (.of (L', true)) V') =
    mapSpaceFigure (relabel t) (columnFigure (littleArc (.of (L, true)) V)) := by
  refine columnFigure_relabel t hL hV ?_
  subst hL hV
  exact recolour_littleArc (L := .of (L, true)) V

/-- A coupon beside a strand with other labels. -/
theorem columnFigure_coupon_relabel
    {f : obj (FreeMonoidalCategory.unit.tensor (.of (L, true))) ⟶
      obj ((cyclePair V).tensor (.of (L, true)))}
    {f' : obj (FreeMonoidalCategory.unit.tensor (.of (L', true))) ⟶
      obj ((cyclePair V').tensor (.of (L', true)))}
    (h : Arrow.mk ((rowIso (FreeMonoidalCategory.unit.tensor (.of (L', true)))).hom ≫ f' ≫
        (rowIso ((cyclePair V').tensor (.of (L', true)))).inv) =
      (relabel t).mapArrow.obj (Arrow.mk ((rowIso (FreeMonoidalCategory.unit.tensor
        (.of (L, true)))).hom ≫ f ≫ (rowIso ((cyclePair V).tensor (.of (L, true)))).inv))) :
    columnFigure (RibbonDiagramB.coupon _ _ f') =
      mapSpaceFigure (relabel t) (columnFigure (RibbonDiagramB.coupon _ _ f)) := by
  refine columnFigure_relabel t hL hV ?_
  subst hL hV
  exact recolour_coupon _ _ (X := FreeMonoidalCategory.unit.tensor (.of (L, true)))
    (Y := (cyclePair V).tensor (.of (L, true))) h

end

variable [Preadditive C] {A G : C}

/-- The coupon in the place of a little arc with other labels. -/
theorem columnFigure_turnCoupon_relabel {J J' : Type} {t : (J' → C) → J → C} {j : J} {j' : J'}
    (h : ∀ Y, t Y j = Y j') (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) :
    columnFigure (RibbonDiagramB.coupon _ _ (turnCoupon j' f)) =
      mapSpaceFigure (relabel t) (columnFigure (RibbonDiagramB.coupon _ _ (turnCoupon j f))) :=
  columnFigure_coupon_relabel t (L := blue A) (L' := blue A) (V := red C j) (V' := red C j') rfl
    (Discrete.functor_ext h) (discreteArrow_ext fun Y => congrArg (fun X : C => Arrow.mk
      ((rowIso (FreeMonoidalCategory.unit.tensor (.of (A, true)))).hom ≫
        (turnCoupon () f).app ⟨fun _ => X⟩ ≫ (rowIso ((cyclePair X).tensor (.of (A, true)))).inv))
      (h Y.as).symm)

/-! ### One red cycle turns blue -/

variable [MonoidalPreadditive C] [HasZeroObject C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {g : ℕ}

/-- **One red cycle of a word turns blue.** -/
theorem isTurn_kindGraph (h1 : 𝟙 (𝟙_ C) ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hnhd : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g (Shrink.half true))
    (hfeet : ∀ p ∈ guideBlock 1, wordPlace g δ p ∈ cofillingNhd g (Shrink.half true))
    {cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit}
    (hcap : ∀ z ∈ cap.figure.1, z.2.2.2 = blue A) (hcap' : cap.figure.2 = ∅)
    (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C)
    {T : ℕ → CobordismGraph
      (S := ((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
      (S' := DecoratedSurface.empty.labelled (Fin (g + 1) → C)) (Complement.bordism g)}
    (hT : ∀ m, (T m).figure = kindFigure i cap f x m (Shrink.half true) δ) {m : ℕ} (hm : m ≤ g)
    {M₀ M₁ : BichromeCobordism i ((rowSitePair g).site false A).surface DecoratedSurface.empty}
    (h₀ : ((⟨_, T m, 0⟩ : DecoratedCobordism
      (((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
        (DecoratedSurface.empty.labelled (Fin (g + 1) → C))).read fun X =>
          turnedLabel G m fun _ => X).IsDiffeomorphic M₀.toDecorated)
    (h₁ : ((⟨_, T (m + 1), 0⟩ : DecoratedCobordism
      (((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
        (DecoratedSurface.empty.labelled (Fin (g + 1) → C))).read fun X =>
          turnedLabel G (m + 1) fun _ => X).IsDiffeomorphic M₁.toDecorated) :
    BichromeCobordism.IsTurn G ![littleArc (.of (blue A, true)) (red C 0),
      .coupon (FreeMonoidalCategory.unit.tensor (.of (blue A, true)))
        ((cyclePair (red C 0)).tensor (.of (blue A, true))) (turnCoupon 0 f)] M₀ M₁ := by
  let E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) _ _ :=
    ![littleArc (.of (blue A, true)) (red C 0), .coupon _ _ (turnCoupon 0 f)]
  let S := ((rowSitePair g).site false A).surface
  let t : (Fin 2 → C) → Fin (g + 1) → C := turnedLabel G m
  let U : Fin 2 → DecoratedCobordism (S.labelled (Fin 2 → C))
      (DecoratedSurface.empty.labelled (Fin 2 → C)) := fun a =>
    Recolour.cobordism (isStrictOnObjects_relabel t) ⟨_, T (m + a), 0⟩
      (image_image (Recolour.mark (relabel t)) _ _).symm
      (image_image (Recolour.mark (relabel t)) _ _).symm
  have hfig : ∀ a, (U a).graph.figure =
      mapFigure (relabel t) (kindFigure i cap f x (m + a) (Shrink.half true) δ) := fun a =>
    (Recolour.figure_graph (isStrictOnObjects_relabel t) _).trans (congrArg _ (hT _))
  have hC : Nontrivial C := ⟨𝟙_ C, 0, fun h => h1 (h ▸ (isZero_zero C).eq_of_src _ _)⟩
  have hcol := fun m => colour_kindFigure i hcap f x m (Shrink.half true) δ
  have hread : ∀ {n : ℕ} {s : C → Fin (g + 1) → C} {r : C → Fin 2 → C} (a : Fin 2),
      m + a = n → (∀ X, t (r X) = s X) → ((U a).read r).IsDiffeomorphic
        ((⟨_, T n, 0⟩ : DecoratedCobordism (S.labelled (Fin (g + 1) → C))
          (DecoratedSurface.empty.labelled (Fin (g + 1) → C))).read s) := by
    rintro _ s r a rfl h
    obtain rfl : (fun X => t (r X)) = s := funext h
    refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans ?_,
      rfl⟩
    exact ((Recolour.figure_graph (isStrictOnObjects_relabel r) _).trans
      ((congrArg _ (Recolour.figure_graph (isStrictOnObjects_relabel t) _)).trans
        (mapFigure_relabel _ _ _))).trans
          (Recolour.figure_graph (isStrictOnObjects_relabel fun X => t (r X)) (T (m + a))).symm
  refine ⟨U, ?_, ?_, ?_, (hread 0 rfl fun X => rfl).trans h₀,
    (hread 1 rfl (turnedLabel_cons G g m)).trans h₁⟩
  · obtain ⟨χ, U₀, hU₀, hcol₀, hχ, hinj, hor, H⟩ :=
      exists_rest_wordFigure (i := leg i) (g := g) (s := Shrink.half true) cap hδ hnhd hfeet
        (fun j z hz => mem_of_mem_linkLoops (g := g) (j := j) _ hz) (blueCoupon x)
        (Nat.lt_succ_of_le hm)
    obtain ⟨H, hH₁, hH₂, hH⟩ := H fun j => ⟨red C (Fin.ofNat (g + 1) j), turnedPieces f m j⟩
    have hsub : column ⊆ closure columnSlab := fun p hp =>
      closure_columnSlab.ge ⟨hp.1.1, hp.1.2, hp.2⟩
    refine ⟨Complement.bordism g, χ, U₀, mapFigure (relabel t) H, 0,
      { isOpen := hU₀
        column_subset := hsub.trans hcol₀
        contMDiffOn := hχ
        injOn := hinj
        preservesAt := hor
        rest_ribbons := ?_
        rest_coupons := ?_
        member := fun a => ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, rfl, ?_⟩ }⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hH₁ z hz
    · rintro _ ⟨w, hw, rfl⟩ q hq
      exact hH₂ w hw q (image_mono hsub hq)
    · refine (BordismFigure.map_id_eq _).trans ((hfig a).trans ?_)
      have hp : ∀ b', turnedPieces f (m + a) m = b' → kindFigure i cap f x (m + a)
          (Shrink.half true) δ = H ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure b') := by
        rintro _ rfl
        refine Eq.trans (congrArg (wordFigure _ _ _ _ _ _ _) (funext fun j => ?_)) (hH _)
        by_cases h : j = m
        · subst h
          rw [Function.update_self]
        · rw [Function.update_of_ne h]
          exact congrArg (Sigma.mk _) (if_congr (by omega) rfl rfl)
      have key : ∀ b', turnedPieces f (m + a) m = b' → columnFigure (E a) =
          mapSpaceFigure (relabel t) (columnFigure b') → mapFigure (relabel t)
            (kindFigure i cap f x (m + a) (Shrink.half true) δ) = mapFigure (relabel t) H ⊔
              Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E a)) := fun b' hb' h => by
        rw [h, ← mapFigure_image, hp b' hb']
        exact Prod.ext (image_union _ _ _) (image_union _ _ _)
      revert a
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact fun _ key => key (littleArc _ _) (if_neg (lt_irrefl m))
          (columnFigure_littleArc_relabel t rfl (Discrete.functor_ext (turnedLabel_self G hm)))
      · exact fun _ key => key (.coupon _ _ (turnCoupon _ f)) (if_pos m.lt_succ_self)
          (columnFigure_turnCoupon_relabel (turnedLabel_self G hm) f)
  · intro a z hz
    rw [hfig] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    rcases hcol _ z hz with ⟨j, h⟩ | ⟨V, h⟩
    · have e := congrArg (relabel t).obj h
      rcases relabel_turnedLabel_red G hm j with ⟨h', -⟩ | ⟨h' | h', -⟩
      exacts [.inl ⟨0, e.trans h'⟩, .inl ⟨1, e.trans h'⟩, .inr ⟨G, e.trans h'⟩]
    · exact .inr ⟨V, congrArg (relabel t).obj h⟩
  · have e : BordismFigure.colourPart (U 0).graph.figure (red C 0) = _ :=
      (congrArg (BordismFigure.colourPart · (red C 0)) (hfig 0)).trans
        (BordismFigure.colourPart_mapFigure _ (c := red C (Fin.ofNat (g + 1) m)) fun z hz => by
          rcases hcol _ z hz with ⟨j, h⟩ | ⟨V, h⟩
          · rw [h, red_injective.eq_iff]
            rcases relabel_turnedLabel_red G hm j with ⟨h', hj⟩ | ⟨h' | h', hj⟩
            · exact iff_of_true h' hj
            · exact iff_of_false (fun h => one_ne_zero (red_injective (h'.symm.trans h))) hj
            · exact iff_of_false (fun h => LabelColour.red_ne_blue 0 G (h.symm.trans h')) hj
          · exact iff_of_false
              (fun h' => LabelColour.red_ne_blue 0 V (h'.symm.trans (congrArg _ h)))
              fun h' => LabelColour.red_ne_blue _ V (h'.symm.trans h))
    exact e ▸ isPreconnected_colourPart_kindFigure i h1 hδ hnhd hcap hcap' f x hm

end DGGPR

end
