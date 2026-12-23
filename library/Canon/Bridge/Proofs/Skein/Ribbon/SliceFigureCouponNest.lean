import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureCoupon
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove

/-!
# Slices with coupons are moved to their figures

The expression of a slice with a coupon puts the colour of the coupon between nested rows by
associators and unitors. Its colour as a coupon of a ribbon diagram is that of the label, so a
straight slice with the coupon can be moved to show the figure.

## Main results

* `RibbonSkein.OtherBridge.labelArrow_nest`: the colour of the coupon in the expression.
* `RibbonSkein.OtherBridge.exists_showsFigure_couponSlice`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour CouponLabel ManifoldOrientation
  SlicedTangle endObject endsObject)
open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonDiagramB (ends endObjs rowIso signedObj)
open RibbonDiagramB.OtherBridge (nest sliceExpression lineIso evalFunctor line_nest)
open RibbonGraphB (level tensorList)

universe u v w

section Colours

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The objects of a nested row. -/
theorem endObjs_nest : ∀ s : List (TangleEnd V),
    endObjs (nest s) = s.map (signedObj (C := V))
  | [] => rfl
  | a :: s => congrArg (signedObj a :: ·) (endObjs_nest s)

omit [RightRigidCategory V] in
private theorem append_single {x y A B : V} (f : x ⟶ y) (g : A ⟶ B) :
    (x ◁ (λ_ A).inv ≫ (α_ x (𝟙_ V) A).inv) ≫ (((ρ_ x).hom ≫ f) ⊗ₘ g) = f ⊗ₘ g := by
  simp [MonoidalCategory.tensorHom_def]

omit [RightRigidCategory V] in
private theorem single_eq {x y : V} (h : x = y) {e : y = y} {u : 𝟙_ V = 𝟙_ V} :
    (eqToHom h ⊗ₘ (𝟙 (𝟙_ V) ≫ eqToHom u ≫ 𝟙 (𝟙_ V))) =
      ((ρ_ x).hom ≫ eqToHom h) ≫ eqToHom e ≫ (ρ_ y).inv ≫ (𝟙 y ⊗ₘ 𝟙 (𝟙_ V)) := by
  subst h
  simp

omit [RightRigidCategory V] in
private theorem tensor_eq {x y A B B' D : V} (h : x = y) (i : A ⟶ B) (e : B = B')
    (E : y ⊗ B = y ⊗ B') (r : B' ⟶ D) :
    (eqToHom h ⊗ₘ (i ≫ eqToHom e ≫ r)) =
      (eqToHom h ⊗ₘ i) ≫ eqToHom E ≫ 𝟙 _ ≫ (𝟙 y ⊗ₘ r) := by
  subst h e
  simp

omit [MonoidalCategory V] [RightRigidCategory V] in
private theorem arrow_conj {P P' Q K K' R R' S U U' : V} (L : P ≅ Q) (J : K ≅ P') (W : K' ≅ Q)
    (e : P' = P) (e' : K = K') (h : eqToHom e ≫ L.hom = J.inv ≫ eqToHom e' ≫ W.hom)
    (L' : R ≅ S) (J' : U ≅ R') (W' : U' ≅ S) (f : R' = R) (f' : U = U')
    (h' : eqToHom f ≫ L'.hom = J'.inv ≫ eqToHom f' ≫ W'.hom) (box : P' ⟶ R') :
    Arrow.mk (J.hom ≫ box ≫ J'.inv) =
      Arrow.mk (W.hom ≫ (L.inv ≫ eqToHom e.symm ≫ box ≫ eqToHom f ≫ L'.hom) ≫ W'.inv) := by
  subst e e' f f'
  simp only [eqToHom_refl, Category.id_comp] at h h' ⊢
  obtain rfl : L = J.symm ≪≫ W := Iso.ext (h.trans rfl)
  obtain rfl : L' = J'.symm ≪≫ W' := Iso.ext (h'.trans rfl)
  simp

variable [BraidedCategory V] [Canon.RibbonCategory V]

/-- The line of a nested row read in the products of its ends. -/
theorem eqToHom_comp_lineIso_nest : ∀ s : List (TangleEnd V),
    eqToHom (congrArg (evalFunctor (C := V)).obj (line_nest s)).symm ≫ (lineIso (nest s)).hom =
      (lineObjIso s).inv ≫ eqToHom (congrArg tensorList (endObjs_nest s)).symm ≫
        (rowIso (nest s)).hom
  | [] => by
    show 𝟙 _ ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ 𝟙 (𝟙_ V)
    simp
  | a :: s => by
    have ih := eqToHom_comp_lineIso_nest s
    have hδ : ∀ {Y Y' : Canon.SlicedTangle.DiagramCategory V (CouponColour V)} (e : Y' = Y)
        {Z W : V} (p : evalFunctor.obj (RibbonDiagramB.OtherBridge.point a) ⟶ Z)
        (q : evalFunctor.obj Y' ⟶ W),
        eqToHom (congrArg (evalFunctor (C := V)).obj
            (congrArg (RibbonDiagramB.OtherBridge.point a ⊗ ·) e)).symm ≫
          Functor.OplaxMonoidal.δ evalFunctor _ Y' ≫ (p ⊗ₘ q) =
        Functor.OplaxMonoidal.δ evalFunctor _ Y ≫
          (p ⊗ₘ (eqToHom (congrArg (evalFunctor (C := V)).obj e).symm ≫ q)) := by
      rintro Y Y' rfl Z W p q
      exact (Category.id_comp _).trans
        (congrArg (fun r => Functor.OplaxMonoidal.δ evalFunctor _ Y' ≫ (p ⊗ₘ r))
          (Category.id_comp q).symm)
    refine (hδ (line_nest s) _ _).trans ?_
    refine (congrArg (fun r => Functor.OplaxMonoidal.δ evalFunctor
      (RibbonDiagramB.OtherBridge.point a)
      (⟨s⟩ : Canon.SlicedTangle.DiagramCategory V (CouponColour V)) ≫ (_ ⊗ₘ r)) ih).trans ?_
    refine (append_single _ _).trans ?_
    cases s with
    | nil => exact single_eq (endObject_id_eq a)
    | cons b t =>
      exact tensor_eq (endObject_id_eq a) _ _
        (congrArg tensorList (congrArg (signedObj a :: ·) (endObjs_nest (b :: t)))).symm _

/-- **The colour of the coupon in the expression of a slice.** -/
theorem labelArrow_nest {s t : List (TangleEnd V)} (box : CouponColour V s t) :
    labelArrow (⟨s, t, box⟩ : CouponLabel V (CouponColour V)) =
      Arrow.mk ((rowIso (nest s)).hom ≫ ((lineIso (nest s)).inv ≫
        eqToHom (congrArg (evalFunctor (C := V)).obj (line_nest s)) ≫
          (box : endsObject (_root_.id : V → V) s ⟶ endsObject (_root_.id : V → V) t) ≫
        eqToHom (congrArg (evalFunctor (C := V)).obj (line_nest t)).symm ≫
          (lineIso (nest t)).hom) ≫ (rowIso (nest t)).inv) :=
  arrow_conj (lineIso (nest s)) (lineObjIso s) (rowIso (nest s)) _ _ (eqToHom_comp_lineIso_nest s)
    (lineIso (nest t)) (lineObjIso t) (rowIso (nest t)) _ _ (eqToHom_comp_lineIso_nest t) box

end Colours

section Move

open scoped Manifold ContDiff

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

/-- A leg is vertical where it meets its port. -/
theorem deriv_legY_port (j : ℕ) (top : Bool) (y u : ℝ) :
    deriv (legY j top y u) (7 / 12 + level top / 12) = 0 := by
  set S : Set ℝ := bif top then Icc (1 / 2) (25 / 36) else Icc (5 / 9) (3 / 4) with hS
  have ht : 7 / 12 + level top / 12 ∈ S := by cases top <;> norm_num [hS, level]
  have he : EqOn (legY j top y u) (fun _ => 1 / 2 + 1 / 4 * (1 / 4 + u / 2)) S := fun t h => by
    have h' : t ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
      cases top <;> simp only [hS, cond_true, cond_false, mem_Icc] at h ⊢ <;>
        constructor <;> linarith [h.1, h.2]
    have h1 : portStep top (4 * t - 2) = 1 := by
      cases top <;> simp only [hS, cond_true, cond_false, mem_Icc] at h
      exacts [portStep_false.2 (by linarith [h.1]), portStep_true.2 (by linarith [h.2])]
    rw [legY_of_mem j top y u h', portPath, h1, one_mul, add_sub_cancel]
  have hu : UniqueDiffWithinAt ℝ S (7 / 12 + level top / 12) := by
    cases top <;> exact uniqueDiffOn_Icc (by norm_num) _ ht
  exact hu.eq_deriv _
      ((contDiff_legY j top y u).differentiable (by simp) _).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const _ _ _).congr he (he ht))

/-- **A straight slice with a coupon is moved to the figure** of the coupon between rows with its
ends. -/
theorem exists_showsFigure_rows (hab : a < b) (l r : List (TangleEnd V))
    {X Y : FreeMonoidalCategory (V × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) {s t : List (TangleEnd V)}
    (hs : ends X = s) (ht : ends Y = t) (box : CouponColour V s t)
    (harrow : labelArrow (⟨s, t, box⟩ : CouponLabel V (CouponColour V)) =
      Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))
    (σ : nest (l ++ (s ++ r)) ⟶ (nest l).tensor (X.tensor (nest r)))
    (τ : (nest l).tensor (Y.tensor (nest r)) ⟶ nest (l ++ (t ++ r)))
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T ⟨l, .coupon box, r⟩ a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
      ShowsFigure φ a b T' (couponExpression l r X Y f σ τ).figure := by
  subst hs ht
  set x : SlicedTangle.Slice V (CouponColour V) := ⟨l, .coupon box, r⟩
  have hmid := isMiddle_legs (e := rowLines X Y) hab (isPorts_rowPorts X Y) l r box
  have hU : ∀ e ∈ ({((fun q : Icc (0 : ℝ × ℝ) 1 => slabChart a b (middlePlaque q)),
      (⟨ends X, ends Y, box⟩ : CouponLabel V (CouponColour V)))} :
        Set ((Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × CouponLabel V (CouponColour V))),
      ∀ p : e.2.Port, ∀ i, ∀ u ∈ sliceParams x (fun p : Σ top, Fin (rowLines X Y top).length =>
        legInterval p.1) i, ∀ h, (slabChart a b ∘ sliceCurves x (legCurves l.length (rowPorts X Y)
          fun top => evenPort (rowLines X Y top).length) i) u = e.1 ⟨e.2.portPoint p, h⟩ →
        deriv (slabChart a b ∘ sliceCurves x (legCurves l.length (rowPorts X Y)
            fun top => evenPort (rowLines X Y top).length) i) u 0 = 0 ∧
          deriv (slabChart a b ∘ sliceCurves x (legCurves l.length (rowPorts X Y)
            fun top => evenPort (rowLines X Y top).length) i) u 2 = 0 := by
    rintro _ rfl p i u hu h he
    have he' := slabChart_injective hab he
    obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := middlePlaque_mem ⟨_, h⟩
    obtain ⟨hwl, hwr⟩ := wall_middle (n := l.length) (m := l.length + (ends X).length)
      (m' := l.length + (ends Y).length)
      (show (middlePlaque (CouponLabel.portPoint _ p)).2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) from
        ⟨by linarith, by linarith⟩)
    have hy := congrArg (fun w => w.2.1) he'
    have hz := congrArg (fun w => w.2.2) he'
    rcases i with (i | ⟨top, j⟩) | i
    · have := sideY_left_lt_wall i.2 u
      simp only [sliceCurves, sideCurve, graphCurve, Sum.elim_inl] at hy hz
      subst hz
      rw [hy, hwl] at this
      linarith
    · simp only [sliceCurves, sliceParams, Sum.elim_inl, Sum.elim_inr] at hu he' hz ⊢
      have hz' : u = (middlePlaque (CouponLabel.portPoint _ p)).2.2 := hz
      have hport : u = 7 / 12 + level top / 12 := by
        rcases p with k | k <;> cases top <;>
          simp [legInterval, middlePlaque, CouponLabel.portPoint, level] at hu hz' ⊢ <;>
          linarith [hu.1, hu.2]
      have hd := hasDerivAt_graphCurve (X := fun _ => (1 / 2 : ℝ))
        (differentiableAt_const (1 / 2 : ℝ))
        ((contDiff_legY (l.length + j) top (rowPorts X Y top j)
          (evenPort (rowLines X Y top).length j)).differentiable (by simp) u)
      rw [deriv_slabChart_comp a b ((contDiff_legCurves _ _).differentiable (by simp) u)]
      simp only [legCurves]
      rw [hd.deriv, slabLinear_apply, hport, deriv_legY_port]
      simp
    · have := wall_lt_sideY_right (l.length + (ends X).length) (l.length + (ends Y).length) i u
      simp only [sliceCurves, sideCurve, graphCurve, Sum.elim_inr] at hy hz
      subst hz
      rw [hwr] at this
      exact absurd (this.trans_eq hy) (not_lt.2 hq2.le)
  obtain ⟨T', hmove, hset, hcoup, hT'⟩ :=
    exists_isMovedIn_sliceTarget hφ hT hc (hmid.isSliceTarget hab) hU
  have hc' : CouponsShown φ T' (columnBox a b) := hmove.couponsShown hc
  have hcol : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T'.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T'.1.coupon c p ∈ φ '' columnBox a b := by
    rintro c ⟨p, hp, hpC⟩ p' hp'
    choose g hg using fun q : Icc (0 : ℝ × ℝ) 1 => hc' c p hp hpC q q.2
    obtain ⟨z, hz, hzp⟩ := hpC
    have hgp : g ⟨p, hp⟩ = z := hφ.1.injective ((hg _).trans hzp.symm)
    have hmem : (g, T'.1.label c) ∈ (slabPicture φ T' a b).coupons :=
      ⟨⟨c, Prod.ext (funext fun q => (hg q).symm) rfl⟩, ⟨p, hp⟩,
        (congrArg (· ∈ columnBox a b) hgp).mpr hz⟩
    rw [hcoup, mem_singleton_iff] at hmem
    have hq : g ⟨p', hp'⟩ = slabChart a b (middlePlaque p') :=
      congrFun (congrArg Prod.fst hmem) ⟨p', hp'⟩
    refine ⟨g ⟨p', hp'⟩, ?_, hg _⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := middlePlaque_mem ⟨p', hp'⟩
    have hba : 0 < b - a := sub_pos.2 hab
    rw [hq]
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [slabChart, middlePlaque] at h1 h2 h3 h4 ⊢ <;> nlinarith
  obtain ⟨T'', hmove', hshow⟩ :=
    exists_showsFigure_coupon hab hφ l r f box harrow σ τ hT' hcol hset hcoup
  exact ⟨T'', hmove.trans hmove', hshow⟩

variable [BraidedCategory V] [Canon.RibbonCategory V]

/-- A straight slice with a coupon is moved to the figure of its expression. -/
theorem exists_showsFigure_couponSlice (hab : a < b) {s t : List (TangleEnd V)}
    {box : CouponColour V s t} {x : SlicedTangle.Slice V (CouponColour V)}
    (hx : x.gen = .coupon box) (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure := by
  obtain ⟨l, g, r⟩ := x
  obtain rfl : g = .coupon box := hx
  exact exists_showsFigure_rows hab l r _ (ends_nest s) (ends_nest t) box (labelArrow_nest box) _ _
    hφ hT hc

end Move

end RibbonSkein.OtherBridge
