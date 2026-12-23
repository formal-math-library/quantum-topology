/-
Ribbon diagrams with the colour of one coupon changed.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingExists
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.RibbonGraph.InManifold

/-!
# The colour of one coupon

A diagram with another morphism at one coupon has the same ribbons and squares, and its value is
linear in that morphism: the cuttings are the same and only the plug of the coupon changes.  A
presentation with marks changes along with the diagram.

## Main definitions

* `DefectTQFT.RT.withCoupon D c f`: the diagram with the coupon `c` coloured by `f`.
* `DefectTQFT.RT.recolourSquare K g`: a coloured square with image `K` gets the colour `g`.

## Main results

* `DefectTQFT.RT.sum_smul_val_withCoupon_eq_zero`,
  `DefectTQFT.RT.sum_smul_presentedVal_withCoupon_eq_zero`: linearity of the value.
-/

open CategoryTheory MonoidalCategory Set Relation Autonomous RibbonGraphB

noncomputable section

universe w w' v u

namespace DefectTQFT.RT

section Figures

variable {C : Type u} [Category.{v} C] {X Y : Type*}

open scoped Classical in
/-- A coloured square whose image is `K` gets the colour `g`; the others keep theirs. -/
def recolourSquare (K : Set X) (g : Arrow C) (z : (unitSquare → X) × Arrow C) :
    (unitSquare → X) × Arrow C :=
  if range z.1 = K then (z.1, g) else z

theorem recolourSquare_fst (K : Set X) (g : Arrow C) (z : (unitSquare → X) × Arrow C) :
    (recolourSquare K g z).1 = z.1 := by
  rw [recolourSquare]
  split_ifs <;> rfl

/-- Recolouring commutes with a map which tells the image `K` from those of the squares. -/
theorem recolourSquare_map (j : X → Y) {K : Set X} (g : Arrow C)
    {z : (unitSquare → X) × Arrow C} (hz : j '' range z.1 = j '' K → range z.1 = K) :
    recolourSquare (j '' K) g (j ∘ z.1, z.2) =
      (j ∘ (recolourSquare K g z).1, (recolourSquare K g z).2) := by
  simp only [recolourSquare, range_comp]
  by_cases h : range z.1 = K
  · simp [h]
  · rw [if_neg fun h' => h (hz h'), if_neg h]

/-- Recolouring leaves alone a set without squares with that image. -/
theorem recolourSquare_image_eq_self {K : Set X} (g : Arrow C)
    {S : Set ((unitSquare → X) × Arrow C)} (h : ∀ z ∈ S, range z.1 ≠ K) :
    recolourSquare K g '' S = S :=
  (image_congr fun z hz => if_neg (h z hz)).trans (image_id S)

end Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The diagram with the coupon `c` coloured by `f`. -/
def withCoupon (D : Diagram A B) (c : Fin D.graph.coupons)
    (f : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true) : Diagram A B :=
  { D with colouring := ⟨D.colouring.ribbon, Function.update D.colouring.coupon c f⟩ }

variable (D : Diagram A B) (c : Fin D.graph.coupons)
  (f : D.graph.baseColour D.colouring.ribbon c false ⟶
    D.graph.baseColour D.colouring.ribbon c true)

theorem coupon_withCoupon_self : (withCoupon D c f).colouring.coupon c = f :=
  Function.update_self ..

theorem coupon_withCoupon_ne {c' : Fin D.graph.coupons} (h : c' ≠ c) :
    (withCoupon D c f).colouring.coupon c' = D.colouring.coupon c' :=
  Function.update_of_ne h _ _

/-- Two coupons with one image are one coupon. -/
theorem eq_of_range_plaque_eq {c c' : Fin D.graph.coupons}
    (h : range (unitSquare.domRestrict (D.plaque c')) =
      range (unitSquare.domRestrict (D.plaque c))) : c' = c := by
  obtain ⟨q, hq⟩ := h.subset
    (mem_range_self (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ : unitSquare))
  exact (D.plaque_injective c c' q _ q.2
    ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ hq).1.symm

/-- The squares of the changed diagram are the squares of the diagram with one recoloured. -/
theorem figure_snd_withCoupon : (withCoupon D c f).figure.2 =
    recolourSquare (range (unitSquare.domRestrict (D.plaque c))) (Arrow.mk f) '' D.figure.2 := by
  show range _ = _ '' range _
  rw [← range_comp]
  refine congrArg range (funext fun c' => ?_)
  show (unitSquare.domRestrict (D.plaque c'), Arrow.mk ((withCoupon D c f).colouring.coupon c')) =
    recolourSquare _ _ (unitSquare.domRestrict (D.plaque c'), Arrow.mk (D.colouring.coupon c'))
  by_cases h : c' = c
  · subst c'
    rw [recolourSquare, if_pos rfl, coupon_withCoupon_self]
    rfl
  · rw [recolourSquare, if_neg fun e => h (eq_of_range_plaque_eq D e),
      coupon_withCoupon_ne D c f h]
    rfl

section Cast

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] {ι : Type w'} [Fintype ι]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A family of morphisms between the objects of another arrow. -/
theorem exists_castFamily {P Q P' Q' : C} {φ : P ⟶ Q} {φ' : P' ⟶ Q'}
    (e : Arrow.mk φ' = Arrow.mk φ) (f : ι → (P ⟶ Q)) :
    ∃ f' : ι → (P' ⟶ Q'), (∀ a, Arrow.mk (f' a) = Arrow.mk (f a)) ∧
      ∀ t : ι → k, ∑ a, t a • f a = 0 → ∑ a, t a • f' a = 0 := by
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  exact ⟨f, fun _ => rfl, fun _ h => h⟩

end Cast

section Tails

variable {D c f}

/-- A tail of a coupon of the diagram as one of the changed diagram. -/
def tailWithCoupon {c' : Fin D.graph.coupons} (T : D.Tail c') : (withCoupon D c f).Tail c' :=
  ⟨T.chart, T.column, T.halfWidth, T.depth, T.shift, T.margin, T.chart_contDiff, T.margin_pos,
    T.margin_lt, T.halfWidth_pos, T.column_pos, T.lt_column, T.column_lt, T.chart_eq, T.chart_foot,
    T.foot_pos, T.foot_lt, T.chart_immersion, T.chart_mem_openCube⟩

variable (c f)

/-- Tails do not see the colours of the coupons. -/
theorem cutStrand_tailWithCoupon (τ : D.TailSystem) :
    Diagram.TailSystem.cutStrand (D := withCoupon D c f) (fun c' => tailWithCoupon (τ c')) =
        τ.cutStrand ∧
      Diagram.TailSystem.cutFraming (D := withCoupon D c f) (fun c' => tailWithCoupon (τ c')) =
        τ.cutFraming := by
  let τ' : (withCoupon D c f).TailSystem := fun c' => tailWithCoupon (τ c')
  have h : ∀ b, τ'.endOn b = τ.endOn b ∧ τ'.endLead b = τ.endLead b ∧
      τ'.endCont b = τ.endCont b ∧ τ'.endFrame b = τ.endFrame b := fun b => by
    simp only [Diagram.TailSystem.endOn, Diagram.TailSystem.endLead, Diagram.TailSystem.endCont,
      Diagram.TailSystem.endFrame]
    rw [show (withCoupon D c f).graph.legOf b = D.graph.legOf b from rfl]
    cases D.graph.legOf b <;> exact ⟨rfl, rfl, rfl, rfl⟩
  constructor <;> funext δ r s
  · show τ'.cutPath δ r (τ'.cutParam r s) = τ.cutPath δ r (τ.cutParam r s)
    simp only [Diagram.TailSystem.cutPath, Diagram.TailSystem.cutParam, h]
    rfl
  · show τ'.cutFramePath δ r (τ'.cutParam r s) = τ.cutFramePath δ r (τ.cutParam r s)
    simp only [Diagram.TailSystem.cutFramePath, Diagram.TailSystem.cutParam, h]
    rfl

/-- A cutting of the diagram as one of the changed diagram. -/
def cuttingWithCoupon (X : D.Cutting) : (withCoupon D c f).Cutting where
  tails c' := tailWithCoupon (X.tails c')
  order := X.order
  bottom := X.bottom
  diagram := X.diagram
  isFanClear := ⟨X.isFanClear.strand_notMem, X.isFanClear.disjoint, X.isFanClear.injOn⟩
  isMonotone := X.isMonotone
  column_eq := X.column_eq
  isRightFooted := X.isRightFooted
  isFootOrder := X.isFootOrder
  isCut := by
    obtain ⟨h₁, h₂⟩ := cutStrand_tailWithCoupon c f X.tails
    refine ⟨X.isCut.pts_eq, ?_⟩
    rw [h₁, h₂]
    exact X.isCut.exists_width
  colWord_bottom := X.colWord_bottom.trans (congrArg (A.colWord ++ ·)
    ((D.footWords_eq_flatten _).trans
      ((withCoupon D c f).footWords_eq_flatten X.order).symm))

end Tails

section Value

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type w'} [Fintype ι]
  {c} {g : ι → (D.graph.baseColour D.colouring.ribbon c false ⟶
    D.graph.baseColour D.colouring.ribbon c true)} {t : ι → k}

omit [RightRigidCategory C] [BraidedCategory C] in
/-- Linearity of whiskering between compositions. -/
theorem sum_smul_whisker_eq_zero {P Q R S W P' Q' : C} {L : P ⟶ W ⊗ Q} {M : Q ⟶ P'}
    {N : Q' ⟶ R} {T : W ⊗ R ⟶ S} {h : ι → (P' ⟶ Q')} {t : ι → k}
    (h0 : ∑ a, t a • h a = 0) : ∑ a, t a • (L ≫ W ◁ (M ≫ h a ≫ N) ≫ T) = 0 := by
  trans L ≫ W ◁ (M ≫ (∑ a, t a • h a) ≫ N) ≫ T
  · simp [whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  · rw [h0]
    simp

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [Fintype ι] in
theorem plugs_congr {p q : ∀ c, 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj (D.footWord c)} :
    ∀ {σ : List (Fin D.graph.coupons)}, (∀ c ∈ σ, p c = q c) → D.plugs p σ = D.plugs q σ
  | [], _ => rfl
  | c :: σ, h => by
    show _ ≫ (p c ⊗ₘ D.plugs p σ) ≫ _ = _ ≫ (q c ⊗ₘ D.plugs q σ) ≫ _
    rw [h c List.mem_cons_self, plugs_congr fun c hc => h c (List.mem_cons_of_mem _ hc)]

omit [BraidedCategory C] in
/-- The product of the plugs is linear in the plug of a coupon which occurs once. -/
theorem sum_smul_plugs_eq_zero
    {p : ι → ∀ c, 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj (D.footWord c)}
    (hp : ∀ a a' c', c' ≠ c → p a c' = p a' c') (h0 : ∑ a, t a • p a c = 0) :
    ∀ {σ : List (Fin D.graph.coupons)}, σ.Nodup → c ∈ σ → ∑ a, t a • D.plugs (p a) σ = 0
  | [], _, h => absurd h List.not_mem_nil
  | d :: σ, hσ, hc => by
    cases isEmpty_or_nonempty ι
    · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
    obtain ⟨a₀⟩ := ‹Nonempty ι›
    obtain ⟨hd, hσ⟩ := List.nodup_cons.1 hσ
    simp only [Diagram.plugs, MonoidalCategory.tensorHom_def]
    by_cases hdc : d = c
    · subst hdc
      have e : ∀ a, D.plugs (p a) σ = D.plugs (p a₀) σ := fun a =>
        plugs_congr D fun c' hc' => hp a a₀ c' fun e => hd (e ▸ hc')
      have : ∑ a, t a • ((λ_ (𝟙_ C)).inv ≫ (p a d ▷ 𝟙_ C ≫ _ ◁ D.plugs (p a₀) σ) ≫
          (appIso TangleB.RibbonCat.signedObj (D.footWord d) (D.footWords σ)).inv) =
        (λ_ (𝟙_ C)).inv ≫ ((∑ a, t a • p a d) ▷ 𝟙_ C ≫ _ ◁ D.plugs (p a₀) σ) ≫
          (appIso TangleB.RibbonCat.signedObj (D.footWord d) (D.footWords σ)).inv := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [e]
      refine this.trans ?_
      rw [h0]
      simp
      rfl
    · have ih := sum_smul_plugs_eq_zero hp h0 hσ
        ((List.mem_cons.1 hc).resolve_left (Ne.symm hdc))
      have e : ∀ a, p a d = p a₀ d := fun a => hp a a₀ d hdc
      have : ∑ a, t a • ((λ_ (𝟙_ C)).inv ≫ (p a₀ d ▷ 𝟙_ C ≫ _ ◁ D.plugs (p a) σ) ≫
          (appIso TangleB.RibbonCat.signedObj (D.footWord d) (D.footWords σ)).inv) =
        (λ_ (𝟙_ C)).inv ≫ (p a₀ d ▷ 𝟙_ C ≫ _ ◁ ∑ a, t a • D.plugs (p a) σ) ≫
          (appIso TangleB.RibbonCat.signedObj (D.footWord d) (D.footWords σ)).inv := by
        simp [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [e]
      refine this.trans ?_
      rw [ih]
      simp
      rfl

omit [BraidedCategory C] [Fintype ι] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- The product of the plugs does not see the colours of the coupons. -/
theorem plugs_withCoupon (f : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true)
    (p : ∀ c, 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj (D.footWord c)) :
    ∀ σ : List (Fin D.graph.coupons),
      (⟨(withCoupon D c f).footWords σ, (withCoupon D c f).plugs p σ⟩ :
          Σ l : List (C × Bool), 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj l) =
        ⟨D.footWords σ, D.plugs p σ⟩
  | [] => rfl
  | c' :: σ => congrArg (fun z : Σ l : List (C × Bool),
        𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj l =>
      (⟨D.footWord c' ++ z.1, (λ_ (𝟙_ C)).inv ≫ (p c' ⊗ₘ z.2) ≫
          (appIso TangleB.RibbonCat.signedObj (D.footWord c') z.1).inv⟩ :
        Σ l : List (C × Bool), 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj l))
      (plugs_withCoupon f p σ)

omit [BraidedCategory C] [Fintype ι] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- Insertions of equal products are equal. -/
theorem insert_congr {a b : List (C × Bool)} {E : C}
    {T : listObj TangleB.RibbonCat.signedObj b ⟶ E}
    {z z' : Σ l : List (C × Bool), 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj l} (h : z = z')
    (e : a ++ z.1 = b) (e' : a ++ z'.1 = b) :
    listObj TangleB.RibbonCat.signedObj a ◁ z.2 ≫
        (appIso TangleB.RibbonCat.signedObj a z.1).inv ≫
          (castIso TangleB.RibbonCat.signedObj e).hom ≫ T =
      listObj TangleB.RibbonCat.signedObj a ◁ z'.2 ≫
        (appIso TangleB.RibbonCat.signedObj a z'.1).inv ≫
          (castIso TangleB.RibbonCat.signedObj e').hom ≫ T := by
  subst h
  rfl

variable (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
  (hg : ∑ a, t a • g a = 0)

include hg in
/-- **The value of a diagram without annuli is linear in a coupon.** -/
theorem sum_smul_val_withCoupon_eq_zero (hD : ∀ r, D.graph.annular r = false) :
    ∑ a, t a • (withCoupon D c (g a)).val hθ hA hB = 0 := by
  obtain ⟨X⟩ : Nonempty D.Cutting := D.nonempty_cutting
  have e := fun a => Diagram.val_eq_cutting_val hθ (D := withCoupon D c (g a)) hD hA hB
    (cuttingWithCoupon c (g a) X)
  simp only [e, Diagram.Cutting.val_eq]
  let q : ι → ∀ c', 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj (D.footWord c') :=
    fun a c' => (withCoupon D c (g a)).plug θ c'
  have h0 : ∑ a, t a • q a c = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (t a • ·) ?_)
      (sum_smul_whisker_eq_zero (L := (wordPairing θ (D.baseWord c false)).coevaluation')
        (M := (tensorListIso TangleB.RibbonCat.signedObj (flipWord (D.baseWord c false))).inv ≫
          eqToHom (congrArg tensorList (D.map_signedObj_flipWord_baseWord c)))
        (N := eqToHom (congrArg tensorList (D.map_signedObj_baseWord_true c).symm) ≫
          (tensorListIso TangleB.RibbonCat.signedObj (D.baseWord c true)).hom)
        (T := (appIso TangleB.RibbonCat.signedObj (D.baseWord c false).reverse
          (D.baseWord c true)).inv) hg)
    show (withCoupon D c (g a)).plug θ c = _
    unfold Diagram.plug Diagram.couponHom
    rw [coupon_withCoupon_self, Category.assoc]
    rfl
  have hp : ∀ a a' c', c' ≠ c → q a c' = q a' c' := fun a a' c' h => by
    simp only [q, Diagram.plug, Diagram.couponHom, coupon_withCoupon_ne D c _ h]
    rfl
  have key : ∑ a, t a • D.plugs (q a) X.order = 0 :=
    sum_smul_plugs_eq_zero D hp h0 X.order_nodup (X.isFootOrder.1 c)
  have key' := sum_smul_whisker_eq_zero (L := A.evalObjIso.hom ≫ (ρ_ _).inv)
    (M := 𝟙 (𝟙_ C)) (N := 𝟙 (listObj TangleB.RibbonCat.signedObj (D.footWords X.order)))
    (T := (appIso TangleB.RibbonCat.signedObj A.colWord (D.footWords X.order)).inv ≫
      (castIso TangleB.RibbonCat.signedObj X.colWord_bottom.symm).hom ≫
        X.bottom.evalObjIso.inv ≫ X.diagram.freeVal hθ X.isCut.coupons_eq_zero
          (X.isCut.isCentred hA) hB) key
  simp only [Category.id_comp, Category.comp_id, Category.assoc] at key'
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (t a • ·) ?_) key'
  unfold Diagram.plugInsert
  simp only [Category.assoc]
  exact congrArg (fun T => A.evalObjIso.hom ≫ (ρ_ _).inv ≫ T)
    (insert_congr (plugs_withCoupon D (g a) (q a) X.order) _ _)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A coupon of the diagram after the erasure of a mark, before it. -/
theorem exists_coupon_of_isErasure {Y Z : Diagram A B} {m : Fin Y.graph.coupons} {x₀ x₁ : ℝ}
    (h : Y.IsErasure m x₀ x₁ Z) (d : Fin Z.graph.coupons) :
    ∃ d', d' ≠ m ∧ unitSquare.domRestrict (Y.plaque d') = unitSquare.domRestrict (Z.plaque d) ∧
      Arrow.mk (Y.colouring.coupon d') = Arrow.mk (Z.colouring.coupon d) := by
  obtain ⟨⟨d', e⟩, hne⟩ := h.coupons.subset ⟨d, rfl⟩
  refine ⟨d', ?_, congrArg Prod.fst e, congrArg Prod.snd e⟩
  rintro rfl
  exact hne e.symm

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The erasure of a mark, another coupon being recoloured before and after it. -/
theorem isErasure_withCoupon {Y Z : Diagram A B} {m : Fin Y.graph.coupons} {x₀ x₁ : ℝ}
    (h : Y.IsErasure m x₀ x₁ Z) {d : Fin Z.graph.coupons} {d' : Fin Y.graph.coupons}
    (hne : d' ≠ m)
    (hpl : unitSquare.domRestrict (Y.plaque d') = unitSquare.domRestrict (Z.plaque d))
    {φ : Z.graph.baseColour Z.colouring.ribbon d false ⟶
      Z.graph.baseColour Z.colouring.ribbon d true}
    {φ' : Y.graph.baseColour Y.colouring.ribbon d' false ⟶
      Y.graph.baseColour Y.colouring.ribbon d' true} (hφ : Arrow.mk φ' = Arrow.mk φ) :
    (withCoupon Y d' φ').IsErasure m x₀ x₁ (withCoupon Z d φ) where
  mark := ⟨h.mark.mem₀, h.mark.mem₁, h.mark.exists_legs, by
    rw [coupon_withCoupon_ne Y d' φ' (Ne.symm hne)]
    exact h.mark.identity⟩
  coupons := by
    rw [figure_snd_withCoupon, figure_snd_withCoupon, hpl, hφ, h.coupons]
    have hm : recolourSquare (range (unitSquare.domRestrict (Z.plaque d))) (Arrow.mk φ)
        (unitSquare.domRestrict (Y.plaque m), Arrow.mk (Y.colouring.coupon m)) =
          (unitSquare.domRestrict (Y.plaque m), Arrow.mk (Y.colouring.coupon m)) :=
      if_neg fun e => hne (eq_of_range_plaque_eq Y (e.trans (congrArg range hpl.symm))).symm
    rw [image_sdiff_of_injOn, image_singleton, hm]
    · show _ = _ \ {(unitSquare.domRestrict (Y.plaque m), _)}
      rw [coupon_withCoupon_ne Y d' φ' (Ne.symm hne)]
      rfl
    · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ e
      have e₁ := congrArg Prod.fst e
      rw [recolourSquare_fst, recolourSquare_fst] at e₁
      obtain rfl := eq_of_range_plaque_eq Y (congrArg range e₁)
      rfl
    · exact singleton_subset_iff.2 ⟨m, rfl⟩
  ribbons := h.ribbons
  chord_mem := h.chord_mem
  front := h.front

include hg in
/-- **The value of a diagram is linear in a coupon.** -/
theorem sum_smul_presentedVal_withCoupon_eq_zero :
    ∑ a, t a • (withCoupon D c (g a)).presentedVal hθ hA hB = 0 := by
  obtain ⟨W, hW⟩ := D.exists_presents
  suffices key : ∀ {E : Diagram A B}, ReflTransGen (Diagram.ErasesIn univ) W E →
      ∀ (d : Fin E.graph.coupons) (f : ι → (E.graph.baseColour E.colouring.ribbon d false ⟶
        E.graph.baseColour E.colouring.ribbon d true)), ∑ a, t a • f a = 0 →
      ∃ (cW : Fin W.graph.coupons) (fW : ι → (W.graph.baseColour W.colouring.ribbon cW false ⟶
          W.graph.baseColour W.colouring.ribbon cW true)),
        ∑ a, t a • fW a = 0 ∧ ∀ a, ReflTransGen (Diagram.ErasesIn univ)
          (withCoupon W cW (fW a)) (withCoupon E d (f a)) by
    obtain ⟨cW, fW, h0, hchain⟩ := key hW.2 c g hg
    rw [← sum_smul_val_withCoupon_eq_zero W hθ hA hB h0 hW.1]
    exact Finset.sum_congr rfl fun a _ => congrArg (t a • ·)
      (Diagram.presentedVal_eq_of_presents hθ hA hB ⟨hW.1, hchain a⟩)
  intro E hE
  induction hE with
  | refl => exact fun d f hf => ⟨d, f, hf, fun _ => .refl⟩
  | @tail Y Z _ hYZ ih =>
    intro d f hf
    obtain ⟨m, x₀, x₁, hm, -⟩ := hYZ
    obtain ⟨d', hne, hpl, harr⟩ := exists_coupon_of_isErasure hm d
    obtain ⟨f', hf', hlin⟩ := exists_castFamily (k := k) harr f
    obtain ⟨cW, fW, h0, hchain⟩ := ih d' f' (hlin t hf)
    exact ⟨cW, fW, h0, fun a => (hchain a).tail
      ⟨m, x₀, x₁, isErasure_withCoupon hm hne hpl (hf' a), subset_univ _⟩⟩

end Value

end DefectTQFT.RT

end
