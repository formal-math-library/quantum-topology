/-
The value of a ribbon diagram is linear in the colour of each coupon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.EvalLaws.RecolourValue
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The colour of a coupon

A diagram with another colour at one coupon has cuttings along the same tails, with the same class
of cut diagrams, and only the plug of that coupon changes.  Erasing marks commutes with the change
of the colour, so the value of every diagram is linear in the colour.

## Main definitions

* `SkeinStructure.GraphBasis.CouponSpace`, `SkeinStructure.GraphBasis.updateCoupon`: the morphisms
  that can colour a coupon and the diagram with such a colour there.

## Main results

* `SkeinStructure.GraphBasis.isLinearMap_presentedVal_updateCoupon`: linearity of the value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Relation Autonomous TangleB.RibbonCat

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- The morphisms that can colour a coupon of a diagram. -/
abbrev CouponSpace (c : Fin D.graph.coupons) : Type v :=
  D.graph.baseColour D.colouring.ribbon c false ⟶ D.graph.baseColour D.colouring.ribbon c true

/-- A point of a face has the colour of the ribbon that ends there. -/
theorem mem_pts_ribbon (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then B else A).pts) {b : Fin D.graph.ribbons × Bool}
    (hb : D.graph.IsFree b) (hs : D.strand b.1 (level b.2) = (a.1.1, a.1.2, level top)) :
    (a.1, a.2.1, D.colouring.ribbon b.1, a.2.2.2) ∈ (if top then B else A).pts := by
  obtain ⟨top', a', ha', hcol, -, hend⟩ := D.free_end b hb
  have e := hend.1.symm.trans hs
  simp only [Prod.mk.injEq] at e
  have htop : top' = top := by cases top' <;> cases top <;> simp_all [level]
  subst htop
  obtain rfl : a' = a :=
    (if top' then B else A).position_injective a' ha' a ha (Prod.ext e.1 e.2.1)
  rw [hcol]
  exact ha

open Classical in
/-- The diagram with the colour `x` at the coupon `c`. -/
def updateCoupon (c : Fin D.graph.coupons) (x : CouponSpace D c) : Diagram A B :=
  D.recolour ⟨D.colouring.ribbon, Function.update D.colouring.coupon c x⟩
    (fun _ a ha => ⟨a, ha, rfl⟩) fun top _ ha _ hb hs => mem_pts_ribbon D top ha hb hs

/-- The squares of the diagram, with their colours, are kept away from the coupon. -/
theorem figure_snd_updateCoupon (c : Fin D.graph.coupons) (x : CouponSpace D c) :
    (updateCoupon D c x).figure.2 =
      {w ∈ D.figure.2 | w.1 ≠ unitSquare.domRestrict (D.plaque c)} ∪
        {(unitSquare.domRestrict (D.plaque c), Arrow.mk x)} := by
  classical
  have hne : ∀ d, d ≠ c →
      unitSquare.domRestrict (D.plaque d) ≠ unitSquare.domRestrict (D.plaque c) := fun d hd e =>
    hd (D.plaque_injective d c _ _ ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      (congrFun e ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)).1
  refine Set.ext fun w => ⟨?_, ?_⟩
  · suffices key : ∀ d : Fin D.graph.coupons, (unitSquare.domRestrict (D.plaque d),
        Arrow.mk (Function.update D.colouring.coupon c x d)) ∈
          {w ∈ D.figure.2 | w.1 ≠ unitSquare.domRestrict (D.plaque c)} ∪
            {(unitSquare.domRestrict (D.plaque c), Arrow.mk x)} by
      rintro ⟨d, rfl⟩
      exact key d
    intro d
    rcases eq_or_ne d c with rfl | hd
    · exact Or.inr (Prod.ext rfl (congrArg (fun f => Arrow.mk f) (Function.update_self d x _)))
    · exact Or.inl ⟨⟨d, Prod.ext rfl (congrArg (fun f => Arrow.mk f)
        (Function.update_of_ne hd x D.colouring.coupon)).symm⟩, hne d hd⟩
  · rintro (⟨⟨d, rfl⟩, hd⟩ | rfl)
    · have hd' : d ≠ c := by
        rintro rfl
        exact hd rfl
      exact ⟨d, Prod.ext rfl (congrArg Arrow.mk (Function.update_of_ne hd' ..))⟩
    · exact ⟨c, Prod.ext rfl (congrArg Arrow.mk (Function.update_self ..))⟩

/-- **Erasing marks commutes with the change of a colour.** -/
theorem exists_erases_updateCoupon {W : Diagram A B} (h : ReflTransGen (Diagram.ErasesIn univ) W D)
    (c : Fin D.graph.coupons) :
    ∃ (d : Fin W.graph.coupons)
      (e : W.graph.baseColour W.colouring.ribbon d false =
        D.graph.baseColour D.colouring.ribbon c false)
      (e' : D.graph.baseColour D.colouring.ribbon c true =
        W.graph.baseColour W.colouring.ribbon d true),
      ∀ x, ReflTransGen (Diagram.ErasesIn univ)
        (updateCoupon W d (eqToHom e ≫ x ≫ eqToHom e')) (updateCoupon D c x) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨c, rfl, rfl, fun x => by simpa using ReflTransGen.refl⟩
  | @head W Y hac _ ih =>
    obtain ⟨d, e, e', hx⟩ := ih
    obtain ⟨m, x₀, x₁, her, hsq⟩ := hac
    have hd : (unitSquare.domRestrict (Y.plaque d), Arrow.mk (Y.colouring.coupon d)) ∈
        W.figure.2 \ {(unitSquare.domRestrict (W.plaque m), Arrow.mk (W.colouring.coupon m))} :=
      her.coupons ▸ mem_range_self d
    obtain ⟨⟨d₀, hd₀⟩, hne⟩ := hd
    have hm : d₀ ≠ m := fun e₀ => hne (by rw [← e₀]; exact hd₀.symm)
    simp only [Prod.mk.injEq] at hd₀
    have el : W.graph.baseColour W.colouring.ribbon d₀ false =
        Y.graph.baseColour Y.colouring.ribbon d false := congrArg (fun a : Arrow C => a.left) hd₀.2
    have er : Y.graph.baseColour Y.colouring.ribbon d true =
        W.graph.baseColour W.colouring.ribbon d₀ true :=
      congrArg (fun a : Arrow C => a.right) hd₀.2.symm
    refine ⟨d₀, el.trans e, e'.trans er, fun x => ReflTransGen.head ?_ (hx x)⟩
    set y := eqToHom e ≫ x ≫ eqToHom e'
    have hy : eqToHom (el.trans e) ≫ x ≫ eqToHom (e'.trans er) = eqToHom el ≫ y ≫ eqToHom er := by
      simp [y]
    rw [hy]
    classical
    refine ⟨m, x₀, x₁, ⟨⟨her.mark.mem₀, her.mark.mem₁, her.mark.exists_legs, ?_⟩, ?_,
      her.ribbons, her.chord_mem, her.front⟩, hsq⟩
    · obtain ⟨Z, hZ⟩ := her.mark.identity
      refine ⟨Z, Eq.trans ?_ hZ⟩
      exact congrArg (fun f => Arrow.mk f) (Function.update_of_ne hm.symm _ W.colouring.coupon)
    · have hcol : Arrow.mk ((updateCoupon W d₀ (eqToHom el ≫ y ≫ eqToHom er)).colouring.coupon m) =
          Arrow.mk (W.colouring.coupon m) :=
        congrArg (fun f => Arrow.mk f) (Function.update_of_ne hm.symm _ W.colouring.coupon)
      show (updateCoupon Y d y).figure.2 = (updateCoupon W d₀ _).figure.2 \
        {(unitSquare.domRestrict (W.plaque m), Arrow.mk _)}
      have hA : ∀ {P Q P' Q' : C} (h : P' = P) (h' : Q = Q') (f : P ⟶ Q),
          Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
        intro P Q P' Q' h h' f
        subst h h'
        simp
      rw [hcol, figure_snd_updateCoupon, figure_snd_updateCoupon, her.coupons, hd₀.1, hA el er y]
      have hms : unitSquare.domRestrict (W.plaque m) ≠ unitSquare.domRestrict (Y.plaque d) := by
        rw [← hd₀.1]
        intro e₀
        exact hm (W.plaque_injective d₀ m _ _
          ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
          ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
          (congrFun e₀.symm ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)).1
      ext w
      constructor
      · rintro (⟨⟨hw, hw'⟩, hs⟩ | rfl)
        · exact ⟨Or.inl ⟨hw, hs⟩, hw'⟩
        · exact ⟨Or.inr rfl, fun e₀ => hms (congrArg Prod.fst e₀).symm⟩
      · rintro ⟨⟨hw, hs⟩ | rfl, hw'⟩
        · exact Or.inl ⟨⟨hw, hw'⟩, hs⟩
        · exact Or.inr rfl

section Value

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable (k) in
/-- Composing and tensoring with fixed morphisms is linear. -/
def sandwich {P Z S₁ S₂ S T₁ T₂ T Q : C} (a : P ⟶ Z ⊗ S₁) (i : S₁ ⟶ S₂) (b : S₂ ⟶ S)
    (c : T ⟶ T₂) (j : T₂ ⟶ T₁) (d : Z ⊗ T₁ ⟶ Q) : (S ⟶ T) →ₗ[k] (P ⟶ Q) where
  toFun x := a ≫ Z ◁ (i ≫ b ≫ x ≫ c ≫ j) ≫ d
  map_add' x y := by simp
  map_smul' r x := by simp

variable (k) in
/-- The plug of a coupon as a linear map of its colour. -/
def plugMap (θ : 𝟭 C ≅ 𝟭 C) (c : Fin D.graph.coupons) :
    CouponSpace D c →ₗ[k] (𝟙_ C ⟶ listObj signedObj (D.footWord c)) :=
  sandwich k (wordPairing θ (D.baseWord c false)).coevaluation'
    (tensorListIso signedObj (flipWord (D.baseWord c false))).inv
    (eqToHom (congrArg tensorList (D.map_signedObj_flipWord_baseWord c)))
    (eqToHom (congrArg tensorList (D.map_signedObj_baseWord_true c).symm))
    (tensorListIso signedObj (D.baseWord c true)).hom
    (appIso signedObj (D.baseWord c false).reverse (D.baseWord c true)).inv

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Tensoring between fixed morphisms is linear in each factor. -/
theorem isLinearMap_comp_tensorHom {P X₁ X₂ Y₁ Y₂ Q : C} (a : P ⟶ X₁ ⊗ X₂) (b : Y₁ ⊗ Y₂ ⟶ Q)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    IsLinearMap k (fun x => a ≫ (x ⊗ₘ g) ≫ b) ∧ IsLinearMap k fun y => a ≫ (f ⊗ₘ y) ≫ b := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intros <;> simp [MonoidalCategory.tensorHom_def]

omit [BraidedCategory C] in
open Classical in
/-- Morphisms at the feet tensored are linear in each of them. -/
theorem isLinearMap_plugs_update (p : ∀ d, 𝟙_ C ⟶ listObj signedObj (D.footWord d))
    (c : Fin D.graph.coupons) : ∀ σ : List (Fin D.graph.coupons), σ.Nodup → c ∈ σ →
      IsLinearMap k fun q => D.plugs (Function.update p c q) σ := by
  intro σ
  induction σ with
  | nil => simp
  | cons d σ ih =>
    intro hσ hc
    rw [List.nodup_cons] at hσ
    rcases List.mem_cons.1 hc with rfl | hc'
    · have hfix : ∀ q, D.plugs (Function.update p c q) σ = D.plugs p σ := fun q => by
        have : ∀ τ : List (Fin D.graph.coupons), c ∉ τ →
            D.plugs (Function.update p c q) τ = D.plugs p τ := by
          intro τ hτ
          induction τ with
          | nil => rfl
          | cons e τ ihτ =>
            rw [List.mem_cons, not_or] at hτ
            simp only [Diagram.plugs, ihτ hτ.2, Function.update_of_ne (Ne.symm hτ.1)]
        exact this σ hσ.1
      have e : (fun q => D.plugs (Function.update p c q) (c :: σ)) = fun q => (λ_ (𝟙_ C)).inv ≫
          (q ⊗ₘ D.plugs p σ) ≫ (appIso signedObj (D.footWord c) (D.footWords σ)).inv :=
        funext fun q => by
          rw [Diagram.plugs, hfix, Function.update_self]
          rfl
      rw [e]
      exact (isLinearMap_comp_tensorHom _ _ (p c) _).1
    · have hne : d ≠ c := fun e => hσ.1 (e ▸ hc')
      have e : (fun q => D.plugs (Function.update p c q) (d :: σ)) = fun q => (λ_ (𝟙_ C)).inv ≫
          (p d ⊗ₘ D.plugs (Function.update p c q) σ) ≫
            (appIso signedObj (D.footWord d) (D.footWords σ)).inv :=
        funext fun q => by
          rw [Diagram.plugs, Function.update_of_ne hne]
          rfl
      rw [e]
      exact ((isLinearMap_comp_tensorHom (k := k) _ _ (p d) (D.plugs p σ)).2.mk' _ ∘ₗ
        (ih hσ.2 hc').mk' _).isLinear

variable (hθ : TensorCat.IsRibbon θ)

set_option smartUnfolding false in
/-- The value by cutting is linear in the colour of a coupon. -/
theorem isLinearMap_val_updateCoupon (hA : A.IsCentred) (hB : B.IsCentred)
    (hann : ∀ r, D.graph.annular r = false) (c : Fin D.graph.coupons) :
    IsLinearMap k fun x => (updateCoupon D c x).val hθ hA hB := by
  classical
  obtain ⟨X⟩ := D.nonempty_cutting
  have hc : c ∈ X.order := X.isFootOrder.1 c
  have hσ : X.order.Nodup := X.isFootOrder.2.imp fun {a b} h e => by
    subst e
    have := (X.tails a).halfWidth_pos
    simp only [Diagram.TailSystem.footLeft, Diagram.TailSystem.footRight] at h
    linarith
  obtain ⟨hadd, hsmul⟩ := isLinearMap_plugs_update D (k := k) (D.plug θ) c X.order hσ hc
  set K : (𝟙_ C ⟶ listObj signedObj (D.footWords X.order)) → (A.evalObj ⟶ B.evalObj) := fun P =>
    A.evalObjIso.hom ≫ (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ P ≫
      (appIso signedObj A.colWord (D.footWords X.order)).inv ≫
        (X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB).cval hθ
          (A.colWord ++ D.footWords X.order) B.colWord ≫ B.evalObjIso.inv with hK
  have key : ∀ x, (updateCoupon D c x).val hθ hA hB =
      K (D.plugs (Function.update (D.plug θ) c (plugMap D k θ c x)) X.order) := fun x => by
    let κ : D.graph.Colouring C := ⟨D.colouring.ribbon, Function.update D.colouring.coupon c x⟩
    have hcov : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
        ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1 := fun _ a ha => ⟨a, ha, rfl⟩
    have hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
        D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
        (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts :=
      fun top _ ha _ hb hs => mem_pts_ribbon D top ha hb hs
    show (D.recolour κ hcov hfree).val hθ hA hB = _
    obtain ⟨δ, η, hf, hcls, hcls'⟩ := X.exists_isClassOf_recolour κ hcov hfree hA hB hA hB
    have hcls₂ : ∀ vb vt : List (C × Bool),
        ((X.recolour κ hcov hfree).diagram.tangleClass
          (X.recolour κ hcov hfree).isCut.coupons_eq_zero
            ((X.recolour κ hcov hfree).isCut.isCentred hA) hB).cval hθ vb vt =
        ((X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).tangleClass rfl
          (X.isCut.isCentred hA) hB).cval hθ vb vt := fun vb vt =>
      TangleB.FramedHom.cval_eq_of_isClassOf hθ hcls' (TangleB.FramedHom.isClassOf_mk _ _) vb vt
    have hplug : (D.recolour κ hcov hfree).plug θ =
        Function.update (D.plug θ) c (plugMap D k θ c x) := by
      suffices h : ∀ d : Fin D.graph.coupons,
          plugMap D k θ d (Function.update D.colouring.coupon c x d) =
            Function.update (D.plug θ) c (plugMap D k θ c x) d from funext fun d => h d
      intro d
      rcases eq_or_ne d c with rfl | hd
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hd, Function.update_of_ne hd]
        rfl
    rw [Diagram.val_eq_cutting_val hθ (D := D.recolour κ hcov hfree) hann hA hB
        (X.recolour κ hcov hfree), Diagram.Cutting.val_eq_cval, hcls₂, hK, hcls, hplug]
    rfl
  constructor <;> intros <;> simp [key, hK, hadd, hsmul]

/-- **The value is linear in the colour of a coupon.** -/
theorem isLinearMap_presentedVal_updateCoupon (hA : A.IsCentred) (hB : B.IsCentred)
    (c : Fin D.graph.coupons) :
    IsLinearMap k fun x => (updateCoupon D c x).presentedVal hθ hA hB := by
  obtain ⟨W, hW, hch⟩ := D.exists_presents
  obtain ⟨d, e, e', hx⟩ := exists_erases_updateCoupon D hch c
  obtain ⟨hadd, hsmul⟩ := isLinearMap_val_updateCoupon W (k := k) hθ hA hB hW d
  have key : ∀ x, (updateCoupon D c x).presentedVal hθ hA hB =
      (updateCoupon W d (eqToHom e ≫ x ≫ eqToHom e')).val hθ hA hB := fun x =>
    Diagram.presentedVal_eq_of_presents hθ hA hB ⟨hW, hx x⟩
  constructor <;> intros <;>
    simp [key, hadd, hsmul, Preadditive.add_comp, Preadditive.comp_add]

end Value

end SkeinStructure.GraphBasis

end
