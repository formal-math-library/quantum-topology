/-
The value of a placement of the column of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Compare
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Value
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Column

/-!
# The value of a placement of the column of two fields

A diagram from the lines of `V` and `V'` to the two exits whose curves and rectangles are a
placement of the column has its value, that of the two bare fields joined by the arch of `U`.

## Main results

* `DefectTQFT.FRS.presentedVal_fieldsPlacement`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous MonObj ComonObj
open DefectTQFT.FrobeniusNetwork (planarValue bareField)
open DefectTQFT.FrobeniusNetwork.Standard (up)
open RibbonDiagramB (boundary isCentred_boundary rowEval rowListIso evalObjIso_comp_castIso)
open DefectTQFT.FRS.FieldsColumn
open scoped ContDiff

universe w v u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {U V U' V' : C} (f : (U ⊗ A) ⊗ V ⟶ A) (g : (U' ⊗ A) ⊗ V' ⟶ A)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [FrobeniusObj A] in
/-- The lines of `V` and `V'` stand at the centred feet. -/
theorem pts_valleyBottom_centred :
    (boundary (up V ⊗ up V')).pts = (valleyBottom centredFeet V V').pts := by
  rw [show (boundary (up V ⊗ up V')).pts = _ from IsLaned.boundary_pair V V']
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The word of a boundary read as a product. -/
theorem evalObjIso_pair {X Y : C}
    (w : (boundary (up X ⊗ up Y)).colWord = [(X, true), (Y, true)]) :
    (boundary (up X ⊗ up Y)).evalObjIso ≪≫ castIso signedObj w =
      rowEval (up X ⊗ up Y) ≪≫ whiskerLeftIso X (ρ_ Y).symm := by
  have hR : (rowListIso (up X ⊗ up Y)).hom =
      (X ◁ (ρ_ Y).inv : X ⊗ Y ⟶ X ⊗ (Y ⊗ 𝟙_ C)) := by
    show ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(X, true), (Y, true)]).hom = _
    rw [(tensorListIso_small X Y).2.2.1]
    monoidal
  exact Iso.ext ((evalObjIso_comp_castIso (up X ⊗ up Y)).trans (congrArg (_ ≫ ·) hR))

/-- A placement of the column between any boundary with its points and the exits has the planar
value of the column. -/
theorem planarValue_fieldsPlacement [ExactPairing U U'] {h : (U'ᘁ : C) ⟶ U} {s : k}
    (hη : (TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U' = s • η_ U U')
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hf : f ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (hg : g ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U' V').actRight ≫ g)
    {P : FieldsRibbon → ℝ → ℝ × ℝ × ℝ} {Q Z : Option FieldsCoupon → ℝ → ℝ} {Ψ : Bool → ℝ → ℝ}
    (hP : IsFieldsPlacement P Q Z Ψ) {X : Boundary C} (hX : X.IsCentred)
    (hXp : X.pts = (valleyBottom centredFeet V V').pts)
    (d : Diagram X (boundary (up A ⊗ up A)))
    (hd : d.shape = ⟨fieldsColumnGraph, fieldsColumnColouring A h f g, fun r => P (ribbonAt r),
      fun _ _ => (1, 0, 0), fun c q => (1 / 2, Q (couponAt c) q.1, Z (couponAt c) q.2)⟩) :
    ∃ (e : X.colWord = [(V, true), (V', true)]),
      planarValue hθ d hX (isCentred_boundary _) =
        (castIso signedObj e).hom ≫
          (s • (V ◁ (ρ_ V').hom ≫ fieldArch A (bareField A f) (bareField A g) ≫
            A ◁ (ρ_ A).inv) : V ⊗ (V' ⊗ 𝟙_ C) ⟶ A ⊗ (A ⊗ 𝟙_ C)) ≫
          (castIso signedObj (colWord_exits A)).inv := by
  obtain rfl := Boundary.eq_of_pts_eq hXp
  refine ⟨colWord_valleyBottom _ V V', Eq.trans ?_
    (planarValue_fieldsColumn A centredFeet f g hθ h hη hμΔ hf hg)⟩
  suffices hv : d.presentedVal hθ hX (isCentred_boundary _) =
      (fieldsColumn A centredFeet h f g).presentedVal hθ (isCentred_valleyBottom _ V V')
        (isCentred_boundary _) by
    simp only [planarValue, hv]
  rw [← Diagram.ofShape_eq d _ hd]
  set D := d.ofShape _ hd
  have hsm : ContDiff ℝ ∞ (P (true, .left)) := by
    have := D.strand_contDiff (ribbonAt.symm (true, .left))
    change ContDiff ℝ ∞ (P (ribbonAt _)) at this
    rwa [Equiv.apply_symm_apply] at this
  refine presentedVal_eq_of_stagewise hθ hX (isCentred_boundary _) D
    (fieldsColumn A centredFeet h f g) (fun _ => rfl)
    (fun r => point centredFeet (ribbonAt r)) (fun c => square centredFeet (couponAt c)) rfl
    (fun _ _ => rfl) (fun b hb => ?_) (fun r r' t ht t' ht' hne => ?_)
    (fun r t ht => hP.steep (ribbonAt r) ht) (fun c => Q (couponAt c)) (fun c => Z (couponAt c))
    (fun c x => (rect centredFeet (couponAt c)).1.1 +
      ((rect centredFeet (couponAt c)).1.2 - (rect centredFeet (couponAt c)).1.1) * x)
    (fun c x => ((rect centredFeet (couponAt c)).2.1 +
      ((rect centredFeet (couponAt c)).2.2 - (rect centredFeet (couponAt c)).2.1) * x + 11) / 18)
    (fun c => ⟨hP.isUprightBox (couponAt c), ?_⟩)
    (fun c c' hne q hq q' hq' => hP.apart_boxes (fun e => hne (couponAt.injective e)) hq hq')
    (fun r c t ht q hq => ?_)
  · obtain ⟨r, e⟩ := b
    have hm := (isFree_fieldsColumn (r, e)).1 hb
    show point centredFeet (ribbonAt r) (level e) = P (ribbonAt r) (level e)
    generalize ribbonAt r = p at hm
    obtain ⟨f1, f2, f3, f4⟩ := hP.free_ends
    simp only [freeEnds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [point_end]
    · simp only [level, if_false, Bool.false_eq_true, (pos_outer_start centredFeet).1, f1]
      norm_num [height, span, centredFeet]
    · simp only [level, if_false, Bool.false_eq_true, (pos_outer_start centredFeet).2, f2]
      norm_num [height, span, centredFeet]
    all_goals
      rw [pos_exit]
      norm_num [level, f3, f4, height, span, capHalfStart]
  · exact hP.apart_ribbons hsm _ _ ht ht' fun e => hne (by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (ribbonAt.injective e1) e2)
  · obtain ⟨-, h1, -, -, h2, -⟩ := rect_bounds centredFeet (couponAt c)
    refine ⟨fun _ => rfl, ⟨by fun_prop, by fun_prop⟩,
      fun x _ => (sub_pos.2 h1).trans_eq
        ((((hasDerivAt_id' x).const_mul _).const_add _).deriv.trans (mul_one _)).symm,
      fun x _ => ?_⟩
    refine lt_of_lt_of_eq ?_ ((((hasDerivAt_id' x).const_mul _).const_add _).add_const
      (11 : ℝ) |>.div_const (18 : ℝ)).deriv.symm
    rw [_root_.mul_one]
    exact div_pos (sub_pos.2 h2) (by norm_num)
  · refine (hP.apart_ribbon_box (ribbonAt r) (couponAt c) ht hq).imp_left ?_
    rintro ⟨e, top, hm, h1, h2⟩
    exact ⟨e, top, List.mem_map.2 ⟨(ribbonAt r, e), hm,
      Prod.ext (ribbonAt.symm_apply_apply r) rfl⟩, h1, h2⟩

/-- **The value of a placement of the column of two fields.** -/
theorem presentedVal_fieldsPlacement [ExactPairing U U'] {h : (U'ᘁ : C) ⟶ U} {s : k}
    (hη : (TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U' = s • η_ U U')
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hf : f ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (hg : g ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U' V').actRight ≫ g)
    {P : FieldsRibbon → ℝ → ℝ × ℝ × ℝ} {Q Z : Option FieldsCoupon → ℝ → ℝ} {Ψ : Bool → ℝ → ℝ}
    (hP : IsFieldsPlacement P Q Z Ψ)
    (d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)))
    (hd : d.shape = ⟨fieldsColumnGraph, fieldsColumnColouring A h f g, fun r => P (ribbonAt r),
      fun _ _ => (1, 0, 0), fun c q => (1 / 2, Q (couponAt c) q.1, Z (couponAt c) q.2)⟩) :
    d.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      s • ((rowEval (up V ⊗ up V')).hom ≫ fieldArch A (bareField A f) (bareField A g) ≫
        (rowEval (up A ⊗ up A)).inv) := by
  obtain ⟨e, hv⟩ := planarValue_fieldsPlacement A f g hθ hη hμΔ hf hg hP (isCentred_boundary _)
    pts_valleyBottom_centred d hd
  have hval : d.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (boundary (up V ⊗ up V')).evalObjIso.hom ≫
        planarValue hθ d (isCentred_boundary _) (isCentred_boundary _) ≫
          (boundary (up A ⊗ up A)).evalObjIso.inv := by
    simp [planarValue]
  rw [hval, hv]
  have key : ∀ {P a b b' a' Q c d : C} (p : P ≅ a) (e₀ : a ≅ b) (r : P ≅ c) (t : c ≅ b)
      (φ : b ⟶ b') (e₁ : a' ≅ b') (q : Q ≅ a') (t' : d ≅ b') (r' : Q ≅ d),
      p ≪≫ e₀ = r ≪≫ t → q ≪≫ e₁ = r' ≪≫ t' →
        p.hom ≫ (e₀.hom ≫ φ ≫ e₁.inv) ≫ q.inv = r.hom ≫ (t.hom ≫ φ ≫ t'.inv) ≫ r'.inv := by
    intro P a b b' a' Q c d p e₀ r t φ e₁ q t' r' h₀ h₁
    have h₀' : p.hom ≫ e₀.hom = r.hom ≫ t.hom := congrArg Iso.hom h₀
    have h₁' : e₁.inv ≫ q.inv = t'.inv ≫ r'.inv := congrArg Iso.inv h₁
    simp only [Category.assoc, h₁']
    rw [reassoc_of% h₀']
  refine (key _ _ _ _ _ _ _ _ _ (evalObjIso_pair e) (evalObjIso_pair (colWord_exits A))).trans ?_
  have cancel : ∀ {R Q : C} (r : R ⟶ V ⊗ V') (φ : V ⊗ V' ⟶ A ⊗ A) (r' : A ⊗ A ⟶ Q),
      r ≫ ((whiskerLeftIso V (ρ_ V').symm).hom ≫ (s • (V ◁ (ρ_ V').hom ≫ φ ≫ A ◁ (ρ_ A).inv)) ≫
        (whiskerLeftIso A (ρ_ A).symm).inv) ≫ r' = s • (r ≫ φ ≫ r') := by
    intro R Q r φ r'
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, -MonoidalCategory.whiskerLeft_rightUnitor,
      -MonoidalCategory.whiskerLeft_rightUnitor_inv, ← MonoidalCategory.whiskerLeft_comp]
  exact cancel _ _ _

end DefectTQFT.FRS

end
