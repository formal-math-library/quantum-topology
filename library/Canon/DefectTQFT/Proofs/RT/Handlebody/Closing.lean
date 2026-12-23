/-
Forms on powers of the coend as functionals on the state space of the standard surface.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Sphere
import Canon.DefectTQFT.Proofs.RT.Handlebody.Legs
import Canon.Lemmas.AGS.CoendExistence
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# Closing the fillings by the outside of the handlebody

Every form on `F ^ (g + 1)` is the nested linking pairing with an invariant of the opposite power,
and every such invariant is a coupon followed by the legs, since one leg of the coend splits. So
the form is, up to a common scalar, a functional on the state space of the standard surface.

## Main results

* `DefectTQFT.HandlebodyModel.exists_closing`: the functional of a form.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
open DGGPR DGGPR.Spanning RibbonGraphB
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The row of the linking feet does not see the colours round the holes. -/
theorem labelRow_linkRow (X X' Y : ℕ → C) : ∀ n,
    labelRow (footColour X Y) (linkRow n) = labelRow (footColour X' Y) (linkRow n)
  | 0 => rfl
  | n + 1 => by
    change FreeMonoidalCategory.tensor _ (labelRow (footColour X Y) (linkRow n)) = _
    rw [labelRow_linkRow X X' Y n]
    rfl

/-- The object of the linking feet does not see the colours round the holes. -/
theorem labelObj_linkRow (X X' Y : ℕ → C) (n : ℕ) :
    labelObj (footColour X Y) (linkRow n) = labelObj (footColour X' Y) (linkRow n) :=
  congrArg RibbonDiagramB.obj (labelRow_linkRow X X' Y n)

variable {F : C} (i : ∀ Z : C, (Zᘁ : C) ⊗ Z ⟶ F)

/-- Nor do the legs on the linking feet. -/
theorem eqToHom_comp_linkLegs (X X' Y : ℕ → C) : ∀ n,
    eqToHom (labelObj_linkRow X X' Y n) ≫ linkLegs X' Y i n = linkLegs X Y i n
  | 0 => (Category.comp_id _).trans (eqToHom_refl _ _)
  | n + 1 => by
    have key : ∀ {A L L' : C} (h : L = L') (a : A ⟶ F) (l : L' ⟶ nestedPower F n)
        (l₀ : L ⟶ nestedPower F n) (_ : eqToHom h ≫ l = l₀),
        eqToHom (congrArg (fun M => A ⊗ M) h) ≫ (a ⊗ₘ l) = a ⊗ₘ l₀ := by
      rintro A L _ rfl a l _ rfl
      simp
    exact key (labelObj_linkRow X X' Y n) _ _ _ (eqToHom_comp_linkLegs X X' Y n)

/-- A section of one leg gives coupons with every invariant of the opposite power. -/
theorem exists_linkLegs_section {G : C} {s : F ⟶ (Gᘁ : C) ⊗ G} (hs : s ≫ i G = 𝟙 F) : ∀ n,
    ∃ t : nestedPower F n ⟶ labelObj (footColour (fun _ => 𝟙_ C) fun _ => G) (linkRow n),
      t ≫ linkLegs (fun _ => 𝟙_ C) (fun _ => G) i n = 𝟙 (nestedPower F n)
  | 0 => ⟨𝟙 (𝟙_ C), Category.id_comp _⟩
  | n + 1 => by
    obtain ⟨t, ht⟩ := exists_linkLegs_section hs n
    exact ⟨s ⊗ₘ t, (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (fun a b => a ⊗ₘ b) hs ht).trans (id_tensorHom_id _ _))⟩

/-- Equal boundaries and rows give equal coupons. -/
theorem arrow_comparison_congr {B B' : Boundary C} {R R' : FreeMonoidalCategory (C × Bool)}
    (hB : B = B') (hR : R = R') (e : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (e' : B'.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R') {P Q : C} (h : Q = P)
    (f : P ⟶ RibbonDiagramB.obj R) :
    Arrow.mk (eqToHom h ≫ f ≫ (rowComparison B R e).inv) =
      Arrow.mk (eqToHom h ≫ (f ≫ eqToHom (congrArg RibbonDiagramB.obj hR)) ≫
        (rowComparison B' R' e').inv) := by
  subst hB hR
  simp

/-- The linking part of the tower does not see the colours round the holes. -/
theorem linkingFigure_congr (X X' Y : ℕ → C) (g : ℕ)
    (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    linkingFigure X' Y g (f ≫ eqToHom (labelObj_linkRow X X' Y (g + 1))) =
      linkingFigure X Y g f := by
  have hpt : ∀ x ∈ labels (linkRow (g + 1)), footColour X Y x = footColour X' Y x := by
    rintro ⟨k, j⟩ hx
    rcases (labels_linkRow_mem.1 hx).1 with rfl | rfl <;> rfl
  have hseg : ∀ (p : HoleFoot → ℝ) (a b : ℝ),
      (⨆ x ∈ labels (linkRow (g + 1)), segFigure (footColour X' Y) x (p x) a b) =
        ⨆ x ∈ labels (linkRow (g + 1)), segFigure (footColour X Y) x (p x) a b := fun p a b =>
    iSup_congr fun x => iSup_congr fun hx => by simp [segFigure, hpt x hx]
  have hB : linkBoundary g (footColour X Y) = linkBoundary g (footColour X' Y) := by
    have e : (linkBoundary g (footColour X Y)).pts = (linkBoundary g (footColour X' Y)).pts :=
      Set.image_congr fun x hx => by simp [footPoint, hpt x hx]
    revert e
    generalize linkBoundary g (footColour X Y) = A
    generalize linkBoundary g (footColour X' Y) = B
    rintro e
    cases A; cases B; cases e; rfl
  have halone : ∀ Z : ℕ → C, (linkArchesAlone Z Y g).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (capCurve g .back j) (fun _ => (1, 0, 0)) (outward false)
          (Y j)) := fun Z =>
    (figure_capData Z Y g (k := .back) (L := labels (linkRow (g + 1))) (l := [])
      _ _ _ _ _ _ _).trans (by simp [footColour])
  have hcurve : ∀ γ : HoleFoot → ℝ → ℝ × ℝ × ℝ,
      (⨆ x ∈ labels (linkRow (g + 1)), curveFigure (γ x) (fun _ => (1, 0, 0))
        (outward (footColour X' Y x).2) (footColour X' Y x).1) =
      ⨆ x ∈ labels (linkRow (g + 1)), curveFigure (γ x) (fun _ => (1, 0, 0))
        (outward (footColour X Y x).2) (footColour X Y x).1 := fun γ =>
    iSup_congr fun x => iSup_congr fun hx => by rw [hpt x hx]
  have eA : ∀ Z : ℕ → C, (linkBoundary g (footColour Z Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour Z Y) (linkRow (g + 1))) := fun Z =>
    map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
      ((pairwise_linkRow le_rfl).imp fun h => by linarith)
  have hcoupon : ∀ (Z : ℕ → C) (f : 𝟙_ C ⟶ labelObj (footColour Z Y) (linkRow (g + 1))),
      (linkCoupon g (footColour Z Y) f).figure =
        (⨆ x ∈ labels (linkRow (g + 1)),
          segFigure (footColour Z Y) x (2 * startPlace g x) (1 / 3 + 1 / 3) 1) ⊔
        (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, 1 / (2 * (3 * (g : ℝ) + 6)), 1 / 3)
          (3 / (2 * (3 * g + 6))) (1 / 3)), Arrow.mk (eqToHom Boundary.evalObj_empty ≫ f ≫
            (rowComparison (linkBoundary g (footColour Z Y)) _ (eA Z)).inv))}) := fun Z f =>
    figure_windowCoupon (footColour Z Y) _ (pointList_of_pts rfl (fun _ => Iff.rfl)
      ((pairwise_linkRow (g := g) le_rfl).imp fun h => by linarith)) _ _ _ _ _ _ _ _
  unfold linkingFigure
  rw [hcoupon, hcoupon, halone, halone, hseg,
    (arrow_comparison_congr hB (labelRow_linkRow X X' Y (g + 1)) (eA X) (eA X')
      Boundary.evalObj_empty f)]
  simp only [restLanes, slideLanes, figure_stepLanes, hcurve]

variable [BraidedCategory C]

/-- **The legs on the feet round the holes are the legs on the pairs of feet.** -/
theorem exists_holeLegs_eq (F : CoendAlgebra C) (X Y : ℕ → C) : ∀ n,
    ∃ (h : (pairRow fun j : Fin n => X j).map endColour =
        RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow n)))
      (hF : GluingPattern.tensorPow F.X n =
        Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n),
      eqToHom (congrArg RibbonGraphB.tensorList h) ≫
          (RibbonDiagramB.rowIso (labelRow (footColour X Y) (holeRow n))).hom ≫
            holeLegs X Y (fun Z => F.ι Z) n ≫ eqToHom hF = pairLegs F n fun j => X j
  | 0 => ⟨rfl, rfl, by
      exact (by simp : 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C))⟩
  | n + 1 => by
    obtain ⟨h, hF, ih⟩ := exists_holeLegs_eq F X Y n
    set a := labelRow (footColour X Y) (holeRow n)
    have hp : RibbonDiagramB.endObjs (labelRow (footColour X Y) (holePair n)) =
        [(X n, false), (X n, true)].map endColour := rfl
    have h' : (pairRow fun j : Fin (n + 1) => X j).map endColour =
        RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (n + 1))) :=
      ((congrArg (List.map endColour) (pairRow_succ _)).trans List.map_append).trans
        (congrArg₂ (· ++ ·) h hp.symm)
    refine ⟨h', congrArg (fun M : C => M ⊗ F.X) hF, ?_⟩
    have key : ∀ {l l' m : List C} {P Q : C} (hl : l' = l) (r : RibbonGraphB.tensorList l ≅ P)
        (r' : RibbonGraphB.tensorList m ≅ Q) {M M' N : C} (hM : M = M')
        (hMN : M ⊗ N = M' ⊗ N) (a : P ⟶ M) (b : Q ⟶ N)
        (a' : RibbonGraphB.tensorList l' ⟶ M')
        (_ : eqToHom (congrArg RibbonGraphB.tensorList hl) ≫ r.hom ≫ a ≫ eqToHom hM = a')
        (b' : RibbonGraphB.tensorList m ⟶ N)
        (_ : r'.hom ≫ b = b') {W : C} (e : W = RibbonGraphB.tensorList (l' ++ m)),
        eqToHom (e.trans (congrArg (fun z => RibbonGraphB.tensorList (z ++ m)) hl)) ≫
            (RibbonDiagramB.tensorListAppend l m ≪≫ (r ⊗ᵢ r')).hom ≫ (a ⊗ₘ b) ≫ eqToHom hMN =
          eqToHom e ≫ (RibbonGraphB.tensorListAppend l' m).inv ≫ (a' ⊗ₘ b') := by
      intro l l' m P Q hl r r' M M' N hM hMN a b a' ha b' hb W e
      subst hl hM ha hb e
      have e : (RibbonDiagramB.tensorListAppend l' m).hom =
          (RibbonGraphB.tensorListAppend l' m).inv :=
        (Iso.hom_comp_eq_id _).1 (RibbonDiagramB.tensorListAppend_comp_tensorListAppend _ _)
      simp [e]
    have hr : (RibbonDiagramB.rowIso (labelRow (footColour X Y) (holePair n))).hom ≫
        F.ι (X n) = F.ι (X n) := by
      have e : ∀ A B : C, (RibbonDiagramB.tensorListAppend [A] [B] ≪≫
          (Iso.refl A ⊗ᵢ Iso.refl B)).hom = 𝟙 (A ⊗ B) := fun A B => by
        change 𝟙 (A ⊗ B) ≫ (𝟙 A ⊗ₘ 𝟙 B) = _
        simp
      exact (congrArg (· ≫ F.ι (X n)) (e _ _)).trans (Category.id_comp _)
    refine (key h _ (RibbonDiagramB.rowIso (labelRow (footColour X Y) (holePair n))) hF
      (congrArg (fun M : C => M ⊗ F.X) hF) _ _ _ ih _ hr
      ((congrArg rowObj (pairRow_succ fun j : Fin (n + 1) => X j)).trans
        (congrArg RibbonGraphB.tensorList List.map_append))).trans ?_
    exact (eqToHom_trans_assoc _ _ _).symm

end Rows

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular ℂ θ) (F : CoendAlgebra C) {D : ℂ}
  (hD : D ^ 2 = premodularDim ℂ θ) (Z : RTTheory ℂ θ D) (g : ℕ)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The leg at the sum of the simple objects splits. -/
theorem exists_leg_section : ∃ (G : C) (s : F.X ⟶ (Gᘁ : C) ⊗ G), s ≫ F.ι G = 𝟙 F.X := by
  classical
  obtain ⟨e, he⟩ := AGS.exists_biproduct_iso_coend ℂ F
  let f : TensorCat.SimpleClass C → C := fun a => a.out
  refine ⟨⨁ f, ∑ a, (e.inv ≫ biproduct.π _ a) ≫
    ((biproduct.π f a)ᘁ ▷ f a ≫ ((⨁ f)ᘁ : C) ◁ biproduct.ι f a), ?_⟩
  have hleg : ∀ a, ((biproduct.π f a)ᘁ ▷ f a ≫ ((⨁ f)ᘁ : C) ◁ biproduct.ι f a) ≫ F.ι (⨁ f) =
      F.ι (f a) := fun a => by
    rw [Category.assoc, ← F.dinatural _ _ (biproduct.ι f a), ← comp_whiskerRight_assoc,
      ← comp_rightAdjointMate, biproduct.ι_π_self, rightAdjointMate_id, id_whiskerRight,
      Category.id_comp]
  refine (cancel_epi e.hom).1 (biproduct.hom_ext' _ _ fun a => ?_)
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Iso.hom_inv_id_assoc,
    Category.comp_id]
  rw [Finset.sum_eq_single a
    (fun b _ hb => by rw [biproduct.ι_π_ne_assoc _ (Ne.symm hb), zero_comp])
    fun h => absurd (Finset.mem_univ a) h, biproduct.ι_π_self_assoc, he]
  exact (Category.assoc _ _ _).symm.trans (hleg a)

omit [IsFusion ℂ C] [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C] in
include hθ hD in
/-- **The forms of the cofillings by linking loops**: the nested pairing with the coupon followed by
the legs, up to one scalar for all colours. -/
theorem exists_cofillingForm {w : F.X ⊗ F.X ⟶ 𝟙_ C}
    (hw : IsRightCoendPairing F.X (fun Z => F.ι Z) w) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {Y : ℕ → C}
      (f : 𝟙_ C ⟶ labelObj (footColour (fun _ => 𝟙_ C) Y) (linkRow (g + 1))) {E : Boundary C}
      (hE : E.pts = ∅) (Γ : Diagram E (Boundary.empty : Boundary C))
      (hΓ : ∀ p ∈ Γ.support, closeMap g p ∉ StateSpace.Handlebody.solid g),
      Γ.figure = linkingFigure (fun _ => 𝟙_ C) Y g f →
      ∀ (hF : GluingPattern.tensorPow F.X (g + 1) =
          Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) (g + 1))
        (ψ : Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) (g + 1) ⟶ 𝟙_ C),
        (f ≫ linkLegs (fun _ => 𝟙_ C) Y (fun Z => F.ι Z) (g + 1)) ▷
            GluingPattern.tensorPow F.X (g + 1) ≫ nestedPairing w (g + 1) =
              (λ_ _).hom ≫ eqToHom hF ≫ ψ →
        ∀ (X : Fin (g + 1) → C) (φ₀ : 𝟙_ C ⟶ rowObj (footRow g X)),
          Z.unit.inv.hom ((Z.map (cofilling g hE Γ hΓ)).hom
              (fillingVector Z.map Z.unit (handleFilling g X φ₀))) • 𝟙 (𝟙_ C) =
            c • (φ₀ ≫ pairLegs F (g + 1) X ≫ ψ) := by
  obtain ⟨c, hc, hΛ⟩ := exists_cofillingValue hθ hD Z g
  refine ⟨c, hc, fun {Y} f {E} hE Γ hΓ hfig hF ψ hx X φ₀ => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X' : ℕ → C, X = fun j : Fin (g + 1) => X' j :=
    ⟨fun j => if h : j < g + 1 then X ⟨j, h⟩ else 𝟙_ C, funext fun j => by simp [j.2]⟩
  have e := labelObj_linkRow (fun _ => 𝟙_ C) X Y (g + 1)
  obtain ⟨h, _, hh⟩ := exists_holeLegs_eq F X Y (g + 1)
  let φ : 𝟙_ C ⟶ labelObj (footColour X Y) (holeRow (g + 1)) :=
    φ₀ ≫ eqToHom (congrArg RibbonGraphB.tensorList h) ≫
      (RibbonDiagramB.rowIso (labelRow (footColour X Y) (holeRow (g + 1)))).hom
  refine (hΛ f hE Γ hΓ hfig X (f ≫ eqToHom e) φ φ₀ (linkingFigure_congr (fun _ => 𝟙_ C) X Y g f)
    fun e' => ?_).trans ?_
  · have key : ∀ {P Q S S' S'' T : C} (a : P = Q) (v : Q ⟶ S) (b : S = S') (r : S' ≅ T)
        (b' : S' = S''), Arrow.mk (eqToHom a ≫ (v ≫ eqToHom b ≫ r.hom) ≫ r.inv ≫ eqToHom b') =
          Arrow.mk v := by
      rintro P _ S _ _ T rfl v rfl r rfl
      simp
    exact key Boundary.evalObj_empty φ₀ (congrArg RibbonGraphB.tensorList h)
      (RibbonDiagramB.rowIso (labelRow (footColour X Y) (holeRow (g + 1))))
      (congrArg RibbonGraphB.tensorList e').symm
  · have hl : (f ≫ eqToHom e) ≫ linkLegs X Y (fun Z => F.ι Z) (g + 1) =
        f ≫ linkLegs (fun _ => 𝟙_ C) Y (fun Z => F.ι Z) (g + 1) := by
      rw [Category.assoc, eqToHom_comp_linkLegs]
    have hφ : (φ ≫ holeLegs X Y (fun Z => F.ι Z) (g + 1)) ≫ eqToHom hF =
        φ₀ ≫ pairLegs F (g + 1) fun j => X j := by
      simp only [φ, Category.assoc]
      exact congrArg (φ₀ ≫ ·) hh
    refine (congrArg (fun v => c • ((λ_ (𝟙_ C)).inv ≫ ((f ≫ eqToHom e) ⊗ₘ φ) ≫ v))
      (linkLanesValue_comp_caps X Y hw (g + 1))).trans (congrArg (c • ·) ?_)
    have key : ∀ {A B A' B' : C} (u : 𝟙_ C ⟶ A) (v : 𝟙_ C ⟶ B) (a : A ⟶ A') (b : B ⟶ B')
        (np : A' ⊗ B' ⟶ 𝟙_ C) (x' : 𝟙_ C ⟶ A') (y : 𝟙_ C ⟶ B') (ψ' : B' ⟶ 𝟙_ C),
        u ≫ a = x' → v ≫ b = y → x' ▷ B' ≫ np = (λ_ B').hom ≫ ψ' →
          (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ (a ⊗ₘ b) ≫ np = y ≫ ψ' := by
      intro A B A' B' u v a b np x' y ψ' hu hv hnp
      rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, hu, hv, tensorHom_def', Category.assoc,
        hnp, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    refine (key _ φ _ (holeLegs X Y (fun Z => F.ι Z) (g + 1)) _ _ _ (eqToHom hF ≫ ψ)
      hl rfl hx).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ) hφ).trans (Category.assoc _ _ _))

include hθ hD in
/-- **Closing**: a form on `F ^ (g + 1)` is, up to a scalar other than zero, a functional on the
state space. -/
theorem exists_closing
    (ψ : Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) (g + 1) ⟶ 𝟙_ C) :
    ∃ (Λ : Z.obj (handleSurface g) →ₗ[ℂ] ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
        Λ (fillingVector Z.map Z.unit (handleFilling g X φ)) • 𝟙 (𝟙_ C) =
          c • (φ ≫ pairLegs F (g + 1) X ≫ ψ) := by
  obtain ⟨w, hw, hnd⟩ := exists_coendPairing hθ F
  obtain ⟨_, hF, _⟩ := exists_holeLegs_eq F (fun _ => 𝟙_ C) (fun _ => 𝟙_ C) (g + 1)
  obtain ⟨x, hx⟩ := exists_nestedPairing_eq hnd (g + 1) (𝟙_ C) ((λ_ _).hom ≫ eqToHom hF ≫ ψ)
  obtain ⟨G, s, hs⟩ := exists_leg_section F
  obtain ⟨t, ht⟩ := exists_linkLegs_section (fun Z => F.ι Z) hs (g + 1)
  obtain ⟨c, hc, h⟩ := exists_cofillingForm hθ F hD Z g hw
  obtain ⟨E, hE, Γ, hΓ, hΓ'⟩ :=
    exists_linkingDiagram (fun _ => 𝟙_ C) (fun _ => G) g hθ.1.2 (x ≫ t)
  exact ⟨Z.unit.inv.hom.comp (Z.map (cofilling g hE Γ hΓ')).hom, c, hc,
    h (x ≫ t) hE Γ hΓ' hΓ hF ψ (by rwa [Category.assoc, ht, Category.comp_id])⟩

end DefectTQFT.HandlebodyModel

end
