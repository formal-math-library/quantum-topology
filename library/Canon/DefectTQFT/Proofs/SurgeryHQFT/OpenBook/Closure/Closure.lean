/-
The closure of a diagram along the belt and its value.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Caps
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue

/-!
# The closure of a diagram

A diagram from a centred boundary to itself, its vertical ribbons carried on around the rest of
the belt, is the stack of the cups, the diagram beside the mirrored vertical ribbons, and the
caps.  Its value is the ribbon trace of the value of the diagram.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.exists_closure`: the closed diagram with its figure and value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open LatticeConjectures.Modular
open LatticeConjectures.Skein (wordObj_eq_listObj)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Words of letters -/

theorem whiskerLeft_splitting {X P Q P₁ P₂ Q₁ Q₂ : C} (e : P = Q) (e₁ : Q₁ = P₁) (e₂ : Q₂ = P₂)
    (m : Q ⟶ Q₁ ⊗ Q₂) (e' : X ⊗ P = X ⊗ Q) (e₁' : X ⊗ Q₁ = X ⊗ P₁) :
    X ◁ (eqToHom e ≫ m ≫ (eqToHom e₁ ⊗ₘ eqToHom e₂)) ≫ (α_ X P₁ P₂).inv =
      eqToHom e' ≫ (X ◁ m ≫ (α_ X Q₁ Q₂).inv) ≫ (eqToHom e₁' ⊗ₘ eqToHom e₂) := by
  subst e e₁ e₂
  simp

/-- The two ways to split the object of a word of labels agree. -/
theorem appendIso_eq_appIso {α β : Type*} (o : β → C) (g : α → β) : ∀ l l' : List α,
    (appendIso (fun a => o (g a)) l l').hom =
      eqToHom ((wordObj_eq_listObj o g (l ++ l')).trans
          (congrArg (Autonomous.listObj o) List.map_append)) ≫
        (Autonomous.appIso o (l.map g) (l'.map g)).hom ≫
          (eqToHom (wordObj_eq_listObj o g l).symm ⊗ₘ eqToHom (wordObj_eq_listObj o g l').symm)
  | [], l' => by
    simp only [appendIso_nil_hom, eqToHom_refl, MonoidalCategory.id_tensorHom]
    erw [← leftUnitor_inv_naturality]
    simp
  | a :: l, l' => by
    rw [appendIso_cons_hom, appendIso_eq_appIso o g l l']
    exact whiskerLeft_splitting _ _ _ _ _ _

theorem eqToHom_comp_appIso {L : Type*} (o : L → C) {l l' m m' : List L} (h : l = l')
    (h' : m = m') :
    eqToHom (congrArg (Autonomous.listObj o) (congrArg₂ (· ++ ·) h h')) ≫
        (Autonomous.appIso o l' m').hom =
      (Autonomous.appIso o l m).hom ≫
        (eqToHom (congrArg (Autonomous.listObj o) h) ⊗ₘ
          eqToHom (congrArg (Autonomous.listObj o) h')) := by
  subst h h'
  simp

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A morphism beside an identity between nested cups and caps is traced. -/
theorem comp_whiskerRight_comp_eq_ribbonTrace (hθ : TensorCat.IsTwist θ) {α : Type w}
    {obj : α → C} (σ : α → α) (cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a))
    (cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ C) (w : List α)
    (hw : ∀ a ∈ w, IsClosing θ (obj a) (cup a) (cap a)) {X Y W : C} (T : X ⊗ Y ≅ W)
    (φ : W ≅ wordObj obj (w ++ (w.map σ).reverse)) (i : X ≅ wordObj obj w)
    (j : Y ≅ wordObj obj (w.map σ).reverse)
    (hφ : T.hom ≫ φ.hom ≫ (appendIso obj w _).hom = i.hom ⊗ₘ j.hom) (f : X ⟶ X) :
    nestedCupHom σ cup w ≫ φ.inv ≫ T.inv ≫ f ▷ Y ≫ T.hom ≫ φ.hom ≫ nestedCaps σ cap w [] =
      TensorCat.ribbonTrace θ f := by
  have e₁ : T.hom ≫ φ.hom = (i.hom ⊗ₘ j.hom) ≫ (appendIso obj w _).inv := by
    rw [← hφ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₂ : φ.inv ≫ T.inv = (appendIso obj w _).hom ≫ (i.inv ⊗ₘ j.inv) :=
    (Iso.inv_eq_inv (T ≪≫ φ) ((i ⊗ᵢ j) ≪≫ (appendIso obj w _).symm)).2 e₁
  have key : (i.inv ⊗ₘ j.inv) ≫ f ▷ Y ≫ (i.hom ⊗ₘ j.hom) = (i.inv ≫ f ≫ i.hom) ▷ _ := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Iso.inv_hom_id]
  rw [← TensorCat.ribbonTrace_conj θ i, ← nestedCupHom_comp_nestedCaps hθ σ cup cap w hw, ← key,
    reassoc_of% e₂]
  simp only [Category.assoc]
  have e₃ : ∀ {Z : C} (m : wordObj obj (w ++ (w.map σ).reverse) ⟶ Z),
      T.hom ≫ φ.hom ≫ m = (i.hom ⊗ₘ j.hom) ≫ (appendIso obj w _).inv ≫ m := fun m => by
    rw [reassoc_of% e₁]
  erw [e₃]

/-! ### The figure -/

variable {A : Boundary C}

/-- The middle layer of the closure. -/
def midSqueeze (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeeze true (squeeze false p)

theorem differentiable_midSqueeze : Differentiable ℝ midSqueeze :=
  (differentiable_squeeze true).comp (differentiable_squeeze false)

theorem differentiable_tube_const (m : Block) : Differentiable ℝ (Block.tube fun _ => m) :=
  fun p => (Block.hasFDerivAt_tube_const m p).differentiableAt

theorem midSqueeze_tube_lHalf (p : ℝ × ℝ × ℝ) (h : p.2.2 ∈ Icc (-(1 / 4) : ℝ) (5 / 4)) :
    midSqueeze (Block.tube (fun _ => Block.lHalf) p) = stadium p := by
  obtain ⟨x, y, z⟩ := p
  rw [stadium_left x y h]
  simp only [midSqueeze, squeeze, level, Block.tube, Block.lHalf, Block.app_rect, if_true,
    Bool.false_eq_true, if_false, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The mirror that turns the right side of the belt up. -/
def turnUp (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, 1 - p.2.1, 3 - p.2.2)

theorem hasFDerivAt_turnUp (p : ℝ × ℝ × ℝ) :
    HasFDerivAt turnUp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
  hasFDerivAt_fst.prodMk (((hasFDerivAt_fst.comp p hasFDerivAt_snd).const_sub 1).prodMk
    ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_sub 3))

theorem differentiable_turnUp : Differentiable ℝ turnUp :=
  fun p => (hasFDerivAt_turnUp p).differentiableAt

theorem midSqueeze_tube_rHalf_turnUp (p : ℝ × ℝ × ℝ)
    (h : p.2.2 ∈ Icc (7 / 4 : ℝ) (13 / 4)) :
    midSqueeze (Block.tube (fun _ => Block.rHalf) (turnUp p)) = stadium p := by
  obtain ⟨x, y, z⟩ := p
  rw [stadium_right x y h]
  simp only [midSqueeze, squeeze, level, Block.tube, Block.rHalf, Block.app_rect, turnUp,
    if_true, Bool.false_eq_true, if_false, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The right side of the belt, turned up, is vertical over the mirror image. -/
theorem map_turnUp_cylinder (hA : A.IsCentred) :
    (A.cylinder.map (stretchHeight 2 1)).map turnUp = (mirror A).cylinder := by
  have ho : ∀ b : Bool, outward (!b) = -outward b := fun b => by cases b <;> simp [outward]
  rw [map_stretchHeight_cylinder A 2 one_pos]
  refine Prod.ext (ext fun z => ⟨?_, ?_⟩) (by simp [Figure.map, Boundary.cylinder])
  · rintro ⟨_, ⟨p, hp, u, hu, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨mirrorPt p, ⟨p, hp, rfl⟩, 3 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, x, hx, y,
      hy, -w, ?_⟩
    simp [(hasFDerivAt_turnUp _).fderiv, turnUp, mirrorPt, ho, (hA p hp).2]
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨p, hp, 3 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, x, hx, y, hy, -w, rfl⟩,
      ?_⟩
    simp [(hasFDerivAt_turnUp _).fderiv, turnUp, mirrorPt, ho, (hA p hp).2]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The rest of the belt in its three parts. -/
theorem map_stretchHeight_cylinder_three (A : Boundary C) :
    A.cylinder.map (stretchHeight 1 3) = A.cylinder.map (stretchHeight 1 1) ⊔
      A.cylinder.map (stretchHeight 2 1) ⊔ A.cylinder.map (stretchHeight 3 1) := by
  rw [map_stretchHeight_cylinder A 1 three_pos, map_stretchHeight_cylinder A 1 one_pos,
    map_stretchHeight_cylinder A 2 one_pos, map_stretchHeight_cylinder A 3 one_pos]
  refine Prod.ext (ext fun z => ⟨?_, ?_⟩) (by show (∅ : Set _) = ∅ ∪ ∅ ∪ ∅; simp)
  · rintro ⟨p, hp, u, hu, rest⟩
    rcases le_total u 2 with h | h
    · exact Or.inl (Or.inl ⟨p, hp, u, ⟨hu.1, by linarith⟩, rest⟩)
    rcases le_total u 3 with h' | h'
    · exact Or.inl (Or.inr ⟨p, hp, u, ⟨h, by linarith⟩, rest⟩)
    · exact Or.inr ⟨p, hp, u, ⟨h', by linarith [hu.2]⟩, rest⟩
  · rintro ((⟨p, hp, u, hu, rest⟩ | ⟨p, hp, u, hu, rest⟩) | ⟨p, hp, u, hu, rest⟩) <;>
      exact ⟨p, hp, u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rest⟩

omit [BraidedCategory C] in
theorem height_of_mem_figure (D : Diagram A A) :
    (∀ z ∈ D.figure.1, z.1.2.2 ∈ Icc (0 : ℝ) 1) ∧
      ∀ w ∈ D.figure.2, ∀ q, (w.1 q).2.2 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rintro _ ⟨r, s, hs, a, -, b, -, c, rfl⟩
    exact D.strand_height_mem r hs
  · rintro _ ⟨c, rfl⟩ q
    exact Ioo_subset_Icc_self (D.plaque_mem_openCube c q q.2).2

/-! ### The closed diagram -/

variable (k : Type w) [CommRing k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

include k in
/-- **The closure of a diagram along the belt has the trace as value.** -/
theorem exists_closure (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (D : Diagram A A) :
    ∃ Γ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Γ.figure = (D.figure ⊔ A.cylinder.map (stretchHeight 1 3)).map stadium ∧
      Γ.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
        eqToHom Boundary.evalObj_empty ≫ TensorCat.ribbonTrace θ (D.presentedVal hθ hA hA) ≫
          eqToHom Boundary.evalObj_empty.symm := by
  have hM := isCentred_mirror hA
  have hAM := hA.tensor hM
  obtain ⟨E, hE⟩ := exists_diagram_cylinder (mirror A)
  obtain ⟨M, hMT⟩ := Diagram.exists_isTensor D E
  obtain ⟨S, hS⟩ := Diagram.exists_isStack M
    (bendDiagram false hA (A.tensor (mirror A)) Boundary.empty rfl rfl)
  obtain ⟨Γ, hΓ⟩ := Diagram.exists_isStack
    (bendDiagram true hA Boundary.empty (A.tensor (mirror A)) rfl rfl) S
  refine ⟨Γ, ?_, ?_⟩
  · have hS' : S.figure = M.figure.map (squeeze false) ⊔
        (bendDiagram false hA (A.tensor (mirror A)) Boundary.empty rfl rfl).figure.map
          (squeeze true) := Prod.ext hS.1 hS.2
    have hΓ' : Γ.figure =
        (bendDiagram true hA Boundary.empty (A.tensor (mirror A)) rfl rfl).figure.map
          (bendSqueeze true) ⊔ S.figure.map (squeeze true) := Prod.ext hΓ.1 hΓ.2
    have hmid : ∀ (T : Figure C),
        (T.map (squeeze false)).map (squeeze true) = T.map midSqueeze := fun T =>
      Figure.map_map (differentiable_squeeze false) (differentiable_squeeze true) T
    have hcap : ∀ (T : Figure C),
        (T.map (squeeze true)).map (squeeze true) = T.map (bendSqueeze false) := fun T =>
      Figure.map_map (differentiable_squeeze true) (differentiable_squeeze true) T
    obtain ⟨hD₁, hD₂⟩ := height_of_mem_figure D
    have hleft : (D.figure.map (Block.tube fun _ => Block.lHalf)).map midSqueeze =
        D.figure.map stadium := by
      rw [Figure.map_map (differentiable_tube_const _) differentiable_midSqueeze]
      refine Figure.map_congr (fun z hz => ?_) fun w hw q => ?_
      · have h := hD₁ z hz
        filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Icc_mem_nhds (show (-(1 / 4) : ℝ) < z.1.2.2 by linarith [h.1])
            (show z.1.2.2 < (5 / 4 : ℝ) by linarith [h.2]))] with p hp
          using midSqueeze_tube_lHalf p hp
      · have h := hD₂ w hw q
        exact midSqueeze_tube_lHalf _ ⟨by linarith [h.1], by linarith [h.2]⟩
    have hright : (E.figure.map (Block.tube fun _ => Block.rHalf)).map midSqueeze =
        (A.cylinder.map (stretchHeight 2 1)).map stadium := by
      rw [hE, ← map_turnUp_cylinder hA, Figure.map_map differentiable_turnUp
        (differentiable_tube_const _), Figure.map_map ((differentiable_tube_const _).comp
          differentiable_turnUp) differentiable_midSqueeze]
      refine Figure.map_congr ?_ ?_
      · rw [map_stretchHeight_cylinder A 2 one_pos]
        rintro _ ⟨p, -, u, hu, x, -, y, -, w, rfl⟩
        filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Icc_mem_nhds (show (7 / 4 : ℝ) < u by linarith [hu.1])
            (show u < (13 / 4 : ℝ) by linarith [hu.2]))] with q hq
          using midSqueeze_tube_rHalf_turnUp q hq
      · rw [map_stretchHeight_cylinder A 2 one_pos]
        rintro _ ⟨⟩
    have hM' : M.figure = D.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        E.figure.map (Block.tube fun _ => Block.rHalf) := hMT
    have hcups := figure_bendDiagram_map true hA Boundary.empty (A.tensor (mirror A)) rfl rfl
    have hcaps := figure_bendDiagram_map false hA (A.tensor (mirror A)) Boundary.empty rfl rfl
    rw [hΓ', hS', Figure.map_sup, hmid, hcap, hM', Figure.map_sup, hleft, hright]
    erw [hcups, hcaps]
    rw [map_stretchHeight_cylinder_three,
      Figure.map_sup, Figure.map_sup, Figure.map_sup]
    simp only [bendBase, if_true, Bool.false_eq_true, if_false]
    ac_rfl
  · rw [hΓ.presentedVal_eq hθ Boundary.isCentred_empty hAM Boundary.isCentred_empty,
      hS.presentedVal_eq hθ hAM hAM Boundary.isCentred_empty,
      Diagram.IsTensor.presentedVal_eq k hθ hMT hA hA hM hM,
      presentedVal_bendDiagram_true hθ hA, presentedVal_bendDiagram_false hθ hA,
      (isCentredEvaluation_presentedVal hθ).vertical hM hE, MonoidalCategory.tensorHom_id]
    have hi : A.colWord = (leftWord A).map fun a => (a.2.2.1, a.2.2.2) := by
      rw [Boundary.colWord, leftWord, List.map_map]
      rfl
    have hj : (mirror A).colWord =
        ((leftWord A).map mirrorPt).reverse.map fun a => (a.2.2.1, a.2.2.2) := by
      rw [Boundary.colWord, pointList_mirror hA, leftWord, List.map_reverse, List.map_reverse,
        List.map_map, List.map_map, List.map_map]
      rfl
    let i : A.evalObj ≅ wordObj labelObj (leftWord A) :=
      A.evalObjIso ≪≫ eqToIso ((congrArg (Autonomous.listObj signedObj) hi).trans
        (wordObj_eq_listObj signedObj _ _).symm)
    let j : (mirror A).evalObj ≅ wordObj labelObj ((leftWord A).map mirrorPt).reverse :=
      (mirror A).evalObjIso ≪≫ eqToIso ((congrArg (Autonomous.listObj signedObj) hj).trans
        (wordObj_eq_listObj signedObj _ _).symm)
    let φ : (A.tensor (mirror A)).evalObj ≅
        wordObj labelObj (leftWord A ++ ((leftWord A).map mirrorPt).reverse) :=
      (A.tensor (mirror A)).evalObjIso ≪≫
        eqToIso ((congrArg (Autonomous.listObj signedObj) (colWord_tensor_mirror hA).symm).trans
          (wordObj_eq_listObj signedObj (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool =>
            (a.2.2.1, a.2.2.2)) _).symm)
    have hφ : (Boundary.evalObjTensor A (mirror A)).hom ≫ φ.hom ≫
        (appendIso labelObj (leftWord A) _).hom = i.hom ⊗ₘ j.hom := by
      have h := Boundary.evalObjIso_tensor A (mirror A)
      have happ : eqToHom ((congrArg (Autonomous.listObj signedObj)
            (colWord_tensor_mirror hA).symm).trans
          (congrArg (Autonomous.listObj signedObj) (List.map_append
            (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => (a.2.2.1, a.2.2.2))))) ≫
            (Autonomous.appIso signedObj _ _).hom =
          (Autonomous.castIso signedObj (Boundary.colWord_tensor A (mirror A))).hom ≫
            (Autonomous.appIso signedObj A.colWord (mirror A).colWord).hom ≫
              (eqToHom (congrArg (Autonomous.listObj signedObj) hi) ⊗ₘ
                eqToHom (congrArg (Autonomous.listObj signedObj) hj)) := by
        rw [← eqToHom_comp_appIso signedObj hi hj, Autonomous.castIso, eqToIso.hom,
          eqToHom_trans_assoc]
      simp only [φ, i, j, Iso.trans_hom, eqToIso.hom, Category.assoc,
        ← MonoidalCategory.tensorHom_comp_tensorHom, ← h]
      rw [show appendIso labelObj (leftWord A) ((leftWord A).map mirrorPt).reverse =
          appendIso (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => signedObj (a.2.2.1, a.2.2.2)) _ _
          from rfl, appendIso_eq_appIso signedObj, eqToHom_trans_assoc, reassoc_of% happ,
        MonoidalCategory.tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_trans]
    rw [← comp_whiskerRight_comp_eq_ribbonTrace hθ.1 mirrorPt (pairCup θ) (pairCap θ) (leftWord A)
      (fun a _ => isClosing_pair hθ a) (Boundary.evalObjTensor A (mirror A)) φ i j hφ
      (D.presentedVal hθ hA hA)]
    simp only [φ, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc]
    congr 7
    have assoc₃ : ∀ {P Q R S T : C} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (d : S ⟶ T),
        a ≫ b ≫ c ≫ d = ((a ≫ b) ≫ c) ≫ d := fun a b c d => by simp
    exact assoc₃ _ _ _ _

end DefectTQFT.SurgeryHQFT.OpenBook
