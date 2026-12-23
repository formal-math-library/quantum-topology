/-
Substitution in a cube for parts that deform into drawings.
-/
import Canon.Lemmas.Export.CGP.LiftOpen
import Canon.Lemmas.RibbonDiagram.CubeClass

/-!
# Substitution in a cube for deformable parts

`RibbonDiagramB.sum_mul_eq_zero_of_isCubePicture` asks the parts in the cube to be the drawings of
expressions. Here they only deform, with fixed ends, into such drawings: their lifts deform into
the drawings of the lifted expressions, so they have the same values.

## Main results

* `Export.isCubePicture_liftDiagram_of_parts`: pictures of parts lift.
* `Export.sum_mul_eq_zero_of_deformable_parts`: substitution for invariants of the moves.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

noncomputable section

universe w v u

namespace Export

attribute [local instance] RibbonDiagramB.Row.rightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Pictures of parts lift**: if diagrams show the parts `E i` in a cube and agree outside, the
lifted diagrams show any diagrams `E' i` whose figures lift those of the parts. -/
theorem isCubePicture_liftDiagram_of_parts {A B : Boundary C} {A' B' : Boundary (GraphAb C)}
    {n : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (T : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (E : Fin n → Diagram A B) (E' : Fin n → Diagram A' B')
    (hlift : ∀ i, IsLiftFigure (E i).figure (E' i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface) :
    SurfaceDiagram.IsCubePicture ε (fun i => (E' i).figure)
      fun i => (liftDiagram (T i)).toSurface := by
  let Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => spacePt (ε y)
  have hΘ : Differentiable ℝ Θ := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => (ε y).1 :=
      contMDiff_iff_contDiff.1 h.cube.1
    exact (h1.differentiable (by simp)).fst.prodMk
      ((h1.differentiable (by simp)).snd.prodMk (h.cube.2.1.differentiable (by simp)))
  have hder : ∀ x v, spaceDeriv ε x v = fderiv ℝ Θ x v := fun x v => spaceDeriv_plane (hΘ x) v
  have hΘinj : InjOn Θ (Icc 0 1) := fun x hx y hy e =>
    h.cube.2.2.1 hx hy (congrArg surfacePt e :)
  -- the lifted ribbons inside
  have hin : ∀ i, ((liftDiagram (T i)).toSurface.figure.inside (ε '' Icc 0 1)).1 =
      ((E' i).figure.push ε).1 := fun i => by
    show {z | z ∈ (liftDiagram (T i)).toSurface.figure.1 ∧ z.1 ∈ ε '' Icc 0 1} = _
    have e : {z | z ∈ (T i).toSurface.figure.1 ∧ z.1 ∈ ε '' Icc 0 1} =
        ((E i).figure.push ε).1 := congrArg Prod.fst (h.inside_eq i)
    rw [liftSurfacePoint_ribbons, RibbonGraphB.Figure.push, (hlift i).1]
    simp only [RibbonGraphB.Figure.push] at e
    simp only [image_image]
    rw [show (fun z => (ε (liftColourPoint z).1, spaceDeriv ε (liftColourPoint z).1
        (liftColourPoint z).2.1, spaceDeriv ε (liftColourPoint z).1 (liftColourPoint z).2.2.1,
          (liftColourPoint z).2.2.2)) = liftSurfacePoint ∘ fun z : _ × _ × _ × C =>
        (ε z.1, spaceDeriv ε z.1 z.2.1, spaceDeriv ε z.1 z.2.2.1, z.2.2.2) from rfl,
      image_comp, ← e]
    ext z
    constructor
    · rintro ⟨⟨z₀, h₀, rfl⟩, hz⟩
      exact ⟨z₀, ⟨h₀, hz⟩, rfl⟩
    · rintro ⟨z₀, ⟨h₀, hz⟩, rfl⟩
      exact ⟨⟨z₀, h₀, rfl⟩, hz⟩
  -- the lifted coupon at a part
  have key : ∀ i (c : Fin (T i).graph.coupons) (c₁ : Fin (E' i).graph.coupons) (a : Arrow C),
      (∀ q ∈ unitSquare, surfacePt ((T i).plaque c q) = ε ((E' i).plaque c₁ q)) →
      a = Arrow.mk ((T i).colouring.coupon c) →
      IsLiftArrow a (Arrow.mk ((E' i).colouring.coupon c₁)) →
      Arrow.mk ((liftDiagram (T i)).colouring.coupon c) =
        Arrow.mk ((E' i).colouring.coupon c₁) := by
    intro i c c₁ a hpl ha hl
    refine coupon_eq_of_near hΘ (fun q hq => congrArg spacePt (hpl q hq))
      (fun q hq => openCube_subset_Icc ((E' i).plaque_mem_openCube c₁ q hq)) hΘinj
      (image_injective.2 surfacePoint_injective ?_) (ha ▸ isLiftArrow_coupon (T i) c) hl
    have hall : {z ∈ (E' i).figure.1 | z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1} = (E' i).figure.1 :=
      sep_eq_self_iff_mem_true.2 fun z hz => (E' i).mem_Icc_of_mem_figure.1 z hz
    rw [hall, image_image]
    calc surfacePoint '' {z ∈ (liftDiagram (T i)).figure.1 | z.1 ∈ Θ '' Icc 0 1}
        = {z | z ∈ (liftDiagram (T i)).toSurface.figure.1 ∧ z.1 ∈ ε '' Icc 0 1} := by
          rw [Diagram.figure_toSurface]
          ext z
          constructor
          · rintro ⟨z₀, ⟨hz₀, x, hx, hxz⟩, rfl⟩
            exact ⟨⟨z₀, hz₀, rfl⟩, x, hx, congrArg surfacePt hxz⟩
          · rintro ⟨⟨z₀, hz₀, rfl⟩, x, hx, hxz⟩
            exact ⟨z₀, ⟨hz₀, x, hx, congrArg spacePt hxz⟩, rfl⟩
      _ = ((E' i).figure.push ε).1 := hin i
      _ = (fun z => surfacePoint (RibbonGraphB.Figure.mapPoint Θ z)) '' (E' i).figure.1 := by
          refine image_congr fun z _ => ?_
          simp only [surfacePoint, RibbonGraphB.Figure.mapPoint, hder]
          rfl
  refine ⟨h.cube, fun i => Prod.ext (hin i) (Set.ext fun w => ?_), fun i j => Prod.ext ?_ ?_⟩
  · -- the coupons inside
    constructor
    · rintro ⟨⟨c, rfl⟩, hm⟩
      have hw : (unitSquare.domRestrict ((T i).toSurface.plaque c),
          Arrow.mk ((T i).colouring.coupon c)) ∈
          ((T i).toSurface.figure.inside (ε '' Icc 0 1)).2 := ⟨⟨c, rfl⟩, hm⟩
      rw [h.inside_eq i] at hw
      obtain ⟨v, hv, hvw⟩ := hw
      obtain ⟨b, hb, hlb⟩ := (hlift i).2.2 v hv
      refine ⟨(v.1, b), hb, Prod.ext (congrArg Prod.fst hvw :) ?_⟩
      obtain ⟨c₁, hc₁⟩ := hb
      have hc₁' : Arrow.mk ((E' i).colouring.coupon c₁) = b := congrArg Prod.snd hc₁
      refine (hc₁'.symm.trans (key i c c₁ _ (fun q hq => ?_) (congrArg Prod.snd hvw)
        (hc₁'.symm ▸ hlb)).symm : b = _)
      have h1 := congrFun (congrArg Prod.fst hvw) ⟨q, hq⟩
      exact h1.symm.trans (congrArg ε (congrFun (congrArg Prod.fst hc₁) ⟨q, hq⟩).symm)
    · rintro ⟨w₁, hw₁, rfl⟩
      obtain ⟨a, ha, hla⟩ := (hlift i).2.1 w₁ hw₁
      have hw : (ε ∘ w₁.1, a) ∈ ((T i).toSurface.figure.inside (ε '' Icc 0 1)).2 := by
        rw [h.inside_eq i]
        exact ⟨_, ha, rfl⟩
      obtain ⟨⟨c, hc⟩, hm⟩ := hw
      obtain ⟨c₁, rfl⟩ := hw₁
      refine ⟨⟨c, Prod.ext (congrArg Prod.fst hc :) (key i c c₁ a (fun q hq => ?_)
        (congrArg Prod.snd hc).symm hla)⟩, hm⟩
      exact congrFun (congrArg Prod.fst hc) ⟨q, hq⟩
  · -- the ribbons outside
    show {z | z ∈ (liftDiagram (T i)).toSurface.figure.1 ∧ z.1 ∉ ε '' Icc 0 1} =
      {z | z ∈ (liftDiagram (T j)).toSurface.figure.1 ∧ z.1 ∉ ε '' Icc 0 1}
    rw [liftSurfacePoint_ribbons, liftSurfacePoint_ribbons]
    have e : {z | z ∈ (T i).toSurface.figure.1 ∧ z.1 ∉ ε '' Icc 0 1} =
        {z | z ∈ (T j).toSurface.figure.1 ∧ z.1 ∉ ε '' Icc 0 1} :=
      congrArg Prod.fst (h.outside_eq i j)
    ext z
    constructor <;> rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
    · exact ⟨⟨z₀, ((Set.ext_iff.1 e z₀).1 ⟨hz₀, hz⟩).1, rfl⟩, hz⟩
    · exact ⟨⟨z₀, ((Set.ext_iff.1 e z₀).2 ⟨hz₀, hz⟩).1, rfl⟩, hz⟩
  · -- the coupons outside
    suffices H : ∀ i j, ((liftDiagram (T i)).toSurface.figure.outside (ε '' Icc 0 1)).2 ⊆
        ((liftDiagram (T j)).toSurface.figure.outside (ε '' Icc 0 1)).2 from
      (H i j).antisymm (H j i)
    rintro i j _ ⟨⟨c, rfl⟩, hd⟩
    have hw : (unitSquare.domRestrict ((T i).toSurface.plaque c),
        Arrow.mk ((T i).colouring.coupon c)) ∈
        ((T i).toSurface.figure.outside (ε '' Icc 0 1)).2 := ⟨⟨c, rfl⟩, hd⟩
    rw [h.outside_eq i j] at hw
    obtain ⟨⟨c', hc'⟩, -⟩ := hw
    have hpl : ∀ q ∈ unitSquare, (T j).plaque c' q = _root_.id ((T i).plaque c q) := fun q hq =>
      surfacePt_injective (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩ :)
    refine ⟨⟨c', Prod.ext (congrArg Prod.fst hc' :) ?_⟩, hd⟩
    refine coupon_eq_of_near (L := liftDiagram (T j)) (D := liftDiagram (T i)) differentiable_id
      hpl (O := {p | surfacePt p ∉ ε '' Icc 0 1})
      (fun q hq hm => disjoint_left.1 hd ⟨⟨q, hq⟩, rfl⟩ hm) (injOn_id _) ?_
      (a := Arrow.mk ((T i).colouring.coupon c)) ?_ (isLiftArrow_coupon (T i) c)
    · rw [image_id,
        show RibbonGraphB.Figure.mapPoint (C := GraphAb C) _root_.id = _root_.id from
          funext fun z => by simp [RibbonGraphB.Figure.mapPoint],
        image_id, (isLiftFigure_liftDiagram (T i)).1, (isLiftFigure_liftDiagram (T j)).1]
      have e : {z | z ∈ (T i).toSurface.figure.1 ∧ z.1 ∉ ε '' Icc 0 1} =
          {z | z ∈ (T j).toSurface.figure.1 ∧ z.1 ∉ ε '' Icc 0 1} :=
        congrArg Prod.fst (h.outside_eq i j)
      rw [Diagram.figure_toSurface, Diagram.figure_toSurface] at e
      ext z
      constructor <;> rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
      · obtain ⟨⟨z₁, hz₁, hz₁'⟩, -⟩ := (Set.ext_iff.1 e (surfacePoint z₀)).2
          ⟨⟨z₀, hz₀, rfl⟩, hz⟩
        obtain rfl : z₁ = z₀ := surfacePoint_injective hz₁'
        exact ⟨⟨z₁, hz₁, rfl⟩, hz⟩
      · obtain ⟨⟨z₁, hz₁, hz₁'⟩, -⟩ := (Set.ext_iff.1 e (surfacePoint z₀)).1
          ⟨⟨z₀, hz₀, rfl⟩, hz⟩
        obtain rfl : z₁ = z₀ := surfacePoint_injective hz₁'
        exact ⟨⟨z₁, hz₁, rfl⟩, hz⟩
    · have ha : Arrow.mk ((T j).colouring.coupon c') = Arrow.mk ((T i).colouring.coupon c) :=
        congrArg Prod.snd hc'
      exact ha ▸ isLiftArrow_coupon (T j) c'

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Substitution for invariants of the moves, for parts that deform into drawings.**  The parts
in the cube need only be deformable, with fixed ends, into the drawings of the expressions. -/
theorem sum_mul_eq_zero_of_deformable_parts (hθ : TensorCat.IsRibbon θ) {k : Type w} [CommRing k]
    (v : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit → k)
    (hv : ∀ A B, IsotopicB A B → v A = v B) {X Y : FreeMonoidalCategory (C × Bool)} {n : ℕ}
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (T : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (D : Fin n → RibbonDiagramB C X Y) (E : Fin n → Diagram (boundary X) (boundary Y))
    (hE : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary Y),
      (E i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    (G : Fin n → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hG : ∀ i, (T i).IsPresentedBy (G i)) (c : Fin n → k)
    (hsum : ∀ (Z : FreeMonoidalCategory (C × Bool))
      (A : RibbonDiagramB C FreeMonoidalCategory.unit (Z.tensor X))
      (B : RibbonDiagramB C (Z.tensor Y) FreeMonoidalCategory.unit),
      ∑ i, c i * v (A.comp (((RibbonDiagramB.id Z).tensor (D i)).comp B)) = 0) :
    ∑ i, c i * v (G i) = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
  choose E₀ hdef hfig using hE
  let L := liftOpen (A := boundary X) (B := boundary Y) (A' := boundary (liftRow X))
    (B' := boundary (liftRow Y)) (boundary_liftRow_pts X) (boundary_liftRow_pts Y)
  let E' := fun i => L (E i)
  obtain ⟨W, a, b, hab⟩ := Diagram.exists_presentedVal_eq_of_isCubePicture
    (isRibbon_graphTwist (C := C)) Boundary.isCentred_empty Boundary.isCentred_empty
    (isCentred_boundary (liftRow X)) (isCentred_boundary (liftRow Y)) i₀
    (fun i => liftDiagram (T i)) E' (isCubePicture_liftDiagram_of_parts T E E'
      (fun i => isLiftFigure_liftOpen (E i)) h)
  obtain ⟨p, hp⟩ := exists_presentedVal_liftDiagram_eq hθ
  let pX := rowEval (liftRow X) ≪≫ eqToIso (obj_liftRow X)
  let pY := rowEval (liftRow Y) ≪≫ eqToIso (obj_liftRow Y)
  have hD : ∀ i, (E' i).presentedVal (isRibbon_graphTwist (C := C)) (isCentred_boundary _)
      (isCentred_boundary _) = pX.hom ≫ classHom (D i) ≫ pY.inv := fun i => by
    obtain ⟨h₁, h₂, e⟩ := Arrow.mk_eq_mk_iff _ _ |>.1 (arrow_eval_liftExpr (D i))
    refine (((isDeformableTo_liftOpen (hdef i)).presentedVal_eq (isRibbon_graphTwist (C := C))
      (isCentred_boundary _) (isCentred_boundary _)).trans
      (hasValue_presentedVal (isRibbon_graphTwist (C := C)) (liftExpr (D i)) (L (E₀ i))
        (figure_liftOpen_eq hθ (hfig i)))).trans ?_
    rw [e]
    simp [pX, pY]
  have hclass : ∀ i, classHom (G i) =
      (p.inv ≫ a ≫ W ◁ pX.hom) ≫ W ◁ classHom (D i) ≫ W ◁ pY.inv ≫ b ≫ p.hom := fun i => by
    have e := (hp (T i) (G i) (hG i)).symm.trans (hab i)
    rw [hD, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at e
    rw [← cancel_epi p.hom, ← cancel_mono p.inv]
    simpa using e
  -- the linear extension of the invariant
  let V : ((⟨(FreeMonoidalCategory.unit : Row C)⟩ : GraphAb C) ⟶
      ⟨(FreeMonoidalCategory.unit : Row C)⟩) →+ k :=
    Finsupp.liftAddHom fun g => zmultiplesHom k (Quotient.lift v hv g)
  have hV : ∀ E, V (classHom E) = v E := fun E =>
    (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)
  suffices H : ∀ (a' : (⟨(FreeMonoidalCategory.unit : Row C)⟩ : GraphAb C) ⟶ W ⊗ ⟨(X : Row C)⟩)
      (b' : W ⊗ ⟨(Y : Row C)⟩ ⟶ (⟨(FreeMonoidalCategory.unit : Row C)⟩ : GraphAb C)),
      ∑ i, c i * V (a' ≫ W ◁ classHom (D i) ≫ b') = 0 by
    simp only [← hV, hclass]
    exact H _ _
  intro a' b'
  induction a' using FreeAb.hom_induction with
  | zero => simp
  | add f g hf hg =>
    simp only [Preadditive.add_comp, map_add, mul_add, Finset.sum_add_distrib]
    rw [hf, hg, add_zero]
  | neg f hf =>
    simp only [Preadditive.neg_comp, map_neg, mul_neg, Finset.sum_neg_distrib]
    rw [hf, neg_zero]
  | hsingle A =>
    induction b' using FreeAb.hom_induction with
    | zero => simp
    | add f g hf hg =>
      simp only [Preadditive.comp_add, map_add, mul_add, Finset.sum_add_distrib]
      rw [hf, hg, add_zero]
    | neg f hf =>
      simp only [Preadditive.comp_neg, map_neg, mul_neg, Finset.sum_neg_distrib]
      rw [hf, neg_zero]
    | hsingle B =>
      obtain ⟨A, rfl⟩ := Row.mk_surjective A
      obtain ⟨B, rfl⟩ := Row.mk_surjective B
      have e : ∀ i, (FreeAb.single (Row.mk A) :
            (⟨(FreeMonoidalCategory.unit : Row C)⟩ : GraphAb C) ⟶ W ⊗ ⟨(X : Row C)⟩) ≫
            W ◁ classHom (D i) ≫ FreeAb.single (Row.mk B) =
          classHom (A.comp (((RibbonDiagramB.id W.obj).tensor (D i)).comp B)) := fun i => by
        rw [classHom, FreeAb.whiskerLeft_single, FreeAb.single_comp_single,
          FreeAb.single_comp_single]
        rfl
      simp only [e, hV]
      exact hsum W.obj A B

end Export

end
