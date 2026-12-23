/-
Tests for the states of a sphere with two walls.
-/
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.DefectTQFT.Walls.ComplexLabels
import Canon.Lemmas.DefectTQFT.Walls.SphereStates
import Canon.Lemmas.Supplements.SphereStates.CouponValue
import Canon.Lemmas.DefectTQFT.Walls.CouponsInSphere
import Canon.Lemmas.DefectTQFT.Walls.PairsLine
import Canon.Lemmas.ReshetikhinTuraev.Examples
import Canon.Lemmas.DefectTQFT.Walls.PhaseRibbons

/-!
# Tests for the states of a sphere with two walls

* All states are maps of bimodules where graphical calculus does not change the maps of bordisms;
  all maps of bimodules are states if moreover the ball with a coupon gives the states of a sphere
  with two punctures.  Both are so in every theory over an algebraically closed field, which is
  proved as `DefectTQFT.RTTheory.map_eq_of_isEqualInCalculus` and
  `Supplements.bijective_fillingVector`.
* In complex vector spaces, which have theories by `DefectTQFT.RT.exists_rtTheory_of_isModular`, the
  states on the wall of the pairs are the products with a pair.  The exchange of coordinates is no
  state there, and transparent walls leave all morphisms.
* The walls are drawn with both of their ends on both sides: values that count coupons see them all.
-/

namespace Supplements.SphereStatesSanity

universe v u

open BordismB CategoryTheory ComonObj DefectTQFT DGGPR MonObj MonoidalCategory RibbonGraphB
open FurtherTheorems.GeneralisedOrbifolds

/-- **The boundary of the solid ball** with a strand from `X` to `Y` in it is a sphere with two
punctures of these colours. -/
theorem isTwicePuncturedSphere_surface {E : Type u} (B : BallModel) (X Y : E) :
    IsTwicePuncturedSphere (B.surface X Y) X Y :=
  ⟨B.nonempty_sphere, B.exists_marks X Y⟩

/-- All spheres with two punctures are homeomorphic. -/
theorem nonempty_homeomorph {E : Type u} {S T : DecoratedSurface E} {X Y X' Y' : E}
    (hS : IsTwicePuncturedSphere S X Y) (hT : IsTwicePuncturedSphere T X' Y') :
    Nonempty (S.surface.carrier ≃ₜ T.surface.carrier) :=
  ⟨hS.1.some.trans hT.1.some.symm⟩

/-- A surface without punctures is none. -/
theorem not_isTwicePuncturedSphere {E : Type u} {S : DecoratedSurface E} (h : S.marks = ∅)
    (X Y : E) : ¬ IsTwicePuncturedSphere S X Y :=
  fun ⟨_, p, _, hp, _⟩ => (h ▸ hp ▸ Set.mem_insert p _ : p ∈ (∅ : Set _)).elim

section Balls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [RightRigidCategory E]

/-- **The solid ball with drawings put into it**, and a further drawing between them and the
boundary. -/
theorem isBallWith_filling (B : BallModel) {X Y : E}
    (N : RibbonDiagramB E (BallModel.row X Y) (BallModel.row X Y)) :
    IsBallWith fun D => B.filling D N :=
  B.isBallWith N

/-- The ball is contractible. -/
theorem contractibleSpace_ball {S : DecoratedSurface E} {x y : FreeMonoidalCategory (E × Bool)}
    {ball : RibbonDiagramB E x y → DecoratedCobordism DecoratedSurface.empty S}
    (h : IsBallWith ball) (D : RibbonDiagramB E x y) :
    ContractibleSpace (ball D).toBordismB.carrier := by
  obtain ⟨W, β, T, K, ⟨e⟩, -, h⟩ := h
  rw [(h D).1]
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact e.contractibleSpace

/-- **Outside the drawing the ball does not depend on it.**  Let every morphism have a number.  Then
whether all coupons in the ball have the number `1` depends on the coupons of the drawing alone, or
it is false for all drawings. -/
theorem exists_forall_ball_iff (n : Arrow E → ZMod 2) {S : DecoratedSurface E}
    {x y : FreeMonoidalCategory (E × Bool)}
    {ball : RibbonDiagramB E x y → DecoratedCobordism DecoratedSurface.empty S}
    (h : IsBallWith ball) : ∃ p : Prop, ∀ D,
      (∀ w ∈ (ball D).graph.figure.2, n w.2 = 1) ↔ (∀ w ∈ D.figure.2, n w.2 = 1) ∧ p := by
  obtain ⟨W, β, T, K, -, -, h⟩ := h
  refine ⟨IsOne n T, fun D => ?_⟩
  obtain ⟨h, h', h''⟩ := h D
  rw [h]
  change IsOne n (K D).figure ↔ _
  rw [isOne_iff_part _ (β '' Set.Icc 0 1), h', h'', isOne_image_iff, RibbonDiagramB.arrows_figure,
    forall_figure_iff]

end Balls

section Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B] {F G : WallLabel A B}
  {X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)}

/-- **The coupons that are drawn** for a morphism with the walls around it are the morphism, the two
coactions on `X` and the two actions on `Y`. -/
theorem forall_withWalls_iff {n : Arrow E → ZMod 2}
    (hn : ∀ a b : Arrow E, Nonempty (a ≅ b) → n a = n b) (f : X.X ⟶ Y.X) :
    (∀ w ∈ (WallLabel.withWalls X Y f).figure.2, n w.2 = 1) ↔
      n (Arrow.mk f) = 1 ∧ n (Arrow.mk (coLeft (A := F.algebra.obj) X.actLeft)) = 1 ∧
        n (Arrow.mk (coRight (A := G.algebra.obj) X.actRight)) = 1 ∧
        n (Arrow.mk Y.actLeft) = 1 ∧ n (Arrow.mk Y.actRight) = 1 := by
  have h {S T : FreeMonoidalCategory (E × Bool)}
      (g : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) :=
    iff_of_eq (congrArg (· = 1) (number_coupon hn g))
  rw [forall_figure_iff]
  simp only [RibbonDiagramB.couponArrows,
    WallLabel.withWalls, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or,
    or_false, or_imp, forall_and, forall_eq]
  exact (and_congr (h _) (and_congr (and_congr (h _) (and_congr (h _) (h _))) (h _))).trans
    (by tauto)

/-- **The walls around a morphism make it a map of bimodules.** -/
theorem act_eval_withWalls (θ : 𝟭 E ≅ 𝟭 E) (f : X.X ⟶ Y.X) :
    F.algebra.obj ◁ RibbonDiagramB.eval θ (WallLabel.withWalls X Y f) ≫ Y.actLeft =
        X.actLeft ≫ RibbonDiagramB.eval θ (WallLabel.withWalls X Y f) ∧
      RibbonDiagramB.eval θ (WallLabel.withWalls X Y f) ▷ G.algebra.obj ≫ Y.actRight =
        X.actRight ≫ RibbonDiagramB.eval θ (WallLabel.withWalls X Y f) := by
  obtain ⟨g, hg⟩ := (WallLabel.range_eval_withWalls θ).le ⟨f, rfl⟩
  have key (e : X.X ⟶ Y.X) (he : g.hom = e) : F.algebra.obj ◁ e ≫ Y.actLeft = X.actLeft ≫ e ∧
      e ▷ G.algebra.obj ≫ Y.actRight = X.actRight ≫ e :=
    he ▸ ⟨g.left_act_hom.symm, g.right_act_hom.symm⟩
  exact key _ hg

end Walls

section Theory

variable {k : Type v} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E}
  [MonObj A] [MonObj B] {F G : WallLabel A B} {θ : 𝟭 E ≅ 𝟭 E} {r : k} (Z : RTTheory k θ r)
  (h : ∀ {S S' : DecoratedSurface E} (M M' : DecoratedCobordism S S'),
    IsEqualInCalculus k θ M M' → Z.map M = Z.map M')

include h

/-- **All states are maps of bimodules** where graphical calculus does not change the maps of
bordisms. -/
theorem commutes_of_mem_sphereStates {X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)}
    {f : X.X ⟶ Y.X} (hf : f ∈ WallLabel.sphereStates Z X Y) :
    F.algebra.obj ◁ f ≫ Y.actLeft = X.actLeft ≫ f ∧
      f ▷ G.algebra.obj ≫ Y.actRight = X.actRight ≫ f := by
  have hF : TensorCat.IsFusion k E := Z.isModular.1.1
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k E := hF.monoidalLinear
  have hle : WallLabel.sphereStates.cylinderImage Z.map Z.unit X Y ⊆ Set.range Bimod.Hom.hom := by
    rintro g ⟨S, C, ball, -, hball, hs, -, hC, v, hv⟩
    obtain ⟨f, rfl⟩ := hs.2 v
    rw [← WallLabel.range_eval_withWalls θ]
    exact ⟨f, hs.1 ((congrArg (fun φ => (Z.unit.hom ≫ φ).hom (1 : k)) (h _ _
      (hball.isEqualInCalculus k (D := .coupon _ _ ((WallLabel.withWalls X Y f).eval θ))
        (D' := WallLabel.withWalls X Y f) rfl))).trans ((hC f).symm.trans hv))⟩
  obtain ⟨g, rfl⟩ := (WallLabel.span_range_hom k).le (Submodule.span_mono hle hf)
  exact ⟨g.left_act_hom.symm, g.right_act_hom.symm⟩

/-- **All maps of bimodules are states** if moreover the states of a sphere with two punctures are
given by the ball with a coupon in it. -/
theorem mem_sphereStates_iff {X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)} (D : BallModel)
    (hD : Function.Bijective fun f : X.X ⟶ Y.X => fillingVector Z.map Z.unit
      (D.filling (.coupon (.of (X.X, true)) (.of (Y.X, true)) f) (.id _))) (f : X.X ⟶ Y.X) :
    f ∈ WallLabel.sphereStates Z X Y ↔ F.algebra.obj ◁ f ≫ Y.actLeft = X.actLeft ≫ f ∧
      f ▷ G.algebra.obj ≫ Y.actRight = X.actRight ≫ f :=
  ⟨commutes_of_mem_sphereStates Z h, fun hf => Submodule.subset_span
    ((WallLabel.cylinderImage_eq_range (fun M N P => Z.isGraphTQFT.1.map_comp M N P)
      (fun S M => Z.isGraphTQFT.1.map_id S M) h D (by exact hD)).ge
        ⟨⟨f, hf.1.symm, hf.2.symm⟩, rfl⟩)⟩

/-- **The states of the sphere between two lines on walls** are then the maps between these lines in
the bicategory of walls. -/
theorem mem_sphereStates_line_iff [Limits.HasCoequalizers E]
    [∀ X : E, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : E, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)] (X Y : F ⟶ G) (D : BallModel)
    (hD : Function.Bijective fun f : X.obj.X ⟶ Y.obj.X => fillingVector Z.map Z.unit
      (D.filling (.coupon (.of (X.obj.X, true)) (.of (Y.obj.X, true)) f) (.id _)))
    (f : X.obj.X ⟶ Y.obj.X) :
    f ∈ WallLabel.sphereStates Z X.obj Y.obj ↔ ∃ g : X ⟶ Y, g.hom.hom = f := by
  rw [mem_sphereStates_iff (F := F) (G := G) (X := X.obj) (Y := Y.obj) Z h D hD]
  exact ⟨fun h => ⟨ObjectProperty.homMk ⟨f, h.1.symm, h.2.symm⟩, rfl⟩,
    fun ⟨g, hg⟩ => hg ▸ ⟨g.hom.left_act_hom.symm, g.hom.right_act_hom.symm⟩⟩

/-- **Two walls are isomorphic in the defect theory exactly if their labels are equivalent**: the
theory has lines between the walls in both directions and, as states of spheres, points that are
inverse to each other between the fusions of these lines and the invisible lines of the walls. -/
theorem nonempty_equivalence_iff [Limits.HasCoequalizers E]
    [∀ X : E, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : E, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)] (D : BallModel)
    (hD : ∀ X Y : E, Function.Bijective fun f : X ⟶ Y => fillingVector Z.map Z.unit
      (D.filling (.coupon (.of (X, true)) (.of (Y, true)) f) (.id _))) :
    Nonempty (Bicategory.Equivalence F G) ↔ ∃ (X : F ⟶ G) (Y : G ⟶ F),
      (∃ f ∈ WallLabel.sphereStates Z (X ≫ Y).obj (𝟙 F : F ⟶ F).obj,
        ∃ g ∈ WallLabel.sphereStates Z (𝟙 F : F ⟶ F).obj (X ≫ Y).obj, f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _) ∧
      ∃ f ∈ WallLabel.sphereStates Z (Y ≫ X).obj (𝟙 G : G ⟶ G).obj,
        ∃ g ∈ WallLabel.sphereStates Z (𝟙 G : G ⟶ G).obj (Y ≫ X).obj, f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  have key {F G : WallLabel A B} (X Y : F ⟶ G) : (∃ f ∈ WallLabel.sphereStates Z X.obj Y.obj,
      ∃ g ∈ WallLabel.sphereStates Z Y.obj X.obj, f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _) ↔
        Nonempty (X ≅ Y) := by
    simp only [mem_sphereStates_line_iff Z h _ _ D (hD _ _)]
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, hf, hg⟩
      exact ⟨f, g, ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ hf),
        ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ hg)⟩
    · rintro ⟨e⟩
      exact ⟨_, ⟨e.hom, rfl⟩, _, ⟨e.inv, rfl⟩, congrArg (·.hom.hom) e.hom_inv_id,
        congrArg (·.hom.hom) e.inv_hom_id⟩
  simp only [key]
  exact ⟨fun ⟨e⟩ => ⟨e.hom, e.inv, ⟨e.unit.symm⟩, ⟨e.counit⟩⟩,
    fun ⟨X, Y, ⟨e⟩, ⟨e'⟩⟩ => ⟨.mkOfAdjointifyCounit e.symm e'⟩⟩

end Theory

section Phases

variable {k : Type v} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] {F G : WallLabel A B} {θ : 𝟭 E ≅ 𝟭 E} {r : k}
  (Z : RTTheory k θ r)

/-- **The phases on both sides of the line change no state.**  For lines over `(A, B)` the states of
the sphere are the morphisms that stay the same when not only the walls but also the phases `A` and
`B` are drawn around them as ribbons. -/
theorem mem_sphereStates_iff_eval_withPhases
    (h : ∀ {S S' : DecoratedSurface E} (M M' : DecoratedCobordism S S'),
      IsEqualInCalculus k θ M M' → Z.map M = Z.map M')
    (hA : TensorCat.IsDeltaSeparableSymmetric A) (hB : TensorCat.IsDeltaSeparableSymmetric B)
    {X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)} (hY : WallLabel.isBimoduleOver F G Y)
    (D : BallModel) (hD : Function.Bijective fun f : X.X ⟶ Y.X => fillingVector Z.map Z.unit
      (D.filling (.coupon (.of (X.X, true)) (.of (Y.X, true)) f) (.id _))) (f : X.X ⟶ Y.X) :
    f ∈ WallLabel.sphereStates Z X Y ↔ (WallLabel.withPhases X Y f).eval θ = f := by
  rw [mem_sphereStates_iff Z h D hD, WallLabel.eval_withPhases hA.comul_mul hB.comul_mul hY]
  have key (e : X.X ⟶ Y.X) (he : e = f) (h : F.algebra.obj ◁ e ≫ Y.actLeft = X.actLeft ≫ e ∧
      e ▷ G.algebra.obj ≫ Y.actRight = X.actRight ≫ e) : F.algebra.obj ◁ f ≫ Y.actLeft =
        X.actLeft ≫ f ∧ f ▷ G.algebra.obj ≫ Y.actRight = X.actRight ≫ f := he ▸ h
  exact ⟨fun hf => WallLabel.eval_withWalls_hom θ ⟨f, hf.1.symm, hf.2.symm⟩,
    fun hf => key _ hf (act_eval_withWalls θ f)⟩

end Phases

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M N : C}

/-- All morphisms respect left actions of the unit. -/
theorem whiskerLeft_unit_act {l : 𝟙_ C ⊗ M ⟶ M} {l' : 𝟙_ C ⊗ N ⟶ N}
    (h : 𝟙 (𝟙_ C) ▷ M ≫ l = (λ_ M).hom) (h' : 𝟙 (𝟙_ C) ▷ N ≫ l' = (λ_ N).hom) (f : M ⟶ N) :
    𝟙_ C ◁ f ≫ l' = l ≫ f := by
  rw [id_whiskerRight, Category.id_comp] at h h'
  rw [h, h', leftUnitor_naturality]

/-- All morphisms respect right actions of the unit. -/
theorem unit_whiskerRight_act {r : M ⊗ 𝟙_ C ⟶ M} {r' : N ⊗ 𝟙_ C ⟶ N}
    (h : M ◁ 𝟙 (𝟙_ C) ≫ r = (ρ_ M).hom) (h' : N ◁ 𝟙 (𝟙_ C) ≫ r' = (ρ_ N).hom) (f : M ⟶ N) :
    f ▷ 𝟙_ C ≫ r' = r ≫ f := by
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h h'
  rw [h, h', rightUnitor_naturality]

end Unit

section Complex

open ComplexLabels TensorCat

attribute [local instance] ComplexLabels.pivotal pairsFrobenius FrobeniusObj.instTensorUnit

/-- The walls in the next two tests are the field and the pairs, which are multiplied in each
coordinate. -/
theorem mul_pairsLabel (a b : Fin 2 → ℂ) : unitLabel.algebra.obj = 𝟙_ (FGModuleCat.{0} ℂ) ∧
    (μ[pairsLabel.algebra.obj] : _ ⟶ pairsObj).hom.hom (a ⊗ₜ[ℂ] b) = a * b :=
  ⟨rfl, rfl⟩

/-- The wall of the pairs as a line on itself. -/
noncomputable def pairs : Bimod (.mk pairsLabel.algebra.obj) (.mk pairsLabel.algebra.obj) :=
  .regular _

/-- The exchange of the two coordinates of the pairs. -/
def exchange : pairs.X ⟶ pairs.X :=
  FGModuleCat.ofHom (LinearMap.funLeft ℂ ℂ (Equiv.swap (0 : Fin 2) 1))

variable {r : ℂ} (Z : RTTheory ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) r)
  (h : ∀ {S S' : DecoratedSurface (FGModuleCat.{0} ℂ)} (M M' : DecoratedCobordism S S'),
    IsEqualInCalculus ℂ (Iso.refl _) M M' → Z.map M = Z.map M')

include h

/-- **The exchange of coordinates is no state** on the wall of the pairs, as it does not commute
with the action of the pairs. -/
theorem exchange_notMem_sphereStates : exchange ∉ WallLabel.sphereStates Z pairs pairs := by
  intro hm
  have h1 := (commutes_of_mem_sphereStates Z h hm).1
  have h2 := congrArg (fun f : pairsObj ⊗ pairsObj ⟶ pairsObj =>
    f.hom.hom ((![1, 0] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, 0] : Fin 2 → ℂ)) 1) h1
  change (![1, 0] : Fin 2 → ℂ) 1 * (![1, 0] : Fin 2 → ℂ) (Equiv.swap (0 : Fin 2) 1 1) =
    (![1, 0] : Fin 2 → ℂ) (Equiv.swap (0 : Fin 2) 1 1) *
      (![1, 0] : Fin 2 → ℂ) (Equiv.swap (0 : Fin 2) 1 1) at h2
  simp at h2

/-- **The states on the wall of the pairs** are the products with a pair. -/
theorem mem_sphereStates_pairs_iff (D : BallModel)
    (hD : Function.Bijective fun f : pairs.X ⟶ pairs.X => fillingVector Z.map Z.unit
      (D.filling (.coupon (.of (pairs.X, true)) (.of (pairs.X, true)) f) (.id _)))
    (f : pairs.X ⟶ pairs.X) : f ∈ WallLabel.sphereStates Z pairs pairs ↔
      ∃ a : Fin 2 → ℂ, f = FGModuleCat.ofHom (LinearMap.mulLeft ℂ a) := by
  rw [mem_sphereStates_iff (F := pairsLabel) (G := pairsLabel) (X := pairs)
    (Y := pairs) Z h D hD]
  constructor
  · intro hf
    let g : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ := f.hom.hom
    refine ⟨g 1, ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
      fun v : Fin 2 → ℂ => ?_))⟩
    have h1 : v * g 1 = g (v * 1) := congrArg (fun f : pairsObj ⊗ pairsObj ⟶ pairsObj =>
      f.hom.hom (v ⊗ₜ[ℂ] (1 : Fin 2 → ℂ))) hf.1
    rw [_root_.mul_one, _root_.mul_comm] at h1
    exact h1.symm
  · rintro ⟨a, rfl⟩
    exact ⟨ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
        fun x y : Fin 2 → ℂ => mul_left_comm x a y)),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
        fun x y : Fin 2 → ℂ => _root_.mul_assoc a x y))⟩

/-- **Transparent walls** leave all states of the sphere with two points. -/
theorem sphereStates_unit (X Y : Bimod (.mk unitLabel.algebra.obj) (.mk unitLabel.algebra.obj))
    (D : BallModel) (hD : Function.Bijective fun f : X.X ⟶ Y.X => fillingVector Z.map Z.unit
      (D.filling (.coupon (.of (X.X, true)) (.of (Y.X, true)) f) (.id _))) :
    WallLabel.sphereStates Z X Y = ⊤ :=
  eq_top_iff.2 fun f _ => (mem_sphereStates_iff (F := unitLabel) (G := unitLabel)
    (X := X) (Y := Y) Z h D hD f).2
    ⟨whiskerLeft_unit_act X.one_actLeft Y.one_actLeft f,
      unit_whiskerRight_act X.actRight_one Y.actRight_one f⟩

end Complex

section Values

variable {E : Type u} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B] {F G : WallLabel A B}
  {X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)} (n : Arrow E → ZMod 2)

omit [BraidedCategory E] [PivotalCategoryB E] in
open Classical in
/-- The values in the next two tests: `1` if all coupons of a graph have the number `1`, else
`0`. -/
theorem couponValue_eq {S T : DecoratedSurface E} (M : DecoratedCobordism S T) :
    couponValue n M = if ∀ w ∈ M.graph.figure.2, n w.2 = 1 then 𝟙 _ else 0 :=
  rfl

variable (hn : ∀ a b : Arrow E, Nonempty (a ≅ b) → n a = n b)

include hn

/-- **The balls with the morphisms must give all states, each once.**  If the values do not tell two
morphisms apart then nothing is in the image. -/
theorem cylinderImage_couponValue_eq_empty {f g : X.X ⟶ Y.X} (hfg : f ≠ g)
    (h : n (Arrow.mk f) = n (Arrow.mk g)) :
    WallLabel.sphereStates.cylinderImage (couponValue n) (Iso.refl _) X Y = ∅ := by
  classical
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨S, C, ball, -, hball, hbij, -⟩
  obtain ⟨p, hp⟩ := exists_forall_ball_iff n hball
  refine hfg (hbij.1 ((fillingVector_couponValue _).trans
    ((if_congr ?_ rfl rfl).trans (fillingVector_couponValue _).symm)))
  refine (hp _).trans (Iff.trans ?_ (hp _).symm)
  rw [forall_figure_iff, forall_figure_iff, couponArrows_coupon hn, couponArrows_coupon hn, h]

/-- **All four ribbon ends of the walls are seen.**  Let the value of a ball say whether all coupons
in it have the number `1`, and let this tell the morphisms apart.  Then the morphism of number `1`
is in the image of the cylinder exactly if the actions and coactions of both walls have this
number. -/
theorem mem_cylinderImage_couponValue_iff
    (hX : Function.Bijective fun f : X.X ⟶ Y.X => n (Arrow.mk f)) (g : X.X ⟶ Y.X)
    (hg : n (Arrow.mk g) = 1) :
    g ∈ WallLabel.sphereStates.cylinderImage (couponValue n) (Iso.refl _) X Y ↔
      n (Arrow.mk (coLeft (A := F.algebra.obj) X.actLeft)) = 1 ∧
        n (Arrow.mk (coRight (A := G.algebra.obj) X.actRight)) = 1 ∧
        n (Arrow.mk Y.actLeft) = 1 ∧ n (Arrow.mk Y.actRight) = 1 := by
  classical
  constructor
  · rintro ⟨S, C, ball, -, hball, hbij, -, hC, v, hv⟩
    obtain ⟨p, hp⟩ := exists_forall_ball_iff n hball
    have hs (D) (h : IsOne n (ball D).graph.figure) :
        fillingVector (couponValue n) (Iso.refl _) (ball D) = (1 : ZMod 2) :=
      (fillingVector_couponValue _).trans (if_pos h)
    have hs' (D) (h : ¬ IsOne n (ball D).graph.figure) :
        fillingVector (couponValue n) (Iso.refl _) (ball D) = (0 : ZMod 2) :=
      (fillingVector_couponValue _).trans (if_neg h)
    obtain ⟨f, hf⟩ := hbij.2 (1 : ZMod 2)
    have hp' : p := by
      by_contra h
      exact zero_ne_one (α := ZMod 2) ((hs' _ fun h' => h ((hp _).1 h').2).symm.trans hf)
    have hg' := hs (.coupon _ _ g)
      ((hp _).2 ⟨(forall_figure_iff _).2 ((couponArrows_coupon hn g).2 hg), hp'⟩)
    have hC' : IsOne n C.graph.figure := by
      by_contra h
      exact zero_ne_one (α := ZMod 2)
        ((couponValue_apply_of_not h v).symm.trans (hv.trans hg'))
    have h2 : IsOne n (ball (WallLabel.withWalls X Y g)).graph.figure := by
      by_contra h
      exact zero_ne_one (α := ZMod 2)
        ((hs' _ h).symm.trans ((hC g).symm.trans ((couponValue_apply hC' _).trans hg')))
    exact ((forall_withWalls_iff hn g).1 ((hp _).1 h2).1).2
  · intro h
    obtain ⟨B⟩ := BallModel.nonempty
    have hs := B.fillingVector_filling_coupon hn (X := X.X) (Y := Y.X)
    exact ⟨B.surface X.X Y.X, B.cylinder (.id _), fun D => B.filling D (.id _),
      isTwicePuncturedSphere_surface B _ _, isBallWith_filling B _,
      (congrArg Function.Bijective (funext hs)).mpr hX, B.exists_isCylinderMap _,
      fun f => (B.couponValue_cylinder_id _).trans ((hs f).trans (B.fillingVector_filling
        ((forall_figure_iff _).symm.trans
          ((forall_withWalls_iff hn f).trans (and_iff_left h)))).symm),
      _, B.couponValue_cylinder_id _⟩

end Values

end Supplements.SphereStatesSanity
