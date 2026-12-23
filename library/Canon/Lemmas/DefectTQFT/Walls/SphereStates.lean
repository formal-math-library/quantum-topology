/-
The states of a sphere with two walls are the maps of bimodules.
-/
import Canon.DefectTQFT.Walls.SphereStates
import Canon.Lemmas.Supplements.CollarDrawings.Frames

/-!
# The states of a sphere with two walls

A morphism between two lines with the walls drawn as ribbons around it has as its value the average
of the morphism over the algebras of the walls.  These averages are the maps of bimodules.

## Main results

* `DefectTQFT.WallLabel.range_eval_withWalls`: the averages are the maps of bimodules.
* `DefectTQFT.WallLabel.cylinderImage_subset_range`: all states are maps of bimodules in every
  theory that respects graphical calculus.
* `DefectTQFT.WallLabel.cylinderImage_eq_range`: **the states are the maps of bimodules** in every
  theory that respects graphical calculus, if the fillings of the sphere with two punctures by a
  ball with a coupon are its states.
* `DefectTQFT.WallLabel.span_range_hom`: the maps of bimodules form a subspace.
-/

universe w v u

open BordismB CategoryTheory ComonObj DGGPR MonObj MonoidalCategory RibbonGraphB
open FurtherTheorems.GeneralisedOrbifolds

namespace Supplements

open FurtherTheorems.GeneralisedOrbifolds

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [RightRigidCategory E]

variable (k : Type v) [Field k] [BraidedCategory E] [Preadditive E] [Linear k E] {θ : 𝟭 E ≅ 𝟭 E} in
/-- In graphical calculus a ball only sees the value of the drawing in it. -/
theorem IsBallWith.isEqualInCalculus {S : DecoratedSurface E}
    {x y : FreeMonoidalCategory (E × Bool)}
    {ball : RibbonDiagramB E x y → DecoratedCobordism DecoratedSurface.empty S}
    (h : IsBallWith ball) {D D' : RibbonDiagramB E x y} (e : D.eval θ = D'.eval θ) :
    IsEqualInCalculus k θ (ball D) (ball D') := by
  obtain ⟨W, β, T, K, -, hβ, h⟩ := h
  rw [(h D).1, (h D').1]
  choose Λ hΛ using fun i => ((![D, D'] : Fin 2 → RibbonDiagramB E x y) i).isDrawn
  refine ⟨BordismB.Equiv.refl _, Submodule.subset_span (Or.inr ⟨W, 0, 2, ![1, -1], ![K D, K D'],
    ⟨β, x, y, Λ, ![D, D'], hβ, ?_, ?_, fun i => ⟨Λ i, .refl _, hΛ i⟩, ?_⟩, ?_⟩)⟩
  · simp [Fin.forall_fin_two, (h D).2.2, (h D').2.2]
  · exact Fin.forall_fin_two.2 ⟨(h D).2.1.trans (congrArg _ (hΛ 0).symm),
      (h D').2.1.trans (congrArg _ (hΛ 1).symm)⟩
  · rw [Fin.sum_univ_two]
    refine (congrArg (1 • · + -1 • D'.eval θ) e).trans ?_
    simp
  · simp [sub_eq_add_neg]

/-- The fillings of the sphere with two punctures. -/
theorem BallModel.isBallWith (B : BallModel) {X Y : E}
    (N : RibbonDiagramB E (row X Y) (row X Y)) : IsBallWith fun D => B.filling D N := by
  obtain ⟨β, T, hβ, -, h⟩ := B.exists_cube X Y
  exact ⟨B.ball, β, T N, fun D => (B.filling D N).graph, B.nonempty_ball, hβ,
    fun D => ⟨rfl, h D N⟩⟩

end Supplements

namespace DefectTQFT

section Average

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B M N : C} [FrobeniusObj A]

/-- The average over `A` of a map between modules is a map of modules. -/
theorem whiskerLeft_coLeft_act {l : A ⊗ M ⟶ M} {l' : A ⊗ N ⟶ N}
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l)
    (mul_l' : μ[A] ▷ N ≫ l' = (α_ A A N).hom ≫ A ◁ l' ≫ l') (f : M ⟶ N) :
    A ◁ (coLeft l ≫ A ◁ f ≫ l') ≫ l' = l ≫ coLeft l ≫ A ◁ f ≫ l' := by
  rw [act_coLeft_assoc mul_l, ← coLeft_contraction]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, mul_l']
  simp

/-- The average over `A` of a map between right modules is a map of right modules. -/
theorem coRight_act_whiskerRight {r : M ⊗ A ⟶ M} {r' : N ⊗ A ⟶ N}
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (mul_r' : N ◁ μ[A] ≫ r' = (α_ N A A).inv ≫ r' ▷ A ≫ r') (f : M ⟶ N) :
    (coRight r ≫ f ▷ A ≫ r') ▷ A ≫ r' = r ≫ coRight r ≫ f ▷ A ≫ r' := by
  rw [act_coRight_assoc mul_r, ← coRight_contraction]
  simp only [Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, mul_r']
  simp

/-- The average over `A` of a map that respects right actions of `B` respects them. -/
theorem coLeft_act_whiskerRight {l : A ⊗ M ⟶ M} {l' : A ⊗ N ⟶ N} {r : M ⊗ B ⟶ M} {r' : N ⊗ B ⟶ N}
    (h : l ▷ B ≫ r = (α_ A M B).hom ≫ A ◁ r ≫ l) (h' : l' ▷ B ≫ r' = (α_ A N B).hom ≫ A ◁ r' ≫ l')
    {f : M ⟶ N} (hf : f ▷ B ≫ r' = r ≫ f) :
    (coLeft l ≫ A ◁ f ≫ l') ▷ B ≫ r' = r ≫ coLeft l ≫ A ◁ f ≫ l' := by
  have h0 : r ≫ coLeft l = coLeft l ▷ B ≫ (α_ A M B).hom ≫ A ◁ r := by
    rw [coLeft_natural (l := actFirstLeft l B) (l' := l) (f := r) (by simp [actFirstLeft, h]),
      coLeft_actFirstLeft, Category.assoc]
  rw [reassoc_of% h0]
  simp only [comp_whiskerRight, Category.assoc, h']
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hf]
  simp

end Average

namespace WallLabel

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B] {F G : WallLabel A B}
  {X Y : Bimod (.mk F.algebra.obj) (.mk G.algebra.obj)}

/-- The value of a morphism with the walls around it. -/
theorem eval_withWalls (θ : 𝟭 E ≅ 𝟭 E) (f : X.X ⟶ Y.X) :
    RibbonDiagramB.eval θ (withWalls X Y f) =
      coLeft (A := F.algebra.obj) X.actLeft ≫ F.algebra.obj ◁
        (coRight (A := G.algebra.obj) X.actRight ≫ f ▷ G.algebra.obj ≫ Y.actRight) ≫
          Y.actLeft := by
  change 𝟙 _ ≫ (coLeft (A := F.algebra.obj) X.actLeft ≫ (𝟙 _ ⊗ₘ
    (coRight (A := G.algebra.obj) X.actRight ≫ (f ⊗ₘ 𝟙 _) ≫ Y.actRight)) ≫
      Y.actLeft) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, id_tensorHom, tensorHom_id]

/-- The walls do not change a map of bimodules. -/
theorem eval_withWalls_hom (θ : 𝟭 E ≅ 𝟭 E) (g : X ⟶ Y) :
    RibbonDiagramB.eval θ (withWalls X Y g.hom) = g.hom := by
  rw [eval_withWalls, ← g.right_act_hom, coRight_act_assoc (A := G.algebra.obj)
    G.isDeltaSeparableSymmetric.comul_mul X.actRight_one X.right_assoc]
  refine (congrArg (_ ≫ ·) g.left_act_hom.symm).trans ?_
  exact coLeft_act_assoc (A := F.algebra.obj) F.isDeltaSeparableSymmetric.comul_mul
    X.one_actLeft X.left_assoc g.hom

/-- **The walls around the morphisms project onto the maps of bimodules.** -/
theorem range_eval_withWalls (θ : 𝟭 E ≅ 𝟭 E) :
    (Set.range fun f : X.X ⟶ Y.X => RibbonDiagramB.eval θ (withWalls X Y f)) =
      Set.range Bimod.Hom.hom := by
  refine Set.Subset.antisymm ?_ fun _ ⟨g, hg⟩ => ⟨g.hom, (eval_withWalls_hom θ g).trans hg⟩
  rintro _ ⟨f, rfl⟩
  have hr := coRight_act_whiskerRight (A := G.algebra.obj) X.right_assoc Y.right_assoc f
  have h1 := whiskerLeft_coLeft_act (A := F.algebra.obj) X.left_assoc Y.left_assoc
    (coRight (A := G.algebra.obj) X.actRight ≫ f ▷ G.algebra.obj ≫ Y.actRight)
  have h2 := coLeft_act_whiskerRight (A := F.algebra.obj) X.middle_assoc Y.middle_assoc hr
  rw [← eval_withWalls θ] at h1 h2
  exact ⟨⟨_, h1.symm, h2.symm⟩, rfl⟩

variable (k : Type*) [CommRing k] [Preadditive E] [Linear k E] in
/-- **The maps of bimodules form a subspace.** -/
theorem span_range_hom [MonoidalPreadditive E] [MonoidalLinear k E] :
    (Submodule.span k (Set.range (Bimod.Hom.hom : Bimod.Hom X Y → _)) : Set (X.X ⟶ Y.X)) =
      Set.range Bimod.Hom.hom := by
  let S : Submodule k (X.X ⟶ Y.X) :=
    { carrier := Set.range Bimod.Hom.hom
      zero_mem' := ⟨⟨0, by simp, by simp⟩, rfl⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨⟨f.hom + g.hom, by simp [f.left_act_hom, g.left_act_hom],
          by simp [f.right_act_hom, g.right_act_hom]⟩, rfl⟩
      smul_mem' := by
        rintro c _ ⟨f, rfl⟩
        exact ⟨⟨c • f.hom, by simp [f.left_act_hom], by simp [f.right_act_hom]⟩, rfl⟩ }
  exact congrArg SetLike.coe (Submodule.span_eq S)

variable {k : Type v} [Field k] [Preadditive E] [Linear k E] {θ : 𝟭 E ≅ 𝟭 E}
  {obj : DecoratedSurface E → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface E}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

open Supplements in
/-- **All states are maps of bimodules** in every theory that respects graphical calculus. -/
theorem cylinderImage_subset_range
    (hcalc : ∀ {S T : DecoratedSurface E} (M N : DecoratedCobordism S T),
      IsEqualInCalculus k θ M N → map M = map N) :
    sphereStates.cylinderImage map u X Y ⊆ Set.range Bimod.Hom.hom := by
  rintro g ⟨S, C, ball, -, hball, hs, -, hC, v, hv⟩
  rw [← range_eval_withWalls θ]
  obtain ⟨f, rfl⟩ := hs.2 v
  have h : fillingVector map u (ball (.coupon _ _ ((withWalls X Y f).eval θ))) =
      fillingVector map u (ball (withWalls X Y f)) :=
    congrArg (fun f => (u.hom ≫ f).hom (1 : k)) (hcalc _ _ (hball.isEqualInCalculus k rfl))
  exact ⟨f, hs.1 (h.trans ((hC f).symm.trans hv))⟩

open Supplements in
/-- **The states are the maps of bimodules** in every theory that respects composition, identities
and graphical calculus, if the fillings of a sphere with two punctures by a ball with a coupon are
its states. -/
theorem cylinderImage_eq_range
    (hcomp : ∀ {S T U : DecoratedSurface E} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) (P : DecoratedCobordism S U), M.IsGluing N P →
        map P = map M ≫ map N)
    (hid : ∀ (S : DecoratedSurface E) (M : DecoratedCobordism S S),
      M.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → map M = 𝟙 (obj S))
    (hcalc : ∀ {S T : DecoratedSurface E} (M N : DecoratedCobordism S T),
      IsEqualInCalculus k θ M N → map M = map N)
    (B : BallModel) (hB : Function.Bijective fun f : X.X ⟶ Y.X => fillingVector map u
      (B.filling (.coupon (.of (X.X, true)) (.of (Y.X, true)) f) (.id _))) :
    sphereStates.cylinderImage map u X Y = Set.range Bimod.Hom.hom := by
  refine Set.Subset.antisymm (cylinderImage_subset_range hcalc) ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨U, hU⟩ := B.exists_cylinder u hcomp hid hcalc
    (coLeft (A := F.algebra.obj) X.actLeft ≫
      F.algebra.obj ◁ coRight (A := G.algebra.obj) X.actRight)
    (F.algebra.obj ◁ Y.actRight ≫ Y.actLeft)
  have hball := B.isBallWith (.id (BallModel.row X.X Y.X))
  have hC (f : X.X ⟶ Y.X) := hU (.coupon _ _ f) (withWalls X Y f) (by
    refine (eval_withWalls θ f).trans ?_
    simp [RibbonDiagramB.eval])
  exact ⟨B.surface X.X Y.X, B.cylinder U, _, ⟨B.nonempty_sphere, B.exists_marks X.X Y.X⟩, hball,
    hB, B.exists_isCylinderMap U, hC, _, (hC g.hom).trans (congrArg
      (fun f => (u.hom ≫ f).hom (1 : k))
      (hcalc _ _ (hball.isEqualInCalculus k (eval_withWalls_hom θ g))))⟩

end WallLabel

end DefectTQFT
