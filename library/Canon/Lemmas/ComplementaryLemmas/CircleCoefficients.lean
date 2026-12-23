import Canon.Lemmas.ComplementaryLemmas.CircleCoefficients.Localization
import Canon.Lemmas.ComplementaryLemmas.CircleCoefficients.Ribbon
import Canon.Lemmas.ComplementaryLemmas.FibrationsOver
import Canon.Lemmas.HomotopyGroup.Basic

/-!
# Cohomology of the pseudo-circle with integral coefficients

The product of the pseudo-circle with the circle is a fibration over the pseudo-circle whose fibres
are circles, so that maps to it over the pseudo-circle stand for cohomology classes of degree one
with integral coefficients. All its sections are constant, and any two of them are joined by a path
of sections. In the homotopy category of fibrations over the pseudo-circle, however, there is a map
from the base that is not the class of a constant section.

## Main definitions

* `ComplementaryLemmas.FibrationsOver.const`: a fibration as a constant diagram of fibrations.
* `ComplementaryLemmas.PseudoCircle.circleBundle`: the product of the pseudo-circle with the circle.
* `ComplementaryLemmas.PseudoCircle.constSection`: its constant sections.

## Main results

* `ComplementaryLemmas.PseudoCircle.exists_eq_constSection`: every section is constant.
* `ComplementaryLemmas.PseudoCircle.exists_path_section`: two sections are joined by a path of sections.
* `ComplementaryLemmas.PseudoCircle.exists_ne_map_constSection`: in the homotopy category there is another
  map from the base.
* `ComplementaryLemmas.PseudoCircle.pathConnectedSpace_fibre`,
  `ComplementaryLemmas.PseudoCircle.subsingleton_homotopyGroup_fibre`,
  `ComplementaryLemmas.PseudoCircle.mul_comm_fibre`: the homotopy groups of the fibres.
-/

open CategoryTheory HomotopicalAlgebra Topology KTheory DeltaGeneratedQuillen unitInterval
open scoped DeltaGenerated.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas

namespace FibrationsOver

variable {M J : Type*} [Category* M] [ModelCategory M] [Category* J]

/-- Maps between fibrations over a diagram that agree in the homotopy category agree at every
level in the homotopy category of the model category. -/
theorem map_left_app_eq {C : J ⥤ M} {X Y : FibrationsOver C} {f g : X ⟶ Y}
    (h : (FibrationsOver.weakEquivalences C).Q.map f = (FibrationsOver.weakEquivalences C).Q.map g)
    (j : J) : (HomotopicalAlgebra.weakEquivalences M).Q.map (f.hom.left.app j) =
      (HomotopicalAlgebra.weakEquivalences M).Q.map (g.hom.left.app j) := by
  refine AreEqualizedByLocalization.map_eq_of_isInvertedBy (W := FibrationsOver.weakEquivalences C)
    h (ObjectProperty.ι _ ⋙ Over.forget C ⋙ (evaluation J M).obj j ⋙
      (HomotopicalAlgebra.weakEquivalences M).Q) fun X Y f hf => ?_
  exact MorphismProperty.Q_inverts _ _ (hf j)

variable (J) {B E E' : M}

/-- A fibration as a constant diagram of fibrations. -/
abbrev const (q : E ⟶ B) [Fibration q] : FibrationsOver ((Functor.const J).obj B) :=
  ⟨Over.mk ((Functor.const J).map q), fun _ => mem_fibrations q⟩

/-- A map between fibrations as a map of constant diagrams. -/
abbrev constMap {q : E ⟶ B} {q' : E' ⟶ B} [Fibration q] [Fibration q'] (f : E ⟶ E')
    (h : f ≫ q' = q) : const J q ⟶ const J q' :=
  ObjectProperty.homMk (Over.homMk ((Functor.const J).map f) (by simp [← h]))

end FibrationsOver

namespace PseudoCircle

open KTheory.PseudoCircle

/-- The path through a closed point of the pseudo-circle is an open map. -/
theorem isOpenMap_path (z : PseudoCircle) (hz : z = a ∨ z = b) : IsOpenMap (path z hz) := by
  intro s hs h
  have h0 : s ∈ 𝓝 (0 : ℝ) := by
    obtain ⟨t, ht, h⟩ | ⟨t, ht, h⟩ := h <;> rcases lt_trichotomy t 0 with h' | rfl | h' <;>
      first
        | exact hs.mem_nhds ht
        | simp [path, h', h'.not_gt] at h
  obtain ⟨t, ht, hts⟩ := ((frequently_lt_nhds (0 : ℝ)).and_eventually h0).exists
  obtain ⟨t', ht', hts'⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually h0).exists
  exact ⟨⟨t, hts, by simp [path, ht]⟩, t', hts', by simp [path, ht', not_lt_of_gt ht']⟩

instance deltaGeneratedSpace_plane : DeltaGeneratedSpace (ℝ × ℝ) :=
  (Homeomorph.finTwoArrow (X := ℝ)).isQuotientMap.isGeneratedBy

instance deltaGeneratedSpace_prod_circle : DeltaGeneratedSpace (PseudoCircle × Circle) := by
  let f : (Σ _ : {z : PseudoCircle // z = a ∨ z = b}, ℝ × ℝ) → PseudoCircle × Circle :=
    fun x => (path x.1.1 x.1.2 x.2.1, Circle.exp x.2.2)
  have hf : Continuous f := continuous_sigma fun z => ((path z.1 z.2).continuous.comp
    continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd)
  have ho : IsOpenMap f := isOpenMap_sigma.2 fun z =>
    (isOpenMap_path z.1 z.2).prodMap isOpenQuotientMap_circleExp.isOpenMap
  refine (ho.isQuotientMap hf fun x => ?_).isGeneratedBy
  obtain ⟨y, u⟩ := x
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  cases y
  exacts [⟨⟨⟨a, .inl rfl⟩, 0, t⟩, by simp [f, path]⟩, ⟨⟨⟨b, .inr rfl⟩, 0, t⟩, by simp [f, path]⟩,
    ⟨⟨⟨a, .inl rfl⟩, -1, t⟩, by simp [f, path]⟩, ⟨⟨⟨a, .inl rfl⟩, 1, t⟩, by norm_num [f, path]⟩]

/-- The projection from the product with the circle. -/
def fst : DeltaGenerated.of (PseudoCircle × Circle) ⟶ DeltaGenerated.of PseudoCircle :=
  ObjectProperty.homMk (TopCat.ofHom .fst)

instance fibration_fst : Fibration fst :=
  (fibration_iff _).2 fun n g H h =>
    ⟨H.prodMk ⟨fun y => (g y.1).2, by fun_prop⟩, fun c => Prod.ext (h c) rfl, rfl⟩

/-- The fibres of the projection are circles. -/
def fibreHomeomorph (x : DeltaGenerated.of PseudoCircle) :
    Circle ≃ₜ {y : DeltaGenerated.of (PseudoCircle × Circle) // fst.hom.hom y = x} where
  toFun u := ⟨(x, u), rfl⟩
  invFun y := y.1.2
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext y.2.symm rfl)
  continuous_toFun := Continuous.subtype_mk (Continuous.prodMk_right x) _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

/-- The line covers the fibres of the projection. -/
theorem isAddQuotientCoveringMap_fibre (x : DeltaGenerated.of PseudoCircle) :
    IsAddQuotientCoveringMap (fibreHomeomorph x ∘ Circle.exp)
      (AddSubgroup.zmultiples (2 * Real.pi)) :=
  Circle.isAddQuotientCoveringMap_exp.homeomorph_comp (fibreHomeomorph x)

/-- The fibres of the projection are path-connected. -/
theorem pathConnectedSpace_fibre (x : DeltaGenerated.of PseudoCircle) :
    PathConnectedSpace {y : DeltaGenerated.of (PseudoCircle × Circle) // fst.hom.hom y = x} :=
  (isAddQuotientCoveringMap_fibre x).surjective.pathConnectedSpace
    (isAddQuotientCoveringMap_fibre x).continuous

/-- The higher homotopy groups of the fibres of the projection are trivial. -/
theorem subsingleton_homotopyGroup_fibre (x : DeltaGenerated.of PseudoCircle) {i : ℕ} (hi : 1 < i)
    (y : {y : DeltaGenerated.of (PseudoCircle × Circle) // fst.hom.hom y = x}) :
    Subsingleton (HomotopyGroup.Pi i _ y) := by
  have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.2 hi
  obtain ⟨t, rfl⟩ := (isAddQuotientCoveringMap_fibre x).surjective y
  exact ((isAddQuotientCoveringMap_fibre x).isCoveringMap.subsingleton_homotopyGroup_iff t).2
    (HomotopyGroup.subsingleton_of_module t)

/-- The fundamental groups of the fibres of the projection are commutative. -/
theorem mul_comm_fibre (x : DeltaGenerated.of PseudoCircle)
    (y : {y : DeltaGenerated.of (PseudoCircle × Circle) // fst.hom.hom y = x})
    (g h : HomotopyGroup.Pi 1 _ y) : g * h = h * g := by
  obtain ⟨t, rfl⟩ := (isAddQuotientCoveringMap_fibre x).surjective y
  apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
  apply (isAddQuotientCoveringMap_fibre x).fundamentalGroupToMulOpposite_injective ⟨t, rfl⟩
  simp only [map_mul]
  exact mul_comm _ _

variable (J : Type*) [Category* J]

/-- The pseudo-circle as a fibration over itself. -/
abbrev base : FibrationsOver ((Functor.const J).obj (DeltaGenerated.of PseudoCircle)) :=
  FibrationsOver.const J (𝟙 _)

/-- The product with the circle as a fibration over the pseudo-circle. -/
abbrev circleBundle : FibrationsOver ((Functor.const J).obj (DeltaGenerated.of PseudoCircle)) :=
  FibrationsOver.const J fst

/-- The section of the product with the circle with a given constant value. -/
abbrev constSection (u : Circle) : base J ⟶ circleBundle J :=
  FibrationsOver.constMap J (ObjectProperty.homMk (TopCat.ofHom (.prodMk (.id _) (.const _ u)))) rfl

/-- The sections of the product with the circle are constant. -/
theorem exists_eq_constSection [Unique J] (s : base J ⟶ circleBundle J) :
    ∃ u, s = constSection J u := by
  let g : C(PseudoCircle, PseudoCircle × Circle) := (s.hom.left.app default).hom.hom
  have h1 (x) : (g x).1 = x :=
    congrArg (fun k => (k.app default).hom.hom x) (Over.w s.hom)
  have h2 (x) : (g x).2 = (g a).2 := apply_eq (.comp .snd g) x a
  refine ⟨(g a).2, ?_⟩
  ext j x
  obtain rfl := Unique.eq_default j
  exact Prod.ext (h1 x) (h2 x)

/-- Two sections of the product with the circle are joined by a path of sections. -/
theorem exists_path_section [Unique J] (s t : base J ⟶ circleBundle J) :
    ∃ H : I → (base J ⟶ circleBundle J), H 0 = s ∧ H 1 = t ∧
      ∀ j, Continuous fun r => ((H r).hom.left.app j).hom.hom := by
  obtain ⟨u, rfl⟩ := exists_eq_constSection J s
  obtain ⟨v, rfl⟩ := exists_eq_constSection J t
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨γ⟩ := PathConnectedSpace.joined u v
  refine ⟨fun r => constSection J (γ r), by simp, by simp, fun j => ?_⟩
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_snd.prodMk (γ.continuous.comp continuous_fst)

/-- In the homotopy category of fibrations there is a map from the pseudo-circle to its product with
the circle that is not the class of a constant section. -/
theorem exists_ne_map_constSection [Nonempty J] :
    ∃ c : (FibrationsOver.weakEquivalences _).Q.obj (base J) ⟶
      (FibrationsOver.weakEquivalences _).Q.obj (circleBundle J),
      ∀ u, c ≠ (FibrationsOver.weakEquivalences _).Q.map (constSection J u) := by
  let ε : C(DeltaGeneratedSpace.of (Y := Ribbon), Ribbon) :=
    ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  let D := DeltaGenerated.of (DeltaGeneratedSpace.of (Y := Ribbon))
  let w : D ⟶ DeltaGenerated.of PseudoCircle :=
    ObjectProperty.homMk (TopCat.ofHom (Ribbon.proj.comp ε))
  have key : HasCubeLifts (Ribbon.proj.comp ε) := fun n f F h => by
    obtain ⟨L, hL, hF⟩ := Ribbon.hasCubeLifts_proj n (ε.comp f) F h
    exact ⟨⟨WithGeneratedByTopology.equiv.symm ∘ L,
      (IsGeneratedBy.equiv_symm_comp_continuous_iff _ _).2 L.continuous⟩,
      fun b => WithGeneratedByTopology.equiv.injective (hL b), hF⟩
  have hw : Igen.rlp w := igen_rlp_of_hasCubeLifts w key
  rw [h2] at hw
  have : Fibration w := (fibration_iff _).2 hw.2
  let w' : FibrationsOver.const J w ⟶ base J := FibrationsOver.constMap J w (Category.comp_id w)
  let f : FibrationsOver.const J w ⟶ circleBundle J := FibrationsOver.constMap J
    (ObjectProperty.homMk (TopCat.ofHom ((Ribbon.proj.comp ε).prodMk (Ribbon.toCircle.comp ε)))) rfl
  have : IsIso ((FibrationsOver.weakEquivalences _).Q.map w') :=
    MorphismProperty.Q_inverts _ _ fun _ => hw.1
  refine ⟨inv ((FibrationsOver.weakEquivalences _).Q.map w') ≫
    (FibrationsOver.weakEquivalences _).Q.map f, fun u h => ?_⟩
  have h1 := FibrationsOver.map_left_app_eq (f := f) (g := w' ≫ constSection J u)
    (by rw [Functor.map_comp, ← h, IsIso.hom_inv_id_assoc]) (Classical.arbitrary J)
  let g : DeltaGenerated.of Circle ⟶ D := ObjectProperty.homMk (TopCat.ofHom
    ⟨WithGeneratedByTopology.equiv.symm ∘ Ribbon.ofCircle,
      (IsGeneratedBy.equiv_symm_comp_continuous_iff _ _).2 Ribbon.ofCircle.continuous⟩)
  let snd : DeltaGenerated.of (PseudoCircle × Circle) ⟶ DeltaGenerated.of Circle :=
    ObjectProperty.homMk (TopCat.ofHom .snd)
  have h3 := congrArg (fun k => (HomotopicalAlgebra.weakEquivalences DeltaGenerated).Q.map g ≫ k ≫
    (HomotopicalAlgebra.weakEquivalences DeltaGenerated).Q.map snd) h1
  simp only [← Functor.map_comp] at h3
  refine map_id_circle_ne_map_const _ (fun z => rfl) (h3.symm.trans (congrArg _ ?_))
  ext z
  exact congrArg Subtype.val (Ribbon.toCircle_ofCircle z)

end PseudoCircle

end ComplementaryLemmas
