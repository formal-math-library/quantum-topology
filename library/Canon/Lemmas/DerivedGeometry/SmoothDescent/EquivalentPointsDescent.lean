import Canon.DerivedGeometry.CechPrestack.Strict
import Canon.DerivedGeometry.DiagramModules
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.MarkedDescent.HomotopyInverse
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Descent along the points equivalent to those of a diagram

A diagram `a : K ⟶ P` whose equivalences lift to it is a retract up to homotopy over `P` of the
points equivalent to its images, so descent along a pullback of `a` passes to the same pullback
of the equivalent points.  The equivalences lift to full simplicial subsets closed under
equivalence and to Čech nerves of left fibrations.

## Main results

* `DerivedGeometry.descends_toBase_equivalentPoints_iff`
* `DerivedGeometry.exists_equivalentPoints_lift_cechNerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (family toBase toFamily toFamily_comp range_lift_le_family)

noncomputable section

namespace InfinityCat.invertibleArrows

variable {T T' C : SSet.{u}}

/-- The cylinder of a family of invertible arrows. -/
def cylinder (g : T ⟶ (invertibleArrows C : SSet.{u})) : T ⊗ Δ[1] ⟶ C :=
  (β_ T Δ[1]).hom ≫ uncurry (g ≫ (invertibleArrows C).ι)

/-- The ends of the cylinder of a family are its evaluations. -/
theorem cylinder_ev (g : T ⟶ (invertibleArrows C : SSet.{u})) (i : Fin 2) :
    lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ cylinder g = g ≫ ev C i :=
  (comp_ev g i).symm

/-- Families of invertible arrows are determined by their cylinders. -/
theorem cylinder_injective {g g' : T ⟶ (invertibleArrows C : SSet.{u})}
    (h : cylinder g = cylinder g') : g = g' :=
  (cancel_mono (invertibleArrows C).ι).1 (uncurry_injective ((cancel_epi _).1 h))

/-- The cylinder of a restricted family. -/
theorem cylinder_comp (x : T' ⟶ T) (g : T ⟶ (invertibleArrows C : SSet.{u})) :
    cylinder (x ≫ g) = x ▷ Δ[1] ≫ cylinder g := by
  rw [cylinder, Category.assoc, uncurry_natural_left,
    ← BraidedCategory.braiding_naturality_left_assoc, cylinder]

/-- The cylinder of a family of invertible arrows is invertible. -/
theorem isInvertibleTransformation_cylinder [Quasicategory C]
    (g : T ⟶ (invertibleArrows C : SSet.{u})) : IsInvertibleTransformation (cylinder g) := fun t => by
  have h := (vertex_mem_fullSubcomplex_iff _).1 (g.app _ t).2
  change C.IsInvertibleEdge (SSet.yonedaEquiv (homOfVertex
    ((g ≫ (invertibleArrows C).ι).app _ t))) at h
  rw [homOfVertex_app] at h
  exact (InfinityCat.isInvertibleEdge_iff_edge _).2 h

/-- The cylinder of the family of a cylinder. -/
theorem cylinder_ofCylinder [Quasicategory C] (H : T ⊗ Δ[1] ⟶ C)
    (hH : IsInvertibleTransformation H) : cylinder (ofCylinder H hH) = H :=
  uncurry_ofCylinder H hH

/-- The square from each component of a transformation to the constant arrow at its end. -/
def endSquare (h : T ⊗ Δ[1] ⟶ C) : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  (α_ T Δ[1] Δ[1]).hom ≫ T ◁ supSquare ≫ h

/-- The square starts with the transformation. -/
theorem ι₀_endSquare (h : T ⊗ Δ[1] ⟶ C) : (ι₀ : T ⊗ Δ[1] ⟶ _) ≫ endSquare h = h := by
  have e : (ι₀ : T ⊗ Δ[1] ⟶ _) ≫ (α_ T Δ[1] Δ[1]).hom ≫ T ◁ supSquare = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [ι₀]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd, Category.id_comp]
      refine Eq.trans ?_ (lift_const_zero_supSquare (snd T Δ[1]))
      rw [← Category.assoc, ← Category.assoc]
      congr 1
  rw [endSquare, reassoc_of% e]

/-- The square ends constantly. -/
theorem ι₁_endSquare (h : T ⊗ Δ[1] ⟶ C) :
    (ι₁ : T ⊗ Δ[1] ⟶ _) ≫ endSquare h = fst _ _ ≫ ι₁ ≫ h := by
  have e : (ι₁ : T ⊗ Δ[1] ⟶ _) ≫ (α_ T Δ[1] Δ[1]).hom ≫ T ◁ supSquare = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [ι₁]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd]
      refine Eq.trans (Eq.trans ?_ (lift_const_one_supSquare (snd T Δ[1]))) (by simp [ι₁])
      rw [← Category.assoc, ← Category.assoc]
      congr 1
  rw [endSquare, reassoc_of% e]

/-- At the start of the first parameter the square is the transformation. -/
theorem whiskerRight_ι₀_endSquare (h : T ⊗ Δ[1] ⟶ C) : ι₀ ▷ Δ[1] ≫ endSquare h = h := by
  have e : ι₀ ▷ Δ[1] ≫ (α_ T Δ[1] Δ[1]).hom ≫ T ◁ supSquare = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [ι₀]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd, Category.id_comp]
      refine Eq.trans ?_ (lift_zero_const_supSquare (snd T Δ[1]))
      rw [← Category.assoc, ← Category.assoc]
      congr 1
  rw [endSquare, reassoc_of% e]

/-- At the end of the first parameter the square is constant. -/
theorem whiskerRight_ι₁_endSquare (h : T ⊗ Δ[1] ⟶ C) :
    ι₁ ▷ Δ[1] ≫ endSquare h = fst _ _ ≫ ι₁ ≫ h := by
  have e : ι₁ ▷ Δ[1] ≫ (α_ T Δ[1] Δ[1]).hom ≫ T ◁ supSquare = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [ι₁]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd]
      refine Eq.trans (Eq.trans ?_ (lift_one_const_supSquare (snd T Δ[1]))) (by simp [ι₁])
      rw [← Category.assoc, ← Category.assoc]
      congr 1
  rw [endSquare, reassoc_of% e]

/-- The square of an invertible transformation is invertible. -/
theorem isInvertibleTransformation_endSquare {h : T ⊗ Δ[1] ⟶ C}
    (hh : IsInvertibleTransformation h) : IsInvertibleTransformation (endSquare h) := fun y => by
  have e : lift (SSet.const y) (𝟙 Δ[1]) ≫ endSquare h =
      lift (SSet.const ((snd T Δ[1]).app _ y)) (𝟙 Δ[1]) ≫ supSquare ≫
        lift (SSet.const ((fst T Δ[1]).app _ y)) (𝟙 Δ[1]) ≫ h := rfl
  rw [e]
  exact isInvertibleTransformation_supSquare_comp _ (hh _) _

/-- An invertible transformation starting in a set of vertices closed under equivalence stays in
its full simplicial subset. -/
theorem range_le_fullSubcomplex_of_isInvertibleTransformation {h : T ⊗ Δ[1] ⟶ C}
    (hh : IsInvertibleTransformation h) (V : Set (C _⦋0⦌))
    (hV : ∀ {x y : C _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → x ∈ V → y ∈ V)
    (h₀ : ∀ t, (ι₀ ≫ h).app _ t ∈ V) : Subcomplex.range h ≤ fullSubcomplex C V := by
  refine range_le_fullSubcomplex _ fun y => ?_
  obtain ⟨t, i⟩ := y
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  obtain rfl | rfl : j = 0 ∨ j = 1 := by
    revert j
    decide
  · exact h₀ t
  · have he : ∀ j : (Δ[1] : SSet.{u}) _⦋0⦌,
        (lift (SSet.const t) (𝟙 Δ[1]) ≫ h).app _ j = h.app _ (t, j) := fun j =>
      congrArg (fun w => h.app (op ⦋0⦌) (w, j)) (SSet.const_app_vertex t j)
    refine (congrArg (· ∈ V) ((δ_zero_yonedaEquiv _).trans (he _))).mp (hV _ (hh t) ?_)
    exact (congrArg (· ∈ V) ((δ_one_yonedaEquiv _).trans (he _))).mpr (h₀ t)

end InfinityCat.invertibleArrows

namespace DerivedGeometry

open invertibleArrows

variable {K K' P X S : SSet.{u + 1}} (a : K ⟶ P)

/-- The arrows from the images of a diagram to the points equivalent to them. -/
abbrev equivalentPointsArrows :
    (equivalentPoints a : SSet.{u + 1}) ⊗ Δ[1] ⟶ P :=
  cylinder ((equivalentPoints a).ι ≫ snd _ _)

/-- The arrows start at the images. -/
theorem ι₀_equivalentPointsArrows :
    ι₀ ≫ equivalentPointsArrows a = (equivalentPoints a).ι ≫ fst _ _ ≫ a :=
  (cylinder_ev _ 0).trans (by ext d x; exact x.2.symm)

/-- The arrows end at the equivalent points. -/
theorem ι₁_equivalentPointsArrows :
    ι₁ ≫ equivalentPointsArrows a = equivalentPoints.map a :=
  (cylinder_ev _ 1).trans (Category.assoc _ _ _)

variable [Quasicategory P] [Quasicategory S] {q : X ⟶ S}

/-- **Descent to the equivalent points is descent to the diagram**, when the arrows to them lift to
the diagram. -/
theorem descends_toBase_equivalentPoints_iff (hq : InnerFibration q) {v : K' ⟶ S} (pr : K' ⟶ P)
    (G : (equivalentPoints a : SSet.{u + 1}) ⊗ Δ[1] ⟶ K)
    (hG₀ : ι₀ ≫ G = (equivalentPoints a).ι ≫ fst _ _) (hG : G ≫ a = equivalentPointsArrows a) : Descends q v (toBase (equivalentPoints.map a) pr) ↔ Descends q v (toBase a pr) := by
  let E := (equivalentPoints a : SSet.{u + 1})
  -- the constant arrows
  have hconst : IsInvertibleTransformation (fst K Δ[1] ≫ a) := fun y =>
    isInvertibleEdge_of_edge_eq (f := Edge.id (a.app _ y)) (by
      rw [lift_fst_assoc, const_comp]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => P.map φ.op _) (Subsingleton.elim _ _))
      (isInvertibleEdge_id _)
  let c := ofCylinder (fst K Δ[1] ≫ a) hconst
  have hc : a = c ≫ ev P 0 := by rw [ofCylinder_ev_zero, ι₀_fst_assoc]
  let s : K ⟶ E := Subcomplex.lift (lift (𝟙 K) c) (by
    rintro d _ ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d) y)
  have hs₁ : s ≫ (equivalentPoints a).ι ≫ fst _ _ = 𝟙 K := rfl
  have hs₂ : s ≫ (equivalentPoints a).ι ≫ snd _ _ = c := rfl
  have hsH : s ▷ Δ[1] ≫ equivalentPointsArrows a = fst K Δ[1] ≫ a := by
    rw [← cylinder_comp, hs₂, cylinder_ofCylinder]
  -- the square from each arrow to the constant one at its end
  let g := (equivalentPoints a).ι ≫ snd _ _
  let Ψ : (E ⊗ Δ[1]) ⊗ Δ[1] ⟶ P := endSquare (cylinder g)
  have hΨ : IsInvertibleTransformation Ψ :=
    isInvertibleTransformation_endSquare (isInvertibleTransformation_cylinder g)
  have hle : G ≫ a = ofCylinder Ψ hΨ ≫ ev P 0 := by rw [ofCylinder_ev_zero, ι₀_endSquare, hG]
  let Φ : E ⊗ Δ[1] ⟶ E := Subcomplex.lift (lift G (ofCylinder Ψ hΨ)) (by
    rintro d _ ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hle d) y)
  have hΦ₁ : Φ ≫ (equivalentPoints a).ι ≫ fst _ _ = G := rfl
  have hΦ₂ : Φ ≫ (equivalentPoints a).ι ≫ snd _ _ = ofCylinder Ψ hΨ := rfl
  have hends : ∀ (x : E ⟶ E ⊗ Δ[1]), x ▷ Δ[1] ≫ Ψ =
      cylinder (x ≫ Φ ≫ (equivalentPoints a).ι ≫ snd _ _) := fun x => by
    rw [hΦ₂, cylinder_comp, cylinder_ofCylinder]
  refine (MarkedPair.descends_toBase_iff_of_homotopyInverse hq pr (ι₁ ≫ G) ?_ s ?_
    (s ▷ Δ[1] ≫ G) ?_ ?_ ?_ Φ ?_ ?_ ?_).symm
  · rw [Category.assoc, hG, ι₁_equivalentPointsArrows]
  · rw [equivalentPoints.map, reassoc_of% hs₂, ofCylinder_ev_one, ι₁_fst_assoc]
  · rw [Category.assoc, hG, hsH]
  · refine Eq.trans ?_ hs₁
    rw [← hG₀]
    rfl
  · rfl
  · rw [equivalentPoints.map, reassoc_of% hΦ₂, ofCylinder_ev_one, ι₁_endSquare,
      ι₁_equivalentPointsArrows]
  · refine (cancel_mono (equivalentPoints a).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, hΦ₁, hG₀, Category.id_comp]
    · refine cylinder_injective ?_
      rw [Category.assoc, Category.assoc, ← hends, Category.id_comp, whiskerRight_ι₀_endSquare]
  · refine (cancel_mono (equivalentPoints a).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, hΦ₁, Category.assoc, Category.assoc, Category.assoc, hs₁,
        Category.comp_id]
    · refine cylinder_injective ?_
      rw [Category.assoc, Category.assoc, ← hends, Category.assoc, Category.assoc, Category.assoc,
        hs₂, whiskerRight_ι₁_endSquare, cylinder_comp ι₁, cylinder_comp G, cylinder_ofCylinder,
        whiskerRight_fst_assoc, whiskerRight_fst_assoc, hG]

section Lifts

variable {Y U : SSet.{u + 1}} [Quasicategory Y]

omit [Quasicategory Y] in
/-- The image of a subchain's family is the restricted image. -/
theorem strictCechNerve.augmentation_app_map (f : U ⟶ Y) {n k : SimplexCategory}
    (s : (strictCechNerve f).obj (op n)) (θ : k ⟶ n) :
    (strictCechNerve.augmentation f).app (op k) ((strictCechNerve f).map θ.op s) =
      ((show Export.RelativeNerveSimplex (strictFibrePower f) n from s).family k θ).1.1 := by
  exact congrArg (fun θ' : k ⟶ n =>
    ((show Export.RelativeNerveSimplex (strictFibrePower f) n from s).family k θ').1.1)
      (Category.id_comp θ)

omit [Quasicategory Y] in
/-- **Equivalences lift to the Čech nerve of a left fibration.** -/
theorem exists_equivalentPoints_lift_cechNerve {f : U ⟶ Y} (hf : leftFibrations f) :
    ∃ G : (equivalentPoints (strictCechNerve.augmentation f) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        strictCechNerve f,
      ι₀ ≫ G = (equivalentPoints (strictCechNerve.augmentation f)).ι ≫ fst _ _ ∧
      G ≫ strictCechNerve.augmentation f =
        equivalentPointsArrows (strictCechNerve.augmentation f) := by
  let I := (invertibleArrows Y : SSet.{u + 1})
  let cyl : I ⊗ Δ[1] ⟶ Y := cylinder (𝟙 I)
  -- one lift serves every member of every tuple
  have sq : CommSq (toFamily f (ev Y 0)) ι₀ f (toBase f (ev Y 0) ▷ Δ[1] ≫ cyl) := ⟨by
    rw [toFamily_comp, ← cylinder_comp, Category.comp_id]
    exact (cylinder_ev _ 0).symm⟩
  have := leftAnodyne_ι₀ (family f (ev Y 0) : SSet.{u + 1}) f hf
  obtain ⟨L, hL₀, hL⟩ : ∃ L, ι₀ ≫ L = toFamily f (ev Y 0) ∧
      L ≫ f = toBase f (ev Y 0) ▷ Δ[1] ≫ cyl := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  let E := (equivalentPoints (strictCechNerve.augmentation f) : SSet.{u + 1})
  let simplex {d : SimplexCategoryᵒᵖ} (e : E.obj d) :
      Export.RelativeNerveSimplex (strictFibrePower f) d.unop := e.1.1
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (e : E.obj d) (k : SimplexCategory) (θ : k ⟶ d.unop) a,
      f.app (op k) (((simplex e).family k θ).1.2 a) =
        (ev Y 0).app (op k) (I.map θ.op e.1.2) := fun d e k θ a => by
    rw [((simplex e).family k θ).2 a]
    exact (strictCechNerve.augmentation_app_map f (n := d.unop) e.1.1 θ).symm.trans
      (E.map θ.op e).2
  let input {d : SimplexCategoryᵒᵖ} (e : E.obj d) (k : SimplexCategory) (θ : k ⟶ d.unop) a :
      (family f (ev Y 0) : SSet.{u + 1}).obj (op k) :=
    ⟨(((simplex e).family k θ).1.2 a, I.map θ.op e.1.2), hmem d e k θ a⟩
  let member {d : SimplexCategoryᵒᵖ} (x : (E ⊗ Δ[1]).obj d) (k : SimplexCategory)
      (θ : k ⟶ d.unop) a : U.obj (op k) :=
    L.app (op k) (input x.1 k θ a, (Δ[1] : SSet.{u + 1}).map θ.op x.2)
  let image {d : SimplexCategoryᵒᵖ} (x : (E ⊗ Δ[1]).obj d) (k : SimplexCategory)
      (θ : k ⟶ d.unop) : Y.obj (op k) :=
    cyl.app (op k) (I.map θ.op x.1.1.2, (Δ[1] : SSet.{u + 1}).map θ.op x.2)
  let G : E ⊗ Δ[1] ⟶ strictCechNerve f :=
    { app := fun d => ↾fun x =>
        ({ chain := (simplex x.1).chain
           family := fun k θ => ⟨(image x k θ, member x k θ), fun a =>
            ConcreteCategory.congr_hom (NatTrans.congr_app hL (op k)) _⟩
           compat := fun k l ψ θ => by
            have h := (simplex x.1).compat k l ψ θ
            refine Subtype.ext (Prod.ext ?_ (funext fun a => ?_))
            · refine Eq.trans (congrArg (cyl.app (op l)) (Prod.ext ?_ ?_))
                (NatTrans.naturality_apply cyl ψ.op _)
              · exact Functor.map_comp_apply I θ.op ψ.op _
              · exact Functor.map_comp_apply (Δ[1] : SSet.{u + 1}) θ.op ψ.op _
            · refine Eq.trans (congrArg (L.app (op l)) (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_))
                (NatTrans.naturality_apply L ψ.op _)
              · exact congrArg (fun p => p.1.2 a) h
              · exact Functor.map_comp_apply I θ.op ψ.op _
              · exact Functor.map_comp_apply (Δ[1] : SSet.{u + 1}) θ.op ψ.op _ } :
          Export.RelativeNerveSimplex (strictFibrePower f) d.unop)
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun x => Export.RelativeNerveSimplex.ext rfl
          (heq_of_eq (funext fun k => funext fun θ => Subtype.ext (Prod.ext ?_ (funext fun a => ?_))))
        · exact congrArg (cyl.app (op k)) (Prod.ext (Functor.map_comp_apply I φ θ.op _).symm
            (Functor.map_comp_apply (Δ[1] : SSet.{u + 1}) φ θ.op _).symm)
        · exact congrArg (L.app (op k)) (Prod.ext
            (Subtype.ext (Prod.ext rfl (Functor.map_comp_apply I φ θ.op _).symm))
            (Functor.map_comp_apply (Δ[1] : SSet.{u + 1}) φ θ.op _).symm) }
  refine ⟨G, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun e => ?_
    change (_ : Export.RelativeNerveSimplex (strictFibrePower f) d.unop) = simplex e
    refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq ?_)
    refine funext fun k => funext fun θ => Subtype.ext (Prod.ext ?_ (funext fun a => ?_))
    · refine Eq.trans ?_ ((hmem d e k θ 0).symm.trans (((simplex e).family k θ).2 0))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (cylinder_ev (𝟙 I) 0) (op k))
        (I.map θ.op e.1.2)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ (op k)) (input e k θ a)
  · rw [show equivalentPointsArrows (strictCechNerve.augmentation f) =
        ((equivalentPoints _).ι ≫ snd _ _) ▷ Δ[1] ≫ cyl from
      (congrArg cylinder (Category.comp_id _).symm).trans (cylinder_comp _ _)]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (cyl.app d) (Prod.ext (Functor.map_id_apply I _ _)
      (Functor.map_id_apply (Δ[1] : SSet.{u + 1}) _ _))

/-- **Equivalences lift to a full simplicial subset closed under them.** -/
theorem exists_equivalentPoints_lift_fullSubcomplex (V : Set (Y _⦋0⦌))
    (hV : ∀ {x y : Y _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → x ∈ V → y ∈ V) :
    ∃ G : (equivalentPoints (InfinityCat.fullSubcomplex Y V).ι : SSet.{u + 1}) ⊗ Δ[1] ⟶
        InfinityCat.fullSubcomplex Y V,
      ι₀ ≫ G = (equivalentPoints (InfinityCat.fullSubcomplex Y V).ι).ι ≫ fst _ _ ∧
      G ≫ (InfinityCat.fullSubcomplex Y V).ι =
        equivalentPointsArrows (InfinityCat.fullSubcomplex Y V).ι := by
  let W := InfinityCat.fullSubcomplex Y V
  let H := equivalentPointsArrows W.ι
  have hle : Subcomplex.range H ≤ W :=
    range_le_fullSubcomplex_of_isInvertibleTransformation
      (isInvertibleTransformation_cylinder _) V hV fun e => by
        rw [ι₀_equivalentPointsArrows]
        exact (vertex_mem_fullSubcomplex_iff _).1 e.1.1.2
  exact ⟨Subcomplex.lift H hle, (cancel_mono W.ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (ι₀_equivalentPointsArrows W.ι).trans (Category.assoc _ _ _).symm),
    Subcomplex.lift_ι _ _⟩

end Lifts

end DerivedGeometry

end
