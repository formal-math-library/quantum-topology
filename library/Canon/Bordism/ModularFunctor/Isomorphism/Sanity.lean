/-
Tests of the isomorphisms of modular functors.
-/
import Canon.Bordism.ModularFunctor.Isomorphism
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the isomorphisms of modular functors

* Isomorphisms are reflexive, symmetric and transitive, and isomorphic modular functors have
  spaces of the same dimensions, on which the morphisms have the same traces.
* The automorphisms of the source: multiplication by `∏_p c(λ p)` for scalars `c μ` on the
  labels with `c μ c μ̂ = 1`, and for no others; on one label `c = -1` gives one which is not the
  identity.
* On one label: two modular functors which differ in the isomorphisms of disjoint unions are
  isomorphic by a scalar and not by the identity; a change of the glueing isomorphisms alone is
  not undone by the identity; the multiplication by `2` is not an automorphism.
-/

noncomputable section

namespace BordismB.ModularFunctor.IsomorphismSanity

open CategoryTheory MarkedSurface

open _root_.ModularFunctor (LabelSet)

open scoped Manifold ContDiff TensorProduct DirectSum

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {U V W : ModularFunctor Λ}

/-- **Every modular functor is isomorphic to itself by the identity.** -/
theorem exists_refl (V : ModularFunctor Λ) :
    ∃ I : Isomorphism V V, ∀ (X : Labeled Λ) (x : V.obj X), I.natIso.hom.app X x = x :=
  ⟨{ natIso := Iso.refl V.toFunctor
     unionIso_app := fun X Y x => by
       change V.unionIso X Y x = TensorProduct.map LinearMap.id LinearMap.id (V.unionIso X Y x)
       rw [TensorProduct.map_id]
       rfl
     glueIso_app := fun _ _ _ _ => rfl }, fun _ _ => rfl⟩

/-- **Isomorphisms can be inverted.** -/
theorem nonempty_symm (I : Isomorphism V W) : Nonempty (Isomorphism W V) := by
  have hi : ∀ (X : Labeled Λ) (y : W.obj X),
      I.natIso.hom.app X (I.natIso.inv.app X y) = y := fun X y => by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
    rfl
  have hh : ∀ (X : Labeled Λ) (x : V.obj X),
      I.natIso.inv.app X (I.natIso.hom.app X x) = x := fun X x => by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id_app]
    rfl
  refine ⟨⟨I.natIso.symm, fun X Y y => ?_, fun G l y μ => ?_⟩⟩
  · obtain ⟨x, rfl⟩ : ∃ x, I.natIso.hom.app (X.sum Y) x = y := ⟨_, hi _ y⟩
    rw [I.unionIso_app, Iso.symm_hom, hh]
    generalize V.unionIso X Y x = z
    induction z with
    | zero => simp
    | tmul a b => exact (congrArg₂ (· ⊗ₜ[ℂ] ·) (hh X a) (hh Y b)).symm
    | add a b ha hb => simp only [map_add, ← ha, ← hb]
  · obtain ⟨x, rfl⟩ := (⟨_, hi _ y⟩ : ∃ x, I.natIso.hom.app _ x = y)
    rw [I.glueIso_app, Iso.symm_hom, hh, hh]

/-- **Isomorphisms can be composed.** -/
theorem nonempty_trans (I : Isomorphism U V) (J : Isomorphism V W) :
    Nonempty (Isomorphism U W) := by
  refine ⟨⟨I.natIso ≪≫ J.natIso, fun X Y x => ?_, fun G l x μ => ?_⟩⟩
  · change W.unionIso X Y (J.natIso.hom.app _ (I.natIso.hom.app _ x)) = _
    rw [J.unionIso_app, I.unionIso_app]
    generalize U.unionIso X Y x = z
    induction z with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  · change W.glueIso G l (J.natIso.hom.app _ (I.natIso.hom.app _ x)) μ = _
    rw [J.glueIso_app, I.glueIso_app]
    rfl

/-- **Isomorphic modular functors have spaces of the same dimensions.** -/
theorem finrank_eq (I : Isomorphism V W) (X : Labeled Λ) :
    Module.finrank ℂ (V.obj X) = Module.finrank ℂ (W.obj X) :=
  (FGModuleCat.isoToLinearEquiv (I.natIso.app X)).finrank_eq

/-- **Isomorphic modular functors have the same characters**: a morphism of a labelled marked
surface to itself has the same trace on the two spaces. -/
theorem trace_map_eq (I : Isomorphism V W) {X : Labeled Λ} (f : X ⟶ X) :
    LinearMap.trace ℂ (V.obj X) (V.map f).hom.hom =
      LinearMap.trace ℂ (W.obj X) (W.map f).hom.hom := by
  rw [← LinearMap.trace_conj' (V.map f).hom.hom (FGModuleCat.isoToLinearEquiv (I.natIso.app X))]
  refine congrArg _ (LinearMap.ext fun y => ?_)
  have h := ConcreteCategory.congr_hom (I.natIso.hom.naturality f) (I.natIso.inv.app X y)
  refine h.trans ?_
  change W.map f (I.natIso.hom.app X (I.natIso.inv.app X y)) = W.map f y
  rw [← ConcreteCategory.comp_apply (I.natIso.inv.app X), Iso.inv_hom_id_app]
  rfl

section LabelScaling

/-- The product over the marked points of scalars attached to their labels. -/
def labelProduct (c : Λ → ℂˣ) (X : Labeled Λ) : ℂˣ :=
  ∏ p : X.toMarkedSurface.points, c (X.label p)

omit [LabelSet Λ] [Finite Λ] in
theorem labelProduct_eq_of_hom (c : Λ → ℂˣ) {X Y : Labeled Λ} (f : X ⟶ Y) :
    labelProduct c X = labelProduct c Y := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  refine Finset.prod_bij (fun p _ => ⟨φ.1 p.1, (φ.2.apply_mem_points_iff p.1).2 p.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Subtype.ext (φ.1.toEquiv.injective (congrArg Subtype.val h)))
    (fun b _ => ?_) fun p _ => congrArg c (f.preservesLabels φ hφ p).symm
  obtain ⟨a, ha⟩ := φ.1.toEquiv.surjective b.1
  have hm : φ.1 a ∈ Y.toMarkedSurface.points := by
    change φ.1.toEquiv a ∈ Y.toMarkedSurface.points
    rw [ha]
    exact b.2
  exact ⟨⟨a, (φ.2.apply_mem_points_iff a).1 hm⟩, Finset.mem_univ _, Subtype.ext ha⟩

omit [LabelSet Λ] [Finite Λ] in
theorem labelProduct_sum (c : Λ → ℂˣ) (X Y : Labeled Λ) :
    labelProduct c (X.sum Y) = labelProduct c X * labelProduct c Y := by
  let e : (X.sum Y).1.points ≃ X.1.points ⊕ Y.1.points :=
    { toFun := fun p => match p with
        | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, Finset.inl_mem_disjSum.1 h⟩
        | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, Finset.inr_mem_disjSum.1 h⟩
      invFun := Sum.elim (X.1.sumInl Y.1) (X.1.sumInr Y.1)
      left_inv := by rintro ⟨a | b, h⟩ <;> rfl
      right_inv := by rintro (a | b) <;> rfl }
  refine (Fintype.prod_equiv e (fun p => c ((X.sum Y).label p))
    (fun s => Sum.elim (fun a => c (X.label a)) (fun b => c (Y.label b)) s) ?_).trans
    (Fintype.prod_sum_type _)
  rintro ⟨a | b, h⟩ <;> rfl

omit [Finite Λ] in
theorem labelProduct_glue (c : Λ → ℂˣ) {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q g S') (l : S'.points → Λ) (μ : Λ) :
    labelProduct c (Labeled.mk S (G.label l μ)) =
      labelProduct c (Labeled.mk S' l) * (c μ * c (LabelSet.dual μ)) := by
  classical
  change ∏ x : S.points, c (G.label l μ x) = (∏ y : S'.points, c (l y)) * _
  have hpq : p ≠ q := G.isGlueingMap.1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q),
    ← Finset.prod_erase_mul _ _
      (Finset.mem_erase.2 ⟨hpq, Finset.mem_univ p⟩ : p ∈ Finset.univ.erase q),
    G.label_left, G.label_right, mul_assoc]
  congr 1
  have hm : ∀ y : S'.points, G.collapse y.1 ∈ S.points := fun y => ((G.mem_points_iff y).1 y.2).2
  refine (Finset.prod_bij (fun y _ => (⟨G.collapse y.1, hm y⟩ : S.points)) (fun y _ => ?_)
    (fun a _ b _ h => Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff a).1 a.2).1
      ((G.mem_points_iff b).1 b.2).1 (congrArg Subtype.val h)))
    (fun x hx => ?_) fun y _ => congrArg c (G.label_collapse l μ y _ rfl).symm).symm
  · have h := G.bijOn_collapse.mapsTo ((G.mem_points_iff y).1 y.2).1
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    exact ⟨fun e => h.1 (congrArg Subtype.val e), fun e => h.2 (congrArg Subtype.val e)⟩
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hx.1 hx.2
    exact ⟨y, Finset.mem_univ _, Subtype.ext hy⟩

/-- Multiplication by a non-zero scalar on a finite-dimensional space, as an automorphism. -/
def smulIso (M : FGModuleCat.{0} ℂ) (a : ℂˣ) : M ≅ M :=
  (LinearEquiv.smulOfUnit a : M ≃ₗ[ℂ] M).toFGModuleCatIso

theorem smulIso_hom_apply (M : FGModuleCat.{0} ℂ) (a : ℂˣ) (x : M) :
    (smulIso M a).hom x = (a : ℂ) • x :=
  rfl

/-- **The automorphisms of the source**: for scalars with `c μ c μ̂ = 1` the multiplications
by `∏_p c(λ p)` are an automorphism of every modular functor. -/
theorem exists_labelScaling (V : ModularFunctor Λ) (c : Λ → ℂˣ)
    (hc : ∀ μ, c μ * c (LabelSet.dual μ) = 1) :
    ∃ I : Isomorphism V V, ∀ (X : Labeled Λ) (x : V.obj X),
      I.natIso.hom.app X x = ((labelProduct c X : ℂˣ) : ℂ) • x := by
  refine ⟨{ natIso := NatIso.ofComponents (fun X => smulIso (V.obj X) (labelProduct c X))
              fun {X Y} f => ?_
            unionIso_app := fun X Y x => ?_
            glueIso_app := fun {S S' p q g} G l x μ => ?_ }, fun X x => rfl⟩
  · apply ConcreteCategory.hom_ext
    intro x
    change ((labelProduct c Y : ℂˣ) : ℂ) • (V.map f x) = V.map f (((labelProduct c X : ℂˣ) : ℂ) • x)
    rw [labelProduct_eq_of_hom c f, map_smul]
  · change V.unionIso X Y (((labelProduct c (X.sum Y) : ℂˣ) : ℂ) • x) = _
    rw [map_smul, labelProduct_sum, Units.val_mul]
    generalize V.unionIso X Y x = z
    induction z with
    | zero => simp
    | tmul a b =>
      change _ = (((labelProduct c X : ℂˣ) : ℂ) • a) ⊗ₜ[ℂ] (((labelProduct c Y : ℂˣ) : ℂ) • b)
      rw [TensorProduct.smul_tmul_smul]
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  · change V.glueIso G l (((labelProduct c (Labeled.mk S' l) : ℂˣ) : ℂ) • x) μ =
      ((labelProduct c (Labeled.mk S (G.label l μ)) : ℂˣ) : ℂ) • V.glueIso G l x μ
    rw [map_smul, labelProduct_glue c G l μ, hc, mul_one]
    rfl

/-- **No other multiplications of this kind are automorphisms**: the torus without marked points is
the glueing of the sphere at its two poles, whose summand of the label `μ` is multiplied by
`c μ c μ̂`. -/
theorem exists_labelScaling_iff (V : ModularFunctor Λ) (c : Λ → ℂˣ) :
    (∃ I : Isomorphism V V, ∀ (X : Labeled Λ) (x : V.obj X),
      I.natIso.hom.app X x = ((labelProduct c X : ℂˣ) : ℂ) • x) ↔
      ∀ μ, c μ * c (LabelSet.dual μ) = 1 := by
  refine ⟨fun ⟨I, h⟩ μ => ?_, exists_labelScaling V c⟩
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let G := SphereTorus.torusGlueing 0 ∅ r ∅ r' rfl (fun y => by simp)
    (fun y hy => absurd hy (by simp))
  let l : (SphereTorus.markedTorusWith ∅ r').points → Λ := fun p =>
    absurd p.2 (Finset.notMem_empty _)
  have h1 : Module.finrank ℂ (V.obj (Labeled.mk (SphereTorus.markedPoleSphere 0 ∅ r)
      (G.label l μ))) = 1 := by
    refine (V.finrank_sphere_two _ _ (G.label l μ) (SphereTorus.northPoint 0 ∅ r)
      (SphereTorus.southPoint 0 ∅ r) (fun h => SphereTorus.north_ne_south (congrArg Subtype.val h))
      fun z => ?_).1 (by rw [G.label_left, G.label_right, LabelSet.dual_dual])
    rcases (SphereTorus.mem_points_markedPoleSphere 0 ∅ r).1 z.2 with hz | hz
    · exact (SphereTorus.mem_poles.1 hz).imp Subtype.ext Subtype.ext
    · exact absurd hz (Finset.notMem_empty _)
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (h1.symm ▸ one_pos)
  classical
  obtain ⟨x, hx⟩ := (V.glueIso G l).surjective
    (DirectSum.of (fun μ => V.obj (Labeled.mk _ (G.label l μ))) μ v)
  have hG := I.glueIso_app G l x μ
  have hl : labelProduct c (Labeled.mk _ l) = 1 :=
    Finset.prod_eq_one fun p _ => absurd p.2 (Finset.notMem_empty _)
  rw [h, h, labelProduct_glue c G l μ, hl, Units.val_one, one_smul, one_mul, hx,
    DirectSum.of_eq_same] at hG
  exact Units.ext (smul_left_injective ℂ hv (hG.symm.trans (one_smul ℂ v).symm))

end LabelScaling

section OneLabel

/-- The label set with one label. -/
@[reducible] def unitLabelSet : LabelSet Unit := ⟨id, fun _ => rfl, (), rfl⟩

attribute [local instance] unitLabelSet

theorem smulOfUnit_apply_eq (u : ℂˣ) (y : ℂ) :
    (LinearEquiv.smulOfUnit u : ℂ ≃ₗ[ℂ] ℂ) y = (u : ℂ) * y :=
  rfl

/-- The modular functor of rank one on one label with the isomorphisms of disjoint unions
multiplied by `a` and the glueing isomorphisms by `b`. -/
def rankOneWith (a b : ℂˣ) : ModularFunctor Unit where
  toFunctor := (Functor.const (Labeled Unit)).obj (FGModuleCat.of ℂ ℂ)
  unionIso _ _ := (LinearEquiv.smulOfUnit a : ℂ ≃ₗ[ℂ] ℂ) ≪≫ₗ (TensorProduct.lid ℂ ℂ).symm
  unionIso_map _ _ _ _ x := by
    change (TensorProduct.lid ℂ ℂ).symm ((a : ℂ) • x) =
      TensorProduct.map LinearMap.id LinearMap.id ((TensorProduct.lid ℂ ℂ).symm ((a : ℂ) • x))
    rw [TensorProduct.map_id]
    rfl
  unionIso_assoc _ _ _ x := by
    apply (TensorProduct.lid ℂ (ℂ ⊗[ℂ] ℂ)).injective
    change TensorProduct.lid ℂ (ℂ ⊗[ℂ] ℂ) (TensorProduct.assoc ℂ ℂ ℂ ℂ (TensorProduct.map
      ((LinearEquiv.smulOfUnit a : ℂ ≃ₗ[ℂ] ℂ) ≪≫ₗ (TensorProduct.lid ℂ ℂ).symm).toLinearMap
      LinearMap.id ((TensorProduct.lid ℂ ℂ).symm ((a : ℂ) • x)))) =
      TensorProduct.lid ℂ (ℂ ⊗[ℂ] ℂ) (TensorProduct.map LinearMap.id
        ((LinearEquiv.smulOfUnit a : ℂ ≃ₗ[ℂ] ℂ) ≪≫ₗ (TensorProduct.lid ℂ ℂ).symm).toLinearMap
        ((TensorProduct.lid ℂ ℂ).symm ((a : ℂ) • x)))
    simp only [TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply, smulOfUnit_apply_eq, TensorProduct.assoc_tmul,
      TensorProduct.lid_tmul, smul_eq_mul, one_smul, mul_one]
    apply (TensorProduct.lid ℂ ℂ).injective
    simp only [TensorProduct.lid_tmul, smul_eq_mul]
    ring
  glueIso _ _ := (LinearEquiv.smulOfUnit b : ℂ ≃ₗ[ℂ] ℂ) ≪≫ₗ (DirectSum.lid ℂ ℂ Unit).symm
  glueIso_map _ _ _ _ _ _ _ _ _ := rfl
  glueIso_glueingMap _ _ _ _ _ _ _ _ _ _ := rfl
  glueIso_sum_left _ _ _ _ _ _ _ x μ := by
    change (TensorProduct.lid ℂ ℂ).symm
        ((a : ℂ) • (DirectSum.lid ℂ ℂ Unit).symm ((b : ℂ) • x) μ) =
      TensorProduct.map (DirectSum.component ℂ Unit (fun _ => ℂ) μ ∘ₗ
        ((LinearEquiv.smulOfUnit b : ℂ ≃ₗ[ℂ] ℂ) ≪≫ₗ (DirectSum.lid ℂ ℂ Unit).symm).toLinearMap)
        LinearMap.id ((TensorProduct.lid ℂ ℂ).symm ((a : ℂ) • x))
    have hd : ∀ y : ℂ, (DirectSum.component ℂ Unit (fun _ => ℂ) μ)
        ((DirectSum.of (fun _ : Unit => ℂ) PUnit.unit) y) = y := fun y => by
      cases μ
      rw [← DirectSum.lof_eq_of ℂ]
      exact DirectSum.component.lof_self (R := ℂ) (M := fun _ : Unit => ℂ) PUnit.unit y
    apply (TensorProduct.lid ℂ ℂ).injective
    simp [smulOfUnit_apply_eq, DirectSum.lid, mul_left_comm, mul_comm, hd]
  glueIso_sum_right _ _ _ _ _ _ _ x μ := by
    change (TensorProduct.lid ℂ ℂ).symm
        ((a : ℂ) • (DirectSum.lid ℂ ℂ Unit).symm ((b : ℂ) • x) μ) =
      TensorProduct.map LinearMap.id (DirectSum.component ℂ Unit (fun _ => ℂ) μ ∘ₗ
        ((LinearEquiv.smulOfUnit b : ℂ ≃ₗ[ℂ] ℂ) ≪≫ₗ (DirectSum.lid ℂ ℂ Unit).symm).toLinearMap)
        ((TensorProduct.lid ℂ ℂ).symm ((a : ℂ) • x))
    have hd : ∀ y : ℂ, (DirectSum.component ℂ Unit (fun _ => ℂ) μ)
        ((DirectSum.of (fun _ : Unit => ℂ) PUnit.unit) y) = y := fun y => by
      cases μ
      rw [← DirectSum.lof_eq_of ℂ]
      exact DirectSum.component.lof_self (R := ℂ) (M := fun _ : Unit => ℂ) PUnit.unit y
    apply (TensorProduct.lid ℂ ℂ).injective
    simp [smulOfUnit_apply_eq, DirectSum.lid, mul_left_comm, mul_comm, hd]
  glueIso_comm _ _ _ _ _ _ _ _ _ _ _ _ x μ ν := rfl
  finrank_empty _ _ := Module.finrank_self ℂ
  finrank_sphere_one _ _ _ _ _ := ⟨fun _ => Module.finrank_self ℂ, fun h => (h rfl).elim⟩
  finrank_sphere_two _ _ _ _ _ _ _ := ⟨fun _ => Module.finrank_self ℂ, fun h => (h rfl).elim⟩

/-- The unit vector of a space of a modular functor of rank one. -/
def one (a b : ℂˣ) (X : Labeled Unit) : (rankOneWith a b).obj X :=
  (1 : ℂ)

theorem rankOneWith_unionIso_one (a b : ℂˣ) (X Y : Labeled Unit) :
    TensorProduct.lid ℂ ℂ ((rankOneWith a b).unionIso X Y (one a b (X.sum Y))) = (a : ℂ) :=
  (TensorProduct.lid ℂ ℂ).apply_symm_apply ((a : ℂ) • (1 : ℂ)) |>.trans (mul_one _)

theorem rankOneWith_glueIso_one (a b : ℂˣ) {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q g S') (l : S'.points → Unit) :
    ((rankOneWith a b).glueIso G l (one a b _) () : ℂ) = (b : ℂ) :=
  (DirectSum.lid_apply (R := ℂ) _).symm.trans
    (((DirectSum.lid ℂ ℂ Unit).apply_symm_apply ((b : ℂ) • (1 : ℂ))).trans (mul_one _))

/-- **Two functors which differ in the isomorphisms of disjoint unions are isomorphic**, by
the quotient of the two factors. -/
theorem exists_isomorphism_rankOneWith (a a' b : ℂˣ) :
    ∃ I : Isomorphism (rankOneWith a b) (rankOneWith a' b), ∀ X (x : ℂ),
      (I.natIso.hom.app X : ℂ → ℂ) x = (a' : ℂ) / (a : ℂ) * x := by
  refine ⟨{ natIso := NatIso.ofComponents (fun _ => smulIso (FGModuleCat.of ℂ ℂ) (a' / a))
              fun _ => rfl
            unionIso_app := fun X Y x => ?_
            glueIso_app := fun G l x μ => ?_ }, fun X x => by
      change ((a' / a : ℂˣ) : ℂ) * x = _
      simp⟩
  · apply (TensorProduct.lid ℂ ℂ).injective
    change TensorProduct.lid ℂ ℂ ((TensorProduct.lid ℂ ℂ).symm
        ((a' : ℂ) • (((a' / a : ℂˣ) : ℂ) • (show ℂ from x)))) =
      TensorProduct.lid ℂ ℂ (TensorProduct.map
        (LinearEquiv.smulOfUnit (a' / a) : ℂ ≃ₗ[ℂ] ℂ).toLinearMap
        (LinearEquiv.smulOfUnit (a' / a) : ℂ ≃ₗ[ℂ] ℂ).toLinearMap
        ((TensorProduct.lid ℂ ℂ).symm ((a : ℂ) • (show ℂ from x))))
    generalize (show ℂ from x) = y
    simp [smulOfUnit_apply_eq]
    field_simp
  · change (DirectSum.lid ℂ ℂ Unit).symm ((b : ℂ) • (((a' / a : ℂˣ) : ℂ) • (show ℂ from x))) μ =
      ((a' / a : ℂˣ) : ℂ) • (DirectSum.lid ℂ ℂ Unit).symm ((b : ℂ) • (show ℂ from x)) μ
    have e : (b : ℂ) • (((a' / a : ℂˣ) : ℂ) • (show ℂ from x)) =
        ((a' / a : ℂˣ) : ℂ) • ((b : ℂ) • (show ℂ from x)) := smul_comm _ _ _
    rw [e]
    exact DFunLike.congr_fun (map_smul (DirectSum.lid ℂ ℂ Unit).symm _ _) μ

/-- The image of the unit vector under an isomorphism of functors of rank one. -/
def valueAt {a b a' b' : ℂˣ} (I : Isomorphism (rankOneWith a b) (rankOneWith a' b'))
    (X : Labeled Unit) : ℂ :=
  I.natIso.hom.app X (one a b X)

theorem unionIso_app_one {a' b' : ℂˣ} (I : Isomorphism (rankOneWith 1 1) (rankOneWith a' b'))
    (X Y : Labeled Unit) : (a' : ℂ) * valueAt I (X.sum Y) = valueAt I X * valueAt I Y := by
  have hu : (rankOneWith 1 1).unionIso X Y (one 1 1 _) = one 1 1 X ⊗ₜ[ℂ] one 1 1 Y := by
    change (TensorProduct.lid ℂ ℂ).symm (((1 : ℂˣ) : ℂ) • (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)
    simp
  have h := congrArg (TensorProduct.lid ℂ ℂ) ((I.unionIso_app X Y (one 1 1 _)).trans
    ((congrArg _ hu).trans (TensorProduct.map_tmul _ _ _ _)))
  exact ((TensorProduct.lid ℂ ℂ).apply_symm_apply
    ((a' : ℂ) • valueAt I (X.sum Y))).symm.trans h

/-- **The identity does not carry one isomorphism of disjoint unions to another.** -/
theorem not_exists_id_union :
    ¬ ∃ I : Isomorphism (rankOneWith 1 1) (rankOneWith (Units.mk0 2 two_ne_zero) 1),
      ∀ X (x : ℂ), (I.natIso.hom.app X : ℂ → ℂ) x = x := by
  rintro ⟨I, h⟩
  have hE := unionIso_app_one I (Labeled.mk MarkedSurface.empty fun _ => ())
    (Labeled.mk MarkedSurface.empty fun _ => ())
  have hv : ∀ X, valueAt I X = _ := fun X => h X 1
  simp only [hv, Units.val_mk0, mul_one] at hE
  exact (by norm_num : (2 : ℂ) ≠ 1) hE

/-- **The identity does not carry one glueing isomorphism to another.** -/
theorem not_exists_id_glue :
    ¬ ∃ I : Isomorphism (rankOneWith 1 1) (rankOneWith 1 (Units.mk0 2 two_ne_zero)),
      ∀ X (x : ℂ), (I.natIso.hom.app X : ℂ → ℂ) x = x := by
  rintro ⟨I, h⟩
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let G := SphereTorus.torusGlueing 0 ∅ r ∅ r' rfl (fun y => by simp)
    (fun y hy => absurd hy (by simp))
  let l : (SphereTorus.markedTorusWith ∅ r').points → Unit := fun _ => ()
  have hG := I.glueIso_app G l (one 1 1 _) ()
  rw [show I.natIso.hom.app _ (one 1 1 (Labeled.mk _ l)) = one 1 (Units.mk0 2 two_ne_zero) _
    from h _ 1] at hG
  have h2 := ((rankOneWith_glueIso_one 1 (Units.mk0 2 two_ne_zero) G l).symm.trans hG).trans
    ((h _ _).trans (rankOneWith_glueIso_one 1 1 G l))
  norm_num at h2
  exact (by norm_num : (2 : ℂ) ≠ 1) h2

/-- **Multiplication by `2` is not an automorphism.** -/
theorem not_exists_two :
    ¬ ∃ I : Isomorphism (rankOneWith 1 1) (rankOneWith 1 1),
      ∀ X (x : ℂ), (I.natIso.hom.app X : ℂ → ℂ) x = 2 * x := by
  rintro ⟨I, h⟩
  have hE := unionIso_app_one I (Labeled.mk MarkedSurface.empty fun _ => ())
    (Labeled.mk MarkedSurface.empty fun _ => ())
  have hv : ∀ X, valueAt I X = _ := fun X => h X 1
  simp only [hv, Units.val_one] at hE
  have hE' : (1 : ℂ) * (2 * 1) = 2 * 1 * (2 * 1) := hE
  norm_num at hE'

/-- **On one label `c = -1` gives an automorphism which is not the identity**: it changes the
sign of the sphere with one marked point. -/
theorem exists_ne_id :
    ∃ (I : Isomorphism (rankOneWith 1 1) (rankOneWith 1 1)) (X : Labeled Unit),
      I.natIso.hom.app X (one 1 1 X) ≠ one 1 1 X := by
  obtain ⟨I, hI⟩ := exists_labelScaling (rankOneWith 1 1) (fun _ => -1) fun _ => by simp
  let P : Finset (ClosedOrientedManifold.sphere 2).carrier :=
    {(⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  let X : Labeled Unit := Labeled.mk (markedSphere P fun _ => planeRay 0) fun _ => ()
  refine ⟨I, X, fun h => ?_⟩
  have hP : ((labelProduct (fun _ : Unit => (-1 : ℂˣ)) X : ℂˣ) : ℂ) = -1 := by
    have hc : X.toMarkedSurface.points.card = 1 := Finset.card_singleton _
    simp [labelProduct, Finset.prod_const, hc]
  have h1 := (hI X (one 1 1 X)).symm.trans h
  rw [hP] at h1
  have h2 : (-1 : ℂ) * 1 = 1 := h1
  norm_num at h2

end OneLabel

end BordismB.ModularFunctor.IsomorphismSanity

end
