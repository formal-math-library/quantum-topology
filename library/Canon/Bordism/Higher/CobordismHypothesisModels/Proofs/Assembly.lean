import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Evaluation
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Membership
import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceComponents
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Evaluation in a model from evaluation in a rectification

Let a symmetric monoidal object `D` of a model `C` be rectified by a symmetric monoidal complete
`n`-fold Segal space `D₀`, and compare the spaces of functors into `D₀` and of objects of `D₀`
with those of `D` by weak homotopy equivalences that commute with evaluation up to homotopy.
If evaluation into `D₀` is a weak homotopy equivalence onto the fully dualizable objects, then so
is every evaluation into `D`: the comparison of objects matches the two spaces of fully
dualizable objects, both of which are unions of components.

## Main results

* `CobordismGeneral.Models.mem_fullyDualizableSpace_iff_of_comparison`
* `CobordismGeneral.Models.exists_weakEquivalence_fullyDualizableSpace_of_comparison`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject HigherCat.InftyNCat
open CobordismGeneral.Localisation CobordismLow.DualLink SSet.Truncated

namespace CobordismGeneral.Models

/-- Vertices of a mapping space in one path component name edges with one class. -/
theorem homMk_edge_eq_of_π₀_mk_eq {X : SSet.{u + 1}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    {v w : (X.mapSpace x y) _⦋0⦌} (h : SSet.π₀.mk v = SSet.π₀.mk w) :
    HomotopyCategory.homMk (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).toTruncated =
      HomotopyCategory.homMk (SSet.mapSpace.edge (SSet.yonedaEquiv.symm w)).toTruncated := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    refine homMk_eq_of_square (SSet.mapSpace.arrows (SSet.yonedaEquiv.symm e.edge)) _ _ ?_ ?_
      (SSet.mapSpace.lift_const_zero_comp_arrows _) (SSet.mapSpace.lift_const_one_comp_arrows _)
    · change _ = SSet.yonedaEquiv (_ ≫ SSet.mapSpace.arrows (SSet.yonedaEquiv.symm a))
      refine congrArg SSet.yonedaEquiv ?_
      have h : SSet.yonedaEquiv.symm a = SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge :=
        ((SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
          (congrArg SSet.yonedaEquiv.symm e.src_eq)).symm
      rw [h, SSet.mapSpace.arrows_comp, SSet.stdSimplex.δ_one_eq_const, ← Category.assoc,
        lift_whiskerLeft, SSet.comp_const]
    · change _ = SSet.yonedaEquiv (_ ≫ SSet.mapSpace.arrows (SSet.yonedaEquiv.symm b))
      refine congrArg SSet.yonedaEquiv ?_
      have h : SSet.yonedaEquiv.symm b = SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge :=
        ((SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
          (congrArg SSet.yonedaEquiv.symm e.tgt_eq)).symm
      rw [h, SSet.mapSpace.arrows_comp, SSet.stdSimplex.δ_zero_eq_const, ← Category.assoc,
        lift_whiskerLeft, SSet.comp_const]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Lifting to a larger universe reflects components. -/
theorem π₀_mk_eq_of_uliftUp {K : SSet.{u}} {a b : K _⦋0⦌}
    (h : SSet.π₀.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K) (ULift.up a) =
      SSet.π₀.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K) (ULift.up b)) :
    SSet.π₀.mk a = SSet.π₀.mk b :=
  congrArg (SSet.π₀.lift (fun c : (SSet.uliftFunctor.{u + 1, u}.obj K) _⦋0⦌ => SSet.π₀.mk c.down)
    fun _ _ e => SSet.π₀.sound (SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq)
      (congrArg ULift.down e.tgt_eq))) h

/-- Lifting to a larger universe keeps component inclusions. -/
theorem isComponentInclusion_uliftFunctor_map {A K : SSet.{u}} {i : A ⟶ K}
    (hi : IsComponentInclusion i) :
    IsComponentInclusion (SSet.uliftFunctor.{u + 1, u}.map i) where
  injective l := fun a b h => ULift.ext _ _ (hi.injective l (congrArg ULift.down h))
  mem_range := by
    rintro m s v ⟨a, ha⟩
    obtain ⟨b, hb⟩ := hi.mem_range s.down v ⟨a.down, congrArg ULift.down ha⟩
    exact ⟨ULift.up b, congrArg ULift.up hb⟩

/-- A weak homotopy equivalence that matches two unions of components carries a weak homotopy
equivalence into the first to one into the second, through maps homotopic after inclusion. -/
theorem isWeakEquivalence_of_matching {A X B Y F F' : SSet.{u + 1}} [SSet.KanComplex X]
    [SSet.KanComplex Y] {i : A ⟶ X} {j : B ⟶ Y} (hi : IsComponentInclusion i)
    (hj : IsComponentInclusion j) {c : X ⟶ Y} (hc : IsWeakEquivalence c)
    (hmatch : ∀ x : X _⦋0⦌,
      c.app (op ⦋0⦌) x ∈ Set.range (j.app (op ⦋0⦌)) ↔ x ∈ Set.range (i.app (op ⦋0⦌)))
    {ψ₀ : F ⟶ A} (hψ₀ : IsWeakEquivalence ψ₀) {c₁ : F ⟶ F'} (hc₁ : IsWeakEquivalence c₁)
    (ψ : F' ⟶ B) (h : HomotopyClass.mk ((ψ₀ ≫ i) ≫ c) = HomotopyClass.mk (c₁ ≫ ψ ≫ j)) :
    IsWeakEquivalence ψ := by
  obtain ⟨c', hc'⟩ := hj.exists_lift (i ≫ c) fun a => (hmatch _).2 ⟨a, rfl⟩
  have hw : IsWeakEquivalence c' :=
    hi.isWeakEquivalence hj hc' (fun x hx => (hmatch x).1 hx) hc
  refine IsWeakEquivalence.of_comp_left hc₁ ((hψ₀.comp hw).of_homotopyClass_eq
    (hj.homotopyClass_eq ?_))
  rwa [Category.assoc, hc', Category.assoc, ← Category.assoc]

section

variable {n : ℕ} {C : SSet.{u + 1}} [SSet.Quasicategory C] {L : nerve (InftyNCat.{u} n) ⟶ C}
  {hM : IsModel L}
  [(diagramFunctor SegalGamma L).IsLocalization
    ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)]
  {D : SymmMonoidalObject C} {D₀ : SegalGamma ⥤ InftyNCat.{u} n}
  (η : SSet.Edge (diagramObj SegalGamma L D₀) (SSet.diagramVertex D.diagram))
  (hrefl : ∀ (A R : SegalGamma ⥤ InftyNCat.{u} n) (s : A ⟶ R),
    (∀ p, levelwiseWeakEquivalences.{u} n (s.app p)) →
      IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) →
      ∀ (x : (A.obj (1 : ℕ)).obj.Obj) (y : (R.obj (1 : ℕ)).obj.Obj),
        SSet.π₀.mk (X := (R.obj (1 : ℕ)).obj.obj (op (zeroIndex n)))
            (((s.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) = SSet.π₀.mk y →
          IsFullyDualizable (R ⋙ ObjectProperty.ι _) y →
            IsFullyDualizable (A ⋙ ObjectProperty.ι _) x)
  (hD₀ : IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _))
  (hη : ((ihom (bigNerve.{u} SegalGamma)).obj C).IsInvertibleEdge η.edge)
  (c₂ : SSet.uliftFunctor.{u + 1, u}.obj (((D₀ ⋙ ObjectProperty.ι _).obj (1 : ℕ)).core) ⟶
    objectSpace L D)
  (hc₂ : IsWeakEquivalence c₂)
  (hclass : ∀ x : (D₀.obj (1 : ℕ)).obj.Obj, ∃ σ : C _⦋2⦌,
    C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
      C.δ 0 σ = (SSet.evalAt C oneVertex).app _ η.edge ∧
      C.δ 1 σ = (SSet.mapSpace.edge
        (SSet.yonedaEquiv.symm (c₂.app (op ⦋0⦌) (ULift.up x)))).edge)

omit [(diagramFunctor SegalGamma L).IsLocalization
  ((levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma)] in
/-- A triangle over a picked object and the rectification determines the class of its composite. -/
theorem homMk_edge_eq_of_triangles {x : (D₀.obj (1 : ℕ)).obj.Obj}
    {v w : (objectSpace L D) _⦋0⦌} {σ τ : C _⦋2⦌}
    (hσ₂ : C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge)
    (hσ₀ : C.δ 0 σ = (SSet.evalAt C oneVertex).app _ η.edge)
    (hσ₁ : C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge)
    (hτ₂ : C.δ 2 τ = ((nerve.edgeMk (pick x)).map L).edge)
    (hτ₀ : C.δ 0 τ = (SSet.evalAt C oneVertex).app _ η.edge)
    (hτ₁ : C.δ 1 τ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm w)).edge) :
    HomotopyCategory.homMk (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).toTruncated =
      HomotopyCategory.homMk (SSet.mapSpace.edge (SSet.yonedaEquiv.symm w)).toTruncated := by
  have hu : (SSet.evalAt C oneVertex).app _ (SSet.diagramVertex D.diagram) = D.underlying :=
    SSet.evalAt_app_diagramVertex D.diagram oneVertex
  let e := (η.map (SSet.evalAt C oneVertex)).ofEq rfl hu
  have hv := (InfinityCat.TwoCells.nonempty_compStruct_iff
    (pickEdge L (evalAt_diagramObj L D₀).symm (pick x)) e
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v))).1 ⟨SSet.Edge.CompStruct.mk σ hσ₂ hσ₀ hσ₁⟩
  have hw := (InfinityCat.TwoCells.nonempty_compStruct_iff
    (pickEdge L (evalAt_diagramObj L D₀).symm (pick x)) e
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm w))).1 ⟨SSet.Edge.CompStruct.mk τ hτ₂ hτ₀ hτ₁⟩
  exact hv.symm.trans hw

include hrefl hD₀ hη

/-- The fully dualizable objects of a rectified object form a union of components. -/
theorem isComponentInclusion_fullyDualizableSpace :
    IsComponentInclusion (fullyDualizableSpace L hM D).ι := by
  refine isComponentInclusion_fullSubcomplex _ fun v w hvw hv => ?_
  obtain ⟨x, τ, hx, ht₂, ht₀, ht₁⟩ :=
    (mem_fullyDualizableSpace_iff_of_rectification (hM := hM) η hrefl hD₀ hη v).1
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hv)
  obtain ⟨ρ⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2
    (((InfinityCat.TwoCells.nonempty_compStruct_iff
      (pickEdge L (evalAt_diagramObj L D₀).symm (pick x))
      ((η.map (SSet.evalAt C oneVertex)).ofEq rfl
        (SSet.evalAt_app_diagramVertex D.diagram oneVertex))
      (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v))).1
        ⟨SSet.Edge.CompStruct.mk τ ht₂ ht₀ ht₁⟩).trans (homMk_edge_eq_of_π₀_mk_eq hvw))
  exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
    (mem_fullyDualizableSpace_of_rectification (hM := hM) η hD₀ hx ρ.d₂ ρ.d₀ ρ.d₁)

include hc₂ hclass

/-- The comparison of objects sends exactly the fully dualizable objects of the rectification
to fully dualizable objects. -/
theorem mem_fullyDualizableSpace_iff_of_comparison (x : (D₀.obj (1 : ℕ)).obj.Obj) :
    c₂.app (op ⦋0⦌) (ULift.up x) ∈ (fullyDualizableSpace L hM D).obj (op ⦋0⦌) ↔
      IsFullyDualizable (D₀ ⋙ ObjectProperty.ι _) x := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := hclass x
  refine ⟨fun hx => ?_, fun hx =>
    mem_fullyDualizableSpace_of_rectification η hD₀ hx h₂ h₀ h₁⟩
  obtain ⟨x', τ, hx', ht₂, ht₀, ht₁⟩ :=
    (mem_fullyDualizableSpace_iff_of_rectification η hrefl hD₀ hη _).1 hx
  obtain ⟨σ', h₂', h₀', h₁'⟩ := hclass x'
  have h := hc₂.bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans ((π₀_mk_eq_of_homMk_edge_eq _ _
    (homMk_edge_eq_of_triangles η ht₂ ht₀ ht₁ h₂' h₀' h₁')).trans (SSet.mapπ₀_mk _ _).symm))
  exact hrefl D₀ D₀ (𝟙 D₀)
    (fun p k => isWeakEquivalence_of_isIso _) hD₀ x x' (π₀_mk_eq_of_uliftUp h) hx'

/-- If evaluation into the rectification is a weak homotopy equivalence onto its fully
dualizable objects and the comparisons commute with an evaluation into `D` up to homotopy, this
evaluation is a weak homotopy equivalence onto the fully dualizable objects of `D`. -/
theorem exists_weakEquivalence_fullyDualizableSpace_of_comparison
    [SSet.KanComplex
      (SSet.uliftFunctor.{u + 1, u}.obj (((D₀ ⋙ ObjectProperty.ι _).obj (1 : ℕ)).core))]
    {B : SegalGamma ⥤ InftyNCat.{u} n} {b : (B.obj (1 : ℕ)).obj.Obj}
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hb : IsFullyDualizable (B ⋙ ObjectProperty.ι _) b)
    {φ : funSpace L hM B D ⟶ objectSpace L D} (hφ : IsEvaluation L hM B D b φ)
    {ψ₀ : (symmMonoidalFun (B ⋙ ObjectProperty.ι _) (D₀ ⋙ ObjectProperty.ι _)).core ⟶
      (fullyDualizableCore (D₀ ⋙ ObjectProperty.ι _) hD₀ : SSet.{u})}
    (hψ₀ : IsWeakEquivalence (SSet.uliftFunctor.{u + 1, u}.map ψ₀))
    {c₁ : SSet.uliftFunctor.{u + 1, u}.obj
        (symmMonoidalFun (B ⋙ ObjectProperty.ι _) (D₀ ⋙ ObjectProperty.ι _)).core ⟶
      funSpace L hM B D}
    (hc₁ : IsWeakEquivalence c₁)
    (h : HomotopyClass.mk (SSet.uliftFunctor.{u + 1, u}.map
        (ψ₀ ≫ (fullyDualizableCore (D₀ ⋙ ObjectProperty.ι _) hD₀).ι) ≫ c₂) =
      HomotopyClass.mk (c₁ ≫ φ)) :
    ∃ ψ : funSpace L hM B D ⟶ (fullyDualizableSpace L hM D : SSet),
      ψ ≫ (fullyDualizableSpace L hM D).ι = φ ∧ IsWeakEquivalence ψ := by
  obtain ⟨ψ, hψ⟩ := exists_lift_fullyDualizableSpace L D hB hb hφ
  refine ⟨ψ, hψ, ?_⟩
  have : SSet.KanComplex (objectSpace L D) :=
    SSet.kanComplex_homSpace_of_quasicategory (imagePoint L) D.underlying
  have hi : IsComponentInclusion (fullyDualizableCore (D₀ ⋙ ObjectProperty.ι _) hD₀).ι :=
    isComponentInclusion_fullSubcomplex (IsFullyDualizable (D₀ ⋙ ObjectProperty.ι _))
      fun a b hab ha => hrefl D₀ D₀ (𝟙 D₀) (fun p k => isWeakEquivalence_of_isIso _) hD₀ b a
        hab.symm ha
  refine isWeakEquivalence_of_matching (isComponentInclusion_uliftFunctor_map hi)
    (isComponentInclusion_fullyDualizableSpace η hrefl hD₀ hη) hc₂ (fun x => ?_)
    hψ₀ hc₁ ψ (by rw [hψ, ← Functor.map_comp]; exact h)
  have hx := mem_fullyDualizableSpace_iff_of_comparison (hM := hM) η hrefl hD₀ hη c₂ hc₂ hclass
    x.down
  constructor
  · rintro ⟨⟨v, hv⟩, rfl : v = _⟩
    exact ⟨ULift.up ⟨x.down, (InfinityCat.vertex_mem_fullSubcomplex_iff
      (P := IsFullyDualizable (D₀ ⋙ ObjectProperty.ι _)) _).2 (hx.1 hv)⟩, rfl⟩
  · rintro ⟨⟨⟨a, ha⟩⟩, rfl⟩
    exact ⟨⟨_, hx.2 ((InfinityCat.vertex_mem_fullSubcomplex_iff
      (P := IsFullyDualizable (D₀ ⋙ ObjectProperty.ι _)) a).1 ha)⟩, rfl⟩

end

end CobordismGeneral.Models
