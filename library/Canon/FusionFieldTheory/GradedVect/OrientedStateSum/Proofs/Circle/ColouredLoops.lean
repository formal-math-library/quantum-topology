/-
The framed theories of a theory with colours along loops of colours.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColourEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.TheoryLoops
import Canon.PrTensor.Presentation.Proofs.TensPort.KanSquare

/-!
# The framed theories of a theory with colours along loops of colours

Two paths of a space without homotopy groups, each from a point to its translate by one element,
bound a square whose sides are translates.  So a map which the element does not move sees them as
homotopic loops.  For a theory with colours the framed theories along a loop of colours, lifted to
the total space with ends differing by an element, are thus the underlying theories of the family
along the arrow of this element.

## Main results

* `FusionFieldTheory.exists_square_of_subsingleton_pi`: the squares.
* `FusionFieldTheory.CircleValue.homotopyClass_mk_colouredLoop`: **the loops of colours.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle Limits
open HigherCat.homotopyFixedPoints (universalSpace familyValue loopValue)
open BraidedDualizability.BrTensModel.Universe (PathGroupoid.exists_square)

noncomputable section

namespace FusionFieldTheory

section Squares

variable {Z : Type} [TopologicalSpace Z]

/-- An edge of singular simplices as a map out of the interval starts and ends at its values at the
vertices. -/
theorem intervalVertex_comp_extSingEdge (ω : C(ExtSimplex 1, Z)) (i : Fin 2) :
    intervalVertex i ≫ SSet.yonedaEquiv.symm
        (show (ContinuousMap.yonedaPresheaf extSimplexTop Z : SSet.{0}).obj (op ⦋1⦌) from ω) =
      SSet.const (show (ContinuousMap.yonedaPresheaf extSimplexTop Z : SSet.{0}).obj (op ⦋0⦌) from
        ContinuousMap.const (ExtSimplex 0) (ω (ExtSimplex.vertex i))) := by
  rw [intervalVertex, SSet.const_comp]
  refine congrArg SSet.const (ContinuousMap.ext fun s ↦ ?_)
  rw [ExtSimplex.eq_vertex_zero s]
  exact congrArg ω (ExtSimplex.map_vertex _ _)

/-- **Squares in a space without homotopy groups**: four edges with matching ends bound one. -/
theorem exists_square_of_subsingleton_pi (hne : Nonempty Z)
    (hZ : ∀ (k : ℕ) (z : Z), Subsingleton (HomotopyGroup.Pi k Z z))
    (ω ω' δ δ' : C(ExtSimplex 1, Z))
    (h₀ : δ (ExtSimplex.vertex 0) = ω (ExtSimplex.vertex 0))
    (h₀' : δ (ExtSimplex.vertex 1) = ω' (ExtSimplex.vertex 0))
    (h₁ : δ' (ExtSimplex.vertex 0) = ω (ExtSimplex.vertex 1))
    (h₁' : δ' (ExtSimplex.vertex 1) = ω' (ExtSimplex.vertex 1)) :
    ∃ s : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Z,
      SSet.ι₀ ≫ s = SSet.yonedaEquiv.symm ω ∧ SSet.ι₁ ≫ s = SSet.yonedaEquiv.symm ω' ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ s =
        SSet.yonedaEquiv.symm δ ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ s =
        SSet.yonedaEquiv.symm δ' := by
  let S : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop Z
  let v : Z → S _⦋0⦌ := fun z ↦ ContinuousMap.const (ExtSimplex 0) z
  let e : ∀ (σ : C(ExtSimplex 1, Z)) {x y : Z}, σ (ExtSimplex.vertex 0) = x →
      σ (ExtSimplex.vertex 1) = y → SSet.Edge (v x) (v y) := fun σ _ _ hx hy ↦
    SSet.Edge.mk σ ((extSing_δ_one_edge σ).trans (congrArg v hx))
      ((extSing_δ_zero_edge σ).trans (congrArg v hy))
  -- paths with the same ends have one class
  have hcls : ∀ {x y : S _⦋0⦌} (a b : SSet.Edge x y),
      Canon.PathGroupoid.cls a = Canon.PathGroupoid.cls b := fun {x y} a b ↦ by
    obtain ⟨σ, -, hσ⟩ := InfinityCat.exists_boundary_two a (SSet.Edge.id y) b
    obtain ⟨c⟩ := hσ.1 (extSing.exists_boundary_filler hne hZ 2 σ)
    have h := Canon.PathGroupoid.cls_comp c
    rwa [Canon.PathGroupoid.cls_id, Category.comp_id] at h
  have hcomp : ∀ {x y z : S _⦋0⦌} (a : SSet.Edge x y) (b : SSet.Edge y z) (w : SSet.Edge x z),
      Canon.PathGroupoid.cls a ≫ Canon.PathGroupoid.cls b = Canon.PathGroupoid.cls w :=
    fun a b w ↦ by
      obtain ⟨d, hd⟩ := Canon.PathGroupoid.cls_surjective
        (Canon.PathGroupoid.cls a ≫ Canon.PathGroupoid.cls b)
      exact hd.symm.trans (hcls d w)
  obtain ⟨w, -⟩ := Canon.PathGroupoid.cls_surjective
    (Canon.PathGroupoid.cls (e ω rfl rfl) ≫ Canon.PathGroupoid.cls (e δ' h₁ h₁'))
  obtain ⟨s, hs₀, hs₁, hs₂, hs₃⟩ := PathGroupoid.exists_square (e ω rfl rfl) (e ω' rfl rfl)
    (e δ h₀ h₀') (e δ' h₁ h₁') ((hcomp _ _ w).trans (hcomp _ _ w).symm)
  refine ⟨s, hs₀, hs₁, ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ·)
      hs₂).trans (by rw [lift_snd_assoc, Category.id_comp]; rfl))
    refine (congrArg (· ≫ s) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).trans
      (Category.assoc _ _ _)
    · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
        SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [lift_snd, Category.assoc, whiskerRight_snd, lift_snd]
  · refine Eq.trans ?_ ((congrArg (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ·)
      hs₃).trans (by rw [lift_snd_assoc, Category.id_comp]; rfl))
    refine (congrArg (· ≫ s) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).trans
      (Category.assoc _ _ _)
    · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
        SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · rw [lift_snd, Category.assoc, whiskerRight_snd, lift_snd]

/-- **Loops along translates.** In a space without homotopy groups, paths from points to their
translates by one element give homotopic loops under a map which does not see the translation. -/
theorem homotopyClass_mk_eq_of_translate {G : Type} [Monoid G] [MulAction G Z]
    [ContinuousConstSMul G Z] (hne : Nonempty Z)
    (hZ : ∀ (k : ℕ) (z : Z), Subsingleton (HomotopyGroup.Pi k Z z)) (g : G)
    {Y : SSet.{0}} (F : ContinuousMap.yonedaPresheaf extSimplexTop Z ⟶ Y)
    (hF : ∀ σ : C(ExtSimplex 1, Z), F.app (op ⦋1⦌) ((⟨(g • ·), continuous_const_smul g⟩ :
      C(Z, Z)).comp σ) = F.app (op ⦋1⦌) σ)
    (ω ω' : C(ExtSimplex 1, Z)) (hω : ω (ExtSimplex.vertex 1) = g • ω (ExtSimplex.vertex 0))
    (hω' : ω' (ExtSimplex.vertex 1) = g • ω' (ExtSimplex.vertex 0))
    {l l' : circle ⟶ Y} (hl : circleProj ≫ l = SSet.yonedaEquiv.symm ω ≫ F)
    (hl' : circleProj ≫ l' = SSet.yonedaEquiv.symm ω' ≫ F) :
    HomotopyClass.mk l = HomotopyClass.mk l' := by
  have h0 : Subsingleton (ZerothHomotopy Z) := by
    have := hZ 0 (ω (ExtSimplex.vertex 0))
    exact (HomotopyGroup.pi0EquivZerothHomotopy (x := ω (ExtSimplex.vertex 0))).symm.subsingleton
  obtain ⟨δ, hδ₀, hδ₁⟩ := (extSing.exists_edge_iff_joined (ω (ExtSimplex.vertex 0))
    (ω' (ExtSimplex.vertex 0))).2 (Quotient.exact (h0.elim (Quotient.mk _ _) (Quotient.mk _ _)))
  let δ' : C(ExtSimplex 1, Z) := (⟨(g • ·), continuous_const_smul g⟩ : C(Z, Z)).comp δ
  obtain ⟨s, hs₀, hs₁, hs₂, hs₃⟩ := exists_square_of_subsingleton_pi hne hZ ω ω' δ δ' hδ₀ hδ₁
    ((congrArg (g • ·) hδ₀).trans hω.symm) ((congrArg (g • ·) hδ₁).trans hω'.symm)
  refine homotopyClass_mk_eq_of_square (s ≫ F) ?_ ?_ ?_
  · rw [← Category.assoc, hs₂, ← Category.assoc, hs₃]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact (congrArg (F.app (op ⦋1⦌)) (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
      ((hF δ).symm.trans (congrArg (F.app (op ⦋1⦌))
        (Equiv.apply_symm_apply (SSet.yonedaEquiv
          (X := ContinuousMap.yonedaPresheaf extSimplexTop Z)) δ').symm))
  · rw [← Category.assoc, hs₀, hl]
  · rw [← Category.assoc, hs₁, hl']

/-- The value of a fixed point of the singular simplices along an edge from a vertex to its
translate is a path to the translate of its start. -/
theorem exists_translate_loopValue {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G Z] [ContinuousSMul G Z] (g : G)
    {v : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0})) _⦋0⦌}
    {p : Δ[1] ⟶ universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0})}
    (hp₀ : intervalVertex 0 ≫ p = SSet.const v)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const
      (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0})
        (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (ContinuousMap.const (ExtSimplex 0) g) v))
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Z)) _⦋0⦌) :
    ∃ z : C(ExtSimplex 1, Z), SSet.yonedaEquiv.symm
        (show (ContinuousMap.yonedaPresheaf extSimplexTop Z : SSet.{0}).obj (op ⦋1⦌) from z) =
          loopValue u p ∧ z (ExtSimplex.vertex 1) = g • z (ExtSimplex.vertex 0) := by
  refine ⟨SSet.yonedaEquiv (loopValue u p), Equiv.symm_apply_apply _ _, ?_⟩
  let z : C(ExtSimplex 1, Z) := SSet.yonedaEquiv (loopValue u p)
  have hzp : SSet.yonedaEquiv.symm
      (show (ContinuousMap.yonedaPresheaf extSimplexTop Z : SSet.{0}).obj (op ⦋1⦌) from z) =
        loopValue u p := Equiv.symm_apply_apply _ _
  have hend : ∀ i : Fin 2, intervalVertex i ≫ loopValue u p =
      lift (intervalVertex i ≫ p) (𝟙 (Δ[0] : SSet.{0})) ≫ familyValue (SSet.const u) := fun i ↦ by
    rw [loopValue, ← Category.assoc, comp_lift,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (intervalVertex i ≫ _) (𝟙 _)]
  have h₀ := (hend 0).trans
    ((congrArg (fun t ↦ lift t (𝟙 _) ≫ _) hp₀).trans (lift_const_comp_familyValue_const _ u))
  have h₁ := (hend 1).trans
    ((congrArg (fun t ↦ lift t (𝟙 _) ≫ _) hp₁).trans (lift_const_comp_familyValue_const _ u))
  have e₀ := eq_of_const_eq ((intervalVertex_comp_extSingEdge z 0).symm.trans
    ((congrArg (intervalVertex 0 ≫ ·) hzp).trans h₀))
  have e₁ := (eq_of_const_eq ((intervalVertex_comp_extSingEdge z 1).symm.trans
    ((congrArg (intervalVertex 1 ≫ ·) hzp).trans h₁))).trans (u.2 _ _ _ _)
  exact (congrArg (fun f : C(ExtSimplex 0, Z) ↦ f (ExtSimplex.vertex 0)) e₁).trans
    (congrArg (g • ·) (congrArg (fun f : C(ExtSimplex 0, Z) ↦ f (ExtSimplex.vertex 0)) e₀).symm)

end Squares

namespace CircleValue

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {X Q B : Type} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace B] [T2Space B]
  [Topology.CWComplex (Set.univ : Set B)]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [MulAction (Matrix.rotationGroup 2) Q]
  {pr : Q → X} {ψ : Q → (orthonormalFrameBundle 2 E).TotalSpace}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Along two paths of the coloured total space to translates by `(1, a)`, one of which lies over
one frame, the framed theories are homotopic loops. -/
theorem homotopyClass_mk_colourPaths
    (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr ψ)
    (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi i W.TotalSpace w))
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2) A).Obj)
    (q₀ : Q) {a : G} (ω : C(ExtSimplex 1, W.TotalSpace))
    (hω : ω (ExtSimplex.vertex 1) = MulOpposite.op a⁻¹ • ω (ExtSimplex.vertex 0))
    {k : circle ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B}
    (hk : circleProj ≫ k = SSet.yonedaEquiv.symm
      (show (ContinuousMap.yonedaPresheaf extSimplexTop B : SSet.{0}).obj (op ⦋1⦌) from
        (⟨W.proj, W.isQuotientCoveringMap.continuous⟩ : C(W.TotalSpace, B)).comp ω))
    (z : C(ExtSimplex 1, ColourTotal B pr W))
    (hz :
      letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
      letI := CobordismGeneral.StructureGroup.pullbackAction
        (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
      z (ExtSimplex.vertex 1) =
        ((1, a) : Matrix.rotationGroup 2 × G) • z (ExtSimplex.vertex 0))
    {l : circle ⟶ (symmMonoidalFun (PBordFrGamma 2 2) A).core}
    (hl :
      letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
      letI := CobordismGeneral.StructureGroup.pullbackAction
        (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
      circleProj ≫ l = SSet.yonedaEquiv.symm z ≫ extSing.map ⟨colourFrame B E ψ W,
        (isClassifyingReduction_colourFrame B hψ W hne hW).2.2.1⟩ ≫
          PBordStrGamma.restrictFrames T) :
    HomotopyClass.mk (k ≫ extSing.map (colourSection (ψ q₀)) ≫ PBordStrGamma.restrictFrames T) =
      HomotopyClass.mk l := by
  let _ := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have hcol := isClassifyingReduction_colourFrame B hψ W hne hW
  have := hcol.1.continuousSMul
  let g : Matrix.rotationGroup 2 × G := (1, a)
  have hg : (Matrix.rotationGroup.inclusion 2).toMonoidHom.comp (MonoidHom.fst _ G) g = 1 :=
    map_one (Matrix.rotationGroup.inclusion 2)
  let z' : C(ExtSimplex 1, ColourTotal B pr W) :=
    ⟨fun t ↦ ⟨(ColourBase.mk (pr q₀) (W.proj (ω t)), (q₀, ω t)), rfl⟩,
      ((ColourBase.continuous_mk continuous_const
        (W.isQuotientCoveringMap.continuous.comp ω.continuous)).prodMk
          (continuous_const.prodMk ω.continuous)).subtype_mk _⟩
  have hz' : z' (ExtSimplex.vertex 1) = g • z' (ExtSimplex.vertex 0) := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (one_smul _ q₀).symm hω))
    exact congrArg (ColourBase.mk (pr q₀)) ((congrArg W.proj hω).trans
      (W.isQuotientCoveringMap.map_smul _))
  refine homotopyClass_mk_eq_of_translate hcol.2.1.1 hcol.2.1.2 g
    (extSing.map ⟨colourFrame B E ψ W, hcol.2.2.1⟩ ≫ PBordStrGamma.restrictFrames T)
    (fun σ ↦ congrArg ((PBordStrGamma.restrictFrames T).app (op ⦋1⦌))
      (ContinuousMap.ext fun t ↦ (hcol.2.2.2.2 g (σ t)).trans
        ((congrArg (· • colourFrame B E ψ W (σ t)) hg).trans (one_smul _ _))))
    z' z hz' hz ?_ hl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hk).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ PBordStrGamma.restrictFrames T)
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm))
  exact congrArg SSet.yonedaEquiv.symm (ContinuousMap.ext fun t ↦ rfl)

/-- **The loops of colours.** For a theory with colours of a family of fixed points, the framed
theories along a loop of colours are homotopic to those of the family along the arrow `a⁻¹`, when
a lift of the loop to the total space ends at the translate of its start by `a`. -/
theorem homotopyClass_mk_colouredLoop
    (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr ψ)
    (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi i W.TotalSpace w))
    (H :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
      nerve (SingleObj G) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) A).core)
    {T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2) A).Obj}
    (hT :
      letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
      letI := CobordismGeneral.StructureGroup.pullbackAction
        (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
      haveI := (isClassifyingReduction_colourFrame B hψ W hne hW).1.continuousSMul
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
      PBordStrGamma.IsTheoryOfFixedPoint
        ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
        (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W hne hW) T
        (colouredFixedPoint H))
    (q₀ : Q) {a : G} (ω : C(ExtSimplex 1, W.TotalSpace))
    (hω : ω (ExtSimplex.vertex 1) = MulOpposite.op a⁻¹ • ω (ExtSimplex.vertex 0))
    {k : circle ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B}
    (hk : circleProj ≫ k = SSet.yonedaEquiv.symm
      (show (ContinuousMap.yonedaPresheaf extSimplexTop B : SSet.{0}).obj (op ⦋1⦌) from
        (⟨W.proj, W.isQuotientCoveringMap.continuous⟩ : C(W.TotalSpace, B)).comp ω))
    {k' : circle ⟶ nerve (SingleObj G)}
    (hk' : circleProj ≫ k' = SSet.yonedaEquiv.symm (show (nerve (SingleObj G)).obj (op ⦋1⦌) from
      ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from a⁻¹))) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
    HomotopyClass.mk (k ≫ extSing.map (colourSection (ψ q₀)) ≫ PBordStrGamma.restrictFrames T) =
      HomotopyClass.mk (k' ≫ H ≫ homotopyFixedPoints.forget _ _) := by
  let _ := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have hcol := isClassifyingReduction_colourFrame B hψ W hne hW
  have := hcol.1.continuousSMul
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
  let χ := (Matrix.rotationGroup.inclusion 2).comp
    (ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A χ
  obtain ⟨u, e⟩ := hT
  let g : Matrix.rotationGroup 2 × G := (1, a)
  have hg : χ g = 1 := map_one (Matrix.rotationGroup.inclusion 2)
  let p := colourEdgeOfUniversal (A := Matrix.rotationGroup 2) a
  have hp₀ := intervalVertex_zero_colourEdgeOfUniversal (A := Matrix.rotationGroup 2) a
  have hp₁ := intervalVertex_one_colourEdgeOfUniversal (A := Matrix.rotationGroup 2) a
  obtain ⟨lx, hlx⟩ := exists_circle_loopValue (smulApp_eq_self_of_map_eq_one χ hg) hp₀ hp₁
    ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
      ((PBordStrGamma.toHomotopyFixedPoints χ (colourBundle B E) hcol).app (op ⦋0⦌) T))
  have hly : circleProj ≫ k' ≫ H ≫ homotopyFixedPoints.forget _ _ =
      loopValue (colouredFixedPoint H) p := by
    rw [← Category.assoc, hk']
    exact (loopValue_colouredFixedPoint H a).symm
  refine Eq.trans ?_ (homotopyClass_mk_eq_of_loopValue (smulApp_eq_self_of_map_eq_one χ hg)
    hp₀ hp₁ e hlx hly)
  obtain ⟨z, hz, hz₁⟩ := exists_translate_loopValue g hp₀ hp₁ u
  refine homotopyClass_mk_colourPaths hψ W hne hW T q₀ ω hω hk z hz₁ (hlx.trans ?_)
  rw [loopValue, familyValue_precomp_toHomotopyFixedPoints χ hcol T u, ← Category.assoc]
  exact congrArg (· ≫ _) hz.symm

end CircleValue

end FusionFieldTheory
