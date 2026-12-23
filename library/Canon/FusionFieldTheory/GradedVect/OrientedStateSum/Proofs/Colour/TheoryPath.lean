/-
Paths of theories with colours given by homotopies of families of fixed points.
-/
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Theory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.Agreement
import Canon.Lemmas.CobordismGeneral.GeneralLinear.FramedTheories
import Canon.Lemmas.FusionFieldTheory.FixedPoints.AlongHom
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Induced
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.WeakEquivalence

/-!
# Paths of theories with colours

Restriction along the frames and a point of their total space is a weak equivalence from the
theories on coloured manifolds to the homotopy fixed points, so an edge of fixed points between the
images of two theories comes from an edge of theories, and only from one up to homotopy relative
to the ends. A homotopy of families of fixed points thus gives more than two theories in one
component: it gives a path between them, characterised by two triangles with a common side.

## Main definitions

* `FusionFieldTheory.HaveCommonSide`: two pairs of edges with one composite.
* `FusionFieldTheory.Colour.theoryPoint`: the fixed point of a theory at a point of the frames.
* `FusionFieldTheory.Colour.IsPathAlong`: a path of theories along a homotopy of families.

## Main results

* `FusionFieldTheory.exists_edge_haveCommonSide`: lifting an edge along a weak equivalence.
* `FusionFieldTheory.Colour.exists_colouredTheory_path`: **the theory with colours and its path.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord CobordismGeneral.StructureGroup

noncomputable section

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Two triangles with a common third side, on the first two sides `a`, `b` and `a'`, `b'`: the
composites of the two paths are homotopic relative to their ends. -/
def HaveCommonSide {Y : SSet.{0}} (a b a' b' : Y _⦋1⦌) : Prop :=
  ∃ σ τ : Y _⦋2⦌, Y.δ 2 σ = a ∧ Y.δ 0 σ = b ∧ Y.δ 2 τ = a' ∧ Y.δ 0 τ = b' ∧ Y.δ 1 σ = Y.δ 1 τ

/-- **Lifting an edge along a weak equivalence.** For two composable edges starting at the image
of `x` and an edge with the same end starting at the image of `y`, there is an edge from `x` to
`y` whose image, followed by the third edge, has the composite of the first two. -/
theorem exists_edge_haveCommonSide {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {F : X ⟶ Y} (hF : HigherCat.IsWeakEquivalence F) {x y : X _⦋0⦌} {w z : Y _⦋0⦌}
    (a : SSet.Edge (F.app (op ⦋0⦌) x) w) (b : SSet.Edge w z)
    (c : SSet.Edge (F.app (op ⦋0⦌) y) z) :
    ∃ P : SSet.Edge x y, HaveCommonSide a.edge b.edge (F.app (op ⦋1⦌) P.edge) c.edge := by
  have := Canon.PathGroupoid.isEquivalence_map
    ((HigherCat.Bridge.isWeakEquivalence_iff F).2 hF)
  obtain ⟨i, hi⟩ := (IsGroupoid.all_isIso (Canon.PathGroupoid.cls c)).out
  obtain ⟨p, hp⟩ := (Canon.PathGroupoid.map F).map_surjective
    (X := Canon.PathGroupoid.vertex x) (Y := Canon.PathGroupoid.vertex y)
    (Canon.PathGroupoid.cls a ≫ Canon.PathGroupoid.cls b ≫ i)
  obtain ⟨P, rfl⟩ := Canon.PathGroupoid.cls_surjective p
  obtain ⟨m, hm⟩ := Canon.PathGroupoid.cls_surjective
    (Canon.PathGroupoid.cls a ≫ Canon.PathGroupoid.cls b)
  obtain ⟨σ⟩ := Canon.PathGroupoid.nonempty_compStruct hm.symm
  obtain ⟨τ⟩ := Canon.PathGroupoid.nonempty_compStruct (a := P.map F) (b := c) (c := m) (by
    rw [← Canon.PathGroupoid.map_cls]
    refine (congrArg (· ≫ Canon.PathGroupoid.cls c) hp).trans (Eq.trans ?_ hm.symm)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi.2).trans (Category.comp_id _)))))
  exact ⟨P, σ.simplex, τ.simplex, σ.d₂, σ.d₀, τ.d₂, τ.d₀, σ.d₁.trans τ.d₁.symm⟩

namespace Colour

section Point

variable {n : ℕ} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction Γ Q] [ContinuousSMul Γ Q]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
  (hφ : Bundle.IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
  (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
  (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
    (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)

/-- The homotopy fixed points of theories at a fixed point `u` of the total space of frames. -/
abbrev theoryPoint :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) A).core :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫ homotopyFixedPoints.precomp u

variable {A}

/-- The fixed point of the image of a theory is the image of its fixed point. -/
theorem theoryPoint_postcompObj {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (ν : A ⟶ B)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
    (theoryPoint χ E hφ B u).app (op ⦋0⦌) (symmMonoidalFun.postcompObj ν Z) =
      (Stabilise.postcompFixedPoints χ ν).app (op ⦋0⦌)
        ((theoryPoint χ E hφ A u).app (op ⦋0⦌) Z) := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  refine Subtype.ext (funext fun k => funext fun σ => ?_)
  exact (Category.assoc _ _ _).symm

/-- Restriction at a point of the frames is a weak equivalence. -/
theorem isWeakEquivalence_theoryPoint [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (hA : IsSymmetricMonoidalComplete A) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    HigherCat.IsWeakEquivalence (theoryPoint χ E hφ A u) :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  (isWeakEquivalence_toHomotopyFixedPoints (A := A) E χ hA hφ).comp
    (homotopyFixedPoints.isWeakEquivalence_precomp
      (CobordismLow.smulApp_extSing_injective hφ.1)
      (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2) u)

/-- Theories of a fixed point have, at every point of the frames, fixed points joined to it. -/
theorem nonempty_edge_theoryPoint [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (hA : IsSymmetricMonoidalComplete A)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    Nonempty (SSet.Edge ((theoryPoint χ E hφ A u).app (op ⦋0⦌) Z) h) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  have := CobordismGeneral.kanComplex_symmMonoidalFun_core (PBordFrGamma n n) hA
  have : SSet.KanComplex (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
      (symmMonoidalFun (PBordFrGamma n n) A).core) :=
    kanComplex_equivariantHom_of_free fun _ p => smulApp_universalSpace_injective _ p
  obtain ⟨u', e⟩ := hZ
  obtain ⟨a⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2) u u'
  exact nonempty_edge_of_π₀_mk_eq _
    ((homotopyFixedPoints.π₀_mk_precomp_app_eq (SSet.π₀.sound a) _).trans e)

end Point

section Paths

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (Φ : A ⟶ B)

/-- The fixed point with colours of the image of a family is the image of its fixed point. -/
theorem colouredFixedPoint_postcompFixedPoints
    (H : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      nerve (SingleObj G) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) A).core) :
    let χ := (Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
    colouredFixedPoint (H ≫ Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion n) Φ) =
      (Stabilise.postcompFixedPoints χ Φ).app (op ⦋0⦌) (colouredFixedPoint H) := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun t => ?_))
  ext p
  rfl

/-- The fixed point with colours of a constant family is pulled back along the projection. -/
theorem colouredFixedPoint_const
    (b : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) B).core) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
    letI := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup n) G)
      (symmMonoidalFun (PBordFrGamma n n) B).core
    colouredFixedPoint (SSet.const b : nerve (SingleObj G) ⟶ _) = (fixedPointsAlong
      (extSing.map ((ContinuousMonoidHom.fst (Matrix.rotationGroup n) G) :
        C(Matrix.rotationGroup n × G, Matrix.rotationGroup n)))
      (𝟙 (symmMonoidalFun (PBordFrGamma n n) B).core) (fun _ _ _ => rfl)).app (op ⦋0⦌) b := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun t => ?_))
  ext p
  refine ((congrArg (fun q => q.1.app c (𝟙 c) (colourProjection.app c p))
    (show (SSet.const b : nerve (SingleObj G) ⟶ _).app c (colourMap.app c p) =
      (homotopyFixedPoints _ _).map (c.unop.const ⦋0⦌ 0).op b from rfl))).trans ?_
  refine congrArg (fun t' => b.1.app c t' (colourProjection.app c p)) ?_
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

variable {X Q : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n × G) Q]
  [ContinuousSMul (Matrix.rotationGroup n × G) Q]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
  (hφ : Bundle.IsClassifyingReduction
    (((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)) :
      Matrix.rotationGroup n × G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
  (u : (homotopyFixedPoints
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n × G))
    (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)

/-- A path `P` from the image of the theory `T` of a family `H` to a theory `T'` is **along** a
homotopy `K` of families from the image of `H`, closed by an edge `e` from the fixed point of
`T'`, when at the point `u` of the frames its image followed by `e` is, relative to the ends, the
image of a path from the fixed point of `T` to that of `H` followed by the fixed points with
colours of `K`. -/
def IsPathAlong
    (H : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      nerve (SingleObj G) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) A).core)
    (K : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
      nerve (SingleObj G) ⊗ (Δ[1] : SSet.{0}) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) B).core)
    {T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    {T' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) B).Obj}
    (e : (@homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup n × G)) (symmMonoidalFun (PBordFrGamma n n) B).core _
      (PBordFrGamma.symmMonoidalFunModObj.compHom n B
        ((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)))) _⦋1⦌)
    (P : SSet.Edge
      (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) B).core)
      (symmMonoidalFun.postcompObj Φ T) T') : Prop :=
  let χ := (Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
  ∃ eT : SSet.Edge ((theoryPoint χ E hφ A u).app (op ⦋0⦌) T) (colouredFixedPoint H),
    HaveCommonSide ((Stabilise.postcompFixedPoints χ Φ).app (op ⦋1⦌) eT.edge)
      (colouredFixedPointsEdge K).edge ((theoryPoint χ E hφ B u).app (op ⦋1⦌) P.edge) e

/-- **The theory with colours and its path.** The theory of the fixed point with colours of a
family whose image starts a homotopy has a path from its image to every theory whose fixed point
is joined to the end of the homotopy, along the homotopy and that edge. -/
theorem exists_colouredTheory_path (hA : IsSymmetricMonoidalComplete A)
    (hB : IsSymmetricMonoidalComplete B)
    (H : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      nerve (SingleObj G) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) A).core)
    (K : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
      nerve (SingleObj G) ⊗ (Δ[1] : SSet.{0}) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) B).core)
    (hK : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
      SSet.ι₀ ≫ K = H ≫ Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion n) Φ)
    {T' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) B).Obj}
    (e : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B
        ((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G))
      SSet.Edge ((theoryPoint ((Matrix.rotationGroup.inclusion n).comp
        (ContinuousMonoidHom.fst _ G)) E hφ B u).app (op ⦋0⦌) T')
        (colouredFixedPoint (SSet.ι₁ ≫ K))) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
    ∃ T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj,
      PBordStrGamma.IsTheoryOfFixedPoint
        ((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)) E hφ T
        (colouredFixedPoint H) ∧
      ∃ P, IsPathAlong Φ E hφ u H K (T := T) (T' := T') e.edge P := by
  let χ := (Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
  have := CobordismGeneral.kanComplex_symmMonoidalFun_core
    (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) hB
  have := CobordismGeneral.kanComplex_symmMonoidalFun_core (PBordFrGamma n n) hB
  have : SSet.KanComplex (homotopyFixedPoints
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n × G))
      (symmMonoidalFun (PBordFrGamma n n) B).core) :=
    kanComplex_equivariantHom_of_free fun _ p => smulApp_universalSpace_injective _ p
  obtain ⟨T, hT⟩ := exists_colouredTheory E hA hφ H
  obtain ⟨eT⟩ := nonempty_edge_theoryPoint χ E hφ u hA hT
  obtain ⟨P, hP⟩ := exists_edge_haveCommonSide (isWeakEquivalence_theoryPoint χ E hφ u hB)
    (SSet.Edge.mk (eT.map (Stabilise.postcompFixedPoints χ Φ)).edge
      ((eT.map (Stabilise.postcompFixedPoints χ Φ)).src_eq.trans
        (theoryPoint_postcompObj χ E hφ u Φ T).symm)
      ((eT.map (Stabilise.postcompFixedPoints χ Φ)).tgt_eq.trans
        ((colouredFixedPoint_postcompFixedPoints Φ H).symm.trans
          (congrArg (fun f => colouredFixedPoint f) hK.symm))))
    (colouredFixedPointsEdge K) e
  exact ⟨T, hT, P, eT, hP⟩

end Paths

end Colour

end FusionFieldTheory
