/-
Coloured curves over the colours of a loop.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ForgetColours
import Canon.FusionFieldTheory.Proofs.Powers.CircleLoop
import Canon.Lemmas.FiniteGauge.Classification

/-!
# The colours of a loop

Curves with a parameter in a simplicial set over the colours are curves coloured by their
parameter, naturally in the parameters and in the colours.  A loop of colours is, exactly on the
unit interval, the image of a loop in colours weakly equivalent to the circle.  Its lift to a
principal bundle ends at the translate of its start by the holonomy, so the framed theories along
it are those of the family along the arrow of the holonomy.

## Main definitions and results

* `FusionFieldTheory.CircleValue.colourCurves k`: curves with the colours of their parameters.
* `FusionFieldTheory.CircleValue.exists_loopColours`: **the colours of a loop.**
* `FusionFieldTheory.CircleValue.homotopyClass_mk_loopColours`: **the theories along a loop.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism Bundle
open CobordismLow (extComplex stdRestrict)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (colouredFrameType colouredPairing recolour)
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.CircleValue

section Curves

variable {Y : Type} [TopologicalSpace Y] {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}

/-- A family of curves with the colour of a simplex of colours at each parameter. -/
def addColour (u : C(Canon.TopologicalSimplex a.len, Y))
    (s₁ : StructuredFamily (fieldStructure (frameType 1 1)) m k a) :
    StructuredFamily (fieldStructure (colouredFrameType Y)) m k a :=
  let φ : TangentField (frameType 1 1) s₁.family.total := s₁.str
  ⟨s₁.family, ({
    value := fun p ↦ (φ.value p, u p.1.2)
    continuous_value := φ.continuous_value.prodMk
      (u.continuous.comp (continuous_snd.comp continuous_subtype_val))
    isAdmissible := fun p ↦ ⟨φ.isAdmissible p, trivial⟩ } :
    TangentField (colouredFrameType Y) s₁.family.total)⟩

/-- Colours commute with reindexing, the simplex of colours pulled back. -/
theorem addColour_reindex {m' : ℕ} {k' : Fin 1 → ℕ}
    (u : C(Canon.TopologicalSimplex b.len, Y))
    (s₁ : StructuredFamily (fieldStructure (frameType 1 1)) m k b)
    (φ : Fin m → Option (Fin m')) (r : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    addColour (u.comp (Canon.TopologicalSimplex.map f)) (s₁.reindex φ r f) =
      (addColour u s₁).reindex φ r f :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- **Curves with the colours of their parameters.** -/
def colourCurves {K : SSet.{0}} (k : K ⟶ extComplex Y) :
    curves ⋙ tensorRight K ⟶ fieldBord (colouredFrameType Y) where
  app d :=
    { app := fun L ↦ ↾fun z ↦ addColour (a := L.unop)
        (stdRestrict (show C(ExtSimplex L.unop.len, Y) from k.app L z.2)) z.1
      naturality := fun L L' f ↦ by
        ext ⟨s₁, u⟩
        refine (congrArg (fun w ↦ addColour (a := L'.unop) w _) ?_).trans
          (addColour_reindex _ s₁ some (fun _ ↦ OrderHom.id) f.unop)
        exact (congrArg (fun w : C(ExtSimplex L'.unop.len, Y) ↦ stdRestrict w)
          (ConcreteCategory.congr_hom (k.naturality f) u)).trans
            (CobordismLow.stdRestrict_map (show C(ExtSimplex L.unop.len, Y) from k.app L u) f.unop) }
  naturality d d' f := by
    ext L ⟨s₁, u⟩
    refine Eq.trans ?_ (CobordismLow.Opens.fieldBord_map_apply f _).symm
    refine (congrArg (addColour (a := L.unop) _)
      (CobordismLow.Opens.fieldBord_map_apply f s₁)).trans ?_
    refine Eq.trans ?_ (addColour_reindex _ s₁ _ _ (𝟙 L.unop))
    rw [Canon.TopologicalSimplex.map_id, ContinuousMap.comp_id]
    rfl

/-- On smooth curves these are the curves paired with the simplices of their colours. -/
theorem smoothPairs_colourCurves {K : SSet.{0}} (k : K ⟶ extComplex Y) :
    smoothPairs K ≫ colourCurves k = (_ ◁ (Functor.const _).map k) ≫ colouredPairing Y := by
  ext d L ⟨x, u⟩
  refine StructuredFamily.eq_of_value_eq rfl fun p _ hp' ↦ Eq.trans ?_
    (CobordismLow.Slices.value_colouredPairing Y d L x (k.app L u) ⟨p, hp'⟩).symm
  rfl

/-- Recolouring the curves is moving the colours. -/
theorem colourCurves_recolour {Y' : Type} [TopologicalSpace Y'] {K : SSet.{0}}
    (k : K ⟶ extComplex Y) (c : C(Y, Y')) :
    colourCurves k ≫ recolour c = colourCurves (k ≫ extSing.map c) := by
  ext d L ⟨x, u⟩
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The curves are natural in the parameters. -/
theorem whiskerLeft_colourCurves {K K' : SSet.{0}} (l : K' ⟶ K) (k : K ⟶ extComplex Y) :
    Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l) ≫ colourCurves k =
      colourCurves (l ≫ k) := by
  ext d L ⟨x, u⟩
  rfl

end Curves

section Loop

variable {B : Type} [TopologicalSpace B]

/-- The parameter of the extended interval, kept in the unit interval. -/
def clampedParameter : C(ExtSimplex 1, I) :=
  ⟨fun s ↦ Set.projIcc 0 1 zero_le_one (s.1 1),
    continuous_projIcc.comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- At a point of the standard edge it is the parameter of that point. -/
theorem clampedParameter_edgePoint (t : I) :
    clampedParameter (ExtSimplex.edgePoint t) = t := by
  simp [clampedParameter, ExtSimplex.edgePoint]

/-- The edge of a map out of the circle has one value at the two vertices. -/
theorem edge_vertex_eq {Y : Type} [TopologicalSpace Y] (k : circle ⟶ extComplex Y)
    {s₁ : C(ExtSimplex 1, Y)}
    (hσ : circleProj ≫ k = SSet.yonedaEquiv.symm
      (show (extComplex Y).obj (op ⦋1⦌) from s₁)) (i : Fin 2) :
    s₁ (ExtSimplex.vertex i) =
      (show C(ExtSimplex 0, Y) from k.app (op ⦋0⦌) circleBase) (ExtSimplex.vertex 0) := by
  have h : intervalVertex i ≫ circleProj ≫ k =
      SSet.const (k.app (op ⦋0⦌) circleBase) := by
    rw [intervalVertex, ← Category.assoc, SSet.const_comp, circleProj_app_vertex,
      SSet.const_comp]
  have h' := eq_of_const_eq ((intervalVertex_comp_extSingEdge s₁ i).symm.trans
    ((congrArg (intervalVertex i ≫ ·) hσ).symm.trans h))
  exact DFunLike.congr_fun (show (ContinuousMap.const (ExtSimplex 0) (s₁ (ExtSimplex.vertex i)) :
    C(ExtSimplex 0, Y)) = k.app (op ⦋0⦌) circleBase from h') (ExtSimplex.vertex 0)

/-- Every arrow of a group is a loop of its nerve. -/
theorem exists_circle_arrow {G : Type} [Group G] (g : G) :
    ∃ k' : circle ⟶ nerve (SingleObj G), circleProj ≫ k' = SSet.yonedaEquiv.symm
      (show (nerve (SingleObj G)).obj (op ⦋1⦌) from
        ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from g)) := by
  refine (exists_circle_desc _ (x := ComposableArrows.mk₀ (SingleObj.star G)) fun i ↦ ?_).imp
    fun _ h ↦ h.1
  rw [intervalVertex, SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- **The colours of a loop.** A loop of colours is the image, exactly, of a loop in colours
weakly equivalent to the circle, and the map out of the circle to these is over the loop up to
homotopy; a lift of the loop ends at the translate of its start by an element, not the unit
where the holonomy of the loop is never the unit. -/
theorem exists_loopColours {G : Type} [Group G] (W : FiniteGauge.PrincipalBundleB G B)
    (γ : C(I, B)) (hγ : γ 0 = γ 1) :
    ∃ (Y : TopCat.{0}) (_ : T2Space Y) (k : circle ⟶ extComplex Y) (c : C(Y, B)) (δ : C(I, Y))
      (a : G) (ω : C(ExtSimplex 1, W.TotalSpace)) (k₁ : circle ⟶ extComplex B),
      Canon.IsWeakEquivalence k ∧ δ 0 = δ 1 ∧ c.comp δ = γ ∧
        (∀ t : I, (show C(ExtSimplex 1, Y) from SSet.yonedaEquiv (circleProj ≫ k))
          (ExtSimplex.edgePoint t) = δ t) ∧
        k.app (op ⦋0⦌) circleBase =
          (ContinuousMap.const (ExtSimplex 0) (δ 0) : C(ExtSimplex 0, Y)) ∧
        ω (ExtSimplex.vertex 1) = MulOpposite.op a⁻¹ • ω (ExtSimplex.vertex 0) ∧
        circleProj ≫ k₁ = SSet.yonedaEquiv.symm
          (show (extComplex B).obj (op ⦋1⦌) from
            (⟨W.proj, W.isQuotientCoveringMap.continuous⟩ : C(W.TotalSpace, B)).comp ω) ∧
        HomotopyClass.mk (k ≫ extSing.map c) = HomotopyClass.mk k₁ ∧
        ((∀ e : W.proj ⁻¹' {γ 0}, W.holonomy e (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (⟨γ, rfl, hγ.symm⟩ : Path (γ 0) (γ 0)))) ≠ 1) → a ≠ 1) := by
  have cov := W.isQuotientCoveringMap.isCoveringMap
  obtain ⟨e, he⟩ := W.isQuotientCoveringMap.surjective (γ 0)
  let L : C(I, W.TotalSpace) := cov.liftPath γ e he.symm
  have hL0 : L 0 = e := cov.liftPath_zero ..
  have hL : ∀ t, W.proj (L t) = γ t := fun t ↦ congrFun (cov.liftPath_lifts γ e he.symm) t
  obtain ⟨g, hg⟩ := W.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    ((hL 1).trans (hγ.symm.trans he.symm))
  let ω := L.comp clampedParameter
  have hv : ∀ i : Fin 2, clampedParameter (ExtSimplex.vertex i) = (![0, 1] : Fin 2 → I) i := by
    intro i
    fin_cases i
    · exact (congrArg _ ExtSimplex.edgePoint_zero.symm).trans (clampedParameter_edgePoint 0)
    · exact (congrArg _ ExtSimplex.edgePoint_one.symm).trans (clampedParameter_edgePoint 1)
  have hω : ω (ExtSimplex.vertex 1) = g • ω (ExtSimplex.vertex 0) := by
    change L (clampedParameter _) = g • L (clampedParameter _)
    rw [hv 0, hv 1]
    exact (congrArg (g • ·) hL0).trans hg |>.symm
  let s₁ : C(ExtSimplex 1, B) :=
    (⟨W.proj, W.isQuotientCoveringMap.continuous⟩ : C(W.TotalSpace, B)).comp ω
  obtain ⟨k₁, hk₁, -⟩ := exists_circle_desc
    (SSet.yonedaEquiv.symm (show (extComplex B).obj (op ⦋1⦌) from s₁))
    (x := (ContinuousMap.const (ExtSimplex 0) (γ 0) : C(ExtSimplex 0, B))) fun i ↦ by
      refine (intervalVertex_comp_extSingEdge s₁ i).trans (congrArg SSet.const ?_)
      refine congrArg (ContinuousMap.const _) ((hL _).trans (congrArg γ (hv i) |>.trans ?_))
      fin_cases i
      exacts [rfl, hγ.symm]
  obtain ⟨Y, hY, k, c, hk, hc, hck⟩ := exists_circleColours k₁
  let τ : C(ExtSimplex 1, Y) := SSet.yonedaEquiv (circleProj ≫ k)
  have hτ : circleProj ≫ k = SSet.yonedaEquiv.symm
      (show (extComplex Y).obj (op ⦋1⦌) from τ) := (Equiv.symm_apply_apply _ _).symm
  let δ : C(I, Y) := τ.comp ⟨fun t ↦ ExtSimplex.edgePoint t,
    ExtSimplex.continuous_edgePoint.comp continuous_subtype_val⟩
  have hστ : ∀ x : stdSimplex ℝ (Fin 2),
      c (τ (ExtSimplex.ofStdSimplex x)) = s₁ (ExtSimplex.ofStdSimplex x) := fun x ↦ by
    have e : SSet.yonedaEquiv.symm (show (extComplex Y).obj (op ⦋1⦌) from τ) ≫
        (extSing.map c ≫ extSing.toSing B) =
        SSet.yonedaEquiv.symm (show (extComplex B).obj (op ⦋1⦌) from s₁) ≫ extSing.toSing B := by
      rw [← hτ, ← hk₁]
      simpa only [Category.assoc] using congrArg (circleProj ≫ ·) hc
    have h := SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans
      (e.trans (SSet.yonedaEquiv_symm_comp _ _)))
    have h' := congrArg (fun z ↦ (TopCat.of B).toSSetObjEquiv (op ⦋1⦌) z x) h
    exact (extSing.toSing_app_apply (op ⦋1⦌) (c.comp τ) x).symm.trans
      (h'.trans (extSing.toSing_app_apply (op ⦋1⦌) s₁ x))
  refine ⟨Y, hY, k, c, δ, g.unop⁻¹, ω, k₁, hk, ?_, ?_, fun _ ↦ rfl, ?_, ?_, hk₁, hck,
    fun hne ↦ ?_⟩
  · refine (congrArg τ ExtSimplex.edgePoint_zero).trans ((edge_vertex_eq k hτ 0).trans ?_)
    exact (edge_vertex_eq k hτ 1).symm.trans (congrArg τ ExtSimplex.edgePoint_one.symm)
  · refine ContinuousMap.ext fun t ↦ ?_
    let x : stdSimplex ℝ (Fin 2) := stdSimplexHomeomorphUnitInterval.symm t
    have hx : ExtSimplex.ofStdSimplex x = ExtSimplex.edgePoint t := by
      apply ExtSimplex.ext
      funext i
      fin_cases i <;> rfl
    change c (τ (ExtSimplex.edgePoint t)) = γ t
    rw [← hx, hστ x, hx]
    exact (hL _).trans (congrArg γ (clampedParameter_edgePoint t))
  · refine ContinuousMap.ext fun x ↦ ?_
    rw [ExtSimplex.eq_vertex_zero x]
    exact (edge_vertex_eq k hτ 0).symm.trans (congrArg τ ExtSimplex.edgePoint_zero.symm)
  · rwa [inv_inv, MulOpposite.op_unop]
  · intro hg1
    have hg' : g = 1 := by
      simpa using hg1
    have h1 : L 1 = e := by rw [← hg, hg']; exact one_smul _ _
    refine hne ⟨e, he⟩ ?_
    have := W.isQuotientCoveringMap.isCancelSMul
    refine MulOpposite.op_injective (IsCancelSMul.right_cancel _ _ e ?_)
    refine (W.op_holonomy_smul ⟨e, he⟩ _).trans ?_
    rw [MulOpposite.op_one, one_smul]
    exact (cov.monodromy_mk_eq_of_lift _ ⟨e, he⟩ L.continuous hL hL0).trans h1

end Loop

section Theory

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

/-- **The theories along a loop.** The framed theories along colours over a loop, up to homotopy,
are those of the family along the arrow of the translation at the end of its lift. -/
theorem homotopyClass_mk_loopColours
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
    (q₀ : Q) {a : G} {ω : C(ExtSimplex 1, W.TotalSpace)}
    (hω : ω (ExtSimplex.vertex 1) = MulOpposite.op a⁻¹ • ω (ExtSimplex.vertex 0))
    {k₁ : circle ⟶ extComplex B}
    (hk₁ : circleProj ≫ k₁ = SSet.yonedaEquiv.symm
      (show (extComplex B).obj (op ⦋1⦌) from
        (⟨W.proj, W.isQuotientCoveringMap.continuous⟩ : C(W.TotalSpace, B)).comp ω))
    {k₂ : circle ⟶ extComplex B} (hk₂ : HomotopyClass.mk k₂ = HomotopyClass.mk k₁)
    {k' : circle ⟶ nerve (SingleObj G)}
    (hk' : circleProj ≫ k' = SSet.yonedaEquiv.symm (show (nerve (SingleObj G)).obj (op ⦋1⦌) from
      ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from a⁻¹))) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
    HomotopyClass.mk (k₂ ≫ extSing.map (colourSection (ψ q₀)) ≫ PBordStrGamma.restrictFrames T) =
      HomotopyClass.mk (k' ≫ H ≫ homotopyFixedPoints.forget _ _) :=
  (HomotopyClass.mk_comp_congr_left hk₂ _).trans
    (homotopyClass_mk_colouredLoop hψ W hne hW H hT q₀ ω hω hk₁ hk')

end Theory

end FusionFieldTheory.CircleValue

end
