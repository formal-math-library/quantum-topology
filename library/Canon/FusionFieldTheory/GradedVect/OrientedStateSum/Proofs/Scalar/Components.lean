/-
The scalars at all closed manifolds from the scalars at the connected ones.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.Pairing
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.VertexValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.DisjointUnion
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.FusionFieldTheory.Closed.Congr
import Canon.Lemmas.HigherCat.ClosedValueUnit
import Canon.Manifold.Orientation.Sphere

/-!
# Scalars at disconnected manifolds

A field theory has the scalar one at the empty manifold and the product of its scalars at a
disjoint union, and so has the partition function of the gauge theory of a finite group. If the
scalar of a theory is that number at every connected closed oriented 3-manifold, it is that number
at every one.

## Main results

* `FusionFieldTheory.isScalarValue_of_isEmpty`: the scalar at the empty manifold.
* `FusionFieldTheory.isScalarValue_partitionFunction_of_connected`: the reduction to connected
  manifolds.
-/

open CategoryTheory Opposite Simplicial Bundle Set HigherBord HigherCat TensorCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

universe w

/-- The threefold looping at an object, with its iterated identity, is the space of arrows from
an iterated identity to itself, with the identity there. -/
theorem sigma_iteratedLooping_three (X : NUpleSimplicialSpace.{w} 3) {x a : X.Obj} (ha : a = x)
    {f : (oneHom X a a).Obj} (hf : f = X.idHom a)
    {φ : (twoHom X f f).Obj} (hφ : φ = (oneHom X a a).idHom f) :
    (⟨iteratedLooping 3 (n := 0) X x, iteratedLooping.base 3 (n := 0) X x⟩ :
      Σ W : NUpleSimplicialSpace.{w} 0, W.Obj) =
        ⟨(twoHom X f f).homSpace φ φ, (twoHom X f f).idHom φ⟩ := by
  subst ha hf hφ
  exact (iteratedLooping.sigma_base_succ 2 (n := 0) X a).trans
    ((iteratedLooping.sigma_base_succ 1 (n := 0) _ _).trans
      (iteratedLooping.sigma_base_succ 0 (n := 0) _ _))

/-- A point equal to one equivalent to the marked point is equivalent to the marked point. -/
theorem isEquivalentObj_of_sigma_eq {T : NUpleSimplicialSpace.{w} 0} {b : T.Obj}
    {W : NUpleSimplicialSpace.{w} 0} {i : W.Obj}
    (h : (⟨T, b⟩ : Σ V : NUpleSimplicialSpace.{w} 0, V.Obj) = ⟨W, i⟩)
    {ℓ : T.Obj} {y : W.Obj} (hℓ : HEq ℓ y) (hy : IsEquivalentObj W y i) :
    IsEquivalentObj T b ℓ := by
  cases h
  cases hℓ
  exact Eq.symm hy

section Scalars

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)

include hP in
/-- The space of the loops of scalars, with its iterated identity, in the index form of
`scalarLoop`, is the space of 3-morphisms from the identity of the identity of the unit. -/
theorem sigma_scalarLoop :
    (⟨iteratedLooping 3 (n := 0) (Functor.obj (D := NUpleSimplicialSpace.{0} (0 + 3)) A (1 : ℕ))
        (gammaBase (n := 0 + 3) A e (1 : ℕ)),
      iteratedLooping.base 3 (n := 0) (Functor.obj (D := NUpleSimplicialSpace.{0} (0 + 3)) A
        (1 : ℕ)) (gammaBase (n := 0 + 3) A e (1 : ℕ))⟩ : Σ W : NUpleSimplicialSpace.{0} 0, W.Obj) =
      ⟨(twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
          (P.one (FinBimodCat.regular (FinTensorCat.vect k)))).homSpace (P.two (𝟙 _)) (P.two (𝟙 _)),
        (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
          (P.one (FinBimodCat.regular (FinTensorCat.vect k)))).idHom (P.two (𝟙 _))⟩ :=
  sigma_iteratedLooping_three (A.obj (1 : ℕ)) hP.1 hP.2.1 hP.2.2

/-- The loop of the scalar one is the iterated identity of the unit, up to a path. -/
theorem isEquivalentObj_base_scalarLoop_one :
    IsEquivalentObj _
      (iteratedLooping.base 3 (n := 0) (Functor.obj (D := NUpleSimplicialSpace.{0} (0 + 3)) A
        (1 : ℕ)) (gammaBase (n := 0 + 3) A e (1 : ℕ)))
      (scalarLoop P hP 1) := by
  refine isEquivalentObj_of_sigma_eq (sigma_scalarLoop P hP) (heq_scalarLoop P hP 1) ?_
  have h : TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) 1 =
      𝟙 (𝟙 _) :=
    BimoduleFunctor.hom_ext (one_smul k _)
  rw [h]
  exact P.three_id _

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 3 E).TotalSpace}
  (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj)

include hP in
/-- A theory has the scalar one at the empty manifold. -/
theorem isScalarValue_of_isEmpty {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [IsEmpty M]
    {o : Manifold.Orientation (𝓡∂ 3) M}
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌}
    (hp : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    P.IsScalarValue Z p 1 := by
  obtain ⟨-, r, j, -, -, -, hrange, -, -⟩ := hp
  rw [range_eq_empty] at hrange
  let p' := (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
    (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p
  have hp' : p' = (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
      (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌)
        (StableStrTuple.empty _ E 3 0 p'.1.1) := by
    refine (StableStrTuple.eq_empty_of_eq_empty _ ?_).trans
      (StableStrTuple.empty_gamma 3 p'.1.1 _).symm
    refine subset_empty_iff.1 fun z hz => ?_
    have hz' : z ∈ p.1.2 0 := hz.1
    exact (image_eq_empty.1 hrange).subset hz'
  refine (isScalarValue_iff_scalarLoop P hP Z p 1).2
    ((symmMonoidalFun.isLoopValue_congr (k := 3) Z _
      (isEquivalentObj_base_scalarLoop_one P hP)).1 ?_)
  change symmMonoidalFun.IsLoopValue 3 Z p' e _
  rw [hp']
  exact symmMonoidalFun.isLoopValue_unitHom_base (k := 3) Z
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero _ e

end Scalars

/-- An orientation-preserving smooth map of closed oriented manifolds is one of the manifolds
charted over the half-space. -/
theorem contMDiff_preserves_overHalfSpace {N N' : BordismB.ClosedOrientedManifold 3}
    {f : N.carrier → N'.carrier} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (ho : N.orientation.Preserves N'.orientation f) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
        (fun x : Manifold.OverHalfSpace 3 N.carrier => Manifold.OverHalfSpace.diffeomorph 3
          N'.carrier ∞ (f ((Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞).symm x))) ∧
      (Manifold.OverHalfSpace.orientation 3 N.orientation).Preserves
        (Manifold.OverHalfSpace.orientation 3 N'.orientation)
        (fun x : Manifold.OverHalfSpace 3 N.carrier => Manifold.OverHalfSpace.diffeomorph 3
          N'.carrier ∞ (f ((Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞).symm x))) := by
  let d := Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞
  let d' := Manifold.OverHalfSpace.diffeomorph 3 N'.carrier ∞
  refine ⟨d'.contMDiff.comp (hf.comp d.symm.contMDiff), fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := d') (f := f ∘ d.symm)
    (Manifold.ModelChange.preserves_equiv _ _ _ _)
    (Manifold.Orientation.PreservesAt.comp (g := f) (f := d.symm) (ho _)
      (Manifold.ModelChange.preserves_equiv_symm _ _ _ x)
      (hf.mdifferentiable (by simp) _) (d.symm.mdifferentiable (by simp) _))
    (d'.mdifferentiable (by simp) _)
    ((hf.comp d.symm.contMDiff).mdifferentiable (by simp) _)

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [Finite G]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 3 E).TotalSpace}
  (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj)

include hP in
/-- A theory with the scalars `z` and `z'` at two closed oriented manifolds has their product at
some bordism that is the disjoint union. -/
theorem exists_isScalarValue_sum
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (C N : BordismB.ClosedOrientedManifold 3) [SecondCountableTopology C.carrier]
    [SecondCountableTopology N.carrier] [SecondCountableTopology (C.sum N).carrier] {z z' : k}
    (hz : ∀ q, PBordStrGamma.IsClosedOrientedManifold pr φ q
      (Manifold.OverHalfSpace 3 C.carrier) (Manifold.OverHalfSpace.orientation 3 C.orientation) →
        P.IsScalarValue Z q z)
    (hz' : ∀ q, PBordStrGamma.IsClosedOrientedManifold pr φ q
      (Manifold.OverHalfSpace 3 N.carrier) (Manifold.OverHalfSpace.orientation 3 N.orientation) →
        P.IsScalarValue Z q z') :
    ∃ q, PBordStrGamma.IsClosedOrientedManifold pr φ q (Manifold.OverHalfSpace 3 (C.sum N).carrier)
        (Manifold.OverHalfSpace.orientation 3 (C.sum N).orientation) ∧
      P.IsScalarValue Z q (z * z') := by
  obtain ⟨hl, hlo⟩ := contMDiff_preserves_overHalfSpace (N := C) (N' := C.sum N)
    ContMDiff.inl (Manifold.Orientation.preserves_inl _ _)
  obtain ⟨hr, hro⟩ := contMDiff_preserves_overHalfSpace (N := N) (N' := C.sum N)
    ContMDiff.inr (Manifold.Orientation.preserves_inr _ _)
  let d := Manifold.OverHalfSpace.diffeomorph 3 (C.sum N).carrier ∞
  exact exists_isScalarValue_disjointUnion P hP Z hφ
    (Manifold.OverHalfSpace.orientation 3 C.orientation)
    (Manifold.OverHalfSpace.orientation 3 N.orientation)
    (Manifold.OverHalfSpace.orientation 3 (C.sum N).orientation) _ _ hl hr hlo hro
    (d.injective.comp (Sum.inl_injective.comp
      (Manifold.OverHalfSpace.diffeomorph 3 C.carrier ∞).symm.injective))
    (d.injective.comp (Sum.inr_injective.comp
      (Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞).symm.injective))
    (Set.disjoint_iff_forall_ne.2 fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ h =>
      Sum.inl_ne_inr (d.injective (ha.trans (h.trans hb.symm))))
    (Set.eq_univ_of_forall fun s => by
      rcases hd : d.symm s with a | b
      · exact Or.inl ⟨Manifold.OverHalfSpace.diffeomorph 3 C.carrier ∞ a,
          (congrArg d hd.symm).trans (d.apply_symm_apply s)⟩
      · exact Or.inr ⟨Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞ b,
          (congrArg d hd.symm).trans (d.apply_symm_apply s)⟩)
    hz hz'

include hP in
/-- **From connected manifolds to all manifolds.** If at every connected closed oriented
3-manifold the scalar is the partition function of the gauge theory of `G`, it is so at all of
them. -/
theorem isScalarValue_partitionFunction_of_connected
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (hconn : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
      (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌),
      PBordStrGamma.IsClosedOrientedManifold pr φ p M o →
        P.IsScalarValue Z p ((FiniteGauge.partitionFunction G M : ℚ) : k))
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌)
    (hp : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    P.IsScalarValue Z p ((FiniteGauge.partitionFunction G M : ℚ) : k) := by
  have hhom : ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (_ : S ≃ₜ T),
      FiniteGauge.partitionFunction G S = FiniteGauge.partitionFunction G T := fun ψ =>
    FiniteGauge.PrincipalBundleB.finsum_isoClass_eq_of_homeomorph ψ _ _ (fun _ => rfl) fun _ => rfl
  have hmul : ∀ (S T : Type) [TopologicalSpace S] [TopologicalSpace T],
      FiniteGauge.partitionFunction G (S ⊕ T) =
        FiniteGauge.partitionFunction G S * FiniteGauge.partitionFunction G T := fun S T _ _ =>
    FiniteGauge.PrincipalBundleB.finsum_isoClass_sum_eq_mul _ _ _ (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl
  have hsc : ∀ N : BordismB.ClosedOrientedManifold 3, SecondCountableTopology N.carrier :=
    fun N => ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  have key : ∀ N : BordismB.ClosedOrientedManifold 3, ∀ q,
      PBordStrGamma.IsClosedOrientedManifold pr φ q (Manifold.OverHalfSpace 3 N.carrier)
          (Manifold.OverHalfSpace.orientation 3 N.orientation) →
        P.IsScalarValue Z q ((FiniteGauge.partitionFunction G N.carrier : ℚ) : k) := by
    refine BordismB.ClosedOrientedManifold.induction_on_components ?_ ?_ ?_
    · intro N N' ψ hψ h q hq
      obtain ⟨hs, ho⟩ := contMDiff_preserves_overHalfSpace ψ.contMDiff hψ
      rw [← hhom ψ.toHomeomorph]
      exact h q (hq.of_preserves hs
        ((Manifold.OverHalfSpace.diffeomorph 3 N'.carrier ∞).bijective.comp
          (ψ.bijective.comp (Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞).symm.bijective)) ho)
    · intro q hq
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      let S : BordismB.ClosedOrientedManifold 3 :=
        { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
          orientation := Manifold.sphereOrientation 3 }
      have : ConnectedSpace S.carrier :=
        isConnected_iff_connectedSpace.1 (isConnected_sphere (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          norm_num) 0 zero_le_one)
      have h1 : FiniteGauge.partitionFunction G
          (BordismB.ClosedOrientedManifold.empty 3).carrier = 1 := by
        refine mul_left_cancel₀ (partitionFunction_ne_zero (G := G) S) ?_
        rw [← hmul, mul_one]
        exact hhom (Homeomorph.sumEmpty _ _)
      rw [h1, Rat.cast_one]
      exact isScalarValue_of_isEmpty P hP Z hq
    · intro C N hC hN q hq
      obtain ⟨q', hq', hval⟩ := exists_isScalarValue_sum P hP Z hφ C N (hconn _ _) hN
      rw [show ((FiniteGauge.partitionFunction G (C.sum N).carrier : ℚ) : k) =
        (FiniteGauge.partitionFunction G C.carrier : k) *
          (FiniteGauge.partitionFunction G N.carrier : k) from
        (congrArg Rat.cast (hmul C.carrier N.carrier)).trans (Rat.cast_mul _ _)]
      exact (isScalarValue_iff_of_isClosedOrientedManifold P hP Z hq' hq _).1 hval
  let d₁ := Manifold.OverEuclidean.diffeomorph 3 M ∞
  let d₂ := Manifold.OverHalfSpace.diffeomorph 3 (Manifold.OverEuclidean 3 M) ∞
  let N : BordismB.ClosedOrientedManifold 3 :=
    { carrier := Manifold.OverEuclidean 3 M
      orientation := Manifold.OverEuclidean.orientation 3 o }
  refine key N p (hp.of_preserves (f := fun x => d₁.symm (d₂.symm x))
    (d₁.symm.contMDiff.comp d₂.symm.contMDiff) (d₁.symm.bijective.comp d₂.symm.bijective)
    fun x => ?_)
  exact Manifold.Orientation.PreservesAt.comp (g := d₁.symm) (f := d₂.symm)
    (Manifold.ModelChange.preserves_equiv_symm _ _ _ _)
    (Manifold.ModelChange.preserves_equiv_symm _ _ _ x)
    (d₁.symm.mdifferentiable (by simp) _) (d₂.symm.mdifferentiable (by simp) _)

end FusionFieldTheory
