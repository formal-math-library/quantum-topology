import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismLurie.FixedPointsPullback
import Canon.CobordismLurie.LiftedStructureGroup
import Canon.CobordismLurie.LiftedTangential.Sanity
import Canon.Lemmas.CobordismLurie.AnyUniverse.EquivariantMaps
import Canon.Lemmas.CobordismLurie.LiftedStructureGroup.Values
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.TranslationFixedPoint

/-!
# Tests for the map to homotopy fixed points on fibrewise bounded bordisms in any universe

* The action through `χ` is the rotation by `χ g`: it is all of the rotation for the identity of
  `O(n)` and trivial for the trivial homomorphism; the translate of a theory takes at the point
  its value at the inversely rotated point, and `-1` moves the identity theory.
* Restriction to the bounded bordisms carries the action and the map to those of bounded
  bordisms.
* An equivariant map from the universal space exists and any two give homotopic composites, as
  `P` is weakly contractible.
* For the one-point target, which has duals, the map is a weak equivalence.
* The map is natural in the completion. The value of an image at the point is the value at the
  point with the frame under the base point of the equivariant map; for the trivial group over
  the point the underlying theory of an image is the theory itself.
* The family is equivariant through `χ`, with the opposite frame where `χ g` is `-1`; for
  `G = O(n)` and the frames of a bundle it is restriction along all the frames.
* In dimension one an element of `G` over the reflection sends a framed theory in a commutative
  monoid to one whose value is the dual (Example 2.4.12). With such an element the values of a
  family in a group are self-dual (Example 2.4.28), as they are for the Möbius bundle.
* For the integers acting on the line over the circle, two equivariant maps from the universal
  space give different composites.
-/

namespace CobordismLurie.LiftedStructureGroupSanity

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord LiftedTangentialSanity

variable {n : ℕ}

section Action

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
  {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Through the identity of `O(n)` the action is the rotation. -/
theorem liftedFibCompHom_id :
    liftedFibCompHom C (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) =
      liftedFibFramedAction n C :=
  rfl

/-- Through the trivial homomorphism the action is trivial. -/
theorem liftedFibCompHom_one (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.obj c) :
    (letI := liftedFibCompHom C (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ);
      smulApp _ _ g Z) = Z :=
  oneApp_smulApp (liftSSet.{w}
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))) _ Z

/-- The translate by `g` takes at the framed point the value of the theory at the point with its
framing rotated by the inverse of `χ g`. -/
theorem liftedEvalFibPoint_compHom (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (g : G)
    (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.obj Δ) :
    letI := liftedFibCompHom C χ
    (liftedEvalFibPoint _ C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) _
          (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrFibGamma n n)) C
        (ULift.up (FibStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (χ g)⁻¹)
          (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
            (HigherBord.PBordFrGamma.point n))))).app Δ Z :=
  liftedEvalFibPoint_smul C (χ g) Δ Z

/-- Through the identity of `O(n)` the element `-1` moves the identity theory. -/
theorem liftedFibCompHom_neg_ne (hn : 1 ≤ n) :
    (letI := liftedFibCompHom (liftGamma.{w} (PBordFrFibGamma n n))
        (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ));
      smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ)))
        (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n))
          (liftGamma.{w} (PBordFrFibGamma n n))).core
        (ULift.up (ContinuousMap.const _ (-1)) :
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin n) ℝ))).obj (op ⦋0⦌))
        (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠ symmMonoidalFun.ofNatTrans (𝟙 _) := fun h =>
  liftedEvalFibPoint_smul_id_ne (neg_one_ne_one_orthogonalGroup hn)
    (congrArg ((liftedEvalFibPoint _ _).app (op ⦋0⦌))
      (by rw [liftedFibCompHom_id] at h; exact h))

/-- Restriction to the bounded bordisms carries the action through `χ` to that on theories of
bounded bordisms. -/
theorem precomp_toFib_smulApp (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.obj c) :
    ((funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib n n)) C).app
        (op (zeroIndex n))).app c
        (letI := liftedFibCompHom C χ;
          smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
            (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core g Z) =
      (letI := liftedCompHom C χ;
        smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core g
          (((funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib n n)) C).app
            (op (zeroIndex n))).app c Z)) :=
  rfl

end Action

/-- An equivariant map from the universal space of the lifted singular group of `G` to the lifted
singular complex of `P`. -/
abbrev EquivMap (G P : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] : Type w :=
  (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌

section Map

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {P : Type} [TopologicalSpace P] [MulAction G P]
  [ContinuousSMul G P] {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
  {B B' C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- Restriction of theories to the lifted bounded framed bordisms. -/
noncomputable abbrev restrictFr (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core ⟶
      (symmMonoidalFun (liftGamma.{w} (HigherBord.PBordFrGamma n n)) C).core :=
  (funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib n n)) C).app (op (zeroIndex n))

/-- Restriction of theories along `k` to the lifted bounded `(X, E)`-bordisms. -/
noncomputable abbrev restrictStr
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun B C).core ⟶
      (symmMonoidalFun
        (liftGamma.{w} (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core :=
  (funPrecomp (liftIncl (CobordismLurie.PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n) ≫ k)
    C).app (op (zeroIndex n))

/-- The value at the framed point of the underlying theory of the image of a theory `T`. -/
noncomputable abbrev underlyingValue
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : EquivMap.{w} G P) (T : (symmMonoidalFun B C).Obj) : (C.obj (1 : ℕ)).core _⦋0⦌ :=
  letI := liftedFibCompHom C χ
  (liftedEvalFibPoint _ C).app (op ⦋0⦌)
    ((homotopyFixedPoints.forget (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      _).app (op ⦋0⦌)
      ((liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u _).app
        (op ⦋0⦌) T))

/-- The image under `u` of the unit vertex of the universal space is the point `p`. -/
abbrev IsBasePoint (u : EquivMap.{w} G P) (p : P) : Prop :=
  u.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp _ _) = ULift.up (ContinuousMap.const _ p)

/-- The lifted point with the structure of the frame `b`. -/
noncomputable abbrev pointWith (b : OrthonormalFrameB n E) :
    ((liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj (1 : ℕ)).Obj :=
  ULift.up (objMap ((CobordismLurie.PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n).app
    (1 : ℕ)) (HigherBord.PBordStrGamma.point b.proj b.basis))

/-- Restricted to the bounded bordisms, the image of a theory on a completion is the image of its
restriction to the bounded bordisms. -/
theorem precomp_toFib_app_val_app
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (c d : SimplexCategoryᵒᵖ) (b : c ⟶ d)
    (T : (symmMonoidalFun B C).core.obj c) (e) :
    (restrictFr C).app d
        (letI := liftedFibCompHom C χ
        ((liftedTheoriesToFixedPointsAlong E k hk C χ hφ).app c T).1.app d b e) =
      (letI := liftedCompHom C χ
      ((liftedTheoriesToFixedPoints E C χ hφ).app c ((restrictStr k C).app c T)).1.app d b e) :=
  rfl

/-- Restricting a theory along `g` and then taking the map along `k` is the map along `k ≫ g`. -/
theorem funPrecomp_comp (g : B ⟶ B')
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hkg : IsCompletionOfGamma (k ≫ g) ∨ ∀ m K, IsWeakEquivalence (((k ≫ g).app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedFibCompHom C χ
    (funPrecomp g C).app (op (zeroIndex n)) ≫ liftedTheoriesToFixedPointsAlong E k hk C χ hφ =
      liftedTheoriesToFixedPointsAlong E (k ≫ g) hkg C χ hφ :=
  rfl

/-- The choice of the bordism category is harmless: a map over the bordisms between two
completions is a levelwise weak equivalence and respects the map, and a presentation before
completion, followed by a completion, gives the map on a completion. -/
theorem liftedTheoriesToFixedPointsAlong_completion
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B) (g : B ⟶ B')
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedFibCompHom C χ
    (∀ (hk : IsCompletionOfGamma k) (hkg : IsCompletionOfGamma (k ≫ g)),
      (∀ m K, IsWeakEquivalence ((g.app m).app K)) ∧
        (funPrecomp g C).app (op (zeroIndex n)) ≫
            liftedTheoriesToFixedPointsAlong E k (Or.inl hk) C χ hφ =
          liftedTheoriesToFixedPointsAlong E (k ≫ g) (Or.inl hkg) C χ hφ) ∧
      ∀ (hk : ∀ m K, IsWeakEquivalence ((k.app m).app K)), IsCompletionOfGamma g →
        ∃ hkg : IsCompletionOfGamma (k ≫ g),
          (funPrecomp g C).app (op (zeroIndex n)) ≫
              liftedTheoriesToFixedPointsAlong E k (Or.inr hk) C χ hφ =
            liftedTheoriesToFixedPointsAlong E (k ≫ g) (Or.inl hkg) C χ hφ :=
  ⟨fun hk hkg => ⟨CompletionSanity.isWeakEquivalence_between hk hkg g rfl,
      funPrecomp_comp g k (Or.inl hk) (Or.inl hkg) hφ⟩,
    fun hk hg => ⟨CompletionSanity.of_levelwise_comp k hk hg,
      funPrecomp_comp g k (Or.inr hk) _ hφ⟩⟩

/-- In every simplicial degree the family of a functor takes at a point `p` of `P` a framed theory
whose value at the framed point is the value of the functor at the point with the frame `φ p`. -/
theorem evalPoint_app
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (p : P) (q : SimplexCategoryᵒᵖ) (T : (symmMonoidalFun B C).core.obj q) :
    (liftedEvalFibPoint _ C).app q
        (((liftedTheoriesToFixedPointsAlong E k hk C χ hφ).app q T).1.app q (𝟙 q)
          (ULift.up (ContinuousMap.const _ p))) =
      (symmMonoidalFun.evalObj C (objMap (k.app (1 : ℕ)) (pointWith (φ p)))).app q T :=
  liftedEvalFibPoint_evalFramesAlong k hk C (φ p) q T

/-- The family is equivariant: at `g • p` it takes the value of the functor at the point whose
frame is that over `p` moved by `χ g`. -/
theorem evalPoint_app_smul
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (g : G) (p : P) (q : SimplexCategoryᵒᵖ) (T : (symmMonoidalFun B C).core.obj q) :
    (liftedEvalFibPoint _ C).app q
        (((liftedTheoriesToFixedPointsAlong E k hk C χ hφ).app q T).1.app q (𝟙 q)
          (ULift.up (ContinuousMap.const _ (g • p)))) =
      (symmMonoidalFun.evalObj C
        (objMap (k.app (1 : ℕ)) (pointWith (χ g • φ p : OrthonormalFrameB n E)))).app q T := by
  rw [evalPoint_app k hk hφ (g • p) q T, hφ.2.2.2.2]
  rfl

/-- Where `χ g` is `-1`, as for the reflection of the line in `O(1)`, the value at `g • p` is the
value at the point with the opposite frame, each vector of the frame over `p` negated. -/
theorem evalPoint_app_neg
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (g : G) (hg : ((χ g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = -1)
    (p : P) (q : SimplexCategoryᵒᵖ) (T : (symmMonoidalFun B C).core.obj q) :
    (∀ i, (χ g • (φ p : OrthonormalFrameB n E)).basis i =
        -(φ p : OrthonormalFrameB n E).basis i) ∧
      (liftedEvalFibPoint _ C).app q
          (((liftedTheoriesToFixedPointsAlong E k hk C χ hφ).app q T).1.app q (𝟙 q)
            (ULift.up (ContinuousMap.const _ (g • p)))) =
        (symmMonoidalFun.evalObj C
          (objMap (k.app (1 : ℕ)) (pointWith (χ g • φ p : OrthonormalFrameB n E)))).app q T := by
  refine ⟨fun i => ?_, evalPoint_app_smul k hk hφ g p q T⟩
  refine (rotateBasis_apply (χ g) (φ p : OrthonormalFrameB n E).basis i).trans ?_
  rw [hg]
  simp [Matrix.one_apply]

/-- For `G = O(n)`, with the frames of a bundle as classifying pair, nothing is pulled back: the
family of a functor is its restriction along all the frames. -/
theorem app_orthogonalGroup
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction
      ((ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) :
        Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.orthonormalFrameBundle n E).proj id)
    (c d : SimplexCategoryᵒᵖ) (b : c ⟶ d) (T : (symmMonoidalFun B C).core.obj c) (e) :
    ((liftedTheoriesToFixedPointsAlong E k hk C
        (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) hφ).app c T).1.app d b e =
      ((liftedEvalFramesAlong n E k hk C).app c T).1.app d b e :=
  rfl

/-- The value at the point of the underlying theory of an image is the value of the theory at the
point with the structure of the frame under the base point `p` of the equivariant map. -/
theorem evalPoint_forget
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : EquivMap.{w} G P) (p : P) (hp : IsBasePoint u p) (T : (symmMonoidalFun B C).Obj) :
    underlyingValue k hk hφ u T =
      (symmMonoidalFun.evalObj C (objMap (k.app (1 : ℕ)) (pointWith (φ p)))).app (op ⦋0⦌) T := by
  let _ := liftedFibCompHom C χ
  have h1 : (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u =
      (ULift.up (ContinuousMap.const _ p) :
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P)).obj (op ⦋0⦌)) :=
    (homotopyFixedPoints.forget_app_apply _ _ _ u).trans hp
  refine (congrArg ((liftedEvalFibPoint _ C).app (op ⦋0⦌))
    ((homotopyFixedPoints.forget_precomp_app_zero u _).trans (congrArg (fun b => _) h1))).trans ?_
  exact liftedEvalFibPoint_evalFramesAlong k hk C (φ p) (op ⦋0⦌) T

/-- Any two equivariant maps give homotopic maps. -/
theorem nonempty_homotopy
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u u' : EquivMap.{w} G P) :
    letI := liftedFibCompHom C χ
    Nonempty (SSet.Homotopy
      (liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u _)
      (liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u' _)) := by
  let _ := liftedFibCompHom C χ
  exact nonempty_homotopy_comp_precomp_liftSSet hφ.2.1.1 hφ.2.1.2 _ _ u u'

/-- For a classifying pair an equivariant map exists, and every other one gives a map homotopic to
its map. -/
theorem exists_map
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedFibCompHom C χ
    ∃ u : EquivMap.{w} G P,
      ∀ u', Nonempty (SSet.Homotopy
        (liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u _)
        (liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u' _)) := by
  let _ := liftedFibCompHom C χ
  obtain ⟨u⟩ := nonempty_homotopyFixedPoints_liftSSet.{w} (G := G) hφ.2.1.1 hφ.2.1.2
  exact ⟨u, fun u' => nonempty_homotopy k hk hφ u u'⟩

/-- Precomposition with any equivariant map is a weak equivalence, whatever the space with an
action of the group: the lifted total space of a classifying pair serves as universal space. -/
theorem isWeakEquivalence_precomp
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Y : SSet.{w}) [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) Y]
    (u : EquivMap.{w} G P) :
    IsWeakEquivalence (homotopyFixedPoints.precomp (Y := Y) u) :=
  AnyUniverseSanity.isWeakEquivalence_precomp hφ Y u

/-- For the one-point target, a symmetric monoidal `(∞, n)`-category with duals, the map is a weak
equivalence. -/
theorem isWeakEquivalence_map_point
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : EquivMap.{w} G P) :
    letI := liftedFibCompHom (AnyUniverseSanity.pointTarget.{w} n) χ
    IsWeakEquivalence (liftedTheoriesToFixedPointsAlong E k hk
      (AnyUniverseSanity.pointTarget.{w} n) χ hφ ≫ pullbackToUniversalSpace u _) := by
  let _ := liftedFibCompHom (AnyUniverseSanity.pointTarget.{w} n) χ
  have : IsIso (liftedTheoriesToFixedPointsAlong E k hk
      (AnyUniverseSanity.pointTarget.{w} n) χ hφ ≫ pullbackToUniversalSpace u _) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (AnyUniverseSanity.subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (AnyUniverseSanity.pointTheory _),
        Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun _ =>
          ConcreteCategory.hom_ext _ _ fun _ =>
            (AnyUniverseSanity.subsingleton_core_pointTarget _ c).elim _ _))⟩⟩
  exact isWeakEquivalence_of_isIso _

end Map

/-- The value of a framed theory at the point can be read on the bounded bordisms. -/
theorem liftedEvalPoint_restrictFr (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (T : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).Obj) :
    (liftedEvalPoint n C).app (op ⦋0⦌) ((restrictFr C).app (op ⦋0⦌) T) =
      (liftedEvalFibPoint n C).app (op ⦋0⦌) T :=
  congrArg (fun f => f.app (op ⦋0⦌) T)
    (evalObj_comp_funPrecomp (liftIncl (CobordismLurie.PBordFrGamma.toFib n n)) C _)

/-- Restricted to the bounded bordisms, the translate by `g` is the translate by the matrix
`χ g`. -/
theorem restrictFr_smulApp (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (g : G) {a : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : χ g = a) (T : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).Obj) :
    letI := liftedFibCompHom C χ
    (restrictFr C).app (op ⦋0⦌)
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) _
          (ULift.up (ContinuousMap.const _ g)) T) =
      smulApp (liftSSet.{w}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))) _
        (ULift.up (ContinuousMap.const _ a)) ((restrictFr C).app (op ⦋0⦌) T) := by
  subst hg
  rfl

/-- Example 2.4.12 of the source, in a commutative monoid: an element of `G` over the reflection of
the line sends a framed theory to one whose value at the point is the inverse of the value of the
theory, its dual. -/
theorem liftedEvalFibPoint_add_compHom_neg {M : Type} [AddCommMonoid M] {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ) (g : G) (hg : χ g = -1)
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordFrFibGamma 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    letI := liftedFibCompHom ((gammaConst 1).obj (AddCommMonCat.of M)) χ
    gammaConst.toElement ((liftedEvalFibPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) Z) +
      gammaConst.toElement ((liftedEvalFibPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) (smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop G)) _
          (ULift.up (ContinuousMap.const _ g)) Z)) = 0 := by
  have h1 := liftedEvalPoint_restrictFr ((gammaConst 1).obj (AddCommMonCat.of M)) Z
  have h2 := (liftedEvalPoint_restrictFr ((gammaConst 1).obj (AddCommMonCat.of M)) _).symm.trans
    (congrArg ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌))
      (restrictFr_smulApp ((gammaConst 1).obj (AddCommMonCat.of M)) χ g hg Z))
  have h3 := AnyUniverseSanity.liftedEvalPoint_add_smul_neg
    ((restrictFr ((gammaConst 1).obj (AddCommMonCat.of M))).app (op ⦋0⦌) Z)
  exact (congrArg₂ (fun x y => gammaConst.toElement x + gammaConst.toElement y) h1.symm
    h2).trans h3

/-- Example 2.4.28 of the source, in a group: in dimension one, where some element of `G` goes to
the reflection of the line, the family of a functor takes at every point of `P` a framed theory
whose value at the point is its own inverse, a self-dual object. -/
theorem evalPoint_app_selfDual {X : Type} [TopologicalSpace X]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E] {A : Type} [AddCommGroup A]
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {χ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} {P : Type} [TopologicalSpace P] [MulAction G P]
    [ContinuousSMul G P] {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle 1 E).TotalSpace}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (k : liftGamma.{0} (PBordStrFibGamma (EuclideanSpace ℝ (Fin 1)) E 1 1) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin 1) ℝ) pr φ)
    (g : G) (hg : χ g = -1) (p : P)
    (T : (symmMonoidalFun B ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) :
    letI := liftedFibCompHom ((gammaConst 1).obj (AddCommMonCat.of A)) χ
    let a := gammaConst.toElement ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app
      (op ⦋0⦌) ((restrictFr ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
        (((liftedTheoriesToFixedPointsAlong E k hk ((gammaConst 1).obj (AddCommMonCat.of A)) χ
          hφ).app (op ⦋0⦌) T).1.app (op ⦋0⦌) (𝟙 _) (ULift.up (ContinuousMap.const _ p)))))
    a = -a :=
  AnyUniverseSanity.evalPoint_liftedTheoriesToFixedPoints_selfDual hφ g hg p
    ((restrictStr k ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌) T)

/-- For the translations of the line by the multiples of `2π` the Möbius bundle over the circle
gives a classifying pair that reaches the reflection, so there the family of every functor to a
group takes self-dual values (Example 2.4.28). -/
theorem exists_selfDual_mobius {A : Type} [AddCommGroup A]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (k : liftGamma.{0} (PBordStrFibGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K)) :
    ∃ (χ : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) →ₜ*
        Matrix.orthogonalGroup (Fin 1) ℝ)
      (_ : ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))) ℝ)
      (φ : ℝ → (Bundle.orthonormalFrameBundle 1 MobiusLine).TotalSpace)
      (hφ : IsClassifyingReduction
        (χ : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) →*
          Matrix.orthogonalGroup (Fin 1) ℝ) Circle.exp φ),
      (∃ g, χ g = -1) ∧
        ∀ (t : ℝ) (T : (symmMonoidalFun B ((gammaConst 1).obj (AddCommMonCat.of A))).Obj),
          letI := liftedFibCompHom ((gammaConst 1).obj (AddCommMonCat.of A)) χ
          let a := gammaConst.toElement
            ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
              ((restrictFr ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
                (((liftedTheoriesToFixedPointsAlong MobiusLine k hk
                  ((gammaConst 1).obj (AddCommMonCat.of A)) χ hφ).app (op ⦋0⦌) T).1.app (op ⦋0⦌)
                    (𝟙 _) (ULift.up (ContinuousMap.const _ t)))))
          a = -a := by
  obtain ⟨χ, hc, φ, hφ, ⟨g, hg⟩, -⟩ := AnyUniverseSanity.exists_selfDual_mobius A
  exact ⟨χ, hc, φ, hφ, ⟨g, hg⟩, fun t T => evalPoint_app_selfDual k hk hφ g hg t T⟩

/-- At the standard frame the pairing keeps every lifted fibrewise bounded framed bordism. -/
theorem liftedFibFrame_standardFrame (n : ℕ) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) (x : (((liftGamma.{w} (PBordFrFibGamma n n)).obj m).obj K).obj c) :
    (liftedFibFrame.{w} n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) m K).app c
        (x, ULift.up (ContinuousMap.const _ (standardFrame n))) = x :=
  congrArg ULift.up ((FibStrTuple.postcomp_congr frameTotal_standardFrame
    (isFibrewiseIso_frameTotal (ContinuousMap.const _ (standardFrame n))) isFibrewiseIso_snd
    (ULift.down x)).trans (FibStrTuple.postcomp_snd _))

/-- For the trivial group over the point the underlying theory of the image of a theory is the
theory, restricted along `k`. -/
theorem forget_standardFrame (n : ℕ) {B C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1}))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1}))) _⦋0⦌)
    (T : (symmMonoidalFun B C).Obj) :
    letI := liftedFibCompHom C (1 : PUnit.{1} →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (homotopyFixedPoints.forget
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1})) _).app (op ⦋0⦌)
        ((liftedTheoriesToFixedPointsAlong (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))
          k hk C (1 : PUnit.{1} →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
          (isClassifyingReduction_standardFrame n) ≫ pullbackToUniversalSpace u _).app (op ⦋0⦌) T) =
      ((funPrecomp k C).app (op (zeroIndex n))).app (op ⦋0⦌) T := by
  let _ := liftedFibCompHom C (1 : PUnit.{1} →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  have h1 : (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u =
      (ULift.up (ContinuousMap.const _ PUnit.unit) :
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1})).obj (op ⦋0⦌)) :=
    congrArg ULift.up (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  refine ((homotopyFixedPoints.forget_precomp_app_zero u _).trans
    (congrArg (fun b => _) h1)).trans ?_
  change (symmMonoidalFun.pair
      (liftedFibFrame n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))))
      (liftedFibFrame_map n _) (liftedFibFrame_app n _) C).app (op ⦋0⦌)
    ((symmMonoidalFun _ C).core.map (𝟙 (op ⦋0⦌))
      (((funPrecomp k C).app (op (zeroIndex n))).app (op ⦋0⦌) T), _) = _
  erw [Functor.map_id_apply]
  exact symmMonoidalFun.pair_app_of_id
    (liftedFibFrame n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))))
    (liftedFibFrame_map n _) (liftedFibFrame_app n _) C
    (ULift.up (ContinuousMap.const _ (standardFrame n)))
    (fun m K c x => liftedFibFrame_standardFrame n m K c x) _ _

/-- For the trivial group over the point the family of a functor takes at the point the functor,
restricted along `k`. -/
theorem app_standardFrame (n : ℕ) {B C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (q : SimplexCategoryᵒᵖ) (T : (symmMonoidalFun B C).core.obj q) :
    ((liftedTheoriesToFixedPointsAlong (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))
        k hk C (1 : PUnit.{1} →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (isClassifyingReduction_standardFrame n)).app q T).1.app q (𝟙 q)
        (ULift.up (ContinuousMap.const _ PUnit.unit)) =
      ((funPrecomp k C).app (op (zeroIndex n))).app q T := by
  change (symmMonoidalFun.pair
      (liftedFibFrame n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))))
      (liftedFibFrame_map n _) (liftedFibFrame_app n _) C).app q
    ((symmMonoidalFun _ C).core.map (𝟙 q)
      (((funPrecomp k C).app (op (zeroIndex n))).app q T), _) = _
  erw [Functor.map_id_apply]
  exact symmMonoidalFun.pair_app_of_id
    (liftedFibFrame n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))))
    (liftedFibFrame_map n _) (liftedFibFrame_app n _) C
    (ULift.up (ContinuousMap.const _ (standardFrame n)))
    (fun m K c x => liftedFibFrame_standardFrame n m K c x) _ _

open ClassifyingReductionSanity

/-- The integers as translations of the line. -/
abbrev Translations : Type :=
  Multiplicative (AddSubgroup.zmultiples (1 : ℝ))

/-- The trivial plane bundle over the circle. -/
abbrev CircleBundle : UnitAddCircle → Type :=
  Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))

/-- The lifted fibrewise bounded bordisms over the circle with the trivial plane bundle. -/
noncomputable abbrev circleBord : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2 :=
  liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin 2)) CircleBundle 2 2)

/-- For the integers acting on the line, over the circle with the rotation, the map depends on
the equivariant map from the universal space. -/
theorem exists_ne_circle :
    ∃ (χ : Translations →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) (_ : ContinuousSMul Translations ℝ)
      (φ : ℝ → (Bundle.orthonormalFrameBundle 2 CircleBundle).TotalSpace)
      (hφ : IsClassifyingReduction (χ : Translations →* Matrix.orthogonalGroup (Fin 2) ℝ)
        ((↑) : ℝ → UnitAddCircle) φ)
      (u u' : EquivMap.{w} Translations ℝ),
      letI := liftedFibCompHom circleBord.{w} χ
      liftedTheoriesToFixedPointsAlong CircleBundle (𝟙 _)
          (Or.inr fun _ _ => isWeakEquivalence_id _)
          circleBord.{w} χ hφ ≫ pullbackToUniversalSpace u _ ≠
        liftedTheoriesToFixedPointsAlong CircleBundle (𝟙 _)
          (Or.inr fun _ _ => isWeakEquivalence_id _)
          circleBord.{w} χ hφ ≫ pullbackToUniversalSpace u' _ := by
  have hc : ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ :=
    ⟨((continuous_subtype_val.comp (continuous_toAdd.comp continuous_fst)).add continuous_snd)⟩
  let χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨rotationInt, continuous_rotation.comp
      (continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd))⟩
  let τ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) → ℝ := fun g =>
    ((Multiplicative.toAdd g : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)
  have hτ : ∀ (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (t : ℝ), g • t = τ g + t :=
    fun _ _ => rfl
  let at' (v : ℝ) := AnyUniverseSanity.exists_lift_fixedPoint.{w} _ _
    (extSing.translationFixedPoint τ hτ v)
  obtain ⟨u, hu⟩ := at' 0
  obtain ⟨u', hu'⟩ := at' 1
  have key : ∀ (v : ℝ) (u₀ : (homotopyFixedPoints
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop ℝ))) _⦋0⦌),
      (∀ (c : SimplexCategoryᵒᵖ) (θ : op ⦋0⦌ ⟶ c) (e : _),
        u₀.1.app c θ (fun i => ULift.up (e i)) =
          ULift.up ((extSing.translationFixedPoint τ hτ v).1.app c θ e)) →
      u₀.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp _ _) = ULift.up (ContinuousMap.const _ v) :=
    fun v u₀ h₀ => (h₀ (op ⦋0⦌) (𝟙 _) (fun _ => oneApp _ _)).trans (congrArg ULift.up
      ((homotopyFixedPoints.forget_app_apply _ _ _ _).symm.trans
        (extSing.forget_translationFixedPoint τ hτ v)))
  refine ⟨χ, hc, _, circle_rotation.1, u, u', fun h => ?_⟩
  let Z : (symmMonoidalFun (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2))
      (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2))).Obj :=
    symmMonoidalFun.ofNatTrans (𝟙 _)
  have e0 := evalPoint_forget (χ := χ) (𝟙 _)
    (Or.inr fun _ _ => isWeakEquivalence_id _) circle_rotation.1 u 0 (key 0 u hu) Z
  let _ := liftedFibCompHom (circleBord.{w}) χ
  have eq := congrArg (fun f : (symmMonoidalFun circleBord.{w} circleBord.{w}).core ⟶
      homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop Translations))
        (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma 2 2)) circleBord.{w}).core =>
    (liftedEvalFibPoint 2 circleBord.{w}).app
      (op ⦋0⦌) ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) (f.app (op ⦋0⦌) Z))) h
  have e2 := congrArg ULift.down
    ((symmMonoidalFun.evalObj_app_ofNatTrans (𝟙 _) _).symm.trans
      (((e0.symm.trans eq).trans (evalPoint_forget (χ := χ) (𝟙 _)
    (Or.inr fun _ _ => isWeakEquivalence_id _) circle_rotation.1 u' 1
        (key 1 u' hu') Z)).trans (symmMonoidalFun.evalObj_app_ofNatTrans (𝟙 _) _)))
  have e3 : PBordStrGamma.point _ _ = PBordStrGamma.point _ _ :=
    Subtype.ext (congrArg Subtype.val e2 :)
  have inj : ∀ p q : OrthonormalFrameB 2 (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))),
      PBordStrGamma.point p.proj p.basis = PBordStrGamma.point q.proj q.basis → p = q := by
    rintro ⟨x, b⟩ ⟨y, b'⟩ hp
    obtain rfl : x = y := FramedPointSanity.strPoint_proj_injective hp
    exact congrArg _ (FramedPointSanity.strPoint_injective x hp)
  let g₁ := Multiplicative.ofAdd
    (⟨1, AddSubgroup.mem_zmultiples 1⟩ : AddSubgroup.zmultiples (1 : ℝ))
  have h1 : (1 : ℝ) = g₁ • (0 : ℝ) := (add_zero 1).symm
  have hg := (map_smul_eq_iff circle_rotation.1 g₁ 0).1 (by rw [← h1]; exact (inj _ _ e3).symm)
  have h2 := congrArg (fun m : Matrix.orthogonalGroup (Fin 2) ℝ =>
    (m : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hg
  have h3 : Real.cos 1 = 1 := by
    simpa [g₁, rotationInt, ClassifyingReductionSanity.rotation] using h2
  exact one_ne_zero ((Real.cos_eq_one_iff_of_lt_of_lt (x := 1) (by linarith [Real.pi_pos])
    (by linarith [Real.two_le_pi])).mp h3)

end CobordismLurie.LiftedStructureGroupSanity
