import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.SubgroupArrows
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.RingHom.Flat

/-!
# The loops of a classifying stack from those of a larger group

Let `G = Spec H` map to `G' = Spec K` and let `φ : BG ⟶ S` be a left fibration compatible with the
trivial torsors of both groups.  If the loops of `S` at the trivial torsor are `G'`, the
trivialised points of `BG` are corepresented over an algebra `B` with the cosets of points sent to
`B ⟶ K ⟶ R`, this map `B ⟶ K` is flat and `H = k ⊗_B K`, then the loops of `BG` at the trivial
torsor are `G`.

## Main results

* `DerivedGeometry.isPushout_groundTensorInclusion`: base change of a map of algebras.
* `DerivedGeometry.isInitialOver_torsorArrows_of_subgroup`: the theorem.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

section Algebra

variable {A B R : CommAlgCat.{u} k}

/-- The inclusion of an algebra in its tensor product with another. -/
abbrev groundTensorInclusion (R A : CommAlgCat.{u} k) : A ⟶ CommAlgCat.of k (R ⊗[k] A) :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

/-- The map of tensor products with an algebra. -/
abbrev groundTensorMap (R : CommAlgCat.{u} k) (f : A ⟶ B) :
    CommAlgCat.of k (R ⊗[k] A) ⟶ CommAlgCat.of k (R ⊗[k] B) :=
  CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.hom)

/-- Base change of a map of algebras is a pushout. -/
theorem isPushout_groundTensorInclusion (R : CommAlgCat.{u} k) (f : A ⟶ B) :
    IsPushout (groundTensorInclusion R A) f (groundTensorMap R f) (groundTensorInclusion R B) := by
  have comm : groundTensorInclusion R A ≫ groundTensorMap R f = f ≫ groundTensorInclusion R B :=
    CommAlgCat.hom_ext (AlgHom.ext fun a =>
      (Algebra.TensorProduct.map_tmul _ _ _ _).trans rfl)
  refine ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm
    (fun s => CommAlgCat.ofHom (Algebra.TensorProduct.lift
      (s.inl.hom.comp Algebra.TensorProduct.includeLeft) s.inr.hom fun _ _ => Commute.all _ _))
    (fun s => CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r a => ?_))
    (fun s => CommAlgCat.hom_ext (AlgHom.ext fun b => ?_))
    fun s m h₁ h₂ => CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r b => ?_)⟩⟩
  · change Algebra.TensorProduct.lift (s.inl.hom.comp Algebra.TensorProduct.includeLeft) s.inr.hom
      (fun _ _ => Commute.all _ _) (Algebra.TensorProduct.map (AlgHom.id k R) f.hom (r ⊗ₜ[k] a)) = s.inl.hom (r ⊗ₜ[k] a)
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]
    have h : s.inl.hom ((1 : R) ⊗ₜ[k] a) = s.inr.hom (f.hom a) :=
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom s.condition) a
    rw [← h]
    change s.inl.hom (r ⊗ₜ[k] (1 : A)) * _ = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · change Algebra.TensorProduct.lift (s.inl.hom.comp Algebra.TensorProduct.includeLeft) s.inr.hom
      (fun _ _ => Commute.all _ _) ((1 : R) ⊗ₜ[k] b) = s.inr.hom b
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  · change m.hom (r ⊗ₜ[k] b) = Algebra.TensorProduct.lift
      (s.inl.hom.comp Algebra.TensorProduct.includeLeft) s.inr.hom (fun _ _ => Commute.all _ _)
      (r ⊗ₜ[k] b)
    have e₁ : m.hom (Algebra.TensorProduct.map (AlgHom.id k R) f.hom (r ⊗ₜ[k] (1 : A))) =
        s.inl.hom (r ⊗ₜ[k] (1 : A)) :=
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₁) _
    rw [Algebra.TensorProduct.map_tmul, map_one] at e₁
    have e₂ : m.hom ((1 : R) ⊗ₜ[k] b) = s.inr.hom b :=
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₂) _
    rw [Algebra.TensorProduct.lift_tmul]
    change _ = s.inl.hom (r ⊗ₜ[k] (1 : A)) * _
    rw [← e₁, ← e₂, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl

/-- Over a field the inclusion of an algebra in a tensor product is flat. -/
theorem flat_groundTensorInclusion (R A : CommAlgCat.{u} k) :
    (groundTensorInclusion R A).hom.toRingHom.Flat := by
  have h : (algebraMap A (A ⊗[k] R)).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have e := h.comp (RingHom.Flat.of_bijective (f :=
    (Algebra.TensorProduct.comm k A R).toAlgHom.toRingHom)
      (Algebra.TensorProduct.comm k A R).bijective)
  convert e using 1
  exact RingHom.ext fun a => (Algebra.TensorProduct.comm_tmul k a (1 : R)).symm

end Algebra

variable {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K]
  (ι : affineGroupFunctor k H ⟶ affineGroupFunctor k K)

/-- The map of algebras of a point. -/
abbrev pointAlgebraHom {R : CommAlgCat.{u} k} (g : (affineGroupFunctor k K).obj R) :
    CommAlgCat.of k K ⟶ R :=
  CommAlgCat.ofHom (show HopfAlgebra.Points k K R from g).val.ofConv

/-- The map of algebras of a homomorphism of groups of points. -/
abbrev groupHomComap : CommAlgCat.of k K ⟶ CommAlgCat.of k H :=
  pointAlgebraHom (ι.app (CommAlgCat.of k H) (HopfAlgebra.universalPoint k H))

/-- The universal point over a trivial torsor, as a coset with a map from the torsor. -/
abbrev universalCosetArrow (R : TrivialTorsors k H) :
    StructuredArrow R (subgroupTranslation ι).torsorFunctor :=
  StructuredArrow.mk (Y := (⟨CommAlgCat.of k (R.base ⊗[k] K),
      (Translation.universalObj k K ((inducedTorsors ι).obj R)).point⟩ : Coset ι))
    ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeLeft, 1, rfl⟩

/-- Inducing the universal coset gives the universal map. -/
theorem inducedArrows_universalCosetArrow (R : TrivialTorsors k H) :
    (inducedArrows ι R).obj (universalCosetArrow ι R) =
      StructuredArrow.mk (Translation.unitHom ((inducedTorsors ι).obj R)) :=
  congrArg (StructuredArrow.mk (T := Translation.forgetPoint k K)
      (Y := Translation.universalObj k K ((inducedTorsors ι).obj R)))
    (ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (ι.app _).hom))

/-- The point of the image of the universal point of `G`. -/
theorem pointAlgebraHom_universal (R : TrivialTorsors k H) :
    pointAlgebraHom (ι.app _ (Translation.groupPoint (Translation.universalObj k H R))) =
      groupHomComap ι ≫ groundTensorInclusion R.base (CommAlgCat.of k H) := by
  have h := pointsHom_map ι (groundTensorInclusion R.base (CommAlgCat.of k H))
    (HopfAlgebra.universalPoint k H)
  exact (congrArg pointAlgebraHom h).trans rfl

/-- The map from the universal coset to the universal point of `G`. -/
abbrev universalCosetHom (R : TrivialTorsors k H) :
    universalCosetArrow ι R ⟶
      (toCosetArrows ι R).obj (StructuredArrow.mk (Translation.unitHom R)) :=
  StructuredArrow.homMk ⟨groundTensorMap R.base (groupHomComap ι), 1, by
      rw [map_one]
      refine Units.ext (WithConv.ofConv_injective ?_)
      refine Eq.trans ?_ (congrArg CommAlgCat.Hom.hom (pointAlgebraHom_universal ι R)).symm
      refine AlgHom.ext fun a => ?_
      exact Algebra.TensorProduct.map_tmul _ _ _ _⟩
    (ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (AlgHom.ext fun r => (Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg ((r : R.base) ⊗ₜ[k] ·) (map_one _))))
      ((one_mul _).trans (map_one _)))

variable [Algebra ℚ k] {BG S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ BG)
  (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
  (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left)

omit [Algebra ℚ k] in
/-- The algebras under the trivialised points of cosets. -/
theorem cosetPoints_base :
    cosetPoints ι η η' φ hfac ≫ pullback.fst φ.left (sliceEnd (torsorVertex K η')) ≫ φ.left ≫
        S.hom =
      nerveMap (ActedFunctor.QuotientPoint.forget (subgroupTranslation ι)) ≫
        animatedAlgebras.ofAlgebraFunctor k :=
  (cosetPoints_fst_assoc ι η η' φ hfac _).trans ((Category.assoc _ _ _).trans
    ((congrArg (nerveMap (subgroupTranslation ι).torsorFunctor ≫ ·)
      ((congrArg (η.left ≫ ·) (Over.w φ)).trans (Over.w η))).trans rfl))

omit [Algebra ℚ k] in
/-- The algebras under the lifted pairs of cosets. -/
theorem cosetPairs_base (R : TrivialTorsors k H) :
    cosetPairs ι η η' φ hfac R ≫
        pullback.fst (pullback.fst φ.left (sliceEnd (torsorVertex K η')))
          (sliceEnd (torsorImage η R)) ≫
          pullback.fst φ.left (sliceEnd (torsorVertex K η')) ≫ φ.left ≫ S.hom =
      nerveMap (StructuredArrow.proj R (subgroupTranslation ι).torsorFunctor ⋙
          ActedFunctor.QuotientPoint.forget (subgroupTranslation ι)) ≫
        animatedAlgebras.ofAlgebraFunctor k :=
  (cosetPairs_fst_assoc ι η η' φ hfac R _).trans ((congrArg (_ ≫ ·)
    (cosetPoints_base ι η η' φ hfac)).trans rfl)

omit [Algebra ℚ k] in
/-- The algebras under the pairs in `S` of cosets. -/
theorem cosetPairs_trivialisedPairsMap_base (R : TrivialTorsors k H) :
    cosetPairs ι η η' φ hfac R ≫ trivialisedPairsMap φ.left (torsorVertex K η') (torsorImage η R) ≫
        pullback.fst (sliceEnd (torsorVertex K η')) (sliceEnd (φ.left.app _ (torsorImage η R))) ≫
          sliceEnd (torsorVertex K η') ≫ S.hom =
      nerveMap (StructuredArrow.proj R (subgroupTranslation ι).torsorFunctor ⋙
          ActedFunctor.QuotientPoint.forget (subgroupTranslation ι)) ≫
        animatedAlgebras.ofAlgebraFunctor k :=
  ((congrArg (cosetPairs ι η η' φ hfac R ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (trivialisedPairsMap_fst φ.left (torsorVertex K η') (torsorImage η R))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (pullback.condition_assoc S.hom).symm))))).trans (cosetPairs_base ι η η' φ hfac R))

include hfac in
/-- **The loops of `BG` are `G`**, from those of `S` at the trivial torsor of the larger group
and the corepresentation of the trivialised points. -/
theorem isInitialOver_torsorArrows_of_subgroup (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : SSet.leftFibrations S.hom) (hφ : SSet.leftFibrations φ.left)
    (hloop : ∀ R : TrivialTorsors k K, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex K η')) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows η').app _ (universalPair R)))
    {B : CommAlgCat.{u} k} {x : (pullback φ.left (sliceEnd (torsorVertex K η'))) _⦋0⦌}
    (hx : IsStronglyInitial x) (ψ : B ⟶ CommAlgCat.of k K) (hψ : ψ.hom.toRingHom.Flat)
    (hpts : ∀ t : Coset ι, ∃ α : SSet.Edge x
        ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌) (nerveEquiv.symm t)),
      (pullback.fst φ.left (sliceEnd (torsorVertex K η')) ≫ φ.left ≫ S.hom).app _ α.edge =
        (ofAlgebraEdge k (ψ ≫ pointAlgebraHom t.point)).edge)
    (hH : IsPushout ψ (ψ ≫ pointAlgebraHom (1 : (affineGroupFunctor k K).obj (CommAlgCat.of k k)))
      (groupHomComap ι) (CommAlgCat.ofHom (Algebra.ofId k H)))
    (R : TrivialTorsors k H) :
    IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
      ((torsorArrows η).app _ (universalPair R)) := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have := hφ.innerFibration
  have : Quasicategory BG.left := quasicategory_of_innerFibration φ.left
  rw [isInitialOver_torsorArrows_iff]
  refine isStronglyInitial_torsorPairs_of_originPairs ι η η' φ hfac R (universalArrow R) ?_
  let t₀ := universalCosetArrow ι R
  let t₁ := (toCosetArrows ι R).obj (StructuredArrow.mk (Translation.unitHom R))
  let q := (cosetPairs ι η η' φ hfac R).app (op ⦋0⦌) (nerveEquiv.symm t₀)
  have hq : IsStronglyInitial ((trivialisedPairsMap φ.left (torsorVertex K η') (torsorImage η R)).app _ q) := by
    rw [← isInitialOver_pairsToArrows_iff]
    refine (congrArg (IsInitialOver _) ?_).mpr (hloop ((inducedTorsors ι).obj R))
    refine (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm t₀))
      (cosetPairs_pairsToArrows ι η η' φ hfac R)).trans ?_
    refine congrArg ((torsorArrows η').app (op ⦋0⦌)) ?_
    refine ComposableArrows.ext₀ ?_
    exact congrArg (structuredToComma ((inducedTorsors ι).obj R)).obj
      (inducedArrows_universalCosetArrow ι R)
  obtain ⟨α, hα⟩ := hpts t₀.right
  obtain ⟨β, hβ⟩ := hpts ((translationCoset ι).obj Translation.origin)
  have e₀ : pointAlgebraHom ((translationCoset ι).obj (Translation.origin : Translation k H)).point =
      pointAlgebraHom (1 : (affineGroupFunctor k K).obj (CommAlgCat.of k k)) :=
    congrArg pointAlgebraHom (map_one (ι.app _).hom)
  have e₁ : pointAlgebraHom t₀.right.point = groundTensorInclusion R.base (CommAlgCat.of k K) :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  -- the trivialised points over animated algebras
  have hbase : ∀ t : StructuredArrow R (subgroupTranslation ι).torsorFunctor,
      (pullback.fst (pullback.fst φ.left (sliceEnd (torsorVertex K η')))
        (sliceEnd (torsorImage η R)) ≫ pullback.fst φ.left (sliceEnd (torsorVertex K η')) ≫
          φ.left ≫ S.hom).app (op ⦋0⦌)
            ((cosetPairs ι η η' φ hfac R).app (op ⦋0⦌) (nerveEquiv.symm t)) =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm t.right.base) := fun t =>
    (congrArg (fun f : nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶
        animatedAlgebras k => f.app (op ⦋0⦌) (nerveEquiv.symm t))
      (cosetPairs_base ι η η' φ hfac R)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let a : SSet.Edge ((trivialisedPairsMap φ.left (torsorVertex K η') (torsorImage η R)).app _ q)
      ((trivialisedPairsMap φ.left (torsorVertex K η') (torsorImage η R)).app _
        ((cosetPairs ι η η' φ hfac R).app (op ⦋0⦌) (nerveEquiv.symm t₁))) :=
    ((nerve.edgeMk (universalCosetHom ι R)).map (cosetPairs ι η η' φ hfac R)).map _
  have hu : (pullback.fst _ (sliceEnd (originCoset ι η η' φ hfac))).app (op ⦋0⦌)
        ((originPairs ι η η' φ hfac R).app _ (universalArrow R)) =
      (cosetPairs ι η η' φ hfac R).app (op ⦋0⦌) (nerveEquiv.symm t₁) :=
    (congrArg (fun f : nerve (StructuredArrow R (Translation.forgetPoint k H)) ⟶
        trivialisedPairs φ.left (torsorVertex K η') (torsorImage η R) =>
          f.app (op ⦋0⦌) (universalArrow R)) (pullback.lift_fst _ _ _)).trans
      (congrArg ((cosetPairs ι η η' φ hfac R).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  refine isStronglyInitial_forgetTrivialisation hT hφ hS hx hq
    (ψ := ψ ≫ groundTensorInclusion R.base (CommAlgCat.of k K))
    (hH.paste_horiz (isPushout_groundTensorInclusion R.base (groupHomComap ι)))
    ((RingHom.Flat.comp hψ (flat_groundTensorInclusion R.base (CommAlgCat.of k K))))
    (α.ofEq rfl (congrArg ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl) |>.trans
      (congrArg (fun f : nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶ _ =>
        f.app (op ⦋0⦌) (nerveEquiv.symm t₀)) (cosetPairs_fst ι η η' φ hfac R)).symm))
    (hα.trans (congrArg (fun g => (ofAlgebraEdge k (ψ ≫ g)).edge) e₁))
    β (hβ.trans (congrArg (fun g => (ofAlgebraEdge k (ψ ≫ g)).edge) e₀))
    _ ((congrArg _ hu).trans (hbase t₁)) (a.ofEq rfl (congrArg _ hu.symm)) ?_
  refine congrArg ((animatedAlgebras.piZero k).app (op ⦋1⦌)) ?_
  refine (congrArg (fun f : nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶
    animatedAlgebras k => f.app (op ⦋1⦌) (nerve.edgeMk (universalCosetHom ι R)).edge)
      (cosetPairs_trivialisedPairsMap_base ι η η' φ hfac R)).trans ?_
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry
