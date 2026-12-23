import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.CoreFibre
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# Restriction of composite algebras to two ends

Let two morphisms of shapes be monomorphisms with disjoint images.  Then restriction of composite
algebras along both at once is an inner fibration.

## Main results

* `Checks.MoritaMapping.innerFibration_lift_restrAlg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Checks.MoritaMapping

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I J : Fin n → SimplexCategory}

/-- The map of the nerves over two shapes given by a morphism between them. -/
abbrev overMap (f : I ⟶ J) : NDelta.over.{u} I ⟶ NDelta.over.{u} J :=
  (NDelta.overFunctor.{u} n).map f

/-- A monomorphism of shapes gives a monomorphism of the nerves over them. -/
theorem mono_overMap (f : I ⟶ J) (hf : ∀ i, Mono (f i)) : Mono (overMap.{u} f) := by
  have hm : ∀ {X : DeltaN.{u} n} (a b : X ⟶ DeltaN.of.{u} I),
      a ≫ (DeltaN.lift.{u} n).map f = b ≫ (DeltaN.lift.{u} n).map f → a = b := fun a b h =>
    funext fun i => (cancel_mono (f i)).1 (congrFun h i)
  have hF : (Over.map ((DeltaN.lift.{u} n).map f)).Faithful :=
    ⟨fun {X Y a b} h => by
      ext
      exact congrArg (fun t => t.left) h⟩
  refine mono_nerveMap_of_faithful (Over.map ((DeltaN.lift.{u} n).map f)).op fun X Y h => ?_
  obtain ⟨⟨X, ⟨⟨⟩⟩, x⟩⟩ := X
  obtain ⟨⟨Y, ⟨⟨⟩⟩, y⟩⟩ := Y
  have h' := congrArg Opposite.unop h
  obtain rfl : X = Y := congrArg (fun t : Over (DeltaN.of.{u} J) => t.left) h'
  have e : x ≫ (DeltaN.lift.{u} n).map f = y ≫ (DeltaN.lift.{u} n).map f :=
    eq_of_heq (congr_arg_heq (fun t : Over (DeltaN.of.{u} J) => t.hom) h')
  exact congrArg (fun t => op (Over.mk t)) (hm x y e)

/-- Morphisms of shapes with disjoint images in one place give disjoint maps. -/
theorem overMap_app_ne {f g : I ⟶ J} {i : Fin n} (hfg : ∀ x y, f i x ≠ g i y)
    (d : SimplexCategoryᵒᵖ) (x y : (NDelta.over.{u} I).obj d) :
    (overMap.{u} f).app d x ≠ (overMap.{u} g).app d y := by
  intro h
  have h' := congrArg Opposite.unop (Functor.congr_obj h 0)
  obtain ⟨X, hX⟩ : ∃ X, X = x.obj 0 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y.obj 0 := ⟨_, rfl⟩
  change (Over.map ((DeltaN.lift.{u} n).map f)).obj (x.obj 0).unop =
    (Over.map ((DeltaN.lift.{u} n).map g)).obj (y.obj 0).unop at h'
  rw [← hX, ← hY] at h'
  clear hX hY h
  obtain ⟨⟨X, ⟨⟨⟩⟩, x⟩⟩ := X
  obtain ⟨⟨Y, ⟨⟨⟩⟩, y⟩⟩ := Y
  obtain rfl : X = Y := congrArg (fun t : Over (DeltaN.of.{u} J) => t.left) h'
  have e : x ≫ (DeltaN.lift.{u} n).map f = y ≫ (DeltaN.lift.{u} n).map g :=
    eq_of_heq (congr_arg_heq (fun t : Over (DeltaN.of.{u} J) => t.hom) h')
  have e' : x i ≫ f i = y i ≫ g i := congrFun e i
  exact hfg (x i 0) (y i 0) (congrArg (fun t => t.toOrderHom 0) e')

/-- A map over the base that is equivalent to an algebra is one. -/
theorem isDeltaAlg_of_areNaturallyEquivalentOver (hp : IsCoCartesianFibration p) {O : SSet.{u}}
    {π : O ⟶ NDelta.{u} n} {A B : O ⟶ C} (h : AreNaturallyEquivalentOver p A B)
    (hA : IsDeltaAlg π p A) : IsDeltaAlg π p B := by
  refine ⟨?_, fun e he hi => (h.isCoCartesianEdge_app_iff hp e).1 (hA.2 e he hi)⟩
  obtain ⟨-, H, h₀, h₁, hq, -⟩ := h
  rw [← h₁, Category.assoc, hq, hA.1]
  exact ι₁_fst_assoc _ _

variable (h : PredStable p (DeltaAlg.IsComposite p)) {f g : I ⟶ J}

include h in
/-- Restriction keeps composite algebras, for maps as vertices. -/
theorem pre_overMap_mem (f : I ⟶ J) (s : ((ihom (NDelta.over.{u} J)).obj C) _⦋0⦌)
    (hs : DeltaAlg.IsComposite p J ((homVertexEquiv _ C).symm s))
    (_ : (sections p (NDelta.overProj.{u} J)).obj (op ⦋0⦌) s) :
    DeltaAlg.IsComposite p I ((homVertexEquiv _ C).symm
      (((MonoidalClosed.pre (overMap.{u} f)).app C).app _ s)) := by
  rw [InfinityCat.homVertexEquiv_symm_pre_app]
  exact h f _ hs.2.2.1.1 hs

/-- Restriction of composite algebras to two disjoint ends is an inner fibration. -/
theorem innerFibration_lift_restrAlg (hp : InnerFibration p) (hf : ∀ i, Mono (f i))
    (hg : ∀ i, Mono (g i)) {i : Fin n} (hfg : ∀ x y, f i x ≠ g i y) :
    InnerFibration (lift (restrAlg h f) (restrAlg h g)) := by
  have := mono_overMap.{u} f hf
  have := mono_overMap.{u} g hg
  exact FieldTheoryResults.DefectTriple.innerFibration_restrictPair (q := p)
    (v := NDelta.overProj J) (overMap.{u} f) (overMap.{u} g)
    (overMap_app_ne hfg) rfl rfl (pre_overMap_mem h f) (pre_overMap_mem h g)

end Checks.MoritaMapping

end
