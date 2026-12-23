import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.ElementsDetect
import Canon.Lemmas.DerivedGeometry.Postnikov.CoskeletonTower
import Canon.Lemmas.FurtherTheory.InfinityCat.FreeFunctors
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.TruncatedValues
import Canon.Lemmas.SSet.CoskeletalClasses

/-!
# Functorial Postnikov towers of animated algebras

An animated algebra is a functor from polynomial algebras to spaces that preserves finite products.
Coskeleta preserve finite products, so they give a Postnikov tower of animated algebras that is
functorial in the algebra.

## Main results

* `DerivedGeometry.exists_postnikovTowers`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
open Opposite SSet InfinityCat CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]
  {C : EnrichedFunctor SSet.{u} InfinityCat.Kan.{u} InfinityCat.Kan.{u}}
  {η : ∀ X : InfinityCat.Kan.{u}, X ⟶ C.obj X}
  (hη : IsNatural (F₀ := EnrichedFunctor.id SSet.{u} InfinityCat.Kan.{u}) (F₁ := C) η)

include hη in
/-- The maps along an edge of spaces commute with a natural map. -/
theorem comp_edgeMap_mapOfEnriched
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) InfinityCat.Kan.{u}) :
    (η (S.obj ⟨⟨0⟩⟩)).hom ≫ infinityCategoryOfSpaces.edgeMap ((mapOfEnriched C).app (op ⦋1⦌) S) =
      infinityCategoryOfSpaces.edgeMap S ≫ (η (S.obj ⟨⟨1⟩⟩)).hom := by
  let x : (sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨1⟩⟩)) _⦋0⦌ :=
    (S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm SSet.edgePath)
  have h := hη (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨1⟩⟩) (op ⦋0⦌) x
  refine congrArg InducedCategory.Hom.hom (?_ : η (S.obj ⟨⟨0⟩⟩) ≫ (homEquiv' _ _).symm
    ((C.map (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌) x) = (homEquiv' _ _).symm x ≫ η (S.obj ⟨⟨1⟩⟩))
  refine (homEquiv' _ _).injective ?_
  rw [homEquiv'_comp, homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (congrArg (sComp · _) (CoherentNerve.constSimplex_zero (η (S.obj ⟨⟨0⟩⟩))).symm).trans
    (h.trans (congrArg (sComp x) (CoherentNerve.constSimplex_zero (η (S.obj ⟨⟨1⟩⟩)))))

include hη in
/-- The maps of spaces of a functor commute with a natural map. -/
theorem comp_spaceMap_mapOfEnriched
    (p : opIndex (PolynomialAlgebraCat k) ⟶ infinityCategoryOfSpaces.{u})
    {R S : PolynomialAlgebraCat k} (f : R ⟶ S) :
    (η (valueKan k p (opVertex S))).hom ≫ spaceMap (p ≫ mapOfEnriched C) f =
      spaceMap p f ≫ (η (valueKan k p (opVertex R))).hom := by
  have key : ∀ {A B A' B' : InfinityCat.Kan.{u}} (hA : A = A') (hB : B' = B) {g : A'.obj ⟶ B'.obj}
      {g' : (C.obj A').obj ⟶ (C.obj B').obj} (h : (η A').hom ≫ g' = g ≫ (η B').hom)
      (h₁ : (C.obj A).obj = (C.obj A').obj) (h₂ : (C.obj B').obj = (C.obj B).obj)
      (h₃ : A.obj = A'.obj) (h₄ : B'.obj = B.obj),
      (η A).hom ≫ eqToHom h₁ ≫ g' ≫ eqToHom h₂ = (eqToHom h₃ ≫ g ≫ eqToHom h₄) ≫ (η B).hom := by
    rintro A B _ _ rfl rfl g g' h _ _ _ _
    simpa using h
  have e (j : Fin 2) (T : PolynomialAlgebraCat k) (h : (opIndex (PolynomialAlgebraCat k)).map
      (SimplexCategory.δ j).op (opEdge f) = opVertex T) :
      infinityCategoryOfSpaces.{u}.map (SimplexCategory.δ j).op (p.app _ (opEdge f)) =
        p.app _ (opVertex T) :=
    (NatTrans.naturality_apply p _ _).symm.trans (congrArg _ h)
  let ev (v : infinityCategoryOfSpaces.{u} _⦋0⦌) : InfinityCat.Kan.{u} :=
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
      from v).obj ⟨⟨0⟩⟩
  exact key (congrArg ev (e 1 S (ComposableArrows.ext₀ rfl))).symm
    (congrArg ev (e 0 R (ComposableArrows.ext₀ rfl)))
      (comp_edgeMap_mapOfEnriched hη (p.app _ (opEdge f))) _ _ _ _

include hη in
/-- Coskeleta preserve finite products up to homotopy. -/
theorem isProductPreservingAlgebra_comp_coskeleton {N : ℕ}
    (hC : ∀ X, SimplicialObject.IsCoskeletal (C.obj X).obj N)
    (hb : ∀ X, ∀ m ≤ N, Function.Bijective ((η X).hom.app (op ⦋m⦌)))
    {p : opIndex (PolynomialAlgebraCat k) ⟶ infinityCategoryOfSpaces.{u}}
    (hp : IsProductPreservingAlgebra k p) :
    IsProductPreservingAlgebra k (p ≫ mapOfEnriched C) := by
  have hC' (R) : SimplicialObject.IsCoskeletal (spaceAt (p ≫ mapOfEnriched C) R) N :=
    hC (valueKan k p (opVertex R))
  refine ⟨isHomotopyEquivalence_of_isCoskeletal (N := N) hp.1
    (u := (η (valueKan k p (opVertex ⟨0⟩))).hom) (v := 𝟙 _) (hb _)
      (fun _ _ => Function.bijective_id) (toUnit_unique _ _), fun R S => ?_⟩
  refine isHomotopyEquivalence_of_isCoskeletal (N := N) (hp.2 R S)
    (u := (η (valueKan k p (opVertex (R.sum S)))).hom)
    (v := (η (valueKan k p (opVertex R))).hom ⊗ₘ (η (valueKan k p (opVertex S))).hom) (hb _)
      (fun m hm => (hb _ m hm).prodMap (hb _ m hm)) ?_
  refine (comp_lift _ _ _).trans (Eq.trans ?_ (lift_map _ _ _ _).symm)
  exact congrArg₂ lift (comp_spaceMap_mapOfEnriched hη p _) (comp_spaceMap_mapOfEnriched hη p _)

open animatedAlgebras

/-- The two ends of a cylinder on an edge. -/
theorem ends_whiskerLeft_yonedaEquiv_symm {X T : SSet.{u}} (e : T _⦋1⦌) :
    ι₀ ≫ X ◁ SSet.yonedaEquiv.symm e = lift (𝟙 X) (SSet.const (T.δ 1 e)) ∧
      ι₁ ≫ X ◁ SSet.yonedaEquiv.symm e = lift (𝟙 X) (SSet.const (T.δ 0 e)) := by
  constructor <;> refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  · rw [Category.assoc, whiskerLeft_snd, ι₀_snd_yonedaEquiv_symm, lift_snd]
  · rw [Category.assoc, whiskerLeft_snd, ι₁_snd_yonedaEquiv_symm, lift_snd]

open FurtherNotions in
open FurtherTheory.AnimatedEquivalence (animatedValue) in
/-- An edge that is the map to the coskeleton at one variable is a truncation. -/
theorem isTruncationEdge_of_isCoskeletal {n : ℕ} {e : (animatedAlgebras k) _⦋1⦌}
    {P Y : InfinityCat.Kan.{u}} {f : P ⟶ Y} (h : (animatedValue k ⟨1⟩).app _ e =
      (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (hY : SimplicialObject.IsCoskeletal Y.obj (n + 1))
    (hf : ∀ m ≤ n + 1, Function.Bijective (f.hom.app (op ⦋m⦌))) : IsTruncationEdge n e := by
  have : KanComplex P.obj := P.property
  have : KanComplex Y.obj := Y.property
  refine ⟨(isTruncated_iff_injective_evaluateClass _).2 fun m hm => ?_, fun i hi =>
    bijective_homotopyGroupMap_of_bijective_sphereClasses i e _ ?_⟩
  · have hv := (vertexOf_value ((animatedAlgebras k).δ 0 e)).trans
      ((NatTrans.naturality_apply (animatedValue k ⟨1⟩) _ e).trans (congrArg _ h))
    obtain hv' : value ((animatedAlgebras k).δ 0 e) ⟨1⟩ = Y := congrArg (fun z => z.obj ⟨⟨0⟩⟩) hv
    rw [hv']
    exact (injective_evaluateClass_iff _).2
      (exists_classOf_eq_const_of_isCoskeletal (N := n + 1) hm)
  · obtain ⟨hP, hY', hQ⟩ := exists_eqToHom_variableStep h
    have hb : Function.Bijective ((homotopyClassesFunctor (sphere.{u} i)).map
        (eqToHom hP ≫ f ≫ eqToHom hY'.symm)) := by
      subst hP hY'
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact bijective_classMap_of_bijective (N := n + 1) hf (sphere.{u} i) (i := i) (by omega)
    rw [← hQ _ (isProductInvariant_homotopyClassesFunctor (sphere.{u} i)).constant] at hb
    exact hb

variable (k) in
/-- **Functorial Postnikov towers.** -/
theorem exists_postnikovTowers : ∃ Ψ : animatedAlgebras k ⊗ towerShape.{u} ⟶ animatedAlgebras k,
    ∀ n : ℕ, ι₀ ≫ (animatedAlgebras k ◁ SSet.yonedaEquiv.symm (towerEdge n)) ≫ Ψ = 𝟙 _ ∧
      ∀ A, IsTruncationEdge n (Ψ.app _ ((animatedAlgebras k).σ 0 A, towerEdge n)) := by
  obtain ⟨Φ, h⟩ := exists_coskeletonTower.{u}
  choose C η hη hΦ hC using h
  let K := opIndex (PolynomialAlgebraCat k)
  let Ψ₀ := postcompTransformation K Φ
  have hΦ₀ (n : ℕ) : lift (𝟙 _) (SSet.const (towerShape.{u}.δ 1 (towerEdge n))) ≫ Φ = 𝟙 _ := by
    rw [← (ends_whiskerLeft_yonedaEquiv_symm _).1, Category.assoc, hΦ]
    exact (ι₀_comp_transformation _ _).trans CoherentNerve.mapOfEnriched_id
  have hΦ₁ (n : ℕ) : lift (𝟙 _) (SSet.const (towerShape.{u}.δ 0 (towerEdge n))) ≫ Φ =
      mapOfEnriched (C n) := by
    rw [← (ends_whiskerLeft_yonedaEquiv_symm _).2, Category.assoc, hΦ]
    exact ι₁_comp_transformation _ _
  have hv (v : ((ihom K).obj infinityCategoryOfSpaces.{u}) _⦋0⦌) (t : towerShape.{u} _⦋0⦌) :
      SSet.homOfVertex (Ψ₀.app _ (v, t)) =
        SSet.homOfVertex v ≫ lift (𝟙 _) (SSet.const t) ≫ Φ := by
    have e := congrArg (fun φ => φ.app _ t) (lift_const_comp_postcompTransformation Φ v)
    have e' : (lift (SSet.const v) (𝟙 towerShape.{u}) ≫ postcompTransformation K Φ).app _ t =
        Ψ₀.app _ (v, t) := congrArg (fun w => Ψ₀.app _ (w, t)) (SSet.const_app_vertex v t)
    rw [← e', e, homOfVertex_curry, lift_whiskerRight_assoc, ← Category.assoc (SSet.homOfVertex v),
      comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  have ht (t : towerShape.{u} _⦋0⦌) : t = towerShape.{u}.δ 1 (towerEdge 0) ∨
      ∃ n, t = towerShape.{u}.δ 0 (towerEdge n) := by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective t
    match x with
    | ⟨.of x⟩ => exact .inr ⟨x.unop, ComposableArrows.ext₀ rfl⟩
    | ⟨.star⟩ => exact .inl (ComposableArrows.ext₀ rfl)
  have hrange : Subcomplex.range ((animatedAlgebras.ι k ▷ towerShape.{u}) ≫ Ψ₀) ≤
      InfinityCat.fullSubcomplex _ {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} := by
    refine range_le_fullSubcomplex _ ?_
    rintro ⟨A, t⟩
    change IsProductPreservingAlgebra k (SSet.homOfVertex (Ψ₀.app _ (A.1, t)))
    have hA : IsProductPreservingAlgebra k (SSet.homOfVertex A.1) :=
      (vertex_mem_fullSubcomplex_iff _).1 A.2
    rw [hv]
    obtain rfl | ⟨n, rfl⟩ := ht t
    · rwa [hΦ₀, Category.comp_id]
    · rw [hΦ₁]
      exact isProductPreservingAlgebra_comp_coskeleton (hη n) (fun X => (hC n X).1)
        (fun X => (hC n X).2) hA
  let Ψ : animatedAlgebras k ⊗ towerShape.{u} ⟶ animatedAlgebras k := Subcomplex.lift _ hrange
  have hΨ : Ψ ≫ animatedAlgebras.ι k = (animatedAlgebras.ι k ▷ _) ≫ Ψ₀ := Subcomplex.lift_ι _ _
  refine ⟨Ψ, fun n => ⟨?_, fun A => ?_⟩⟩
  · have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
    refine (cancel_mono (animatedAlgebras.ι k)).1 ?_
    rw [Category.assoc, Category.assoc, hΨ, ← Category.assoc,
      (ends_whiskerLeft_yonedaEquiv_symm _).1, lift_whiskerRight_assoc]
    refine Eq.trans ?_ ((congrArg (animatedAlgebras.ι k ≫ ·) ((lift_const_postcompTransformation
      (K := K) _ Φ).trans ((congrArg (ihom K).map (hΦ₀ n)).trans ((ihom K).map_id _)))).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  · let X := (FurtherTheory.AnimatedEquivalence.animatedValue k ⟨1⟩).app _ A
    refine isTruncationEdge_of_isCoskeletal (f := η n ((show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u} from X).obj ⟨⟨0⟩⟩)) ?_
        (hC n _).1 (hC n _).2
    have e₁ : Ψ ≫ FurtherTheory.AnimatedEquivalence.animatedValue k ⟨1⟩ =
        (FurtherTheory.AnimatedEquivalence.animatedValue k ⟨1⟩ ▷ _) ≫ Φ := by
      rw [FurtherTheory.AnimatedEquivalence.animatedValue, reassoc_of% hΨ,
        FurtherTheory.postcompTransformation_comp_evalAt, comp_whiskerRight, Category.assoc]
    have e₂ : stdSimplex.objMk₁ 1 = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) := by
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    refine (congrArg (fun φ => φ.app (op ⦋1⦌)
      ((animatedAlgebras k).σ 0 A, towerEdge n)) e₁).trans ?_
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋1⦌) (infinityCategoryOfSpaces.{u}.σ 0 X,
      stdSimplex.objMk₁ 1)) (hΦ n)).trans (transformation_app_edge
        (F₀ := EnrichedFunctor.id SSet.{u} InfinityCat.Kan.{u}) (F₁ := C n) (η n) (hη n) X))
    refine congrArg (Φ.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact NatTrans.naturality_apply (FurtherTheory.AnimatedEquivalence.animatedValue k ⟨1⟩)
        (SimplexCategory.σ (0 : Fin 1)).op A
    · exact (yonedaEquiv_symm_app_id (towerEdge.{u} n)).symm.trans (congrArg _ e₂.symm)

end DerivedGeometry
