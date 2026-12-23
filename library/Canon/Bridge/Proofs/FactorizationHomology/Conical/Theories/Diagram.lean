/-
Diagrams of manifolds over a manifold, from cocones of embeddings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarAlgebra
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.StratifiedFactorization.ManifoldDiagram

/-!
# Diagrams over a manifold from cocones of embeddings

A functor to one-member families of singular manifolds with a cocone of embeddings to the family
of a `B`-manifold is a diagram of objects over it, with the restricted structures, whose images
are those of the legs.

## Main results

* `BManifold.exists_overDiagram`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat
open Topology.SnglrFam (SendsPoint HomSimplex IsOverPt)
open ChainFactorization (restrictStructure nerveCylinder IsOver)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- A functor to one-member families with morphisms sending every member somewhere gives simplices
over `⟨1⟩`. -/
theorem isOverPt_base_restrictStructure {D : Type 1} [Category.{0} D] (G : D ⥤ SnglrFam)
    (hone : ∀ U, (G.obj U).card = 1)
    (htot : ∀ {U U' : D} (a : U ⟶ U') i, ∃ l, HomSimplex.index (G.map a) i = some l)
    {X : SnglrInfty} {e : ∀ (U : D) (i : Fin (G.obj U).card), (G.obj U).mem i ⟶ X}
    (he : ∀ {U U' : D} (a : U ⟶ U'), IsOver (G.map a) (e U) (e U')) (g : BStructure B X)
    (hP : ∀ U i, P ((G.obj U).mem i).space.carrier) {d : SimplexCategoryᵒᵖ} (k : (nerve D).obj d) :
    IsOverPt 1 ((restrictStructure G e (fun a i j h => he a i j h) g hP).app d k).base := by
  refine ⟨fun a => hone (k.obj a.down), fun a b d' v i => ?_⟩
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  obtain ⟨l, hl⟩ := htot (k.map (homOfLE hab)) i
  refine Eq.trans hl (congrArg some (Fin.ext ?_))
  exact (show l.val = 0 by have := l.2; have := hone (k.obj b.down); omega).trans
    (show i.val = 0 by
      have h₁ : i.val < (G.obj (k.obj a.down)).card := i.2
      have := hone (k.obj a.down); omega).symm

section Cylinder

variable (N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) {D : Type 1} [Category.{0} D]
  {G : D ⥤ SnglrFam} (leg : G ⟶ (Functor.const D).obj (familyOf N.1))

/-- The legs of the cocone continued by the identity at the manifold. -/
def legExtended : ∀ p : Fin 2 × D, (transformationFunctor leg).obj p ⟶ familyOf N.1 := fun p =>
  match p with
  | (0, U) => leg.app U
  | (1, _) => 𝟙 _

theorem legExtended_comm {p p' : Fin 2 × D} (a : p ⟶ p') :
    (transformationFunctor leg).map a ≫ legExtended N leg p' = legExtended N leg p := by
  obtain ⟨ε, U⟩ := p
  obtain ⟨ε', U'⟩ := p'
  have h : G.map a.2 ≫ leg.app U' = leg.app U := (leg.naturality _).trans (Category.comp_id _)
  fin_cases ε <;> fin_cases ε'
  · exact (congrArg (fun t => t ≫ leg.app U') (Category.id_comp (G.map a.2))).trans h
  · exact (Category.comp_id _).trans (Category.comp_id _)
  · exact absurd (leOfHom a.1 : (1 : Fin 2) ≤ 0) (by decide)
  · exact (Category.comp_id _).trans (Category.id_comp _)

theorem exists_index_legExtended (htot : ∀ U i, ∃ l, HomSimplex.index (leg.app U) i = some l) :
    ∀ (p : Fin 2 × D) i, ∃ l, HomSimplex.index (legExtended N leg p) i = some l := fun p i =>
  match p, i with
  | (0, U), i => htot U i
  | (1, _), i => ⟨i, rfl⟩

/-- A cocone of embeddings of one-member families to the family of a manifold gives a diagram of
objects over it with the restricted structures, by embeddings, with the images of the legs. -/
theorem exists_overDiagram [IsManifoldProperty P] (U₀ : D) (hone : ∀ U, (G.obj U).card = 1)
    (htot : ∀ U i, ∃ l, HomSimplex.index (leg.app U) i = some l) :
    ∃ d : nerve D ⟶ altSliceOver (SSet.yonedaEquiv.symm N),
      d ≫ altSliceOver.forget _ ≫ (underlying (mfldTensor.proj B P)).ι =
        restrictStructure G (fun U => legIncl N (leg.app U) (htot U))
          (fun a i j h => legIncl_comm N ((leg.naturality a).trans (Category.comp_id _)) _ _ i j h)
          (memberStructure N)
          (fun U i => property_of_hom N (legIncl N (leg.app U) (htot U) i)) ∧
      (∀ U, overRange N (d.app _ (nerveEquiv.symm U)) = {p | ∃ r, SendsPoint (leg.app U) r p}) ∧
      IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone N ≫
        (underlying (mfldTensor.proj B P)).ι) := by
  let H := transformationFunctor leg
  let htot' := exists_index_legExtended N leg htot
  have hone' : ∀ p, (H.obj p).card = 1 := by
    rintro ⟨ε, U⟩
    fin_cases ε
    · exact hone U
    · exact SnglrFam.isOverPt_of_mem N.2 |>.card ⟨0⟩
  have htotH : ∀ {p p' : Fin 2 × D} (a : p ⟶ p') i,
      ∃ l, HomSimplex.index (H.map a) i = some l := by
    intro p p' a i
    obtain ⟨l, hl⟩ := htot' p i
    rw [← legExtended_comm N leg a] at hl
    obtain ⟨b, hb, -⟩ := SnglrFam.exists_of_bind_eq (f := H.map a) (g := legExtended N leg p') hl
    exact ⟨b, hb⟩
  have hP (p i) : P ((H.obj p).mem i).space.carrier :=
    property_of_hom N (legIncl N (legExtended N leg p) (htot' p) i)
  let R := restrictStructure H (fun p => legIncl N (legExtended N leg p) (htot' p))
    (fun a i j h => legIncl_comm N (legExtended_comm N leg a) _ _ i j h) (memberStructure N) hP
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (Fin 2 × D)).obj d),
      R.app d x ∈ (underlying (mfldTensor.proj B P)).obj d := fun d x =>
    SnglrFam.mem_of_isOverPt (isOverPt_base_restrictStructure H hone' htotH
      (e := fun p => legIncl N (legExtended N leg p) (htot' p))
      (fun a => legIncl_comm N (legExtended_comm N leg a) _ _) (memberStructure N) hP x)
  let c : nerve D ⊗ Δ[1] ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}) :=
    Subcomplex.lift (nerveCylinder D ≫ R) (by
      rintro d _ ⟨x, rfl⟩
      exact hmem d _)
  have hι₁ : ι₁ ≫ nerveCylinder D ≫ R = SSet.const N.1 := by
    have e : (ι₁ : nerve D ⟶ nerve D ⊗ Δ[1]) ≫ nerveCylinder D =
        nerveMap (((Functor.const D).obj (1 : Fin 2)).prod' (𝟭 D)) := by
      ext d σ
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    rw [← Category.assoc, e, ChainFactorization.restrictStructure_naturality]
    refine (restrictStructure_congr ?_ (fun U => HEq.rfl) _ _ _).trans
      (restrictStructure_const N U₀ (fun i => ⟨i, rfl⟩) fun a => legIncl_comm N
        (Category.comp_id _) _ _)
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun U V a => heq_of_eq (Category.id_comp _)
  have hc : ι₁ ≫ c = SSet.const N := (cancel_mono (underlying (mfldTensor.proj B P)).ι).1
    (hι₁.trans (const_comp N (underlying (mfldTensor.proj B P)).ι).symm)
  let d := altSliceOver.liftCocone c hc
  have hcocone : (d ▷ Δ[1]) ≫ altSliceOver.cocone N ≫ (underlying (mfldTensor.proj B P)).ι =
      nerveCylinder D ≫ R := by
    rw [← Category.assoc, altSliceOver.liftCocone_cocone]
    rfl
  have hs : nerveHomotopy leg ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone N ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam := by
    rw [hcocone]
    rfl
  refine ⟨d, ?_, fun U => ?_, nerveHomotopy leg, hs⟩
  · rw [← Category.assoc d, altSliceOver.liftCocone_forget, Category.assoc,
      show c ≫ (underlying (mfldTensor.proj B P)).ι = nerveCylinder D ≫ R from rfl]
    have e : (ι₀ : nerve D ⟶ nerve D ⊗ Δ[1]) ≫ nerveCylinder D =
        nerveMap (((Functor.const D).obj (0 : Fin 2)).prod' (𝟭 D)) := by
      ext d σ
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    rw [← Category.assoc, e, ChainFactorization.restrictStructure_naturality]
    refine restrictStructure_congr ?_ (fun U => HEq.rfl) _ _ _
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun U V a => heq_of_eq (Category.id_comp _)
  · refine Set.ext fun p => ?_
    exact (SnglrFam.exists_sendsPoint_iff _ p).symm.trans
      (exists_sendsPoint_edge_iff (leg.app U) (base_overEdge_eq hs U)
        (familyOf_target N (d.app _ (nerveEquiv.symm U))) p)

end Cylinder

end BManifold

end
