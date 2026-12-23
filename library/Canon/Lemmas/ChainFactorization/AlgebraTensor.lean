import Canon.ChainFactorization.HigherCentre.LeftModules
import Canon.Lemmas.ChainFactorization.Powers.Marked
import Canon.Lemmas.ChainFactorization.SmashInert
import Canon.Lemmas.InfinityCat.SpanDiagram.InertEdges

/-!
# The tensor product of algebras

The ∞-category `Alg_O(V)^⊗` of algebras with their pointwise tensor product, as a family over an
∞-operad `K`, has the universal property that maps to it over `K` are the families of maps from `O`
to `V` over the smash product that send inert edges to inert edges (Lurie, *Higher algebra*,
3.2.4.1).  Its coCartesian edges are those whose values at all objects of `O` are coCartesian
(3.2.4.3).

## Main results

* `ChainFactorization.algebraTensor.existsUnique_lift`.
* `ChainFactorization.algebraTensor.isCoCartesianEdge_iff`.
* `ChainFactorization.algebraTensor.isInertEdgeOver_iff`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
  Simplicial SSet InfinityCat FieldTheoryResults.DefectTriple

noncomputable section

namespace ChainFactorization.algebraTensor

variable {K O V : SSet.{u}} (k : K ⟶ NFin.{u}) (p : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-! ### The universal property -/

/-- A constant map sends every edge to a degenerate edge. -/
theorem const_app_edge {K Y : SSet.{u}} (v : K _⦋0⦌) (e : Y _⦋1⦌) :
    (SSet.const v : Y ⟶ K).app _ e = K.σ 0 v :=
  congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op v) (Subsingleton.elim _ _)

/-- The value at `x` of an algebra over the object `a` of `K` lies over `a ∧ x`. -/
theorem evaluation_comp : evaluation k p q ≫ q = smashProj (proj k p q ≫ k) p := by
  have h : uncurry (((algebraTensor k p q).ι ≫ pullback.snd _ _) ≫ smashFamily k p) =
      uncurry (((algebraTensor k p q).ι ≫ pullback.fst _ _) ≫ (ihom O).map q) := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hs : uncurry (smashFamily k p) = (β_ _ _).hom ≫ smashProj k p := uncurry_curry _
  rw [uncurry_natural_left, hs, uncurry_natural_right] at h
  rw [evaluation, Category.assoc, ← h]
  rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc,
    smashProj, smashProj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- An algebra sends inert edges to inert edges. -/
theorem isInertEdgeOver_evaluation (v : (algebraTensor k p q : SSet.{u}) _⦋0⦌) (e : O _⦋1⦌)
    (he : IsInertEdgeOver p e) :
    IsInertEdgeOver q
      ((evaluation k p q).app _ ((algebraTensor k p q : SSet.{u}).σ 0 v, e)) := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 v.2 _ he
  have h' := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((algebraTensor k p q).ι ≫ pullback.fst _ _) v
  rw [← const_app_edge v e]
  exact (congrArg (fun g : O ⟶ V => IsInertEdgeOver q (g.app _ e)) h').mp h

/-- **Maps to `Alg_O(V)^⊗`** over `K` are the families of maps from `O` to `V` over the smash
product that send inert edges to inert edges at every vertex. -/
theorem existsUnique_lift {T : SSet.{u}} (t : T ⟶ K) (F : T ⊗ O ⟶ V)
    (hF : F ≫ q = smashProj (t ≫ k) p)
    (hF' : ∀ (v : T _⦋0⦌) (e : O _⦋1⦌), IsInertEdgeOver p e →
      IsInertEdgeOver q (F.app _ (T.σ 0 v, e))) :
    ∃! f : T ⟶ (algebraTensor k p q : SSet.{u}),
      f ≫ proj k p q = t ∧ f ▷ O ≫ evaluation k p q = F := by
  have h : curry ((β_ _ _).hom ≫ F) ≫ (ihom O).map q = t ≫ smashFamily k p := by
    rw [smashFamily, ← curry_natural_right, ← curry_natural_left, Category.assoc, hF,
      BraidedCategory.braiding_naturality_right_assoc]
    rw [smashProj, smashProj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  let g : T ⟶ pullback ((ihom O).map q) (smashFamily k p) := pullback.lift _ t h
  have hg₁ : g ≫ pullback.fst _ _ = curry ((β_ _ _).hom ≫ F) := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd _ _ = t := pullback.lift_snd _ _ _
  have hg : Subcomplex.range g ≤ algebraTensor k p q := range_le_fullSubcomplex _ fun v e he => by
    have h' := homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ pullback.fst _ _) v
    have h'' := hF' v e he
    rw [← const_app_edge v e] at h''
    refine (congrArg (fun g : O ⟶ V => IsInertEdgeOver q (g.app _ e)) h').mpr ?_
    rw [hg₁, uncurry_curry]
    exact h''
  have he (f : T ⟶ (algebraTensor k p q : SSet.{u})) : f ▷ O ≫ evaluation k p q =
      (β_ _ _).hom ≫ uncurry ((f ≫ (algebraTensor k p q).ι) ≫ pullback.fst _ _) := by
    rw [evaluation, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
      Category.assoc]
  refine ⟨Subcomplex.lift g hg, ⟨hg₂, ?_⟩, fun f ⟨hf₁, hf₂⟩ => ?_⟩
  · rw [he, Subcomplex.lift_ι, hg₁, uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [← cancel_mono (algebraTensor k p q).ι, Subcomplex.lift_ι]
    refine pullback.hom_ext ?_ ((Category.assoc _ _ _).trans (hf₁.trans hg₂.symm))
    rw [hg₁, ← hf₂, he, SymmetricCategory.symmetry_assoc, curry_uncurry]

/-! ### CoCartesian edges -/

/-- The algebras are the maps over the smash product that send inert edges to coCartesian edges. -/
theorem eq_markedPowers : algebraTensor k p q =
    markedPowers q ((β_ O K).hom ≫ smashProj k p) {e | IsInertEdgeOver p e} := by
  let β : O ⊗ K ⟶ NFin.{u} := (β_ O K).hom ≫ smashProj k p
  have key (v : (powers q β) _⦋0⦌) (e : O _⦋1⦌) : (powers.eval q β).app _ (e, (powers q β).σ 0 v) =
      ((homVertexEquiv O V).symm ((powers.toDiagram q β).app _ v)).app _ e := by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact congrArg (fun z => (powers.eval q β).app _ (e, z)) (const_app_edge v e).symm
  refine congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun v => forall₂_congr fun e he => ?_)
  refine ⟨fun h => (congrArg (IsCoCartesianEdge q) (key v e)).mpr h.2,
    fun h => ⟨?_, (congrArg (IsCoCartesianEdge q) (key v e)).mp h⟩⟩
  let s : ComposableArrows FinPtd.{u} 0 := (powers.proj q β ≫ k).app _ v
  have hs := (congrArg NFin.IsInertEdge (σ_naturality_apply (powers.proj q β ≫ k) 0 v)).mpr
    ((congrArg FinPtd.IsInert (s.map_id 0)).mpr (FinPtd.isInert_id _))
  have h' := congrArg (fun φ => φ.app (op ⦋1⦌) (e, (powers q β).σ 0 v)) (powers.eval_comp q β)
  exact (congrArg (fun z => NFin.IsInertEdge (q.app _ z)) (key v e)).mp
    ((congrArg NFin.IsInertEdge h').mpr (isInertEdge_smashProj k p hs he.1))

variable {q} (hq : IsCoCartesianFibration q) [Quasicategory K]
include hq

/-- **The coCartesian edges of `Alg_O(V)^⊗`** are those whose values at the objects of `O` are
coCartesian. -/
theorem isCoCartesianEdge_iff (e : (algebraTensor k p q : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (proj k p q) e ↔ ∀ x : O _⦋0⦌,
      IsCoCartesianEdge q ((evaluation k p q).app _ (e, O.σ 0 x)) := by
  have key : ∀ A, A = markedPowers q ((β_ O K).hom ≫ smashProj k p) {e | IsInertEdgeOver p e} →
      ∀ e : (A : SSet.{u}) _⦋1⦌, IsCoCartesianEdge (A.ι ≫ powers.proj q _) e ↔
        ∀ x : O _⦋0⦌, IsCoCartesianEdge q ((powers.eval q _).app _ (O.σ 0 x, e.1)) := by
    rintro _ rfl
    exact isCoCartesianEdge_markedPowers_iff hq
  exact key _ (eq_markedPowers k p q) e

/-- **Inert edges of algebras.**  An edge of algebras over an inert edge of `K` is inert exactly
when it is coCartesian over `K`. -/
theorem isInertEdgeOver_iff {e : (algebraTensor k p q : SSet.{u}) _⦋1⦌}
    (he : IsInertEdgeOver k ((proj k p q).app _ e)) :
    IsInertEdgeOver (proj k p q ≫ k) e ↔ IsCoCartesianEdge (proj k p q) e := by
  have := hq.1
  have h : InnerFibration (pullback.snd ((ihom O).map q) (smashFamily k p)) :=
    ⟨MorphismProperty.pullback_snd _ _ (inferInstance : InnerFibration ((ihom O).map q)).mem⟩
  exact ⟨fun h' => h'.2.of_comp
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem h.mem⟩ he.2,
      fun h' => ⟨he.1, h'.comp_of_app he.2⟩⟩

/-- A coCartesian edge of algebras has coCartesian values at the inert edges of `O`. -/
theorem isCoCartesianEdge_evaluation {a : (algebraTensor k p q : SSet.{u}) _⦋1⦌}
    (ha : IsCoCartesianEdge (proj k p q) a) {e : O _⦋1⦌} (he : IsInertEdgeOver p e) :
    IsCoCartesianEdge q ((evaluation k p q).app _ (a, e)) :=
  isCoCartesianEdge_eval_of_left hq.1 (f := a.1) (isInertEdgeOver_evaluation k p q
    ((algebraTensor k p q : SSet.{u}).δ 1 a) e he).2 ((isCoCartesianEdge_iff k p hq a).1 ha _)

end ChainFactorization.algebraTensor

end
