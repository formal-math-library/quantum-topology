import Canon.CobordismProgram.Realization.Proofs.UnitPushout
import Canon.Lemmas.CobordismProgram.SequentialUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.PointSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# A simplicial set is weakly equivalent to the singular simplices of its realization

The unit `K ⟶ Sing|K|` of the adjunction between realization and singular simplices is a weak
equivalence: it is one at discrete simplicial sets, hence at sums of simplices, hence by gluing at
all skeleta; and a compact subset of the realization lies in the realization of a skeleton, so
both sides are unions along the skeleta.

## Main results

* `CobordismProgram.Realization.isWeakEquivalence_unit`: the unit is a weak equivalence.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet Set
open HigherCat

noncomputable section

namespace CobordismProgram.Realization

/-- The simplex with a fixed number of vertices is weakly contractible. -/
theorem isContractibleSSet_stdSimplex (d : ℕ) : Canon.IsContractibleSSet (Δ[d] : SSet.{0}) := by
  have h : Canon.IsWeakEquivalence (terminal.from (nerve (ULift.{0} (Fin (d + 1))))) :=
    Canon.isWeakEquivalence_terminalFrom_nerve_of_subsingleton id ⟨Fin.last d⟩
      (fun _ _ => inferInstance) (fun _ => ⟨𝟙 _⟩) (fun X => ⟨homOfLE (Fin.le_last X.down)⟩)
      fun f => ⟨f⟩
  have h' := ((Canon.IsWeakEquivalence.of_isIso (stdSimplex.isoNerve.{0} d).hom).comp h).comp
    (Canon.IsWeakEquivalence.of_isIso
      (terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom)
  exact (congrArg Canon.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp h'

/-- The constant simplicial set of a type. -/
abbrev discreteSSet (S : Type) : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj S

/-- A point of the realization of a constant simplicial set is the point of a vertex. -/
theorem toTopSimplexMap_discreteSSet {S : Type} {n : SimplexCategory} (s : S)
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    toTopSimplexMap (X := discreteSSet S) (n := n) s z =
      toTopSimplexMap (X := discreteSSet S) (n := ⦋0⦌) s (_root_.stdSimplex.vertex 0) := by
  refine (toTopSimplexMap_map (X := discreteSSet S) (SimplexCategory.const n ⦋0⦌ 0) s z).trans ?_
  exact congrArg _ (Subsingleton.elim _ _)

/-- The unit is a weak equivalence at a constant simplicial set. -/
theorem isWeakEquivalence_unit_discreteSSet (S : Type) :
    HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app (discreteSSet S)) := by
  have : DiscreteTopology |discreteSSet S| :=
    discreteTopology_iff_forall_isClosed.2 fun C => isClosed_iff.2 fun n s => by
      by_cases h : toTopSimplexMap (X := discreteSSet S) (n := ⦋0⦌) s
          (_root_.stdSimplex.vertex 0) ∈ C
      · rw [show (toTopSimplexMap s : _ → |discreteSSet S|) ⁻¹' C = univ from
          eq_univ_of_forall fun z => by rwa [mem_preimage, toTopSimplexMap_discreteSSet]]
        exact isClosed_univ
      · rw [show (toTopSimplexMap s : _ → |discreteSSet S|) ⁻¹' C = ∅ from
          eq_empty_of_forall_notMem fun z hz => h (by
            rwa [mem_preimage, toTopSimplexMap_discreteSSet] at hz)]
        exact isClosed_empty
  have : IsIso (sSetTopAdj.unit.app (discreteSSet S)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun ⟨n⟩ => ?_
    refine (isIso_iff_bijective _).2 ⟨fun s t h => ?_, fun σ => ?_⟩
    · have h' : toTopSimplexMap (X := discreteSSet S) (n := n) s (_root_.stdSimplex.vertex 0) =
          toTopSimplexMap (X := discreteSSet S) (n := n) t (_root_.stdSimplex.vertex 0) :=
        congrArg (fun σ => TopCat.toSSetObjEquiv _ _ σ _) h
      rw [toTopSimplexMap_discreteSSet s, toTopSimplexMap_discreteSSet t] at h'
      let f : toTop.obj (discreteSSet S) ⟶ TopCat.discrete.obj S :=
        (sSetTopAdj.homEquiv _ _).symm
          { app := fun k => ↾fun a => (TopCat.toSSetObjEquiv (TopCat.discrete.obj S) k).symm
              (ContinuousMap.const _ a)
            naturality := fun _ _ _ => rfl }
      have key (a : S) : f (toTopSimplexMap (X := discreteSSet S) (n := ⦋0⦌) a
          (_root_.stdSimplex.vertex 0)) = a := by
        have := congrArg (fun g => TopCat.toSSetObjEquiv (TopCat.discrete.obj S) (op ⦋0⦌)
            (g.app (op ⦋0⦌) a) (_root_.stdSimplex.vertex 0))
          ((Adjunction.homEquiv_unit _ _ _ f).symm.trans (Equiv.apply_symm_apply _ _))
        exact this
      exact (key s).symm.trans ((congrArg f h').trans (key t))
    · have : PreconnectedSpace (_root_.stdSimplex ℝ (Fin (n.len + 1))) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
      let g := TopCat.toSSetObjEquiv _ _ σ
      obtain ⟨m, s, z, hs⟩ := exists_toTopSimplexMap_eq (g (_root_.stdSimplex.vertex 0))
      refine ⟨s, (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun w => ?_)⟩
      rw [show g w = g (_root_.stdSimplex.vertex 0) from
        PreconnectedSpace.constant ‹_› g.continuous, ← hs,
        toTopSimplexMap_discreteSSet (n := m)]
      exact toTopSimplexMap_discreteSSet (n := n) s w
  exact isWeakEquivalence_of_isIso _

/-- The sum of copies of a simplicial set, read as a product with the constant index set. -/
def sigmaToProd (S : Type) (D : SSet.{0}) : (∐ fun _ : S => D) ⟶ discreteSSet S ⊗ D :=
  Sigma.desc fun c =>
    lift ({ app := fun _ => ↾fun _ => c, naturality := fun _ _ _ => rfl } : D ⟶ discreteSSet S)
    (𝟙 D)

/-- The sum of copies of a simplicial set is the product with the constant index set. -/
theorem isIso_sigmaToProd (S : Type) (D : SSet.{0}) : IsIso (sigmaToProd S D) := by
  have e (c : S) : Sigma.ι (fun _ : S => D) c ≫ sigmaToProd S D =
      lift ({ app := fun _ => ↾fun _ => c, naturality := fun _ _ _ => rfl } :
        D ⟶ discreteSSet S) (𝟙 D) :=
    Sigma.ι_desc _ _
  have hφ (c : S) (k : SimplexCategoryᵒᵖ) (x : D.obj k) :
      (sigmaToProd S D).app k ((Sigma.ι (fun _ : S => D) c).app k x) = (c, x) :=
    ConcreteCategory.congr_hom (congr_app (e c) k) x
  refine (NatTrans.isIso_iff_isIso_app _).2 fun k => ?_
  refine (isIso_iff_bijective _).2 ⟨fun p q h => ?_, fun cx => ⟨_, hφ cx.1 k cx.2⟩⟩
  have hc := isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj k) _ _
    (coproductIsCoproduct fun _ : S => D)
  obtain ⟨c, x, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit hc p
  obtain ⟨c', x', rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit hc q
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hφ c k x).symm.trans (h.trans (hφ c' k x')))
  rfl

/-- The unit is a weak equivalence at a sum of simplices. -/
theorem isWeakEquivalence_unit_sigma_stdSimplex (S : Type) (d : ℕ) :
    HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app (∐ fun _ : S => (Δ[d] : SSet.{0}))) := by
  have := isIso_sigmaToProd S (Δ[d] : SSet.{0})
  have h₁ : HigherCat.IsWeakEquivalence
      (discreteSSet S ◁ SSet.stdSimplex.isTerminalObj₀.from (Δ[d] : SSet.{0})) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1
      ((isContractibleSSet_stdSimplex d).whiskerLeft _)
  have : IsIso (fst (discreteSSet S) (Δ[0] : SSet.{0})) :=
    ⟨⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), lift_fst _ _⟩⟩
  exact (isWeakEquivalence_unit_iff
    ((isWeakEquivalence_of_isIso (sigmaToProd S (Δ[d] : SSet.{0}))).comp
    (h₁.comp (isWeakEquivalence_of_isIso (fst _ _))))).2 (isWeakEquivalence_unit_discreteSSet S)

/-- The unit is a weak equivalence at an empty simplicial set. -/
theorem isWeakEquivalence_unit_of_isEmpty (K : SSet.{0}) (h : ∀ k, IsEmpty (K.obj k)) :
    HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app K) := by
  have hK : IsEmpty |K| := ⟨fun p => by
    obtain ⟨n, x, -, -⟩ := exists_toTopSimplexMap_eq p
    exact (h _).elim x⟩
  have : IsIso (sSetTopAdj.unit.app K) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun k => ?_
    exact (isIso_iff_bijective _).2 ⟨fun x => (h k).elim x,
      fun σ => hK.elim (TopCat.toSSetObjEquiv _ _ σ (_root_.stdSimplex.vertex 0))⟩
  exact isWeakEquivalence_of_isIso _

/-- The unit is a weak equivalence at a simplicial set of bounded dimension. -/
theorem isWeakEquivalence_unit_of_hasDimensionLT (n : ℕ) :
    ∀ (K : SSet.{0}) [K.HasDimensionLT n],
      HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app K) := by
  induction n with
  | zero =>
    intro K _
    refine isWeakEquivalence_unit_of_isEmpty K fun ⟨k⟩ => ⟨fun x => ?_⟩
    obtain ⟨m, f, -, y, -⟩ := K.exists_nonDegenerate (n := k.len) x
    exact absurd (dim_lt_of_nonDegenerate K y 0) m.not_lt_zero
  | succ n ih =>
    intro K _
    let i := (⊥ : K.Subcomplex).ι
    have hmem {m : ℕ} (x : K.nonDegenerate m) (b : ℕ) :
        x.1 ∈ (skeletonOfMono i b).obj _ ↔ m < b := by
      rw [mem_skeletonOfMono_obj_iff_of_nonDegenerate]
      exact or_iff_right fun ⟨e, _⟩ => e.2
    have : IsIso (skeletonOfMono i (n + 1)).ι := by
      rw [show skeletonOfMono i (n + 1) = ⊤ from top_le_iff.1 ?_]
      · exact inferInstanceAs (IsIso (Subcomplex.topIso K).hom)
      · rw [Subcomplex.le_iff_contains_nonDegenerate]
        exact fun m x _ => (hmem x _).2 (dim_lt_of_nonDegenerate K x (n + 1))
    have : SSet.HasDimensionLT (skeletonOfMono i n : SSet.{0}) n :=
      ⟨fun m hm => eq_univ_of_forall fun x => by
        rw [mem_degenerate_iff_notMem_nonDegenerate]
        exact fun hx => absurd
          ((hmem ⟨x.1, (Subcomplex.mem_nonDegenerate_iff _ x).1 hx⟩ n).1 x.2) (by omega)⟩
    have : SSet.HasDimensionLT (relativeCellComplexOfMono.sigmaBoundary i n) n :=
      ⟨fun m hm => eq_univ_of_forall fun x => by
        obtain ⟨c, y, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit
          (isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj (op ⦋m⦌)) _ _
            (coproductIsCoproduct fun _ : relativeCellComplexOfMono.Cell i n =>
              (∂Δ[n] : SSet.{0}))) x
        exact degenerate_app_apply
          (by rw [degenerate_eq_univ_of_hasDimensionLT _ n m hm]; trivial) _⟩
    exact (isWeakEquivalence_unit_iff (isWeakEquivalence_of_isIso (skeletonOfMono i (n + 1)).ι)).1
      (isWeakEquivalence_unit_of_isPushout (relativeCellComplexOfMono.isPushout i n).flip
        (ih _) (isWeakEquivalence_unit_sigma_stdSimplex _ n) (ih _))

/-- The unit of the adjunction between realization and singular simplices is a weak equivalence. -/
theorem isWeakEquivalence_unit (K : SSet.{0}) :
    HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app K) := by
  let F : ℕ ⥤ SSet.{0} := K.skeleton.monotone.functor ⋙ Subcomplex.toSSetFunctor
  let c : Cocone F := { pt := K, ι := { app := fun n => (K.skeleton n).ι } }
  let T : SSet.{0} ⥤ SSet.{0} := toTop ⋙ TopCat.toSSet
  have hsurj (k : SimplexCategoryᵒᵖ) (σ : (T.obj K).obj k) :
      ∃ n y, ((T.map (K.skeleton n).ι).app k) y = σ := by
    let g := TopCat.toSSetObjEquiv _ _ σ
    have hfin := finite_cells_of_isCompact (isCompact_range g.continuous)
    obtain ⟨N, hN⟩ := (hfin.image Sigma.fst).bddAbove
    have hr : range g ⊆ range (toTop.map (K.skeleton (N + 1)).ι) := fun p hp =>
      mem_range_toTop_ι.2 (K.mem_skeleton _ (Nat.lt_succ_of_le (hN ⟨_, ⟨p, hp, rfl⟩, rfl⟩)))
    have he := (isClosedEmbedding_toTop_map (K.skeleton (N + 1)).ι).isEmbedding
    choose g' hg' using fun z => hr ⟨z, rfl⟩
    have hc : Continuous g' := he.continuous_iff.2 (by
      rw [show _ ∘ g' = g from funext hg']
      exact g.continuous)
    refine ⟨N + 1, (TopCat.toSSetObjEquiv _ _).symm ⟨g', hc⟩,
      (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z => ?_)⟩
    exact hg' z
  have hT : IsColimit (T.mapCocone c) := isColimitOfUnion _ (fun n k a b h => by
    refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z => ?_)
    exact injective_toTop_map (K.skeleton n).ι
      (congrArg (fun σ => TopCat.toSSetObjEquiv _ _ σ z) h)) hsurj
  have hc : IsColimit c := isColimitOfUnion _ (fun n k => Subtype.val_injective) fun k x =>
    ⟨k.unop.len + 1, ⟨x, K.mem_skeleton (i := k.unop.len) x⟩, rfl⟩
  refine isWeakEquivalence_of_isColimit (Functor.whiskerLeft F sSetTopAdj.unit) (fun n => ?_)
    hc hT (sSetTopAdj.unit.app K) fun n => sSetTopAdj.unit.naturality _
  have : SSet.HasDimensionLT (K.skeleton n : SSet.{0}) n :=
    ⟨fun m hm => eq_univ_of_forall fun x => by
      rw [mem_degenerate_iff_notMem_nonDegenerate]
      exact fun hx => absurd ((K.mem_skeleton_obj_iff_of_nonDegenerate
        ⟨x.1, (Subcomplex.mem_nonDegenerate_iff _ x).1 hx⟩ n).1 x.2) (by omega)⟩
  exact @isWeakEquivalence_unit_of_hasDimensionLT n _ this

end CobordismProgram.Realization
