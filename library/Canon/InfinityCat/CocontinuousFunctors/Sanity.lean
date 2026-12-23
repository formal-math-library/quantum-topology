import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.InfinityCat.AccessibleFunctor.Sanity
import Mathlib.Order.Hom.Order

/-!
# Tests for the infinity-category of colimit-preserving functors

A functor is an object of `Fun^L(C, E)` exactly when it preserves small colimits, and the simplices
are all those of `Fun(C, E)` on such objects.  So the identity, composites, the lower adjoint
of a Galois connection and pointwise suprema of objects are objects; in `Δ[1]` the transformation from the constant functor at `0`
to the identity is a nondegenerate edge.  The map from `ℕ∞` to the truth values that recognises
`⊤` is not an object, though it is accessible and keeps finite suprema and all infima.  Small
matters: recognising a point adjoined above the small ordinals is an object for the first
universe and not for the second.
-/

namespace InfinityCat.CocontinuousFunctorsSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet SSet.FoundationsSanity

/-- Characterisation of the objects: the functors that preserve small colimits. -/
theorem homVertexEquiv_mem_iff {C E : SSet.{u}} (G : C ⟶ E) :
    homVertexEquiv C E G ∈ (cocontinuousFunctors.{w} C E).obj _ ↔
      PreservesSmallColimits.{w} G := by
  rw [mem_cocontinuousFunctors_iff, Equiv.symm_apply_apply]

/-- Characterisation of the simplices: every vertex is an object, so the subcategory is full. -/
theorem mem_simplex_iff {C E : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : ((ihom C).obj E).obj n) :
    x ∈ (cocontinuousFunctors.{w} C E).obj n ↔
      ∀ v : ⦋0⦌ ⟶ n.unop,
        ((ihom C).obj E).map v.op x ∈ (cocontinuousFunctors.{w} C E).obj _ := by
  refine (mem_fullSubcomplex_iff x).trans (forall_congr' fun v => ?_)
  exact (vertex_mem_fullSubcomplex_iff _).symm

/-- The identity is an object, and composites of objects are objects. -/
theorem id_mem_and_comp_mem {C D E : SSet.{u}} (G : C ⟶ D) (H : D ⟶ E)
    (hG : homVertexEquiv C D G ∈ (cocontinuousFunctors.{w} C D).obj _)
    (hH : homVertexEquiv D E H ∈ (cocontinuousFunctors.{w} D E).obj _) :
    homVertexEquiv C C (𝟙 C) ∈ (cocontinuousFunctors.{w} C C).obj _ ∧
      homVertexEquiv C E (G ≫ H) ∈ (cocontinuousFunctors.{w} C E).obj _ :=
  ⟨(homVertexEquiv_mem_iff _).2 (preservesSmallColimits_id C), (homVertexEquiv_mem_iff _).2
    (PreservesSmallColimits.comp ((homVertexEquiv_mem_iff _).1 hG)
      ((homVertexEquiv_mem_iff _).1 hH))⟩

/-- Left adjoints are objects: the lower adjoint of a Galois connection. -/
theorem lowerAdjoint_mem {P Q : Type u} [Preorder P] [Preorder Q] {l : P → Q} {r : Q → P}
    (gc : GaloisConnection l r) :
    homVertexEquiv _ _ (nerveMap gc.monotone_l.functor) ∈
      (cocontinuousFunctors.{w} (nerve P) (nerve Q)).obj _ :=
  (homVertexEquiv_mem_iff _).2 (preservesSmallColimits_nerveMap_of_galoisConnection gc)

/-- Closure under colimits, in complete lattices: a pointwise supremum of objects is an object. -/
theorem iSup_mem {P Q : Type u} [Preorder P] [CompleteLattice Q] {ι : Type u} (f : ι → P →o Q)
    (hf : ∀ i, homVertexEquiv _ _ (nerveMap (f i).monotone.functor) ∈
      (cocontinuousFunctors.{w} (nerve P) (nerve Q)).obj _) :
    homVertexEquiv _ _ (nerveMap (⨆ i, f i).monotone.functor) ∈
      (cocontinuousFunctors.{w} (nerve P) (nerve Q)).obj _ := by
  refine (homVertexEquiv_mem_iff _).2 ((preservesSmallColimits_nerve_iff _).2
    fun s a hs ha => ?_)
  change IsLUB (⇑(⨆ i, f i : P →o Q) '' s) ((⨆ i, f i : P →o Q) a)
  refine ⟨fun _ ⟨x, hx, e⟩ => e ▸ (⨆ i, f i).monotone (ha.1 hx), fun b hb => ?_⟩
  rw [OrderHom.iSup_apply]
  refine iSup_le fun i => ((preservesSmallColimits_nerve_iff _).1
    ((homVertexEquiv_mem_iff _).1 (hf i)) s a hs ha).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_trans (le_iSup f i x) (hb ⟨x, hx, rfl⟩)

/-- Non-example: recognising `⊤` in `ℕ∞` keeps finite suprema and all infima and is accessible,
and is not an object. -/
theorem isTop_not_mem (h : Monotone fun x : ℕ∞ => x = ⊤) :
    homVertexEquiv _ _ (nerveMap h.functor) ∉
      (cocontinuousFunctors.{0} (nerve ℕ∞) (nerve Prop)).obj _ := fun hm =>
  AccessibleFunctorSanity.isAccessibleFunctor_isTop.2 ((homVertexEquiv_mem_iff _).1 hm)

/-- Non-example: the constant map at truth keeps filtered colimits and loses the empty one. -/
theorem constTrue_not_mem :
    homVertexEquiv _ _ (SSet.const (nerveEquiv.symm True) : nerve Prop ⟶ nerve Prop) ∉
      (cocontinuousFunctors.{0} (nerve Prop) (nerve Prop)).obj _ := fun h => by
  have hl := (preservesSmallColimits_nerve_iff _).1 ((homVertexEquiv_mem_iff _).1 h) ∅ False
    inferInstance (isLUB_empty_iff.2 fun _ => False.elim)
  rw [Set.image_empty, isLUB_empty_iff] at hl
  exact (show (True : Prop) ≤ False from
    (congrArg nerveEquiv (InitialVertex.const_app_zero _ _)).ge.trans (hl False)) trivial

/-- The map that recognises the point adjoined above the small ordinals. -/
noncomputable def isAdjoined : nerve (WithTop Ordinal.{0}) ⟶ nerve (ULift.{1} Prop) :=
  nerveMap (Monotone.functor (f := fun x : WithTop Ordinal.{0} => ULift.up.{1} (x = ⊤))
    fun _ _ h (hx : _ = ⊤) => top_unique (hx ▸ h))

/-- A small set of ordinals is bounded, so the adjoined point is no supremum of small ordinals. -/
theorem preservesSmallColimits_isAdjoined : PreservesSmallColimits.{0} isAdjoined := by
  refine (preservesSmallColimits_nerve_iff _).2 fun s a hs ha => ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ (h : x = ⊤)
    exact top_unique (h ▸ ha.1 hx)
  · intro (ha' : a = ⊤)
    by_contra hb'
    have hfin : ∀ x : s, ∃ o : Ordinal.{0}, x.1 = o := fun x => by
      rcases WithTop.ne_top_iff_exists.1 (fun h : x.1 = ⊤ => hb' (hb ⟨x.1, x.2, rfl⟩ h))
        with ⟨o, ho⟩
      exact ⟨o, ho.symm⟩
    choose o ho using hfin
    obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range o)
    have : a ≤ (B : WithTop Ordinal.{0}) := ha.2 fun x hx =>
      (ho ⟨x, hx⟩).le.trans (WithTop.coe_le_coe.2 (hB ⟨⟨x, hx⟩, rfl⟩))
    exact WithTop.coe_ne_top (top_unique (ha' ▸ this : (⊤ : WithTop Ordinal.{0}) ≤ B))

/-- All the ordinals of the small universe together have the adjoined point as supremum. -/
theorem not_preservesSmallColimits_isAdjoined : ¬ PreservesSmallColimits.{1} isAdjoined := by
  intro h
  let s : Set (WithTop Ordinal.{0}) := Set.range fun o : Ordinal.{0} => (o : WithTop Ordinal.{0})
  have hlub : IsLUB s ⊤ := by
    refine ⟨fun _ _ => le_top, fun b hb => le_of_eq (Eq.symm ?_)⟩
    by_contra hne
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.1 hne
    have h2 : ((Order.succ o : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ b := hb ⟨Order.succ o, rfl⟩
    exact (not_le.2 (Order.lt_succ o)) (WithTop.coe_le_coe.1 (ho.symm ▸ h2))
  have h' := ((preservesSmallColimits_nerve_iff isAdjoined).1 h s ⊤ inferInstance hlub).2
    (show ULift.up.{1} False ∈ upperBounds _ from by
      rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
      exact fun e => WithTop.coe_ne_top e)
  exact h' rfl

/-- Small matters: recognising the adjoined point is an object for the first universe and not
for the second. -/
theorem isAdjoined_mem_iff
    (h : Monotone fun x : WithTop Ordinal.{0} => ULift.up.{1} (x = ⊤)) :
    homVertexEquiv _ _ (nerveMap h.functor) ∈
        (cocontinuousFunctors.{0} (nerve (WithTop Ordinal.{0})) (nerve (ULift.{1} Prop))).obj _ ∧
      homVertexEquiv _ _ (nerveMap h.functor) ∉
        (cocontinuousFunctors.{1} (nerve (WithTop Ordinal.{0})) (nerve (ULift.{1} Prop))).obj _ :=
  ⟨(homVertexEquiv_mem_iff _).2 preservesSmallColimits_isAdjoined, fun hm =>
    not_preservesSmallColimits_isAdjoined ((homVertexEquiv_mem_iff _).1 hm)⟩

/-- The transformation `min : Δ[1] × Δ[1] ⟶ Δ[1]` from the constant functor at `0` to the
identity, as an edge of `Fun(Δ[1], Δ[1])`. -/
noncomputable def minEdge : ((ihom (Δ[1] : SSet.{u})).obj Δ[1]) _⦋1⦌ :=
  yonedaEquiv (curry minMap)

/-- The ends of the transformation are the constant functor at `0` and the identity. -/
theorem map_minEdge (v : ⦋0⦌ ⟶ (⦋1⦌ : SimplexCategory)) :
    ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).map v.op minEdge =
        homVertexEquiv _ _ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ∨
      ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).map v.op minEdge = homVertexEquiv _ _ (𝟙 _) := by
  have hv : ∀ i : Fin 2, v.toOrderHom 0 = i →
      SSet.stdSimplex.map v = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) := by
    rintro i rfl
    ext n x
    apply SSet.stdSimplex.objEquiv.injective
    ext j : 3
    exact congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  have key : ∀ i : Fin 2, v.toOrderHom 0 = i →
      ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).map v.op minEdge = homVertexEquiv _ _
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ minMap) := by
    intro i hi
    rw [minEdge, yonedaEquiv_naturality, ← curry_natural_left, hv i hi,
      homVertexEquiv_eq_yonedaEquiv, ← Category.assoc]
    congr 3
  rcases Fin.exists_fin_two.1 ⟨v.toOrderHom 0, rfl⟩ with h | h
  · exact Or.inl ((key 0 h).trans (congrArg _ ι₀_minMap))
  · exact Or.inr ((key 1 h).trans (congrArg _ ι₁_minMap))

/-- Fullness: the transformation from the constant functor at `0` to the identity is an edge
between two different objects. -/
theorem exists_edge_between_distinct :
    ∃ e ∈ (cocontinuousFunctors.{w} (Δ[1] : SSet.{u}) Δ[1]).obj (op ⦋1⦌),
      ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).map (SimplexCategory.δ 1).op e ≠
        ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).map (SimplexCategory.δ 0).op e := by
  refine ⟨minEdge, (mem_simplex_iff _).2 fun v => ?_, fun h => ?_⟩
  · rcases map_minEdge v with h | h <;> rw [h] <;> refine (homVertexEquiv_mem_iff _).2 ?_
    · exact (preservesSmallColimits_stdSimplex_iff _).2 (InitialVertex.const_app_zero _ _)
    · exact preservesSmallColimits_id _
  · have e := congrArg (fun x => (evalVertex (Δ[1] : SSet.{u})
      (SSet.stdSimplex.obj₀Equiv.symm 1)).app (op ⦋0⦌) x) h
    simp only [minEdge, yonedaEquiv_naturality, ← yonedaEquiv_comp] at e
    exact absurd (congrArg (fun y => SSet.stdSimplex.obj₀Equiv y) e) (by decide)

end InfinityCat.CocontinuousFunctorsSanity
