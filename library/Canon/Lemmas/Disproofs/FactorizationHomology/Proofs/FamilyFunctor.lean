import Canon.InfinityCat.Models.TypeProductsTotal
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.FamilyCollapse

/-!
# The functor on families of manifolds of an invariant at infinity

The value of a set-valued invariant at infinity on the disjoint union of a family of manifolds is
the product of its values on the members, so a morphism of families acts on these products by its
collapse.  This is a functor to the finite families of types with the cartesian product, which
takes the same value on the two ends of a path of morphisms.

## Main definitions and results

* `Disproofs.InfinityTheory.familyMap f`: the action of a morphism of families.
* `Disproofs.InfinityTheory.isLocal_familyMap`: a component of the action only depends on the
  members that are sent to its index.
* `Disproofs.InfinityTheory.familyFunctor`: the functor.
* `Disproofs.InfinityTheory.isConstantOnEdges_familyFunctor`: it does not see the topology of
  the spaces of morphisms.
-/

open Set Topology FactorizationHomology CategoryTheory InfinityCat
open scoped OnePoint

namespace Disproofs

/-- A closed embedding of Hausdorff spaces extends to one-point compactifications. -/
theorem continuous_onePointMap {U M : Type*} [TopologicalSpace U] [TopologicalSpace M] [T2Space U]
    [T2Space M] {φ : U → M} (hφ : IsClosedEmbedding φ) : Continuous (OnePoint.map φ) :=
  OnePoint.continuous_map hφ.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact hφ.tendsto_cocompact)

/-- The inclusion of the compactification of a member in that of a disjoint union. -/
noncomputable def memberIncl {ι : Type*} (M : ι → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, T2Space (M i)] (i : ι) : C(OnePoint (M i), OnePoint (Σ i, M i)) :=
  ⟨OnePoint.map (Sigma.mk i), continuous_onePointMap .sigmaMk⟩

namespace InfinityTheory

variable {n : ℕ} (T : InfinityTheory n)

section Restrict

variable {ι : Type} [Finite ι] (M : ι → Type) [∀ i, TopologicalSpace (M i)]
  [∀ i, LocallyCompactSpace (M i)] [∀ i, T2Space (M i)]

/-- The values on the members of a disjoint union of an element of the value on the union. -/
noncomputable def restrict (x : T.obj (Σ i, M i)) (i : ι) : T.obj (M i) :=
  T.pull (memberIncl M i) rfl x

/-- An element of the value on a finite disjoint union is a family of elements of the values on
the members. -/
theorem bijective_restrict : Function.Bijective (T.restrict M) :=
  T.bijective_union M (memberIncl M) (fun _ => rfl) fun _ _ => rfl

/-- The element of the value on a disjoint union with given values on the members. -/
noncomputable def glue (x : ∀ i, T.obj (M i)) : T.obj (Σ i, M i) :=
  (T.bijective_restrict M).surjective x |>.choose

/-- The values on the members of a glued element. -/
theorem restrict_glue (x : ∀ i, T.obj (M i)) : T.restrict M (T.glue M x) = x :=
  ((T.bijective_restrict M).surjective x).choose_spec

/-- An element of the value on a disjoint union is glued from its values on the members. -/
theorem glue_restrict (x : T.obj (Σ i, M i)) : T.glue M (T.restrict M x) = x :=
  (T.bijective_restrict M).injective (T.restrict_glue M _)

end Restrict

/-- No value is empty. -/
theorem nonempty_obj (M : Type) [TopologicalSpace M] : Nonempty (T.obj M) := by
  let E : PEmpty → Type := fun _ => PEmpty
  have : ∀ i, TopologicalSpace (E i) := fun i => i.elim
  have : ∀ i, LocallyCompactSpace (E i) := fun i => i.elim
  have : ∀ i, T2Space (E i) := fun i => i.elim
  exact ⟨T.pull (.const _ ∞) rfl (T.glue E fun i => i.elim)⟩

/-- A point of every value, which plays the role of a zero. -/
noncomputable abbrev zero (M : Type) [TopologicalSpace M] : Zero (T.obj M) :=
  ⟨(T.nonempty_obj M).some⟩

attribute [local instance] InfinityTheory.zero

section Family

variable {X Y Z : MfldOp.Fam.{0} n}

/-- The members of a family of manifolds are Hausdorff. -/
theorem t2Space_member (X : MfldOp.Fam.{0} n) (i : Fin X.1) : T2Space (X.2 i) :=
  (X.2 i).2.1

/-- The members of a family of manifolds are locally compact. -/
theorem locallyCompactSpace_member (X : MfldOp.Fam.{0} n) (i : Fin X.1) :
    LocallyCompactSpace (X.2 i) :=
  (X.2 i).2.locallyCompactSpace

attribute [local instance] t2Space_member locallyCompactSpace_member

/-- The action of a morphism of families of manifolds on the products of the values on the
members. -/
noncomputable def familyMap (f : X ⟶ Y) (x : ∀ i, T.obj (X.2 i)) : ∀ j, T.obj (Y.2 j) :=
  T.restrict (fun j => Y.2 j) (T.pull ⟨familyCollapse f, continuous_familyCollapse f⟩
    (familyCollapse_infty f) (T.glue (fun i => X.2 i) x))

/-- The identity acts as the identity. -/
theorem familyMap_id (x : ∀ i, T.obj (X.2 i)) : T.familyMap (𝟙 X) x = x := by
  have h : (⟨familyCollapse (𝟙 X), continuous_familyCollapse (𝟙 X)⟩ :
      C(OnePoint X.total, OnePoint X.total)) = .id _ :=
    ContinuousMap.ext fun p => congrFun (familyCollapse_id X) p
  simp only [familyMap, h, T.pull_id]
  exact T.restrict_glue _ x

/-- The action of a composite. -/
theorem familyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : ∀ i, T.obj (X.2 i)) :
    T.familyMap (f ≫ g) x = T.familyMap g (T.familyMap f x) := by
  have h : (⟨familyCollapse (f ≫ g), continuous_familyCollapse (f ≫ g)⟩ :
      C(OnePoint Z.total, OnePoint X.total)) =
      (⟨familyCollapse f, continuous_familyCollapse f⟩ : C(OnePoint Y.total, _)).comp
        ⟨familyCollapse g, continuous_familyCollapse g⟩ :=
    ContinuousMap.ext fun p => congrFun (familyCollapse_comp f g) p
  simp only [familyMap, h, T.glue_restrict]
  rw [T.pull_comp]

/-- The disjoint union of the members of a family with an index in a subset. -/
def partIncl (X : MfldOp.Fam.{0} n) (s : Set (Fin X.1)) (x : Σ i : s, X.2 i.1) : X.total :=
  ⟨x.1.1, x.2⟩

/-- The inclusion of a part of a family is an open embedding. -/
theorem isOpenEmbedding_partIncl (X : MfldOp.Fam.{0} n) (s : Set (Fin X.1)) :
    IsOpenEmbedding (partIncl X s) :=
  have h := isOpenEmbedding_sigmaMap (τ := fun i => (X.2 i : Type))
    (σ := fun i : s => (X.2 i.1 : Type)) (f₂ := fun _ x => x) Subtype.val_injective
  h.2 fun _ => .id

/-- A point of the disjoint union of a family lies in a part when its index does. -/
theorem mem_range_partIncl {s : Set (Fin X.1)} {x : X.total} :
    x ∈ range (partIncl X s) ↔ x.1 ∈ s :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.1.2, fun h => ⟨⟨⟨x.1, h⟩, x.2⟩, rfl⟩⟩

/-- The inclusion of a part of a family is a closed embedding. -/
theorem isClosedEmbedding_partIncl (X : MfldOp.Fam.{0} n) (s : Set (Fin X.1)) :
    IsClosedEmbedding (partIncl X s) := by
  refine ⟨(isOpenEmbedding_partIncl X s).isEmbedding, isClosed_sigma_iff.2 fun i => ?_⟩
  by_cases hi : i ∈ s
  · convert isClosed_univ
    exact eq_univ_of_forall fun x => mem_range_partIncl.2 hi
  · convert isClosed_empty
    exact eq_empty_of_forall_notMem fun x hx => hi (mem_range_partIncl.1 hx)

/-- The component of index `j` of the action of a morphism only depends on the members that are
sent to `j`. -/
theorem isLocal_familyMap (f : X ⟶ Y) : TypeProd.IsLocal f.1.1 (T.familyMap f) := by
  intro j x x' hx
  let s : Set (Fin X.1) := {i | f.1.1 i = some j}
  have := t2Space_total X
  let κ : C(OnePoint (Σ i : s, X.2 i.1), OnePoint X.total) :=
    ⟨OnePoint.map (partIncl X s), continuous_onePointMap (isClosedEmbedding_partIncl X s)⟩
  let c : C(OnePoint X.total, OnePoint (Σ i : s, X.2 i.1)) :=
    ⟨collapse (partIncl X s), continuous_collapse (isOpenEmbedding_partIncl X s)⟩
  let e : C(OnePoint (Y.2 j), OnePoint X.total) :=
    (⟨familyCollapse f, continuous_familyCollapse f⟩ : C(OnePoint Y.total, _)).comp
      (memberIncl (fun j => Y.2 j) j)
  have he : e ∞ = ∞ := familyCollapse_infty f
  have hce : (c.comp e) ∞ = ∞ := by simp [c, he]
  -- the map on the member of index `j` factors through the part that is sent to `j`
  have hfac : κ.comp (c.comp e) = e := by
    refine ContinuousMap.ext fun p => ?_
    change κ (c (e p)) = e p
    induction p using OnePoint.rec with
    | infty => simp [κ, c, he]
    | coe y =>
      by_cases hy : e y = ∞
      · simp [κ, c, hy]
      · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hy
        have hfz : f.1.2 (Sum.inl z) = Sum.inl (⟨j, y⟩ : Y.total) :=
          (familyCollapse_eq_coe_iff f).1 hz.symm
        have hzj : z.1 ∈ s := by
          have h := f.2.1 (Sum.inl z)
          rw [hfz] at h
          exact h.symm
        obtain ⟨w, hw⟩ := mem_range_partIncl.2 hzj
        rw [← hz, ← hw]
        exact congrArg κ (collapse_coe (isOpenEmbedding_partIncl X s).injective w)
  have hpart : ∀ (x : ∀ i, T.obj (X.2 i)) (i : s), T.restrict (fun i : s => X.2 i.1)
      (T.pull κ rfl (T.glue (fun i => X.2 i) x)) i = x i.1 := by
    intro x i
    have h : κ.comp (memberIncl (fun i : s => X.2 i.1) i) = memberIncl (fun i => X.2 i) i.1 :=
      ContinuousMap.ext fun p => by
        induction p using OnePoint.rec <;> rfl
    refine ((T.pull_comp κ rfl (memberIncl (fun i : s => X.2 i.1) i) rfl _).symm.trans ?_).trans
      (congrFun (T.restrict_glue (fun i => X.2 i) x) i.1)
    simp only [h]
    rfl
  have hκ : T.pull κ rfl (T.glue (fun i => X.2 i) x) =
      T.pull κ rfl (T.glue (fun i => X.2 i) x') :=
    (T.bijective_restrict fun i : s => X.2 i.1).injective (funext fun i =>
      (hpart x i).trans ((hx i.1 i.2).trans (hpart x' i).symm))
  have hcomp : ∀ x : ∀ i, T.obj (X.2 i), T.familyMap f x j =
      T.pull (c.comp e) hce (T.pull κ rfl (T.glue (fun i => X.2 i) x)) := by
    intro x
    refine ((T.pull_comp _ (familyCollapse_infty f) (memberIncl (fun j => Y.2 j) j) rfl
      _).symm.trans ?_).trans (T.pull_comp κ rfl (c.comp e) hce _)
    simp only [hfac]
    rfl
  rw [hcomp, hcomp, hκ]

/-- The ends of a path of morphisms of families act in the same way. -/
theorem familyMap_eq_of_joined {f g : X ⟶ Y} (h : Joined f g) : T.familyMap f = T.familyMap g := by
  obtain ⟨γ⟩ := h
  funext x
  refine congrArg (T.restrict fun j => Y.2 j) (congrFun (T.pull_eq_of_homotopy
    ⟨fun p => familyCollapse (γ p.2) p.1, continuous_familyCollapse_path γ.continuous⟩
    (fun t => familyCollapse_infty _) ⟨familyCollapse f, continuous_familyCollapse f⟩
    ⟨familyCollapse g, continuous_familyCollapse g⟩ (fun p => ?_) fun p => ?_) _)
  · exact congrArg (fun f => familyCollapse f p) γ.source
  · exact congrArg (fun f => familyCollapse f p) γ.target

/-- The functor from finite families of manifolds to finite families of types with the cartesian
product that is given by the values of an invariant at infinity on the members. -/
noncomputable def familyFunctor : MfldOp.Fam.{0} n ⥤ TypeProd where
  obj X := ⟨X.1, fun i => T.obj (X.2 i)⟩
  map f := TypeProd.ofTotal f.1.1 (T.familyMap f)
  map_id _ := (congrArg (TypeProd.ofTotal Option.some) (funext T.familyMap_id)).trans
    TypeProd.ofTotal_id
  map_comp f g := (congrArg (TypeProd.ofTotal _) (funext (T.familyMap_comp f g))).trans
    (TypeProd.ofTotal_comp (T.isLocal_familyMap f) (T.isLocal_familyMap g)).symm

/-- The functor of an invariant at infinity takes the same value on the two ends of a path of
morphisms of families. -/
theorem isConstantOnEdges_familyFunctor : CoherentNerve.IsConstantOnEdges T.familyFunctor := by
  intro X Y e
  have hidx := MfldOp.Fam.isConstantOnEdges_indexFunctor n e
  rw [MfldOp.Fam.homEquiv'_symm_eq, MfldOp.Fam.homEquiv'_symm_eq] at hidx ⊢
  have h := (exists_edge_toSSet_iff_joined (TopCat.of (X ⟶ Y)) _ _).1
    ⟨e, (Equiv.symm_apply_apply _ _).symm, (Equiv.symm_apply_apply _ _).symm⟩
  exact congrArg₂ (fun α M => (TypeProd.ofTotal α M : (⟨X.1, fun i => T.obj (X.2 i)⟩ : TypeProd) ⟶
    ⟨Y.1, fun j => T.obj (Y.2 j)⟩)) hidx (T.familyMap_eq_of_joined h)

end Family

end InfinityTheory

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
