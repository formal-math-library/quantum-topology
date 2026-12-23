import Canon.FactorizationHomology.Models.OperadicTypes
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsFree
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FactorizationHomology.BFramedTruthValues
import Canon.Lemmas.FactorizationHomology.BFramedUnion
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Maps of `B`-framed disks to sets

* `FactorizationHomology.BFrMfld.isSymMonFunctor_monoidMap`: a commutative monoid gives a
  symmetric monoidal functor to sets with the cartesian product, through connected components.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Bundle Topology

noncomputable section

/-- Open embeddings with disjoint images that cover a space are a bijection on connected
components. -/
theorem bijective_sigma_connectedComponentsMap {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] (f : ∀ i, X i → Y)
    (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j)))
    (hc : ⋃ i, Set.range (f i) = Set.univ) :
    Function.Bijective fun c : Σ i, ConnectedComponents (X i) =>
      (hf c.1).continuous.connectedComponentsMap c.2 := by
  let h : (Σ i, X i) → Y := fun p => f p.1 p.2
  have hb : Function.Bijective h := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨i, a⟩ ⟨i', a'⟩ haa'
      obtain rfl : i = i' := by
        by_contra hne
        exact Set.disjoint_left.1 (hd hne) ⟨a, haa'⟩ ⟨a', rfl⟩
      exact congrArg _ ((hf i).injective haa')
    · obtain ⟨i, a, ha⟩ := Set.mem_iUnion.1 (hc.symm ▸ Set.mem_univ z)
      exact ⟨⟨i, a⟩, ha⟩
  let e : (Σ i, X i) ≃ₜ Y :=
    (Equiv.ofBijective h hb).toHomeomorphOfContinuousOpen
      (continuous_sigma fun i => (hf i).continuous)
      (isOpenMap_sigma.2 fun i => (hf i).isOpenMap)
  refine ⟨?_, fun c => ?_⟩
  · have hr : Continuous fun z : Y =>
        (Sigma.map id (fun _ => ConnectedComponents.mk) (e.symm z) :
          Σ i, ConnectedComponents (X i)) :=
      (continuous_sigma fun i => continuous_sigmaMk.comp ConnectedComponents.continuous_coe :
        Continuous fun p : Σ i, X i =>
          (⟨p.1, ConnectedComponents.mk p.2⟩ : Σ i, ConnectedComponents (X i))).comp
        e.symm.continuous
    refine Function.LeftInverse.injective (g := hr.connectedComponentsLift) ?_
    rintro ⟨i, c⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg (fun p : Σ i, X i =>
      (⟨p.1, ConnectedComponents.mk p.2⟩ : Σ i, ConnectedComponents (X i)))
      (e.symm_apply_apply ⟨i, x⟩)
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨⟨i, a⟩, rfl⟩ := hb.2 z
    exact ⟨⟨i, ConnectedComponents.mk a⟩, rfl⟩

namespace FactorizationHomology.BFrMfld

variable {n : ℕ} {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-! ### Connected components -/

variable (n E) in
/-- The connected components of `B`-framed manifolds. -/
def components : BFrMfld n E ⥤ Type where
  obj M := ConnectedComponents M.carrier
  map {M N} f := ↾f.emb.2.1.continuous.connectedComponentsMap
  map_id M := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

theorem bijective_components_of_isDisjointUnion {ι : Type} {M : ι → BFrMfld n E}
    {S : BFrMfld n E} {inc : ∀ i, M i ⟶ S} (hS : IsDisjointUnion (points n E) M S inc) :
    Function.Bijective fun c : Σ i, ConnectedComponents (M i).carrier =>
      (components n E).map (inc c.1) c.2 :=
  bijective_sigma_connectedComponentsMap (fun i => (inc i).emb) (fun i => (inc i).emb.2.1)
    hS.2.1 hS.2.2.1

/-- Joined embeddings give the same map of components. -/
theorem components_map_eq_of_path ⦃M N : BFrMfld n E⦄
    (γ : C(stdSimplex ℝ (Fin 2), M ⟶ N)) (t t' : stdSimplex ℝ (Fin 2)) :
    (components n E).map (γ t) = (components n E).map (γ t') := by
  refine ConcreteCategory.hom_ext _ _ fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hev : Continuous fun f : M ⟶ N => f.emb x :=
    (FiberBundle.continuous_proj _ _).comp ((continuous_eval_const
      (⟨x, 0⟩ : TangentBundle (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) M.carrier)).comp
        (continuous_data M N).fst)
  have h : Continuous fun t => (ConnectedComponents.mk ((γ t).emb x) :
      ConnectedComponents N.carrier) :=
    ConnectedComponents.continuous_coe.comp (hev.comp γ.continuous)
  exact (isPreconnected_range h).subsingleton ⟨t, rfl⟩ ⟨t', rfl⟩

variable (n E) in
theorem isConstantOnEdges_components :
    CoherentNerve.IsConstantOnEdges
      (OperadicNerve.Fam.typeFunctor (U := points n E) (hC := continuous_comp) (components n E)) :=
  OperadicNerve.Fam.isConstantOnEdges_typeFunctor _ components_map_eq_of_path

variable (n E) in
/-- The map to sets with the cartesian product of a commutative monoid `A`: a family of
manifolds goes to the family of the finitely supported functions to `A` on their components. -/
def monoidMap (A : Type) [AddCommMonoid A] : (mfldOp n E).1 ⟶ nerve TypeProd :=
  OperadicNerve.toNerve (isConstantOnEdges_components n E) ≫ nerveMap (TypeProd.free A)

theorem monoidMap_app_pt (A : Type) [AddCommMonoid A] (M : BFrMfld n E) :
    (monoidMap n E A).app _ (OperadicNerve.pt (points n E) continuous_comp M) =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M.carrier →₀ A)) :=
  (congrArg (fun x => (nerveMap (TypeProd.free A)).app (op ⦋0⦌) x)
    (OperadicNerve.toNerve_app_vertex (isConstantOnEdges_components n E) _)).trans
      (ComposableArrows.ext₀ rfl)

variable (n E) in
/-- A commutative monoid gives a symmetric monoidal functor from disks to sets. -/
theorem isSymMonFunctor_monoidMap (A : Type) [AddCommMonoid A] :
    IsSymMonFunctor (diskOp n E).2 TypeProd.proj
      ((diskSubcomplex n E).ι ≫ monoidMap n E A) := by
  refine ⟨?_, fun e he => ?_⟩
  · exact Category.assoc _ _ _
  · have := isEmpty_empty (n := n) (E := E)
    exact (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
      (OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor (components n E)
        (isConstantOnEdges_components n E) IsDiskUnion
        ⟨empty n E, isDiskUnion_of_isEmpty _, isEmpty_empty (n := n) (E := E),
          fun Z => nonempty_unique_hom_of_isEmpty (empty n E) Z⟩
        (fun A C hA hC =>
          ⟨sum A C, inl A C, inr A C, isDiskUnion_sum hA hC, isBinaryDisjointUnion A C⟩)
        (fun _ _ _ _ hS => bijective_components_of_isDisjointUnion hS) e he)

end FactorizationHomology.BFrMfld
