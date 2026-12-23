import Canon.FactorizationHomology.Models.Push
import Canon.InfinityCat.Models.TypeProductsFibre
import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.FamilyFunctor

/-!
# The symmetric monoidal functor of an invariant at infinity

A set-valued invariant at infinity turns finite disjoint unions of manifolds into products, so the
map from `MfldOp n` to the nerve of the finite families of types with the cartesian product that
it gives is a symmetric monoidal functor.

## Main definitions and results

* `Disproofs.InfinityTheory.mfldFunctor`: the functor on finitary manifolds and embeddings.
* `Disproofs.InfinityTheory.toNerve`: the map from `MfldOp n`.
* `Disproofs.InfinityTheory.ofNerve_comp_toNerve`,
  `Disproofs.InfinityTheory.toNerve_app_pt`: its values on manifolds.
* `Disproofs.InfinityTheory.isSymMonFunctor_toNerve`: it is a symmetric monoidal functor.
-/

open Set Topology FactorizationHomology CategoryTheory InfinityCat SSet Simplicial Opposite
open scoped OnePoint

namespace Disproofs

namespace InfinityTheory

variable {n : ℕ} (T : InfinityTheory n)

attribute [local instance] InfinityTheory.zero t2Space_member locallyCompactSpace_member

/-- Equal maps of one-point compactifications act in the same way. -/
theorem pull_congr {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {c c' : C(OnePoint N, OnePoint M)} (h : c = c') (hc : c ∞ = ∞) (x : T.obj M) :
    T.pull c hc x = T.pull c' (h ▸ hc) x := by
  subst h
  rfl

/-- An embedding between finitary manifolds of the same dimension is open. -/
theorem isOpenEmbedding_hom {M N : Mfld.{0} n} (φ : M ⟶ N) : IsOpenEmbedding φ.1 :=
  HomologyTheories.isOpenEmbedding_of_isEmbedding M.2 N.2 φ.2

/-- The functor from finitary manifolds to types given by an invariant at infinity: an embedding
acts by its collapse. -/
noncomputable def mfldFunctor : Mfld.{0} n ⥤ Type where
  obj M := T.obj M
  map {M N} φ := ↾(have : T2Space N := N.2.1
    T.pull ⟨collapse φ.1, continuous_collapse (isOpenEmbedding_hom φ)⟩ (collapse_infty _))
  map_id M := by
    have : T2Space M := M.2.1
    have h : (⟨collapse (𝟙 M : M ⟶ M).1, continuous_collapse (isOpenEmbedding_hom (𝟙 M))⟩ :
        C(OnePoint M, OnePoint M)) = .id _ := ContinuousMap.ext fun p => congrFun collapse_id p
    ext x
    change T.pull ⟨collapse (𝟙 M : M ⟶ M).1, _⟩ _ x = x
    simp only [h, T.pull_id]
  map_comp {M N P} f g := by
    have : T2Space N := N.2.1
    have : T2Space P := P.2.1
    have h : (⟨collapse (f ≫ g).1, continuous_collapse (isOpenEmbedding_hom (f ≫ g))⟩ :
        C(OnePoint P, OnePoint M)) =
        (⟨collapse f.1, continuous_collapse (isOpenEmbedding_hom f)⟩ : C(OnePoint N, _)).comp
          ⟨collapse g.1, continuous_collapse (isOpenEmbedding_hom g)⟩ :=
      ContinuousMap.ext fun p => congrFun (collapse_comp f.2.injective g.2.injective) p
    ext x
    refine Eq.trans ?_ (T.pull_comp _ (collapse_infty _) _ (collapse_infty _) x)
    change T.pull ⟨collapse (f ≫ g).1, _⟩ _ x = _
    simp only [h]

/-- The action of a morphism of one-member families. -/
theorem familyFunctor_map_single {M N : Mfld.{0} n} (φ : M ⟶ N) :
    T.familyFunctor.map ((MfldOp.Fam.single n).map φ) =
      TypeProd.single.map (T.mfldFunctor.map φ) := by
  refine TypeProd.hom_ext rfl fun (j : Fin 1) (x : ∀ i, some i = some j → T.obj M) => ?_
  have : T2Space M := M.2.1
  have : T2Space N := N.2.1
  have : LocallyCompactSpace M := M.2.locallyCompactSpace
  let f : MfldOp.Fam.singleObj M ⟶ MfldOp.Fam.singleObj N := (MfldOp.Fam.single n).map φ
  have h : (⟨familyCollapse f, continuous_familyCollapse f⟩ :
      C(OnePoint (MfldOp.Fam.singleObj N).total, _)).comp (memberIncl (fun _ : Fin 1 => N) j) =
      (memberIncl (fun _ : Fin 1 => M) j).comp
        ⟨collapse φ.1, continuous_collapse (isOpenEmbedding_hom φ)⟩ := by
    refine DFunLike.coe_injective (onePoint_ext (familyCollapse_infty f) ?_ fun y z => ?_)
    · exact congrArg (memberIncl (fun _ : Fin 1 => (M : Type)) j) (collapse_infty φ.1)
    · obtain ⟨i, m⟩ := z
      obtain rfl : i = j := Subsingleton.elim _ _
      have hi := @sigma_mk_injective (Fin 1) (fun _ => (M : Type)) i
      have h' : collapse φ.1 y = m ↔ (y : OnePoint N) = φ.1 m := collapse_eq_coe_iff φ.2.injective
      refine (familyCollapse_eq_coe_iff f).trans (Iff.trans ?_
        (h'.symm.trans (Option.map_injective hi).eq_iff.symm))
      rw [OnePoint.coe_eq_coe, eq_comm]
      exact Sum.inl_injective.eq_iff.trans
        (@sigma_mk_injective (Fin 1) (fun _ => (N : Type)) i).eq_iff
  have hz := congrFun (T.restrict_glue (fun _ : Fin 1 => (M : Type))
    (TypeProd.extend (X := fun _ : Fin 1 => T.obj M) some j x)) j
  refine ((T.pull_comp _ (familyCollapse_infty f) (memberIncl (fun _ => N) j) rfl _).symm.trans
    (T.pull_congr h _ _)).trans ((T.pull_comp (memberIncl (fun _ => M) j) rfl
      ⟨collapse φ.1, continuous_collapse (isOpenEmbedding_hom φ)⟩ (collapse_infty _) _).trans
      (congrArg _ (hz.trans (TypeProd.extend_of_eq x rfl))))

/-- On one-member families the functor of an invariant at infinity is the functor on manifolds. -/
theorem single_comp_familyFunctor :
    MfldOp.Fam.single n ⋙ T.familyFunctor = T.mfldFunctor ⋙ TypeProd.single :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ => heq_of_eq (T.familyFunctor_map_single φ)

section Push

variable {X Y : MfldOp.Fam.{0} n}

/-- The morphism to the disjoint unions of the members along a map of pointed sets acts by
gluing. -/
theorem restrict_familyMap_pushHom {l : ℕ} (α : Fin X.1 → Option (Fin l))
    (x : ∀ i, T.obj (X.2 i)) (j : Fin l) (i : {i : Fin X.1 // α i = some j}) :
    T.restrict (fun i : {i : Fin X.1 // α i = some j} => X.2 i)
      (T.familyMap (MfldOp.Fam.pushHom X α) x j) i = x i := by
  let f := MfldOp.Fam.pushHom X α
  let a : C(OnePoint (X.2 i), OnePoint (Σ i : {i : Fin X.1 // α i = some j}, X.2 i)) :=
    memberIncl (fun i : {i : Fin X.1 // α i = some j} => X.2 i) i
  let b : C(OnePoint (Σ i : {i : Fin X.1 // α i = some j}, X.2 i),
    OnePoint (MfldOp.Fam.push X α).total) := memberIncl (fun j => (MfldOp.Fam.push X α).2 j) j
  let c : C(OnePoint (MfldOp.Fam.push X α).total, OnePoint X.total) :=
    ⟨familyCollapse f, continuous_familyCollapse f⟩
  have h : c.comp (b.comp a) = memberIncl (fun i => X.2 i) i := by
    refine ContinuousMap.ext fun p => ?_
    induction p using OnePoint.rec with
    | infty => exact familyCollapse_infty f
    | coe m =>
      exact (familyCollapse_eq_coe_iff f).2 (MfldOp.Fam.pushHom_map_apply X α i.2 m)
  have hba : (b.comp a) ∞ = ∞ := rfl
  refine ((congrArg (T.pull a rfl) (T.pull_comp c (familyCollapse_infty f) b rfl _).symm).trans
    ((T.pull_comp (c.comp b) (familyCollapse_infty f) a rfl _).symm.trans
      (T.pull_congr h _ _))).trans (congrFun (T.restrict_glue (fun i => X.2 i) x) i)

omit T in
/-- A morphism of families of manifolds whose edge is coCartesian is the morphism to the disjoint
unions of the members along its index map, followed by a homotopy equivalence. -/
theorem exists_homotopyInverse (f : X ⟶ Y) (hf : IsCoCartesianEdge (MfldOp.proj n)
    ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    ∃ (g : MfldOp.Fam.push X f.1.1 ⟶ Y) (g' : Y ⟶ MfldOp.Fam.push X f.1.1),
      MfldOp.Fam.pushHom X f.1.1 ≫ g = f ∧ Joined (𝟙 _) (g ≫ g') ∧ Joined (𝟙 _) (g' ≫ g) := by
  let A := fullSubcomplex (SimplicialNerve (MfldOp.Fam.{0} n)) Set.univ
  have : IsIso A.ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ => Set.mem_univ _⟩, rfl⟩⟩
  have hpb : IsPullback A.ι (A.ι ≫ MfldOp.proj n) (MfldOp.proj n) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  have hf' := IsCoCartesianEdge.of_isPullback hpb
    (e := (⟨_, fun _ => Set.mem_univ _⟩ : (A : SSet.{1}) _⦋1⦌)) hf
  obtain ⟨g, g', γ₁, γ₂, hfac, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (MfldOp.Fam.indexFunctor n) (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (MfldOp.proj n)
      (fun _ _ => rfl) Set.univ (MfldOp.Fam.pushHom X f.1.1)
      (MfldOp.Fam.isStrictlyCoCartesian_pushHom X _) f (𝟙 _) (𝟙 _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _)
      (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hf'
  rw [MfldOp.Fam.homEquiv'_eq] at h₁ h₁' h₂ h₂'
  exact ⟨g, g', hfac, (exists_edge_toSSet_iff_joined (TopCat.of (_ ⟶ _)) _ _).1 ⟨γ₁, h₁, h₁'⟩,
    (exists_edge_toSSet_iff_joined (TopCat.of (_ ⟶ _)) _ _).1 ⟨γ₂, h₂, h₂'⟩⟩

omit T in
/-- The two ends of a path of morphisms of families have the same index map. -/
theorem index_eq_of_joined {f g : X ⟶ Y} (h : Joined f g) : f.1.1 = g.1.1 := by
  obtain ⟨γ⟩ := h
  have h := ((MfldOp.Fam.isLocallyConstant_hom_index X Y).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace 0 1
  simpa using h

/-- Gluing is surjective: every family of values on the disjoint unions of the members along a
map of pointed sets is glued from values on the members. -/
theorem surjective_familyMap_pushHom {l : ℕ} (α : Fin X.1 → Option (Fin l)) :
    Function.Surjective (T.familyMap (MfldOp.Fam.pushHom X α)) := by
  classical
  intro z
  let x : ∀ i, T.obj (X.2 i) := fun i => if h : ∃ j, α i = some j then
    T.restrict (fun i : {i : Fin X.1 // α i = some h.choose} => X.2 i) (z h.choose)
      ⟨i, h.choose_spec⟩ else 0
  refine ⟨x, funext fun j => ?_⟩
  refine (T.bijective_restrict fun i : {i : Fin X.1 // α i = some j} => X.2 i).injective
    (funext fun i => (T.restrict_familyMap_pushHom α x j i).trans ?_)
  obtain ⟨i, hi⟩ := i
  have h : ∃ j, α i = some j := ⟨j, hi⟩
  obtain rfl : j = h.choose := Option.some.inj (hi.symm.trans h.choose_spec)
  exact dif_pos h

/-- The functor of an invariant at infinity sends the morphisms of families whose edge is
coCartesian to morphisms whose edge is coCartesian. -/
theorem isCoCartesianEdge_familyFunctor_map (f : X ⟶ Y) (hf : IsCoCartesianEdge (MfldOp.proj n)
    ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    IsCoCartesianEdge TypeProd.proj (ComposableArrows.mk₁ (T.familyFunctor.map f)) := by
  classical
  obtain ⟨g, g', hfac, h, h'⟩ := exists_homotopyInverse f hf
  have hg : ∀ w, T.familyMap g' (T.familyMap g w) = w := fun w => by
    rw [← T.familyMap_comp, ← T.familyMap_eq_of_joined h, T.familyMap_id]
  have hg' : ∀ w, T.familyMap g (T.familyMap g' w) = w := fun w => by
    rw [← T.familyMap_comp, ← T.familyMap_eq_of_joined h', T.familyMap_id]
  have hM : ∀ x, T.familyMap f x =
      T.familyMap g (T.familyMap (MfldOp.Fam.pushHom X f.1.1) x) := fun x => by
    rw [← T.familyMap_comp, hfac]
  refine TypeProd.isCoCartesianEdge_ofTotal (T.isLocal_familyMap f) (fun j y => ?_)
    fun j x x' he i hij => ?_
  · obtain ⟨x, hx⟩ := T.surjective_familyMap_pushHom f.1.1
      (T.familyMap g' (Function.update (fun k => (0 : T.obj (Y.2 k))) j y))
    exact ⟨x, by rw [hM, hx, hg', Function.update_self]⟩
  · -- the index maps of the two morphisms are the identity at `j`
    have hj : g.1.1 j = some j := by
      have h := congrFun (congrArg (fun f : X ⟶ Y => f.1.1) hfac) i
      change (f.1.1 i).bind g.1.1 = f.1.1 i at h
      rwa [hij] at h
    have hk : ∀ k, g'.1.1 k = some j → k = j := fun k hk => by
      have h := congrFun (index_eq_of_joined h') k
      change some k = (g'.1.1 k).bind g.1.1 at h
      rw [hk] at h
      exact Option.some.inj (h.trans hj)
    have hp := T.isLocal_familyMap g' j (T.familyMap f x) (T.familyMap f x') fun k hk' => by
      obtain rfl := hk k hk'
      exact he
    rw [hM, hM, hg, hg] at hp
    rw [← T.restrict_familyMap_pushHom f.1.1 x j ⟨i, hij⟩,
      ← T.restrict_familyMap_pushHom f.1.1 x' j ⟨i, hij⟩, hp]

end Push

/-- The map of simplicial sets from `MfldOp n` to the nerve of the finite families of types with
the cartesian product that is given by an invariant at infinity. -/
noncomputable def toNerve : MfldOp.{0} n ⟶ nerve TypeProd :=
  MfldOp.toNerve T.isConstantOnEdges_familyFunctor

/-- On a chain of embeddings of manifolds the map of an invariant at infinity is the chain of
one-member families of its values. -/
theorem toNerve_app_ofNerve (d : SimplexCategoryᵒᵖ) (x : (nerve (Mfld.{0} n)).obj d) :
    T.toNerve.app d ((MfldOp.ofNerve n).app d x) = x ⋙ T.mfldFunctor ⋙ TypeProd.single := by
  change CoherentNerve.toNerveApp T.isConstantOnEdges_familyFunctor d.unop.len
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ (x ⋙ MfldOp.Fam.single n))) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor]
  exact congrArg (fun G => (show ComposableArrows (Mfld.{0} n) d.unop.len from x) ⋙ G)
    T.single_comp_familyFunctor

/-- On manifolds and embeddings the map of an invariant at infinity is the nerve of its functor,
followed by the functor to one-member families. -/
theorem ofNerve_comp_toNerve :
    MfldOp.ofNerve n ≫ T.toNerve = nerveMap (T.mfldFunctor ⋙ TypeProd.single) := by
  ext d x
  exact T.toNerve_app_ofNerve d x

/-- The map of an invariant at infinity sends the vertex of a manifold to the family with its
value as only member. -/
theorem toNerve_app_pt (M : Mfld.{0} n) :
    T.toNerve.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj (T.obj M)) :=
  (T.toNerve_app_ofNerve _ _).trans (ComposableArrows.ext₀ rfl)

/-- The map of an invariant at infinity is a symmetric monoidal functor from finitary manifolds
with disjoint union to sets with the cartesian product. -/
theorem isSymMonFunctor_toNerve :
    IsSymMonFunctor (MfldOp.proj n) TypeProd.proj T.toNerve := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : MfldOp.Fam.{0} n) (f : X ⟶ Y), e =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  have h : T.toNerve.app (op ⦋1⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ (T.familyFunctor.map f) :=
    CoherentNerve.toNerveApp_ofNerve_mk₁ T.isConstantOnEdges_familyFunctor f
  exact h.symm ▸ T.isCoCartesianEdge_familyFunctor_map f he

end InfinityTheory

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
