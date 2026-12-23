/-
Families doubled by two endofunctors and folded back.
-/
import Canon.Lemmas.InfinityCat.DisjointUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.FamilyNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Tensor
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Selections

/-!
# Doubled families

Let two endofunctors of a topological category with underlying sets have natural maps to the
identity that exhibit every object as the disjoint union of its two values.  A family doubles to
the family of all these values, which projects onto either and folds to the family itself by
coCartesian maps.  So the identity of the operadic nerve is the tensor product of the two maps.

See more: Lurie, *Higher algebra*, 2.1.1.23 and 3.2.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.doubledFamilies`
* `FieldTheoryResults.DefectTriple.isTensor_of_parts`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.OperadicNerve ChainFactorization Topology

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- An object with one isomorphic part is its disjoint union. -/
theorem isDisjointUnion_of_unique
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {ι : Type}
    [Unique ι] {M : ι → C} {S : C} (inc : ∀ i, M i ⟶ S) [∀ i, IsIso (inc i)] :
    IsDisjointUnion U M S inc := by
  have hb : ∀ i, Function.Bijective (U.map (inc i)) := fun i =>
    (isIso_iff_bijective _).1 inferInstance
  refine ⟨fun i => (hb i).1, fun i j h => absurd (Subsingleton.elim i j) h,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨default, (hb default).2 x⟩, fun Z => ?_,
    fun Z f _ _ => ⟨inv (inc default) ≫ f default, fun i => ?_⟩⟩
  · refine Function.LeftInverse.isEmbedding (f := fun f : ∀ i, M i ⟶ Z => inv (inc default) ≫
      f default) (fun g => IsIso.inv_hom_id_assoc _ g) ?_ ?_
    · exact (hC S (M default) Z).comp ((continuous_const (y := inv (inc default))).prodMk
        (continuous_apply (A := fun i => M i ⟶ Z) default))
    · exact continuous_pi fun i => (hC _ _ _).comp
        ((continuous_const (y := inc i)).prodMk continuous_id)
  · obtain rfl : i = default := Subsingleton.elim _ _
    exact IsIso.hom_inv_id_assoc _ _

/-- A disjoint union is one of the renamed parts. -/
theorem isDisjointUnion_of_renamed {ι ι' : Type} (e : ι' ≃ ι) {M : ι → C} {S : C}
    {inc : ∀ i, M i ⟶ S} (h : IsDisjointUnion U M S inc) {M' : ι' → C}
    (hM : ∀ i, M' i = M (e i)) {inc' : ∀ i, M' i ⟶ S}
    (hinc : ∀ i, inc' i = eqToHom (hM i) ≫ inc (e i)) : IsDisjointUnion U M' S inc' := by
  obtain rfl : M' = fun i => M (e i) := funext hM
  obtain rfl : inc' = fun i => inc (e i) :=
    funext fun i => (hinc i).trans (Category.id_comp _)
  exact isDisjointUnion_reindex e h

/-- The copy of a point of two copies. -/
def blockCopy {n : ℕ} (m : Fin (2 * n)) : Fin 2 :=
  (finProdFinEquiv.symm m).1

/-- The point of which a point of two copies is a copy. -/
def blockPoint {n : ℕ} (m : Fin (2 * n)) : Fin n :=
  (finProdFinEquiv.symm m).2

/-- The copy of a point in a given copy. -/
theorem blockCopy_block {n : ℕ} (k : Fin 2) (i : Fin n) :
    blockCopy (finProdFinEquiv (k, i)) = k :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k, i))

/-- The point of a point in a given copy. -/
theorem blockPoint_block {n : ℕ} (k : Fin 2) (i : Fin n) :
    blockPoint (finProdFinEquiv (k, i)) = i :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, i))

/-- Two ways to send a member into members agree when they differ by renaming the target. -/
theorem component_inr_ext {X Y : Fam U hC} {i : Fin X.1} {j j' : Fin Y.1} (h : j = j')
    {f : X.2 i ⟶ Y.2 j} {f' : X.2 i ⟶ Y.2 j'} (hf : f ≫ eqToHom (congrArg Y.2 h) = f') :
    (Sum.inr ⟨j, f⟩ : Fam.Component X Y i) = Sum.inr ⟨j', f'⟩ := by
  subst h
  rw [← hf, eqToHom_refl, Category.comp_id]

variable {side : Fin 2 → C ⥤ C} (hside : ∀ k, KeepsDisjoint U U (side k))
  (hinj : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f))
  {X Y Z : Fam U hC}

variable (side) in
/-- The values of the two functors at the members, as one family. -/
abbrev doubledObj (X : Fam U hC) : Fam U hC :=
  ⟨2 * X.1, fun m => (side (blockCopy m)).obj (X.2 (blockPoint m))⟩

variable (side) in
/-- The member of a doubled family in a copy. -/
theorem doubledObj_block (X : Fam U hC) (k : Fin 2) (i : Fin X.1) :
    (side k).obj (X.2 i) = (doubledObj side X).2 (finProdFinEquiv (k, i)) :=
  congrArg₂ (fun l j => (side l).obj (X.2 j)) (blockCopy_block k i).symm (blockPoint_block k i).symm

variable (side) in
/-- A morphism of families on the member in a copy. -/
def doubledComponent (F : X ⟶ Y) (m : Fin (2 * X.1)) :
    Fam.Component (doubledObj side X) (doubledObj side Y) m :=
  Sum.map id (fun p => ⟨finProdFinEquiv (blockCopy m, p.1),
    (side (blockCopy m)).map p.2 ≫ eqToHom (doubledObj_block side Y (blockCopy m) p.1)⟩)
    (F.1 (blockPoint m))

/-- A discarded member is discarded in both copies. -/
theorem doubledComponent_block_inl (F : X ⟶ Y) (k : Fin 2) {i : Fin X.1} {c : PUnit.{u + 1}}
    (hF : F.1 i = Sum.inl c) :
    doubledComponent side F (finProdFinEquiv (k, i)) = Sum.inl PUnit.unit := by
  have key : ∀ m : Fin (2 * X.1), blockPoint m = i →
      doubledComponent side F m = Sum.inl PUnit.unit := fun m hi => by
    subst hi
    unfold doubledComponent
    rw [hF]
    rfl
  exact key _ (blockPoint_block k i)

/-- A member sent into a member is sent so in its copy. -/
theorem doubledComponent_block_inr (F : X ⟶ Y) (k : Fin 2) {i : Fin X.1} {j : Fin Y.1}
    {f : X.2 i ⟶ Y.2 j} (hF : F.1 i = Sum.inr ⟨j, f⟩) :
    doubledComponent side F (finProdFinEquiv (k, i)) = Sum.inr ⟨finProdFinEquiv (k, j),
      eqToHom (doubledObj_block side X k i).symm ≫
        (side k).map f ≫ eqToHom (doubledObj_block side Y k j)⟩ := by
  have key : ∀ (m : Fin (2 * X.1)) (hk : blockCopy m = k) (hi : blockPoint m = i),
      doubledComponent side F m = Sum.inr ⟨finProdFinEquiv (k, j),
        eqToHom (show (doubledObj side X).2 m = (side k).obj (X.2 i) from
          congrArg₂ (fun l l' => (side l).obj (X.2 l')) hk hi) ≫
          (side k).map f ≫ eqToHom (doubledObj_block side Y k j)⟩ := fun m hk hi => by
    subst hk hi
    unfold doubledComponent
    rw [hF]
    exact component_inr_ext (X := doubledObj side X) (Y := doubledObj side Y) rfl (by simp)
  exact key _ (blockCopy_block k i) (blockPoint_block k i)

include hside hinj in
/-- The doubled morphism is one of families. -/
theorem isHom_doubledComponent (F : X ⟶ Y) :
    Fam.IsHom (X := doubledObj side X) (Y := doubledObj side Y) (doubledComponent side F) := by
  refine ⟨fun m j g _ => hinj g, fun m m' j g g' hne h h' => ?_⟩
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective m
  obtain ⟨⟨k', i'⟩, rfl⟩ := finProdFinEquiv.surjective m'
  rcases hF : F.1 i with c | ⟨l, f⟩
  · rw [doubledComponent_block_inl F k hF] at h
    exact absurd h Sum.inl_ne_inr
  rcases hF' : F.1 i' with c | ⟨l', f'⟩
  · rw [doubledComponent_block_inl F k' hF'] at h'
    exact absurd h' Sum.inl_ne_inr
  rw [doubledComponent_block_inr F k hF] at h
  rw [doubledComponent_block_inr F k' hF'] at h'
  obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
  obtain ⟨hj, hg'⟩ := Sigma.mk.inj (Sum.inr.inj h')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hj)
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  have hd : Disjoint (Set.range (U.map ((side k').map f)))
      (Set.range (U.map ((side k').map f'))) :=
    (hside k').2 f f' (F.2.2 i i' l' f f' (fun e => hne (congrArg _ (congrArg (Prod.mk k') e)))
      hF hF')
  simp only [range_map_comp', Set.range_eq_univ.2
    ((isIso_iff_bijective (U.map (eqToHom _))).1 inferInstance).2, Set.image_univ] at hd ⊢
  exact (Set.disjoint_image_iff (hinj _)).2 hd

variable (U hC) in
/-- Doubling of families by two functors. -/
def doubledFamilies : Fam U hC ⥤ Fam U hC where
  obj := doubledObj side
  map F := ⟨doubledComponent side F, isHom_doubledComponent hside hinj F⟩
  map_id X := Subtype.ext <| funext fun m => by
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective m
    refine (doubledComponent_block_inr (side := side) (𝟙 X) k
      (show (𝟙 X : X ⟶ X).1 i = Sum.inr ⟨i, 𝟙 _⟩ from rfl)).trans ?_
    exact component_inr_ext (X := doubledObj side X) (Y := doubledObj side X) rfl (by simp)
  map_comp {X Y Z} F H := Subtype.ext <| funext fun m => by
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective m
    change doubledComponent side (F ≫ H) _ =
      Fam.compComponent (doubledComponent side F _) (doubledComponent side H)
    rcases hF : F.1 i with c | ⟨j, f⟩
    · rw [doubledComponent_block_inl F k hF, doubledComponent_block_inl (F ≫ H) k
        (c := PUnit.unit) (by rw [Fam.comp_apply, hF]; rfl)]
      rfl
    · rw [doubledComponent_block_inr F k hF]
      rcases hH : H.1 j with c | ⟨l, g⟩
      · rw [doubledComponent_block_inl (F ≫ H) k (c := c)
          (by rw [Fam.comp_apply, hF]; exact Fam.compComponent_inr_of_eq_inl f hH)]
        exact (Fam.compComponent_inr_of_eq_inl _ (doubledComponent_block_inl H k hH)).symm
      · rw [doubledComponent_block_inr (F ≫ H) k
          (by rw [Fam.comp_apply, hF]; exact Fam.compComponent_inr_of_eq_inr f hH)]
        refine Eq.trans ?_ (Fam.compComponent_inr_of_eq_inr _
          (doubledComponent_block_inr H k hH)).symm
        exact component_inr_ext (X := doubledObj side X) (Y := doubledObj side Z) rfl (by simp)

/-- The index map of a doubled morphism is the doubled index map. -/
theorem index_doubledFamilies (F : X ⟶ Y) :
    Fam.Hom.index ((doubledFamilies U hC hside hinj).map F) =
      FinPtd.double.map (X := FinPtd.of.{u + 1} X.1) (Y := FinPtd.of Y.1) (Fam.Hom.index F) := by
  funext m
  change Sum.elim (fun _ => none) (fun p => some p.1) (doubledComponent side F m) =
    Option.map (fun j => finProdFinEquiv (blockCopy m, j))
      (Sum.elim (fun _ => none) (fun p => some p.1) (F.1 (blockPoint m)))
  unfold doubledComponent
  rcases F.1 (blockPoint m) with c | ⟨j, f⟩ <;> rfl

/-- Doubling is continuous. -/
theorem isContinuousOnHoms_doubledFamilies
    (hcont : ∀ k (a b : C), Continuous fun f : a ⟶ b => (side k).map f) :
    IsContinuousOnHoms (doubledFamilies U hC hside hinj) := fun X Y => by
  refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
  refine Continuous.comp (continuous_id.sumMap (continuous_sigma fun j => ?_))
    ((continuous_apply _).comp continuous_subtype_val)
  exact (continuous_sigmaMk (σ := fun l => (doubledObj side X).2 m ⟶ (doubledObj side Y).2 l)
    (i := finProdFinEquiv (blockCopy m, j))).comp
      ((hC _ _ _).comp ((hcont (blockCopy m) (X.2 (blockPoint m)) (Y.2 j)).prodMk
        (continuous_const (y := eqToHom (doubledObj_block side Y (blockCopy m) j)))))

section Projection

variable (k : Fin 2)

/-- The projection of a doubled family on one copy. -/
def doubledProjection (X : Fam U hC) :
    doubledObj side X ⟶ familyObj (U' := U) (hC' := hC) (side k) X :=
  ⟨fun m => if h : blockCopy m = k then
      Sum.inr ⟨blockPoint m, eqToHom (congrArg (fun l => (side l).obj (X.2 (blockPoint m))) h)⟩
    else Sum.inl PUnit.unit,
    fun m j g h => by
      dsimp only at h
      split_ifs at h with hm
      obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq hg
      exact ((isIso_iff_bijective (U.map (eqToHom _))).1 (Functor.map_isIso U _)).1,
    fun m m' j g g' hne h h' => by
      dsimp only at h h'
      split_ifs at h with hm
      split_ifs at h' with hm'
      exact absurd (finProdFinEquiv.symm.injective (Prod.ext (hm.trans hm'.symm :)
        ((congrArg Sigma.fst (Sum.inr.inj h)).trans
          (congrArg Sigma.fst (Sum.inr.inj h')).symm :))) hne⟩

/-- The projection keeps the points of its copy. -/
theorem doubledProjection_block (X : Fam U hC) (i : Fin X.1) :
    (doubledProjection (side := side) k X).1 (finProdFinEquiv (k, i)) =
      Sum.inr ⟨i, eqToHom (doubledObj_block side X k i).symm⟩ :=
  (dif_pos (blockCopy_block k i)).trans (component_inr_ext
    (X := doubledObj side X) (Y := familyObj (U' := U) (hC' := hC) (side k) X)
    (blockPoint_block k i) (eqToHom_trans _ _))

/-- The projection discards the other copy. -/
theorem doubledProjection_block_of_ne (X : Fam U hC) {l : Fin 2} (h : l ≠ k) (i : Fin X.1) :
    (doubledProjection (side := side) k X).1 (finProdFinEquiv (l, i)) = Sum.inl PUnit.unit :=
  dif_neg ((blockCopy_block l i).trans_ne h)

/-- The projections are natural. -/
def doubledProjectionNat :
    doubledFamilies U hC hside hinj ⟶ familyFunctor (hC' := hC) (hside k) where
  app := doubledProjection k
  naturality X Y F := Subtype.ext <| funext fun m => by
    obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective m
    change Fam.compComponent (doubledComponent side F _) (doubledProjection k Y).1 =
      Fam.compComponent ((doubledProjection k X).1 _)
        ((familyFunctor (hC' := hC) (hside k)).map F).1
    by_cases hl : l = k
    · subst hl
      rw [doubledProjection_block l X i]
      rcases hF : F.1 i with c | ⟨j, f⟩
      · rw [doubledComponent_block_inl F l hF]
        refine Eq.symm (Fam.compComponent_inr_of_eq_inl _ ?_)
        change componentMap (side l) (F.1 _) = _
        rw [hF]
        rfl
      · rw [doubledComponent_block_inr F l hF]
        refine (Fam.compComponent_inr_of_eq_inr _ (doubledProjection_block l Y j)).trans ?_
        refine Eq.trans ?_ (Fam.compComponent_inr_of_eq_inr _ (show componentMap (side l) (F.1 _) =
          Sum.inr ⟨j, (side l).map f⟩ by rw [hF]; rfl)).symm
        refine component_inr_ext (X := doubledObj side X)
          (Y := familyObj (U' := U) (hC' := hC) (side l) Y) rfl ?_
        refine (Category.comp_id _).trans ?_
        refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
        exact congrArg (_ ≫ ·)
          ((congrArg ((side l).map f ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))
    · rw [doubledProjection_block_of_ne k X hl]
      rcases hF : F.1 i with c | ⟨j, f⟩
      · rw [doubledComponent_block_inl F l hF]
        rfl
      · rw [doubledComponent_block_inr F l hF]
        exact Fam.compComponent_inr_of_eq_inl _ (doubledProjection_block_of_ne k Y hl j)

/-- The index map of a projection is the projection of indices. -/
theorem index_doubledProjection (X : Fam U hC) :
    Fam.Hom.index (doubledProjection (side := side) k X) =
      (copyProj.{u + 1} k).app (FinPtd.of X.1) := by
  funext m
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective m
  refine Eq.trans ?_ (copyProj_app_block (n := FinPtd.of.{u + 1} X.1) k l i).symm
  change Sum.elim _ _ ((doubledProjection (side := side) k X).1 _) = _
  by_cases hl : l = k
  · subst hl
    rw [doubledProjection_block l X i, if_pos rfl]
    rfl
  · rw [doubledProjection_block_of_ne k X hl, if_neg hl]
    rfl

/-- The projections push forward. -/
theorem isCoCartesianEdge_doubledProjection (X : Fam U hC) :
    IsCoCartesianEdge (proj U hC) (edge (doubledProjection (side := side) k X)) := by
  have hidx : ∀ m j, Fam.Hom.index (doubledProjection (side := side) k X) m = some j ↔
      m = finProdFinEquiv (k, j) := fun m j => by
    obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective m
    rw [congrFun (index_doubledProjection k X) _]
    refine Iff.trans (Eq.congr_left (copyProj_app_block (n := FinPtd.of.{u + 1} X.1) k l i)) ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · split_ifs at h with hl
      exact congrArg finProdFinEquiv (Prod.ext hl (Option.some.inj h))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      exact if_pos rfl
  refine isCoCartesianEdge_edge_of_isDisjointUnion _
    (fun j i => eqToHom ?_) (fun j i => ?_) fun j => ?_
  · rw [(hidx i.1 j).1 i.2]
    exact (doubledObj_block side X k j).symm
  · obtain ⟨m, hm⟩ := i
    obtain rfl := (hidx m j).1 hm
    exact doubledProjection_block k X j
  · let _ : Unique {m : Fin (2 * X.1) //
        Fam.Hom.index (doubledProjection (side := side) k X) m = some j} :=
      { default := ⟨_, (hidx _ j).2 rfl⟩
        uniq := fun i => Subtype.ext ((hidx i.1 j).1 i.2) }
    exact isDisjointUnion_of_unique hC _

end Projection

section Fold

variable {incl : ∀ k, side k ⟶ 𝟭 C}
  (hdisj : ∀ a, IsDisjointUnion U (fun k => (side k).obj a) a fun k => (incl k).app a)

/-- The folding component at a point of a copy. -/
theorem foldComponent_block (X : Fam U hC) (k : Fin 2) (i : Fin X.1) :
    (Sum.inr ⟨blockPoint (finProdFinEquiv (k, i)),
      (incl (blockCopy (finProdFinEquiv (k, i)))).app _⟩ :
        Fam.Component (doubledObj side X) X (finProdFinEquiv (k, i))) =
      Sum.inr ⟨i, eqToHom (doubledObj_block side X k i).symm ≫ (incl k).app (X.2 i)⟩ := by
  have key : ∀ (k' : Fin 2) (i' : Fin X.1) (hk : k' = k) (hi : i' = i),
      (incl k').app (X.2 i') ≫ eqToHom (congrArg X.2 hi) =
        eqToHom (congrArg₂ (fun l l' => (side l).obj (X.2 l')) hk hi) ≫ (incl k).app (X.2 i) := by
    rintro k' i' rfl rfl
    simp
  exact component_inr_ext (X := doubledObj side X) (blockPoint_block k i)
    (key _ _ (blockCopy_block k i) (blockPoint_block k i))

include hdisj hinj in
/-- The folding of a doubled family is a morphism of families. -/
theorem isHom_doubledFold (X : Fam U hC) :
    Fam.IsHom (X := doubledObj side X) (Y := X) fun m =>
      Sum.inr ⟨blockPoint m, (incl (blockCopy m)).app _⟩ := by
  refine ⟨fun m j g _ => hinj g, fun m m' j g g' hne h h' => ?_⟩
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective m
  obtain ⟨⟨k', i'⟩, rfl⟩ := finProdFinEquiv.surjective m'
  dsimp only at h h'
  rw [foldComponent_block X k i] at h
  rw [foldComponent_block X k' i'] at h'
  obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
  obtain ⟨rfl, hg'⟩ := Sigma.mk.inj (Sum.inr.inj h')
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  simp only [range_map_comp', Set.range_eq_univ.2
    ((isIso_iff_bijective (U.map (eqToHom _))).1 inferInstance).2, Set.image_univ]
  exact (hdisj _).2.1 fun e => hne (congrArg (fun l => finProdFinEquiv (l, i')) e)

/-- The folding of doubled families is natural. -/
def doubledFoldNat : doubledFamilies U hC hside hinj ⟶ 𝟭 (Fam U hC) where
  app X := ⟨_, isHom_doubledFold hinj hdisj X⟩
  naturality X Y F := Subtype.ext <| funext fun m => by
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective m
    change Fam.compComponent (doubledComponent side F _) (fun m => Sum.inr
        ⟨blockPoint m, (incl (blockCopy m)).app _⟩) =
      Fam.compComponent (Y := X) (Sum.inr
        ⟨blockPoint (finProdFinEquiv (k, i)),
          (incl (blockCopy (finProdFinEquiv (k, i)))).app _⟩) F.1
    rw [foldComponent_block X k i]
    rcases hF : F.1 i with c | ⟨j, f⟩
    · rw [doubledComponent_block_inl F k hF]
      exact (Fam.compComponent_inr_of_eq_inl _ hF).symm
    · rw [doubledComponent_block_inr F k hF]
      refine (Fam.compComponent_inr_of_eq_inr _ (foldComponent_block Y k j)).trans ?_
      refine Eq.trans ?_ (Fam.compComponent_inr_of_eq_inr _ hF).symm
      exact component_inr_ext (X := doubledObj side X) rfl (by simp)

/-- Folding pushes forward. -/
theorem isCoCartesianEdge_doubledFold (X : Fam U hC) :
    IsCoCartesianEdge (proj U hC) (edge ((doubledFoldNat hside hinj hdisj).app X)) := by
  refine isCoCartesianEdge_edge_of_isDisjointUnion _
    (fun j i => eqToHom (congrArg (fun l => (side (blockCopy i.1)).obj (X.2 l))
      (Option.some.inj i.2)) ≫ (incl (blockCopy i.1)).app (X.2 j)) (fun j i => ?_) fun j => ?_
  · obtain ⟨m, hm⟩ := i
    obtain rfl : blockPoint m = j := Option.some.inj hm
    exact component_inr_ext (X := doubledObj side X) rfl
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · let e : {m : Fin (2 * X.1) //
        Fam.Hom.index ((doubledFoldNat hside hinj hdisj).app X) m = some j} ≃ Fin 2 :=
      { toFun := fun i => blockCopy i.1
        invFun := fun k => ⟨finProdFinEquiv (k, j), congrArg some (blockPoint_block k j)⟩
        left_inv := fun i => Subtype.ext (by
          obtain ⟨m, hm⟩ := i
          obtain rfl : blockPoint m = j := Option.some.inj hm
          exact finProdFinEquiv.apply_symm_apply m)
        right_inv := fun k => blockCopy_block k j }
    exact isDisjointUnion_of_renamed e (hdisj (X.2 j)) _ fun i => rfl

include hside hinj hdisj in
/-- **The identity of the nerve is the tensor product of the maps of the two functors.** -/
theorem isTensor_of_parts (hcont : ∀ k (a b : C), Continuous fun f : a ⟶ b => (side k).map f) :
    IsTensor (proj U hC) (proj U hC) (𝟙 (OperadicNerve U hC))
      (operadicNerveMap (hside 0) (hcont 0)) (operadicNerveMap (hside 1) (hcont 1)) := by
  have hD := isContinuousOnHoms_doubledFamilies (hC := hC) hside hinj hcont
  have hid : IsContinuousOnHoms (𝟭 (Fam U hC)) := fun _ _ => continuous_id
  have h₀ : famNerveMap hD ≫ proj U hC = proj U hC ≫ indexMap FinPtd.double :=
    famNerveMap_comp_proj hD fun {X Y} F => by
      rw [proj_app_edge, index_doubledFamilies]
      rfl
  have hS : ∀ k, famNerveMap (G := familyFunctor (hC' := hC) (hside k))
      (continuous_familyFunctor_map (hside k) (hcont k)) ≫ proj U hC =
        proj U hC ≫ indexMap (𝟭 FinPtd.{u + 1}) := fun k => by
    rw [indexMap_id, Category.comp_id]
    exact operadicNerveMap_comp_proj (hside k) (hcont k)
  have hp : ∀ k, IsPushforward (proj U hC) (proj U hC) (copyProj k) (famNerveMap hD)
      (operadicNerveMap (hside k) (hcont k)) := fun k =>
    isPushforward_famNerveHomotopy hD _ (doubledProjectionNat hside hinj k) _ h₀ (hS k)
      (fun X => (proj_app_edge _).trans (congrArg ComposableArrows.mk₁
        (index_doubledProjection k X)))
      (isCoCartesianEdge_doubledProjection k)
  refine ⟨famNerveMap hD, ⟨hp 0, hp 1⟩, ?_⟩
  rw [← famNerveMap_id hid]
  exact isPushforward_famNerveHomotopy hD hid (doubledFoldNat hside hinj hdisj) _ h₀
    (by rw [famNerveMap_id, Category.id_comp, indexMap_id, Category.comp_id])
    (fun X => proj_app_edge _) (isCoCartesianEdge_doubledFold hside hinj hdisj)

end Fold

end FieldTheoryResults.DefectTriple
