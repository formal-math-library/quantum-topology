import Canon.Lemmas.ComplementaryLemmas.LaxMonoid.Determined
import Canon.Lemmas.SSet.NerveOp

/-!
# The 2-opposite of a preordered monoid

Reversing the 2-morphisms of the 2-category of a preordered monoid `N` gives the 2-category of the
monoid `N` with the reversed order. The lax functors between two (∞,2)-categories only depend on the
(∞,2)-categories up to isomorphism.

## Main definitions

* `ComplementaryLemmas.twoOpMonoidIso`: the 2-opposite of the 2-category of a preordered monoid.
* `ComplementaryLemmas.laxMapCongr`: the lax functors between isomorphic (∞,2)-categories.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open SimplicialObject OrderDual InfinityCat.Monadicity AdditionalLemmas FurtherTheory.InertLifts

namespace ComplementaryLemmas

noncomputable section

section Monoid

variable (N : Type u) [Monoid N] [Preorder N]

/-- The chains of elements of the monoid with the reversed order. -/
def monoidChainDual (n : ℕ) : (MonoidChain N n)ᵒᵈ ≃o MonoidChain Nᵒᵈ n where
  toFun c := ⟨fun i j => toDual ((ofDual c).1 i j), (ofDual c).2⟩
  invFun c := toDual ⟨fun i j => ofDual (c.1 i j), c.2⟩
  map_rel_iff' := Iff.rfl

/-- The 2-opposite of the 2-category of a preordered monoid is that of the monoid with the reversed
order. -/
def twoOpMonoidIso : twoOpFunctor.obj (monoidChainNerve N) ≅ monoidChainNerve Nᵒᵈ :=
  NatIso.ofComponents (fun n => SSet.nerveOpIso (MonoidChain N n.unop.len) ≪≫
    { hom := nerveMap (monoidChainDual N n.unop.len).monotone.functor
      inv := nerveMap (monoidChainDual N n.unop.len).symm.monotone.functor }) fun θ => by
    ext
    rfl

variable {N}

/-- The 1-morphism of an element of a preordered monoid in the 2-opposite. -/
def opVertex (a : N) : ((twoOpFunctor.obj (monoidChainNerve N)) _⦋1⦌) _⦋0⦌ :=
  SSet.opObjEquiv.symm (monoidChainNerve.vertex (MonoidChain.ofList [a] 1))

/-- The 1-morphism of an element in the 2-opposite is its 1-morphism for the reversed order. -/
theorem twoOpMonoidIso_opVertex (a : N) :
    ((twoOpMonoidIso N).hom.app (op ⦋1⦌)).app (op ⦋0⦌) (opVertex a) =
      monoidChainNerve.vertex (MonoidChain.ofList [toDual a] 1) :=
  nerveEquiv.injective (MonoidChain.ext_one ((MonoidChain.ofList_one_entry a).trans
    (MonoidChain.ofList_one_entry (toDual a)).symm))

end Monoid

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S S' T T' : SimplicialObject SSet.{u}}

/-- The maps `S^♮ ⟶ S'^♮` and `S'^♮ ⟶ S^♮` of an isomorphism are inverse to each other. -/
@[reassoc]
theorem totalSpace_map_hom_inv (e : S ≅ S') : totalSpace.map e.hom ≫ totalSpace.map e.inv = 𝟙 _ :=
  congrArg totalSpace.map e.hom_inv_id

/-- The map `S^♮ ⟶ S'^♮` of an isomorphism preserves coCartesian edges. -/
theorem isCoCartesianEdge_totalSpace_map (e : S ≅ S') {x : (totalSpace S) _⦋1⦌}
    (hx : InfinityCat.IsCoCartesianEdge (totalSpace.proj S) x) :
    InfinityCat.IsCoCartesianEdge (totalSpace.proj S') ((totalSpace.map e.hom).app _ x) := by
  have : IsIso (totalSpace.map e.inv) :=
    ⟨_, totalSpace_map_hom_inv e.symm, totalSpace_map_hom_inv e⟩
  have sq : IsPullback (totalSpace.map e.inv) (totalSpace.proj S') (totalSpace.proj S) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  refine InfinityCat.IsCoCartesianEdge.of_isPullback sq ?_
  exact (congrArg (fun f => f.app _ x) (totalSpace_map_hom_inv e)).symm ▸ hx

/-- The lax functor that a lax functor gives between isomorphic (∞,2)-categories. -/
def laxMapOfIso (e : S ≅ S') (f : T ≅ T') (F : DeltaMap W S T) : DeltaMap W S' T' :=
  ⟨totalSpace.map e.inv ≫ F.hom ≫ totalSpace.map f.hom,
    congrArg (totalSpace.map e.inv ≫ ·) F.hom_proj, fun _ hW hx => (isCocartesianEdge_iff _ _).2
      (isCoCartesianEdge_totalSpace_map f ((isCocartesianEdge_iff _ _).1 (F.preserves _ hW
        ((isCocartesianEdge_iff _ _).2 (isCoCartesianEdge_totalSpace_map e.symm
          ((isCocartesianEdge_iff _ _).1 hx))))))⟩

/-- Going to isomorphic (∞,2)-categories and back. -/
theorem laxMapOfIso_symm (e : S ≅ S') (f : T ≅ T') (F : DeltaMap W S T) :
    laxMapOfIso e.symm f.symm (laxMapOfIso e f F) = F := Subtype.ext (by
  change totalSpace.map e.hom ≫ (totalSpace.map e.inv ≫ F.hom ≫ totalSpace.map f.hom) ≫
    totalSpace.map f.inv = F.hom
  simp [totalSpace_map_hom_inv, totalSpace_map_hom_inv_assoc])

/-- The lax functors between two (∞,2)-categories only depend on them up to isomorphism. -/
def laxMapCongr (e : S ≅ S') (f : T ≅ T') : DeltaMap W S T ≃ DeltaMap W S' T' where
  toFun := laxMapOfIso e f
  invFun := laxMapOfIso e.symm f.symm
  left_inv := laxMapOfIso_symm e f
  right_inv := laxMapOfIso_symm e.symm f.symm

/-- The functors of a lax functor between isomorphic (∞,2)-categories. -/
theorem laxMapOfIso_app (e : S ≅ S') (f : T ≅ T') (F : DeltaMap W S T) (n : SimplexCategoryᵒᵖ) :
    (laxMapOfIso e f F).app n = e.inv.app n ≫ F.app n ≫ f.hom.app n := by
  let c := ComposableArrows.mk₀ (AsSmall.up.{0, 0, u}.obj n)
  have h₁ := chainCell_comp (Functor.whiskerLeft AsSmall.down.{0, 0, u} e.inv)
    (h := F.hom ≫ totalSpace.map f.hom) F.hom_proj (laxMapOfIso e f F).hom_proj rfl c
  have h₂ := pushLast_nerveMapNat (Functor.whiskerLeft AsSmall.down.{0, 0, u} f.hom)
    (SSet.yonedaEquiv.symm c) (snd _ _) (chainPush (AsSmall.down ⋙ S) c ≫ F.hom)
    (congrArg (chainPush (AsSmall.down ⋙ S) c ≫ ·) F.hom_proj)
    (congrArg (chainPush (AsSmall.down ⋙ S) c ≫ ·) F.hom_proj)
  refine (congrArg (atVertex (S'.obj n) 0 ≫ ·) h₁).trans ?_
  refine (atVertex_whiskerRight_assoc _ _ _).trans (congrArg (e.inv.app n ≫ ·) ?_)
  exact congrArg (atVertex (S.obj n) 0 ≫ ·) h₂

/-- The values of a lax functor, read off from those of the one that it gives between isomorphic
(∞,2)-categories. -/
theorem app_eq_of_laxMapOfIso (e : S ≅ S') (f : T ≅ T') (F : DeltaMap W S T)
    {n k : SimplexCategoryᵒᵖ} {x : (S.obj n).obj k} {y : (T.obj n).obj k} {x' : (S'.obj n).obj k}
    {y' : (T'.obj n).obj k} (hx : (e.hom.app n).app k x = x') (hy : (f.hom.app n).app k y = y')
    (h : ((laxMapOfIso e f F).app n).app k x' = y') : (F.app n).app k x = y := by
  have hF : F.app n = e.hom.app n ≫ (laxMapOfIso e f F).app n ≫ f.inv.app n := by
    simp [laxMapOfIso_app]
  generalize (laxMapOfIso e f F).app n = g at h hF
  subst hx hy
  rw [hF]
  refine (congrArg ((f.inv.app n).app k) h).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app f.hom_inv_id n) k) y

end

end ComplementaryLemmas
