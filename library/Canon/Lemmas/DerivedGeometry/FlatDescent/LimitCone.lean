import Canon.Lemmas.DerivedGeometry.FlatDescent.LimitConeLift
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModules
import Canon.Lemmas.InfinityCat.ConeRestriction

/-!
# Cones of single modules with quasi-isomorphic cone of the value are limit cones

A cone of single modules over a category `Q`, read as a coherent diagram of modules on an
equivalent small category with an initial object adjoined, is a limit cone over the algebras if
the cone of its value at the initial object is a quasi-isomorphism.

## Main results

* `DerivedGeometry.isLimitCone_of_quasiIso`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.ConeCylinder
  SimplicialCategory CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q] {n : ℕ}

/-- A point of the join misses a level. -/
theorem mk₀_mem_joinFaces {p : WithInitial Q × Fin (n + 2)}
    (hp : ComposableArrows.mk₀ p ∈ (join Q (n + 1)).obj (op ⦋0⦌)) :
    ComposableArrows.mk₀ p ∈ (joinFaces Q n).obj (op ⦋0⦌) := by
  refine ⟨?_, hp⟩
  by_cases h : p.2 = 0
  · exact ⟨Fin.last (n + 1), fun _ e => Nat.succ_ne_zero n
      (congrArg Fin.val ((congrArg Prod.snd e).symm.trans h))⟩
  · exact ⟨0, fun _ e => h (congrArg Prod.snd e)⟩

/-- The faces of the join, in its boundary. -/
noncomputable def toJoinBoundary (Q : Type (u + 1)) [Category.{u + 1} Q] (n : ℕ) :
    (joinFaces Q n : SSet.{u + 1}) ⟶ (joinBoundary Q (n + 1) : SSet.{u + 1}) :=
  Subcomplex.lift (Subcomplex.homOfLE (inf_le_right : joinFaces Q n ≤ join Q (n + 1))) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2.1)

/-- Being a single module means lying over the constant one-point set. -/
theorem mem_singleModules_iff {r : ℕ} (S : (moduleFamily k).obj (op ⦋r⦌)) :
    S ∈ (singleModules k).obj (op ⦋r⦌) ↔
      (moduleFamilyToNFin k).app (op ⦋r⦌) S =
        NFin.{u + 1}.map (SimplexCategory.const ⦋r⦌ ⦋0⦌ 0).op (NFin.pt 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
    rw [← hf, Subsingleton.elim f (SimplexCategory.const ⦋r⦌ ⦋0⦌ 0)]
  · exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, h.symm⟩

/-- A single module has one position. -/
theorem card_of_mem_singleModules {r : ℕ} (S : (moduleFamily k).obj (op ⦋r⦌))
    (hS : S ∈ (singleModules k).obj (op ⦋r⦌)) (i : Level.{u} r) :
    (show SemifreeTuple k from (show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} r))
      (moduleTuples k).Obj from S).obj ⟨i⟩).index.card = 1 :=
  congrArg (fun F : ComposableArrows FinPtd.{u + 1} r => (F.obj i.down).card)
    ((mem_singleModules_iff S).1 hS)

/-- A simplex of the algebras at equal simplices has equal values. -/
theorem sigma_map_of_eq {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] {r : ℕ}
    {S S' : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} r)) C} (h : S = S')
    {i j : Level.{u} r} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    (⟨_, _, (S.map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, (S'.map ⟨i⟩ ⟨j⟩).app d s⟩ := by
  subst h
  rfl

/-- A cone of single modules whose cone of the value at the initial object is a quasi-isomorphism
is a limit cone over the algebras. -/
theorem isLimitCone_of_quasiIso [Algebra ℚ k] {P₀ : Type u} [Category.{u} P₀] (e' : Q ⥤ P₀)
    (u' : P₀ ⥤ Q) (h : e' ⋙ u' = 𝟭 Q)
    (c : nerve (WithInitial Q) ⟶ (singleModules k : SSet.{u + 1}))
    (D : ModuleDiagram k (WithInitial P₀))
    (hD : ∀ {r : ℕ} (x : ComposableArrows (WithInitial P₀) r),
      D.simplex x = (c.app (op ⦋r⦌) (x ⋙ WithInitial.map u')).1)
    (hΦ : IsQuasiIsoAtVertices D.complex.apexConeMap) :
    IsLimitCone (singleModulesProj k) c := by
  classical
  intro n σ τ w hlast
  let σ' : (joinFaces Q n : SSet.{u + 1}) ⟶ SimplicialNerve (moduleTuples k).Obj :=
    toJoinBoundary Q n ≫ σ ≫ (singleModules k).ι
  have hσ' : ∀ {r : ℕ} (x : (joinFaces Q n).obj (op ⦋r⦌)),
      (σ'.app _ x : (moduleFamily k).obj (op ⦋r⦌)) ∈ (singleModules k).obj (op ⦋r⦌) := fun x =>
    (σ.app _ ((toJoinBoundary Q n).app _ x)).2
  let obj : WithInitial Q × Fin (n + 2) → (moduleTuples k).Obj := fun p =>
    if hp : ComposableArrows.mk₀ p ∈ (joinFaces Q n).obj (op ⦋0⦌) then
      EnrichedFunctor.obj (σ'.app (op ⦋0⦌) ⟨_, hp⟩) ⟨⟨0⟩⟩
    else D.tuple .star
  have hobj : ∀ {r : ℕ} (x : (joinFaces Q n).obj (op ⦋r⦌)) (i : Level.{u} r),
      EnrichedFunctor.obj (σ'.app (op ⦋r⦌) x) ⟨i⟩ =
        obj ((x.1 : ComposableArrows _ r).obj i.down) := fun {r} x i => by
    have hmk : ((joinFaces Q n : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x).1 =
        ComposableArrows.mk₀ ((x.1 : ComposableArrows _ r).obj i.down) :=
      ComposableArrows.ext₀ rfl
    have hp : ComposableArrows.mk₀ ((x.1 : ComposableArrows _ r).obj i.down) ∈
        (joinFaces Q n).obj (op ⦋0⦌) :=
      hmk ▸ (joinFaces Q n).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x.2
    refine Eq.trans ?_ (dif_pos hp).symm
    refine ((congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
      (moduleTuples k).Obj => S.obj ⟨⟨0⟩⟩) (NatTrans.naturality_apply σ'
        (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x))).symm.trans ?_
    exact congrArg (fun y => EnrichedFunctor.obj (σ'.app (op ⦋0⦌) y) ⟨⟨0⟩⟩) (Subtype.ext hmk)
  have hw : ∀ {r : ℕ} (x : (joinFaces Q n).obj (op ⦋r⦌)),
      (mapOfEnriched (moduleTuplesToAlgebras k)).app _ (σ'.app _ x) =
        τ.app _ ⟨x.1, x.2.2⟩ := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app w _) ((toJoinBoundary Q n).app _ x)
  have hobjT : ∀ {r : ℕ} (x : (join Q (n + 1)).obj (op ⦋r⦌)) (i : Level.{u} r),
      EnrichedFunctor.obj (τ.app (op ⦋r⦌) x) ⟨i⟩ =
        (moduleTuplesToAlgebras k).obj (obj ((x.1 : ComposableArrows _ r).obj i.down)) :=
    fun {r} x i => by
    let x₀ := (join Q (n + 1) : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x
    have hmk : x₀.1 = ComposableArrows.mk₀ ((x.1 : ComposableArrows _ r).obj i.down) :=
      ComposableArrows.ext₀ rfl
    let y : (joinFaces Q n).obj (op ⦋0⦌) := ⟨_, mk₀_mem_joinFaces (hmk ▸ x₀.2)⟩
    refine Eq.trans ?_ (congrArg (moduleTuplesToAlgebras k).obj (hobj y ⟨0⟩))
    refine ((congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
      (semifreeAlgebras k).Obj => S.obj ⟨⟨0⟩⟩) (NatTrans.naturality_apply τ
        (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x))).symm.trans ?_
    refine (congrArg (fun z => EnrichedFunctor.obj (τ.app (op ⦋0⦌) z) ⟨⟨0⟩⟩)
      (show x₀ = ⟨y.1, y.2.2⟩ from Subtype.ext hmk)).trans ?_
    exact congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
      (semifreeAlgebras k).Obj => S.obj ⟨⟨0⟩⟩) (hw y).symm
  let S : JoinLiftData u' D n :=
    { obj := obj
      card_obj := fun p => by
        by_cases hp : ComposableArrows.mk₀ p ∈ (joinFaces Q n).obj (op ⦋0⦌)
        · rw [show obj p = _ from dif_pos hp]
          exact card_of_mem_singleModules _ (hσ' _) _
        · rw [show obj p = _ from dif_neg hp]
          exact D.card_tuple _
      fam := Family.ofMap σ' hobj
      fam_ne_none := fun x i j d s => indexHom_sCast_ne_none _ _ _
        (indexHom_ne_none_of_toNFin _ ((mem_singleModules_iff _).1 (hσ' x)) s)
      alg := Family.ofMap τ hobjT
      map_fam := fun x i j d s => eq_of_sigma_eq
        ((sigma_map_app_congr _ (mk_sCast _ _ _)).trans
          ((sigma_map_of_eq (hw x) s).trans (mk_sCast _ _ _).symm))
      fam_lastSlice := fun {r} y i j d s => by
        refine (mk_sCast _ _ _).trans (Eq.trans ?_ (mk_sCast _ _ _).symm)
        refine sigma_map_of_eq ?_ s
        refine Eq.trans ?_ (hD y).symm
        rw [← hlast]
        rfl }
  obtain ⟨G, hG, hGT, hGne⟩ := S.exists_lift e' h hΦ
  have hrange : Subfunctor.range G.toMap ≤ singleModules k := by
    rintro d _ ⟨x, rfl⟩
    refine (mem_singleModules_iff (r := d.unop.len) _).2 (toNFin_eq_of_indexHom_ne_none _
      (fun i => S.card_obj _) fun i j e s => ?_)
    exact hGne (r := d.unop.len) x i j e s
  refine ⟨Subcomplex.lift G.toMap hrange, (cancel_mono (singleModules k).ι).1 ?_, ?_⟩
  · ext d x
    refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
    refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj e))
      (hG d.unop.len x.1 x.2 i.as j.as e s)).trans ?_
    exact (mk_sCast _ _ _).trans (sigma_map_of_eq rfl s)
  · refine Eq.trans ?_ ((G.image (moduleTuplesToAlgebras k)).toMap_eq τ fun x i j e s =>
      (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj e))
        (hGT x i j e s)).trans (mk_sCast _ _ _))
    rw [Family.toMap_image]
    rfl

end DerivedGeometry
