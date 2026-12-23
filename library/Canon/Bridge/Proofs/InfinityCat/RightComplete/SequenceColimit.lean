import Canon.Bridge.Proofs.Export.Higher.RightAnodyne
import Canon.Bridge.Proofs.InfinityCat.NerveCone.CylinderBridge
import Canon.Bridge.Proofs.InfinityCat.RightComplete.ColimitLegs
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.Proofs.SequentialLegs
import Canon.Lemmas.InfinityCat.RightComplete.Cover
import Canon.Lemmas.InfinityCat.RightComplete.Restriction
import Canon.Lemmas.InfinityCat.RightComplete.TelescopeCocone

/-!
# Colimits of towers of covers

A tower of covers on the integers extends to a tower with a last term that is a colimit cone.
On adjacent integers the colimit is a fibrant replacement of the telescope, into which each term
maps isomorphically on cohomology in its degrees; the inclusion of adjacent integers is inner
anodyne, so this is the colimit of the whole tower.

## Main results

* `InfinityCat.RightCompleteness.exists_colimitTower`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory CochainComplex.HomComplex EnrichedDGCategory

noncomputable section

namespace InfinityCat.RightCompleteness

section Shape

/-- An integer as an index below the top. -/
def toBelow : Level.{w} ⥤ KanExtension.Below.{w, w} isLevel top.{w} where
  obj k := CostructuredArrow.mk (Y := (⟨idx k.down, fun e =>
      WithTop.coe_ne_top (congrArg ULift.down e)⟩ : ObjectProperty.FullSubcategory isLevel.{w}))
    (homOfLE (ULift.up_le.2 le_top))
  map h := CostructuredArrow.homMk (ObjectProperty.homMk (levelIncl.map h)) (Subsingleton.elim _ _)
  map_id _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
  map_comp _ _ := CostructuredArrow.hom_ext _ _
    (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))

/-- The integer of an index below the top. -/
def ofBelow : KanExtension.Below.{w, w} isLevel top.{w} ⥤ Level.{w} where
  obj a := levelOfNeTop a.left.obj a.left.property
  map {a b} f := homOfLE (ULift.up_le.2 (WithTop.coe_le_coe.1 (by
    rw [WithTop.coe_untop, WithTop.coe_untop]
    exact ULift.down_le.2 (leOfHom f.left.hom))))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- An index below the top is that of its integer. -/
theorem toBelow_obj_ofBelow (a : KanExtension.Below.{w, w} isLevel top.{w}) :
    toBelow.obj (ofBelow.obj a) = a := by
  obtain ⟨⟨i, hi⟩, ⟨⟨⟩⟩, f⟩ := a
  obtain ⟨_ | j⟩ := i
  · exact absurd rfl hi
  · rfl

/-- Morphisms below the top are unique. -/
theorem subsingleton_hom_below (a b : KanExtension.Below.{w, w} isLevel top.{w}) :
    Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩

/-- The indices below the top are the integers. -/
theorem ofBelow_toBelow : ofBelow.{w} ⋙ toBelow = 𝟭 _ :=
  CategoryTheory.Functor.ext toBelow_obj_ofBelow fun _ _ _ =>
    (subsingleton_hom_below _ _).elim _ _

/-- The integers are the indices below the top. -/
theorem toBelow_ofBelow : toBelow.{w} ⋙ ofBelow = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- Morphisms of the cone of the integers over the top are unique. -/
theorem subsingleton_hom_join (x y : Join (KanExtension.Below.{w, w} isLevel top.{w}) (Fin 1)) :
    Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => ?_⟩
  cases f with
  | left a b f => cases g with | left a b g => exact congrArg _ ((subsingleton_hom_below a b).elim f g)
  | right a b f => cases g with | right a b g => exact congrArg _ (Subsingleton.elim f g)
  | edge a b => cases g with | edge a b => rfl

/-- The place of an index in the cone of the integers over the top. -/
def conePosition (a : Index.{w}) : Join (KanExtension.Below.{w, w} isLevel top.{w}) (Fin 1) :=
  match a with
  | ⟨some k⟩ => .left (toBelow.obj ⟨k⟩)
  | ⟨none⟩ => .right 0

/-- The cone of the integers over the top is the indices. -/
def indexToCone : Index.{w} ⥤ Join (KanExtension.Below.{w, w} isLevel top.{w}) (Fin 1) where
  obj := conePosition
  map {a b} h := match a, b, h with
    | ⟨some _⟩, ⟨some _⟩, h => (Join.inclLeft _ _).map
        (toBelow.map (homOfLE (ULift.up_le.2 (WithTop.coe_le_coe.1 (ULift.down_le.2 (leOfHom h))))))
    | ⟨some k⟩, ⟨none⟩, _ => Join.edge (toBelow.obj ⟨k⟩) (0 : Fin 1)
    | ⟨none⟩, ⟨none⟩, _ => 𝟙 _
    | ⟨none⟩, ⟨some l⟩, h => absurd
        (ULift.down_le.2 (leOfHom h) : (⊤ : WithTop ℤ) ≤ (l : WithTop ℤ)) (WithTop.not_top_le_coe l)
  map_id _ := (subsingleton_hom_join _ _).elim _ _
  map_comp _ _ := (subsingleton_hom_join _ _).elim _ _

/-- Going to the indices and back is the identity of the cone. -/
theorem topCone_indexToCone : topCone.{w} ⋙ indexToCone = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun _ _ _ => (subsingleton_hom_join _ _).elim _ _
  rcases x with a | j
  · rw [← toBelow_obj_ofBelow a]
    rfl
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- The integers lie in the left part. -/
theorem levelIncl_indexToCone :
    levelIncl.{w} ⋙ indexToCone = toBelow ⋙ Join.inclLeft _ (Fin 1) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => (subsingleton_hom_join _ _).elim _ _

/-- The inclusion of the adjacent integers is right anodyne. -/
theorem rightAnodyne_adjacentChains :
    SSet.rightAnodyne (adjacentChains.{w}).ι := by
  refine fun _ _ p hp => innerAnodyne_adjacentChains.{w} p ?_
  rintro _ _ _ hf
  simp only [SSet.innerHornInclusions_eq_iSup, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i, h₀, -⟩⟩ := hf
  exact hp _ i h₀

end Shape

/-- The cylinder on the cone starts at the left part. -/
theorem ι₀_cylinder {K : Type u} [Category.{v} K] :
    ι₀ ≫ NerveCone.cylinder K = nerveMap (Join.inclLeft K (Fin 1)) := by
  ext ⟨⟨d⟩⟩ σ
  exact (congrArg (fun Φ : K × Fin (0 + 1) ⥤ Join K (Fin (0 + 1)) ↦
    ((σ : ComposableArrows K d).prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K ⟶ Δ[0]).app _ σ))).toFunctor ⋙ Φ :
        ComposableArrows _ d)) (NerveCone.zeroSect_topIncl_foldFirst (K := K) (r := 0))).trans rfl

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The chain map of the edge of a chain map is that map. -/
theorem edgeChainMap_of_eq {x : DGNerve.Simplex ℤ (ChainComplex A ℤ) 1} {M N : ChainComplex A ℤ}
    (φ : reindexUp A M ⟶ reindexUp A N) (h : x = DGNerve.chainEdge φ) (h₀ : M = x.obj 0)
    (h₁ : x.obj 1 = N) :
    eqToHom (congrArg (reindexUp A) h₀) ≫ edgeChainMap x ≫
      eqToHom (congrArg (reindexUp A) h₁) = φ := by
  subst h
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact Cocycle.homOf_ofHom_eq_self φ

/-- An edge is invertible on cohomology when its chain map is. -/
theorem isIso_homologyAt_of_edge {a b : (derivedInfinityCategory A) _⦋0⦌} (e : Edge a b)
    {M N : ChainComplex A ℤ} (φ : reindexUp A M ⟶ reindexUp A N)
    (he : e.edge.1 = DGNerve.chainEdge φ) (i : ℤ)
    (h : IsIso (HomologicalComplex.homologyMap φ i)) :
    IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated)) := by
  obtain rfl : M = derivedUnderlying A a :=
    ((congrArg (derivedUnderlying A) e.src_eq.symm).trans
      (show derivedUnderlying A ((derivedInfinityCategory A).δ 1 e.edge) = M from
        congrArg (fun z : DGNerve.Simplex ℤ (ChainComplex A ℤ) 1 => z.obj 0) he)).symm
  obtain rfl : N = derivedUnderlying A b :=
    ((congrArg (derivedUnderlying A) e.tgt_eq.symm).trans
      (show derivedUnderlying A ((derivedInfinityCategory A).δ 0 e.edge) = N from
        congrArg (fun z : DGNerve.Simplex ℤ (ChainComplex A ℤ) 1 => z.obj 1) he)).symm
  exact (isIso_homologyAt_iff e he i).2 h

/-- The vertices of a tower on the integers are connective in their degrees. -/
theorem connective_of_isLevelTower {G₀ : nerve Level.{max u v} ⟶ derivedInfinityCategory A}
    (hG₀ : IsLevelTower (Cover A) G₀) (j : ℤ) :
    G₀.app (op ⦋0⦌) (nerveEquiv.symm (⟨j⟩ : Level.{max u v})) ∈ connectiveTo A j := by
  refine Eq.mpr (congrArg (· ∈ connectiveTo A j) ?_) (hG₀ j j le_rfl).1
  have h : (nerve Level.{max u v}).δ 1
      (ComposableArrows.mk₁ (homOfLE (le_refl (⟨j⟩ : Level.{max u v})))) =
        nerveEquiv.symm (⟨j⟩ : Level.{max u v}) := ComposableArrows.ext₀ rfl
  rw [← h]
  exact NatTrans.naturality_apply G₀ _ _

variable [IsGrothendieckAbelian.{w} A]

/-- **A tower of covers extends by its colimit.** -/
theorem exists_colimitTower (G₀ : nerve Level.{max u v} ⟶ derivedInfinityCategory A)
    (hG₀ : IsLevelTower (Cover A) G₀) :
    ∃ G : nerve Index.{max u v} ⟶ derivedInfinityCategory A, nerveMap levelIncl ≫ G = G₀ ∧
      IsCoverTower (Cover A) G ∧
        IsColimitCocone (NerveCone.cylinder _ ≫ nerveMap topCone ≫ G)
          (G.app (op ⦋0⦌) (nerveEquiv.symm top)) := by
  let p : (adjacentChains.{max u v} : SSet.{max u v}) ⟶ derivedInfinityCategory A :=
    adjacentChains.ι ≫ G₀
  let q := p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
    {x | IsFibrantComplex A (x.obj 0)}).ι
  obtain ⟨c, hc, hleg⟩ := exists_telescopeCocone.{w} q {M | IsFibrantComplex A M}
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} (A := A)
  have := (hη (apexComplex.{w} q)).1
  have := (hη (apexComplex.{w} q)).2
  obtain ⟨h, x, hp, hh, -, hedge⟩ := exists_isColimitCocone_legs c hc
    (R.obj (apexComplex.{w} q)).2 (η.app (apexComplex.{w} q))
  -- the terms and steps
  have hzero : ∀ j i : ℤ, j < i → IsZero ((reindexUp A (termAt q j)).homology i) := fun j i hi => by
    have h := connective_of_isLevelTower hG₀ j
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      ((CochainComplex.isLE_iff _ _).1 h i hi)
  have hstep : ∀ j i : ℤ, i ≤ j →
      IsIso (HomologicalComplex.homologyMap (sequenceStep q j) i) := fun j i hi => by
    let e : Edge (p.app _ (levelVertex j)) (p.app _ (levelVertex (j + 1))) :=
      Edge.mk (p.app _ (levelEdge j))
        ((NatTrans.naturality_apply p _ _).symm.trans
          (congrArg (p.app _) (Subtype.ext (ComposableArrows.ext₀ rfl))))
        ((NatTrans.naturality_apply p _ _).symm.trans
          (congrArg (p.app _) (Subtype.ext (ComposableArrows.ext₀ rfl))))
    obtain ⟨φ, hφ⟩ := DerivedHo.exists_eq_chainEdge e
    rw [show sequenceStep q j = φ from
      edgeChainMap_of_eq (x := q.app (op ⦋1⦌) (levelEdge j)) φ hφ (obj_app q (levelEdge j) 0).symm
        (obj_app q (levelEdge j) 1)]
    refine (isIso_homologyAt_iff e hφ i).1 (((cover_iff j e).1 ?_).2 i hi)
    exact hG₀ j (j + 1) (by omega)
  have hiso : ∀ i k : ℤ, i ≤ k → IsIso (HomologicalComplex.homologyMap
      (vertexLeg.{w} q k ≫ (ChainComplex.cochainComplexEquivalence A).functor.map
        (η.app (apexComplex.{w} q))) i) := fun i k hk => by
    have := isIso_homologyMap_toTelescope.{w} (sequenceStep q) (fun i' _ j hj => hzero j i' hj)
      (fun i' _ j hj => hstep j i' hj) hk
    have := (quasiIso_cochainComplexEquivalence_functor_map_iff
      (η.app (apexComplex.{w} q))).2 inferInstance
    rw [vertexLeg, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    infer_instance
  -- extension to all integers and to the shape below the top
  have hR := rightAnodyne_adjacentChains.{max u v}
  obtain ⟨kL, kL₀, kL₁, kLh⟩ :=
    exists_cylinder_extension_rightAnodyne adjacentChains.ι hR G₀ hp hh.choose
  have hkL : IsColimitCocone kL x := by
    rwa [← Export.isColimitCocone_precomp_iff kL₁ _ hR, kLh]
  let kK := nerveMap ofBelow ▷ Δ[1] ≫ kL
  have kK₁ : ι₁ ≫ kK = SSet.const x := by rw [ι₁_comp_assoc, kL₁, comp_const]
  have kK₀ : ι₀ ≫ kK = nerveMap ofBelow ≫ G₀ := by rw [ι₀_comp_assoc, kL₀]
  have hinv : nerveMap toBelow.{max u v} ≫ nerveMap ofBelow = 𝟙 _ := by
    rw [show nerveMap toBelow.{max u v} ≫ nerveMap ofBelow = nerveMap (toBelow ⋙ ofBelow) from rfl,
      toBelow_ofBelow]
    rfl
  have : IsIso (nerveMap toBelow.{max u v}) :=
    ⟨nerveMap ofBelow, hinv, by
      rw [show nerveMap ofBelow.{max u v} ≫ nerveMap toBelow = nerveMap (ofBelow ⋙ toBelow) from rfl,
        ofBelow_toBelow]
      rfl⟩
  have hkK : IsColimitCocone kK x := by
    rw [← Export.isColimitCocone_precomp_iff kK₁ (nerveMap toBelow)
      (MorphismProperty.of_isIso _ _), ← comp_whiskerRight_assoc, hinv, id_whiskerRight,
      Category.id_comp]
    exact hkL
  obtain ⟨F, hF₀, hFx, hF⟩ := NerveCone.exists_cone kK x kK₁
  have hFc : IsColimitCocone (NerveCone.cylinder _ ≫ F) x := by
    simpa using hF (𝟙 (derivedInfinityCategory A)) (by simpa using hkK)
  have hG : nerveMap topCone.{max u v} ≫ nerveMap indexToCone ≫ F = F := by
    rw [← Category.assoc, show nerveMap topCone.{max u v} ≫ nerveMap indexToCone =
      nerveMap (topCone ⋙ indexToCone) from rfl, topCone_indexToCone]
    rfl
  have hG' : nerveMap levelIncl.{max u v} ≫ nerveMap indexToCone ≫ F = G₀ := by
    rw [← Category.assoc, show nerveMap levelIncl.{max u v} ≫ nerveMap indexToCone =
      nerveMap (levelIncl ⋙ indexToCone) from rfl, levelIncl_indexToCone,
      show nerveMap (toBelow.{max u v} ⋙ Join.inclLeft _ (Fin 1)) =
        nerveMap toBelow ≫ nerveMap (Join.inclLeft _ (Fin 1)) from rfl, Category.assoc,
      hF₀, kK₀, reassoc_of% hinv]
  refine ⟨nerveMap indexToCone ≫ F, hG', ⟨?_, fun k => ?_⟩, ?_⟩
  · intro k l hkl
    refine Eq.mpr (congrArg (Cover A k) ?_) (hG₀ k l hkl)
    rw [edgeValue, ← hG']
    exact congrArg ((nerveMap indexToCone ≫ F).app _)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  swap
  · rw [hG, show (nerveMap indexToCone ≫ F).app (op ⦋0⦌) (nerveEquiv.symm top.{max u v}) = x from
      (congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hFx]
    exact hFc
  -- the edge to the apex
  have c₀ : ι₀ ≫ NerveCone.cylinder _ ≫ F = nerveMap ofBelow ≫ G₀ := by
    rw [← Category.assoc, ι₀_cylinder, hF₀, kK₀]
  have c₁ : ι₁ ≫ NerveCone.cylinder _ ≫ F = SSet.const x := by
    rw [← Category.assoc, NerveCone.ι₁_cylinder, const_comp, hFx]
  obtain ⟨t, ht, hlegs⟩ := exists_isIso_legs hkK kK₀ kK₁ hFc c₀ c₁
  let v₀ : (nerve (KanExtension.Below.{max u v, max u v} isLevel top.{max u v})) _⦋0⦌ :=
    nerveEquiv.symm (toBelow.obj ⟨k⟩)
  let e := (MapEdge.component _ c₀ c₁ v₀).ofEq rfl (const_app_vertex x v₀)
  have hedge' : edgeValue (nerveMap indexToCone ≫ F)
      (show idx k ≤ top from ULift.up_le.2 le_top) = e.edge :=
    congrArg (F.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((subsingleton_hom_join _ _).elim _ _))
  rw [hedge', cover_iff]
  refine ⟨Eq.mpr (congrArg (· ∈ connectiveTo A k) ?_) (connective_of_isLevelTower hG₀ k),
    fun i hi => ?_⟩
  · exact congrArg (G₀.app _) (ComposableArrows.ext₀ rfl)
  rw [← hlegs v₀, Functor.map_comp]
  have : IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk
      ((MapEdge.component kK kK₀ kK₁ v₀).ofEq rfl (const_app_vertex x v₀)).toTruncated)) := by
    refine isIso_homologyAt_of_edge _ (vertexLeg.{w} q k ≫
      (ChainComplex.cochainComplexEquivalence A).functor.map (η.app (apexComplex.{w} q))) ?_ i
      (hiso i k hi)
    refine Eq.trans (congrArg Subtype.val ?_) (hedge (levelVertex k) (vertexLeg.{w} q k) (hleg k))
    rw [← kLh]
    refine congrArg (kL.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · rfl
  infer_instance

end InfinityCat.RightCompleteness

end
