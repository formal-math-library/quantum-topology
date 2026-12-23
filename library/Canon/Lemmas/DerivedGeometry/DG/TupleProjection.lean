import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DG.TupleNerve
import Canon.Lemmas.DerivedGeometry.DGModule.TensorFamily
import Canon.Lemmas.InfinityCat.CoherentJointly
import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# The projections of tuples of modules to their members

A tuple of semifree modules over `R` maps over each `ρ^i` to its module at the position `i`, by
the projection; these maps are strictly coCartesian.  So the maps of tuples project to maps of
modules, and a map of tuples is the same as a family of maps of modules.

## Main definitions and results

* `DerivedGeometry.memberHom`: the map to the member, strictly coCartesian.
* `DerivedGeometry.memberFunctor`: the simplicial functor to the members, with
  `DerivedGeometry.isNatural_memberHom`.
* `DerivedGeometry.memberFunctor_jointly_injective`,
  `DerivedGeometry.exists_memberFunctor_eq`: maps of tuples are families of maps of modules.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (n : ℕ)
  (i : Fin n)

variable (M : Fin n → SemifreeModule R.1.obj)

/-- The projection to one member, at one level of forms. -/
noncomputable def memberLevel (d : SimplexCategoryᵒᵖ) :
    (tupleOn R n M).level d ⟶ (oneTuple R (M i)).level d where
  algHom := 𝟙 _
  indexHom := FinPtd.rho.{u} n i
  maps j := MultilinearMap.proj ((tupleOn R n M).level d).obj i _ (fibre_rho.{u} n i j)

/-- Followed by the projection to a member, a map gives that member. -/
lemma comp_memberLevel_maps {Z : ModuleTuple.{u} k} {d : SimplexCategoryᵒᵖ}
    (g : Z ⟶ (tupleOn R n M).level d) (j : Fin 1) (x : ∀ a, (Z.obj a).Homog) :
    ((g ≫ memberLevel R n i M d).maps j).toFun x = (g.maps i).toFun x := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps i).toFun x = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i', i'', hi, hi', h⟩
  have key : ∀ c, c ∈ fibre (g.indexHom ≫ FinPtd.rho.{u} n i : Z.index ⟶ FinPtd.of 1) j →
      g.indexHom c = some i := fun c hc => by
    have hc' : (g.indexHom c).bind (FinPtd.rho.{u} n i) = some j := mem_fibre.1 hc
    revert hc'
    rcases g.indexHom c with _ | y
    · intro h
      cases h
    · intro h
      refine congrArg some ?_
      by_contra hy
      have h' : FinPtd.rho.{u} n i y = some j := h
      rw [show FinPtd.rho.{u} n i y = none from if_neg hy] at h'
      cases h' 
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- The projection to one member, as a map of tuples. -/
noncomputable def memberHom :
    @Quiver.Hom (moduleTuples k).Obj _ (tupleOn R n M) (oneTuple R (M i)) :=
  ⟨{ app := memberLevel R n i M
     naturality := fun d d' f => by
       refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
         ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_
       refine (levelMap_comp_maps f (memberLevel R n i M d') j x).trans
         (Eq.trans ?_ (comp_levelMap_maps f (memberLevel R n i M d) j x).symm)
       rfl },
    fun d _ => Category.comp_id _⟩

/-- The projection to one member is strictly coCartesian. -/
theorem isStrictlyCoCartesianPair_memberHom :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (memberHom R n i M) :=
  isStrictlyCoCartesianPair_of_genTuple (memberHom R n i M)
    (fun d j => gensSingleEquiv ((tupleOn R n M).levelModule d) i (fibre_rho.{u} n i j))
    fun d j b => by
      have hg := genTuple_gensSingleEquiv ((tupleOn R n M).levelModule d) i (fibre_rho.{u} n i j) b
      refine DGModule.Homog.ext ?_ (congrArg DGModule.Homog.val hg :)
      refine (Finset.sum_congr (fibre_rho.{u} n i j) fun _ _ => rfl).trans
        ((Finset.sum_singleton _ i).trans ?_)
      exact congrArg DGModule.Homog.degree hg

variable {M} {M' : Fin n → SemifreeModule R.1.obj} {d : SimplexCategoryᵒᵖ}

/-- A simplex of maps of modules is the projection of a simplex of maps of tuples. -/
def IsMember (x : ((tuplesOver R n).hom M M' : SSet.{u}).obj d)
    (y : ((semifreeModules R).hom (M i) (M' i) : SSet.{u}).obj d) : Prop :=
  CoherentNerve.sComp (C := (moduleTuples k).Obj) (CoherentNerve.constSimplex (memberHom R n i M) d)
      (((semifreeModulesIncl R).map (M i) (M' i)).app d y) =
    CoherentNerve.sComp (((tuplesOverIncl R n).map M M').app d x)
      (CoherentNerve.constSimplex (memberHom R n i M') d)

/-- Every simplex of maps of tuples has exactly one projection. -/
theorem existsUnique_isMember (x : ((tuplesOver R n).hom M M' : SSet.{u}).obj d) :
    ∃! y, IsMember R n i x y := by
  let X : (moduleTuples k).Obj := oneTuple R (M i)
  let Y : (moduleTuples k).Obj := oneTuple R (M' i)
  let z := CoherentNerve.sComp (((tuplesOverIncl R n).map M M').app d x)
    (CoherentNerve.constSimplex (memberHom R n i M') d)
  have hz : ((moduleTuplesToAlgebras k).map _ _).app d z =
      CoherentNerve.sComp (CoherentNerve.constSimplex
        ((CoherentNerve.underlying (moduleTuplesToAlgebras k)).map (memberHom R n i M)) d)
          (CoherentNerve.sId (C := (semifreeAlgebras k).Obj) R d) := by
    refine Subtype.ext (Functor.functorHom_ext fun e θ => ?_)
    change (x.1.app e θ).algHom ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    exact congrArg (· ≫ 𝟙 _) (x.2 e θ).1
  have hzv : CoherentNerve.vertexValue.{u, u + 1} (moduleTuplesToFinPtd k) z =
      (moduleTuplesToFinPtd k).map (memberHom R n i M) ≫
        𝟙 ((moduleTuplesToFinPtd k).obj X) := by
    refine (vertexValue_moduleTuplesToFinPtd z).trans ?_
    change (x.1.app d (𝟙 d)).indexHom ≫ FinPtd.rho.{u} n i = FinPtd.rho.{u} n i ≫ 𝟙 _
    exact (congrArg (· ≫ FinPtd.rho.{u} n i) (x.2 d (𝟙 d)).2).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨y, ⟨⟨hy, hyv⟩, hyz⟩, huniq⟩ :=
    isStrictlyCoCartesianPair_memberHom R n i M Y d z _ _ hz hzv
  have hy' : ∀ (e : SimplexCategoryᵒᵖ) (θ : d ⟶ e),
      (y.1.app e θ).algHom = 𝟙 ((tensorForms R.1).obj e) ∧
        (y.1.app e θ).indexHom = 𝟙 (FinPtd.of.{u} 1) := fun e θ => by
    refine ⟨congrArg (fun s => s.1.app e θ) hy, ?_⟩
    have h := indexHom_restrict k y.1 (𝟙 d) θ
    rw [Category.id_comp] at h
    exact h.trans ((vertexValue_moduleTuplesToFinPtd y).symm.trans hyv)
  refine ⟨⟨y.1, hy'⟩, hyz, fun y' hy'' => Subtype.ext ?_⟩
  show y'.1 = y.1
  exact congrArg (fun t : (sHom X Y).obj d => t.1) (huniq
    (((semifreeModulesIncl R).map _ _).app d y')
    ⟨⟨Subtype.ext (Functor.functorHom_ext fun e θ => (y'.2 e θ).1),
      (vertexValue_moduleTuplesToFinPtd _).trans (y'.2 d (𝟙 d)).2⟩, hy''⟩)

/-- The projection of a simplex of maps of tuples. -/
noncomputable def memberApp (x : ((tuplesOver R n).hom M M' : SSet.{u}).obj d) :
    ((semifreeModules R).hom (M i) (M' i) : SSet.{u}).obj d :=
  (existsUnique_isMember R n i x).exists.choose

/-- The projection of a simplex of maps commutes with the projections of tuples. -/
lemma isMember_memberApp (x : ((tuplesOver R n).hom M M' : SSet.{u}).obj d) :
    IsMember R n i x (memberApp R n i x) :=
  (existsUnique_isMember R n i x).exists.choose_spec

/-- The projection of a simplex of maps is the only one. -/
lemma memberApp_eq {x : ((tuplesOver R n).hom M M' : SSet.{u}).obj d}
    {y : ((semifreeModules R).hom (M i) (M' i) : SSet.{u}).obj d} (h : IsMember R n i x y) :
    memberApp R n i x = y :=
  (existsUnique_isMember R n i x).unique (isMember_memberApp R n i x) h

/-- Projections commute with the simplicial operators. -/
lemma isMember_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {x : ((tuplesOver R n).hom M M' : SSet.{u}).obj d}
    {y : ((semifreeModules R).hom (M i) (M' i) : SSet.{u}).obj d} (h : IsMember R n i x y) :
    IsMember R n i (((tuplesOver R n).hom M M' : SSet.{u}).map θ x)
      (((semifreeModules R).hom (M i) (M' i) : SSet.{u}).map θ y) :=
  (congrArg (fun z => CoherentNerve.sComp (C := (moduleTuples k).Obj) z
      (((semifreeModulesIncl R).map (M i) (M' i)).app d'
        (((semifreeModules R).hom (M i) (M' i) : SSet.{u}).map θ y)))
    (CoherentNerve.map_constSimplex (memberHom R n i M) θ).symm).trans
    ((CoherentNerve.sComp_map θ _ (((semifreeModulesIncl R).map (M i) (M' i)).app d y)).symm.trans
      ((congrArg (fun z => (sHom (C := (moduleTuples k).Obj) _ _).map θ z) h).trans
        ((CoherentNerve.sComp_map θ (((tuplesOverIncl R n).map M M').app d x) _).trans
          (congrArg (fun z => CoherentNerve.sComp (C := (moduleTuples k).Obj)
              (((tuplesOverIncl R n).map M M').app d'
                (((tuplesOver R n).hom M M' : SSet.{u}).map θ x)) z)
            (CoherentNerve.map_constSimplex (memberHom R n i M') θ)))))

/-- The projection of the identity is the identity. -/
lemma isMember_sId (M : (tuplesOver R n).Obj) (d : SimplexCategoryᵒᵖ) :
    IsMember R n i (CoherentNerve.sId M d)
      (CoherentNerve.sId (C := (semifreeModules R).Obj)
        ((show Fin n → SemifreeModule R.1.obj from M) i) d) :=
  (CoherentNerve.sComp_id _).trans (CoherentNerve.sId_comp _).symm

variable {M'' : Fin n → SemifreeModule R.1.obj}

/-- Projections commute with composition. -/
lemma isMember_sComp {x : ((tuplesOver R n).hom M M' : SSet.{u}).obj d}
    {x' : ((tuplesOver R n).hom M' M'' : SSet.{u}).obj d}
    {y : ((semifreeModules R).hom (M i) (M' i) : SSet.{u}).obj d}
    {y' : ((semifreeModules R).hom (M' i) (M'' i) : SSet.{u}).obj d}
    (h : IsMember R n i x y) (h' : IsMember R n i x' y') :
    IsMember R n i (CoherentNerve.sComp (C := (tuplesOver R n).Obj) x x')
      (CoherentNerve.sComp (C := (semifreeModules R).Obj) y y') := by
  let a : (sHom (C := (moduleTuples k).Obj) (tupleOn R n M) (tupleOn R n M')).obj d :=
    ((tuplesOverIncl R n).map M M').app d x
  let a' : (sHom (C := (moduleTuples k).Obj) (tupleOn R n M') (tupleOn R n M'')).obj d :=
    ((tuplesOverIncl R n).map M' M'').app d x'
  let c : (sHom (C := (moduleTuples k).Obj) (oneTuple R (M i)) (oneTuple R (M' i))).obj d :=
    ((semifreeModulesIncl R).map (M i) (M' i)).app d y
  let c' : (sHom (C := (moduleTuples k).Obj) (oneTuple R (M' i)) (oneTuple R (M'' i))).obj d :=
    ((semifreeModulesIncl R).map (M' i) (M'' i)).app d y'
  let e (N : Fin n → SemifreeModule R.1.obj) :
      (sHom (C := (moduleTuples k).Obj) (tupleOn R n N) (oneTuple R (N i))).obj d :=
    CoherentNerve.constSimplex (memberHom R n i N) d
  have h₁ : CoherentNerve.sComp (e M) c = CoherentNerve.sComp a (e M') := h
  have h₂ : CoherentNerve.sComp (e M') c' = CoherentNerve.sComp a' (e M'') := h'
  have key : CoherentNerve.sComp (e M) (CoherentNerve.sComp c c') =
      CoherentNerve.sComp (CoherentNerve.sComp a a') (e M'') :=
    (CoherentNerve.sComp_assoc (e M) c c').symm.trans
      ((congrArg (fun z => CoherentNerve.sComp z c') h₁).trans
        ((CoherentNerve.sComp_assoc a (e M') c').trans
          ((congrArg (CoherentNerve.sComp a) h₂).trans
            (CoherentNerve.sComp_assoc a a' (e M'')).symm)))
  exact key

/-- The simplicial functor from tuples of modules to their members at one position. -/
noncomputable def memberFunctor :
    EnrichedFunctor SSet.{u} (tuplesOver R n).Obj (semifreeModules R).Obj where
  obj M := (show Fin n → SemifreeModule R.1.obj from M) i
  map M M' :=
    { app := fun d => ↾fun x => memberApp R n i x
      naturality := fun d d' θ => by
        ext x
        exact memberApp_eq R n i (isMember_map R n i θ (isMember_memberApp R n i x)) }
  map_id M := by
    ext d p
    exact memberApp_eq R n i (isMember_sId R n i M d)
  map_comp M M' M'' := by
    ext d p
    exact memberApp_eq R n i
      (isMember_sComp R n i (isMember_memberApp R n i p.1) (isMember_memberApp R n i p.2))

/-- The projections to one member are natural. -/
theorem isNatural_memberHom :
    CoherentNerve.IsNatural (F₀ := tuplesOverIncl R n)
      (F₁ := (memberFunctor R n i).comp SSet (semifreeModulesIncl R))
      fun M => memberHom R n i M :=
  fun _ _ _ x => isMember_memberApp R n i x

omit i

/-- Simplices of maps of tuples with the same projections are equal. -/
theorem memberFunctor_jointly_injective (M M' : (tuplesOver R n).Obj) (d : SimplexCategoryᵒᵖ)
    (x y : (sHom M M').obj d)
    (h : ∀ i, ((memberFunctor R n i).map M M').app d x =
      ((memberFunctor R n i).map M M').app d y) : x = y := by
  refine Subtype.ext (tupleSimplex_ext ?_ ?_)
  · refine Functor.functorHom_ext fun e θ => ?_
    exact (x.2 e θ).1.trans (y.2 e θ).1.symm
  refine ModuleTuple.Hom.ext ((x.2 d _).1.trans (y.2 d _).1.symm)
    ((x.2 d _).2.trans (y.2 d _).2.symm) fun j z => ?_
  have hm := (isMember_memberApp R n j x).symm.trans
    ((congrArg (fun w => CoherentNerve.sComp (C := (moduleTuples k).Obj) _
      (((semifreeModulesIncl R).map _ _).app d w)) (h j)).trans (isMember_memberApp R n j y))
  exact (comp_memberLevel_maps R n j M' _ 0 z).symm.trans
    ((congrArg (fun s => ((s.1.app d (𝟙 d)).maps (0 : Fin 1)).toFun z) hm).trans
      (comp_memberLevel_maps R n j M' _ 0 z))

/-- A family of simplices of maps of modules comes from a simplex of maps of tuples. -/
theorem exists_memberFunctor_eq (M M' : (tuplesOver R n).Obj) (d : SimplexCategoryᵒᵖ)
    (z : ∀ i, (sHom ((memberFunctor R n i).obj M) ((memberFunctor R n i).obj M')).obj d) :
    ∃ x : (sHom M M').obj d, ∀ i, ((memberFunctor R n i).map M M').app d x = z i := by
  let A : Fin n → SemifreeModule R.1.obj := M
  let B : Fin n → SemifreeModule R.1.obj := M'
  let w (j : Fin n) := memberLevel R n j A d ≫ (z j).1.app d (𝟙 d)
  have hw : ∀ j, (w j).algHom = 𝟙 _ ∧ fibre (w j).indexHom (0 : Fin 1) =
      fibre (𝟙 (FinPtd.of.{u} n)) j := fun j => by
    refine ⟨?_, ?_⟩
    · change 𝟙 _ ≫ ((z j).1.app d (𝟙 d)).algHom = _
      rw [((z j).2 d (𝟙 d)).1]
      exact Category.id_comp _
    · change fibre (FinPtd.rho.{u} n j ≫ ((z j).1.app d (𝟙 d)).indexHom) (0 : Fin 1) = _
      exact (congrArg (fun γ => fibre γ (0 : Fin 1))
        ((congrArg (FinPtd.rho.{u} n j ≫ ·) ((z j).2 d (𝟙 d)).2).trans (Category.comp_id _))).trans
          ((fibre_rho.{u} n j 0).trans (ModuleTuple.fibre_id (n := FinPtd.of.{u} n) j).symm)
  have hG : ∀ j, ∃ G : MultilinearMap (𝟙 ((tupleOn R n A).level d).alg : _ ⟶ _).hom
      ((tupleOn R n A).level d).obj (fibre (𝟙 (FinPtd.of.{u} n)) j)
        (((tupleOn R n B).level d).obj j), ∀ v, G.toFun v = ((w j).maps (0 : Fin 1)).toFun v := by
    intro j
    have key : ∀ χ (T : Finset (Fin n)), χ = (w j).algHom → T = fibre (w j).indexHom (0 : Fin 1) →
        ∃ G : MultilinearMap χ.hom ((tupleOn R n A).level d).obj T
          (((tupleOn R n B).level d).obj j), ∀ v, G.toFun v =
            ((w j).maps (0 : Fin 1)).toFun v := by
      rintro _ _ rfl rfl
      exact ⟨_, fun _ => rfl⟩
    exact key _ _ (hw j).1.symm (hw j).2.symm
  choose G hG using hG
  let P : (tupleOn R n A).level d ⟶ (tupleOn R n B).level d := ⟨𝟙 _, 𝟙 _, G⟩
  obtain ⟨F, hFA, hFP⟩ := exists_tupleSimplex (X := tupleOn R n A) (Y := tupleOn R n B)
    (CoherentNerve.sId (C := (semifreeAlgebras k).Obj) R d).1 P rfl
  have hF : ∀ (e : SimplexCategoryᵒᵖ) (θ : d ⟶ e),
      (F.app e θ).algHom = 𝟙 ((tensorForms R.1).obj e) ∧
        (F.app e θ).indexHom = 𝟙 (FinPtd.of.{u} n) := fun e θ => by
    refine ⟨congrArg (fun s => s.app e θ) hFA, ?_⟩
    have h := indexHom_restrict k F (𝟙 d) θ
    rw [Category.id_comp] at h
    exact h.trans (congrArg ModuleTuple.Hom.indexHom hFP)
  refine ⟨⟨F, hF⟩, fun j => memberApp_eq R n j (Subtype.ext (tupleSimplex_ext ?_ ?_))⟩
  · refine Functor.functorHom_ext fun e θ => ?_
    change 𝟙 _ ≫ ((z j).1.app e θ).algHom = (F.app e θ).algHom ≫ 𝟙 _
    exact (congrArg (𝟙 _ ≫ ·) ((z j).2 e θ).1).trans (congrArg (· ≫ 𝟙 _) (hF e θ).1).symm
  change w j = F.app d (𝟙 d) ≫ memberLevel R n j B d
  rw [hFP]
  change w j = P ≫ memberLevel R n j B d
  refine ModuleTuple.Hom.ext ((hw j).1.trans (Category.id_comp _).symm) ?_ fun l v => ?_
  · change FinPtd.rho.{u} n j ≫ ((z j).1.app d (𝟙 d)).indexHom = 𝟙 _ ≫ FinPtd.rho.{u} n j
    exact (congrArg (FinPtd.rho.{u} n j ≫ ·) ((z j).2 d (𝟙 d)).2).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · obtain rfl : l = (0 : Fin 1) := Fin.fin_one_eq_zero l
    exact (hG j v).symm.trans (comp_memberLevel_maps R n j B P (0 : Fin 1) v).symm

end DerivedGeometry
