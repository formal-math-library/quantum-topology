import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# Modules over one algebra as a coherent nerve

The semifree modules over a semifree algebra `R`, with the families of maps that fix the algebra
and the position, form a simplicial category whose coherent nerve is the infinity-category
`moduleCategory R`, the fibre of the family of modules.

## Main definitions and results

* `DerivedGeometry.semifreeModules R`: the simplicial category.
* `DerivedGeometry.moduleNerveMap R`: the map of its coherent nerve to the family.
* `DerivedGeometry.moduleNerveIso R`: the isomorphism with `moduleCategory R`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The tuple with one module. -/
abbrev oneTuple (M : SemifreeModule R.1.obj) : SemifreeTuple k :=
  ⟨R, FinPtd.of 1, fun _ => M⟩

/-- The simplicial category of semifree modules over one algebra. -/
noncomputable def semifreeModules : SimplicialSubcategory
    (SimplicialObject (ModuleTuple.{u} k)) (SemifreeModule R.1.obj) where
  obj M := (oneTuple R M).forms
  hom M N :=
    { obj := fun d => Set.ofPred fun F : (SimplicialCategory.sHom (oneTuple R M).forms
        (oneTuple R N).forms).obj d => ∀ (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n),
          (F.app n θ).algHom = 𝟙 ((tensorForms R.1).obj n) ∧
            (F.app n θ).indexHom = 𝟙 (FinPtd.of.{u} 1)
      map := fun f _ hF n θ => hF n (f ≫ θ) }
  id_mem _ n _ := ⟨rfl, rfl⟩
  comp_mem {_ _ _ d a b} ha hb n θ := by
    refine ⟨?_, ?_⟩
    · show (a.app n θ).algHom ≫ (b.app n θ).algHom = _
      rw [(ha n θ).1, (hb n θ).1]
      exact Category.id_comp _
    · show (a.app n θ).indexHom ≫ (b.app n θ).indexHom = _
      rw [(ha n θ).2, (hb n θ).2]
      exact Category.id_comp _

/-- The inclusion in the simplicial category of all tuples. -/
noncomputable def semifreeModulesIncl :
    EnrichedFunctor SSet.{u} (semifreeModules R).Obj (moduleTuples k).Obj where
  obj M := oneTuple R M
  map M N := SSet.Subcomplex.lift ((semifreeModules R).hom M N).ι (by
    rintro d _ ⟨⟨F, hF⟩, rfl⟩ n θ
    show (formsIncl R.1).app n ≫ (F.app n θ).algHom = (formsIncl R.1).app n
    rw [(hF n θ).1]
    exact Category.comp_id _)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The coherent nerve of the modules over `R`, in the family of modules. -/
noncomputable def moduleNerveMap :
    SimplicialNerve (semifreeModules R).Obj ⟶ moduleFamily k :=
  CoherentNerve.mapOfEnriched (semifreeModulesIncl R)

/-- The simplex of `DGAlgebra k` degenerate at `R`. -/
noncomputable abbrev constAlgebra (d : SimplexCategoryᵒᵖ) : (DGAlgebra k).obj d :=
  (DGAlgebra k).map (d.unop.const ⦋0⦌ 0).op (algebraVertex R)

/-- The values of the degenerate simplex at `R` are identities of `R ⊗ Ω`. -/
theorem constAlgebra_app {d : SimplexCategoryᵒᵖ}
    (a b : ULift.{u} (Fin (d.unop.len + 1))) {e : SimplexCategoryᵒᵖ}
    (s : (CoherentNerve.Chains a b).obj e) (n : SimplexCategoryᵒᵖ) (θ : e ⟶ n) :
    (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
        (semifreeAlgebras k).Obj from constAlgebra R d).map ⟨a⟩ ⟨b⟩).app e s).1.app n θ =
      𝟙 _ :=
  rfl

/-- A simplex lies in the image when its objects are one-module tuples over `R` and its values
fix the algebra and the position. -/
theorem exists_moduleNerveMap_eq {d : SimplexCategoryᵒᵖ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj)
    (M : ULift.{u} (Fin (d.unop.len + 1)) → SemifreeModule R.1.obj)
    (hobj : ∀ a, S.obj ⟨a⟩ = oneTuple R (M a))
    (hval : ∀ (a b : ULift.{u} (Fin (d.unop.len + 1))) (e : SimplexCategoryᵒᵖ)
      (s : (CoherentNerve.Chains a b).obj e) (n : SimplexCategoryᵒᵖ) (θ : e ⟶ n),
      HEq ((((S.map ⟨a⟩ ⟨b⟩).app e s).1.app n θ).algHom) (𝟙 ((tensorForms R.1).obj n)) ∧
        HEq ((((S.map ⟨a⟩ ⟨b⟩).app e s).1.app n θ).indexHom) (𝟙 (FinPtd.of.{u} 1))) :
    ∃ T, (moduleNerveMap R).app d T = S := by
  refine CoherentNerve.exists_comp_eq (G := semifreeModulesIncl R)
    (fun _ _ _ x y h => Subtype.ext (congrArg Subtype.val h :)) S M hobj fun a b e s => ?_
  have key : ∀ {X Y : (moduleTuples k).Obj} (hX : X = oneTuple R (M a)) (hY : Y = oneTuple R (M b))
      (x : (SimplicialCategory.sHom X Y).obj e),
      (∀ n θ, HEq (x.1.app n θ).algHom (𝟙 ((tensorForms R.1).obj n)) ∧
        HEq (x.1.app n θ).indexHom (𝟙 (FinPtd.of.{u} 1))) →
      ∃ w, ((semifreeModulesIncl R).map (M a) (M b)).app e w = CoherentNerve.sCast hX hY x := by
    intro X Y hX hY x hx
    subst hX hY
    exact ⟨⟨x.1, fun n θ => ⟨eq_of_heq (hx n θ).1, eq_of_heq (hx n θ).2⟩⟩, Subtype.ext rfl⟩
  exact key (hobj a) (hobj b) _ (hval a b e s)

/-- The map of the coherent nerve to the family is injective. -/
theorem moduleNerveMap_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((moduleNerveMap R).app d) :=
  CoherentNerve.comp_injective (G := semifreeModulesIncl R)
    (fun M N h => by
      have h' := SemifreeTuple.mk.inj h
      exact congrFun (eq_of_heq h'.2.2) 0)
    (fun _ _ _ x y h => Subtype.ext (congrArg Subtype.val h :))

/-- A simplex of the subcomplex of a vertex is the degenerate one. -/
theorem mem_ofSimplex_vertex_iff {X : SSet.{u + 1}} (v : X _⦋0⦌) {d : SimplexCategoryᵒᵖ}
    (x : X.obj d) : x ∈ (SSet.Subcomplex.ofSimplex v).obj d ↔
      x = X.map (d.unop.const ⦋0⦌ 0).op v := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨?_, fun h => ⟨_, h.symm⟩⟩
  rintro ⟨f, rfl⟩
  obtain rfl : f = d.unop.const ⦋0⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.fin_one_eq_zero _))
  rfl

/-- An edge path in a chain of paths. -/
theorem indexHom_eq_edgePath {d : SimplexCategoryᵒᵖ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj) (a b : ULift.{u} (Fin (d.unop.len + 1))) {e : SimplexCategoryᵒᵖ}
    (s : (CoherentNerve.Chains a b).obj e) (n : SimplexCategoryᵒᵖ) (θ : e ⟶ n) :
    (((S.map ⟨a⟩ ⟨b⟩).app e s).1.app n θ).indexHom =
      (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying S).map
        (CoherentNerve.edgePath a b ((s.obj 0).left_le b (s.obj 0).right))) := by
  let c : e ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ e.unop 0).op
  have hθ := indexHom_restrict k ((S.map ⟨a⟩ ⟨b⟩).app e s).1 (𝟙 e) θ
  have hc := indexHom_restrict k ((S.map ⟨a⟩ ⟨b⟩).app e s).1 (𝟙 e) c
  rw [Category.id_comp] at hθ hc
  refine hθ.trans (hc.symm.trans ?_)
  have h := CoherentNerve.map_underlying_eq_of_hom (G := moduleTuplesToFinPtd k)
    (isConstantOnEdges_moduleTuplesToFinPtd k) S
    (p := CoherentNerve.edgePath a b ((s.obj 0).left_le b (s.obj 0).right)) (q := s.obj 0)
    ⟨⟨⟨fun t ht => by
      rcases ht with rfl | rfl
      exacts [(s.obj 0).left, (s.obj 0).right]⟩⟩⟩
  refine Eq.trans ?_ h.symm
  have hv : (S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (s.obj 0)) =
      ((moduleTuples k).hom (S.obj ⟨a⟩) (S.obj ⟨b⟩) : SSet.{u}).map c
        ((S.map ⟨a⟩ ⟨b⟩).app e s) := by
    refine Eq.trans (congrArg ((S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌)) ?_)
      (NatTrans.naturality_apply (S.map ⟨a⟩ ⟨b⟩) c s)
    exact ComposableArrows.ext₀ rfl
  rw [Functor.comp_map, CoherentNerve.underlying_map]
  rw [hv]
  rfl

/-- The image of the coherent nerve lies in the modules over `R`. -/
theorem moduleNerveMap_mem {d : SimplexCategoryᵒᵖ}
    (T : (SimplicialNerve (semifreeModules R).Obj).obj d) :
    ∃ h : (moduleNerveMap R).app d T ∈ (Mod (algebraVertex R)).obj d,
      (⟨(moduleNerveMap R).app d T, h⟩ : (Mod (algebraVertex R) : SSet.{u + 1}).obj d) ∈
        (underlying (modProj (algebraVertex R))).obj d := by
  refine ⟨(mem_ofSimplex_vertex_iff _ _).2 ?_, (mem_ofSimplex_vertex_iff _ _).2 ?_⟩
  · refine CoherentNerve.functor_ext_values (fun _ => rfl) fun a b e s => ?_
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    exact (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (semifreeModules R).Obj from T).map ⟨a⟩ ⟨b⟩).app e s).2 n θ |>.1
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ (Category.id_comp _ |>.trans (Category.comp_id _)).symm
    change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
        (moduleTuples k).Obj from (moduleNerveMap R).app d T)).map
      (CoherentNerve.edgePath _ _
        (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f)))) = _
    rw [CoherentNerve.underlying_map]
    exact ((((show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (semifreeModules R).Obj from T).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌)
        (SimplicialCategory.homEquiv' _ _ (CoherentNerve.edgePath _ _
          (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f))))).2 (op ⦋0⦌)
            _).2

/-- Every simplex of the modules over `R` comes from the coherent nerve. -/
theorem exists_of_mem_moduleCategory {d : SimplexCategoryᵒᵖ}
    (x : (moduleCategory R).obj d) :
    ∃ T, (moduleNerveMap R).app d T = (moduleCategoryIncl R).app d x := by
  obtain ⟨⟨S, hA⟩, hN⟩ := x
  have hA' := (mem_ofSimplex_vertex_iff _ _).1 hA
  have hN' := (mem_ofSimplex_vertex_iff _ _).1 hN
  let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := S
  have hobjA : ∀ a, (S'.obj ⟨a⟩).alg = R := fun a =>
    congrArg (fun F : (DGAlgebra k).obj d => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
        from F).obj ⟨a⟩) hA'
  have hobjN : ∀ a, FinPtd.of.{u + 1} (S'.obj ⟨a⟩).index.card = FinPtd.of 1 := fun a =>
    congrArg (fun F : ComposableArrows FinPtd.{u + 1} d.unop.len => F.obj a.down) hN'
  have hex : ∀ a, ∃ M, S'.obj ⟨a⟩ = oneTuple R M := by
    intro a
    have h₁ := hobjA a
    have h₂ : (S'.obj ⟨a⟩).index.card = 1 := congrArg (fun m : FinPtd.{u + 1} => m.card) (hobjN a)
    generalize S'.obj ⟨a⟩ = X at h₁ h₂
    obtain ⟨alg, ⟨m⟩, obj⟩ := X
    subst h₁
    obtain rfl : m = 1 := h₂
    exact ⟨obj 0, congrArg (SemifreeTuple.mk _ _)
      (funext fun i => congrArg obj (Fin.fin_one_eq_zero i))⟩
  choose M hM using hex
  refine exists_moduleNerveMap_eq R S' M hM fun a b e s n θ => ?_
  have hval : (⟨(S'.obj ⟨a⟩).alg, (S'.obj ⟨b⟩).alg,
      ((moduleTuplesToAlgebras k).map _ _).app e ((S'.map ⟨a⟩ ⟨b⟩).app e s)⟩ :
      Σ X Y : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom X Y).obj e) =
      ⟨R, R, ((show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
          from constAlgebra R d).map ⟨a⟩ ⟨b⟩).app e s⟩ :=
    congrArg (fun F : (DGAlgebra k).obj d => CoherentNerve.chainValue (show EnrichedFunctor
      SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
        from F) e ⟨a, b, s⟩) hA'
  refine ⟨?_, ?_⟩
  · let P : (Σ X Y : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom X Y).obj e) → Prop :=
      fun t => HEq (t.2.2.1.app n θ) (𝟙 ((tensorForms R.1).obj n))
    have hP : P
          ⟨R, R, ((show EnrichedFunctor SSet.{u}
            (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
              from constAlgebra R d).map ⟨a⟩ ⟨b⟩).app e s⟩ :=
      heq_of_eq (constAlgebra_app R a b s n θ)
    exact (congrArg P hval).mpr hP
  · have hab : a.down ≤ b.down := (s.obj 0).left_le b (s.obj 0).right
    have hmap := Functor.congr_hom hN' (homOfLE hab)
    rw [indexHom_eq_edgePath S' a b s n θ]
    refine (heq_of_eq hmap).trans ?_
    have key : ∀ {X Y : FinPtd.{u + 1}} (hX : X = FinPtd.of 1) (hY : FinPtd.of 1 = Y),
        HEq (eqToHom hX ≫ 𝟙 (FinPtd.of.{u + 1} 1) ≫ eqToHom hY) (𝟙 (FinPtd.of.{u} 1)) := by
      intro X Y hX hY
      subst hX hY
      simp only [eqToHom_refl, Category.id_comp]
      exact HEq.rfl
    exact key _ _

/-- The coherent nerve of the modules over `R`, as a map to the modules over `R`. -/
noncomputable def toModuleCategory :
    SimplicialNerve (semifreeModules R).Obj ⟶ moduleCategory R :=
  SSet.Subcomplex.lift (SSet.Subcomplex.lift (moduleNerveMap R) (by
    rintro d _ ⟨T, rfl⟩
    exact (moduleNerveMap_mem R T).1)) (by
    rintro d _ ⟨T, rfl⟩
    exact (moduleNerveMap_mem R T).2)

@[reassoc (attr := simp)]
theorem toModuleCategory_incl : toModuleCategory R ≫ moduleCategoryIncl R = moduleNerveMap R :=
  rfl

instance : IsIso (toModuleCategory R) := by
  have : ∀ d, IsIso ((toModuleCategory R).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => moduleNerveMap_injective R d
      (congrArg (fun y => ((moduleCategoryIncl R).app d y)) h), fun x => ?_⟩
    obtain ⟨T, hT⟩ := exists_of_mem_moduleCategory R x
    exact ⟨T, Subtype.ext (Subtype.ext hT)⟩
  exact NatIso.isIso_of_isIso_app _

/-- The modules over `R` are the coherent nerve of the simplicial category of semifree modules
over it. -/
noncomputable def moduleNerveIso :
    SimplicialNerve (semifreeModules R).Obj ≅ moduleCategory R :=
  asIso (toModuleCategory R)

end DerivedGeometry
