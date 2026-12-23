import Canon.DerivedGeometry.DG.ConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationPathObject
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary
import Canon.Lemmas.InfinityCat.CoherentChains

/-!
# The simplicial category of tuples of semifree modules over one algebra

A simplex of maps of tuples of semifree modules over `R` is the same as its coefficients: one
morphism of the operator category from the tuple to the forms on the simplex with coefficients in
the target.  Comparisons of the modules of the target give comparisons of such coefficients.

## Main definitions and results

* `DerivedGeometry.operatorSpaces R`: the simplicial category.
* `DerivedGeometry.spaceCoefficients F`: the coefficients, bijective by
  `DerivedGeometry.spaceCoefficients_injective` and `DerivedGeometry.exists_spaceCoefficients_eq`.
* `DerivedGeometry.unfoldTuple`: the morphism of a family of comparisons, along which maps
  factor uniquely when it is bijective.
* `DerivedGeometry.operatorFunctor R`: the maps of tuples, fully faithful.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A multilinear map into a module over the big algebra extends to the base changes. -/
theorem exists_multilinearMap_extension {A B : CommDGAlgCat.{u} k} (c : A.obj ⟶ B.obj) {p : ℕ}
    (M : Fin p → SemifreeModule A.obj) {S : Finset (Fin p)} (N : SemifreeModule B.obj)
    (F : MultilinearMap c (fun i => (M i).toDGModule) S N.toDGModule) :
    ∃ G : MultilinearMap (𝟙 B.obj) (fun i => ((M i).baseChange c).toDGModule) S N.toDGModule,
      ∀ x, G.toFun (baseChangeElements M c x) = F.toFun x := by
  obtain ⟨G, hG⟩ := exists_baseChangeMultilinearMap (A := A) (B := B) (A' := B) (B' := B) M
    (a := c) (b := 𝟙 B.obj) (φ := c) (φ' := 𝟙 B.obj) rfl F
  have hδ : (N.baseChange (𝟙 B.obj)).differential = N.differential :=
    funext fun i => Finsupp.ext fun _ => rfl
  refine ⟨{ toFun := G.toFun
            mem' := G.mem'
            congr' := G.congr'
            map_add' := G.map_add'
            map_smul' := G.map_smul'
            d_apply' := fun x => Eq.trans ?_ (G.d_apply' x) },
    fun x => (hG x).trans (Finsupp.ext fun _ => rfl)⟩
  exact congrArg (fun δ => SemifreeModule.extendD B.obj δ (G.toFun x)) hδ.symm

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The simplicial category of tuples of semifree modules over `R`: the simplices of maps of
tuples whose algebra parts are identities. -/
noncomputable def operatorSpaces : SimplicialSubcategory
    (SimplicialObject (ModuleTuple.{u} k)) (SemifreeOperators R.1) where
  obj X := X.toTuple.forms
  hom X Y :=
    { obj := fun d => Set.ofPred fun F : (sHom X.toTuple.forms Y.toTuple.forms).obj d =>
        ∀ (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n), (F.app n θ).algHom = 𝟙 ((tensorForms R.1).obj n)
      map := fun f _ hF n θ => hF n (f ≫ θ) }
  id_mem _ _ _ := rfl
  comp_mem {_ _ _ d a b} ha hb n θ := by
    show (a.app n θ).algHom ≫ (b.app n θ).algHom = _
    rw [ha n θ, hb n θ]
    exact Category.id_comp _

variable {R}

/-- A tuple, as an object of the simplicial category of tuples. -/
abbrev SemifreeOperators.space (X : SemifreeOperators R.1) : (operatorSpaces R).Obj :=
  X

variable {X Y Z : SemifreeOperators R.1} {d e : SimplexCategoryᵒᵖ}

open SemifreeTuple

/-- The coefficients of a simplex of maps. -/
noncomputable def spaceCoefficients
    (F : (sHom X.space Y.space).obj d) :
    X.toTuple.toModuleTuple ⟶ Y.toTuple.level d :=
  X.toTuple.constants d ≫ F.1.app d (𝟙 d)

/-- The coefficients lie over the constants. -/
theorem spaceCoefficients_algHom
    (F : (sHom X.space Y.space).obj d) :
    (spaceCoefficients F).algHom = (constIncl R.1).app d :=
  (congrArg ((constIncl R.1).app d ≫ ·) (F.2 d (𝟙 d))).trans (Category.comp_id _)

/-- Coefficients of restrictions. -/
theorem spaceCoefficients_map (θ : d ⟶ e)
    (F : (sHom X.space Y.space).obj d) :
    spaceCoefficients ((sHom X.space Y.space).map θ F) =
      spaceCoefficients F ≫ Y.toTuple.levelMap θ := by
  show X.toTuple.constants e ≫ F.1.app e (θ ≫ 𝟙 e) = _
  have h' : X.toTuple.levelMap θ ≫ F.1.app e (𝟙 d ≫ θ) = F.1.app d (𝟙 d) ≫ Y.toTuple.levelMap θ :=
    F.1.naturality θ (𝟙 d)
  rw [Category.id_comp] at h'
  rw [Category.comp_id]
  refine (congrArg (fun c => c ≫ F.1.app e θ) (constants_levelMap θ).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (X.toTuple.constants d ≫ ·) h').trans
    (Category.assoc _ _ _).symm)

/-- Coefficients of composites. -/
theorem spaceCoefficients_sComp
    (F : (sHom X.space Y.space).obj d)
    (G : (sHom Y.space Z.space).obj d) :
    spaceCoefficients (CoherentNerve.sComp F G) = spaceCoefficients F ≫ G.1.app d (𝟙 d) :=
  (Category.assoc _ _ _).symm

/-- A simplex of maps is known by its coefficients. -/
theorem spaceCoefficients_injective :
    Function.Injective (spaceCoefficients :
      (sHom X.space Y.space).obj d → _) := by
  intro F G h
  refine Subtype.ext (tupleSimplex_ext ?_ (hom_ext_constants ?_ ?_ h))
  · exact Functor.functorHom_ext fun n θ => (F.2 n θ).trans (G.2 n θ).symm
  · exact (F.2 d (𝟙 d)).trans (G.2 d (𝟙 d)).symm
  · exact (Category.id_comp _).symm.trans
      ((congrArg ModuleTuple.Hom.indexHom h).trans (Category.id_comp _))

/-- Every morphism over the constants is the coefficients of a simplex of maps. -/
theorem exists_spaceCoefficients_eq (C : X.toTuple.toModuleTuple ⟶ Y.toTuple.level d)
    (hC : C.algHom = (constIncl R.1).app d) :
    ∃ F : (sHom X.space Y.space).obj d,
      spaceCoefficients F = C := by
  obtain ⟨φ, α, maps⟩ := C
  change φ = (constIncl R.1).app d at hC
  subst hC
  have hex : ∀ j : Fin Y.index.card, ∃ g : MultilinearMap (𝟙 ((tensorForms R.1).obj d).obj)
      (fun i => ((X.obj i).baseChange ((constIncl R.1).app d).hom).toDGModule) (fibre α j)
      ((Y.obj j).baseChange ((constIncl R.1).app d).hom).toDGModule,
      ∀ x, g.toFun (baseChangeElements X.obj ((constIncl R.1).app d).hom x) =
        (maps j).toFun x := fun j =>
    exists_multilinearMap_extension (A := R.1) (B := (tensorForms R.1).obj d) _ X.obj
      ((Y.obj j).baseChange ((constIncl R.1).app d).hom) (maps j)
  choose g hg using hex
  let G : X.toTuple.level d ⟶ Y.toTuple.level d := ⟨𝟙 _, α, g⟩
  obtain ⟨F, hA, hF⟩ := exists_tupleSimplex (X := X.toTuple) (Y := Y.toTuple)
    { app := fun n _ => 𝟙 ((tensorForms R.1).obj n)
      naturality := fun f _ => by
        change (tensorForms R.1).map f ≫ 𝟙 _ = 𝟙 _ ≫ (tensorForms R.1).map f
        rw [Category.id_comp, Category.comp_id] }
    G rfl
  refine ⟨⟨F, fun n θ => congrArg (fun ψ : (sHom (tensorForms R.1) (tensorForms R.1)).obj d =>
    ψ.app n θ) hA⟩, ?_⟩
  show X.toTuple.constants d ≫ F.app d (𝟙 d) = _
  rw [hF]
  refine ModuleTuple.Hom.ext (Category.comp_id _) (Category.id_comp _) fun j x => ?_
  exact (constants_comp_maps G j x).trans (hg j x)

/-! ### Comparisons of the modules of a target -/

variable {n : FinPtd.{u}} {P Q : Fin n.card → SemifreeModule R.1.obj}

/-- A family of comparisons into forms with coefficients, as a morphism of tuples. -/
noncomputable def unfoldTuple
    (Θ : ∀ j, (P j).toDGModule ⟶ DGModule.levelModule (Q j) d) :
    (⟨n, P⟩ : SemifreeOperators R.1).toTuple.toModuleTuple ⟶
      (⟨n, Q⟩ : SemifreeOperators R.1).toTuple.level d :=
  ModuleTuple.unaryHom (X := (⟨n, P⟩ : SemifreeOperators R.1).toTuple.toModuleTuple)
    (Y := (⟨n, Q⟩ : SemifreeOperators R.1).toTuple.level d) ((constIncl R.1).app d) (𝟙 _) id
    (fun j => ModuleTuple.fibre_id j) Θ

/-- The values of a composite with a family of comparisons. -/
theorem comp_unfoldTuple_maps (Θ : ∀ j, (P j).toDGModule ⟶ DGModule.levelModule (Q j) d)
    {W : ModuleTuple.{u} k} (g : W ⟶ (⟨n, P⟩ : SemifreeOperators R.1).toTuple.toModuleTuple)
    (j : Fin n.card) (x : ∀ a, (W.obj a).Homog) :
    ((g ≫ unfoldTuple Θ).maps j).toFun x = (Θ j).toLinearMap ((g.maps j).toFun x) :=
  ModuleTuple.comp_unaryHom_maps (X := (⟨n, P⟩ : SemifreeOperators R.1).toTuple.toModuleTuple)
    (Y := (⟨n, Q⟩ : SemifreeOperators R.1).toTuple.level d) _ _ id
    (fun j => ModuleTuple.fibre_id j) Θ g j x

/-- The constants are a family of comparisons. -/
theorem constants_eq_unfoldTuple (Y : SemifreeOperators R.1) :
    Y.toTuple.constants d =
      unfoldTuple (P := Y.obj) (Q := Y.obj) fun j => DGModule.constantsMap (Y.obj j) d :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl

/-- Restriction of a family of comparisons. -/
theorem unfoldTuple_levelMap (Θ : ∀ j, (P j).toDGModule ⟶ DGModule.levelModule (Q j) d)
    (θ : d ⟶ e) :
    unfoldTuple Θ ≫ (⟨n, Q⟩ : SemifreeOperators R.1).toTuple.levelMap θ =
      unfoldTuple fun j => Θ j ≫ DGModule.levelModuleMap (Q j) θ := by
  refine ModuleTuple.Hom.ext ?_ (Category.id_comp _) fun j x => ?_
  · exact InducedCategory.hom_ext
      ((⟨n, Q⟩ : SemifreeOperators R.1).toTuple.constIncl_comp θ)
  · exact comp_levelMap_maps θ (unfoldTuple Θ) j x

/-- Morphisms factor uniquely through a family of bijective comparisons. -/
theorem existsUnique_comp_unfoldTuple {W : SemifreeOperators R.1}
    (Θ : ∀ j, (P j).toDGModule ⟶ DGModule.levelModule (Q j) d)
    (hΘ : ∀ j, Function.Bijective (Θ j).toLinearMap)
    (hdeg : ∀ j (l : ℤ), ∀ y ∈ (DGModule.levelModule (Q j) d).deg l,
      ∃ x ∈ (P j).toDGModule.deg l, (Θ j).toLinearMap x = y)
    (C : W.toTuple.toModuleTuple ⟶ (⟨n, Q⟩ : SemifreeOperators R.1).toTuple.level d)
    (hC : C.algHom = (constIncl R.1).app d) :
    ∃! F : W ⟶ (⟨n, P⟩ : SemifreeOperators R.1), F.1 ≫ unfoldTuple Θ = C := by
  obtain ⟨φ, α, maps⟩ := C
  change φ = (constIncl R.1).app d at hC
  subst hC
  have hex : ∀ (j : Fin n.card) x, ∃ y ∈ (P j).toDGModule.deg (∑ a ∈ fibre α j, (x a).degree),
      (Θ j).toLinearMap y = (maps j).toFun x := fun j x => hdeg j _ _ ((maps j).mem' x)
  choose val hmem hval using hex
  let m : ∀ j : Fin n.card, MultilinearMap (𝟙 R.1.obj) W.toTuple.toModuleTuple.obj (fibre α j)
      (P j).toDGModule := fun j =>
    { toFun := val j
      mem' := hmem j
      congr' := fun {x y} h => (hΘ j).1 (by rw [hval, hval, (maps j).congr' h])
      map_add' := fun {a} ha x l u v hu hv => (hΘ j).1 (by
        rw [map_add, hval, hval, hval, (maps j).map_add' ha x u v hu hv]
        rfl)
      map_smul' := fun {a} ha x l r hr => (hΘ j).1 (by
        rw [hval, (maps j).map_smul' ha x r hr, map_zsmul, map_smul, hval]
        rfl)
      d_apply' := fun x => (hΘ j).1 (by
        rw [(Θ j).map_d, hval, map_sum]
        refine ((maps j).d_apply' x).trans (Finset.sum_congr rfl fun a _ => ?_)
        rw [map_zsmul, hval]
        rfl) }
  let F : W ⟶ (⟨n, P⟩ : SemifreeOperators R.1) := ⟨⟨𝟙 R.1, α, m⟩, rfl⟩
  refine ⟨F, ?_, ?_⟩
  · refine ModuleTuple.Hom.ext (Category.id_comp _) (Category.comp_id _) fun j x => ?_
    exact (comp_unfoldTuple_maps Θ F.1 j x).trans (hval j x)
  · rintro ⟨⟨ψ, β, g⟩, hψ⟩ hF
    have hβ : β = α := (Category.comp_id β).symm.trans
      ((congrArg ModuleTuple.Hom.indexHom hF).trans rfl)
    subst hβ
    refine Subtype.ext (ModuleTuple.Hom.ext hψ rfl fun j x => (hΘ j).1 ?_)
    let G : W.toTuple.toModuleTuple ⟶ (⟨n, P⟩ : SemifreeOperators R.1).toTuple.toModuleTuple :=
      ⟨ψ, β, g⟩
    have h₁ := comp_unfoldTuple_maps Θ G j x
    have hF' : G ≫ unfoldTuple Θ = ⟨(constIncl R.1).app d, β, maps⟩ := hF
    rw [hF'] at h₁
    exact h₁.symm.trans (hval j x).symm

/-! ### The maps of tuples -/

variable (R)

/-- A map of tuples, as a morphism of the simplicial category. -/
noncomputable def operatorFunctor : SemifreeOperators R.1 ⥤ (operatorSpaces R).Obj where
  obj X := X
  map F := ⟨((constantFormsFunctor R).map F).1, fun n _ => levelExtension_algHom F n⟩
  map_id X := Subtype.ext (congrArg Subtype.val ((constantFormsFunctor R).map_id X) :)
  map_comp F G := Subtype.ext (congrArg Subtype.val ((constantFormsFunctor R).map_comp F G) :)

variable {R}

/-- The coefficients of a constant simplex. -/
theorem spaceCoefficients_constSimplex (F : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    spaceCoefficients (CoherentNerve.constSimplex
      (P := X.space) (Q := Y.space)
      ((operatorFunctor R).map F) d) = F.1 ≫ Y.toTuple.constants d :=
  constants_levelExtension F d

/-- The maps of tuples are all morphisms of the simplicial category. -/
theorem operatorFunctor_bijective (X Y : SemifreeOperators R.1) :
    Function.Bijective ((operatorFunctor R).map : (X ⟶ Y) → _) := by
  have hu := fun (C : X.toTuple.toModuleTuple ⟶ Y.toTuple.level (op ⦋0⦌)) hC =>
    existsUnique_comp_unfoldTuple (n := Y.index) (P := Y.obj) (Q := Y.obj) (W := X)
      (fun j => DGModule.constantsMap (Y.obj j) (op ⦋0⦌))
      (fun j => DGModule.constantsMap_zero_bijective (Y.obj j))
      (fun j _ _ hy => DGModule.exists_constantsMap_eq (Y.obj j) hy) C hC
  have key : ∀ F : X ⟶ Y, spaceCoefficients (homEquiv' X.space Y.space
      ((operatorFunctor R).map F)) = F.1 ≫
        unfoldTuple (n := Y.index) (P := Y.obj) (Q := Y.obj)
          fun j => DGModule.constantsMap (Y.obj j) (op ⦋0⦌) := by
    intro F
    rw [← constants_eq_unfoldTuple]
    exact constants_levelExtension F (op ⦋0⦌)
  refine ⟨fun F G h => ?_, fun f => ?_⟩
  · have hC : (F.1 ≫ unfoldTuple (n := Y.index) (P := Y.obj) (Q := Y.obj)
        fun j => DGModule.constantsMap (Y.obj j) (op ⦋0⦌)).algHom = (constIncl R.1).app _ :=
      (congrArg ModuleTuple.Hom.algHom (key F)).symm.trans (spaceCoefficients_algHom _)
    exact (hu _ hC).unique rfl (((key G).symm.trans (by rw [← h])).trans (key F))
  · obtain ⟨F, hF, -⟩ := hu (spaceCoefficients (homEquiv' X.space Y.space f))
      (spaceCoefficients_algHom _)
    exact ⟨F, (homEquiv' X.space Y.space).injective
      (spaceCoefficients_injective ((key F).trans hF))⟩

end DerivedGeometry
