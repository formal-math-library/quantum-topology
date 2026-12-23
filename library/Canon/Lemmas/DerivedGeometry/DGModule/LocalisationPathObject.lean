import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationForms

/-!
# Path objects of semifree modules

The forms on a simplex with coefficients in a semifree module form again a semifree module over
the same algebra, and evaluation at a vertex is a quasi-isomorphism in characteristic zero.

## Main definitions and results

* `DerivedGeometry.DGModule.levelModuleMap`, `DerivedGeometry.DGModule.constantsMap`,
  `DerivedGeometry.DGModule.vertexEval`: the maps between forms with coefficients.
* `DerivedGeometry.DGModule.pathObject N d`: the semifree model.
* `DerivedGeometry.DGModule.quasiIsomorphisms_pathVertex`: evaluation is a quasi-isomorphism.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum

namespace DerivedGeometry.DGModule

section CommRing

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (N : SemifreeModule R.obj)
  {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)

/-- Restriction of forms with coefficients, as a map of modules. -/
noncomputable def levelModuleMap : levelModule N d ⟶ levelModule N e where
  toLinearMap :=
    { toFun := restrictModule N f
      map_add' := map_add (restrictModule N f)
      map_smul' := restrictModule_smul f }
  map_mem hx := N.baseChangeMap_mem _ hx
  map_d x := restrictLevel_d f x

/-- Restriction along a composite. -/
theorem levelModuleMap_comp {e' : SimplexCategoryᵒᵖ} (g : e ⟶ e') :
    levelModuleMap N f ≫ levelModuleMap N g = levelModuleMap N (f ≫ g) :=
  hom_ext fun x => restrictModule_restrictModule f g x

/-- Restriction along the identity. -/
theorem levelModuleMap_id : levelModuleMap N (𝟙 d) = 𝟙 (levelModule N d) := hom_ext fun x => by
  show N.baseChangeMap _ _ ((tensorForms R).map (𝟙 d)).hom x = x
  rw [(tensorForms R).map_id]
  exact N.baseChangeMap_id x

/-- The inclusion of the module as constant forms. -/
noncomputable def constantsMap (d : SimplexCategoryᵒᵖ) : N.toDGModule ⟶ levelModule N d where
  toLinearMap :=
    { toFun := fun x => (N.toBaseChange ((constIncl R).app d).hom x : N.basis →₀ _)
      map_add' := fun x y => map_add (N.toBaseChange ((constIncl R).app d).hom) x y
      map_smul' := fun r x => N.toBaseChange_smul _ r x }
  map_mem hx := N.toBaseChange_mem _ hx
  map_d x := N.toBaseChange_d _ x

/-- The constants restrict to the constants. -/
theorem constantsMap_levelModuleMap :
    constantsMap N d ≫ levelModuleMap N f = constantsMap N e := hom_ext fun x =>
  Finsupp.ext fun i => congrArg (fun g : R.obj ⟶ levelAlg R e => g.toAlgHom
    ((show N.basis →₀ R.obj.carrier from x) i)) (constIncl_levelAlgMap f)

/-- On a point every element is constant. -/
theorem constantsMap_zero_bijective :
    Function.Bijective (constantsMap N (op ⦋0⦌)).toLinearMap := by
  have h := constIncl_zero_bijective (R := R)
  refine ⟨fun x y hxy => Finsupp.ext fun i =>
    h.1 (congrArg (fun z => (show N.basis →₀ _ from z) i) hxy :), fun y => ?_⟩
  choose g hg using fun a : (levelAlg R (op ⦋0⦌)).carrier => h.2 a
  have hg₀ : g 0 = 0 := h.1 ((hg 0).trans (map_zero _).symm)
  exact ⟨(show N.basis →₀ _ from y).mapRange g hg₀, Finsupp.ext fun i => hg _⟩

/-- On a point a homogeneous element is a homogeneous constant. -/
theorem exists_constantsMap_eq {n : ℤ} {y : (levelModule N (op ⦋0⦌)).carrier}
    (hy : y ∈ (levelModule N (op ⦋0⦌)).deg n) :
    ∃ x ∈ N.toDGModule.deg n, (constantsMap N (op ⦋0⦌)).toLinearMap x = y := by
  obtain ⟨x, rfl⟩ := (constantsMap_zero_bijective N).2 y
  refine ⟨x, fun i => ?_, rfl⟩
  let a := (show N.basis →₀ R.obj.carrier from x) i
  have h : ((constIncl R).app (op ⦋0⦌)).hom.toAlgHom
      (decompose R.obj.deg a (n - N.degree i) : R.obj.carrier) =
        ((constIncl R).app (op ⦋0⦌)).hom.toAlgHom a :=
    (CommDGAlgCat.map_decompose ((constIncl R).app (op ⦋0⦌)) _ _).trans
      (decompose_of_mem_same _ (hy i))
  show a ∈ R.obj.deg (n - N.degree i)
  rw [← constIncl_zero_bijective.1 h]
  exact SetLike.coe_mem _

/-- The forms on a point with coefficients are the module. -/
noncomputable def pointInverse : levelModule N (op ⦋0⦌) ⟶ N.toDGModule where
  toLinearMap := (LinearEquiv.ofBijective _ (constantsMap_zero_bijective N)).symm.toLinearMap
  map_mem {n x} hx := by
    obtain ⟨z, hz, rfl⟩ := exists_constantsMap_eq N hx
    exact (congrArg (· ∈ N.toDGModule.deg n)
      ((LinearEquiv.ofBijective _ (constantsMap_zero_bijective N)).symm_apply_apply z)).mpr hz
  map_d x := by
    let e := LinearEquiv.ofBijective _ (constantsMap_zero_bijective N)
    refine (constantsMap_zero_bijective N).1 ((e.apply_symm_apply _).trans ?_)
    exact (congrArg _ (e.apply_symm_apply x).symm).trans
      ((constantsMap N (op ⦋0⦌)).map_d _).symm

/-- The inverse on a point. -/
theorem constantsMap_pointInverse :
    constantsMap N (op ⦋0⦌) ≫ pointInverse N = 𝟙 _ :=
  hom_ext fun x => (LinearEquiv.ofBijective _ (constantsMap_zero_bijective N)).symm_apply_apply x

/-- The inverse on a point, on the other side. -/
theorem pointInverse_constantsMap :
    pointInverse N ≫ constantsMap N (op ⦋0⦌) = 𝟙 _ :=
  hom_ext fun x => (LinearEquiv.ofBijective _ (constantsMap_zero_bijective N)).apply_symm_apply x

/-- Evaluation at a vertex. -/
noncomputable def vertexEval (v : d ⟶ op ⦋0⦌) : levelModule N d ⟶ N.toDGModule :=
  levelModuleMap N v ≫ pointInverse N

/-- Evaluation gives back the constants. -/
theorem constantsMap_vertexEval (v : d ⟶ op ⦋0⦌) :
    constantsMap N d ≫ vertexEval N v = 𝟙 _ := by
  rw [vertexEval, ← Category.assoc, constantsMap_levelModuleMap, constantsMap_pointInverse]

end CommRing

section Field

variable {k : Type u} [Field k] {R : CommDGAlgCat.{u} k} (N : SemifreeModule R.obj)
  {d : SimplexCategoryᵒᵖ}

/-- The forms with coefficients in a semifree module, as a semifree module. -/
noncomputable def pathObject (d : SimplexCategoryᵒᵖ) : SemifreeModule R.obj :=
  (formsTriangularBasis R d).restrict (levelMod N d)

/-- The comparison of the semifree model with the forms with coefficients. -/
noncomputable def pathUnfold (d : SimplexCategoryᵒᵖ) :
    (pathObject N d).toDGModule ⟶ levelModule N d :=
  (formsTriangularBasis R d).unfold (levelMod N d)

/-- Maps into the path object are maps into the forms with coefficients. -/
theorem comp_pathUnfold_bijective (M : DGModule R.obj) :
    Function.Bijective fun g : M ⟶ (pathObject N d).toDGModule => g ≫ pathUnfold N d :=
  (formsTriangularBasis R d).comp_unfold_bijective (levelMod N d) M

/-- The semifree model has the same homology. -/
theorem quasiIsomorphisms_pathUnfold : quasiIsomorphisms R.obj (pathUnfold N d) :=
  quasiIsomorphisms_of_bijective ((formsTriangularBasis R d).unfold_bijective (levelMod N d))
    fun _ _ hy => (formsTriangularBasis R d).exists_unfold_eq (levelMod N d) hy

/-- Evaluation at a vertex of the semifree model. -/
noncomputable def pathVertex (v : d ⟶ op ⦋0⦌) : (pathObject N d).toDGModule ⟶ N.toDGModule :=
  pathUnfold N d ≫ vertexEval N v

variable [CharZero k]

/-- Evaluation at a vertex of the forms with coefficients is a quasi-isomorphism. -/
theorem quasiIsomorphisms_vertexEval (v : d ⟶ op ⦋0⦌) :
    quasiIsomorphisms R.obj (vertexEval N v) := by
  have hP : quasiIsomorphisms R.obj (pointInverse N) := by
    refine quasiIsomorphisms_of_bijective
      (LinearEquiv.ofBijective _ (constantsMap_zero_bijective N)).symm.bijective fun n y hy => ?_
    exact ⟨(constantsMap N (op ⦋0⦌)).toLinearMap y, (constantsMap N _).map_mem hy,
      (LinearEquiv.ofBijective _ (constantsMap_zero_bijective N)).symm_apply_apply y⟩
  refine MorphismProperty.comp_mem _ _ _ ?_ hP
  have hsec : ∀ y, (levelModuleMap N v).toLinearMap
      ((levelModuleMap N (d.unop.const ⦋0⦌ 0).op).toLinearMap y) = y := fun y => by
    have h : (d.unop.const ⦋0⦌ 0).op ≫ v = 𝟙 (op ⦋0⦌) :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have h' := levelModuleMap_comp N (d.unop.const ⦋0⦌ 0).op v
    rw [h, levelModuleMap_id] at h'
    exact congrArg (fun g : levelModule N (op ⦋0⦌) ⟶ _ => g.toLinearMap y) h'
  intro n
  refine ⟨fun y hy => ⟨_, map_mem_cycles (levelModuleMap N (d.unop.const ⦋0⦌ 0).op) hy, ?_⟩,
    fun x hx hb => ?_⟩
  · rw [hsec, sub_self]
    exact zero_mem _
  obtain ⟨w, hw, hwx⟩ := hb
  let w' := (levelModuleMap N (d.unop.const ⦋0⦌ 0).op).toLinearMap w
  have hw' : w' ∈ (levelModule N d).deg (n + 1) := (levelModuleMap N _).map_mem hw
  have hz : x - (levelModule N d).d w' ∈ (levelMod N d).toDGModule.deg (n + 1 - 1) := by
    refine sub_mem ?_ ((levelModule N d).d_mem hw')
    rw [add_sub_cancel_right]
    exact hx.1
  have hz₀ : (levelModuleMap N v).toLinearMap (x - (levelModule N d).d w') = 0 := by
    rw [map_sub, (levelModuleMap N v).map_d, hsec, hwx, sub_self]
  obtain ⟨y, hy, -, hdy⟩ := (levelMod N d).exists_kernel_primitive
    (fun _ : PUnit.{1} => levelAlgMap R v)
    (fun m a ha ha₀ hda => by
      obtain ⟨c, hc, hc₀, hdc⟩ := exists_vertex_primitive R v ha (ha₀ PUnit.unit) hda
      exact ⟨c, hc, fun _ => hc₀, hdc⟩)
    hz
    (fun i _ => congrArg (fun z => (show N.basis →₀ _ from z) i) hz₀)
    (show (levelModule N d).d (x - (levelModule N d).d w') = 0 by
      rw [map_sub, (levelModule N d).d_d, show (levelModule N d).d x = 0 from hx.2, sub_zero])
  let y' : (levelModule N d).carrier := y
  refine ⟨w' + y', add_mem hw' hy, ?_⟩
  rw [map_add, show (levelModule N d).d y' = x - (levelModule N d).d w' from hdy, add_sub_cancel]

/-- Evaluation at a vertex of the path object is a quasi-isomorphism. -/
theorem quasiIsomorphisms_pathVertex (v : d ⟶ op ⦋0⦌) :
    quasiIsomorphisms R.obj (pathVertex N v) :=
  MorphismProperty.comp_mem _ _ _ (quasiIsomorphisms_pathUnfold N)
    (quasiIsomorphisms_vertexEval N v)

end Field

end DerivedGeometry.DGModule
