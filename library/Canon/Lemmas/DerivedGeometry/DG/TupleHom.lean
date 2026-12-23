import Canon.Lemmas.DerivedGeometry.DG.TupleElements
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange

/-!
# Simplices of maps of one-module tuples as maps of modules

A morphism out of one level of a tuple of semifree modules, at a position alone over its position,
is given by its algebra map and by its values on the generators of that position, and these values
form a map of dg modules into the restriction of scalars along the algebra map on the constants.
For tuples with one module each, a simplex of maps is the same as its algebra part and this map.

## Main definitions and results

* `DerivedGeometry.SemifreeTuple.genValue`: the values on the generators.
* `DerivedGeometry.SemifreeTuple.scalarsHom`: the algebra map on the constants.
* `DerivedGeometry.SemifreeTuple.genHom`: the map of dg modules.
* `DerivedGeometry.exists_tupleSimplex_of_hom`, `DerivedGeometry.tupleSimplex_ext_of_genValue`:
  existence and uniqueness of the simplex of maps.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeTuple

variable (X : SemifreeTuple k) {d : SimplexCategoryᵒᵖ}

/-- A generator as an element of one level of forms. -/
noncomputable def levelGen (d : SimplexCategoryᵒᵖ) (a : Fin X.index.card)
    (g : (X.obj a).basis) : (X.degreePart a ((X.obj a).degree g)).obj d :=
  ⟨((X.levelModule d a).gen g).val, ((X.levelModule d a).gen g).mem⟩

/-- Restriction keeps the generators. -/
theorem map_levelGen {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : Fin X.index.card)
    (g : (X.obj a).basis) :
    (X.degreePart a ((X.obj a).degree g)).map θ (X.levelGen d a g) = X.levelGen d' a g := by
  refine Subtype.ext ?_
  change Finsupp.mapRange.addMonoidHom
      ((tensorForms X.alg.1).map θ).hom.toAlgHom.toRingHom.toAddMonoidHom (Finsupp.single g 1) =
    Finsupp.single g 1
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  exact congrArg _ (map_one ((tensorForms X.alg.1).map θ).hom.toAlgHom)

variable {X} {Z : ModuleTuple.{u} k}

/-- The algebra map on the constants of a map out of one level of forms. -/
noncomputable abbrev scalarsHom (ψ : (X.level d).alg ⟶ Z.alg) : X.alg.1.obj ⟶ Z.alg.obj :=
  ((constIncl X.alg.1).app d ≫ ψ).hom

variable (G : X.level d ⟶ Z) {a : Fin X.index.card} {b : Fin Z.index.card}
  (h : fibre G.indexHom b = {a})

/-- The value of a morphism out of a level on a generator at a position alone over its position. -/
noncomputable def genValue (g : (X.obj a).basis) : (Z.obj b).deg ((X.obj a).degree g) :=
  ModuleTuple.onDegree G h _ (X.levelGen d a g)

/-- The value is that of the multilinear map on the tuple of that generator. -/
theorem coe_genValue (g : (X.obj a).basis) (x : ∀ c, ((X.level d).obj c).Homog)
    (hx : x a = (X.levelModule d a).gen g) :
    (genValue G h g).1 = (G.maps b).toFun x :=
  ModuleTuple.coe_onDegree G h _ _ x hx

/-- Equal morphisms have equal values. -/
theorem genValue_congr {G' : X.level d ⟶ Z} (hG : G = G') (h' : fibre G'.indexHom b = {a})
    (g : (X.obj a).basis) : genValue G h g = genValue G' h' g := by
  subst hG
  rfl

/-- The value of a composite is the image of the value. -/
theorem genValue_comp {W : ModuleTuple.{u} k} (G' : Z ⟶ W) {c : Fin W.index.card}
    (h' : fibre G'.indexHom c = {b}) (h'' : fibre (G ≫ G').indexHom c = {a})
    (g : (X.obj a).basis) :
    genValue (G ≫ G') h'' g = ModuleTuple.onDegree G' h' _ (genValue G h g) :=
  DFunLike.congr_fun (ModuleTuple.onDegree_comp G h _ G' h' h'') (X.levelGen d a g)

/-- The algebra map on the constants of a composite. -/
theorem scalarsHom_comp {W : ModuleTuple.{u} k} (G' : Z ⟶ W) :
    scalarsHom (G ≫ G').algHom = scalarsHom G.algHom ≫ G'.algHom.hom :=
  rfl

/-- The value on a homogeneous element with constant coefficients is the combination of the
values on the generators. -/
theorem coe_onDegree_toBaseChange {e : ℤ} (l : (X.obj a).basis →₀ X.alg.1.obj.carrier)
    (hl : l ∈ (X.obj a).degSubgroup e) :
    (ModuleTuple.onDegree G h e
        ⟨(X.obj a).toBaseChange ((constIncl X.alg.1).app d).hom l,
          (X.obj a).toBaseChange_mem _ hl⟩).1 =
      (X.obj a).extend (DGModule.restrictScalars (scalarsHom G.algHom) (Z.obj b))
        (fun g => (genValue G h g).1) l := by
  classical
  let ι : X.alg.1.obj ⟶ (X.level d).alg.obj := ((constIncl X.alg.1).app d).hom
  let P := DGModule.restrictScalars (scalarsHom G.algHom) (Z.obj b)
  have hm : ∀ j, Finsupp.single j (ι.toAlgHom (l j)) ∈ (X.levelModule d a).degSubgroup e :=
    fun j => (X.levelModule d a).single_mem (ι.map_mem (hl j)) (sub_add_cancel _ _)
  have hu : (⟨(X.obj a).toBaseChange ι l, (X.obj a).toBaseChange_mem _ hl⟩ :
        (X.degreePart a e).obj d) = ∑ j ∈ l.support, ⟨Finsupp.single j (ι.toAlgHom (l j)), hm j⟩ := by
    refine Subtype.ext (Eq.trans ?_ (AddSubmonoidClass.coe_finsetSum _ _).symm)
    exact (congrArg ((X.obj a).toBaseChange ι) l.sum_single.symm).trans
      ((_root_.map_sum ((X.obj a).toBaseChange ι) _ _).trans (Finset.sum_congr rfl fun j _ =>
        (Finsupp.mapRange.addMonoidHom_apply _ _).trans Finsupp.mapRange_single))
  refine Eq.trans ?_ (Finsupp.linearCombination_apply (M := P.carrier) _ l).symm
  refine ((congrArg Subtype.val
    ((congrArg (ModuleTuple.onDegree G h e) hu).trans
      (_root_.map_sum (ModuleTuple.onDegree G h e) _ _))).trans
    (AddSubmonoidClass.coe_finsetSum _ _)).trans (Finset.sum_congr rfl fun j _ => ?_)
  have key : ∀ (e' : ℤ), e' = e → ∀ (w : ((X.level d).obj a).carrier)
      (hw : w ∈ ((X.level d).obj a).deg e) (hw' : w ∈ ((X.level d).obj a).deg e'),
      (ModuleTuple.onDegree G h e ⟨w, hw⟩).1 = (ModuleTuple.onDegree G h e' ⟨w, hw'⟩).1 := by
    rintro _ rfl w hw hw'
    rfl
  have hs : (Finsupp.single j (ι.toAlgHom (l j)) :
      (X.levelModule d a).basis →₀ (X.level d).alg.obj.carrier) =
        ι.toAlgHom (l j) • Finsupp.single j (1 : (X.level d).alg.obj.carrier) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  refine (key (e - (X.obj a).degree j + (X.obj a).degree j) (sub_add_cancel _ _) _ _
    (by rw [sub_add_cancel]; exact hm j)).trans ?_
  refine Eq.trans ?_ ((ModuleTuple.onDegree_smul G h ((X.obj a).degree j) (ι.map_mem (hl j))
    (X.levelGen d a j)).trans rfl)
  exact congrArg Subtype.val (congrArg (ModuleTuple.onDegree G h _) (Subtype.ext hs))

/-- The values on the generators, as a map of dg modules into the restriction of scalars. -/
noncomputable def genHom :
    (X.obj a).toDGModule ⟶ DGModule.restrictScalars (scalarsHom G.algHom) (Z.obj b) :=
  (X.obj a).lift (fun g => (genValue G h g).1) (fun g => (genValue G h g).2) fun g => by
    refine (ModuleTuple.d_onDegree G h _ (X.levelGen d a g)).trans (Eq.trans ?_
      (coe_onDegree_toBaseChange G h (e := (X.obj a).degree g - 1) ((X.obj a).differential g)
        fun j => (X.obj a).differential_mem g j))
    refine congrArg Subtype.val (congrArg (ModuleTuple.onDegree G h _) (Subtype.ext ?_))
    exact (X.levelModule d a).d_gen g

@[simp] theorem genHom_gen (g : (X.obj a).basis) :
    (genHom G h).toLinearMap ((X.obj a).gen g).val = (genValue G h g).1 :=
  (X.obj a).lift_gen _ _ _ g

end SemifreeTuple

open SemifreeTuple

variable {X Y : SemifreeTuple k}

/-- The value of a restricted simplex of maps is the restriction of the value. -/
theorem genValue_map {a : Fin X.index.card} {b : Fin Y.index.card} {d d' : SimplexCategoryᵒᵖ}
    (F : (SimplicialCategory.sHom X.forms Y.forms).obj d) (θ : d ⟶ d')
    (h : fibre (F.app d (𝟙 d)).indexHom b = {a})
    (h' : fibre (((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d')).indexHom b =
      {a}) (g : (X.obj a).basis) :
    genValue (((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d')) h' g =
      (Y.degreePart b _).map θ (genValue (F.app d (𝟙 d)) h g) :=
  (congrArg (ModuleTuple.onDegree _ h' _) (X.map_levelGen θ a g).symm).trans
    (Y.onDegree_map F θ h h' _ _)

/-- The algebra map on the constants of a restricted simplex of maps of algebras is the restricted
one. -/
theorem scalarsHom_map {d d' : SimplexCategoryᵒᵖ}
    (ψ : (SimplicialCategory.sHom (tensorForms X.alg.1) (tensorForms Y.alg.1)).obj d)
    (θ : d ⟶ d') :
    scalarsHom (X := X) (Z := Y.level d')
        (((SimplicialCategory.sHom (tensorForms X.alg.1) (tensorForms Y.alg.1)).map θ ψ).app d'
          (𝟙 d')) =
      scalarsHom (X := X) (Z := Y.level d) (ψ.app d (𝟙 d)) ≫ (Y.levelMap θ).algHom.hom := by
  have hθ : ((SimplicialCategory.sHom (tensorForms X.alg.1) (tensorForms Y.alg.1)).map θ ψ).app d'
      (𝟙 d') = ψ.app d' θ := congrArg (ψ.app d') (Category.comp_id θ)
  have h : (tensorForms X.alg.1).map θ ≫ ψ.app d' θ =
      ψ.app d (𝟙 d) ≫ (tensorForms Y.alg.1).map θ := by
    have this : (tensorForms X.alg.1).map θ ≫ ψ.app d' (𝟙 d ≫ θ) =
        ψ.app d (𝟙 d) ≫ (tensorForms Y.alg.1).map θ := ψ.naturality θ (𝟙 d)
    rwa [Category.id_comp] at this
  have hc : (constIncl X.alg.1).app d ≫ (tensorForms X.alg.1).map θ =
      (constIncl X.alg.1).app d' :=
    ((constIncl X.alg.1).naturality θ).symm.trans (Category.id_comp _)
  have e : (constIncl X.alg.1).app d' ≫ ψ.app d' θ =
      ((constIncl X.alg.1).app d ≫ ψ.app d (𝟙 d)) ≫ (tensorForms Y.alg.1).map θ := by
    rw [← hc, Category.assoc, h, Category.assoc]
  exact (congrArg (fun χ => ((constIncl X.alg.1).app d' ≫ χ).hom) hθ).trans
    (congrArg InducedCategory.Hom.hom e)

variable (hX : X.index.card = 1) (hY : Y.index.card = 1)

include hX hY in
/-- Morphisms between levels of one-module tuples are known on the generators. -/
theorem SemifreeTuple.hom_ext_genValue {d n : SimplexCategoryᵒᵖ} {G G' : X.level d ⟶ Y.level n}
    {a : Fin X.index.card} {b : Fin Y.index.card} (h : fibre G.indexHom b = {a})
    (h' : fibre G'.indexHom b = {a}) (hA : G.algHom = G'.algHom)
    (hg : ∀ g, genValue G h g = genValue G' h' g) : G = G' := by
  have huniq : ∀ c : Fin X.index.card, c = a := fun c => Fin.ext (by omega)
  have huniq' : ∀ c : Fin Y.index.card, c = b := fun c => Fin.ext (by omega)
  have hI : ∀ {γ : X.index ⟶ Y.index}, fibre γ b = {a} → ∀ c, γ c = some b := fun {γ} hγ c =>
    mem_fibre.1 (hγ.symm ▸ Finset.mem_singleton.2 (huniq c))
  refine X.hom_ext_gen hA (funext fun c => (hI h c).trans (hI h' c).symm) fun j i => ?_
  obtain rfl := huniq' j
  have ha : a ∈ fibre G.indexHom j := h.symm ▸ Finset.mem_singleton_self a
  have hx : genTuple i a = (X.levelModule d a).gen (i ⟨a, ha⟩) := genTuple_of_mem i ha
  exact (coe_genValue G h _ _ hx).symm.trans
    ((congrArg Subtype.val (hg _)).trans (coe_genValue G' h' _ _ hx))

include hX hY in
/-- A simplex of maps of one-module tuples is known from its algebra part and its values on the
generators. -/
theorem tupleSimplex_ext_of_genValue {d : SimplexCategoryᵒᵖ}
    {F F' : (SimplicialCategory.sHom X.forms Y.forms).obj d}
    {a : Fin X.index.card} {b : Fin Y.index.card}
    (h : fibre (F.app d (𝟙 d)).indexHom b = {a}) (h' : fibre (F'.app d (𝟙 d)).indexHom b = {a})
    (hA : (algebraPart X Y).app d F = (algebraPart X Y).app d F')
    (hg : ∀ g, genValue (F.app d (𝟙 d)) h g = genValue (F'.app d (𝟙 d)) h' g) : F = F' :=
  tupleSimplex_ext hA (SemifreeTuple.hom_ext_genValue hX hY h h'
    (congrArg (fun ψ => ψ.app d (𝟙 d)) hA) hg)

include hX hY in
/-- A semilinear map of modules between levels comes from a morphism of one-module tuples. -/
theorem SemifreeTuple.exists_hom_of_hom (a : Fin X.index.card) (b : Fin Y.index.card)
    {d n : SimplexCategoryᵒᵖ} (ψ : (X.level d).alg ⟶ (Y.level n).alg)
    (f : ((X.level d).obj a) ⟶ DGModule.restrictScalars ψ.hom ((Y.level n).obj b)) :
    ∃ (G : X.level d ⟶ Y.level n) (h : fibre G.indexHom b = {a}), G.algHom = ψ ∧
      ∀ g, (genValue G h g).1 = f.toLinearMap ((X.levelModule d a).gen g).val := by
  have huniq : ∀ c : Fin X.index.card, c = a := fun c => Fin.ext (by omega)
  have huniq' : ∀ c : Fin Y.index.card, c = b := fun c => Fin.ext (by omega)
  let α : X.index ⟶ Y.index := fun _ => some b
  have hα : fibre α b = {a} := Finset.ext fun c =>
    ⟨fun _ => Finset.mem_singleton.2 (huniq c), fun _ => mem_fibre.2 rfl⟩
  let m : MultilinearMap ψ.hom (X.level d).obj (fibre α b) ((Y.level n).obj b) :=
    MultilinearMap.ofSemilinear ψ.hom (X.level d).obj a hα ((Y.level n).obj b)
      f.toLinearMap.toAddMonoidHom (fun hu => f.map_mem hu)
      (fun r u => f.toLinearMap.map_smul r u) (fun u => f.map_d u)
  let G : X.level d ⟶ Y.level n := ⟨ψ, α, fun j => (huniq' j).symm ▸ m⟩
  refine ⟨G, hα, rfl, fun g => ?_⟩
  refine (coe_genValue G hα g (DGModule.slot (fun c => ⟨0, 0, zero_mem _⟩) a
    ((X.levelModule d a).gen g)) (Function.update_self ..)).trans ?_
  exact congrArg (fun z : ((X.level d).obj a).Homog => f.toLinearMap z.val)
    (Function.update_self a _ _)

include hX hY in
/-- A map of modules into the restriction along the algebra map on the constants comes from a
simplex of maps over a simplex of maps of algebras that fixes the forms. -/
theorem exists_tupleSimplex_of_hom (a : Fin X.index.card) (b : Fin Y.index.card)
    {d : SimplexCategoryᵒᵖ}
    (ψ : (mapsUnderForms X.alg.1 Y.alg.1 : SSet.{u}).obj d)
    (f : (X.obj a).toDGModule ⟶ DGModule.restrictScalars
      (scalarsHom (X := X) (Z := Y.level d) (ψ.1.app d (𝟙 d))) ((Y.level d).obj b)) :
    ∃ (F : (tupleMaps X Y : SSet.{u}).obj d) (h : fibre (F.1.app d (𝟙 d)).indexHom b = {a}),
      (algebraPart X Y).app d F.1 = ψ.1 ∧
        ∀ g, (genValue (F.1.app d (𝟙 d)) h g).1 = f.toLinearMap ((X.obj a).gen g).val := by
  let ψd : (X.level d).alg ⟶ (Y.level d).alg := ψ.1.app d (𝟙 d)
  let f' : (X.obj a).toDGModule ⟶ (DGModule.restrictScalars ψd.hom
      ((Y.level d).obj b)).restrictScalars ((constIncl X.alg.1).app d).hom :=
    { toLinearMap :=
        { toFun := fun x => f.toLinearMap x
          map_add' := f.toLinearMap.map_add
          map_smul' := f.toLinearMap.map_smul }
      map_mem := f.map_mem
      map_d := f.map_d }
  obtain ⟨G, hG, hA, hg⟩ := SemifreeTuple.exists_hom_of_hom hX hY a b ψd
    (DGModule.baseChangeLift ((constIncl X.alg.1).app d).hom f')
  obtain ⟨F, hFA, hFG⟩ := exists_tupleSimplex ψ.1 G hA
  have hF : F ∈ (tupleMaps X Y).obj d := by
    change (algebraPart X Y).app d F ∈ (mapsUnderForms X.alg.1 Y.alg.1).obj d
    rw [hFA]
    exact ψ.2
  have hh : fibre (F.app d (𝟙 d)).indexHom b = {a} :=
    (congrArg (fun G : X.level d ⟶ Y.level d => fibre G.indexHom b) hFG).trans hG
  refine ⟨⟨F, hF⟩, hh, hFA, fun g => ?_⟩
  exact (congrArg Subtype.val (genValue_congr _ hh hFG hG g)).trans
    ((hg g).trans (DGModule.baseChangeLift_gen ((constIncl X.alg.1).app d).hom f' g))

end DerivedGeometry
