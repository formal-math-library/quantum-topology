import Canon.DerivedGeometry.DG.ConstantForms
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.Algebra.Sanity
import Canon.DerivedGeometry.DG.ModuleFamily.Total.Sanity
import Canon.InfinityCat.Localization
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.OperationEdges
import Canon.Lemmas.DerivedGeometry.DG.ConstantFormsEdge
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationOperatorNerve
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationPowers

/-!
# Tests for the comparison by constant forms

* The comparison keeps the positions, sends a tuple to itself, and extends a map by the rule
  `m ⊗ 1 ↦ F m ⊗ 1`.  Every map of tuples with forms that fixes the algebra is the edge of one
  multilinear chain map.  A chain of maps goes to a simplex without homotopies of its own.
* The product of elements of the ground ring becomes the product of forms.
* Over a field it sends quasi-isomorphisms to equivalences and, in characteristic zero, the
  universal multilinear maps of vector spaces to coCartesian edges: tensor products to tensor
  products.
-/

namespace DerivedGeometry.ConstantFormsSanity

universe u

open CategoryTheory Opposite Simplicial InfinityCat

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A tuple goes to the vertex of that tuple. -/
theorem constantForms_vertex (X : SemifreeOperators R.1) :
    ((constantForms R).app (op ⦋0⦌) (ComposableArrows.mk₀ X)).1 = tupleVertex X.toTuple := by
  show (CoherentNerve.ofNerve (moduleTuples k).Obj).app _
    ((nerveMap (constantFormsFunctor R)).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) = _
  exact congrArg _ (ComposableArrows.ext₀ rfl)

/-- The comparison keeps the positions. -/
theorem constantFormsFunctor_index (X : SemifreeOperators R.1) :
    SemifreeTuple.index ((constantFormsFunctor R).obj X) = X.index := rfl

/-- The comparison lies over pointed finite sets. -/
theorem constantForms_modProj :
    constantForms R ≫ modProj (algebraVertex R) = SemifreeOperators.toNFin R.1 := by
  ext d x
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  exact levelExtension_indexHom _ _

/-- The edge of a map `F` of tuples sends `x ⊗ 1` to `F x ⊗ 1`. -/
theorem constantForms_edge {X Y : SemifreeOperators R.1} (F : X ⟶ Y) (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((moduleEdgeMap ((constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F)).1).maps j).toFun
        (baseChangeElements X.obj ((constIncl R.1).app (op ⦋0⦌)).hom x) =
      (Y.obj j).toBaseChange ((constIncl R.1).app (op ⦋0⦌)).hom ((F.1.maps j).toFun x) :=
  moduleEdgeMap_constantForms F j x

/-- On each level a map is extended by `m ⊗ 1 ↦ F m ⊗ 1`. -/
theorem constants_map {X Y : SemifreeOperators R.1} (F : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    X.toTuple.constants n ≫ ((constantFormsFunctor R).map F).1.app n =
      F.1 ≫ Y.toTuple.constants n :=
  constants_levelExtension F n

/-- The constants on the point are injective on the modules. -/
theorem toBaseChange_injective (M : SemifreeModule R.1.obj) :
    Function.Injective (M.toBaseChange ((constIncl R.1).app (op ⦋0⦌)).hom) :=
  Finsupp.mapRange_injective _ (map_zero _) (DGAlgebraSanity.tensorLeft_point_bijective R.1).1

/-- Equal signs cancel. -/
theorem cancel_sign {M : Type*} [AddCommGroup M] {p q : ℤ} (h : p = q) {a b : M}
    (e : (p.negOnePow : ℤ) • a = (q.negOnePow : ℤ) • b) : a = b := by
  subst h
  rcases Int.units_eq_one_or p.negOnePow with hu | hu <;> simpa [hu] using e

/-- The comparison loses no map: tuples of multilinear chain maps with the same extensions to the
forms on the point are equal. -/
theorem constantFormsFunctor_map_injective {X Y : SemifreeOperators R.1} :
    Function.Injective (fun F : X ⟶ Y => (constantFormsFunctor R).map F) := by
  intro F G h
  let n : SimplexCategoryᵒᵖ := op ⦋0⦌
  have hn : levelExtension F n = levelExtension G n :=
    congrArg (fun H : (constantFormsFunctor R).obj X ⟶ (constantFormsFunctor R).obj Y =>
      H.1.app n) h
  have hI : F.1.indexHom = G.1.indexHom :=
    (levelExtension_indexHom F n).symm.trans
      ((congrArg ModuleTuple.Hom.indexHom hn).trans (levelExtension_indexHom G n))
  have hc : F.1 ≫ Y.toTuple.constants n = G.1 ≫ Y.toTuple.constants n := by
    rw [← constants_levelExtension F n, hn, constants_levelExtension G n]
  refine Subtype.ext (ModuleTuple.Hom.ext (F.2.trans G.2.symm) hI fun j x => ?_)
  refine toBaseChange_injective (Y.obj j) ?_
  have e : ((Koszul.crossing F.1.indexHom
        (Koszul.fibre (F.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j) fun a =>
          (x a).degree).negOnePow : ℤ) •
      (Y.obj j).toBaseChange ((constIncl R.1).app n).hom ((F.1.maps j).toFun x) =
      ((Koszul.crossing G.1.indexHom
        (Koszul.fibre (G.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j) fun a =>
          (x a).degree).negOnePow : ℤ) •
      (Y.obj j).toBaseChange ((constIncl R.1).app n).hom ((G.1.maps j).toFun x) :=
    congrArg (fun H : X.toModuleTuple ⟶ Y.toTuple.level n => (H.maps j).toFun x) hc
  exact cancel_sign (congrArg (fun i : X.index ⟶ Y.index => Koszul.crossing i
    (Koszul.fibre (i ≫ 𝟙 Y.index : X.index ⟶ Y.index) j) fun a => (x a).degree) hI) e

/-- The map of tuples with forms that an edge of the family is. -/
noncomputable def edgeMap (e : (moduleFamily k) _⦋1⦌) :
    @Quiver.Hom (moduleTuples k).Obj _ (tupleOf ((moduleFamily k).δ 1 e))
      (tupleOf ((moduleFamily k).δ 0 e)) :=
  (CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (moduleTuples k).Obj from e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

/-- The edge of a map of tuples is its extension to the forms. -/
theorem edgeMap_constantForms {X Y : SemifreeOperators R.1} (F : X ⟶ Y) :
    edgeMap ((constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F)).1 =
      (constantFormsFunctor R).map F :=
  CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ F ⋙ constantFormsFunctor R) ⟨0⟩ ⟨1⟩
    (Fin.zero_le (1 : Fin 2))

/-- The simplex of a chain of maps is strict: all ways through the chain, and all homotopies between
them, go to one map and its constant homotopies. -/
theorem constantForms_strict {n : ℕ} (F : ComposableArrows (SemifreeOperators R.1) n)
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))} {m : SimplexCategoryᵒᵖ}
    (σ τ : (i ⟶[SSet.{u}] j).obj m) :
    let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (moduleTuples k).Obj := ((constantForms R).app (op ⦋n⦌) F).1
    (S.map i j).app m σ = (S.map i j).app m τ := rfl

/-- The multilinear chain maps are all the maps: a map of tuples with forms that fixes the algebra is
the edge of one of them. -/
theorem existsUnique_edgeMap_eq {X Y : SemifreeOperators R.1}
    (G : @Quiver.Hom (moduleTuples k).Obj _ X.toTuple Y.toTuple)
    (hG : ∀ n, (G.1.app n).algHom = 𝟙 _) :
    ∃! F : X ⟶ Y, edgeMap ((constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F)).1 = G := by
  obtain ⟨c, hc, hc'⟩ := ModuleFamilySanity.exists_constants_inverse Y.toTuple
  let g : ∀ n, X.toTuple.level n ⟶ Y.toTuple.level n := fun n => G.1.app n
  have hg : ∀ {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n'),
      X.toTuple.levelMap f ≫ g n' = g n ≫ Y.toTuple.levelMap f := fun f => G.1.naturality f
  let F₀ : X.toTuple.toModuleTuple ⟶ Y.toTuple.toModuleTuple :=
    X.toTuple.constants (op ⦋0⦌) ≫ g (op ⦋0⦌) ≫ c
  have hF₀ : ∀ n, X.toTuple.constants n ≫ g n = F₀ ≫ Y.toTuple.constants n := fun n => by
    have θ : op ⦋0⦌ ⟶ n := (n.unop.const ⦋0⦌ 0).op
    simp only [← SemifreeTuple.constants_levelMap θ, Category.assoc, hg, F₀, reassoc_of% hc']
  have hA : F₀.algHom = 𝟙 R.1 :=
    (congrArg (fun φ => (constIncl R.1).app (op ⦋0⦌) ≫ φ ≫ c.algHom) (hG (op ⦋0⦌))).trans
      ((congrArg ((constIncl R.1).app (op ⦋0⦌) ≫ ·) (Category.id_comp _)).trans
        (congrArg ModuleTuple.Hom.algHom hc))
  let F : X ⟶ Y := ⟨F₀, hA⟩
  have hF : (constantFormsFunctor R).map F = G := by
    refine Subtype.ext (NatTrans.ext (funext fun n => SemifreeTuple.hom_ext_constants
      ((levelExtension_algHom F n).trans (hG n).symm) ((levelExtension_indexHom F n).trans ?_)
      ((constants_levelExtension F n).trans (hF₀ n).symm)))
    exact (Category.comp_id _).symm.trans ((congrArg ModuleTuple.Hom.indexHom (hF₀ n)).symm.trans
      (Category.id_comp _))
  exact ⟨F, (edgeMap_constantForms F).trans hF, fun F' hF' => constantFormsFunctor_map_injective
    (((edgeMap_constantForms F').symm.trans hF').trans hF.symm)⟩

section Product

open DGExamples

/-- Homogeneous scalars come out of two inputs of degree zero in their order. -/
theorem toFun_smul_smul {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {M : Fin 2 → DGModule A}
    {S : Finset (Fin 2)} {N : DGModule B} (f : MultilinearMap φ M S N) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (x : ∀ a, (M a).Homog) (hx : ∀ a, (x a).degree = 0) {d e : ℤ} (r s : A.carrier)
    (hr : r ∈ A.deg d) (hs : s ∈ A.deg e) :
    f.toFun (DGModule.slot (DGModule.slot x 1 ((x 1).smul s hs)) 0 ((x 0).smul r hr)) =
      φ.toAlgHom r • φ.toAlgHom s • f.toFun x := by
  have e0 := f.map_smul' h0 (DGModule.slot x 1 ((x 1).smul s hs)) r hr
  have e1 := f.map_smul' h1 x s hs
  have b0 : ∀ y : Fin 2 → ℤ, Koszul.before S 0 y = 0 := fun y =>
    Finset.sum_eq_zero fun b _ => if_neg (Fin.not_lt_zero b)
  have b1 : Koszul.before S 1 (fun b => (x b).degree) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [hx]
  rw [b0, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at e0
  rw [b1, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at e1
  rw [← e1, ← e0]
  rfl

/-- A form, as a homogeneous element of the ground ring with forms as coefficients. -/
noncomputable def formElement {n : SimplexCategoryᵒᵖ} {d : ℤ}
    (ω : ((tensorForms (groundAlgebra k)).obj n).obj.deg d) :
    ((groundLine k).baseChange ((constIncl (groundAlgebra k)).app n).hom).toDGModule.Homog :=
  ⟨d, Finsupp.single PUnit.unit ω.1, SemifreeModule.single_mem _ ω.2 (add_zero d)⟩

/-- The product `(a, b) ↦ a b` of the ground ring becomes the product of forms on every simplex. -/
theorem constantForms_product (n : SimplexCategoryᵒᵖ) {d e : ℤ}
    (ω : ((tensorForms (groundAlgebra k)).obj n).obj.deg d)
    (η : ((tensorForms (groundAlgebra k)).obj n).obj.deg e) :
    (((edgeMap ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁
      (groundProduct (p := 2) (q := 1) fun _ => some 0))).1).1.app n).maps (0 : Fin 1)).toFun
        (fun a : Fin 2 => if a = 0 then formElement ω else formElement η) =
      (Finsupp.single PUnit.unit (ω.1 * η.1) : PUnit.{u + 1} →₀ _) := by
  let F : groundLines k 2 ⟶ groundLines k 1 := groundProduct fun _ : Fin 2 => some 0
  let G := levelExtension (R := groundSemifree k) F n
  have hα : ∀ a : Fin 2, a ∈ Koszul.fibre G.indexHom (0 : Fin 1) := fun a =>
    Koszul.mem_fibre.2 (congrFun (levelExtension_indexHom (R := groundSemifree k) F n) a)
  have hφ : ∀ r, G.algHom.hom.toAlgHom r = r := fun r =>
    congrArg (fun φ => φ.hom.toAlgHom r) (levelExtension_algHom (R := groundSemifree k) F n)
  let u := formElement (n := n) (k := k) ⟨1, SetLike.GradedOne.one_mem⟩
  have hu : baseChangeElements (fun _ : Fin 2 => groundLine k)
      ((constIncl (groundAlgebra k)).app n).hom (fun _ => groundElement 1) = fun _ => u :=
    funext fun _ => DGModule.Homog.ext rfl ((Finsupp.mapRange_single (hf := map_zero _)).trans
      (congrArg (Finsupp.single PUnit.unit)
        (map_one ((constIncl (groundAlgebra k)).app n).hom.toAlgHom)))
  have h1 : (G.maps (0 : Fin 1)).toFun (fun _ : Fin 2 => u) = u.val := by
    refine (congrArg (G.maps (0 : Fin 1)).toFun hu.symm).trans
      ((levelExtension_baseChangeElements (R := groundSemifree k) F n (0 : Fin 1) _).trans ?_)
    have hp : ∏ _a ∈ Koszul.fibre F.1.indexHom (0 : Fin 1),
        groundCoord (groundElement (1 : k)) = 1 :=
      Finset.prod_eq_one fun _ _ => groundCoord_groundElement 1
    exact (congrArg (fun c : k => (groundLine k).toBaseChange
      ((constIncl (groundAlgebra k)).app n).hom (groundElement c).val) hp).trans
        (congrArg DGModule.Homog.val (congrFun hu 0))
  refine (congrArg (fun H : (constantFormsFunctor (groundSemifree k)).obj (groundLines k 2) ⟶
    (constantFormsFunctor (groundSemifree k)).obj (groundLines k 1) =>
      ((H.1.app n).maps (0 : Fin 1)).toFun _) (edgeMap_constantForms (R := groundSemifree k) F)).trans
    (Eq.trans (congrArg (G.maps (0 : Fin 1)).toFun (funext fun a => ?_))
      ((toFun_smul_smul (G.maps (0 : Fin 1)) (hα 0) (hα 1) (fun _ => u) (fun _ => rfl) ω.1 η.1
        ω.2 η.2).trans ((congrArg₂ (· • ·) (hφ ω.1) (congrArg₂ (· • ·) (hφ η.1) h1)).trans ?_)))
  · have hs : ∀ {m : ℤ} (c : ((tensorForms (groundAlgebra k)).obj n).obj.deg m),
        formElement c = u.smul c.1 c.2 := fun {m} c => DGModule.Homog.ext (add_zero m).symm
      ((congrArg (Finsupp.single PUnit.unit) (mul_one c.1).symm).trans
        (Finsupp.smul_single c.1 PUnit.unit _).symm)
    fin_cases a
    · exact hs ω
    · exact hs η
  · exact (congrArg (ω.1 • ·) (Finsupp.smul_single η.1 PUnit.unit _)).trans
      ((Finsupp.smul_single ω.1 PUnit.unit _).trans (congrArg (Finsupp.single PUnit.unit)
        (congrArg (ω.1 * ·) (mul_one η.1))))

end Product

section Field

variable {K : Type u} [Field K]

/-- Quasi-isomorphisms become equivalences. -/
theorem invertsEdge_constantForms {S : {R : CommDGAlgCat.{u} K // IsSemifree R}}
    {X Y : SemifreeOperators S.1} (F : X ⟶ Y) (hF : ModuleTuple.IsQuasiIso F.1) :
    InvertsEdge (constantForms S) (ComposableArrows.mk₁ F) := by
  obtain ⟨e, he, ⟨I⟩⟩ := exists_invStruct_of_isQuasiIso F hF
  have hinv : InfinityCat.IsInvertibleEdge e := ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  rw [← nerveMap_operatorFunctor_toMod]
  refine isInvertibleEdge_of_edge_eq (f := e.map (toMod S)) ?_ (hinv.map _)
  refine (congrArg ((toMod S).app _) he).trans ?_
  exact congrArg (fun x => (toMod S).app _ ((CoherentNerve.ofNerve _).app _ x))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

open TensorProduct in
/-- Tensor products of vector spaces become tensor products of modules over the ground field: their
universal multilinear maps go to coCartesian edges. -/
theorem isCoCartesianEdge_constantForms [CharZero K] {n m : ℕ} (α : FinPtd.of.{u} n ⟶ FinPtd.of m)
    (V : Fin n → ModuleCat.{u} K) :
    IsCoCartesianEdge (modProj (algebraVertex (groundSemifree K)))
      ((constantForms (groundSemifree K)).app (op ⦋1⦌) (ComposableArrows.mk₁
        (moduleTupleHom (W := fun j => ModuleCat.of K (⨂[K] a : Koszul.fibre α j, V a)) α
          fun _ => PiTensorProduct.tprod K))) :=
  isCoCartesianEdge_moduleTupleHom α _ fun j => by
    rw [PiTensorProduct.lift_tprod]
    exact Function.bijective_id

end Field

end DerivedGeometry.ConstantFormsSanity
