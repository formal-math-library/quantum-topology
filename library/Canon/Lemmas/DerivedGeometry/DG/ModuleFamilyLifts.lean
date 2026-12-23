import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DG.MultilinearBaseChange
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensor
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms

/-!
# Strictly coCartesian maps of tuples of semifree modules

Along a map of semifree algebras and a pointed map, a tuple of semifree modules maps to the tuple
of the tensor products of the base changes over the fibres.  This map is strictly coCartesian, so
over a `ℚ`-algebra the family of modules is a coCartesian fibration over semifree algebras times
pointed finite sets.

## Main definitions and results

* `DerivedGeometry.transportTuple`: the tuple of tensor products.
* `DerivedGeometry.isStrictlyCoCartesianPair_of_genTuple`: the criterion on tuples of generators.
* `DerivedGeometry.exists_strictlyCoCartesian_lift`: the lifts.
* `DerivedGeometry.isCoCartesianFibration_moduleFamilyProj`: the coCartesian fibration.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DerivedGeometry.Koszul DirectSum
  MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The constants on a point, as an isomorphism of algebras. -/
noncomputable def constantsPointEquiv (R : CommDGAlgCat.{u} k) :
    R.obj.carrier ≃ₐ[k] ((tensorForms R).obj (op ⦋0⦌)).obj.carrier :=
  AlgEquiv.ofBijective ((constIncl R).app (op ⦋0⦌)).hom.toAlgHom DGModule.constIncl_zero_bijective

/-- A map of the simplicial category of semifree algebras comes from a map of algebras. -/
theorem exists_constants_map {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S) :
    ∃ φ₀ : (show {A : CommDGAlgCat.{u} k // IsSemifree A} from R).1 ⟶
        (show {A : CommDGAlgCat.{u} k // IsSemifree A} from S).1,
      ∀ n, (constIncl _).app n ≫ φ.1.app n = φ₀ ≫ (constIncl _).app n := by
  let R₀ : {A : CommDGAlgCat.{u} k // IsSemifree A} := R
  let S₀ : {A : CommDGAlgCat.{u} k // IsSemifree A} := S
  let eS := constantsPointEquiv S₀.1
  let c : R₀.1 ⟶ (tensorForms S₀.1).obj (op ⦋0⦌) :=
    (constIncl R₀.1).app (op ⦋0⦌) ≫ φ.1.app (op ⦋0⦌)
  have hc : ∀ a, ((constIncl S₀.1).app (op ⦋0⦌)).hom.toAlgHom (eS.symm (c.hom.toAlgHom a)) =
      c.hom.toAlgHom a := fun a => eS.apply_symm_apply _
  let φ₀ : R₀.1 ⟶ S₀.1 := ObjectProperty.homMk
    { toAlgHom := eS.symm.toAlgHom.comp c.hom.toAlgHom
      map_mem := fun {n x} hx => by
        have h := c.hom.map_mem hx
        rw [← hc x] at h
        have h1 : ((constIncl S₀.1).app (op ⦋0⦌)).hom.toAlgHom
            (decompose S₀.1.obj.deg (eS.symm (c.hom.toAlgHom x)) n : S₀.1.obj.carrier) =
              ((constIncl S₀.1).app (op ⦋0⦌)).hom.toAlgHom (eS.symm (c.hom.toAlgHom x)) :=
          (CommDGAlgCat.map_decompose ((constIncl S₀.1).app (op ⦋0⦌)) _ _).trans
            (decompose_of_mem_same _ h)
        change eS.symm (c.hom.toAlgHom x) ∈ S₀.1.obj.deg n
        rw [← DGModule.constIncl_zero_bijective.1 h1]
        exact SetLike.coe_mem _
      map_d := fun x => DGModule.constIncl_zero_bijective.1 (by
        change ((constIncl S₀.1).app (op ⦋0⦌)).hom.toAlgHom
            (eS.symm (c.hom.toAlgHom (R₀.1.obj.d x))) =
          ((constIncl S₀.1).app (op ⦋0⦌)).hom.toAlgHom (S₀.1.obj.d (eS.symm (c.hom.toAlgHom x)))
        rw [hc]
        exact (c.hom.map_d x).trans ((congrArg _ (hc x).symm).trans
          (((constIncl S₀.1).app (op ⦋0⦌)).hom.map_d _).symm)) }
  refine ⟨φ₀, fun n => ?_⟩
  have h0 : c = φ₀ ≫ (constIncl S₀.1).app (op ⦋0⦌) :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => (hc a).symm))
  let θ : op ⦋0⦌ ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  have hR : (constIncl R₀.1).app n = (constIncl R₀.1).app (op ⦋0⦌) ≫ (tensorForms R₀.1).map θ :=
    (Category.id_comp _).symm.trans ((constIncl R₀.1).naturality θ)
  have hS : (constIncl S₀.1).app n = (constIncl S₀.1).app (op ⦋0⦌) ≫ (tensorForms S₀.1).map θ :=
    (Category.id_comp _).symm.trans ((constIncl S₀.1).naturality θ)
  change (constIncl R₀.1).app n ≫ φ.1.app n = φ₀ ≫ (constIncl S₀.1).app n
  rw [hR, hS]
  exact (Category.assoc _ _ _).trans
    ((congrArg ((constIncl R₀.1).app (op ⦋0⦌) ≫ ·) (φ.1.naturality θ)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (tensorForms S₀.1).map θ) h0).trans (Category.assoc _ _ _))))

/-- The value at the first vertex of a simplex of maps of tuples is its map of positions. -/
lemma vertexValue_moduleTuplesToFinPtd {X Y : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ}
    (s : (sHom X Y).obj d) :
    CoherentNerve.vertexValue.{u, u + 1} (moduleTuplesToFinPtd k) s =
      (s.1.app d (𝟙 d)).indexHom := by
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  exact (congrArg (fun η => (s.1.app (op ⦋0⦌) η).indexHom)
    ((Category.comp_id θ).trans (Category.id_comp θ).symm)).trans
      (indexHom_restrict k s.1 (𝟙 d) θ)

variable (X : SemifreeTuple k) {S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  (φ₀ : X.alg.1 ⟶ S.1) {m : ℕ} (α : X.index ⟶ InfinityCat.FinPtd.of.{u} m)

/-- The tuple of the tensor products, over the fibres of `α`, of the base changes along a map of
algebras. -/
noncomputable def transportTuple : SemifreeTuple k :=
  ⟨S, InfinityCat.FinPtd.of m, fun j => semifreeTensor φ₀.hom X.obj (fibre α j)⟩

variable {X φ₀ α}

/-- The morphism at one level that sends tuples of generators to their generators in the tensor
products. -/
theorem exists_transportLevel {n : SimplexCategoryᵒᵖ}
    (ψ : (tensorForms X.alg.1).obj n ⟶ (tensorForms S.1).obj n)
    (hψ : (constIncl X.alg.1).app n ≫ ψ = φ₀ ≫ (constIncl S.1).app n) :
    ∃ G : X.level n ⟶ (transportTuple X φ₀ α).level n, G.algHom = ψ ∧ ∃ _ : G.indexHom = α,
      ∀ (j : Fin m) (b : Gens X.obj (fibre α j)),
        (G.maps j).toFun (genTuple (M := X.levelModule n) (S := fibre α j) b) =
          (((transportTuple X φ₀ α).levelModule n j).gen b).val := by
  have hsq : ((constIncl X.alg.1).app n).hom ≫ ψ.hom = φ₀.hom ≫ ((constIncl S.1).app n).hom :=
    congrArg InducedCategory.Hom.hom hψ
  choose g hg using fun j : Fin m => exists_baseChangeMultilinearMap X.obj hsq
    (semifreeTensorMap φ₀.hom X.obj (fibre α j))
  refine ⟨⟨ψ, α, g⟩, rfl, rfl, fun j b => ?_⟩
  change (g j).toFun (genTuple (M := X.levelModule n) (S := fibre α j) b) = _
  refine (congrArg (g j).toFun
    (baseChangeElements_genTuple X.obj ((constIncl X.alg.1).app n).hom b).symm).trans
      ((hg j _).trans ?_)
  rw [semifreeTensorMap_genTuple]
  change Finsupp.mapRange.addMonoidHom
      ((constIncl S.1).app n).hom.toAlgHom.toRingHom.toAddMonoidHom (Finsupp.single b 1) =
    Finsupp.single b 1
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  exact congrArg _ (map_one ((constIncl S.1).app n).hom.toAlgHom)

variable {X Y : (moduleTuples k).Obj} (e : X ⟶ Y)

/-- A map of tuples that, at every level, sends the tuples of generators over each position to
the generators there is strictly coCartesian. -/
theorem isStrictlyCoCartesianPair_of_genTuple
    (b : ∀ (n : SimplexCategoryᵒᵖ) (j : Fin (SemifreeTuple.index Y).card),
      (SemifreeTuple.obj Y j).basis ≃
        Gens ((show SemifreeTuple k from X).levelModule n) (fibre (e.1.app n).indexHom j))
    (he : ∀ (n : SimplexCategoryᵒᵖ) (j : Fin (SemifreeTuple.index Y).card) (i),
      ((e.1.app n).maps j).value (genTuple (b n j i)) =
        ((show SemifreeTuple k from Y).levelModule n j).gen i) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) e := by
  intro W d x g β hx hxβ
  let X₀ : SemifreeTuple k := X
  let Y₀ : SemifreeTuple k := Y
  let W₀ : SemifreeTuple k := W
  let E := e.1.app d
  let F : X₀.level d ⟶ W₀.level d := x.1.app d (𝟙 d)
  let gd : (tensorForms Y₀.alg.1).obj d ⟶ (tensorForms W₀.alg.1).obj d := g.1.app d (𝟙 d)
  have hFA : F.algHom = E.algHom ≫ gd :=
    congrArg (fun s => s.1.app d (𝟙 d)) hx
  let β₀ : Y₀.index ⟶ W₀.index := β
  have hFI : F.indexHom = E.indexHom ≫ β₀ := by
    have h := (vertexValue_moduleTuplesToFinPtd x).symm.trans hxβ
    have hE : (e.1.app (op ⦋0⦌)).indexHom = E.indexHom := by
      have := congrArg ModuleTuple.Hom.indexHom
        (e.1.naturality (SimplexCategory.const ⦋0⦌ d.unop 0).op)
      change 𝟙 _ ≫ (e.1.app (op ⦋0⦌)).indexHom = E.indexHom ≫ 𝟙 _ at this
      exact (Category.id_comp _).symm.trans (this.trans (Category.comp_id _))
    rw [← hE]
    exact h
  have key : ∀ l : Fin W₀.index.card,
      ∃! G : MultilinearMap gd.hom (Y₀.level d).obj (fibre β₀ l) ((W₀.level d).obj l),
        ∀ i, (MultilinearMap.comp E.maps G (isPreimage_fibre E.indexHom β₀ l)).toFun i =
          (F.maps l).toFun i := by
    intro l
    have hF : ∀ (χ : (X₀.level d).alg ⟶ (W₀.level d).alg) (γ : X₀.index ⟶ W₀.index),
        χ = F.algHom → γ = F.indexHom →
        ∃ F' : MultilinearMap χ.hom (X₀.level d).obj (fibre γ l) ((W₀.level d).obj l),
          F'.toFun = (F.maps l).toFun := by
      rintro _ _ rfl rfl
      exact ⟨_, rfl⟩
    obtain ⟨F', hF'⟩ := hF _ _ hFA.symm hFI.symm
    obtain ⟨G, hG, huniq⟩ := existsUnique_comp_eq (M₀ := X₀.levelModule d)
      (Y := Y₀.levelModule d) E.maps (b d) (he d) (isPreimage_fibre E.indexHom β₀ l) F'
    exact ⟨G, fun i => (congrArg (fun H => H.toFun i) hG).trans (congrFun hF' i),
      fun G' hG' => huniq G' (MultilinearMap.ext fun i => (hG' i).trans (congrFun hF' i).symm)⟩
  choose G hG huniq using key
  obtain ⟨H, hHA, hHG⟩ := exists_tupleSimplex g.1
    (⟨gd, β₀, G⟩ : Y₀.level d ⟶ W₀.level d) rfl
  have hHmem : H ∈ (tupleMaps Y₀ W₀).obj d := by
    change (algebraPart Y₀ W₀).app d H ∈ (mapsUnderForms Y₀.alg.1 W₀.alg.1).obj d
    rw [hHA]
    exact g.2
  have hval : ∀ y : (sHom Y W).obj d, ((moduleTuplesToAlgebras k).map Y W).app d y = g →
      CoherentNerve.vertexValue.{u, u + 1} (moduleTuplesToFinPtd k) y = β →
      (CoherentNerve.sComp (CoherentNerve.constSimplex e d) y = x ↔
        y.1.app d (𝟙 d) = (⟨gd, β₀, G⟩ : Y₀.level d ⟶ W₀.level d)) := by
    intro y hyg hyβ
    have hyA : (y.1.app d (𝟙 d)).algHom = gd := congrArg (fun s => s.1.app d (𝟙 d)) hyg
    have hyI : (y.1.app d (𝟙 d)).indexHom = β₀ :=
      (vertexValue_moduleTuplesToFinPtd y).symm.trans hyβ
    constructor
    · intro hyx
      have h : E ≫ y.1.app d (𝟙 d) = F := congrArg (fun s => s.1.app d (𝟙 d)) hyx
      have key : ∀ K : Y₀.level d ⟶ W₀.level d, K.algHom = gd → K.indexHom = β₀ → E ≫ K = F →
          K = (⟨gd, β₀, G⟩ : Y₀.level d ⟶ W₀.level d) := by
        rintro ⟨χ, γ, Gy⟩ (hχ : χ = gd) (hγ : γ = β₀) hK
        subst hχ hγ
        refine congrArg (ModuleTuple.Hom.mk (X := Y₀.level d) (Y := W₀.level d) gd β₀)
          (funext fun l => huniq l (Gy l) fun i => ?_)
        exact congrArg (fun K : X₀.level d ⟶ W₀.level d => (K.maps l).toFun i) hK
      exact key _ hyA hyI h
    · intro hy
      refine Subtype.ext (tupleSimplex_ext ?_ ?_)
      · refine Eq.trans ?_ (congrArg Subtype.val hx).symm
        exact congrArg (fun t => (CoherentNerve.sComp (C := (semifreeAlgebras k).Obj)
          (CoherentNerve.constSimplex
            ((CoherentNerve.underlying (moduleTuplesToAlgebras k)).map e) d)
            t).1) hyg
      · change E ≫ y.1.app d (𝟙 d) = F
        rw [hy]
        exact ModuleTuple.Hom.ext hFA.symm hFI.symm fun l i => hG l i
  have hHA' : ((moduleTuplesToAlgebras k).map Y W).app d ⟨H, hHmem⟩ = g := Subtype.ext hHA
  have hHI : CoherentNerve.vertexValue.{u, u + 1} (moduleTuplesToFinPtd k)
      (show (sHom Y W).obj d from ⟨H, hHmem⟩) = β :=
    (vertexValue_moduleTuplesToFinPtd (show (sHom Y W).obj d from ⟨H, hHmem⟩)).trans
      (congrArg ModuleTuple.Hom.indexHom hHG)
  refine ⟨⟨H, hHmem⟩, ⟨⟨hHA', hHI⟩, (hval _ hHA' hHI).2 hHG⟩, ?_⟩
  rintro y ⟨⟨hyg, hyβ⟩, hyx⟩
  refine Subtype.ext (tupleSimplex_ext ?_ ?_)
  · exact (congrArg Subtype.val hyg).trans hHA.symm
  · exact ((hval y hyg hyβ).1 hyx).trans hHG.symm

/-- Every map out of the algebra and the index of a tuple lifts to a strictly coCartesian map to
the tuple of tensor products. -/
theorem exists_strictlyCoCartesian_transportTuple (X : (moduleTuples k).Obj)
    (Z : (semifreeAlgebras k).Obj)
    (i : InfinityCat.FinPtd.{u + 1}) (φ : (moduleTuplesToAlgebras k).obj X ⟶ Z)
    (α : (moduleTuplesToFinPtd k).obj X ⟶ i) :
    ∃ (φ₀ : (show SemifreeTuple k from X).alg.1 ⟶
        (show {A : CommDGAlgCat.{u} k // IsSemifree A} from Z).1)
      (e : X ⟶ (transportTuple (show SemifreeTuple k from X) φ₀ (m := i.card) α :
        (moduleTuples k).Obj))
      (hG : (moduleTuplesToAlgebras k).obj (transportTuple (show SemifreeTuple k from X) φ₀
        (m := i.card) α : (moduleTuples k).Obj) = Z)
      (hH : (moduleTuplesToFinPtd k).obj (transportTuple (show SemifreeTuple k from X) φ₀
        (m := i.card) α : (moduleTuples k).Obj) = i),
      (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map e ≫ eqToHom hG = φ ∧
        (moduleTuplesToFinPtd k).map e ≫ eqToHom hH = α ∧
          CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
            (moduleTuplesToFinPtd k) e := by
  obtain ⟨φ₀, hφ₀⟩ := exists_constants_map φ
  let X₀ : SemifreeTuple k := X
  let α₀ : X₀.index ⟶ InfinityCat.FinPtd.of.{u} i.card := α
  choose L hLA hLI hLv using fun n => exists_transportLevel (X := X₀) (φ₀ := φ₀) (α := α₀)
    (φ.1.app n) (hφ₀ n)
  let Y₀ : SemifreeTuple k := transportTuple X₀ φ₀ α₀
  have hnat : ∀ {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n'),
      X₀.levelMap f ≫ L n' = L n ≫ Y₀.levelMap f := by
    intro n n' f
    refine X₀.hom_ext_gen ?_ ?_ fun j => ?_
    · change (tensorForms X₀.alg.1).map f ≫ (L n').algHom =
        (L n).algHom ≫ (tensorForms Y₀.alg.1).map f
      rw [hLA, hLA]
      exact φ.1.naturality f
    · exact (Category.id_comp _).trans ((hLI n').trans ((hLI n).symm.trans
        (Category.comp_id _).symm))
    have main : ∀ T : Finset (Fin X₀.index.card), T = fibre α₀ j →
        ∀ b : Gens (X₀.levelModule n) T,
          ((X₀.levelMap f ≫ L n').maps j).toFun (genTuple b) =
            ((L n ≫ Y₀.levelMap f).maps j).toFun (genTuple b) := by
      rintro T rfl b
      refine (levelMap_comp_maps f (L n') j (genTuple b)).trans
        (Eq.trans ?_ (comp_levelMap_maps f (L n) j (genTuple b)).symm)
      refine (congrArg ((L n').maps j).toFun (X₀.mapTuple_restrict_genTuple f b)).trans
        ((hLv n' j b).trans (Eq.trans ?_ (congrArg (Y₀.restrict f j) (hLv n j b)).symm))
      refine Eq.symm ?_
      change Finsupp.mapRange.addMonoidHom
          ((tensorForms Y₀.alg.1).map f).hom.toAlgHom.toRingHom.toAddMonoidHom
            (Finsupp.single b 1) = Finsupp.single b 1
      rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
      exact congrArg _ (map_one ((tensorForms Y₀.alg.1).map f).hom.toAlgHom)
    exact main _ (congrArg (fun γ => fibre γ j) ((Category.id_comp _).trans (hLI n')))
  let Y : (moduleTuples k).Obj := Y₀
  let e : X ⟶ Y := ⟨{ app := L, naturality := fun _ _ f => hnat f }, fun n _ => by
    change (formsIncl X₀.alg.1).app n ≫ (L n).algHom = _
    rw [hLA]
    exact φ.2 n (SimplexCategory.const n.unop ⦋0⦌ 0).op⟩
  refine ⟨φ₀, e, rfl, rfl, ?_, ?_, ?_⟩
  · refine (Category.comp_id _).trans (Subtype.ext (NatTrans.ext (funext fun n => ?_)))
    exact hLA n
  · exact (Category.comp_id _).trans (hLI (op ⦋0⦌))
  · refine isStrictlyCoCartesianPair_of_genTuple e
      (fun n j => Equiv.cast (congrArg (fun γ => Gens X₀.obj (fibre γ j)) (hLI n).symm))
      fun n j b => ?_
    have main : ∀ (γ : X₀.index ⟶ Y₀.index) (h : α₀ = γ), (L n).indexHom = γ →
        ((L n).maps j).value (genTuple (M := X₀.levelModule n) (S := fibre γ j)
          (Equiv.cast (congrArg (fun γ => Gens X₀.obj (fibre γ j)) h) b)) =
            (Y₀.levelModule n j).gen b := by
      rintro _ rfl hγ
      refine DGModule.Homog.ext ?_ (hLv n j b)
      change ∑ a ∈ fibre (L n).indexHom j, _ = _
      rw [hγ]
      exact sum_degree_genTuple (M := X₀.levelModule n) b
    exact main _ (hLI n).symm rfl

/-- Every map out of the algebra and the index of a tuple lifts to a strictly coCartesian map of
tuples. -/
theorem exists_strictlyCoCartesian_lift (X : (moduleTuples k).Obj) (Z : (semifreeAlgebras k).Obj)
    (i : InfinityCat.FinPtd.{u + 1}) (φ : (moduleTuplesToAlgebras k).obj X ⟶ Z)
    (α : (moduleTuplesToFinPtd k).obj X ⟶ i) :
    ∃ (Y : (moduleTuples k).Obj) (e : X ⟶ Y) (hG : (moduleTuplesToAlgebras k).obj Y = Z)
      (hH : (moduleTuplesToFinPtd k).obj Y = i),
      (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map e ≫ eqToHom hG = φ ∧
        (moduleTuplesToFinPtd k).map e ≫ eqToHom hH = α ∧
          CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
            (moduleTuplesToFinPtd k) e :=
  let ⟨_, e, hG, hH, h⟩ := exists_strictlyCoCartesian_transportTuple X Z i φ α
  ⟨_, e, hG, hH, h⟩

variable (k)

/-- Over a `ℚ`-algebra the family of modules is a coCartesian fibration over semifree algebras
times pointed finite sets. -/
theorem isCoCartesianFibration_moduleFamilyProj [Algebra ℚ k] :
    InfinityCat.IsCoCartesianFibration (moduleFamilyProj k) :=
  CoherentNerve.isCoCartesianFibration_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map exists_strictlyCoCartesian_lift

end DerivedGeometry
