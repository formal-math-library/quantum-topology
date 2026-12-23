import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCell
import Canon.Lemmas.DerivedGeometry.DGModule.StrictHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.StrictTensor
import Canon.Lemmas.InfinityCat.Operators.Dualisable

/-!
# Semifree modules in the monoidal homotopy category of modules

The tensor product of semifree modules is their tensor product in the monoidal homotopy category
of modules over a semifree algebra, naturally in maps of the first factor given on generators. So
a map from the unit into a tensor product factors through the tensor product with a finite
submodule of the first factor.

## Main definitions and results

* `DerivedGeometry.moduleColour R M`: a semifree module in the homotopy category.
* `DerivedGeometry.pairTensorIso M N`: the comparison of tensor products.
* `DerivedGeometry.exists_unit_factor_cellSub`: the factorisation through a finite submodule.
-/

universe u

open CategoryTheory SSet InfinityCat InfinityCat.Operators MonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- The modules over `R`, bundled. -/
noncomputable abbrev modTensorCategory : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨(Mod (algebraVertex R) : SSet.{u + 1}), modProj (algebraVertex R),
    isSymmetricMonoidal_modProj R⟩

variable (R) in
/-- The monoidal homotopy category of modules over `R`. -/
abbrev HomotopyMod :=
  Colours (isOperatorCategory_homotopyIndex (modTensorCategory R))

variable (R) in
/-- A semifree module in the monoidal homotopy category, by its strict tuple. -/
noncomputable def moduleColour (M : SemifreeModule R.1.obj) : HomotopyMod R :=
  ⟨(strictToHomotopy R).obj (oneOperators R M), strictToHomotopy_obj_index R _⟩

omit [Algebra ℚ k] in
/-- The vertex of a strict tuple is that of its modules. -/
theorem moduleObject_val (M : SemifreeModule R.1.obj) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (Mod (algebraVertex R) : SSet.{u + 1}))
        (moduleObject R M).1 = (strictToHomotopy R).obj (oneOperators R M) :=
  congrArg Truncated.HomotopyCategory.mk (Subtype.ext
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _)
      (ComposableArrows.ext₀ (F := _) (G := _) rfl)))

/-- The colour of a module object is that of the module. -/
theorem colour_moduleObject (M : SemifreeModule R.1.obj) :
    (underlyingToColours (modTensorCategory R)).obj
      (Truncated.HomotopyCategory.mk (moduleObject R M)) = moduleColour R M :=
  Subtype.ext (moduleObject_val M)

/-- The class of a strict operation into a module. -/
noncomputable abbrev strictOp {X : SemifreeOperators R.1} {M : SemifreeModule R.1.obj}
    (F : X ⟶ oneOperators R M) : (strictToHomotopy R).obj X ⟶ (moduleColour R M).1 :=
  (strictToHomotopy R).map F

/-- A chain map, in the monoidal homotopy category. -/
noncomputable def chainColourHom {M N : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ N.toDGModule) : moduleColour R M ⟶ moduleColour R N :=
  ⟨(strictToHomotopy R).map (chainMapHom (DGModule.homCycleOfHom f)),
    isHomLift_strictToHomotopy R (X := oneOperators R M) (Y := oneOperators R N)
      (chainMapHom (DGModule.homCycleOfHom f)) rfl rfl (α := 𝟙 _) HEq.rfl⟩

/-- A strict map out of a pair with values given on generators is universal. -/
theorem isUniversalArrow_strictOp {X : SemifreeOperators R.1} {M : SemifreeModule R.1.obj}
    (F : X ⟶ oneOperators R M)
    (h : ∃ b : ∀ j, ((oneOperators R M).obj j).basis ≃ Gens X.obj (Koszul.fibre F.1.indexHom j),
      ∀ j i, (F.1.maps j).value (genTuple (b j i)) = ((oneOperators R M).obj j).gen i) :
    IsUniversalArrow (homotopyIndex (modTensorCategory R).proj) (strictOp F) :=
  isUniversalArrow_edgeClass (modTensorCategory R)
    (isCoCartesianEdge_strictEdge R F h.choose h.choose_spec)

/-- The selection of a strict operation is its map of positions. -/
theorem selection_strictOp {X : SemifreeOperators R.1} {M : SemifreeModule R.1.obj}
    (F : X ⟶ oneOperators R M) :
    selection (P := homotopyIndex (modTensorCategory R).proj) (x := moduleColour R M)
      (strictOp F) = F.1.indexHom :=
  (congrArg (· ≫ eqToHom _) (strictToHomotopy_index R F)).trans (Category.comp_id _)

/-- The two projections of a pair select disjointly. -/
theorem disjoint_pairProjection (M N : SemifreeModule R.1.obj) :
    InfinityCat.Operators.Disjoint
      (selection (P := homotopyIndex (modTensorCategory R).proj) (x := moduleColour R M)
        (strictOp (tupleProjection (pairTuple M N) (0 : Fin 2))))
      (selection (P := homotopyIndex (modTensorCategory R).proj) (x := moduleColour R N)
        (strictOp (tupleProjection (pairTuple M N) (1 : Fin 2)))) := by
  exact Eq.mpr (congrArg₂ InfinityCat.Operators.Disjoint (selection_strictOp _)
    (selection_strictOp _)) (disjoint_rho (show (0 : Fin 2) ≠ 1 by decide))

/-- The combination of the projections of a pair. -/
noncomputable abbrev pairCombine (M N : SemifreeModule R.1.obj) :
    (strictToHomotopy R).obj (pairTuple M N) ⟶
      (tensorColour (isOperatorCategory_homotopyIndex (modTensorCategory R))
        (moduleColour R M) (moduleColour R N)).1 :=
  combine _ (strictOp (tupleProjection (pairTuple M N) (0 : Fin 2)))
    (strictOp (tupleProjection (pairTuple M N) (1 : Fin 2))) (disjoint_pairProjection M N)

theorem isUniversalArrow_pairCombine (M N : SemifreeModule R.1.obj) :
    IsUniversalArrow (homotopyIndex (modTensorCategory R).proj) (pairCombine M N) :=
  isUniversalArrow_combine _ _
    (isUniversalArrow_strictOp _ (exists_tupleProjection_gensEquiv (pairTuple M N) (0 : Fin 2)))
    (isUniversalArrow_strictOp _ (exists_tupleProjection_gensEquiv (pairTuple M N) (1 : Fin 2)))

/-- The universal bilinear map selects both positions. -/
theorem selection_pairMul (M N : SemifreeModule R.1.obj) :
    selection (P := homotopyIndex (modTensorCategory R).proj)
        (x := moduleColour R (pairTensor M N)) (strictOp (pairMul M N)) =
      selection (pairCombine M N) := by
  refine (selection_strictOp _).trans (Eq.trans ?_ (selection_combine _ _ _ _).symm)
  exact fold_two.trans (congrArg₂ InfinityCat.Operators.union
    (selection_strictOp (tupleProjection (pairTuple M N) (0 : Fin 2))).symm
    (selection_strictOp (tupleProjection (pairTuple M N) (1 : Fin 2))).symm)

/-- The tensor product of semifree modules is that of the homotopy category. -/
noncomputable def pairTensorIso (M N : SemifreeModule R.1.obj) :
    moduleColour R (pairTensor M N) ≅ moduleColour R M ⊗ moduleColour R N :=
  descIso (f := strictOp (pairMul M N)) (g := pairCombine M N)
    (isUniversalArrow_strictOp _ (exists_pairMul_gensEquiv M N))
    (isUniversalArrow_pairCombine M N) (selection_pairMul M N)

theorem pairMul_pairTensorIso (M N : SemifreeModule R.1.obj) :
    strictOp (pairMul M N) ≫ (pairTensorIso M N).hom.1 = pairCombine M N := by
  refine fac_desc (hf := isUniversalArrow_strictOp _ (exists_pairMul_gensEquiv M N))
    (h := selection_pairMul M N)

/-- The comparison is natural in maps of both factors. -/
theorem pairTensorIso_natural₂ {M M' N N' : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ M'.toDGModule) (f' : N.toDGModule ⟶ N'.toDGModule)
    (g : (pairTensor M N).toDGModule ⟶ (pairTensor M' N').toDGModule)
    (hg : pairMul M N ≫ chainMapHom (DGModule.homCycleOfHom g) =
      pairMap f f' ≫ pairMul M' N') :
    chainColourHom g ≫ (pairTensorIso M' N').hom =
      (pairTensorIso M N).hom ≫ (chainColourHom f ⊗ₘ chainColourHom f') := by
  obtain ⟨h₀, h₁⟩ := pairMap_tupleProjection f f'
  refine colourHom_ext (isUniversalArrow_strictOp _ (exists_pairMul_gensEquiv M N)) ?_
  have hl : strictOp (pairMul M N) ≫ (chainColourHom g ≫ (pairTensorIso M' N').hom).1 =
      (strictToHomotopy R).map (pairMap f f') ≫ pairCombine M' N' := by
    rw [← pairMul_pairTensorIso]
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
    refine congrArg (· ≫ (pairTensorIso M' N').hom.1) ?_
    exact ((strictToHomotopy R).map_comp _ _).symm.trans
      ((congrArg (strictToHomotopy R).map hg).trans ((strictToHomotopy R).map_comp _ _))
  refine hl.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ (chainColourHom f ⊗ₘ chainColourHom f').1)
    (pairMul_pairTensorIso M N).symm)
  refine (comp_combine _ _ _ _ _).trans (Eq.trans ?_ (combine_tensorMap _ _ _ _ _ _).symm)
  refine combine_congr _ ?_ ?_ _
  · exact ((strictToHomotopy R).map_comp _ _).symm.trans
      ((congrArg (strictToHomotopy R).map h₀).trans ((strictToHomotopy R).map_comp _ _))
  · exact ((strictToHomotopy R).map_comp _ _).symm.trans
      ((congrArg (strictToHomotopy R).map h₁).trans ((strictToHomotopy R).map_comp _ _))

/-- The comparison is natural in maps of the first factor given on generators. -/
theorem pairTensorIso_natural {M M' N : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ M'.toDGModule)
    (g : (pairTensor M N).toDGModule ⟶ (pairTensor M' N).toDGModule)
    (hg : pairMul M N ≫ chainMapHom (DGModule.homCycleOfHom g) =
      pairMap f (𝟙 _) ≫ pairMul M' N) :
    chainColourHom g ≫ (pairTensorIso M' N).hom =
      (pairTensorIso M N).hom ≫ chainColourHom f ▷ moduleColour R N := by
  refine (pairTensorIso_natural₂ f (𝟙 _) g hg).trans ?_
  rw [show chainColourHom (R := R) (𝟙 N.toDGModule) = 𝟙 (moduleColour R N) from
    Subtype.ext ((congrArg (strictToHomotopy R).map
      (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl))).trans
        ((strictToHomotopy R).map_id _)), tensorHom_id]

omit [Algebra ℚ k] in
/-- Tuples of generators of a pair with equal members are equal. -/
theorem pairGens_ext {M N : SemifreeModule R.1.obj} {b b' : Gens (pairTuple M N).obj Finset.univ}
    (h₀ : b ⟨0, Finset.mem_univ _⟩ = b' ⟨0, Finset.mem_univ _⟩)
    (h₁ : b ⟨1, Finset.mem_univ _⟩ = b' ⟨1, Finset.mem_univ _⟩) : b = b' := by
  funext a
  obtain ⟨a, ha⟩ := a
  revert ha
  refine Fin.cases (fun _ => h₀) (fun i => ?_) a
  exact Fin.cases (fun _ => h₁) (fun i => i.elim0) i

/-- A map from the unit into a tensor product factors through the tensor product with a finite
submodule of the first factor. -/
theorem exists_unit_factor_cellSub {M N : SemifreeModule R.1.obj}
    (η : 𝟙_ (HomotopyMod R) ⟶ moduleColour R M ⊗ moduleColour R N) :
    ∃ (t : Finset M.basis) (ht : M.IsCellClosed t)
      (η' : 𝟙_ (HomotopyMod R) ⟶ moduleColour R (M.cellSub t ht) ⊗ moduleColour R N),
      η' ≫ chainColourHom (SemifreeModule.cellIncl ht) ▷ moduleColour R N = η := by
  classical
  let hP := isOperatorCategory_homotopyIndex (modTensorCategory R)
  let E := (strictToHomotopy R).obj (emptyOperators R)
  obtain ⟨F, hF⟩ := exists_strictToHomotopy_map (isSymmetricMonoidal_modProj R)
    (Y := oneOperators R (pairTensor M N)) (unitOp hP E ≫ (η ≫ (pairTensorIso M N).inv).1)
  let z : (pairTensor M N).basis →₀ R.1.obj.carrier :=
    (F.1.maps (0 : Fin 1)).toFun fun a : Fin 0 => a.elim0
  have hz : z ∈ (pairTensor M N).degSubgroup 0 := by
    have h := (F.1.maps (0 : Fin 1)).mem' fun a : Fin 0 => a.elim0
    exact cast (congrArg (fun n => z ∈ (pairTensor M N).degSubgroup n)
      (Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0)) h
  have hdz : (pairTensor M N).toDGModule.d z = 0 :=
    ((F.1.maps (0 : Fin 1)).d_apply' _).trans (Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0)
  obtain ⟨t, hst, ht⟩ := M.exists_finset_isCellClosed
    (z.support.image fun b => b ⟨0, Finset.mem_univ _⟩)
  let S := M.cellSub t ht
  obtain ⟨g, ι, hg, hgι, hι⟩ := exists_tensor_map (M := S) N (SemifreeModule.cellIncl ht)
    (SemifreeModule.cellVal ht) (fun i => SemifreeModule.mapBasis_gen _ _ _ i) fun _ => rfl
  let T := pairTensor S N
  have hg' : ∀ y : T.basis →₀ R.1.obj.carrier,
      g.toLinearMap y = Finsupp.mapDomain ι y := fun y =>
    (T.apply_eq_extend g y).trans ((congrArg
      (fun v : T.basis → (pairTensor M N).toDGModule.carrier => T.extend _ v y) (funext hgι)).trans
        (SemifreeModule.extend_gen_comp (M := T) (M' := pairTensor M N) ι y))
  have hinj : Function.Injective ι := fun b b' h => pairGens_ext
    (Subtype.ext ((hι b).1.symm.trans ((congrFun h ⟨0, Finset.mem_univ _⟩).trans (hι b').1)))
    ((hι b).2.symm.trans ((congrFun h ⟨1, Finset.mem_univ _⟩).trans (hι b').2))
  let w : T.basis →₀ R.1.obj.carrier := z.comapDomain ι hinj.injOn
  have hw : g.toLinearMap w = z := by
    refine (hg' w).trans (Finsupp.mapDomain_comapDomain ι hinj z fun b hb => ?_)
    have hb' : b ⟨0, Finset.mem_univ _⟩ ∈ (t : Set M.basis) :=
      hst (Finset.mem_image_of_mem _ hb)
    let b' : T.basis := fun a => Fin.cases
      (motive := fun l => ((pairTuple S N).obj l).basis) ⟨b ⟨0, Finset.mem_univ _⟩, hb'⟩
      (fun i => Fin.cases (motive := fun l => ((pairTuple S N).obj l.succ).basis)
        (b ⟨1, Finset.mem_univ _⟩) (fun i => i.elim0) i) a.1
    exact ⟨b', pairGens_ext (hι b').1 (hι b').2⟩
  have hwd : T.toDGModule.d w = 0 := by
    have h := g.map_d w
    rw [hw, hdz] at h
    exact Finsupp.mapDomain_injective hinj
      (((hg' _).symm.trans h).trans Finsupp.mapDomain_zero.symm)
  have hwm : w ∈ T.degSubgroup 0 := fun b => by
    have h := hz (ι b)
    have hdeg : (pairTensor M N).degree (ι b) = T.degree b := by
      show ∑ a : (Finset.univ : Finset (Fin 2)), ((pairTuple M N).obj a.1).degree (ι b a) =
        ∑ a : (Finset.univ : Finset (Fin 2)), ((pairTuple S N).obj a.1).degree (b a)
      refine Finset.sum_congr rfl fun a _ => ?_
      obtain ⟨a, ha⟩ := a
      revert ha
      refine Fin.cases (fun _ _ => congrArg M.degree (hι b).1) (fun i => ?_) a
      exact Fin.cases (fun _ _ => congrArg N.degree (hι b).2) (fun i => i.elim0) i
    rw [hdeg] at h
    exact h
  let G : emptyOperators R ⟶ oneOperators R T :=
    ⟨⟨𝟙 R.1, FinPtd.fold.{u} 0, fun _ =>
      { toFun := fun _ => w
        mem' := fun x => by
          rw [show ∑ a ∈ _, (x a).degree = (0 : ℤ) from
            Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0]
          exact hwm
        congr' := fun _ => rfl
        map_add' := fun {a} => (show Fin 0 from a).elim0
        map_smul' := fun {a} => (show Fin 0 from a).elim0
        d_apply' := fun x => hwd.trans
          (Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0).symm }⟩, rfl⟩
  have hGF : G ≫ chainMapHom (DGModule.homCycleOfHom g) = F := by
    refine Subtype.ext (ModuleTuple.Hom.ext ((Category.comp_id _).trans F.2.symm)
      (funext fun a => (show Fin 0 from a).elim0) fun j x => ?_)
    obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
    refine (comp_maps_eq_of_not_crosses G (chainMapHom _) (0 : Fin 1)
      (fun (a : Fin 0) => a.elim0) x (fun _ => ⟨0, w, hwm⟩)
      fun b _ => ⟨rfl, Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0⟩).trans ?_
    exact hw.trans ((F.1.maps (0 : Fin 1)).congr' fun (a : Fin 0) _ => a.elim0)
  let η' : 𝟙_ (HomotopyMod R) ⟶ moduleColour R T :=
    desc (isUniversalArrow_unitOp hP E) (strictOp G) (by
      rw [selection_unitOp, selection_strictOp]
      funext a
      exact (show Fin 0 from a).elim0)
  refine ⟨t, ht, η' ≫ (pairTensorIso S N).hom, ?_⟩
  rw [Category.assoc, ← pairTensorIso_natural _ g hg, ← Category.assoc, ← Iso.eq_comp_inv]
  refine colourHom_ext (isUniversalArrow_unitOp hP E) ?_
  refine Eq.trans ?_ hF
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (chainColourHom g).1) fac_desc).trans ?_
  exact ((strictToHomotopy R).map_comp _ _).symm.trans (congrArg (strictToHomotopy R).map hGF)

end DerivedGeometry
