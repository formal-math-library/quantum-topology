import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitDetects
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.DerivedGeometry.DGModule.ColourMaps
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitLinear
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible

/-!
# The shifts of the unit in the monoidal homotopy category of modules

Over a semifree algebra `R` the shifts of the unit are invertible, tensor like the integers, and
corepresent homology; the endomorphisms of the unit are `H₀ R`, which so acts on every module by
multiplication.  If `R` has homology in degree zero only, there are no maps between different
shifts, and a module with finitely many homology modules, all finite free, is a finite sum of
shifts of the unit.

These are the inputs at an affine point of `ProperPushforward.homology_at_point`.

## Main results

* `DerivedGeometry.exists_unitShifts`
* `DerivedGeometry.exists_shiftColour_decomposition`
* `DerivedGeometry.exists_unitShifts_of_discrete`
-/

universe w v u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat InfinityCat.Operators
  MonoidalCategory InfinityFoundations
  ProperPushforward

noncomputable section

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

open DGModule (homClass homCycleOfHom homHomology homCycles homComp homId)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- The shift by `n` of the unit, in the monoidal homotopy category. -/
abbrev shiftColour (n : ℤ) : HomotopyMod R :=
  moduleColour R ((SemifreeModule.unit R.1.obj).shift n)

section Whisker

variable {M : Type*} [Category M] [MonoidalCategory M]

/-- Tensoring with an object with an inverse is injective on maps. -/
theorem whiskerRight_injective_of_iso_unit {X Y : M} (u : X ⊗ Y ≅ 𝟙_ M) {A B : M}
    {f g : A ⟶ B} (h : f ▷ X = g ▷ X) : f = g := by
  have h₁ : f ▷ (X ⊗ Y) = g ▷ (X ⊗ Y) := by simp only [whiskerRight_tensor, h]
  have h₂ : f ▷ (𝟙_ M) = g ▷ (𝟙_ M) := by
    rw [← cancel_epi (A ◁ u.hom), whisker_exchange, whisker_exchange, h₁]
  simpa using h₂

/-- Tensoring with an object with an inverse is bijective on maps. -/
theorem whiskerRight_bijective_of_iso_unit {X Y : M} (u : X ⊗ Y ≅ 𝟙_ M) (v : Y ⊗ X ≅ 𝟙_ M)
    (A B : M) : Function.Bijective fun f : A ⟶ B => f ▷ X := by
  refine ⟨fun f g h => whiskerRight_injective_of_iso_unit u h, fun g => ?_⟩
  let f : A ⟶ B := (ρ_ A).inv ≫ A ◁ u.inv ≫ (α_ A X Y).inv ≫ g ▷ Y ≫ (α_ B X Y).hom ≫
    B ◁ u.hom ≫ (ρ_ B).hom
  refine ⟨f, whiskerRight_injective_of_iso_unit v ?_⟩
  change f ▷ X ▷ Y = g ▷ Y
  have h : (α_ A X Y).hom ≫ f ▷ (X ⊗ Y) ≫ (α_ B X Y).inv = g ▷ Y := by
    have e : f ▷ (X ⊗ Y) = A ◁ u.hom ≫ f ▷ 𝟙_ M ≫ B ◁ u.inv := by
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, u.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [e]
    simp [f, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simpa [whiskerRight_tensor] using h

end Whisker

section Sum

variable {A : Type*} [CommRing A] {M : Type*} [Category M] [Preadditive M] [Linear A M]

/-- Composition into a finite sum of objects without maps between different degrees is bijective
if the inclusions of each degree are a basis. -/
theorem bijective_comp_desc (c : ℤ → M) (hend : ∀ n, Function.Bijective fun r : A => r • 𝟙 (c n))
    (hzero : ∀ i j, i ≠ j → ∀ f : c i ⟶ c j, f = 0) {ι : Type} [Fintype ι] (deg : ι → ℤ)
    [HasBiproduct fun t => c (deg t)] {N : M} (inc : ∀ t, c (deg t) ⟶ N) (m : ℤ)
    {κ : Type*} [Fintype κ] (j : κ → ι) (hj : ∀ i, deg (j i) = m) (hinj : Function.Injective j)
    (hsurj : ∀ t, deg t = m → ∃ i, j i = t) (b : Module.Basis κ A (c m ⟶ N))
    (hb : ∀ i, eqToHom (congrArg c (hj i).symm) ≫ inc (j i) = b i) :
    Function.Bijective fun x : c m ⟶ ⨁ (fun t => c (deg t)) => x ≫ biproduct.desc inc := by
  classical
  let v : κ → (c m ⟶ ⨁ fun t => c (deg t)) := fun i =>
    eqToHom (congrArg c (hj i).symm) ≫ biproduct.ι (fun t => c (deg t)) (j i)
  have hv : ∀ r : κ → A, (∑ i, r i • v i) ≫ biproduct.desc inc = ∑ i, r i • b i := fun r => by
    simp [v, Preadditive.sum_comp, hb]
  have hspan : ∀ z : c m ⟶ ⨁ (fun t => c (deg t)), ∃ r : κ → A, z = ∑ i, r i • v i := fun z => by
    choose r hr using fun i => (hend m).2
      (z ≫ biproduct.π (fun t => c (deg t)) (j i) ≫ eqToHom (congrArg c (hj i)))
    refine ⟨r, ?_⟩
    rw [Fintype.sum_of_injective j hinj (fun i => r i • v i)
      (fun t => z ≫ biproduct.π (fun t => c (deg t)) t ≫ biproduct.ι (fun t => c (deg t)) t)
      (fun t ht => ?_) fun i => ?_]
    · rw [← Preadditive.comp_sum]
      simp
    · rw [← Category.assoc, hzero m (deg t) (fun e => ht ((hsurj t e.symm).imp fun _ => id))
        (z ≫ biproduct.π _ t), zero_comp]
    · have e : z ≫ biproduct.π (fun t => c (deg t)) (j i) =
          r i • eqToHom (congrArg c (hj i).symm) := by
        rw [← cancel_mono (eqToHom (congrArg c (hj i))), Category.assoc, ← hr i, Linear.smul_comp,
          eqToHom_trans, eqToHom_refl]
      rw [← Category.assoc, e, Linear.smul_comp]
  refine ⟨fun x x' hx => ?_, fun y => ⟨∑ i, b.repr y i • v i, (hv _).trans (b.sum_repr y)⟩⟩
  obtain ⟨r, rfl⟩ := hspan x
  obtain ⟨r', rfl⟩ := hspan x'
  have h := congrArg b.equivFun ((hv r).symm.trans (hx.trans (hv r')))
  simp [map_sum, Finsupp.single_apply, funext_iff] at h
  simp [h]

end Sum

/-! ### Chain maps -/

/-- A class of chain maps in the monoidal homotopy category. -/
def colourClass {P Q : SemifreeModule R.1.obj} (y : homHomology P.toDGModule Q.toDGModule 0) :
    moduleColour R P ⟶ moduleColour R Q :=
  eqToHom (colour_moduleObject P).symm ≫
    (underlyingToColours (modTensorCategory R)).map (hoClass y) ≫
      eqToHom (colour_moduleObject Q)

/-- Classes of edges with the same simplex differ by the identifications of their ends. -/
theorem homMk_congr_ends {C : SSet.{u + 1}} {a a' b b' : C _⦋0⦌} (ha : a = a') (hb : b = b')
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      eqToHom (congrArg Truncated.HomotopyCategory.mk ha) ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated ≫
          eqToHom (congrArg Truncated.HomotopyCategory.mk hb.symm) := by
  subst ha hb
  obtain rfl := SSet.Edge.ext h
  simp

/-- Undoing a conjugation by identifications. -/
theorem conj_eqToHom_of_eq {C : Type*} [Category C] {X X' Y Y' : C} (p : X' = X) (q : Y = Y')
    (t : X ⟶ Y) (s : X' ⟶ Y') {p' : X = X'} {q' : Y' = Y}
    (h : t = eqToHom p' ≫ s ≫ eqToHom q') : eqToHom p ≫ t ≫ eqToHom q = s := by
  subst p q h
  simp

open SSet.Truncated in
/-- The comparison with the fibre of the homotopy category, on the class of an edge. -/
theorem fibreToFiber_map_val {D : Type w} [Category.{v} D] {X : SSet.{max w v}}
    (p : X ⟶ nerve D) (s : (nerve D) _⦋0⦌) {x y : (fibre p s : SSet.{max w v}) _⦋0⦌}
    (e : Edge x y) :
    ((fibreToFiber p s).map (HomotopyCategory.homMk e.toTruncated)).1 =
      HomotopyCategory.homMk (e.map (fibre p s).ι).toTruncated :=
  rfl

/-- The comparison on the class of an edge. -/
theorem underlyingToColours_map_val (C : SymmetricMonoidalInfinityCategory.{u + 1})
    {x y : (underlying C.proj : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    ((underlyingToColours C).map (Truncated.HomotopyCategory.homMk e.toTruncated)).1 =
      Truncated.HomotopyCategory.homMk (e.map (underlying C.proj).ι).toTruncated :=
  fibreToFiber_map_val (projNerve C) (NFin.pt 1) e

/-- The image of an edge of a subcomplex has its simplex. -/
theorem edge_map_ι {X : SSet.{u + 1}} {A : X.Subcomplex} {a b : (A : SSet.{u + 1}) _⦋0⦌}
    (e : Edge a b) : (e.map A.ι).edge = e.edge.1 :=
  rfl

omit [CharZero k] in
/-- The edge of a chain map is the edge of the forms of its strict map. -/
theorem chainMapEdge_edge {P Q : SemifreeModule R.1.obj}
    (c : homCycles P.toDGModule Q.toDGModule 0) :
    (chainMapEdge (R := R) c).edge.1 =
      (constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ (chainMapHom c)) :=
  rfl

omit [CharZero k] in
/-- The edge of a strict map is the edge of its forms. -/
theorem strictEdge_edge {X Y : SemifreeOperators R.1} (F : X ⟶ Y) :
    (strictEdge R F).edge = (constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F) :=
  rfl

omit [CharZero k] in
/-- The edge of a chain map is that of its strict map. -/
theorem chainMapEdge_map_edge {P Q : SemifreeModule R.1.obj}
    (c : homCycles P.toDGModule Q.toDGModule 0) :
    ((chainMapEdge (R := R) c).map (underlying (modProj (algebraVertex R))).ι).edge =
      (strictEdge R (chainMapHom c)).edge :=
  (edge_map_ι (A := underlying (modProj (algebraVertex R))) (chainMapEdge (R := R) c)).trans
    ((chainMapEdge_edge c).trans (strictEdge_edge _).symm)

omit [CharZero k] in
/-- The object of a module is the vertex of its tuple. -/
theorem moduleObject_vertex (M : SemifreeModule R.1.obj) :
    (moduleObject R M).1 = (constantForms R).app (op ⦋0⦌) (nerveEquiv.symm (oneOperators R M)) :=
  Subtype.ext (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _)
    (ComposableArrows.ext₀ (F := _) (G := _) rfl))

/-- The class of a chain map is its map of colours. -/
theorem colourClass_homCycleOfHom {P Q : SemifreeModule R.1.obj}
    (f : P.toDGModule ⟶ Q.toDGModule) :
    colourClass (homClass (homCycleOfHom f)) = chainColourHom (R := R) f := by
  have hv : ∀ {a b : HomotopyMod R} (h : a = b), (eqToHom h).1 = eqToHom (congrArg Subtype.val h) :=
    fun h => by subst h; rfl
  refine Subtype.ext ?_
  change (eqToHom (colour_moduleObject P).symm).1 ≫
    ((underlyingToColours (modTensorCategory R)).map (hoClass (homClass (homCycleOfHom f)))).1 ≫
      (eqToHom (colour_moduleObject Q)).1 = _
  rw [hv, hv]
  have h := homMk_congr_ends (moduleObject_vertex P) (moduleObject_vertex Q)
    ((chainMapEdge (R := R) (homCycleOfHom f)).map (underlying (modProj (algebraVertex R))).ι)
    (strictEdge R (chainMapHom (homCycleOfHom f))) (chainMapEdge_map_edge _)
  rw [hoClass_homClass]
  have hL := underlyingToColours_map_val (modTensorCategory R)
    (chainMapEdge (R := R) (homCycleOfHom f))
  refine Eq.trans (congrArg (eqToHom _ ≫ · ≫ eqToHom _) hL) ?_
  exact conj_eqToHom_of_eq _ _ _ _ h

theorem colourClass_bijective {P Q : SemifreeModule R.1.obj} :
    Function.Bijective (colourClass (R := R) (P := P) (Q := Q)) := by
  have h : colourClass (R := R) (P := P) (Q := Q) =
      ((eqToIso (colour_moduleObject P)).homCongr (eqToIso (colour_moduleObject Q))) ∘
        (underlyingToColours (modTensorCategory R)).map ∘ hoClass := rfl
  rw [h]
  have : (underlyingToColours (modTensorCategory R)).IsEquivalence :=
    isEquivalence_underlyingToColours _
  exact (Equiv.bijective _).comp
    ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _ |>.comp hoClass_bijective)

theorem colourClass_homComp {P Q S : SemifreeModule R.1.obj}
    (y : homHomology Q.toDGModule S.toDGModule 0) (x : homHomology P.toDGModule Q.toDGModule 0) :
    colourClass (homComp (add_zero 0) y x) = colourClass x ≫ colourClass y := by
  let L := underlyingToColours (modTensorCategory R)
  have h : L.map (hoClass (homComp (add_zero 0) y x)) = L.map (hoClass x) ≫ L.map (hoClass y) :=
    (congrArg L.map (hoClass_homComp y x)).trans (L.map_comp _ _)
  simp [colourClass, L] at h ⊢
  simp [reassoc_of% h]

theorem colourClass_homId (P : SemifreeModule R.1.obj) :
    colourClass (homId P.toDGModule) = 𝟙 (moduleColour R P) := by
  let L := underlyingToColours (modTensorCategory R)
  have h : L.map (hoClass (homId P.toDGModule)) = 𝟙 _ :=
    (congrArg L.map hoClass_homId).trans (L.map_id _)
  simp [colourClass, L] at h ⊢
  simp [h]

/-- Maps of colours commute with multiplication. -/
theorem colourClass_smul_comm {P Q : SemifreeModule R.1.obj} (r : R.1.zeroHomology)
    (f : moduleColour R P ⟶ moduleColour R Q) :
    colourClass (r • homId P.toDGModule) ≫ f = f ≫ colourClass (r • homId Q.toDGModule) := by
  obtain ⟨y, rfl⟩ := colourClass_bijective.2 f
  rw [← colourClass_homComp, ← colourClass_homComp, homComp_smul_homId, ← smul_eq_homComp]

omit [CharZero k] in
/-- Multiplication by a cycle, as a class. -/
theorem smul_homId_eq {P : SemifreeModule R.1.obj} (a : R.1.zeroCycles)
    {f : P.toDGModule ⟶ P.toDGModule} (hf : homCycleOfHom f = DGModule.scalarCycle P.toDGModule a) :
    CommDGAlgCat.toZeroHomology R.1 a • homId P.toDGModule = homClass (homCycleOfHom f) :=
  (DGModule.mk_smul_homClass _ _ 0 a _).trans
    (congrArg homClass ((Subtype.ext (AddMonoidHom.comp_id _)).trans hf.symm))

omit [CharZero k] in
/-- The universal bilinear map takes multiples of the first factor to multiples. -/
theorem pairMul_smul (M N : SemifreeModule R.1.obj) {a : R.1.obj.carrier} (ha : a ∈ R.1.obj.deg 0)
    (f : M.toDGModule ⟶ M.toDGModule) (hf : ∀ x, f.toLinearMap x = a • x)
    (g : (pairTensor M N).toDGModule ⟶ (pairTensor M N).toDGModule)
    (hg : ∀ x, g.toLinearMap x = a • x) :
    pairMul M N ≫ chainMapHom (homCycleOfHom g) = pairMap f (𝟙 _) ≫ pairMul M N := by
  refine Subtype.ext (ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun j x => ?_)
  obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
  refine (comp_maps_eq_of_not_crosses (pairMul M N) (chainMapHom _) (0 : Fin 1) ?_ x
    (fun j => ((pairMul M N).1.maps j).value x) fun j _ => ⟨rfl, rfl⟩).trans ?_
  · rintro a c ⟨-, i, i', -, -, hlt⟩
    exact absurd hlt (Fin.fin_one_eq_zero i ▸ Fin.fin_one_eq_zero i' ▸ lt_irrefl _)
  refine Eq.trans ?_ (comp_maps_eq_of_not_crosses (pairMap f (𝟙 _)) (pairMul M N) (0 : Fin 1) ?_ x
    (DGModule.slot x (0 : Fin 2) ((x (0 : Fin 2)).smul a ha)) ?_).symm
  · have h0 : (0 : Fin 2) ∈ Koszul.fibre (pairMul M N).1.indexHom (0 : Fin 1) := by
      erw [fibre_fold.{u} 2 (0 : Fin 1)]
      exact Finset.mem_univ _
    refine Eq.trans ?_ ((((pairMul M N).1.maps (0 : Fin 1)).map_smul' h0 x a ha).symm)
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact hg _
  · rintro a c ⟨hlt, i, i', hi, hi', hlt'⟩
    obtain rfl := Option.some_injective _ hi
    obtain rfl := Option.some_injective _ hi'
    exact lt_asymm hlt hlt'
  · intro c _
    have hsum : ∑ b ∈ Koszul.fibre (pairMap f (𝟙 N.toDGModule)).1.indexHom c,
        (x b).degree = (x c).degree :=
      (Finset.sum_congr (ModuleTuple.fibre_id (n := (pairTuple M N).index) c) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    refine ⟨(ModuleTuple.unaryHom_maps (X := (pairTuple M N).toModuleTuple)
      (Y := (pairTuple M N).toModuleTuple) _ _ _ _ _ c x).trans ?_, hsum.trans ?_⟩
    · revert c
      refine Fin.cases ?_ fun i => Fin.cases ?_ (fun i => i.elim0) i
      · intro _ _
        exact (hf _).trans (congrArg DGModule.Homog.val
          (Function.update_self (0 : Fin 2) ((x (0 : Fin 2)).smul a ha) x)).symm
      · intro _ _
        exact congrArg DGModule.Homog.val
          (Function.update_of_ne (Fin.succ_ne_zero (0 : Fin 1)) ((x (0 : Fin 2)).smul a ha) x).symm
    · revert c
      refine Fin.cases ?_ fun i => Fin.cases ?_ (fun i => i.elim0) i
      · intro _ _
        exact (zero_add _).symm.trans
          (congrArg DGModule.Homog.degree
            (Function.update_self (0 : Fin 2) ((x (0 : Fin 2)).smul a ha) x)).symm
      · intro _ _
        exact congrArg DGModule.Homog.degree
          (Function.update_of_ne (Fin.succ_ne_zero (0 : Fin 1)) ((x (0 : Fin 2)).smul a ha) x).symm

/-- Multiplication of a tensor product is that of its first factor. -/
theorem pairTensorIso_smul (M N : SemifreeModule R.1.obj) (r : R.1.zeroHomology) :
    colourClass (r • homId (pairTensor M N).toDGModule) ≫ (pairTensorIso M N).hom =
      (pairTensorIso M N).hom ≫ colourClass (r • homId M.toDGModule) ▷ moduleColour R N := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  obtain ⟨f, hf⟩ := exists_homCycleOfHom_eq (DGModule.scalarCycle M.toDGModule a)
  obtain ⟨g, hg⟩ := exists_homCycleOfHom_eq (DGModule.scalarCycle (pairTensor M N).toDGModule a)
  rw [smul_homId_eq a hf, smul_homId_eq a hg, colourClass_homCycleOfHom,
    colourClass_homCycleOfHom]
  exact pairTensorIso_natural f g (pairMul_smul M N a.2.1 f
    (fun x => DFunLike.congr_fun (congrArg Subtype.val hf) x) g
    fun x => DFunLike.congr_fun (congrArg Subtype.val hg) x)

/-! ### Shifts of the unit -/

/-- The unit shifted by `0` is the unit of the monoidal category. -/
theorem nonempty_shiftColour_zero_iso : Nonempty (shiftColour R 0 ≅ 𝟙_ (HomotopyMod R)) := by
  obtain ⟨j⟩ := nonempty_objColour_iso_unit (C := modTensorCategory R)
    (x := unitObject R) (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R))
  exact ⟨eqToIso ((congrArg (moduleColour R) (shift_zero_unit _)).trans
    (colour_moduleObject (SemifreeModule.unit R.1.obj)).symm) ≪≫ j⟩

omit [CharZero k] in
/-- A tensor product of modules with zero differential has zero differential. -/
theorem differential_pairTensor_eq_zero {M N : SemifreeModule R.1.obj}
    (hM : ∀ i, M.differential i = 0) (hN : ∀ i, N.differential i = 0)
    (b : (pairTensor M N).basis) : (pairTensor M N).differential b = 0 := by
  let F := semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ
  refine ((pairTensor M N).d_gen b).symm.trans (Eq.trans (congrArg (pairTensor M N).toDGModule.d
    (semifreeTensorMap_genTuple (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ b).symm)
      ((F.d_apply' _).trans ?_))
  refine Finset.sum_eq_zero fun c _ => ?_
  let x := genTuple (M := (pairTuple M N).obj) (S := Finset.univ) b
  have hc : (x c).boundary.val = 0 := by
    refine (congrArg (fun y => DGModule.Homog.val (DGModule.Homog.boundary y))
      (genTuple_of_mem (M := (pairTuple M N).obj) b (Finset.mem_univ c))).trans ?_
    refine (((pairTuple M N).obj c).d_gen _).trans ?_
    revert c
    exact Fin.cases (fun _ => hM _) (fun i => Fin.cases (fun _ => hN _) (fun i => i.elim0) i)
  have h : F.toFun (DGModule.slot x c (x c).boundary) = 0 :=
    (congrArg (fun y => F.toFun (DGModule.slot x c y)) (DGModule.Homog.ext
      (x := (x c).boundary) (y := ⟨(x c).boundary.degree, 0, zero_mem _⟩) rfl hc)).trans
        (F.inSlot (Finset.mem_univ c) x (x c).boundary.degree).map_zero
  exact (congrArg (_ • ·) h).trans (smul_zero _)

/-- **Shifts of the unit tensor like the integers.** -/
theorem nonempty_shiftColour_tensor_iso {i m j : ℤ} (h : i + m = j) :
    Nonempty (shiftColour R j ≅ shiftColour R m ⊗ shiftColour R i) := by
  let T := pairTensor ((SemifreeModule.unit R.1.obj).shift m)
    ((SemifreeModule.unit R.1.obj).shift i)
  let U := (SemifreeModule.unit R.1.obj).shift j
  let b₀ : T.basis := fun a =>
    Fin.cases (motive := fun l => ((pairTuple ((SemifreeModule.unit R.1.obj).shift m)
      ((SemifreeModule.unit R.1.obj).shift i)).obj l).basis) PUnit.unit
      (fun l => Fin.cases (motive := fun l => ((pairTuple ((SemifreeModule.unit R.1.obj).shift m)
        ((SemifreeModule.unit R.1.obj).shift i)).obj l.succ).basis) PUnit.unit
          (fun l => l.elim0) l) a.1
  have hsub : ∀ b b' : T.basis, b = b' := fun b b' =>
    pairGens_ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
      (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  have hdeg : ∀ b : T.basis, U.degree PUnit.unit = T.degree b := fun b => by
    change 0 + j = ∑ a : (Finset.univ : Finset (Fin 2)), ((pairTuple
      ((SemifreeModule.unit R.1.obj).shift m)
        ((SemifreeModule.unit R.1.obj).shift i)).obj a.1).degree (b a)
    refine Eq.trans ?_ ((Finset.sum_congr rfl fun a _ => ?_).trans (Eq.refl _))
      (b := ∑ a : (Finset.univ : Finset (Fin 2)), (0 + ![m, i] a.1))
    · rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2)) (fun a => 0 + ![m, i] a),
        Fin.sum_univ_two]
      simp [← h, add_comm]
    · obtain ⟨a, ha⟩ := a
      revert ha
      exact Fin.cases (fun _ _ => rfl) (fun l => Fin.cases (fun _ _ => rfl) (fun l => l.elim0) l) a
  let g := SemifreeModule.mapBasis (M := U) (M' := T) (fun _ => b₀) (fun _ => (hdeg b₀).symm)
    fun l => (differential_pairTensor_eq_zero (fun _ => SemifreeModule.d_gen_unitShift _)
      (fun _ => SemifreeModule.d_gen_unitShift _) b₀).trans (Finsupp.mapDomain_zero.symm.trans
        (congrArg (Finsupp.mapDomain _) (SemifreeModule.d_gen_unitShift l).symm))
  let g' := SemifreeModule.mapBasis (M := T) (M' := U) (fun _ => PUnit.unit) hdeg fun b =>
    (SemifreeModule.d_gen_unitShift _).trans (Finsupp.mapDomain_zero.symm.trans
      (congrArg (Finsupp.mapDomain _)
        (differential_pairTensor_eq_zero (fun _ => SemifreeModule.d_gen_unitShift _)
          (fun _ => SemifreeModule.d_gen_unitShift _) b).symm))
  have h₁ : g ≫ g' = 𝟙 _ := U.hom_ext fun l =>
    (congrArg g'.toLinearMap (SemifreeModule.mapBasis_gen _ _ _ l)).trans
      ((SemifreeModule.mapBasis_gen _ _ _ b₀).trans
        (congrArg (fun c => (U.gen c).val) (Subsingleton.elim (α := PUnit.{u + 1}) _ _)))
  have h₂ : g' ≫ g = 𝟙 _ := T.hom_ext fun b =>
    (congrArg g.toLinearMap (SemifreeModule.mapBasis_gen _ _ _ b)).trans
      ((SemifreeModule.mapBasis_gen _ _ _ _).trans
        (congrArg (fun c => (T.gen c).val) (hsub _ _)))
  exact ⟨{ hom := chainColourHom g, inv := chainColourHom g'
           hom_inv_id := (chainColourHom_comp g g').symm.trans (by rw [h₁, chainColourHom_id])
           inv_hom_id := (chainColourHom_comp g' g).symm.trans (by rw [h₂, chainColourHom_id]) } ≪≫
    pairTensorIso _ _⟩

/-- Every shift of the unit is invertible. -/
theorem nonempty_shiftColour_tensor_iso_unit (n : ℤ) :
    Nonempty (shiftColour R n ⊗ shiftColour R (-n) ≅ 𝟙_ (HomotopyMod R)) := by
  obtain ⟨e⟩ := nonempty_shiftColour_tensor_iso (R := R) (neg_add_cancel n)
  obtain ⟨j⟩ := nonempty_shiftColour_zero_iso (R := R)
  exact ⟨e.symm ≪≫ j⟩

/-- Tensoring with a shift of the unit is bijective on maps. -/
theorem whiskerRight_shiftColour_bijective (n : ℤ) (A B : HomotopyMod R) :
    Function.Bijective fun f : A ⟶ B => f ▷ shiftColour R n := by
  obtain ⟨u⟩ := nonempty_shiftColour_tensor_iso_unit (R := R) n
  obtain ⟨v⟩ := nonempty_shiftColour_tensor_iso_unit (R := R) (-n)
  rw [neg_neg] at v
  exact whiskerRight_bijective_of_iso_unit u v A B

/-! ### Additivity and the values at the generators -/

variable [Preadditive (HomotopyMod R)]

theorem colourClass_add {P Q : SemifreeModule R.1.obj}
    (y y' : homHomology P.toDGModule Q.toDGModule 0) :
    colourClass (R := R) (y + y') = colourClass y + colourClass y' := by
  obtain ⟨_, _, _, _, _, -, -, -⟩ :=
    exists_isTriangulated_hoFunctor (moduleCategory R) (isStableCategory_moduleCategory R)
  let L : hoFunctor.obj (moduleCategory R) ⥤ HomotopyMod R :=
    underlyingToColours (modTensorCategory R)
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBinaryProducts L
  have : L.Additive := Functor.additive_of_preservesBinaryBiproducts L
  have h : L.map (hoClass (y + y')) = L.map (hoClass y) + L.map (hoClass y') :=
    (congrArg L.map (hoClass_add y y')).trans L.map_add
  exact (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) h).trans
    ((congrArg (eqToHom _ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _))

/-- Maps of colours are classes of chain maps. -/
def colourClassEquiv (P Q : SemifreeModule R.1.obj) :
    homHomology P.toDGModule Q.toDGModule 0 ≃+ (moduleColour R P ⟶ moduleColour R Q) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' colourClass colourClass_add) colourClass_bijective

omit [CharZero k] [Preadditive (HomotopyMod R)] in
/-- The value at the generator, as a class. -/
theorem unitEvaluation_homClass (n : ℤ) {N : SemifreeModule R.1.obj}
    (f : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶ N.toDGModule) :
    unitEvaluation R n N (homClass (homCycleOfHom f)) =
      QuotientAddGroup.mk (⟨f.toLinearMap
          (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val,
        DGModule.map_mem_cycles f (SemifreeModule.gen_mem_cycles_unitShift _)⟩ :
          N.toDGModule.cycles n) :=
  rfl

omit [CharZero k] [Preadditive (HomotopyMod R)] in
/-- The homology of degree zero of the unit is free on its generator. -/
theorem smul_unit_gen_bijective {M : SemifreeModule R.1.obj}
    (hM : M = SemifreeModule.unit R.1.obj) (i : M.basis)
    (hi : (M.gen i).val ∈ M.toDGModule.cycles 0) :
    Function.Bijective fun r : R.1.zeroHomology =>
      r • (QuotientAddGroup.mk (⟨(M.gen i).val, hi⟩ : M.toDGModule.cycles 0) :
        M.toDGModule.homology 0) := by
  subst hM
  have hs : ∀ a : R.1.obj.carrier,
      (a • ((SemifreeModule.unit R.1.obj).gen i).val : PUnit.{u + 1} →₀ R.1.obj.carrier) =
        Finsupp.single PUnit.unit a := fun a => by
    change a • (Finsupp.single i (1 : R.1.obj.carrier)) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  refine ⟨fun r r' h => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
    obtain ⟨a', rfl⟩ := DG.toZeroHomology_surjective r'
    have h' := (QuotientAddGroup.eq_iff_sub_mem.1 h)
    obtain ⟨(w : PUnit.{u + 1} →₀ R.1.obj.carrier), hw, hwd⟩ := AddSubgroup.mem_map.1
      (AddSubgroup.mem_addSubgroupOf.1 h')
    refine Ideal.Quotient.eq.2 ⟨w PUnit.unit, SemifreeModule.mem_deg_unit_iff.1 hw, ?_⟩
    have e : (Finsupp.single PUnit.unit (R.1.obj.d (w PUnit.unit)) :
        PUnit.{u + 1} →₀ R.1.obj.carrier) = Finsupp.single PUnit.unit (a.1 - a'.1) :=
      (SemifreeModule.unit_d_single _).symm.trans ((congrArg _ (Finsupp.unique_single w).symm).trans
        (hwd.trans ((congrArg₂ (· - ·) (hs a.1) (hs a'.1)).trans (Finsupp.single_sub ..).symm)))
    exact Finsupp.single_injective _ e
  · obtain ⟨⟨(z : PUnit.{u + 1} →₀ R.1.obj.carrier), hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨CommDGAlgCat.toZeroHomology R.1 ⟨z PUnit.unit, SemifreeModule.mem_deg_unit_iff.1 hz.1,
      Finsupp.single_injective PUnit.unit ((((SemifreeModule.unit_d_single _).symm.trans
        (congrArg _ (Finsupp.unique_single z).symm)).trans hz.2).trans
          (Finsupp.single_zero _).symm)⟩, ?_⟩
    exact congrArg QuotientAddGroup.mk (Subtype.ext ((hs _).trans (Finsupp.unique_single z).symm))

omit [CharZero k] [Preadditive (HomotopyMod R)] in
/-- The value at the generator, followed by a map, is the image of the value. -/
theorem unitEvaluation_homComp (n : ℤ) {N N' : SemifreeModule R.1.obj}
    (g : N.toDGModule ⟶ N'.toDGModule)
    (y : homHomology ((SemifreeModule.unit R.1.obj).shift n).toDGModule N.toDGModule 0) :
    unitEvaluation R n N' (homComp (add_zero 0) (homClass (homCycleOfHom g)) y) =
      DGModule.homologyMapDegree g n (unitEvaluation R n N y) := by
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
    refine (congrArg (unitEvaluation R n N') ((DGModule.homComp_homClass _ _ _).trans
      (congrArg homClass ((Subtype.ext (AddMonoidHom.ext fun _ => rfl) :
        _ = homCycleOfHom (f ≫ g)))))).trans ?_
    exact rfl

/-- The endomorphism of the unit of a class in `H₀`. -/
def unitMul (j : shiftColour R 0 ≅ 𝟙_ (HomotopyMod R)) :
    R.1.zeroHomology →+* End (𝟙_ (HomotopyMod R)) where
  toFun r := j.inv ≫ colourClass (r • homId _) ≫ j.hom
  map_one' := by
    rw [one_smul, colourClass_homId, Category.id_comp, j.inv_hom_id]
    rfl
  map_mul' r r' := by
    rw [mul_smul, smul_eq_homComp r (r' • homId _), colourClass_homComp, End.mul_def]
    simp
  map_zero' := by
    have h : colourClass ((0 : R.1.zeroHomology) •
        homId ((SemifreeModule.unit R.1.obj).shift 0).toDGModule) = 0 :=
      (congrArg colourClass (zero_smul R.1.zeroHomology
        (homId _ : homHomology _ ((SemifreeModule.unit R.1.obj).shift 0).toDGModule 0))).trans
          (colourClassEquiv (R := R) _ _).map_zero
    exact (congrArg (fun t => j.inv ≫ t ≫ j.hom) h).trans (by simp)
  map_add' r r' := by
    rw [add_smul, colourClass_add, Preadditive.add_comp, Preadditive.comp_add]

theorem unitMul_bijective (j : shiftColour R 0 ≅ 𝟙_ (HomotopyMod R)) :
    Function.Bijective (unitMul j) := by
  let s : R.1.zeroHomology → homHomology ((SemifreeModule.unit R.1.obj).shift 0).toDGModule
      ((SemifreeModule.unit R.1.obj).shift 0).toDGModule 0 := fun r => r • homId _
  suffices hs : Function.Bijective s from
    ((j.homCongr j).bijective.comp (colourClass_bijective.comp hs) :)
  refine (Function.Bijective.of_comp_iff' (unitEvaluation_bijective (R := R) 0
    ((SemifreeModule.unit R.1.obj).shift 0)) s).1 ?_
  have h := smul_unit_gen_bijective (R := R) (shift_zero_unit R.1.obj) PUnit.unit
    (SemifreeModule.gen_mem_cycles_unitShift _)
  convert h using 1
  funext r
  refine ((unitEvaluation R 0 _).map_smul r _).trans (congrArg (r • ·) ?_)
  exact (congrArg (unitEvaluation R 0 _) (congrArg homClass (Subtype.ext rfl) :
    homId _ = homClass (homCycleOfHom (𝟙 _)))).trans (unitEvaluation_homClass 0 (𝟙 _))

variable [MonoidalPreadditive (HomotopyMod R)]

omit [MonoidalPreadditive (HomotopyMod R)] in
/-- **The scalars of the unit multiply every module.** -/
theorem unitScalar_unitMul (j : shiftColour R 0 ≅ 𝟙_ (HomotopyMod R))
    (N : SemifreeModule R.1.obj) (r : R.1.zeroHomology) :
    unitScalar (unitMul j) (moduleColour R N) r = colourClass (r • homId N.toDGModule) := by
  let X := moduleColour R N
  let U := (SemifreeModule.unit R.1.obj).shift 0
  let q : moduleColour R (pairTensor U N) ≅ X :=
    pairTensorIso U N ≪≫ whiskerRightIso j X ≪≫ λ_ X
  rw [← cancel_epi q.hom, ← colourClass_smul_comm r q.hom]
  simp only [q, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, unitScalar]
  rw [← Category.assoc (colourClass _), pairTensorIso_smul, Category.assoc]
  refine congrArg (fun t => (pairTensorIso U N).hom ≫ t) ?_
  rw [Iso.hom_inv_id_assoc, ← Category.assoc (j.hom ▷ X), ← comp_whiskerRight,
    ← Category.assoc (colourClass _ ▷ X), ← comp_whiskerRight]
  refine congrArg (fun t => t ▷ X ≫ (λ_ X).hom) ?_
  exact (j.hom_inv_id_assoc _)

variable (R) in
/-- **The shifts of the unit** at an affine point: the endomorphisms of the unit are `H₀ R`,
acting by multiplication; the shifts tensor like the integers, corepresent homology, and have no
maps between different degrees if the algebra has homology in degree zero only. -/
theorem exists_unitShifts :
    ∃ ρ : R.1.zeroHomology →+* End (𝟙_ (HomotopyMod R)), Function.Bijective ρ ∧
      (letI := unitLinear ρ
      (∀ (N : SemifreeModule R.1.obj) (f : N.toDGModule ⟶ N.toDGModule) (a : R.1.zeroCycles),
        (∀ x, f.toLinearMap x = a.1 • x) →
          unitScalar ρ (moduleColour R N) (CommDGAlgCat.toZeroHomology R.1 a) =
            chainColourHom f) ∧
      ∃ (e : ∀ i m j, i + m = j → (shiftColour R j ≅ shiftColour R m ⊗ shiftColour R i))
        (e₀ : shiftColour R 0 ≅ 𝟙_ (HomotopyMod R))
        (h : ∀ n (N : SemifreeModule R.1.obj),
          (shiftColour R n ⟶ moduleColour R N) ≃ₗ[R.1.zeroHomology] N.toDGModule.homology n),
        (∀ i, (e i 0 i (add_zero i)).hom ≫ e₀.hom ▷ shiftColour R i ≫
            (λ_ (shiftColour R i)).hom = 𝟙 _) ∧
        (∀ n, Function.Bijective fun r : R.1.zeroHomology => r • 𝟙 (shiftColour R n)) ∧
        ((∀ n, n ≠ 0 → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n) →
          ∀ i l, i ≠ l → ∀ f : shiftColour R i ⟶ shiftColour R l, f = 0) ∧
        (∀ n (N : SemifreeModule R.1.obj)
          (f : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶ N.toDGModule),
          h n N (chainColourHom f) = QuotientAddGroup.mk (⟨f.toLinearMap
            (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val,
              DGModule.map_mem_cycles f (SemifreeModule.gen_mem_cycles_unitShift _)⟩ :
              N.toDGModule.cycles n)) ∧
        ∀ n (N N' : SemifreeModule R.1.obj) (g : N.toDGModule ⟶ N'.toDGModule)
          (x : shiftColour R n ⟶ moduleColour R N),
          h n N' (x ≫ chainColourHom g) = DGModule.homologyMapDegree g n (h n N x)) := by
  classical
  obtain ⟨e₀⟩ := nonempty_shiftColour_zero_iso (R := R)
  let ρ := unitMul e₀
  refine ⟨ρ, unitMul_bijective e₀, ?_⟩
  let := unitLinear ρ
  refine ⟨fun N f a hf => ?_, ?_⟩
  · rw [unitScalar_unitMul, ← colourClass_homCycleOfHom]
    exact congrArg colourClass (smul_homId_eq a (Subtype.ext (AddMonoidHom.ext fun x => hf x)))
  have hse : ∀ (i : ℤ) (N : SemifreeModule R.1.obj) (r : R.1.zeroHomology)
      (y : homHomology ((SemifreeModule.unit R.1.obj).shift i).toDGModule N.toDGModule 0),
      colourClass (r • y) = r • colourClass (R := R) y := fun i N r y => by
    change _ = unitScalar ρ _ r ≫ _
    rw [unitScalar_unitMul, ← colourClass_homComp, homComp_smul_homId]
  let h : ∀ n (N : SemifreeModule R.1.obj),
      (shiftColour R n ⟶ moduleColour R N) ≃ₗ[R.1.zeroHomology] N.toDGModule.homology n :=
    fun n N => (LinearEquiv.ofBijective
      ({ toFun := colourClass
         map_add' := colourClass_add
         map_smul' := hse n N } :
          homHomology ((SemifreeModule.unit R.1.obj).shift n).toDGModule N.toDGModule 0
            →ₗ[R.1.zeroHomology] (shiftColour R n ⟶ moduleColour R N))
      colourClass_bijective).symm.trans
        (LinearEquiv.ofBijective _ (unitEvaluation_bijective n N))
  have hh : ∀ n N y, h n N (colourClass y) = unitEvaluation R n N y := fun n N y =>
    congrArg (unitEvaluation R n N) (LinearEquiv.ofBijective_symm_apply_apply _ y)
  let e : ∀ i m j, i + m = j → (shiftColour R j ≅ shiftColour R m ⊗ shiftColour R i) :=
    fun i m j hj => if hm : m = 0 then eqToIso (congrArg (shiftColour R) (by omega : j = i)) ≪≫
      (λ_ _).symm ≪≫ whiskerRightIso e₀.symm _ ≪≫
        eqToIso (congrArg (fun t => shiftColour R t ⊗ shiftColour R i) hm.symm)
      else (nonempty_shiftColour_tensor_iso hj).some
  refine ⟨e, e₀, h, fun i => ?_, fun n => ?_, fun hR i l hil f => ?_, fun n N f => ?_,
    fun n N N' g x => ?_⟩
  · simp [e]
  · exact bijective_smul_id_of_bijective ρ (unitMul_bijective e₀)
      (whiskerRight_shiftColour_bijective n _ _)
  · refine whiskerRight_injective_of_iso_unit
      (nonempty_shiftColour_tensor_iso_unit (-l)).some ?_
    obtain ⟨a⟩ := nonempty_shiftColour_tensor_iso (R := R) (i := -l) (m := i) (j := i - l)
      (by omega)
    obtain ⟨b⟩ := nonempty_shiftColour_tensor_iso (R := R) (i := -l) (m := l) (j := 0) (by omega)
    have hz : (h (i - l) ((SemifreeModule.unit R.1.obj).shift 0))
        (a.hom ≫ f ▷ shiftColour R (-l) ≫ b.inv) = 0 := by
      obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective
        ((h (i - l) _) (a.hom ≫ f ▷ shiftColour R (-l) ≫ b.inv))
      rw [← hz]
      refine (DGModule.mk_eq_zero_iff _).2 (AddSubgroup.mem_map.2 ?_)
      exact (show ((SemifreeModule.unit R.1.obj).shift 0).toDGModule.HomologyVanishes (i - l) by
        rw [shift_zero_unit]; exact hR _ (sub_ne_zero.2 hil)) z.2
    have h0 := (LinearEquiv.map_eq_zero_iff _).1 hz
    rw [MonoidalPreadditive.zero_whiskerRight, ← cancel_epi a.hom, ← cancel_mono b.inv,
      Category.assoc, h0, comp_zero, zero_comp]
  · rw [← colourClass_homCycleOfHom, hh, unitEvaluation_homClass]
  · obtain ⟨y, rfl⟩ := colourClass_bijective.2 x
    rw [← colourClass_homCycleOfHom, ← colourClass_homComp, hh, hh, unitEvaluation_homComp]

omit [MonoidalPreadditive (HomotopyMod R)] [Preadditive (HomotopyMod R)] in
/-- A map bijective on the maps out of all shifts of the unit is invertible. -/
theorem isIso_of_bijective_shiftColour {X Y : HomotopyMod R} (f : X ⟶ Y)
    (hf : ∀ n, Function.Bijective fun x : shiftColour R n ⟶ X => x ≫ f) : IsIso f := by
  obtain ⟨_, _, _, _, _, φ, -, -⟩ :=
    exists_isTriangulated_hoFunctor (moduleCategory R) (isStableCategory_moduleCategory R)
  let L : hoFunctor.obj (moduleCategory R) ⥤ HomotopyMod R :=
    underlyingToColours (modTensorCategory R)
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let G : ℤ → hoFunctor.obj (moduleCategory R) := fun n =>
    hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
  let g : L.objPreimage X ⟶ L.objPreimage Y :=
    L.preimage ((L.objObjPreimageIso X).hom ≫ f ≫ (L.objObjPreimageIso Y).inv)
  have hg : L.map g = (L.objObjPreimageIso X).hom ≫ f ≫ (L.objObjPreimageIso Y).inv :=
    L.map_preimage _
  suffices IsIso g by
    have hiso : IsIso (L.map g) := inferInstance
    rw [hg] at hiso
    have := IsIso.of_isIso_comp_left (L.objObjPreimageIso X).hom
      (f ≫ (L.objObjPreimageIso Y).inv)
    exact IsIso.of_isIso_comp_right f (L.objObjPreimageIso Y).inv
  refine CategoryTheory.Triangulated.isIso_of_bijective_of_detects G (fun i n => ?_)
    (fun Z hZ => ?_) g fun i => ?_
  · obtain ⟨a⟩ := nonempty_shift_unitObject_iso φ i
    obtain ⟨b⟩ := nonempty_shift_unitObject_iso φ (i + n)
    exact ⟨i + n, ⟨b.symm ≪≫ (shiftFunctorAdd _ i n).app _ ≪≫ (shiftFunctor _ n).mapIso a⟩⟩
  · refine isZero_of_forall_hom_unitObject φ Z fun n x => ?_
    obtain ⟨a⟩ := nonempty_shift_unitObject_iso φ n
    exact (cancel_epi a.inv).1 ((hZ n (a.inv ≫ x)).trans comp_zero.symm)
  · let q : L.obj (G i) ≅ shiftColour R i := eqToIso (colour_moduleObject _)
    let e : ∀ Z, (G i ⟶ L.objPreimage Z) ≃ (shiftColour R i ⟶ Z) := fun Z =>
      (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans (q.homCongr (L.objObjPreimageIso Z))
    have he : ∀ x, e Y (x ≫ g) = e X x ≫ f := fun x => by
      simp [e, q, hg, Functor.FullyFaithful.homEquiv]
    refine (Function.Bijective.of_comp_iff' (e Y).bijective _).1 ?_
    convert (hf i).comp (e X).bijective using 1
    exact funext he

/-- A module with finitely many homology modules, all finite free, is a finite sum of shifts of
the unit, if the algebra has homology in degree zero only. -/
theorem exists_shiftColour_decomposition
    (hR : ∀ n, n ≠ 0 → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n)
    (N : SemifreeModule R.1.obj) (s : Finset ℤ)
    (hs : ∀ n ∉ s, N.toDGModule.HomologyVanishes n)
    (hfree : ∀ n ∈ s, Module.Free R.1.zeroHomology (N.toDGModule.homology n) ∧
      Module.Finite R.1.zeroHomology (N.toDGModule.homology n)) :
    ∃ (ι : Type u) (_ : Fintype ι) (deg : ι → ℤ)
      (inc : ∀ t, shiftColour R (deg t) ⟶ moduleColour R N)
      (pr : ∀ t, moduleColour R N ⟶ shiftColour R (deg t)),
      (∀ t, deg t ∈ s) ∧ ∑ t, pr t ≫ inc t = 𝟙 (moduleColour R N) := by
  classical
  obtain ⟨ρ, -, -, e, e₀, h, -, hend, hzero, -, -⟩ := exists_unitShifts R
  let := unitLinear ρ
  replace hzero := hzero hR
  obtain ⟨_, _, _, _, _, -, -, -⟩ :=
    exists_isTriangulated_hoFunctor (moduleCategory R) (isStableCategory_moduleCategory R)
  let L : hoFunctor.obj (moduleCategory R) ⥤ HomotopyMod R :=
    underlyingToColours (modTensorCategory R)
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  have : HasFiniteProducts (HomotopyMod R) :=
    ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence L.inv⟩
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := HomotopyMod R)
  have := fun n : s => (hfree n n.2).1
  have := fun n : s => (hfree n n.2).2
  let b := fun n : s =>
    (Module.Free.chooseBasis R.1.zeroHomology (N.toDGModule.homology n.1)).reindex
      (Fintype.equivFin _)
  let ι := Σ n : s, Fin (Fintype.card
    (Module.Free.ChooseBasisIndex R.1.zeroHomology (N.toDGModule.homology n.1)))
  let deg : ι → ℤ := fun t => t.1.1
  let inc : ∀ t, shiftColour R (deg t) ⟶ moduleColour R N := fun t =>
    (h t.1.1 N).symm (b t.1 t.2)
  let φ : ⨁ (fun t => shiftColour R (deg t)) ⟶ moduleColour R N := biproduct.desc inc
  have : IsIso φ := by
    refine isIso_of_bijective_shiftColour φ fun m => ?_
    by_cases hm : m ∈ s
    · refine bijective_comp_desc (shiftColour R) hend hzero deg inc m
        (fun i => (⟨⟨m, hm⟩, i⟩ : ι)) (fun _ => rfl) (fun i i' hi => eq_of_heq (Sigma.mk.inj hi).2)
        (fun t ht => ?_) ((b ⟨m, hm⟩).map (h m N).symm) fun i => ?_
      · obtain ⟨⟨n, hn⟩, i⟩ := t
        obtain rfl : n = m := ht
        exact ⟨i, rfl⟩
      · exact (Category.id_comp _).trans rfl
    · have : Subsingleton (shiftColour R m ⟶ moduleColour R N) :=
        have : Subsingleton (N.toDGModule.homology m) := ⟨fun x y => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
          rw [(DGModule.mk_eq_zero_iff x).2 (AddSubgroup.mem_map.2 (hs m hm x.2)),
            (DGModule.mk_eq_zero_iff y).2 (AddSubgroup.mem_map.2 (hs m hm y.2))]⟩
        (h m N).toEquiv.subsingleton
      refine bijective_comp_desc (shiftColour R) hend hzero deg inc m
        (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) (fun i => i.elim)
        (fun t ht => (hm (ht ▸ t.1.2)).elim) (Module.Basis.empty _) fun i => i.elim
  refine ⟨ULift.{u} ι, inferInstance, fun t => deg t.down, fun t => inc t.down,
    fun t => inv φ ≫ biproduct.π _ t.down, fun t => t.down.1.2, ?_⟩
  refine (Equiv.ulift.sum_comp fun t => (inv φ ≫ biproduct.π _ t) ≫ inc t).trans ?_
  have : ∀ t, (inv φ ≫ biproduct.π _ t) ≫ inc t =
      inv φ ≫ (biproduct.π (fun t => shiftColour R (deg t)) t ≫
        biproduct.ι (fun t => shiftColour R (deg t)) t) ≫ φ := fun t => by simp [φ]
  rw [Finset.sum_congr rfl fun t _ => this t, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    biproduct.total, Category.id_comp, IsIso.inv_hom_id]

variable (R) in
omit [MonoidalPreadditive (HomotopyMod R)] [Preadditive (HomotopyMod R)] [CharZero k] in
/-- The unit of a discrete algebra has homology in degree zero only. -/
theorem homologyVanishes_unit_of_discrete
    (hd : ∀ q : ℤ, q ≠ 0 → CommDGAlgCat.homogeneousCycles R.1 q ≤
      CommDGAlgCat.homogeneousBoundaries R.1 q) (n : ℤ) (hn : n ≠ 0) :
    (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n :=
  (SemifreeModule.homologyVanishes_unit_iff n).2 fun _ ha hda => hd n hn ⟨ha, hda⟩

variable (R) in
/-- **The shifts of the unit over a discrete algebra**: the category of modules is linear over
`H₀ R` and monoidally so, the shifts tensor like the integers, have scalars as endomorphisms and
no maps between different degrees, corepresent homology, and make up the modules with bounded,
finite free homology. -/
theorem exists_unitShifts_of_discrete
    (hd : ∀ q : ℤ, q ≠ 0 → CommDGAlgCat.homogeneousCycles R.1 q ≤
      CommDGAlgCat.homogeneousBoundaries R.1 q) :
    ∃ (_ : Linear R.1.zeroHomology (HomotopyMod R))
      (_ : MonoidalLinear R.1.zeroHomology (HomotopyMod R))
      (e : ∀ i m j, i + m = j → (shiftColour R j ≅ shiftColour R m ⊗ shiftColour R i))
      (e₀ : shiftColour R 0 ≅ 𝟙_ (HomotopyMod R))
      (h : ∀ n (N : SemifreeModule R.1.obj),
        (shiftColour R n ⟶ moduleColour R N) ≃ₗ[R.1.zeroHomology] N.toDGModule.homology n),
      (∀ i, (e i 0 i (add_zero i)).hom ≫ e₀.hom ▷ shiftColour R i ≫
          (λ_ (shiftColour R i)).hom = 𝟙 _) ∧
      (∀ n, Function.Bijective fun r : R.1.zeroHomology => r • 𝟙 (shiftColour R n)) ∧
      (∀ i l, i ≠ l → ∀ f : shiftColour R i ⟶ shiftColour R l, f = 0) ∧
      (∀ n {M N : SemifreeModule R.1.obj} (g : M.toDGModule ⟶ N.toDGModule)
        (x : shiftColour R n ⟶ moduleColour R M),
          h n N (x ≫ chainColourHom g) = DGModule.homologyMapDegree g n (h n M x)) ∧
      ∀ N : SemifreeModule R.1.obj,
        (∀ n, Module.Free R.1.zeroHomology (N.toDGModule.homology n) ∧
          Module.Finite R.1.zeroHomology (N.toDGModule.homology n)) →
        (∃ a b : ℤ, ∀ n, n < a ∨ b < n → Subsingleton (N.toDGModule.homology n)) →
        ∃ (ι : Type u) (_ : Fintype ι) (deg : ι → ℤ)
          (inc : ∀ s, shiftColour R (deg s) ⟶ moduleColour R N)
          (pr : ∀ s, moduleColour R N ⟶ shiftColour R (deg s)), ∑ s, pr s ≫ inc s = 𝟙 _ := by
  obtain ⟨ρ, -, -, e, e₀, h, he, hend, hzero, -, hnat⟩ := exists_unitShifts R
  refine ⟨unitLinear ρ, monoidalLinear_unitLinear ρ, e, e₀, h, he, hend,
    hzero (homologyVanishes_unit_of_discrete R hd), fun n M N => hnat n M N,
    fun N hfree ⟨a, b, hab⟩ => ?_⟩
  have hs : ∀ n ∉ Finset.Icc a b, N.toDGModule.HomologyVanishes n := fun n hn x hx => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have := hab n hn
    exact AddSubgroup.mem_map.2 ((DGModule.mk_eq_zero_iff ⟨x, hx⟩).1
      (Subsingleton.elim (α := N.toDGModule.homology n) _ 0))
  obtain ⟨ι, hι, deg, inc, pr, -, hsum⟩ := exists_shiftColour_decomposition
    (homologyVanishes_unit_of_discrete R hd) N _ hs fun n _ => hfree n
  exact ⟨ι, hι, deg, inc, pr, hsum⟩

variable (R) in
omit [MonoidalPreadditive (HomotopyMod R)] [Preadditive (HomotopyMod R)] in
/-- The monoidal homotopy category of modules is preadditive monoidal. -/
theorem exists_monoidalPreadditive_homotopyMod :
    ∃ _ : Preadditive (HomotopyMod R), MonoidalPreadditive (HomotopyMod R) := by
  obtain ⟨_, _, _, _, _, φ, -, hd⟩ :=
    exists_isTriangulated_hoFunctor (moduleCategory R) (isStableCategory_moduleCategory R)
  have := quasicategory_moduleCategory R
  have hco : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  obtain ⟨h₁, _, _, _, _, h₂, -⟩ := exists_triangulated_monoidal_of_cocomplete
    (C := modTensorCategory R) hco
    (fun T hT => (modTensorCategory R).preservesColimitsInEachVariable_of_compatible hco
      (isCompatibleWithColimitsOfShape_modProj R) hT)
    (isStableCategory_moduleCategory R).exists_zero φ hd
  exact ⟨h₁, h₂⟩

end DerivedGeometry

end
