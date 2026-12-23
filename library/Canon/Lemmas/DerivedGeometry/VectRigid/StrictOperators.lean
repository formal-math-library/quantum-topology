import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.DerivedGeometry.DG.ConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.InfinityCat.Dualisable

/-!
# Strict multilinear maps in the homotopy category of modules

Tuples of semifree modules over a semifree algebra `R` and their multilinear chain maps map to
the homotopy category of the total space of the modules over `R`, over pointed finite sets.  A
map that sends the tuples of generators bijectively to the generators of its target becomes a
universal arrow.

## Main definitions and results

* `DerivedGeometry.strictToHomotopy R`: the functor.
* `DerivedGeometry.strictToHomotopy_index`: it lies over pointed finite sets.
* `DerivedGeometry.isCoCartesianEdge_strictEdge`: the criterion on generators.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- A map of tuples of semifree modules, as an edge of the modules over `R`. -/
noncomputable def strictEdge {X Y : SemifreeOperators R.1} (F : X ⟶ Y) :
    Edge ((constantForms R).app _ (nerveEquiv.symm X))
      ((constantForms R).app _ (nerveEquiv.symm Y)) :=
  (nerve.edgeMk F).map (constantForms R)

/-- The functor from tuples of semifree modules to the homotopy category of the modules over
`R`. -/
noncomputable def strictToHomotopy : SemifreeOperators R.1 ⥤
    ((truncation 2).obj (Mod (algebraVertex R) : SSet.{u + 1})).HomotopyCategory where
  obj X := Truncated.HomotopyCategory.mk ((constantForms R).app _ (nerveEquiv.symm X))
  map F := Truncated.HomotopyCategory.homMk (strictEdge R F).toTruncated
  map_id X := by
    have h : strictEdge R (𝟙 X) = Edge.id _ := by
      exact (congrArg (fun e => Edge.map e (constantForms R)) (nerve.edgeMk_id X)).trans
        (Edge.map_id _ _)
    rw [h]
    exact Truncated.HomotopyCategory.homMk_id _
  map_comp {X Y Z} F G := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff F G (F ≫ G)).2 rfl
    exact (Truncated.HomotopyCategory.homMk_comp_homMk
      (h.map (constantForms R)).toTruncated).symm

/-- The position sets of a strict tuple. -/
theorem strictToHomotopy_obj_index (X : SemifreeOperators R.1) :
    (homotopyIndex (modProj (algebraVertex R))).obj ((strictToHomotopy R).obj X) =
      FinPtd.of X.index.card :=
  rfl

/-- The class of an edge of a nerve whose simplex is that of a morphism is that morphism. -/
theorem homEquiv_eq_of_edge_eq {C : Type*} [Category C] {x y : C}
    (E : Edge (X := nerve C) (nerveEquiv.symm x) (nerveEquiv.symm y)) (f : x ⟶ y)
    (hE : E.edge = ComposableArrows.mk₁ f) : nerve.homEquiv E = f := by
  rw [show E = nerve.edgeMk f from Edge.ext hE]
  exact nerve.homEquiv_edgeMk f

/-- The functor lies over pointed finite sets. -/
theorem strictToHomotopy_index {X Y : SemifreeOperators R.1} (F : X ⟶ Y) :
    (homotopyIndex (modProj (algebraVertex R))).map ((strictToHomotopy R).map F) =
      F.1.indexHom := by
  have key : ∀ (x y : FinPtd.{u + 1}) (p q : (nerve FinPtd.{u + 1}) _⦋0⦌) (E : Edge p q)
      (f : x ⟶ y) (hp : p = nerveEquiv.symm x) (hq : q = nerveEquiv.symm y),
      E.edge = ComposableArrows.mk₁ f → nerve.homEquiv E =
        eqToHom ((congrArg nerveEquiv hp).trans (nerveEquiv.apply_symm_apply x)) ≫ f ≫
          eqToHom ((congrArg nerveEquiv hq).trans (nerveEquiv.apply_symm_apply y)).symm := by
    intro x y p q E f hp hq hE
    subst hp hq
    rw [homEquiv_eq_of_edge_eq E f hE]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hvert : ∀ Z : SemifreeOperators R.1,
      (modProj (algebraVertex R)).app (op ⦋0⦌) ((constantForms R).app (op ⦋0⦌) (nerveEquiv.symm Z)) =
        nerveEquiv.symm (FinPtd.of.{u + 1} Z.index.card) :=
    fun Z => (CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans (ComposableArrows.ext₀ rfl)
  refine (key (FinPtd.of X.index.card) (FinPtd.of Y.index.card) _ _
    ((strictEdge R F).map (modProj (algebraVertex R))) F.1.indexHom (hvert X) (hvert Y) ?_).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl
    ((levelExtension_indexHom F (op ⦋0⦌)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A map of tuples over a pointed map gives a lift of that map. -/
theorem isHomLift_strictToHomotopy {m n : ℕ} {X Y : SemifreeOperators R.1} (F : X ⟶ Y)
    (hX : X.index = FinPtd.of m) (hY : Y.index = FinPtd.of n)
    {α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n} (hα : HEq F.1.indexHom α) :
    (homotopyIndex (modProj (algebraVertex R))).IsHomLift α ((strictToHomotopy R).map F) := by
  obtain ⟨mX, M⟩ := X
  obtain ⟨mY, N⟩ := Y
  subst hX hY
  obtain rfl := eq_of_heq hα
  refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
  exact (strictToHomotopy_index R F).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- An edge of the modules over `R` that is coCartesian over the algebras and the pointed finite
sets is coCartesian over the pointed finite sets. -/
theorem isCoCartesianEdge_modProj {e : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (moduleFamilyProj k) e.1) :
    IsCoCartesianEdge (modProj (algebraVertex R)) e := by
  intro n σ₀ τ h hd
  obtain ⟨σ, h₁, h₂⟩ := he n (σ₀ ≫ (Mod (algebraVertex R)).ι)
    (lift (SSet.const (algebraVertex R)) τ) (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst]
        ext d x
        exact ((mem_ofSimplex_vertex_iff _ _).1 (σ₀.app d x).2)
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, ← h]
        rfl)
    (congrArg Subtype.val hd)
  have hA : σ ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) :=
    (congrArg (σ ≫ ·) (lift_fst _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst _ _) h₂).trans (lift_fst _ _)))
  refine ⟨Subcomplex.lift σ (range_le_fibre (moduleFamilyToAlgebra k) _ σ hA), ?_, ?_⟩
  · exact (cancel_mono (Mod (algebraVertex R)).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (Λ[n + 2, 0].ι ≫ ·) (Subcomplex.lift_ι _ _)).trans h₁))
  · exact (congrArg (σ ≫ ·) (lift_snd _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) h₂).trans (lift_snd _ _)))

/-- A map of tuples that sends the tuples of generators over each position bijectively to the
generators there gives a coCartesian edge. -/
theorem isCoCartesianEdge_strictEdge {X Y : SemifreeOperators R.1} (F : X ⟶ Y)
    (b : ∀ j, (Y.obj j).basis ≃ Gens X.obj (fibre F.1.indexHom j))
    (hb : ∀ j i, (F.1.maps j).value (genTuple (b j i)) = (Y.obj j).gen i) :
    IsCoCartesianEdge (modProj (algebraVertex R)) (strictEdge R F).edge := by
  refine isCoCartesianEdge_modProj R ?_
  have hedge : (strictEdge R F).edge.1 = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((constantFormsFunctor R).map F)) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hedge]
  refine CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_of_genTuple ((constantFormsFunctor R).map F)
      (fun n j => (b j).trans (Equiv.cast (congrArg (fun α => Gens X.obj (fibre α j))
        (levelExtension_indexHom F n).symm))) fun n j i => ?_)
  have main : ∀ (α : X.index ⟶ Y.index) (hα : F.1.indexHom = α),
      (levelExtension F n).indexHom = α →
      ((levelExtension F n).maps j).value (genTuple (M := X.toTuple.levelModule n)
        (S := fibre α j) (Equiv.cast (congrArg (fun α => Gens X.obj (fibre α j)) hα) (b j i))) =
          (Y.toTuple.levelModule n j).gen i := by
    rintro _ rfl hα
    refine DGModule.Homog.ext ?_ ?_
    · change ∑ a ∈ fibre (levelExtension F n).indexHom j, _ = _
      rw [hα]
      refine (sum_degree_genTuple (M := X.toTuple.levelModule n) (b j i)).trans ?_
      exact (sum_degree_genTuple (M := X.obj) (b j i)).symm.trans
        (congrArg DGModule.Homog.degree (hb j i))
    · have hgen := baseChangeElements_genTuple X.obj ((constIncl R.1).app n).hom (b j i)
      refine (congrArg ((levelExtension F n).maps j).toFun hgen.symm).trans ?_
      refine (SemifreeTuple.constants_comp_maps (X := X.toTuple) (levelExtension F n) j
        (genTuple (b j i))).symm.trans ?_
      rw [constants_levelExtension]
      change ((crossing F.1.indexHom _ _).negOnePow : ℤ) •
        (Y.obj j).toBaseChange ((constIncl R.1).app n).hom
          ((F.1.maps j).toFun (genTuple (b j i))) = _
      rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul,
        show (F.1.maps j).toFun (genTuple (b j i)) = _ from congrArg DGModule.Homog.val (hb j i)]
      · change Finsupp.mapRange.addMonoidHom _ (Finsupp.single i 1) = Finsupp.single i 1
        rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
        exact congrArg _ (map_one ((constIncl R.1).app n).hom.toAlgHom)
      rintro a ha c hc ⟨-, l, l', hl, hl', h⟩
      have key : ∀ e, e ∈ fibre (F.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
          F.1.indexHom e = some j := fun e he => by
        have he' : (F.1.indexHom e).bind some = some j := mem_fibre.1 he
        rwa [Option.bind_fun_some] at he'
      obtain rfl := Option.some_injective _ (hl.symm.trans (key a ha))
      obtain rfl := Option.some_injective _ (hl'.symm.trans (key c hc))
      exact lt_irrefl _ h
  exact main _ (levelExtension_indexHom F n).symm rfl

/-- Such a map gives a universal arrow of the homotopy category. -/
theorem isStronglyCocartesian_strictToHomotopy
    (h : IsSymmetricMonoidal (modProj (algebraVertex R))) {m n : ℕ}
    {X Y : SemifreeOperators R.1} (F : X ⟶ Y)
    (b : ∀ j, (Y.obj j).basis ≃ Gens X.obj (fibre F.1.indexHom j))
    (hb : ∀ j i, (F.1.maps j).value (genTuple (b j i)) = (Y.obj j).gen i)
    (hX : X.index = FinPtd.of m) (hY : Y.index = FinPtd.of n)
    {α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n} (hα : HEq F.1.indexHom α) :
    (homotopyIndex (modProj (algebraVertex R))).IsStronglyCocartesian α
      ((strictToHomotopy R).map F) :=
  (Operators.isUniversalArrow_edgeClass ⟨Mod (algebraVertex R), modProj (algebraVertex R), h⟩
    (isCoCartesianEdge_strictEdge R F b hb)).isStronglyCocartesian
      (isHomLift_strictToHomotopy R F hX hY hα)

end DerivedGeometry
