import Canon.InfinityCat.PrLAlgebra
import Canon.InfinityCat.PresentableOperations.Sanity
import Canon.Lemmas.FurtherTheory.PrLAlgebra.Segal
import Canon.Lemmas.FurtherTheory.PrLAlgebra.TwoCochainsPresentable
import Canon.Lemmas.InfinityCat.MeetAlgebra
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.AlgebraicTopology.SimplicialCategory.Spaces

/-!
# Tests for the diagram of an algebra among presentable infinity-categories

The forgetful map takes a presentable infinity-category to itself and a cocontinuous functor to
itself.  The diagram of an algebra takes `{*}` to a point and `{*, 1}` to the underlying category;
for the truth values with conjunction it takes `{*, 1, …, n}` to the `n`-th power of their nerve
and every pointed map to the conjunctions over its fibres.  For every algebra the functor of a
pointed map preserves small colimits in each variable, and the edges of the forgetful map are
exactly the functors that preserve small colimits.
-/

namespace InfinityCat.PrLAlgebraSanity

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet
open PrLTensorSanity (toFamily)
open MeetAlgebra (propObj meetAlgebra meetSection meetHom meetOp copies underlying_inclusion_map
  algebraSection_meetAlgebra)

/-! ### The underlying category -/

/-- The underlying category of a presentable infinity-category is that category. -/
theorem obj_underlyingCategory {C : SSet.{u}} [C.Quasicategory] (hC : IsPresentable.{w} C) :
    Nonempty ((CatInfty.obj (PrLTensor.underlyingCategory.app _
      (PrLTensor.underlyingObject hC))).obj ≅ C) := by
  change Nonempty (piSSet (fun _ : Fin 1 => C) ≅ C)
  exact ⟨{ hom := piSSetProj (0 : Fin 1)
           inv := piSSetLift fun _ => 𝟙 C
           hom_inv_id := piSSet_hom_ext fun i => by
             rw [Subsingleton.elim i 0]
             rfl
           inv_hom_id := rfl }⟩

/-- Every value of the forgetful map is a presentable infinity-category, up to isomorphism. -/
theorem exists_iso_underlyingCategory
    (x : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ C : PresentableObj.{w, u},
      Nonempty ((CatInfty.obj (PrLTensor.underlyingCategory.app _ x)).obj ≅ C.carrier) := by
  obtain ⟨C, rfl⟩ := PresentableOperationsSanity.exists_underlyingObject_eq x
  exact ⟨C, obj_underlyingCategory C.isPresentable⟩

/-- The nerve of the truth values is sent to an infinity-category with more than one object. -/
theorem not_subsingleton_underlyingCategory_prop :
    ¬ Subsingleton ((CatInfty.obj (PrLTensor.underlyingCategory.app _
      (PrLTensor.underlyingObject propObj.isPresentable))).obj _⦋0⦌) := fun h => by
  obtain ⟨e⟩ := obj_underlyingCategory propObj.isPresentable
  have e₁ : ∀ z, e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun φ => φ.app (op ⦋0⦌) z) e.inv_hom_id
  have := congrArg (fun z => nerveEquiv (e.hom.app (op ⦋0⦌) z))
    (h.elim (e.inv.app (op ⦋0⦌) (nerveEquiv.symm False))
      (e.inv.app (op ⦋0⦌) (nerveEquiv.symm True)))
  have hz : nerveEquiv (nerveEquiv.symm False) = nerveEquiv (nerveEquiv.symm True) :=
    ((congrArg nerveEquiv (e₁ _)).symm.trans this).trans (congrArg nerveEquiv (e₁ _))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hz
  exact false_ne_true hz

/-- Example: the infinity-category of `2`-cochains, the nerve of no category, is sent to itself and
not to its homotopy category. -/
theorem obj_underlyingCategory_twoCochains :
    haveI := HigherCat.quasicategory_twoCochains
    Nonempty ((CatInfty.obj (PrLTensor.underlyingCategory.app _ (PrLTensor.underlyingObject
      FurtherTheory.isPresentable_twoCochains.{w}))).obj ≅ HigherCat.twoCochains) ∧
    ∀ (D : Type) [SmallCategory D], IsEmpty (nerve D ≅ (CatInfty.obj
      (PrLTensor.underlyingCategory.app _ (PrLTensor.underlyingObject
        FurtherTheory.isPresentable_twoCochains.{w}))).obj) := by
  have := HigherCat.quasicategory_twoCochains
  obtain ⟨e⟩ := obj_underlyingCategory FurtherTheory.isPresentable_twoCochains.{w}
  exact ⟨⟨e⟩, fun D _ =>
    ⟨fun e' => (FurtherTheory.isEmpty_nerve_iso_twoCochains D).false (e' ≪≫ e)⟩⟩

/-- On the edge of a cocontinuous functor the forgetful map gives that functor. -/
theorem mapOf_underlyingCategory (C D : PresentableObj.{w, u})
    (f : ∀ j : Fin 1, piSSet (fun _ : {i : Fin 1 // some i = some j} => C.carrier) ⟶ D.carrier)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j))
    (e : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋1⦌)
    (he : e.1 = PrLTensor.edge (fun _ : Fin 1 => C) (fun _ : Fin 1 => D) some f hf) :
    HEq (CatInfty.mapOf (PrLTensor.underlyingCategory.app _ e)).hom
      (piSSetLift fun j => piSSetLift (fun _ : {i : Fin 1 // some i = some j} =>
        piSSetProj (X := fun _ : Fin 1 => C.carrier) 0) ≫ f j) := by
  have h : PrLTensor.underlyingCategory.app (op ⦋1⦌) e = CatInftyTimes.product.app _
      (CartesianOperadSanity.edge (CatFamily.homMk (toFamily fun _ : Fin 1 => C)
        (toFamily fun _ : Fin 1 => D) some f)) := by
    change CatInftyTimes.product.app (op ⦋1⦌) (PrLTensor.inclusion.app (op ⦋1⦌) e.1) = _
    rw [he, (PrLTensorSanity.inclusion_edge (fun _ : Fin 1 => C) (fun _ => D) some f hf).1]
    rfl
  rw [h]
  refine (heq_of_eq ((CatInftyTimes.mapOf_product _).trans (congrArg CatFamily.productHom
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)))).trans ?_
  change HEq (CatFamily.productHom (CatFamily.homMk (toFamily fun _ : Fin 1 => C)
    (toFamily fun _ : Fin 1 => D) some f)) _
  refine heq_of_eq (piSSet_hom_ext fun j => ?_)
  rw [CatFamily.productHom, piSSetLift_proj]
  refine Eq.trans ?_ (piSSetLift_proj _ j).symm
  refine congrArg₂ (· ≫ ·) (piSSet_hom_ext fun i => ?_) (CatFamily.operation_homMk
    (X := toFamily fun _ : Fin 1 => C) (Y := toFamily fun _ : Fin 1 => D) some f j)
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The edge of a cocontinuous functor between one-member families lies in the fibre, so the
previous test applies to it. -/
theorem exists_underlying_edge (C D : PresentableObj.{w, u})
    (f : ∀ j : Fin 1, piSSet (fun _ : {i : Fin 1 // some i = some j} => C.carrier) ⟶ D.carrier)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)) :
    ∃ e : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋1⦌,
      e.1 = PrLTensor.edge (fun _ : Fin 1 => C) (fun _ : Fin 1 => D) some f hf := by
  refine ⟨⟨_, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, ?_⟩⟩, rfl⟩
  refine Eq.trans ?_ (PrLTensorSanity.inclusion_edge (fun _ : Fin 1 => C) (fun _ => D) some f hf).2.symm
  exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-! ### The diagram of an algebra -/

/-- The value at `{*, 1, …, n}` is the product of a family of `n` members. -/
theorem exists_members (A : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} :
    SSet.{u + 1}) _⦋0⦌) (n : ℕ) :
    ∃ X : PresentableFamily.{w, u}, X.1 = n ∧
      (CatInfty.obj ((PrLTensor.algebraDiagram A).app (op ⦋0⦌) ⟨NFin.pt n⟩)).obj =
        piSSet (fun i => (X.2 i).carrier) :=
  ⟨_, PrLTensor.card_members (isOperadMap_algebraSection _ A).1 _,
    PrLTensor.obj_diagram (algebraSection PrLTensor.proj A) (NFin.pt n)⟩

/-- The value at `{*}` has exactly one object. -/
theorem subsingleton_algebraDiagram_zero (A : (operadAlgebras (𝟙 NFin.{u + 1})
    PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton ((CatInfty.obj ((PrLTensor.algebraDiagram A).app (op ⦋0⦌)
      ⟨NFin.pt 0⟩)).obj _⦋0⦌) := by
  obtain ⟨⟨m, X⟩, rfl : m = 0, h⟩ := exists_members A 0
  rw [h]
  exact ⟨fun a b => funext fun i => i.elim0⟩

/-- At `{*, 1}` the diagram is the underlying category of the algebra. -/
theorem algebraDiagram_one (A : (operadAlgebras (𝟙 NFin.{u + 1})
    PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
    (x : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
    (hx : x.1 = (algebraSection PrLTensor.proj A).app _ (NFin.pt 1)) :
    (PrLTensor.algebraDiagram A).app (op ⦋0⦌) ⟨NFin.pt 1⟩ =
      PrLTensor.underlyingCategory.app _ x :=
  (congrArg (fun v => CatInftyTimes.product.app _ (PrLTensor.inclusion.app (op ⦋0⦌) v))
    (hx.trans (congrArg ((algebraSection PrLTensor.proj A).app _)
      (show NFin.pt.{u + 1} 1 = NFin.ofULift.app _ ⟨NFin.pt.{u} 1⟩ from
        ComposableArrows.ext₀ rfl)))).symm

/-- Example: the values of the diagram of the meets are the powers of the nerve of the truth values. -/
theorem obj_algebraDiagram_meet (n : ℕ) :
    (CatInfty.obj ((PrLTensor.algebraDiagram meetAlgebra).app (op ⦋0⦌) ⟨NFin.pt n⟩)).obj =
      piSSet (fun _ : Fin n => nerve Prop) := by
  rw [show PrLTensor.algebraDiagram meetAlgebra = PrLTensor.diagram meetSection from
    congrArg PrLTensor.diagram algebraSection_meetAlgebra]
  rfl

/-- Example: the diagram of the meets takes `{*}` to a point, not to the truth values. -/
theorem subsingleton_algebraDiagram_meet_zero :
    Subsingleton ((CatInfty.obj ((PrLTensor.algebraDiagram meetAlgebra).app (op ⦋0⦌)
      ⟨NFin.pt 0⟩)).obj _⦋0⦌) :=
  subsingleton_algebraDiagram_zero meetAlgebra

/-- The diagram of the algebra of meets is that of its section, to which the next test applies. -/
theorem algebraDiagram_meetAlgebra :
    PrLTensor.algebraDiagram meetAlgebra = PrLTensor.diagram meetSection :=
  congrArg PrLTensor.diagram algebraSection_meetAlgebra

/-- Example: the fold map of two points goes to the meet. -/
theorem diagramFunctor_meet_fold (a b : Prop) :
    nerveEquiv (((PrLTensor.diagramFunctor meetSection (NFin.fold 2)).app (op ⦋0⦌)
      (show (piSSet fun _ : Fin 2 => nerve Prop) _⦋0⦌ from
        ![nerveEquiv.symm a, nerveEquiv.symm b])) (0 : Fin 1)) = a ⊓ b := by
  change nerveEquiv (((CatInfty.mapOf (CatInftyTimes.product.app _ (PrLTensor.inclusion.app _
    (meetSection.app _ (NFin.ofULift.app _ ⟨(NFin.fold.{0} 2).edge⟩))))).hom.app (op ⦋0⦌)
      _) (0 : Fin 1)) = _
  rw [CatInftyTimes.mapOf_product]
  let e : PrLTensor.{1, 0} _⦋1⦌ := meetSection.app _ (NFin.ofULift.app _ ⟨(NFin.fold.{0} 2).edge⟩)
  have hm : (CoherentNerve.underlying (PrLTensor.inclusion.app (op ⦋1⦌) e)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{0} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (meetHom (FinPtd.fold.{1} 2)).1 :=
    (CoherentNerve.underlying_comp_map _ _ _).trans
      ((congrArg (CoherentNerve.underlying PresentableFamily.subcategory.{1, 0}.inclusion).map
        (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans
          ((underlying_inclusion_map _).trans rfl))
  refine (congrArg (fun g : toFamily (copies 2) ⟶ toFamily (copies 1) =>
    nerveEquiv (((CatFamily.productHom g).app (op ⦋0⦌)
    (show (piSSet fun _ : Fin 2 => nerve Prop) _⦋0⦌ from
      ![nerveEquiv.symm a, nerveEquiv.symm b])) (0 : Fin 1))) hm).trans ?_
  change nerveEquiv ((CatFamily.operation (CatFamily.homMk (toFamily (copies 2))
    (toFamily (copies 1)) (FinPtd.fold.{1} 2) fun _ => meetOp _) (0 : Fin 1)).app (op ⦋0⦌)
      (fun i => ![nerveEquiv.symm a, nerveEquiv.symm b] i.1)) = _
  refine (congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌)
    (fun i => ![nerveEquiv.symm a, nerveEquiv.symm b] i.1)))
      (CatFamily.operation_homMk (X := toFamily (copies 2)) (Y := toFamily (copies 1))
        (FinPtd.fold.{1} 2) (fun _ => meetOp _) (0 : Fin 1))).trans ?_
  change (⨅ i : {i : Fin 2 // FinPtd.fold.{1} 2 i = some (0 : Fin 1)},
    nerveEquiv (![nerveEquiv.symm a, nerveEquiv.symm b] i.1)) = a ⊓ b
  refine le_antisymm (le_inf ?_ ?_) (le_iInf ?_)
  · exact (iInf_le _ (⟨0, rfl⟩ : {i : Fin 2 // FinPtd.fold.{1} 2 i = some (0 : Fin 1)})).trans
      (le_of_eq (nerveEquiv.apply_symm_apply a))
  · exact (iInf_le _ (⟨1, rfl⟩ : {i : Fin 2 // FinPtd.fold.{1} 2 i = some (0 : Fin 1)})).trans
      (le_of_eq (nerveEquiv.apply_symm_apply b))
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact inf_le_left.trans (le_of_eq (nerveEquiv.apply_symm_apply a).symm)
    · exact inf_le_right.trans (le_of_eq (nerveEquiv.apply_symm_apply b).symm)


/-! ### The functors under the edges -/

/-- The functor under the edge of a morphism of families of presentable infinity-categories is
the product of its operations. -/
theorem mapOf_product_inclusion {X Y : PresentableFamily.subcategory.{w, u}.Obj} (g : X ⟶ Y) :
    HEq (CatInfty.mapOf (CatInftyTimes.product.app _ (PrLTensor.inclusion.app _
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g))))).hom (CatFamily.productHom g.1) := by
  rw [PrLTensorSanity.inclusion_ofNerve_mk₁]
  exact heq_of_eq ((CatInftyTimes.mapOf_product _).trans (congrArg CatFamily.productHom
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)))

/-- The lift to the next universe of an arrow of pointed finite sets is that arrow. -/
theorem ofULift_mk₁ {m n : ℕ} (α : Fin m → Option (Fin n)) :
    NFin.ofULift.{u}.app (op ⦋1⦌)
        ⟨ComposableArrows.mk₁ (show FinPtd.of.{u} m ⟶ FinPtd.of n from α)⟩ =
      ComposableArrows.mk₁ (show FinPtd.of.{u + 1} m ⟶ FinPtd.of n from α) :=
  ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- **Example.**  Over a map `α` of pointed finite sets the diagram of the truth values sends a
tuple to the tuple whose entry at `j` is the conjunction of the entries that `α` sends to `j`. -/
theorem algebraDiagram_meet_edge {m n : ℕ} (α : Fin m → Option (Fin n)) :
    ∃ F : piSSet (fun _ : Fin m => nerve Prop) ⟶ piSSet (fun _ : Fin n => nerve Prop),
      HEq (CatInfty.mapOf ((PrLTensor.algebraDiagram meetAlgebra).app (op ⦋1⦌)
        ⟨ComposableArrows.mk₁ (show FinPtd.of.{0} m ⟶ FinPtd.of n from α)⟩)).hom F ∧
      ∀ (a : Fin m → Prop) (j : Fin n),
        nerveEquiv (F.app (op ⦋0⦌) (fun i => nerveEquiv.symm (a i)) j) =
          ∀ i, α i = some j → a i := by
  refine ⟨CatFamily.productHom (meetHom α).1, ?_, fun a j => ?_⟩
  · rw [algebraDiagram_meetAlgebra]
    change HEq (CatInfty.mapOf (CatInftyTimes.product.app _ (PrLTensor.inclusion.app _
      (meetSection.app _ (NFin.ofULift.app (op ⦋1⦌) _))))).hom _
    rw [ofULift_mk₁]
    change HEq (CatInfty.mapOf (CatInftyTimes.product.app _ (PrLTensor.inclusion.app _
      ((CoherentNerve.ofNerve _).app _ ((nerveMap MeetAlgebra.meetFunctor).app (op ⦋1⦌) _))))).hom _
    rw [nerveMap_app_mk₁]
    exact mapOf_product_inclusion _
  · change nerveEquiv ((CatFamily.operation (CatFamily.homMk (toFamily (copies m))
      (toFamily (copies n)) α fun _ => meetOp _) j).app (op ⦋0⦌)
        (fun i => nerveEquiv.symm (a i.1))) = _
    refine (congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌) (fun i => nerveEquiv.symm (a i.1))))
      (CatFamily.operation_homMk (X := toFamily (copies m)) (Y := toFamily (copies n))
        α (fun _ => meetOp _) j)).trans ?_
    change (⨅ i : {i : Fin m // α i = some j}, nerveEquiv (nerveEquiv.symm (a i.1))) = _
    simp only [Equiv.apply_symm_apply, iInf_Prop_eq]
    exact propext ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩

/-- **Example.**  The active map of two points to one goes to conjunction, which is neither
disjunction nor a projection. -/
theorem algebraDiagram_meet_fold :
    ∃ F : piSSet (fun _ : Fin 2 => nerve Prop) ⟶ piSSet (fun _ : Fin 1 => nerve Prop),
      HEq (CatInfty.mapOf ((PrLTensor.algebraDiagram meetAlgebra).app (op ⦋1⦌)
        ⟨(NFin.fold.{0} 2).edge⟩)).hom F ∧
      (∀ a b : Prop, nerveEquiv (F.app (op ⦋0⦌)
        (fun i => nerveEquiv.symm (![a, b] i)) 0) = (a ∧ b)) ∧
      ¬ nerveEquiv (F.app (op ⦋0⦌) (fun i => nerveEquiv.symm (![True, False] i)) 0) ∧
      ¬ nerveEquiv (F.app (op ⦋0⦌) (fun i => nerveEquiv.symm (![False, True] i)) 0) := by
  obtain ⟨F, hF, h⟩ := algebraDiagram_meet_edge (FinPtd.fold.{0} 2)
  have h' : ∀ a b : Prop, nerveEquiv (F.app (op ⦋0⦌)
      (fun i => nerveEquiv.symm (![a, b] i)) 0) = (a ∧ b) := fun a b => by
    rw [h]
    refine propext ⟨fun h => ⟨h 0 rfl, h 1 rfl⟩, fun h i _ => ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2
  exact ⟨F, hF, h', by simp [h'], by simp [h']⟩

/-- **Example.**  The map from no point to one goes to the unit, truth. -/
theorem algebraDiagram_meet_unit :
    ∃ F : piSSet (fun _ : Fin 0 => nerve Prop) ⟶ piSSet (fun _ : Fin 1 => nerve Prop),
      HEq (CatInfty.mapOf ((PrLTensor.algebraDiagram meetAlgebra).app (op ⦋1⦌)
        ⟨(NFin.fold.{0} 0).edge⟩)).hom F ∧
      ∀ a : Fin 0 → Prop, nerveEquiv (F.app (op ⦋0⦌) (fun i => nerveEquiv.symm (a i)) 0) = True := by
  obtain ⟨F, hF, h⟩ := algebraDiagram_meet_edge (FinPtd.fold.{0} 0)
  exact ⟨F, hF, fun a => (h a 0).trans (propext ⟨fun _ => trivial, fun _ i => i.elim0⟩)⟩

/-- **Example.**  The inert map to one point that keeps the first of two points goes to the
projection to the first factor. -/
theorem algebraDiagram_meet_inert :
    ∃ F : piSSet (fun _ : Fin 2 => nerve Prop) ⟶ piSSet (fun _ : Fin 1 => nerve Prop),
      HEq (CatInfty.mapOf ((PrLTensor.algebraDiagram meetAlgebra).app (op ⦋1⦌)
        ⟨ComposableArrows.mk₁
          (show FinPtd.of.{0} 2 ⟶ FinPtd.of 1 from ![some (0 : Fin 1), none])⟩)).hom F ∧
      ∀ a b : Prop, nerveEquiv (F.app (op ⦋0⦌)
        (fun i => nerveEquiv.symm (![a, b] i)) 0) = a := by
  obtain ⟨F, hF, h⟩ := algebraDiagram_meet_edge ![some (0 : Fin 1), none]
  refine ⟨F, hF, fun a b => (h _ _).trans (propext ⟨fun h => h 0 rfl, fun ha i hi => ?_⟩)⟩
  fin_cases i
  · exact ha
  · exact absurd hi (by simp)

/-- For every algebra and every map `α` of pointed finite sets the functor of the diagram is, in
the entry `j`, the operation `f j` of the algebra on the entries that `α` sends to `j`, and it
preserves small colimits separately in each of them. -/
theorem algebraDiagram_edge (A : (operadAlgebras (𝟙 NFin.{u + 1})
    PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌) {m n : ℕ} (α : Fin m → Option (Fin n)) :
    ∃ (C : Fin m → PresentableObj.{w, u}) (D : Fin n → PresentableObj.{w, u})
      (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier)
      (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)),
      (algebraSection PrLTensor.proj.{w, u} A).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (show FinPtd.of.{u + 1} m ⟶ FinPtd.of n from α)) =
          PrLTensor.edge C D α f hf ∧
      HEq (CatInfty.mapOf ((PrLTensor.algebraDiagram A).app (op ⦋1⦌)
        ⟨ComposableArrows.mk₁ (show FinPtd.of.{u} m ⟶ FinPtd.of n from α)⟩)).hom
        (piSSetLift (fun j => (piSSetLift fun i : {i // α i = some j} =>
          piSSetProj i.1) ≫ f j) :
          piSSet (fun i => (C i).carrier) ⟶ piSSet (fun j => (D j).carrier)) := by
  let S := algebraSection PrLTensor.proj.{w, u} A
  obtain ⟨m', n', C, D, β, f, hf, hs⟩ := PrLTensorSanity.exists_eq_edge (S.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (show FinPtd.of.{u + 1} m ⟶ FinPtd.of n from α)))
  have hp : ComposableArrows.mk₁ (show FinPtd.of.{u + 1} m' ⟶ FinPtd.of n' from β) =
      ComposableArrows.mk₁ (show FinPtd.of.{u + 1} m ⟶ FinPtd.of n from α) := by
    rw [← (PrLTensorSanity.inclusion_edge C D β f hf).2, ← hs]
    exact ConcreteCategory.congr_hom (congr_app (isOperadMap_algebraSection _ A).1 (op ⦋1⦌)) _
  obtain rfl : m' = m := congrArg (fun F : ComposableArrows FinPtd.{u + 1} 1 => (F.obj 0).card) hp
  obtain rfl : n' = n := congrArg (fun F : ComposableArrows FinPtd.{u + 1} 1 => (F.obj 1).card) hp
  obtain rfl : β = α := PresentableOperationsSanity.mk₁_injective hp
  refine ⟨C, D, f, hf, hs, ?_⟩
  change HEq (CatInfty.mapOf (CatInftyTimes.product.app _ (PrLTensor.inclusion.app _
    (S.app _ (NFin.ofULift.app (op ⦋1⦌) _))))).hom _
  rw [ofULift_mk₁, hs]
  refine (mapOf_product_inclusion (PrLTensor.familyHom C D β f hf)).trans (heq_of_eq ?_)
  refine piSSet_hom_ext fun j => ?_
  exact congrArg ((piSSetLift fun i : {i : Fin m' // β i = some j} =>
    piSSetProj (X := fun i => (C i).carrier) i.1) ≫ ·)
      (CatFamily.operation_homMk (X := toFamily C) (Y := toFamily D) β f j)

/-- For every algebra the functor at `ρ^i` is, up to natural equivalence, the projection to the
`i`-th of `n` factors followed by an equivalence with the underlying category: the value at
`{*, 1, …, n}` is the `n`-th power of the underlying category. -/
theorem algebraDiagram_rho (A : (operadAlgebras (𝟙 NFin.{u + 1})
    PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌) (n : ℕ) (i : Fin n) :
    ∃ (C : Fin n → PresentableObj.{w, u}) (E : (C i).carrier ⟶
        (CatInfty.obj ((PrLTensor.algebraDiagram A).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj)
      (G : piSSet (fun l => (C l).carrier) ⟶
        (CatInfty.obj ((PrLTensor.algebraDiagram A).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj),
      IsEquivalence E ∧
      HEq (CatInfty.mapOf ((PrLTensor.algebraDiagram A).app (op ⦋1⦌)
        ⟨(NFin.rho.{u} n i).edge⟩)).hom G ∧
      AreNaturallyEquivalent G (piSSetProj i ≫ E) := by
  obtain ⟨C, E, G, hE, hG, h⟩ := FurtherTheory.PrLAlgebra.exists_isEquivalence_rho i A
  exact ⟨C, E, G, hE, hG, h⟩

/-- An edge of the forgetful map between two presentable infinity-categories is a functor
preserving small colimits, and every such functor occurs. -/
theorem exists_edge_underlyingCategory_iff (C D : PresentableObj.{w, u})
    (φ : piSSet (fun _ : Fin 1 => C.carrier) ⟶ piSSet (fun _ : Fin 1 => D.carrier)) :
    (∃ e : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋1⦌,
      (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}).δ 1 e =
        PrLTensor.underlyingObject C.isPresentable ∧
      (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}).δ 0 e =
        PrLTensor.underlyingObject D.isPresentable ∧
      HEq (CatInfty.mapOf (PrLTensor.underlyingCategory.app _ e)).hom φ) ↔
    ∃ F : C.carrier ⟶ D.carrier, SSet.PreservesSmallColimits.{w} F ∧
      φ = piSSetProj (0 : Fin 1) ≫ F ≫ piSSetLift (fun _ => 𝟙 D.carrier) := by
  have hmap : ∀ (f : ∀ j : Fin 1, piSSet (fun _ : {i : Fin 1 // some i = some j} => C.carrier) ⟶
      D.carrier) (hf : ∀ j, PreservesColimitsSeparately.{w} (f j))
      (e : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋1⦌)
      (_ : e.1 = PrLTensor.edge (fun _ : Fin 1 => C) (fun _ : Fin 1 => D) some f hf),
      HEq (CatInfty.mapOf (PrLTensor.underlyingCategory.app _ e)).hom
        (piSSetProj (0 : Fin 1) ≫ ((piSSetLift fun _ : {i : Fin 1 // some i = some (0 : Fin 1)} => 𝟙 C.carrier) ≫ f 0) ≫
          piSSetLift (fun _ => 𝟙 D.carrier)) := fun f hf e he => by
    refine (mapOf_underlyingCategory C D f hf e he).trans (heq_of_eq ?_)
    refine piSSet_hom_ext fun j => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hl : (piSSetLift (fun i : {i : Fin 1 // some i = some (0 : Fin 1)} =>
          piSSetProj (X := fun _ : Fin 1 => C.carrier) 0)) =
        piSSetProj (X := fun _ : Fin 1 => C.carrier) 0 ≫
          piSSetLift (fun _ : {i : Fin 1 // some i = some (0 : Fin 1)} => 𝟙 C.carrier) :=
      piSSet_hom_ext fun i => by rw [piSSetLift_proj, Category.assoc, piSSetLift_proj, Category.comp_id]
    rw [piSSetLift_proj, Category.assoc, Category.assoc, piSSetLift_proj, Category.comp_id, ← Category.assoc, hl]
  constructor
  · rintro ⟨e, h1, h0, hφ⟩
    obtain ⟨m, n, C', D', α, f, hf, he⟩ := PrLTensorSanity.exists_eq_edge e.1
    have hC : PrLTensor.object C' = PrLTensor.object (fun _ : Fin 1 => C) :=
      ((congrArg (PrLTensor.{w, u}.δ 1) he).trans (PrLTensorSanity.δ_edge C' D' α f hf).1).symm.trans
        (congrArg Subtype.val h1)
    have hD : PrLTensor.object D' = PrLTensor.object (fun _ : Fin 1 => D) :=
      ((congrArg (PrLTensor.{w, u}.δ 0) he).trans (PrLTensorSanity.δ_edge C' D' α f hf).2).symm.trans
        (congrArg Subtype.val h0)
    have hC' := nerveEquiv.symm.injective
      (CoherentNerve.ofNerve_app_injective PresentableFamily.subcategory.{w, u}.Obj _ hC)
    have hD' := nerveEquiv.symm.injective
      (CoherentNerve.ofNerve_app_injective PresentableFamily.subcategory.{w, u}.Obj _ hD)
    obtain ⟨rfl, hC''⟩ := Sigma.mk.inj_iff.1 hC'
    obtain ⟨rfl, hD''⟩ := Sigma.mk.inj_iff.1 hD'
    obtain rfl := eq_of_heq hC''
    obtain rfl := eq_of_heq hD''
    have hα : α = some := by
      obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2
      rw [he, (PrLTensorSanity.inclusion_edge (fun _ : Fin 1 => C) (fun _ : Fin 1 => D) α f hf).2] at hg
      refine PresentableOperationsSanity.mk₁_injective (hg.symm.trans ?_)
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    subst hα
    refine ⟨(piSSetLift fun _ : {i : Fin 1 // some i = some (0 : Fin 1)} => 𝟙 C.carrier) ≫ f 0, ?_,
      eq_of_heq (hφ.symm.trans (hmap f hf e he))⟩
    have h := hf 0 ⟨0, rfl⟩ fun i hi => absurd (Subtype.ext (Subsingleton.elim _ _)) hi
    refine (congrArg (fun G => SSet.PreservesSmallColimits.{w} (G ≫ f 0)) ?_).mp h
    refine piSSet_hom_ext fun i => ?_
    obtain rfl : i = ⟨0, rfl⟩ := Subtype.ext (Subsingleton.elim _ _)
    exact piSSetInsert_proj_self _ _
  · rintro ⟨F, hF, rfl⟩
    let f : ∀ j : Fin 1, piSSet (fun _ : {i : Fin 1 // some i = some j} => C.carrier) ⟶ D.carrier :=
      fun j => piSSetProj (⟨j, rfl⟩ : {i : Fin 1 // some i = some j}) ≫ F
    have hf : ∀ j, PreservesColimitsSeparately.{w} (f j) := by
      rintro j ⟨i, hi⟩ x
      obtain rfl : i = j := Option.some.inj hi
      refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr hF
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [piSSetInsert_proj_self (X := fun _ : {i' : Fin 1 // some i' = some i} => C.carrier) ⟨i, rfl⟩ x]
      exact Category.id_comp F
    obtain ⟨e, he⟩ := exists_underlying_edge C D f hf
    have hF' : (piSSetLift fun _ : {i : Fin 1 // some i = some (0 : Fin 1)} => 𝟙 C.carrier) ≫
        f 0 = F := by rw [← Category.assoc, piSSetLift_proj, Category.id_comp]
    have hm := hmap f hf e he
    rw [hF'] at hm
    refine ⟨e, Subtype.ext ?_, Subtype.ext ?_, hm⟩
    · exact (congrArg (PrLTensor.{w, u}.δ 1) he).trans (PrLTensorSanity.δ_edge (fun _ : Fin 1 => C) (fun _ : Fin 1 => D) some f hf).1
    · exact (congrArg (PrLTensor.{w, u}.δ 0) he).trans (PrLTensorSanity.δ_edge (fun _ : Fin 1 => C) (fun _ : Fin 1 => D) some f hf).2

/-- Non-example: the functor constant at truth, which does not preserve the empty colimit, is the
functor of no edge of the forgetful map. -/
theorem not_exists_edge_const_true :
    ¬ ∃ e : (underlying PrLTensor.proj.{1, 0} : SSet.{1}) _⦋1⦌,
      (underlying PrLTensor.proj.{1, 0} : SSet.{1}).δ 1 e =
        PrLTensor.underlyingObject propObj.isPresentable ∧
      (underlying PrLTensor.proj.{1, 0} : SSet.{1}).δ 0 e =
        PrLTensor.underlyingObject propObj.isPresentable ∧
      HEq (CatInfty.mapOf (PrLTensor.underlyingCategory.app _ e)).hom
        (piSSetLift (fun _ : Fin 1 => (SSet.const (nerveEquiv.symm True) :
          piSSet (fun _ : Fin 1 => nerve Prop) ⟶ nerve Prop))) := fun h => by
  obtain ⟨F, hF, hφ⟩ := (exists_edge_underlyingCategory_iff propObj propObj _).1 h
  have hT : ∀ x, F.app (op ⦋0⦌) x = nerveEquiv.symm True := fun x => by
    refine (congrArg (fun ψ => (ψ.app (op ⦋0⦌) (fun _ : Fin 1 => x)) (0 : Fin 1)) hφ).symm.trans ?_
    change (SSet.const (nerveEquiv.symm True) :
      piSSet (fun _ : Fin 1 => nerve Prop) ⟶ nerve Prop).app (op ⦋0⦌) (fun _ => x) = _
    exact InitialVertex.const_app_zero _ _
  obtain ⟨d, hd⟩ := propObj.isPresentable.1 (DiscreteDiagram.sset PEmpty.{1})
    (fun _ => (inferInstance : Small.{1} PEmpty.{1})) (DiscreteDiagram.hom fun e => e.elim)
  have : IsEmpty ((DiscreteDiagram.sset PEmpty.{1}) _⦋0⦌) :=
    ⟨fun k => (show PEmpty.{1} from k).elim⟩
  have h' := (mapsToColimit_nerve_iff_isLUB _ _ d).1
    (hF _ (fun _ => (inferInstance : Small.{1} PEmpty.{1})) _ d hd)
  rw [Set.range_eq_empty, isLUB_empty_iff] at h'
  have h'' := h' False
  change nerveEquiv (F.app (op ⦋0⦌) (coconeApex d)) ≤ False at h''
  rw [hT, Equiv.apply_symm_apply] at h''
  exact h'' trivial

/-- **Example.**  The unit of `Pr^L`, the infinity-category of spaces, is sent to the spaces, which
has the empty space and the point as two objects. -/
theorem obj_underlyingCategory_spaces [SSet.infinityCategoryOfSpaces.{u}.Quasicategory]
    (hS : IsPresentable.{u} SSet.infinityCategoryOfSpaces.{u}) :
    Nonempty ((CatInfty.obj (PrLTensor.underlyingCategory.app _
      (PrLTensor.underlyingObject hS))).obj ≅ SSet.infinityCategoryOfSpaces.{u}) ∧
    ¬ Subsingleton ((CatInfty.obj (PrLTensor.underlyingCategory.app _
      (PrLTensor.underlyingObject hS))).obj _⦋0⦌) := by
  obtain ⟨e⟩ := obj_underlyingCategory hS
  refine ⟨⟨e⟩, fun h => ?_⟩
  have h' : Subsingleton (SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) :=
    (e.app (op ⦋0⦌)).toEquiv.symm.subsingleton
  let S : Type u → SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ := fun T =>
    (CoherentNerve.ofNerve (ObjectProperty.FullSubcategory
      (KanComplex : ObjectProperty SSet.{u}))).app (op ⦋0⦌)
        (nerveEquiv.symm (show ObjectProperty.FullSubcategory
          (KanComplex : ObjectProperty SSet.{u}) from
            ⟨(Functor.const SimplexCategoryᵒᵖ).obj T, SSet.kanComplex_const T⟩))
  have hT := congrArg (fun X : ObjectProperty.FullSubcategory
      (KanComplex : ObjectProperty SSet.{u}) => X.obj.obj (op ⦋0⦌))
    (nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _
      (h'.elim (S PEmpty.{u + 1}) (S PUnit.{u + 1}))))
  exact (cast (hT.symm) PUnit.unit).elim

end InfinityCat.PrLAlgebraSanity
