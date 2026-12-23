import Canon.InfinityCat.PresentableTensor
import Canon.InfinityCat.PrLTensor.Sanity
import Canon.InfinityCat.UnitTransformation.Sanity
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Tests for functors with a left adjoint and the two kinds of edges of the tensor product

Between nerves of categories the members of `RFun` are the nerves of right adjoint functors: on
`{0 < 1}` the constant functor at `1` is one and the constant functor at `0`, a left adjoint, is
not.  A functor of two variables and an object give edges over the maps from two points and from
none to one; their operations are the functor, first variable first, and the object, which the
edges determine.
-/

namespace InfinityCat.PresentableTensorSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open CartesianOperadSanity (edge)
open PrLTensorSanity (toFamily meetMap preservesColimitsInEachVariable_meetMap)
open PrLSanity (enatObj)

/-! ### Functors with a left adjoint -/

/-- A functor belongs to `RFun(X, Y)` exactly when some functor is left adjoint to it. -/
theorem mem_rightAdjointFunctors_iff {X Y : SSet.{u}} (G : X ⟶ Y) :
    homVertexEquiv X Y G ∈ (rightAdjointFunctors X Y).obj (op ⦋0⦌) ↔
      ∃ L : Y ⟶ X, IsLeftAdjoint L G := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at h'
    exact (congrArg (fun g => ∃ L : Y ⟶ X, IsLeftAdjoint L g)
      ((homVertexEquiv X Y).symm_apply_apply G)).mp h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq]
    exact (congrArg (fun g => ∃ L : Y ⟶ X, IsLeftAdjoint L g)
      ((homVertexEquiv X Y).symm_apply_apply G)).mpr h

/-- The notion of category theory: between nerves these are the right adjoint functors. -/
theorem mem_rightAdjointFunctors_nerve_iff {E E' : Type u} [Category.{u} E] [Category.{u} E']
    (G : E' ⥤ E) :
    homVertexEquiv (nerve E') (nerve E) (nerveMap G) ∈
        (rightAdjointFunctors (nerve E') (nerve E)).obj (op ⦋0⦌) ↔ G.IsRightAdjoint := by
  rw [mem_rightAdjointFunctors_iff]
  constructor
  · rintro ⟨L, hL⟩
    rw [← nerveMap_functorOfNerveMap L] at hL
    exact (UnitTransformationSanity.isLeftAdjoint_nerve_iff.1 hL).some.isRightAdjoint
  · intro h
    exact ⟨nerveMap G.leftAdjoint,
      UnitTransformationSanity.isLeftAdjoint_nerve_iff.2 ⟨Adjunction.ofIsRightAdjoint G⟩⟩

/-- Example: the constant functor at `1` of `{0 < 1}`; non-example: the one at `0`, although it
is a left adjoint. -/
theorem mem_rightAdjointFunctors_const :
    homVertexEquiv (nerve (Fin 2)) (nerve (Fin 2))
        (nerveMap ((Functor.const (Fin 2)).obj (1 : Fin 2))) ∈
      (rightAdjointFunctors (nerve (Fin 2)) (nerve (Fin 2))).obj (op ⦋0⦌) ∧
    homVertexEquiv (nerve (Fin 2)) (nerve (Fin 2))
        (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 2))) ∉
      (rightAdjointFunctors (nerve (Fin 2)) (nerve (Fin 2))).obj (op ⦋0⦌) ∧
    IsLeftAdjoint (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 2)))
      (nerveMap ((Functor.const (Fin 2)).obj (1 : Fin 2))) := by
  have adj : (Functor.const (Fin 2)).obj (0 : Fin 2) ⊣
      (Functor.const (Fin 2)).obj (1 : Fin 2) :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun x y =>
          { toFun := fun _ => homOfLE (Fin.le_last x)
            invFun := fun _ => homOfLE (Fin.zero_le y)
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
        homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
        homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  refine ⟨(mem_rightAdjointFunctors_nerve_iff _).2 adj.isRightAdjoint, fun h => ?_,
    UnitTransformationSanity.isLeftAdjoint_nerve_iff.2 ⟨adj⟩⟩
  have := (mem_rightAdjointFunctors_nerve_iff _).1 h
  have k := ((Adjunction.ofIsRightAdjoint ((Functor.const (Fin 2)).obj (0 : Fin 2))).homEquiv
    (1 : Fin 2) (1 : Fin 2)) (homOfLE (Fin.le_last _))
  exact absurd (leOfHom k : (1 : Fin 2) ≤ 0) (by decide)

/-- All transformations between two members belong to `RFun`: it is a full subcategory. -/
theorem edge_mem_rightAdjointFunctors_iff {X Y : SSet.{u}} (e : ((ihom X).obj Y) _⦋1⦌) :
    e ∈ (rightAdjointFunctors X Y).obj (op ⦋1⦌) ↔
      ((ihom X).obj Y).δ 1 e ∈ (rightAdjointFunctors X Y).obj (op ⦋0⦌) ∧
        ((ihom X).obj Y).δ 0 e ∈ (rightAdjointFunctors X Y).obj (op ⦋0⦌) := by
  refine ⟨fun h => ⟨(rightAdjointFunctors X Y).map (SimplexCategory.δ 1).op h,
      (rightAdjointFunctors X Y).map (SimplexCategory.δ 0).op h⟩,
    fun h v => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, v = SimplexCategory.const _ _ k :=
    ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
  fin_cases k
  · have h' := h.1 (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id] at h'
    have hc : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) :=
      SimplexCategory.eq_const_of_zero _
    exact (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => ((ihom X).obj Y).map t.op e ∈
      {v | ∃ L : Y ⟶ X, IsLeftAdjoint L ((homVertexEquiv X Y).symm v)}) hc).mp h'
  · have h' := h.2 (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id] at h'
    have hc : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) :=
      SimplexCategory.eq_const_of_zero _
    exact (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => ((ihom X).obj Y).map t.op e ∈
      {v | ∃ L : Y ⟶ X, IsLeftAdjoint L ((homVertexEquiv X Y).symm v)}) hc).mp h'

/-! ### Operations of two inputs and of none -/

/-- The edge of a morphism of families determines its operations. -/
theorem eq_of_edge_eq {X Y : CatFamily.{u}} {α : Fin X.card → Option (Fin Y.card)}
    (p q : ∀ j, X.inputs α j ⟶ Y.member j)
    (h : edge (CatFamily.homMk X Y α p) = edge (CatFamily.homMk X Y α q)) : p = q := by
  have h' := Functor.congr_hom (CoherentNerve.ofNerve_app_injective _ _ h)
    (homOfLE (Fin.zero_le (1 : Fin 2)))
  exact (CartesianOperadSanity.index_comp_and_ext (CatFamily.homMk X Y α p) (𝟙 Y) α p q).2.1
    (h'.trans ((Category.id_comp _).trans (Category.comp_id _)))

section Edges

variable {C D T : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [T.Quasicategory]
  (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D) (hT : IsPresentable.{w} T)

/-- The edge of `P` runs from the pair `(C, D)` to `T`, over the fold map of two points. -/
theorem δ_and_proj_bilinearEdge (P : C ⊗ D ⟶ T)
    (hP : homEquiv' (C ⊗ D) T P ∈ (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌)) :
    PrLTensor.{w, u}.δ 1 (PrLTensor.bilinearEdge hC hD hT P hP) =
        PrLTensor.object ![PrLTensor.member hC, PrLTensor.member hD] ∧
      PrLTensor.{w, u}.δ 0 (PrLTensor.bilinearEdge hC hD hT P hP) =
        PrLTensor.object (fun _ : Fin 1 => PrLTensor.member hT) ∧
      PrLTensor.proj.app _ (PrLTensor.bilinearEdge hC hD hT P hP) =
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from
          fun _ => some 0) :=
  ⟨(PrLTensorSanity.δ_edge _ _ _ _ _).1, (PrLTensorSanity.δ_edge _ _ _ _ _).2,
    (PrLTensorSanity.inclusion_edge _ _ _ _ _).2⟩

/-- Its one operation is the one given by `P`. -/
theorem inclusion_bilinearEdge (P : C ⊗ D ⟶ T)
    (hP : homEquiv' (C ⊗ D) T P ∈ (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌)) :
    PrLTensor.inclusion.app _ (PrLTensor.bilinearEdge hC hD hT P hP) =
      edge (CatFamily.homMk (toFamily ![PrLTensor.member hC, PrLTensor.member hD])
        (toFamily fun _ : Fin 1 => PrLTensor.member hT) (fun _ => some (0 : Fin 1))
        (PrLTensor.bilinearOperation hC hD P)) :=
  (PrLTensorSanity.inclusion_edge _ _ _ _ _).1

/-- The member with index `0` goes to the first variable of `P`, that with index `1` to the
second. -/
theorem bilinearOperation_app (P : C ⊗ D ⟶ T) (j : Fin 1) (d : SimplexCategoryᵒᵖ) (x) :
    (PrLTensor.bilinearOperation hC hD P j).app d x = P.app d
      (x ⟨0, congrArg some (Subsingleton.elim _ _)⟩,
        x ⟨1, congrArg some (Subsingleton.elim _ _)⟩) :=
  rfl

/-- The edge determines `P`. -/
theorem bilinearEdge_injective (P P' : C ⊗ D ⟶ T)
    (hP : homEquiv' (C ⊗ D) T P ∈ (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌))
    (hP' : homEquiv' (C ⊗ D) T P' ∈ (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌))
    (h : PrLTensor.bilinearEdge hC hD hT P hP = PrLTensor.bilinearEdge hC hD hT P' hP') :
    P = P' := by
  have h' := (PrLTensorSanity.inclusion_edge _ _ _ _ _).1.symm.trans
    ((congrArg (fun s => PrLTensor.inclusion.app _ s) h).trans
      (PrLTensorSanity.inclusion_edge _ _ _ _ _).1)
  have k := congrFun (eq_of_edge_eq _ _ h') (0 : Fin 1)
  ext d ⟨c, c'⟩
  have hx := ConcreteCategory.congr_hom (congr_app k d) fun i =>
    match i with
    | ⟨⟨0, _⟩, _⟩ => c
    | ⟨⟨1, _⟩, _⟩ => c'
  exact hx

/-- The edge of an object runs from the empty family to `T`, over the map from the base point
alone to `{*, 1}`. -/
theorem δ_and_proj_objectEdge (x : T _⦋0⦌) :
    PrLTensor.{w, u}.δ 1 (PrLTensor.objectEdge hT x) =
        PrLTensor.object (Fin.elim0 : Fin 0 → PresentableObj.{w, u}) ∧
      PrLTensor.{w, u}.δ 0 (PrLTensor.objectEdge hT x) =
        PrLTensor.object (fun _ : Fin 1 => PrLTensor.member hT) ∧
      PrLTensor.proj.app _ (PrLTensor.objectEdge hT x) =
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 0 ⟶ FinPtd.of 1 from Fin.elim0) :=
  ⟨(PrLTensorSanity.δ_edge _ _ _ _ _).1, (PrLTensorSanity.δ_edge _ _ _ _ _).2,
    (PrLTensorSanity.inclusion_edge _ _ _ _ _).2.trans (by
      refine congrArg ComposableArrows.mk₁ ?_
      exact funext fun i => i.elim0)⟩

/-- Its one operation, of no inputs, has the value `x`. -/
theorem inclusion_objectEdge (x : T _⦋0⦌) :
    ∃ f : ∀ j, piSSet (fun i : {i : Fin 0 // FinPtd.fold.{u} 0 i = some j} =>
        ((Fin.elim0 : Fin 0 → PresentableObj.{w, u}) i.1).carrier) ⟶ T,
      PrLTensor.inclusion.app _ (PrLTensor.objectEdge hT x) =
        edge (CatFamily.homMk (toFamily (Fin.elim0 : Fin 0 → PresentableObj.{w, u}))
          (toFamily fun _ : Fin 1 => PrLTensor.member hT) (FinPtd.fold.{u} 0) f) ∧
      ∀ j z, (f j).app (op ⦋0⦌) z = x :=
  ⟨_, (PrLTensorSanity.inclusion_edge _ _ _ _ _).1, fun _ _ => by
    simp⟩

/-- The edge determines the object. -/
theorem objectEdge_injective : Function.Injective (PrLTensor.objectEdge hT) := fun x y h => by
  have h' := (PrLTensorSanity.inclusion_edge _ _ _ _ _).1.symm.trans
    ((congrArg (fun s => PrLTensor.inclusion.app _ s) h).trans
      (PrLTensorSanity.inclusion_edge _ _ _ _ _).1)
  have k := congrFun (eq_of_edge_eq _ _ h') (0 : Fin 1)
  have hx := ConcreteCategory.congr_hom (congr_app k (op ⦋0⦌)) fun i => i.1.elim0
  simpa using hx

/-- Every edge from the empty family to `T` is the edge of an object. -/
theorem exists_eq_objectEdge
    (f : ∀ j, piSSet (fun i : {i : Fin 0 // FinPtd.fold.{u} 0 i = some j} =>
      ((Fin.elim0 : Fin 0 → PresentableObj.{w, u}) i.1).carrier) ⟶ T)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)) :
    ∃ x, PrLTensor.edge (Fin.elim0 : Fin 0 → PresentableObj.{w, u})
      (fun _ : Fin 1 => PrLTensor.member hT) (FinPtd.fold.{u} 0) f hf =
        PrLTensor.objectEdge hT x := by
  refine ⟨(f 0).app (op ⦋0⦌) fun i => i.1.elim0, ?_⟩
  have h : f = fun _ => SSet.const ((f 0).app (op ⦋0⦌) fun i => i.1.elim0) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    ext d z
    obtain rfl : z = fun i => i.1.elim0 := funext fun i => i.1.elim0
    refine Eq.trans ?_ (NatTrans.naturality_apply (f 0) (d.unop.const ⦋0⦌ 0).op _)
    exact congrArg ((f 0).app d) (funext fun i => i.1.elim0)
  have key : ∀ (g : ∀ j, _ ⟶ T) (hg : ∀ j, PreservesColimitsSeparately.{w} (g j)), f = g →
      PrLTensor.edge (Fin.elim0 : Fin 0 → PresentableObj.{w, u})
        (fun _ : Fin 1 => PrLTensor.member hT) (FinPtd.fold.{u} 0) f hf =
      PrLTensor.edge Fin.elim0 (fun _ : Fin 1 => PrLTensor.member hT) (FinPtd.fold.{u} 0) g hg := by
    rintro g hg rfl
    rfl
  exact key _ _ h

end Edges

/-- Example: the meet and the two objects `0` and `⊤` of `ℕ∞` give edges of the operad. -/
theorem exists_edges_enat :
    ∃ (_ : (nerve ℕ∞).Quasicategory) (h : IsPresentable.{1} (nerve ℕ∞))
      (hP : homEquiv' (nerve ℕ∞ ⊗ nerve ℕ∞) (nerve ℕ∞) meetMap ∈
        (biCocontinuousFunctors.{1} (nerve ℕ∞) (nerve ℕ∞) (nerve ℕ∞)).obj (op ⦋0⦌)),
      PrLTensor.{1, 0}.δ 1 (PrLTensor.bilinearEdge h h h meetMap hP) =
          PrLTensor.object ![PrLTensor.member h, PrLTensor.member h] ∧
        PrLTensor.objectEdge h (nerveEquiv.symm (0 : ℕ∞)) ≠
          PrLTensor.objectEdge h (nerveEquiv.symm (⊤ : ℕ∞)) := by
  refine ⟨inferInstance, PresentableCategorySanity.isPresentable_succ_nerve_enat_and_set_nat.1,
    fun v => ?_, (δ_and_proj_bilinearEdge _ _ _ _ _).1, fun h => ?_⟩
  · obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq]
    exact (congrArg PreservesColimitsInEachVariable.{1}
      ((homVertexEquiv (nerve ℕ∞ ⊗ nerve ℕ∞) (nerve ℕ∞)).symm_apply_apply meetMap)).mpr
        preservesColimitsInEachVariable_meetMap
  · exact ENat.top_ne_zero (nerveEquiv.symm.injective (objectEdge_injective _ h)).symm

end InfinityCat.PresentableTensorSanity
