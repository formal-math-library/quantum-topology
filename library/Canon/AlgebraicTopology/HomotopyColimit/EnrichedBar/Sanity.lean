import Canon.AlgebraicTopology.HomotopyColimit.EnrichedBar
import Canon.AlgebraicTopology.HomotopyColimit.EnrichedBar.Widening.Agreement
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization.Sanity
import Canon.Lemmas.Topology.RealizationClass
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Int

universe w u

section Scoped

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace EnrichedBarSanity

/-- The functor constant at the one-point type. -/
abbrev point (C : Type w) [SmallCategory C] : C ⥤ Type w := (Functor.const C).obj PUnit.{w + 1}

/-- `B_•(∗, D, ∗)` in `Set` (tensor the cartesian product) is the nerve `ND`, as simplicial
sets: the summands are indexed by the simplices of `ND` and the structure maps are the nerve's. -/
theorem twoSidedBar_point_iso_nerve (D : Type w) [SmallCategory D] :
    Nonempty (SimplicialObject.twoSidedBar (curriedTensor (Type w)) (point Dᵒᵖ) (point D) ≅
      nerve D) :=
  ⟨NatIso.ofComponents (fun n ↦
    { hom := Limits.Sigma.desc fun d ↦ (↾fun _ ↦ d : _ ⟶ (nerve D).obj n)
      inv := ↾fun d ↦ Limits.Sigma.ι (fun d : ComposableArrows D n.unop.len ↦
        (PUnit.{w + 1} ⊗ PUnit.{w + 1} : Type w)) d (PUnit.unit, PUnit.unit)
      hom_inv_id := Limits.Sigma.hom_ext _ _ fun d ↦ by
        erw [Limits.Sigma.ι_desc_assoc]
        ext x
        rfl
      inv_hom_id := by
        ext d
        exact ConcreteCategory.congr_hom (Limits.Sigma.ι_desc
          (fun d ↦ (↾fun _ ↦ d : _ ⟶ (nerve D).obj n)) d) _ })
    fun θ ↦ Limits.Sigma.hom_ext _ _ fun d ↦ by
      dsimp [SimplicialObject.twoSidedBar]
      simp only [Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
      ext x
      rfl⟩

/-- Over the empty category, every level `B_n(G, ∅, F)` is empty (an empty coproduct). -/
theorem twoSidedBar_empty (T : Type w ⥤ Type w ⥤ Type w)
    (G : (Discrete PEmpty.{w + 1})ᵒᵖ ⥤ Type w) (F : Discrete PEmpty.{w + 1} ⥤ Type w)
    (n : SimplexCategoryᵒᵖ) : IsEmpty ((SimplicialObject.twoSidedBar T G F).obj n) :=
  ⟨fun x ↦ ((Limits.Sigma.desc fun d ↦ ↾fun _ ↦ (d.obj 0).as.elim :
    (SimplicialObject.twoSidedBar T G F).obj n ⟶ PEmpty.{w + 1}) x).elim⟩

/-- `C¹(F, D, F)` (cotensor = function sets) is inhabited by `(F(d₀ → d₁))_{d⃗}`: the cotensor
exponent is `G d₀` and the base `F d₁`, not the other way round. -/
theorem cobar_self_one_nonempty (D : Type w) [SmallCategory D] (F : D ⥤ Type w) :
    Nonempty ((CosimplicialObject.cobar coyoneda F F).obj ⦋1⦌) :=
  ⟨(Limits.Pi.lift (fun d ↦ ↾fun _ ↦ F.map (d.map (homOfLE (Fin.zero_le _)))) :
    PUnit.{w + 1} ⟶ (CosimplicialObject.cobar coyoneda F F).obj ⦋1⦌) PUnit.unit⟩

/-- Over the empty category, every level `Cⁿ(G, ∅, F)` is a point, in particular inhabited
(an empty product). -/
theorem cobar_empty_nonempty (P : (Type w)ᵒᵖ ⥤ Type w ⥤ Type w)
    (G : Discrete PEmpty.{w + 1} ⥤ Type w) (F : Discrete PEmpty.{w + 1} ⥤ Type w)
    (n : SimplexCategory) : Nonempty ((CosimplicialObject.cobar P G F).obj n) :=
  ⟨(Limits.Pi.lift (fun d ↦ ↾fun _ ↦ (d.obj 0).as.elim) :
    PUnit.{w + 1} ⟶ (CosimplicialObject.cobar P G F).obj n) PUnit.unit⟩

/-- Over the empty category the totalization `C(G, ∅, F) = ∫_n {Δⁿ, Cⁿ}` is inhabited. -/
theorem totalCobar_empty_nonempty (Δ' : CosimplicialObject (Type w))
    (G : Discrete PEmpty.{w + 1} ⥤ Type w) (F : Discrete PEmpty.{w + 1} ⥤ Type w) :
    Nonempty (CosimplicialObject.totalCobar coyoneda Δ' G F) :=
  ⟨(end_.lift (fun j ↦ ↾fun _ ↦ (Limits.Pi.lift fun d ↦ ↾fun _ ↦ (d.obj 0).as.elim :
      Δ'.obj j ⟶ (CosimplicialObject.cobar coyoneda G F).obj j))
    (fun _ _ _ ↦ by ext; exact Limits.Pi.hom_ext _ _ fun d ↦ (d.obj 0).as.elim) :
    PUnit.{w + 1} ⟶ CosimplicialObject.totalCobar coyoneda Δ' G F) PUnit.unit⟩

/-- The legs `C(G, D, F) → {Δⁿ, Cⁿ}` form a wedge: for `θ : [m] → [n]` the two induced maps to
`{Δᵐ, Cⁿ}` agree (an end, not a bare product over `n`). -/
theorem totalCobar_wedge {D : Type w} [SmallCategory D] (Δ' : CosimplicialObject (Type w))
    (G F : D ⥤ Type w) {m n : SimplexCategory} (θ : m ⟶ n) :
    end_.π _ m ≫ (coyoneda.obj (op (Δ'.obj m))).map ((CosimplicialObject.cobar coyoneda G F).map θ)
      = (end_.π _ n ≫ (coyoneda.map (Δ'.map θ).op).app _ :
        CosimplicialObject.totalCobar coyoneda Δ' G F ⟶ _) :=
  end_.condition _ θ

/-- The unique `n`-simplex of the nerve of the point. -/
abbrev pointString (n : ℕ) : ComposableArrows (Discrete PUnit.{1}) n :=
  (Functor.const _).obj ⟨⟨⟩⟩

/-- Every `n`-simplex of the nerve of the point is `pointString n`. -/
theorem eq_pointString {n : ℕ} (d : ComposableArrows (Discrete PUnit.{1}) n) :
    d = pointString n :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- Over `D = ∗`, with `G = ∗` and `Δ^•` constant at a point, the totalization is the value of
`F`: `C(∗, ∗, F) ≅ F(∗)` (a wedge is determined by its `[0]`-component). -/
theorem totalCobar_point_iso (F : Discrete PUnit.{1} ⥤ Type) :
    Nonempty (CosimplicialObject.totalCobar coyoneda
      ((Functor.const SimplexCategory).obj PUnit)
      ((Functor.const (Discrete PUnit.{1})).obj PUnit) F ≅ F.obj ⟨⟨⟩⟩) := by
  let C : SimplexCategory ⥤ Type :=
    CosimplicialObject.cobar coyoneda ((Functor.const (Discrete PUnit.{1})).obj PUnit) F
  let c : ∀ n : SimplexCategory, F.obj ⟨⟨⟩⟩ ⟶ C.obj n := fun n ↦
    Pi.lift fun d ↦ ↾fun x ↦ (↾fun _ ↦ x : PUnit ⟶ F.obj (d.obj (Fin.last _)))
  let ev : (PUnit.{1} ⟶ F.obj ⟨⟨⟩⟩) ⟶ F.obj ⟨⟨⟩⟩ := ↾fun f ↦ f PUnit.unit
  let p₀ : C.obj ⦋0⦌ ⟶ F.obj ⟨⟨⟩⟩ := Pi.π _ (pointString 0) ≫ ev
  let ev₀ : (PUnit.{1} ⟶ C.obj ⦋0⦌) ⟶ C.obj ⦋0⦌ := ↾fun f ↦ f PUnit.unit
  have hc : ∀ {i j : SimplexCategory} (θ : i ⟶ j), c i ≫ C.map θ = c j := fun θ ↦
    Pi.hom_ext _ _ fun d ↦ by
      dsimp only [c, C, CosimplicialObject.cobar]
      rw [Category.assoc, Pi.lift_π, ← Category.assoc, Pi.lift_π, Pi.lift_π]
      obtain rfl := eq_pointString d
      ext x
      simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.prod_obj, Functor.op_obj,
        Functor.uncurry_obj_obj, Functor.flip_obj_obj, yoneda_obj_obj, Monotone.functor_obj,
        homOfLE_leOfHom, Functor.const_obj_map, op_id, Functor.comp_map, Functor.prod_map,
        Functor.op_map, unop_id, Discrete.functor_map_id, Functor.uncurry_obj_map,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Functor.flip_obj_map, Category.comp_id,
        TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk]
  have hk : p₀ ≫ c ⦋0⦌ = 𝟙 _ := by
    let f : ComposableArrows (Discrete PUnit.{1}) 0 → Type := fun d ↦
      PUnit.{1} ⟶ F.obj (d.obj 0)
    have : (Pi.π f (pointString 0) ≫ ev) ≫ Pi.lift (fun d ↦ ↾fun x ↦ ↾fun _ ↦ x : ∀ d,
        F.obj ⟨⟨⟩⟩ ⟶ f d) = 𝟙 _ := Pi.hom_ext _ _ fun d ↦ by
      obtain rfl := eq_pointString d
      rw [Category.assoc, Pi.lift_π, Category.id_comp]
      ext y u
      rfl
    exact this
  have hcp : c ⦋0⦌ ≫ p₀ = 𝟙 _ := by
    dsimp only [c, p₀]
    erw [Pi.lift_π_assoc]
    ext x
    rfl
  refine ⟨{ hom := end_.π _ ⦋0⦌ ≫ ev₀ ≫ p₀
            inv := end_.lift (fun j ↦ ↾fun x ↦ (↾fun _ ↦ c j x : PUnit.{1} ⟶ C.obj j))
              fun i j θ ↦ ?_
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change (_ : PUnit.{1} ⟶ C.obj j) = _
    ext u
    exact ConcreteCategory.congr_hom (hc θ) x
  · refine end_.hom_ext fun j ↦ ?_
    erw [Category.assoc, end_.lift_π, Category.id_comp]
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change (_ : PUnit.{1} ⟶ C.obj j) = _
    ext u
    have h := end_.condition (((Functor.const SimplexCategory).obj PUnit.{1}).op ⋙ coyoneda ⋙
      (Functor.whiskeringLeft SimplexCategory Type Type).obj (CosimplicialObject.cobar coyoneda
        ((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}) F)) (SimplexCategory.const ⦋0⦌ j 0)
    exact ((ConcreteCategory.congr_hom (hc (SimplexCategory.const ⦋0⦌ j 0)) _).symm.trans
      (congrArg (C.map (SimplexCategory.const ⦋0⦌ j 0)) (ConcreteCategory.congr_hom hk _))).trans
      (ConcreteCategory.congr_hom (ConcreteCategory.congr_hom h x) u)
  · erw [end_.lift_π_assoc]
    ext x
    exact ConcreteCategory.congr_hom hcp x

/-- For `V = M = Top`, `T = ×` and `Δ^•` the topological simplices, `B(G, D, F)` is the geometric
realization `|B_•(G, D, F)|`. -/
theorem twoSidedBarRealization_eq_geometricRealization (D : Type u) [SmallCategory D]
    (G : Dᵒᵖ ⥤ TopCat.{u}) (F : D ⥤ TopCat.{u}) :
    SimplicialObject.twoSidedBarRealization (curriedTensor TopCat.{u}).flip SimplexCategory.toTop
      G F = SimplicialObject.geometricRealization.obj
        (SimplicialObject.twoSidedBar (curriedTensor TopCat.{u}).flip G F) :=
  rfl

/-- Over the empty category `B(G, ∅, F)` is empty. -/
theorem twoSidedBarRealization_empty (Δ' : CosimplicialObject (Type w))
    (G : (Discrete PEmpty.{w + 1})ᵒᵖ ⥤ Type w) (F : Discrete PEmpty.{w + 1} ⥤ Type w) :
    IsEmpty (SimplicialObject.twoSidedBarRealization (curriedTensor (Type w)) Δ' G F) :=
  ⟨fun x ↦ ((coend.desc (fun j ↦ ↾fun y ↦
      ((twoSidedBar_empty _ G F (op j)).false (CartesianMonoidalCategory.snd (Δ'.obj j)
        ((SimplicialObject.twoSidedBar (curriedTensor (Type w)) G F).obj (op j)) y)).elim)
    (fun _ _ _ ↦ by ext y; exact Subsingleton.elim _ _) :
    SimplicialObject.twoSidedBarRealization (curriedTensor (Type w)) Δ' G F ⟶ PEmpty.{w + 1})
      x).elim⟩

/-- The realization `∫^n disc(X_n) × Δⁿ` of a simplicial set made levelwise discrete. -/
noncomputable abbrev discRealization (X : SSet.{0}) : TopCat.{0} :=
  SimplicialObject.geometricRealization.obj (X ⋙ TopCat.discrete)

/-- The bifunctor whose coend is `discRealization X`. -/
noncomputable abbrev discBifunctor (X : SSet.{0}) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{0} :=
  (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (X ⋙ TopCat.discrete)

/-- Maps out of `discRealization X` are simplicial maps `X ⟶ Sing Y`. -/
noncomputable def discRealizationHomEquiv (X : SSet.{0}) (Y : TopCat.{0}) :
    (discRealization X ⟶ Y) ≃ (X ⟶ TopCat.toSSet.obj Y) where
  toFun φ :=
    { app n := ↾fun x ↦ ULift.up (TopCat.ofHom ⟨fun s ↦ φ (coend.ι (discBifunctor X) n.unop
          ((x, s) : (X ⋙ TopCat.discrete).obj n ⊗ SimplexCategory.toTop.obj n.unop)),
        φ.hom.continuous.comp ((coend.ι (discBifunctor X) n.unop).hom.continuous.comp
          (Continuous.prodMk continuous_const continuous_id))⟩)
      naturality n m θ := by
        ext x
        apply ULift.ext
        refine ConcreteCategory.hom_ext (C := TopCat.{0}) _ _ fun s ↦ ?_
        exact congrArg φ
          (ConcreteCategory.congr_hom (coend.condition (discBifunctor X) θ.unop) (x, s)) }
  invFun α := coend.desc (F := discBifunctor X)
    (fun j ↦ TopCat.ofHom ⟨fun p ↦ (α.app (op j) p.1).down.hom p.2,
      have : DiscreteTopology ((X ⋙ TopCat.discrete).obj (op j)) := ⟨rfl⟩
      continuous_prod_of_discrete_left.2 fun x ↦ (α.app (op j) x).down.hom.continuous⟩)
    (fun i j g ↦ by
      ext ⟨x, s⟩
      exact congrArg (fun u ↦ u.down.hom s) (ConcreteCategory.congr_hom (α.naturality g.op) x))
  left_inv φ := coend.hom_ext fun j ↦ by
    refine (coend.ι_desc (F := discBifunctor X) _ _ j).trans ?_
    ext ⟨x, s⟩
    rfl
  right_inv α := by
    ext n x
    apply ULift.ext
    refine ConcreteCategory.hom_ext (C := TopCat.{0}) _ _ fun s ↦ ?_
    exact ConcreteCategory.congr_hom (coend.ι_desc (F := discBifunctor X) _ _ n.unop) (x, s)

/-- `discRealizationHomEquiv` is natural in the target space. -/
theorem discRealizationHomEquiv_naturality (X : SSet.{0}) (Y Y' : TopCat.{0}) (g : Y ⟶ Y')
    (h : discRealization X ⟶ Y) :
    discRealizationHomEquiv X Y' (h ≫ g) =
      discRealizationHomEquiv X Y h ≫ TopCat.toSSet.map g := by
  ext n x
  apply ULift.ext
  refine ConcreteCategory.hom_ext (C := TopCat.{0}) _ _ fun s ↦ ?_
  rfl

/-- Two objects corepresenting the same functor `Y ↦ (X ⟶ G Y)` are isomorphic. -/
def isoOfHomEquivs {C E : Type*} [Category C] [Category E] (G : C ⥤ E) (X : E) (L R : C)
    (e : ∀ Y, (L ⟶ Y) ≃ (X ⟶ G.obj Y)) (a : ∀ Y, (R ⟶ Y) ≃ (X ⟶ G.obj Y))
    (he : ∀ Y Y' (g : Y ⟶ Y') (h : L ⟶ Y), e Y' (h ≫ g) = e Y h ≫ G.map g)
    (ha : ∀ Y Y' (g : Y ⟶ Y') (h : R ⟶ Y), a Y' (h ≫ g) = a Y h ≫ G.map g) : L ≅ R where
  hom := (e R).symm (a R (𝟙 R))
  inv := (a L).symm (e L (𝟙 L))
  hom_inv_id := (e L).injective (by
    rw [he, Equiv.apply_symm_apply, ← ha, Category.id_comp, Equiv.apply_symm_apply])
  inv_hom_id := (a R).injective (by
    rw [ha, Equiv.apply_symm_apply, ← he, Category.id_comp, Equiv.apply_symm_apply])

/-- For a simplicial set `X`, the realization of the levelwise discrete simplicial space is
`|X|`: both corepresent `Y ↦ (X ⟶ Sing Y)`. -/
noncomputable def discRealizationIsoToTop (X : SSet.{0}) :
    discRealization X ≅ SSet.toTop.obj X :=
  isoOfHomEquivs TopCat.toSSet X _ _ (discRealizationHomEquiv X) (sSetTopAdj.homEquiv X)
    (discRealizationHomEquiv_naturality X)
    (fun _ _ g h ↦ sSetTopAdj.homEquiv_naturality_right h g)

/-- `B_•(∗, D, ∗)` in `Top` is the nerve of `D` with levelwise discrete topology. -/
noncomputable def twoSidedBarPointIsoNerveDiscrete (D : Type u) [SmallCategory D] :
    SimplicialObject.twoSidedBar (curriedTensor TopCat.{u}).flip
      ((Functor.const Dᵒᵖ).obj (TopCat.of PUnit)) ((Functor.const D).obj (TopCat.of PUnit)) ≅
      nerve D ⋙ TopCat.discrete :=
  NatIso.ofComponents (fun n ↦
    { hom := Limits.Sigma.desc fun d ↦
        @TopCat.ofHom _ _ _ ⊥ (@ContinuousMap.const _ _ _ ⊥ d)
      inv := @TopCat.ofHom _ _ ⊥ _ (@ContinuousMap.mk _ _ ⊥ _
        (fun d ↦ Limits.Sigma.ι (fun d : ComposableArrows D n.unop.len ↦
          (TopCat.of PUnit ⊗ TopCat.of PUnit : TopCat.{u})) d (PUnit.unit, PUnit.unit))
        continuous_bot)
      hom_inv_id := Limits.Sigma.hom_ext _ _ fun d ↦ by
        erw [Limits.Sigma.ι_desc_assoc, Category.comp_id]
        ext p
        exact congrArg _ (Subsingleton.elim (α := PUnit × PUnit) _ _)
      inv_hom_id := by
        ext d
        exact ConcreteCategory.congr_hom (Limits.Sigma.ι_desc (C := TopCat.{u})
          (f := fun _ : ComposableArrows D n.unop.len ↦ TopCat.of PUnit ⊗ TopCat.of PUnit)
          (fun d ↦ @TopCat.ofHom _ _ _ ⊥ (@ContinuousMap.const _ _ _ ⊥ d)) d) _ })
    fun θ ↦ Limits.Sigma.hom_ext _ _ fun d ↦ by
      dsimp [SimplicialObject.twoSidedBar]
      simp only [Limits.Sigma.ι_desc_assoc, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
      erw [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
      rfl

/-- `B(∗, D, ∗) ≅ |ND|` in `Top` (V = M = Top, `T = ×`, `Δ^•` the topological simplices). -/
theorem twoSidedBarRealization_point_iso_toTop_nerve (D : Type) [SmallCategory D] :
    Nonempty (SimplicialObject.twoSidedBarRealization (curriedTensor TopCat.{0}).flip
      SimplexCategory.toTop ((Functor.const Dᵒᵖ).obj (TopCat.of PUnit))
      ((Functor.const D).obj (TopCat.of PUnit)) ≅ SSet.toTop.obj (nerve D)) :=
  ⟨SimplicialObject.geometricRealization.mapIso (twoSidedBarPointIsoNerveDiscrete D) ≪≫
    discRealizationIsoToTop (nerve D)⟩

/-- The last vertex map sends the vertex `δ⁰ : [1] → [2]` of `N(Δ↓[2])` to the vertex `2` of
`Δ[2]`, the image of the last vertex `1` (the first vertex would give `1`). -/
theorem lastVertexMap_vertex :
    SSet.stdSimplex.objEquiv ((SSet.lastVertexMap.app (op (op ⦋2⦌))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op (Under.mk (SimplexCategory.δ (0 : Fin 3)).op)))) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 := by
  ext i; fin_cases i; rfl

/-- The tensor `T(K, Y) = K₀ × Y` of `Set` over `sSet`. -/
abbrev vertexTensor : SSet.{0} ⥤ Type ⥤ Type :=
  (evaluation _ _).obj (op ⦋0⦌) ⋙ curriedTensor Type

/-- A coend in `Set` all of whose diagonal terms are empty is empty. -/
theorem isEmpty_coend {J : Type} [SmallCategory J] (F : Jᵒᵖ ⥤ J ⥤ Type) [HasCoend F]
    (h : ∀ j, IsEmpty ((F.obj (op j)).obj j)) : IsEmpty (coend F) :=
  ⟨fun x ↦ ((coend.desc (fun j ↦ ↾fun y ↦ (h j).elim y)
    (fun _ _ _ ↦ by ext y; exact Subsingleton.elim _ _) : coend F ⟶ PEmpty) x).elim⟩

/-- The last vertex map sends the 1-simplex `([0] →{0} [1]) → ([1] →id [1])` of `N(Δ↓[1])` to the
identity simplex `(0, 1)` of `Δ[1]` (the last vertex of each object, not a constant). -/
theorem lastVertexMap_edge :
    SSet.stdSimplex.objEquiv ((SSet.lastVertexMap.app (op (op ⦋1⦌))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Under.homMk (SimplexCategory.δ (1 : Fin 2)).op :
        Under.mk (𝟙 (op ⦋1⦌)) ⟶ Under.mk (SimplexCategory.δ (1 : Fin 2)).op).op)) = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

/-- The face `d₀ : E₂(G) → E₁(G)` deletes the 0th coordinate. -/
theorem groupE_δ_zero (G : Type u) [Group G] [TopologicalSpace G] (g : Fin 3 → G) :
    (TopCat.groupE G).δ (n := 1) 0 g = fun i ↦ g i.succ := by
  funext i
  show g (Fin.succAbove 0 i) = g i.succ
  rw [Fin.succAbove_zero]

/-- `B₀(G) = G / G` is a single point. -/
theorem groupB_zero_subsingleton (G : Type u) [Group G] [TopologicalSpace G] :
    Subsingleton ((TopCat.groupB G).obj (op ⦋0⦌)) :=
  ⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ Quotient.sound'
    ⟨MulOpposite.op ((b 0)⁻¹ * a 0), funext fun i ↦ by
      fin_cases i
      simp only [Nat.reduceAdd, Fin.isValue, MulOpposite.op_mul, MulOpposite.op_inv, Fin.zero_eta,
        Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul, MulOpposite.unop_inv,
        MulOpposite.unop_op, mul_inv_cancel_left]⟩⟩

/-- For a nontrivial group `B₁(G) = G²/G` has at least two points (it is `G`, not a point). -/
theorem groupB_one_not_subsingleton (G : Type u) [Group G] [TopologicalSpace G] (a : G)
    (ha : a ≠ 1) : ¬ Subsingleton ((TopCat.groupB G).obj (op ⦋1⦌)) := fun h ↦ by
  obtain ⟨g, hg⟩ := Quotient.exact' (h.elim
    (Quotient.mk (MulAction.orbitRel Gᵐᵒᵖ (Fin 2 → G)) ![1, a])
    (Quotient.mk (MulAction.orbitRel Gᵐᵒᵖ (Fin 2 → G)) ![1, 1]))
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, MulOpposite.smul_eq_mul_unop,
    one_mul, MulOpposite.unop_eq_one_iff, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact ha (by rw [← h1, h0]; rfl)

/-- An object of `Top` isomorphic to the point is a subsingleton. -/
theorem subsingleton_of_iso_punit {X : TopCat.{u}} (e : X ≅ TopCat.of PUnit.{u + 1}) :
    Subsingleton X :=
  ⟨fun _ _ ↦ (TopCat.homeoOfIso e).injective (Subsingleton.elim _ _)⟩

/-- For the trivial group, `E_•G` is the constant point. -/
noncomputable def groupE_punit_iso :
    TopCat.groupE PUnit.{u + 1} ≅ (SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit) :=
  NatIso.ofComponents (fun _ ↦
    { hom := TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
      inv := TopCat.ofHom ⟨fun _ _ ↦ PUnit.unit, continuous_const⟩ }) fun _ ↦ rfl

/-- For the trivial group, `B_•G` is the constant point. -/
noncomputable def groupB_punit_iso :
    TopCat.groupB PUnit.{u + 1} ≅ (SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit) :=
  NatIso.ofComponents (fun _ ↦
    { hom := TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
      inv := TopCat.ofHom ⟨fun _ ↦ Quotient.mk _ fun _ ↦ PUnit.unit, continuous_const⟩
      hom_inv_id := TopCat.ext fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl }) fun _ ↦ rfl

/-- For the trivial group, `BG` and `EG` are isomorphic to the point. -/
theorem classifyingSpace_universalSpace_punit :
    Nonempty (TopCat.classifyingSpace PUnit.{u + 1} ≅ TopCat.of PUnit.{u + 1}) ∧
      Nonempty (TopCat.universalSpace PUnit.{u + 1} ≅ TopCat.of PUnit.{u + 1}) :=
  ⟨⟨SimplicialObject.geometricRealization.mapIso groupB_punit_iso ≪≫
      SimplicialObject.Sanity.geometricRealization_const_punit.some⟩,
    ⟨SimplicialObject.geometricRealization.mapIso groupE_punit_iso ≪≫
      SimplicialObject.Sanity.geometricRealization_const_punit.some⟩⟩

section DiscreteGroup

variable (G : Type u) [Group G]

/-- The composable string in `SingleObj G` with `i ≤ j` sent to `g j * (g i)⁻¹`. -/
def homogeneousString {n : ℕ} (g : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := (g j * (g i)⁻¹ : G)
  map_id i := by
    change g i * (g i)⁻¹ = (1 : G)
    exact mul_inv_cancel _
  map_comp {i j k} _ _ := by
    rw [SingleObj.comp_as_mul]
    change g k * (g i)⁻¹ = g k * (g j)⁻¹ * (g j * (g i)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

/-- Two composable strings in `SingleObj G` with equal maps are equal. -/
theorem composableArrows_ext {n : ℕ} (d e : ComposableArrows (SingleObj G) n)
    (h : ∀ i j (f : i ⟶ j), d.map f = e.map f) : d = e :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h i j f

/-- `homogeneousString` is invariant under the right diagonal action. -/
theorem homogeneousString_smul {n : ℕ} (a : Gᵐᵒᵖ) (g : Fin (n + 1) → G) :
    homogeneousString G (a • g) = homogeneousString G g :=
  composableArrows_ext G _ _ fun i j _ ↦ by
    change (g j * a.unop) * (g i * a.unop)⁻¹ = g j * (g i)⁻¹
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Levelwise bijection between May's `B_n G` and the nerve of `SingleObj G`. -/
def groupBEquiv (n : ℕ) :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (n + 1) → G) ≃ ComposableArrows (SingleObj G) n where
  toFun := Quotient.lift (s := MulAction.orbitRel Gᵐᵒᵖ _) (homogeneousString G)
    fun _ _ h ↦ by
      obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact homogeneousString_smul G a _
  invFun d := Quotient.mk (MulAction.orbitRel Gᵐᵒᵖ _)
    fun i ↦ (d.map (homOfLE (Fin.zero_le i)) : G)
  left_inv x := Quotient.inductionOn x fun g ↦
    Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨MulOpposite.op (g 0)⁻¹, rfl⟩))
  right_inv d := composableArrows_ext G _ _ fun i j f ↦ by
    change (d.map (homOfLE (Fin.zero_le j)) : G) * (d.map (homOfLE (Fin.zero_le i)) : G)⁻¹ =
      d.map f
    have : (homOfLE (Fin.zero_le j) : (0 : Fin (n + 1)) ⟶ j) = homOfLE (Fin.zero_le i) ≫ f :=
      Subsingleton.elim _ _
    rw [this, d.map_comp, SingleObj.comp_as_mul]
    exact mul_inv_cancel_right (d.map f : G) _

/-- May's `B_•G` is the nerve of `SingleObj G`, made levelwise discrete. -/
noncomputable def groupBIsoNerveDiscrete [TopologicalSpace G] [DiscreteTopology G] :
    TopCat.groupB G ≅ nerve (SingleObj G) ⋙ TopCat.discrete :=
  NatIso.ofComponents (fun n ↦
    { hom := @TopCat.ofHom ((TopCat.groupB G).obj n) ((nerve (SingleObj G)).obj n) _ ⊥
        (@ContinuousMap.mk _ _ _ ⊥ (groupBEquiv G n.unop.len) (by
          let : TopologicalSpace ((nerve (SingleObj G)).obj n) := ⊥
          exact continuous_of_discreteTopology.quotient_lift _))
      inv := @TopCat.ofHom ((nerve (SingleObj G)).obj n) ((TopCat.groupB G).obj n) ⊥ _
        (@ContinuousMap.mk _ _ ⊥ _ (groupBEquiv G n.unop.len).symm continuous_bot)
      hom_inv_id := by
        ext x
        exact (groupBEquiv G n.unop.len).symm_apply_apply x
      inv_hom_id := by
        ext x
        exact (groupBEquiv G n.unop.len).apply_symm_apply x })
    fun θ ↦ by
      ext x
      induction x using Quotient.inductionOn' with
      | h g => exact composableArrows_ext G _ _ fun _ _ _ ↦ rfl

end DiscreteGroup

/-- For a discrete group, May's `B_•G` is the bar construction `B_•(∗, G, ∗)` of `G` as a
one-object category. -/
theorem groupB_iso_twoSidedBar (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    Nonempty (TopCat.groupB G ≅ SimplicialObject.twoSidedBar (curriedTensor TopCat.{0}).flip
      ((Functor.const (SingleObj G)ᵒᵖ).obj (TopCat.of PUnit))
      ((Functor.const (SingleObj G)).obj (TopCat.of PUnit))) :=
  ⟨groupBIsoNerveDiscrete G ≪≫ (twoSidedBarPointIsoNerveDiscrete (SingleObj G)).symm⟩

section DiscreteGroupE

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The right regular representation of a discrete group, as `(SingleObj G)ᵒᵖ ⥤ Top`. -/
def rightRegular : (SingleObj G)ᵒᵖ ⥤ TopCat.{0} where
  obj _ := TopCat.of G
  map f := TopCat.ofHom ⟨fun x ↦ x * (f.unop : G), continuous_of_discreteTopology⟩
  map_id _ := by ext x; exact mul_one x
  map_comp f g := by
    ext x
    change x * ((g.unop ≫ f.unop : SingleObj.star G ⟶ _) : G) = x * (f.unop : G) * (g.unop : G)
    rw [SingleObj.comp_as_mul, mul_assoc]

/-- The composable string in `SingleObj G` with `i ≤ j` sent to `(g j)⁻¹ * g i`. -/
def inhomogeneousString {n : ℕ} (g : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := ((g j)⁻¹ * g i : G)
  map_id i := by
    change (g i)⁻¹ * g i = (1 : G)
    exact inv_mul_cancel _
  map_comp {i j k} _ _ := by
    rw [SingleObj.comp_as_mul]
    change (g k)⁻¹ * g i = (g k)⁻¹ * g j * ((g j)⁻¹ * g i)
    rw [mul_assoc, mul_inv_cancel_left]

/-- The summands of `B_n(G_r, G, ∗)`. -/
abbrev groupESummand (n : ℕ) (d : ComposableArrows (SingleObj G) n) : TopCat.{0} :=
  ((rightRegular G).prod ((Functor.const (SingleObj G)).obj (TopCat.of PUnit)) ⋙
    Functor.uncurry.obj (curriedTensor TopCat.{0}).flip).obj (op (d.obj (Fin.last _)), d.obj 0)

/-- The component `(a, x) ↦ (i ↦ x * a(i → n))` of the inverse. -/
def groupEInvComponent (n : ℕ) (d : ComposableArrows (SingleObj G) n) :
    groupESummand G n d ⟶ TopCat.of (Fin (n + 1) → G) :=
  TopCat.ofHom ⟨fun (p : PUnit × G) i ↦
      @HMul.hMul G G G _ p.2 (d.map (homOfLE (Fin.le_last i))),
    continuous_of_discreteTopology (α := PUnit × G)⟩

/-- May's `E_•G` is the bar construction `B_•(G_r, G, ∗)`, levelwise: `g ↦ (a, g n)` with
`a(i → j) = (g j)⁻¹ * g i`, inverse `(a, x) ↦ (i ↦ x * a(i → n))`. -/
noncomputable def groupEIsoTwoSidedBarApp (n : SimplexCategoryᵒᵖ) :
    (TopCat.groupE G).obj n ≅ (SimplicialObject.twoSidedBar (curriedTensor TopCat.{0}).flip
      (rightRegular G) ((Functor.const (SingleObj G)).obj (TopCat.of PUnit))).obj n where
  hom := TopCat.ofHom ⟨fun g ↦ Limits.Sigma.ι (groupESummand G n.unop.len)
      (inhomogeneousString G g) (PUnit.unit, g (Fin.last _)), continuous_of_discreteTopology⟩
  inv := Limits.Sigma.desc (groupEInvComponent G n.unop.len)
  hom_inv_id := by
    ext g
    have h := ConcreteCategory.congr_hom (Limits.Sigma.ι_desc (groupEInvComponent G n.unop.len)
      (inhomogeneousString G g)) (PUnit.unit, g (Fin.last _))
    refine h.trans (funext fun i ↦ ?_)
    change g (Fin.last _) * ((g (Fin.last _))⁻¹ * g i) = g i
    exact mul_inv_cancel_left _ _
  inv_hom_id := Limits.Sigma.hom_ext _ _ fun d ↦ by
    erw [Limits.Sigma.ι_desc_assoc, Category.comp_id]
    ext ⟨u, x⟩
    revert x
    intro (x : G)
    have hd : inhomogeneousString G (fun i ↦ @HMul.hMul G G G _ x
        (d.map (homOfLE (Fin.le_last i)))) = d :=
      composableArrows_ext G _ _ fun i j f ↦ by
        have : (homOfLE (Fin.le_last i) : i ⟶ Fin.last _) = f ≫ homOfLE (Fin.le_last j) :=
          Subsingleton.elim _ _
        change (x * (d.map (homOfLE (Fin.le_last j)) : G))⁻¹ *
          (x * (d.map (homOfLE (Fin.le_last i)) : G)) = d.map f
        rw [this, d.map_comp, SingleObj.comp_as_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
          inv_mul_cancel_left]
    have hx : @HMul.hMul G G G _ x (d.map (homOfLE (Fin.le_last (Fin.last _)))) = x := by
      rw [show (homOfLE (Fin.le_last (Fin.last _)) : Fin.last n.unop.len ⟶ _) = 𝟙 _ from
        Subsingleton.elim _ _, d.map_id]
      exact mul_one x
    have key : ∀ e, e = d → ∀ y : G, y = x →
        Limits.Sigma.ι (groupESummand G n.unop.len) e (PUnit.unit, y) =
          Limits.Sigma.ι (groupESummand G n.unop.len) d (u, x) := by
      rintro e rfl y rfl
      rfl
    exact key _ hd _ hx

/-- May's `E_•G` is the bar construction `B_•(G_r, G, ∗)` of `G` acting on itself on the right
(`G` discrete); naturality is `g n * a(θ m → n) = g (θ m)`. -/
noncomputable def groupEIsoTwoSidedBar :
    TopCat.groupE G ≅ SimplicialObject.twoSidedBar (curriedTensor TopCat.{0}).flip
      (rightRegular G) ((Functor.const (SingleObj G)).obj (TopCat.of PUnit)) :=
  NatIso.ofComponents (groupEIsoTwoSidedBarApp G) fun {n m} θ ↦ by
    ext g
    have h : Limits.Sigma.ι (groupESummand G n.unop.len) (inhomogeneousString G g) ≫
        (SimplicialObject.twoSidedBar (curriedTensor TopCat.{0}).flip (rightRegular G)
          ((Functor.const (SingleObj G)).obj (TopCat.of PUnit))).map θ =
        ((rightRegular G).prod ((Functor.const (SingleObj G)).obj (TopCat.of PUnit)) ⋙
          Functor.uncurry.obj (curriedTensor TopCat.{0}).flip).map
          (((inhomogeneousString G g).map (homOfLE (Fin.le_last _))).op,
            (inhomogeneousString G g).map (homOfLE (Fin.zero_le _))) ≫
          Limits.Sigma.ι (groupESummand G m.unop.len)
            (θ.unop.toOrderHom.monotone.functor ⋙ inhomogeneousString G g) :=
      Limits.Sigma.ι_desc _ _
    refine Eq.trans ?_ (ConcreteCategory.congr_hom h (PUnit.unit, g (Fin.last _))).symm
    change _ = Limits.Sigma.ι (groupESummand G m.unop.len)
      (θ.unop.toOrderHom.monotone.functor ⋙ inhomogeneousString G g)
      (PUnit.unit, @HMul.hMul G G G _ (g (Fin.last _))
        ((inhomogeneousString G g).map (homOfLE (Fin.le_last _))))
    have key : ∀ e, e = θ.unop.toOrderHom.monotone.functor ⋙ inhomogeneousString G g →
        ∀ y : G, y = g (θ.unop.toOrderHom (Fin.last _)) →
        Limits.Sigma.ι (groupESummand G m.unop.len) e (PUnit.unit, y) =
          Limits.Sigma.ι (groupESummand G m.unop.len)
            (θ.unop.toOrderHom.monotone.functor ⋙ inhomogeneousString G g)
            (PUnit.unit, g (θ.unop.toOrderHom (Fin.last _))) := by
      rintro e rfl y rfl
      rfl
    refine (key _ (composableArrows_ext G _ _ fun _ _ _ ↦ rfl) _ rfl).trans ?_
    congr 2
    exact (mul_inv_cancel_left (g (Fin.last _)) (g (θ.unop.toOrderHom (Fin.last _)))).symm

end DiscreteGroupE

/-- For a discrete group, May's `E_•G` is the bar construction `B_•(G_r, G, ∗)` of the right
regular representation `G_r` of `G` as a one-object category (Riehl, Example 4.5.5). -/
theorem groupE_iso_twoSidedBar (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    Nonempty (TopCat.groupE G ≅ SimplicialObject.twoSidedBar (curriedTensor TopCat.{0}).flip
      (rightRegular G) ((Functor.const (SingleObj G)).obj (TopCat.of PUnit))) :=
  ⟨groupEIsoTwoSidedBar G⟩

/-- `C⁰(∅, ∗, ∅)` over the point (cotensor = function sets, `G = F = ∅`) is inhabited by the empty
function: a level is a product of cotensors `P(G d₀, F dₙ)`, not of the values `F dₙ` (whose
product over the one `0`-simplex is `∅`).
Catalogue: ht-def-cobar-construction-cosimplicial. -/
theorem cobar_pempty_zero_nonempty :
    Nonempty ((CosimplicialObject.cobar coyoneda
      ((Functor.const (Discrete PUnit.{1})).obj PEmpty.{1})
      ((Functor.const (Discrete PUnit.{1})).obj PEmpty.{1})).obj ⦋0⦌) :=
  ⟨(Limits.Pi.lift (fun _ ↦ ↾fun _ ↦ ↾fun x ↦ x) : PUnit.{1} ⟶
    (CosimplicialObject.cobar coyoneda ((Functor.const (Discrete PUnit.{1})).obj PEmpty.{1})
      ((Functor.const (Discrete PUnit.{1})).obj PEmpty.{1})).obj ⦋0⦌) PUnit.unit⟩

/-- Against `Δ^•` constant at `∅`, the cobar construction `C(∗, ∗, Bool) = ∫_n {∅, Cⁿ}` is a
single point: it is the end against `Δ^•`, not the level `C⁰ ≅ Bool` (two points) of the
cosimplicial cobar construction.
Catalogue: ht-def-cobar-construction. -/
theorem totalCobar_const_pempty_subsingleton :
    Subsingleton (CosimplicialObject.totalCobar coyoneda
      ((Functor.const SimplexCategory).obj PEmpty.{1})
      ((Functor.const (Discrete PUnit.{1})).obj PUnit.{1})
      ((Functor.const (Discrete PUnit.{1})).obj Bool)) :=
  ⟨fun x y ↦ ConcreteCategory.congr_hom (end_.hom_ext (f := (↾fun _ ↦ x : PUnit.{1} ⟶ _))
    (g := ↾fun _ ↦ y) fun _ ↦ by
      refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
      show (_ : PEmpty.{1} ⟶ _) = _
      exact ConcreteCategory.hom_ext _ _ fun z ↦ PEmpty.elim z) PUnit.unit⟩

/-- `B₀(ℤˣ) = ℤˣ/ℤˣ` is a single point: `B_•G` is the orbit space of `E_•G` under the right
diagonal action, not `E_•G` itself (whose `E₀ = ℤˣ` has two points).
Catalogue: ht-def-classifying-space-bg-and-universal-bundle-eg-of-a-topologica. -/
theorem groupB_zero_units_int_subsingleton : Subsingleton ((TopCat.groupB ℤˣ).obj (op ⦋0⦌)) :=
  ⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ Quotient.sound'
    ⟨MulOpposite.op ((b 0)⁻¹ * a 0), funext fun i ↦ by
      fin_cases i
      simp only [Nat.reduceAdd, Fin.isValue, MulOpposite.op_mul, MulOpposite.op_inv, Fin.zero_eta,
        Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul, MulOpposite.unop_inv,
        MulOpposite.unop_op, mul_inv_cancel_left]⟩⟩

/-- Against `Δ^•` constant at a point, the cobar construction `C(∗, ∗, Bool) = ∫_n {∗, Cⁿ}` has
exactly two points, `C ≅ Bool`: the wedge condition ties every level to `[0]`. The bare product
`∏_n {Δⁿ, Cⁿ}` without that condition is `∏_n Bool`, an infinite type.
Catalogue: ht-def-cobar-construction. -/
theorem totalCobar_const_punit_natCard :
    Nat.card (CosimplicialObject.totalCobar coyoneda
      ((Functor.const SimplexCategory).obj PUnit.{1})
      ((Functor.const (Discrete PUnit.{1})).obj PUnit.{1})
      ((Functor.const (Discrete PUnit.{1})).obj Bool)) = 2 :=
  (Nat.card_congr (totalCobar_point_iso ((Functor.const _).obj Bool)).some.toEquiv).trans
    (by simp)

/-- Over the arrow category `0 ≤ 1` (`Fin 2`), with `G` constant at `Δ[0]`, `F` constant at a point
and the vertex tensor `T(K, m) = K₀ × m`, `B(∗, Fin 2, ∗)` has two distinct points, told apart by
the object at the vertex of the simplex of `N(Fin 2)` that they come from. Against the weight
constant at `Δ[0]` the coend is the colimit of `B_•`, with one point for each component of the
nerve: a single point here.
Catalogue: ht-def-two-sided-bar-construction. -/
theorem barConstruction_fin_two_vertices :
    ∃ x y : SimplicialObject.barConstruction
      ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)
      ((Functor.const (Fin 2)ᵒᵖ).obj Δ[0]) ((Functor.const (Fin 2)).obj PUnit.{1}), x ≠ y := by
  let T : SSet.{0} ⥤ Type ⥤ Type :=
    (evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type
  let B := SimplicialObject.twoSidedBar T ((Functor.const (Fin 2)ᵒᵖ).obj Δ[0])
    ((Functor.const (Fin 2)).obj PUnit.{1})
  let H := B ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory SSet.{0} Type).obj SSet.stdSimplex
  let φ (n : SimplexCategory) (v : ⦋0⦌ ⟶ n) : B.obj (op n) ⟶ Fin 2 :=
    Sigma.desc fun d ↦ ↾fun _ ↦ d.obj (v.toOrderHom 0)
  have hφ {i j : SimplexCategory} (θ : i ⟶ j) (v : ⦋0⦌ ⟶ i) :
      B.map θ.op ≫ φ i v = φ j (v ≫ θ) := Sigma.hom_ext _ _ fun d ↦ by
    dsimp only [B, φ, SimplicialObject.twoSidedBar]
    erw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
    rfl
  let δ : coend H ⟶ Fin 2 := coend.desc (fun n ↦ ↾fun p ↦ φ n p.1.down p.2) fun i j θ ↦ by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact (ConcreteCategory.congr_hom (hφ θ p.1.down) p.2)
  let pt : (SSet.stdSimplex.obj ⦋0⦌).obj (op ⦋0⦌) := ⟨𝟙 ⦋0⦌⟩
  let x (a : Fin 2) : coend H := coend.ι H ⦋0⦌ (pt, Sigma.ι (fun d : ComposableArrows (Fin 2) 0 ↦
    (((Functor.const (Fin 2)ᵒᵖ).obj Δ[0]).prod ((Functor.const (Fin 2)).obj PUnit.{1}) ⋙
      Functor.uncurry.obj T).obj (op (d.obj (Fin.last _)), d.obj 0))
    (ComposableArrows.mk₀ a) (pt, PUnit.unit))
  have hx (a : Fin 2) : δ (x a) = a := by
    dsimp only [x, δ]
    rw [← ConcreteCategory.comp_apply, coend.ι_desc]
    change (Sigma.ι _ (ComposableArrows.mk₀ a) ≫ φ ⦋0⦌ (𝟙 ⦋0⦌)) (pt, PUnit.unit) = a
    erw [Sigma.ι_desc]
    rfl
  exact ⟨x 0, x 1, fun h ↦ absurd ((hx 0).symm.trans ((congrArg δ h).trans (hx 1))) (by decide)⟩

/-- Over the one-object category of `Equiv.Perm Bool`, acting on `F(∗) = Bool` by permutations,
with `G` constant at a point, `P = Hom` and the vertex cotensor `Q(K, m) = (K₀ ⟶ m)`, `C(∗, D, F)`
is inhabited: a point `c` of `C⁰` gives the family `v ↦ C(v)(c)` over the vertices `v` of `Δⁿ`.
Against the weight constant at `Δ[0]` the end is the limit of `C^•`, whose points are fixed by the
swap of `Bool`: there are none.
Catalogue: ht-def-cobar-construction. -/
theorem cobarConstruction_perm_bool_nonempty :
    Nonempty (CosimplicialObject.cobarConstruction coyoneda
      (((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌)).op ⋙ coyoneda)
      ((Functor.const (SingleObj (Equiv.Perm Bool))).obj PUnit.{1})
      (SingleObj.functor { toFun σ := ↾σ, map_one' := rfl, map_mul' _ _ := rfl :
        Equiv.Perm Bool →* End Bool })) := by
  let C := CosimplicialObject.cobar coyoneda
    ((Functor.const (SingleObj (Equiv.Perm Bool))).obj PUnit.{1})
    (SingleObj.functor
      { toFun σ := ↾σ, map_one' := rfl, map_mul' _ _ := rfl : Equiv.Perm Bool →* End Bool })
  let c₀ : C.obj ⦋0⦌ :=
    (Pi.lift fun _ ↦ ↾fun _ ↦ ↾fun _ ↦ true : PUnit.{1} ⟶ C.obj ⦋0⦌) PUnit.unit
  exact ⟨(end_.lift (fun j ↦ ↾fun _ ↦ ↾fun v ↦ C.map (ULift.down v) c₀) (fun i j θ ↦ by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change (_ : (SSet.stdSimplex.obj i).obj (op ⦋0⦌) ⟶ C.obj j) = _
    ext v
    exact (ConcreteCategory.congr_hom (C.map_comp v.down θ) c₀).symm) :
      PUnit.{1} ⟶ _) PUnit.unit⟩

section UniversalSpaceProj

/-- For the trivial group the quotient map `E_•G ⟶ B_•G` is the composite of the two
isomorphisms with the constant point. -/
theorem groupEProj_punit :
    TopCat.groupEProj PUnit.{u + 1} = groupE_punit_iso.hom ≫ groupB_punit_iso.inv := by
  ext n x
  exact congrArg (Quotient.mk _) (funext fun _ ↦ rfl)

/-- For the trivial group the projection `p : EG ⟶ BG` is an isomorphism: both spaces are the
point. -/
theorem isIso_universalSpaceProj_punit : IsIso (TopCat.universalSpaceProj PUnit.{u + 1}) := by
  have h : TopCat.universalSpaceProj PUnit.{u + 1} =
      (SimplicialObject.geometricRealization.mapIso
        (groupE_punit_iso ≪≫ groupB_punit_iso.symm)).hom := by
    rw [TopCat.universalSpaceProj, groupEProj_punit]
    rfl
  rw [h]
  exact Iso.isIso_hom _

/-- The fibres of `p₁ : E₁(G) ⟶ B₁(G)`: two pairs `(g₀, g₁)`, `(h₀, h₁)` have the same image
exactly when `g₀ g₁⁻¹ = h₀ h₁⁻¹`, so that `B₁(G)` is `G` and `p₁` is `(g₀, g₁) ↦ g₀ g₁⁻¹`. In
particular `p₁` is not constant for a nontrivial group. -/
theorem groupEProj_app_one_eq_iff (G : Type u) [Group G] [TopologicalSpace G]
    (g h : Fin 2 → G) :
    (TopCat.groupEProj G).app (op ⦋1⦌) g = (TopCat.groupEProj G).app (op ⦋1⦌) h ↔
      g 0 * (g 1)⁻¹ = h 0 * (h 1)⁻¹ := by
  refine (Quotient.eq'' (s₁ := MulAction.orbitRel Gᵐᵒᵖ (Fin 2 → G))).trans ⟨?_, fun e ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    simp [mul_assoc]
  · refine ⟨MulOpposite.op ((h 1)⁻¹ * g 1), funext fun i ↦ ?_⟩
    fin_cases i
    · change h 0 * ((h 1)⁻¹ * g 1) = g 0
      rw [← mul_assoc, ← e, inv_mul_cancel_right]
    · change h 1 * ((h 1)⁻¹ * g 1) = g 1
      rw [mul_inv_cancel_left]

/-- Right translation by `a` on `E_•(G)`, levelwise `(g₀, …, gₙ) ↦ (g₀ a, …, gₙ a)`: the right
action of `G` on the simplicial space `E_•(G)`. -/
def groupEAct (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] (a : G) :
    TopCat.groupE G ⟶ TopCat.groupE G where
  app _ := TopCat.ofHom ⟨fun g i ↦ g i * a,
    continuous_pi fun i ↦ (continuous_apply i).mul continuous_const⟩

/-- The quotient map `E_•(G) ⟶ B_•(G)` is invariant under the right action of `G`. -/
theorem groupEAct_groupEProj (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (a : G) : groupEAct G a ≫ TopCat.groupEProj G = TopCat.groupEProj G := by
  ext n g
  exact Quotient.sound' ⟨MulOpposite.op a, rfl⟩

/-- The projection `p : EG ⟶ BG` is invariant under the right action of `G` on `EG`, the
realization of the right translations of `E_•(G)`: it is constant on the orbits. -/
theorem map_groupEAct_universalSpaceProj (G : Type u) [Group G] [TopologicalSpace G]
    [ContinuousMul G] (a : G) :
    SimplicialObject.geometricRealization.map (groupEAct G a) ≫ TopCat.universalSpaceProj G =
      TopCat.universalSpaceProj G :=
  (SimplicialObject.geometricRealization.map_comp _ _).symm.trans
    (congrArg SimplicialObject.geometricRealization.map (groupEAct_groupEProj G a))

end UniversalSpaceProj

section OrbitSpace

open SimplexCategory CategoryTheory.SimplicialObject CategoryTheory.SimplicialObject.Sanity

/-- The projection `p : EG ⟶ BG` is surjective: a class `|x, v|` of `BG` is the image of
`|e, v|` for any tuple `e` in the orbit `x`. -/
theorem universalSpaceProj_surjective (G : Type u) [Group G] [TopologicalSpace G] :
    Function.Surjective (TopCat.universalSpaceProj G) := by
  intro b
  obtain ⟨q, x, v, rfl⟩ := exists_geometricRealization_ι_eq (TopCat.groupB G) b
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective x
  exact ⟨coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) q (e, v),
    geometricRealization_map_ι_apply (TopCat.groupEProj G) q (e, v)⟩

/-- The realization of the right translation by `a` sends the class `|e, v|` of `EG` to
`|e a, v|`. -/
theorem map_groupEAct_ι_apply (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (a : G) (q : SimplexCategory) (e : (TopCat.groupE G).obj (op q)) (v : toTop.{u}.obj q) :
    geometricRealization.map (groupEAct G a)
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) q (e, v)) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) q
        ((groupEAct G a).app (op q) e, v) :=
  geometricRealization_map_ι_apply (groupEAct G a) q (e, v)

/-- The fibres of the projection `p : EG ⟶ BG` are the orbits of the right action of `G` on
`EG`: two points of `EG` have the same image in `BG` exactly when one is a translate of the
other. For the proof, the identifications `|θ^* x, v| = |x, θ_* v|` of `BG` lift to `EG` up to
translations. -/
theorem universalSpaceProj_eq_iff (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (x y : TopCat.universalSpace G) :
    TopCat.universalSpaceProj G x = TopCat.universalSpaceProj G y ↔
      ∃ a : G, geometricRealization.map (groupEAct G a) x = y := by
  -- if two classes of `BG` agree, any two lifts of them to `EG` are translates of each other
  have key : ∀ a b : Σ q : SimplexCategory, (TopCat.groupB G).obj (op q) × toTop.{u}.obj q,
      Relation.EqvGen (fun a b : Σ q : SimplexCategory,
          (TopCat.groupB G).obj (op q) × toTop.{u}.obj q =>
        ∃ (θ : a.1 ⟶ b.1) (x : (TopCat.groupB G).obj (op b.1)) (v : toTop.{u}.obj a.1),
          a.2 = ((TopCat.groupB G).map θ.op x, v) ∧ b.2 = (x, toTop.{u}.map θ v)) a b →
      ∀ (e : (TopCat.groupE G).obj (op a.1)) (e' : (TopCat.groupE G).obj (op b.1)),
        (TopCat.groupEProj G).app (op a.1) e = a.2.1 →
        (TopCat.groupEProj G).app (op b.1) e' = b.2.1 →
        ∃ g : G, coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) a.1
            ((groupEAct G g).app (op a.1) e, a.2.2) =
          coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) b.1
            (e', b.2.2) := by
    intro a b h
    induction h with
    | rel a b h =>
      intro e e' he he'
      obtain ⟨θ, x, v, ha, hb⟩ := h
      have he1 : (TopCat.groupEProj G).app (op a.1) e = (TopCat.groupB G).map θ.op x :=
        he.trans (congrArg Prod.fst ha)
      have he2 : (TopCat.groupEProj G).app (op b.1) e' = x := he'.trans (congrArg Prod.fst hb)
      rw [show a.2.2 = v from congrArg Prod.snd ha,
        show b.2.2 = toTop.{u}.map θ v from congrArg Prod.snd hb]
      have h1 : (TopCat.groupEProj G).app (op a.1) e =
          (TopCat.groupEProj G).app (op a.1) ((TopCat.groupE G).map θ.op e') :=
        he1.trans ((congrArg ((TopCat.groupB G).map θ.op) he2.symm).trans
          (ConcreteCategory.congr_hom ((TopCat.groupEProj G).naturality θ.op) e').symm)
      obtain ⟨g, hg⟩ := Quotient.exact' h1
      refine ⟨g.unop⁻¹, ?_⟩
      have h2 : (groupEAct G g.unop⁻¹).app (op a.1) e = (TopCat.groupE G).map θ.op e' := by
        rw [← hg]
        funext i
        change (((TopCat.groupE G).map θ.op e') i * g.unop) * g.unop⁻¹ = _
        rw [mul_inv_cancel_right]
      rw [h2]
      exact geometricRealization_ι_condition (TopCat.groupE G) θ e' v
    | refl a =>
      intro e e' he he'
      obtain ⟨g, hg⟩ := Quotient.exact' (he.trans he'.symm)
      refine ⟨g.unop⁻¹, ?_⟩
      have h2 : (groupEAct G g.unop⁻¹).app (op a.1) e = e' := by
        rw [← hg]
        funext i
        change (e' i * g.unop) * g.unop⁻¹ = _
        rw [mul_inv_cancel_right]
      rw [h2]
    | symm a b _ ih =>
      intro e e' he he'
      obtain ⟨g, hg⟩ := ih e' e he' he
      refine ⟨g⁻¹, ?_⟩
      have h3 := congrArg (geometricRealization.map (groupEAct G g⁻¹)) hg
      have h4 : (groupEAct G g⁻¹).app (op a.1) ((groupEAct G g).app (op a.1) e') = e' := by
        funext i
        change (e' i * g) * g⁻¹ = _
        rw [mul_inv_cancel_right]
      exact ((map_groupEAct_ι_apply G g⁻¹ b.1 e b.2.2).symm.trans (h3.symm.trans
        ((map_groupEAct_ι_apply G g⁻¹ a.1 _ a.2.2).trans (by rw [h4]))))
    | trans a b c _ _ ih1 ih2 =>
      intro e e' he he'
      obtain ⟨eb, heb⟩ := Quotient.mk_surjective b.2.1
      obtain ⟨g1, hg1⟩ := ih1 e eb he heb
      obtain ⟨g2, hg2⟩ := ih2 eb e' heb he'
      refine ⟨g1 * g2, ?_⟩
      have h3 := congrArg (geometricRealization.map (groupEAct G g2)) hg1
      have h4 : (groupEAct G g2).app (op a.1) ((groupEAct G g1).app (op a.1) e) =
          (groupEAct G (g1 * g2)).app (op a.1) e := by
        funext i
        change (e i * g1) * g2 = e i * (g1 * g2)
        rw [mul_assoc]
      exact (by rw [h4] : _ = _).trans (((map_groupEAct_ι_apply G g2 a.1 _ a.2.2).symm.trans
        h3).trans ((map_groupEAct_ι_apply G g2 b.1 eb b.2.2).trans hg2))
  constructor
  · intro h
    obtain ⟨q, e, v, rfl⟩ := exists_geometricRealization_ι_eq (TopCat.groupE G) x
    obtain ⟨q', e', v', rfl⟩ := exists_geometricRealization_ι_eq (TopCat.groupE G) y
    have h1 := geometricRealization_map_ι_apply (TopCat.groupEProj G) q (e, v)
    have h2 := geometricRealization_map_ι_apply (TopCat.groupEProj G) q' (e', v')
    have h3 : (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupB G)) q
          ((TopCat.groupEProj G).app (op q) e, v) : geometricRealization.obj (TopCat.groupB G)) =
        coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupB G)) q'
          ((TopCat.groupEProj G).app (op q') e', v') := h1.symm.trans (h.trans h2)
    have h4 := (geometricRealization_ι_eq_iff (TopCat.groupB G)
      ⟨q, ((TopCat.groupEProj G).app (op q) e, v)⟩
      ⟨q', ((TopCat.groupEProj G).app (op q') e', v')⟩).1 h3
    obtain ⟨g, hg⟩ := key _ _ h4 e e' rfl rfl
    exact ⟨g, (map_groupEAct_ι_apply G g q e v).trans hg⟩
  · rintro ⟨a, rfl⟩
    exact (ConcreteCategory.congr_hom (map_groupEAct_universalSpaceProj G a) x).symm

/-- The projection `p : EG ⟶ BG` is a quotient map. With its surjectivity and the description
of its fibres this says that `BG` is the orbit space `EG/G` of the right action of `G` on
`EG`, as a topological space. -/
theorem isQuotientMap_universalSpaceProj (G : Type u) [Group G] [TopologicalSpace G]
    [ContinuousMul G] : Topology.IsQuotientMap (TopCat.universalSpaceProj G) := by
  refine (Topology.isQuotientMap_iff _).2 ⟨.of_isOpen_preimage_iff_isOpen fun U ↦
    ⟨fun hU ↦ ?_, fun hU ↦ hU.preimage (TopCat.universalSpaceProj G).hom.continuous⟩,
    universalSpaceProj_surjective G⟩
  refine (TopCat.isOpen_coend_iff
    ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupB G)) U).2 fun q ↦ ?_
  have hE := (TopCat.isOpen_coend_iff
    ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) _).1 hU q
  -- the levelwise quotient map times the identity of the simplex is an open surjection
  let π : (Fin (q.len + 1) → G) × toTop.{u}.obj q →
      MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (q.len + 1) → G) × toTop.{u}.obj q :=
    Prod.map (Quotient.mk _) id
  have : ContinuousConstSMul Gᵐᵒᵖ (Fin (q.len + 1) → G) :=
    ⟨fun g ↦ continuous_pi fun i ↦ (continuous_apply i).mul continuous_const⟩
  have hπ : IsOpenMap π :=
    (isOpenMap_quotient_mk'_mul (Γ := Gᵐᵒᵖ) (T := Fin (q.len + 1) → G)).prodMap IsOpenMap.id
  have hs : Function.Surjective π := Function.Surjective.prodMap Quotient.mk_surjective
    Function.surjective_id
  have key : ∀ a : (Fin (q.len + 1) → G) × toTop.{u}.obj q,
      TopCat.universalSpaceProj G
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) q a) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupB G)) q (π a) :=
    fun a ↦ geometricRealization_map_ι_apply (TopCat.groupEProj G) q a
  have himg : (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupB G)) q ⁻¹' U :
      Set (MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (q.len + 1) → G) × toTop.{u}.obj q)) =
      π '' (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) q ⁻¹'
        (TopCat.universalSpaceProj G ⁻¹' U)) := by
    ext b
    constructor
    · intro hb
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨a, (congrArg (· ∈ U) (key a)).mpr hb, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact (congrArg (· ∈ U) (key a)).mp ha
  exact himg ▸ hπ _ hE

/-- The vertex `|g|` of `EG`: the class of the `0`-simplex `g` of `E_•(G)`. -/
noncomputable def vertexE (G : Type u) [Group G] [TopologicalSpace G] (g : G) :
    TopCat.universalSpace G :=
  coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) ⦋0⦌
    ((fun _ ↦ g : Fin 1 → G), (default : toTop.{u}.obj ⦋0⦌))

/-- The vertices `|g|` of `EG` are different for different `g`: the label of the vertex of a
`0`-simplex is a function of its class. -/
theorem vertexE_injective (G : Type u) [Group G] [TopologicalSpace G] :
    Function.Injective (vertexE G) := by
  intro g h hgh
  have h0 : (default : toTop.{u}.obj ⦋0⦌).down.1 0 ≠ 0 := by
    have h1 := (default : toTop.{u}.obj ⦋0⦌).down.2.2
    rw [Fin.sum_univ_one] at h1
    rw [h1]
    exact one_ne_zero
  have key := vertexLabels_eq_of_geometricRealization_ι_eq (TopCat.groupE G)
    (fun _ e ↦ e) (fun _ _ ↦ rfl)
    ⟨⦋0⦌, ((fun _ ↦ g : Fin 1 → G), (default : toTop.{u}.obj ⦋0⦌))⟩
    ⟨⦋0⦌, ((fun _ ↦ h : Fin 1 → G), (default : toTop.{u}.obj ⦋0⦌))⟩ hgh
  have hg : g ∈ {g' | ∃ i : Fin 1, (default : toTop.{u}.obj ⦋0⦌).down.1 i ≠ 0 ∧ g = g'} :=
    ⟨0, h0, rfl⟩
  rw [key] at hg
  obtain ⟨_, _, hh⟩ := hg
  exact hh.symm

/-- For the group `ℤˣ` of order two the projection `p : EG ⟶ BG` is not injective: the two
vertices `|1|` and `|-1|` of `EG` are different and are translates of each other, so they have
the same image, the one vertex of `BG`. -/
theorem not_injective_universalSpaceProj_units_int :
    ¬ Function.Injective (TopCat.universalSpaceProj ℤˣ) := by
  intro hp
  have h1 : geometricRealization.map (groupEAct ℤˣ (-1)) (vertexE ℤˣ 1) = vertexE ℤˣ (-1) :=
    map_groupEAct_ι_apply ℤˣ (-1) ⦋0⦌ (fun _ ↦ 1) default
  have h2 : TopCat.universalSpaceProj ℤˣ (vertexE ℤˣ 1) =
      TopCat.universalSpaceProj ℤˣ (vertexE ℤˣ (-1)) := by
    rw [← h1]
    exact (ConcreteCategory.congr_hom (map_groupEAct_universalSpaceProj ℤˣ (-1)) _).symm
  exact absurd (vertexE_injective ℤˣ (hp h2)) (by decide)

end OrbitSpace

section Levels

open SimplexCategory CategoryTheory.SimplicialObject CategoryTheory.SimplicialObject.Sanity

/-- The bar coordinates of `B_n(G)`: the class of `(x₀, …, xₙ)` goes to
`(x₀ x₁⁻¹, …, x_{n-1} xₙ⁻¹)`, which the right diagonal translations do not change. -/
def barCoord (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    (TopCat.groupB G).obj (op ⦋n⦌) → Fin n → G :=
  Quotient.lift (s := MulAction.orbitRel Gᵐᵒᵖ (Fin (n + 1) → G))
    (fun x i ↦ x i.castSucc * (x i.succ)⁻¹) fun _ _ h ↦ by
      obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      funext i
      change (_ * a.unop) * (_ * a.unop)⁻¹ = _
      rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- In bar coordinates the quotient map `p_n : E_n(G) ⟶ B_n(G)` is
`(x₀, …, xₙ) ↦ (x₀ x₁⁻¹, …, x_{n-1} xₙ⁻¹)`. -/
theorem barCoord_groupEProj (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ)
    (x : Fin (n + 1) → G) :
    barCoord G n ((TopCat.groupEProj G).app (op ⦋n⦌) x) =
      fun i ↦ x i.castSucc * (x i.succ)⁻¹ :=
  rfl

/-- The tuple `(g₁ ⋯ gₙ, g₂ ⋯ gₙ, …, gₙ, e)` with bar coordinates `(g₁, …, gₙ)`, as a point of
`B_n(G)`. -/
def barSection (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) (c : Fin n → G) :
    (TopCat.groupB G).obj (op ⦋n⦌) :=
  Quotient.mk (MulAction.orbitRel Gᵐᵒᵖ (Fin (n + 1) → G))
    fun i ↦ (((List.finRange n).drop i).map c).prod

/-- The bar coordinates of the class of `(g₁ ⋯ gₙ, g₂ ⋯ gₙ, …, gₙ, e)` are `(g₁, …, gₙ)`. -/
theorem barCoord_barSection (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ)
    (c : Fin n → G) : barCoord G n (barSection G n c) = c := by
  funext i
  change (((List.finRange n).drop i.castSucc).map c).prod *
    ((((List.finRange n).drop i.succ).map c).prod)⁻¹ = c i
  have hi : (i.castSucc : ℕ) < (List.finRange n).length := by simp
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.prod_cons]
  simp

/-- `B_n(G) = G^n` as sets: the bar coordinates are a bijection of `B_n(G)` onto `G^n`. Two
tuples with the same bar coordinates are translates of each other, and
`(g₁ ⋯ gₙ, g₂ ⋯ gₙ, …, gₙ, e)` has the bar coordinates `(g₁, …, gₙ)`. -/
theorem barCoord_bijective (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    Function.Bijective (barCoord G n) := by
  refine ⟨fun b b' h ↦ ?_, fun c ↦ ⟨barSection G n c, barCoord_barSection G n c⟩⟩
  induction b using Quotient.inductionOn' with
  | h x =>
  induction b' using Quotient.inductionOn' with
  | h y =>
  have h' : ∀ i : Fin n, x i.castSucc * (x i.succ)⁻¹ = y i.castSucc * (y i.succ)⁻¹ :=
    fun i ↦ congrFun h i
  -- `xᵢ⁻¹ yᵢ` does not depend on `i`
  have hconst : ∀ i : Fin (n + 1), (x i)⁻¹ * y i = (x 0)⁻¹ * y 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      calc (x i.succ)⁻¹ * y i.succ
          = (x i.castSucc)⁻¹ * (x i.castSucc * (x i.succ)⁻¹) * y i.succ := by group
        _ = (x i.castSucc)⁻¹ * (y i.castSucc * (y i.succ)⁻¹) * y i.succ := by rw [h' i]
        _ = (x i.castSucc)⁻¹ * y i.castSucc := by group
  refine Quotient.sound' ⟨MulOpposite.op ((x 0)⁻¹ * y 0)⁻¹, funext fun i ↦ ?_⟩
  change y i * ((x 0)⁻¹ * y 0)⁻¹ = x i
  rw [← hconst i, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- `B_n(G) = G^n` as spaces: for a topological group the bar coordinates are a homeomorphism
of `B_n(G)`, the orbit space of `G^{n+1}`, onto `G^n` with the product topology. -/
theorem isHomeomorph_barCoord (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : IsHomeomorph (barCoord G n) := by
  refine isHomeomorph_iff_exists_inverse.2 ⟨?_, barSection G n, fun b ↦ ?_,
    barCoord_barSection G n, ?_⟩
  · exact Continuous.quotient_lift (continuous_pi fun i ↦
      (continuous_apply i.castSucc).mul (continuous_apply i.succ).inv) _
  · exact (barCoord_bijective G n).1 (barCoord_barSection G n _)
  · exact continuous_quotient_mk'.comp (continuous_pi fun i ↦
      continuous_list_prod _ fun j _ ↦ continuous_apply j)

/-- The faces `B₂(G) → B₁(G)` in bar coordinates are the printed ones: `d₀(g₁, g₂) = g₂`,
`d₁(g₁, g₂) = g₁ g₂` and `d₂(g₁, g₂) = g₁`. -/
theorem barCoord_δ (G : Type u) [Group G] [TopologicalSpace G]
    (b : (TopCat.groupB G).obj (op ⦋2⦌)) :
    barCoord G 1 ((TopCat.groupB G).δ (n := 1) 0 b) = ![barCoord G 2 b 1] ∧
    barCoord G 1 ((TopCat.groupB G).δ (n := 1) 1 b) = ![barCoord G 2 b 0 * barCoord G 2 b 1] ∧
    barCoord G 1 ((TopCat.groupB G).δ (n := 1) 2 b) = ![barCoord G 2 b 0] := by
  induction b using Quotient.inductionOn' with
  | h x =>
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases i
    rfl
  · fin_cases i
    change x 0 * (x 2)⁻¹ = x 0 * (x 1)⁻¹ * (x 1 * (x 2)⁻¹)
    group
  · fin_cases i
    rfl

/-- The degeneracies `B₁(G) → B₂(G)` in bar coordinates are the printed ones: they insert the
identity, `s₀(g₁) = (e, g₁)` and `s₁(g₁) = (g₁, e)`; and `s₀` sends the point of `B₀(G)` to
`e`. -/
theorem barCoord_σ (G : Type u) [Group G] [TopologicalSpace G]
    (b : (TopCat.groupB G).obj (op ⦋1⦌)) (b₀ : (TopCat.groupB G).obj (op ⦋0⦌)) :
    barCoord G 2 ((TopCat.groupB G).σ (n := 1) 0 b) = ![1, barCoord G 1 b 0] ∧
    barCoord G 2 ((TopCat.groupB G).σ (n := 1) 1 b) = ![barCoord G 1 b 0, 1] ∧
    barCoord G 1 ((TopCat.groupB G).σ (n := 0) 0 b₀) = ![1] := by
  induction b using Quotient.inductionOn' with
  | h x =>
  induction b₀ using Quotient.inductionOn' with
  | h y =>
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases i
    · exact mul_inv_cancel (x 0)
    · rfl
  · fin_cases i
    · rfl
    · exact mul_inv_cancel (x 1)
  · fin_cases i
    exact mul_inv_cancel (y 0)

/-- The support of a point `v` of `Δ^q` has a first vertex. -/
theorem exists_isLeast_support {q : SimplexCategory} (v : toTop.{u}.obj q) :
    ∃ i, IsLeast {i | v.down.1 i ≠ 0} i := by
  have hne : (Finset.univ.filter fun j ↦ v.down.1 j ≠ 0).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    have h1 := v.down.2.2
    rw [Finset.sum_eq_zero fun i hi ↦ not_not.1 (h0 hi)] at h1
    exact zero_ne_one h1
  have h0 := Finset.isLeast_min' (Finset.univ.filter fun j ↦ v.down.1 j ≠ 0) hne
  rw [Finset.coe_filter_univ] at h0
  exact ⟨_, h0⟩

/-- The right translations of `E_•(G)` compose: first `a`, then `b`, is `a b`. -/
theorem groupEAct_comp (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] (a b : G) :
    groupEAct G a ≫ groupEAct G b = groupEAct G (a * b) := by
  ext n g
  funext i
  exact mul_assoc _ _ _

/-- The right action of `G` on `EG` is free: a translation of `EG` with a fixed point is the
translation by the identity. The entry of a tuple at the first vertex of the support is a
function of the class, and a translation by `a` multiplies it by `a`. -/
theorem map_groupEAct_eq_self_iff (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (a : G) (x : TopCat.universalSpace G) :
    geometricRealization.map (groupEAct G a) x = x ↔ a = 1 := by
  constructor
  · intro h
    obtain ⟨q, e, v, rfl⟩ := exists_geometricRealization_ι_eq (TopCat.groupE G) x
    rw [map_groupEAct_ι_apply] at h
    obtain ⟨i, hi⟩ := exists_isLeast_support v
    have key := firstVertexLabel_eq_of_geometricRealization_ι_eq (TopCat.groupE G)
      (fun _ e ↦ e) (fun _ _ ↦ rfl) ⟨q, ((groupEAct G a).app (op q) e, v)⟩ ⟨q, (e, v)⟩ h hi hi
    exact mul_left_cancel (key.trans (mul_one _).symm)
  · rintro rfl
    have h1 : groupEAct G 1 = 𝟙 (TopCat.groupE G) := by
      ext n g
      funext i
      exact mul_one _
    rw [h1, CategoryTheory.Functor.map_id]
    rfl

/-- The fibres of `p : EG ⟶ BG` are free orbits: if two points `x`, `y` of `EG` have the same
image in `BG`, then `y` is the translate of `x` by exactly one element of `G`. With the
surjectivity of `p` and the quotient topology this is the printed statement that `EG` carries a
free right action of `G` with orbit space `BG`. -/
theorem existsUnique_map_groupEAct_eq_of_universalSpaceProj_eq (G : Type u) [Group G]
    [TopologicalSpace G] [ContinuousMul G] (x y : TopCat.universalSpace G)
    (h : TopCat.universalSpaceProj G x = TopCat.universalSpaceProj G y) :
    ∃! a : G, geometricRealization.map (groupEAct G a) x = y := by
  obtain ⟨a, ha⟩ := (universalSpaceProj_eq_iff G x y).1 h
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  have h1 : geometricRealization.map (groupEAct G (b * a⁻¹)) x = x := by
    rw [← groupEAct_comp, CategoryTheory.Functor.map_comp]
    change geometricRealization.map (groupEAct G a⁻¹) (geometricRealization.map (groupEAct G b) x)
      = x
    rw [hb, ← ha]
    change (geometricRealization.map (groupEAct G a) ≫
      geometricRealization.map (groupEAct G a⁻¹)) x = x
    rw [← CategoryTheory.Functor.map_comp, groupEAct_comp, mul_inv_cancel]
    exact (map_groupEAct_eq_self_iff G 1 x).2 rfl
  exact mul_inv_eq_one.1 ((map_groupEAct_eq_self_iff G _ x).1 h1)

/-- Every fibre of `p : EG ⟶ BG` has as many points as `G`: the translations `a ↦ x a` are a
bijection of `G` onto the fibre through `x`. -/
theorem natCard_fibre_universalSpaceProj (G : Type u) [Group G] [TopologicalSpace G]
    [ContinuousMul G] (x : TopCat.universalSpace G) :
    Nat.card {y // TopCat.universalSpaceProj G y = TopCat.universalSpaceProj G x} = Nat.card G := by
  refine (Nat.card_congr (Equiv.ofBijective (fun a : G ↦
    (⟨geometricRealization.map (groupEAct G a) x,
      ((universalSpaceProj_eq_iff G x _).2 ⟨a, rfl⟩).symm⟩ :
      {y // TopCat.universalSpaceProj G y = TopCat.universalSpaceProj G x})) ⟨fun a b h ↦ ?_,
    fun y ↦ ?_⟩)).symm
  · exact (existsUnique_map_groupEAct_eq_of_universalSpaceProj_eq G x _
      ((universalSpaceProj_eq_iff G x _).2 ⟨a, rfl⟩)).unique rfl (congrArg Subtype.val h).symm
  · obtain ⟨a, ha⟩ := (universalSpaceProj_eq_iff G x y.1).1 y.2.symm
    exact ⟨a, Subtype.ext ha⟩

/-- For the group `ℤˣ` of order two the projection `p : EG ⟶ BG` is two-to-one: every fibre
has exactly two points. -/
theorem natCard_fibre_universalSpaceProj_units_int (x : TopCat.universalSpace ℤˣ) :
    Nat.card {y // TopCat.universalSpaceProj ℤˣ y = TopCat.universalSpaceProj ℤˣ x} = 2 := by
  rw [natCard_fibre_universalSpaceProj, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The edges of `BG` are the elements of `G`. Let `v` be a point in the interior of `Δ¹`. The
points `|(g₀, g₁), v|` and `|(h₀, h₁), v|` of `EG` have the same image under `p` exactly when
`g₀ g₁⁻¹ = h₀ h₁⁻¹`: over the interior of the `1`-simplex `BG` has one point for each element of
`B₁(G) = G`, the element `e` giving the vertex of `BG`. -/
theorem universalSpaceProj_ι_one_eq_iff (G : Type u) [Group G] [TopologicalSpace G]
    [ContinuousMul G] (g h : Fin 2 → G) (v : toTop.{u}.obj ⦋1⦌) (hv : ∀ i, v.down.1 i ≠ 0) :
    TopCat.universalSpaceProj G
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) ⦋1⦌ (g, v)) =
      TopCat.universalSpaceProj G
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE G)) ⦋1⦌ (h, v)) ↔
    g 0 * (g 1)⁻¹ = h 0 * (h 1)⁻¹ := by
  constructor
  · intro hp
    obtain ⟨a, ha'⟩ := (universalSpaceProj_eq_iff G _ _).1 hp
    have ha := (map_groupEAct_ι_apply G a ⦋1⦌ g v).symm.trans ha'
    have h0 : IsLeast {i | v.down.1 i ≠ 0} (0 : Fin 2) := ⟨hv 0, fun i _ ↦ Fin.zero_le i⟩
    -- the first entries agree
    have e0 : g 0 * a = h 0 := firstVertexLabel_eq_of_geometricRealization_ι_eq (TopCat.groupE G)
      (fun _ e ↦ e) (fun _ _ ↦ rfl) ⟨⦋1⦌, ((groupEAct G a).app (op ⦋1⦌) g, v)⟩ ⟨⦋1⦌, (h, v)⟩
      ha h0 h0
    -- the sets of the entries agree
    have key := vertexLabels_eq_of_geometricRealization_ι_eq (TopCat.groupE G)
      (fun _ e ↦ e) (fun _ _ ↦ rfl) ⟨⦋1⦌, ((groupEAct G a).app (op ⦋1⦌) g, v)⟩ ⟨⦋1⦌, (h, v)⟩ ha
    have m1 : h 1 ∈ {g' | ∃ i : Fin 2, v.down.1 i ≠ 0 ∧ h i = g'} := ⟨1, hv 1, rfl⟩
    have m2 : g 1 * a ∈ {g' | ∃ i : Fin 2, v.down.1 i ≠ 0 ∧ g i * a = g'} := ⟨1, hv 1, rfl⟩
    rw [← key] at m1
    rw [show {g' | ∃ i : Fin 2, v.down.1 i ≠ 0 ∧ g i * a = g'} =
      {g' | ∃ i : Fin 2, v.down.1 i ≠ 0 ∧ h i = g'} from key] at m2
    obtain ⟨i, -, hi⟩ := m1
    obtain ⟨j, -, hj⟩ := m2
    have e1 : g 1 * a = h 1 := by
      fin_cases i
      · fin_cases j
        · -- `g₀ a = h₁` and `h₀ = g₁ a`, with `g₀ a = h₀`
          exact (hj.symm.trans e0.symm).trans hi
        · exact hj.symm
      · exact hi
    rw [← e0, ← e1, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  · intro e
    have h1 := geometricRealization_map_ι_apply (TopCat.groupEProj G) ⦋1⦌ (g, v)
    have h2 := geometricRealization_map_ι_apply (TopCat.groupEProj G) ⦋1⦌ (h, v)
    have h3 : (TopCat.groupEProj G).app (op ⦋1⦌) g = (TopCat.groupEProj G).app (op ⦋1⦌) h :=
      (groupEProj_app_one_eq_iff G g h).2 e
    exact h1.trans ((congrArg (fun b ↦ coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj
      (TopCat.groupB G)) ⦋1⦌ (b, v)) h3).trans h2.symm)

/-- For the group `ℤˣ` of order two the classifying space is not a point, and `p` is not
constant: the midpoint of the edge `(1, -1)` of `EG` and the vertex `|1|`, which is the midpoint
of the degenerate edge `(1, 1)`, have different images, the midpoint of the one non-degenerate
edge of `BG` and its vertex. -/
theorem universalSpaceProj_units_int_edge_ne (v : toTop.{0}.obj ⦋1⦌) (hv : ∀ i, v.down.1 i ≠ 0) :
    TopCat.universalSpaceProj ℤˣ
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE ℤˣ)) ⦋1⦌
          (![1, -1], v)) ≠
      TopCat.universalSpaceProj ℤˣ
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (TopCat.groupE ℤˣ)) ⦋1⦌
          (![1, 1], v)) := fun h ↦
  absurd ((universalSpaceProj_ι_one_eq_iff ℤˣ ![1, -1] ![1, 1] v hv).1 h) (by decide)

end Levels

section Printed

open TopCat.EnrichedBarAgreement

/-- The projection `p : EG ⟶ BG` is the realization of the projection of the bar construction
in its usual coordinates. For a topological group `G` there are simplicial spaces `X` and `Y`
with levels `G^{n+1}` and `G^n`, whose faces and degeneracies are those of `PrintedBarE` and
`PrintedBarB` (the first face drops the first coordinate, the middle faces multiply two
neighbours, the last face of `Y` drops the last coordinate, the degeneracies insert the unit),
and a simplicial map `p : X ⟶ Y` that forgets the last coordinate in every level, such that the
realization of `p` is isomorphic, as an arrow of spaces, to `TopCat.universalSpaceProj G`. -/
theorem universalSpaceProj_iso_realization_printed (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∃ (X Y : SimplicialObject TopCat.{u}) (eX : ∀ n : ℕ, X _⦋n⦌ ≃ₜ (Fin (n + 1) → G))
      (eY : ∀ n : ℕ, Y _⦋n⦌ ≃ₜ (Fin n → G)) (p : X ⟶ Y),
      PrintedBarE G X eX ∧ PrintedBarB G Y eY ∧
      (∀ (n : ℕ) (x : X _⦋n⦌), eY n (p.app (op ⦋n⦌) x) = Fin.init (eX n x)) ∧
      Nonempty (Arrow.mk (SimplicialObject.geometricRealization.map p) ≅
        Arrow.mk (TopCat.universalSpaceProj G)) := by
  obtain ⟨X, eX, -, Y, eY, -, p, hX, hY, -, -, -, hp, -, h⟩ := universalSpaceProj_iso_printed G
  exact ⟨X, Y, eX, eY, p, hX, hY, hp, h⟩

end Printed

end EnrichedBarSanity

end Scoped
