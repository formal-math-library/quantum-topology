import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Canon.AlgebraicTopology.HomotopyColimit.EnrichedBar.Sanity

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory EnrichedBarSanity

namespace TwoSidedBarSanity

/-- The cotensor `P(K, Y) = Y^{K₀}` of `Set` over `sSet`. -/
abbrev vertexCotensor : SSet.{0}ᵒᵖ ⥤ Type ⥤ Type :=
  ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌)).op ⋙ coyoneda

/-- The cosimplicial vertex set `[n] ↦ Δ[n]₀`. -/
abbrev vertexSets : CosimplicialObject Type :=
  SSet.stdSimplex.{0} ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌)

/-- The diagram `([m], [n]) ↦ Δ[m]₀ × Xₙ` whose coend is the realization. -/
abbrev vertexDiagram (X : SSet.{0}) : SimplexCategoryᵒᵖᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type :=
  functorTensorProductDiagram vertexTensor (unopUnop SimplexCategory ⋙ SSet.stdSimplex) X

/-- The map `Δ• ⊗_{Δᵒᵖ} X → X₀`, `(v, x) ↦ v^* x`. -/
noncomputable def vertexEval (X : SSet.{0}) : coend (vertexDiagram X) ⟶ X.obj (op ⦋0⦌) :=
  coend.desc (fun _ ↦ ↾fun y ↦ X.map (SSet.stdSimplex.objEquiv y.1).op y.2)
    (fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, x⟩ ↦
      X.map_comp_apply g (SSet.stdSimplex.objEquiv v).op x)

/-- `vertexEval` on the summand `j`. -/
theorem ι_vertexEval (X : SSet.{0}) (j : SimplexCategoryᵒᵖ) :
    coend.ι (vertexDiagram X) j ≫ vertexEval X =
      ↾fun y ↦ X.map (SSet.stdSimplex.objEquiv y.1).op y.2 :=
  coend.ι_desc _ _ j

/-- The standard `1`-simplex `Δ[1]`. -/
abbrev stdSimplexOne : SSet.{0} := SSet.stdSimplex.obj ⦋1⦌

/-- The realization of the empty simplicial set (tensor `K₀ × −`) is empty. -/
theorem realization_const_pempty_isEmpty :
    IsEmpty (SimplicialObject.realization vertexTensor
      ((SimplicialObject.const Type).obj PEmpty)) :=
  isEmpty_coend (functorTensorProductDiagram vertexTensor
    (unopUnop SimplexCategory ⋙ SSet.stdSimplex) ((SimplicialObject.const Type).obj PEmpty))
    fun _ ↦ ⟨fun y ↦ (y.2 : PEmpty).elim⟩

/-- With tensor `K₀ × −`, the realization of `Δ[1]` (as a simplicial object of `Set`) maps onto
its two vertices by `(v, x) ↦ v^* x`: it is not a point, whereas the conical colimit `π₀ Δ[1]`
is a point. -/
theorem realization_stdSimplex_one_not_subsingleton :
    ¬ Subsingleton (SimplicialObject.realization vertexTensor (SSet.stdSimplex.{0}.obj ⦋1⦌)) := by
  intro h
  have key : ∀ k : Fin 2, vertexEval stdSimplexOne (coend.ι (vertexDiagram stdSimplexOne)
      (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) := fun k ↦ by
    refine (ConcreteCategory.congr_hom (ι_vertexEval stdSimplexOne (op ⦋0⦌)) _).trans ?_
    exact stdSimplexOne.map_id_apply _ _
  have h01 := congrArg
    (fun x : stdSimplexOne.obj (op ⦋0⦌) ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0)
    (((key 0).symm.trans (congrArg (vertexEval stdSimplexOne)
      (@Subsingleton.elim _ h _ _))).trans (key 1))
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- The totalization of the cosimplicial object constant at `∅` (cotensor `Y^{K₀}`) is empty:
its `0`-component is a map `Δ[0]₀ → ∅`. -/
theorem totalization_const_pempty_isEmpty :
    IsEmpty (CosimplicialObject.totalization vertexCotensor
      ((Functor.const SimplexCategory).obj PEmpty)) :=
  ⟨fun t ↦ ((show (SSet.stdSimplex.{0}.obj ⦋0⦌).obj (op ⦋0⦌) ⟶ PEmpty from
    end_.π (functorCotensorProductDiagram vertexCotensor SSet.stdSimplex
      ((Functor.const SimplexCategory).obj PEmpty)) ⦋0⦌ t)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))).elim⟩

/-- With cotensor `Y^{K₀}`, the totalization of the cosimplicial vertex set `[n] ↦ Δ[n]₀` is
inhabited, by the family of identities `Δ[n]₀ → Δ[n]₀`, whereas its limit is empty
(`d⁰ x ≠ d¹ x` for every `x ∈ Δ[0]₀`): `Tot` is not `lim`. -/
theorem totalization_vertexSets_nonempty :
    Nonempty (CosimplicialObject.totalization vertexCotensor vertexSets) :=
  ⟨(end_.lift (fun j ↦ ↾fun _ ↦ (↾fun v ↦ v :
      (SSet.stdSimplex.{0}.obj j).obj (op ⦋0⦌) ⟶ (SSet.stdSimplex.{0}.obj j).obj (op ⦋0⦌)))
    (fun _ _ _ ↦ rfl) :
    PUnit ⟶ CosimplicialObject.totalization vertexCotensor vertexSets) PUnit.unit⟩

/-- The diagram `([m], [n]) ↦ Δ'ⁿ × B_m(G, D, F)` whose coend is `B(G, D, F)`. -/
noncomputable abbrev barDiagram {D : Type} [SmallCategory D] (Δ' : CosimplicialObject Type)
    (G : Dᵒᵖ ⥤ Type) (F : D ⥤ Type) : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ Type :=
  SimplicialObject.twoSidedBar (curriedTensor Type) G F ⋙ (curriedTensor Type).flip ⋙
    (Functor.whiskeringLeft SimplexCategory Type Type).obj Δ'

/-- In `Set` (`T = ×`), the comparison `B(G, D, F) → ∗ ⊗ B_•` is surjective when every `Δ'ⁿ` is
inhabited: on the summand `n` it is `Δ'ⁿ × B_n → ∗ × B_n`. -/
theorem twoSidedBarComparison_surjective {D : Type} [SmallCategory D]
    (Δ' : CosimplicialObject Type) (G : Dᵒᵖ ⥤ Type) (F : D ⥤ Type)
    (h : ∀ n, Nonempty (Δ'.obj n)) :
    Function.Surjective
      (SimplicialObject.twoSidedBarComparison (curriedTensor Type) Δ' G F) := by
  rw [← epi_iff_surjective]
  refine ⟨fun {Z} a b hab ↦ coend.hom_ext fun j ↦ ?_⟩
  have hj : (coend.ι _ j ≫ SimplicialObject.twoSidedBarComparison (curriedTensor Type) Δ' G F) ≫
      a = (coend.ι _ j ≫ SimplicialObject.twoSidedBarComparison (curriedTensor Type) Δ' G F) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg _ hab).trans (Category.assoc _ _ _).symm)
  erw [coend.ι_map] at hj
  ext ⟨t, y⟩
  obtain ⟨x⟩ := h j
  obtain rfl : terminal.from (Δ'.obj j) x = t := ConcreteCategory.congr_hom
    (terminal.hom_ext (↾fun _ : PUnit ↦ terminal.from (Δ'.obj j) x) (↾fun _ ↦ t)) PUnit.unit
  exact ConcreteCategory.congr_hom hj
    (show Δ'.obj j ⊗ (SimplicialObject.twoSidedBar (curriedTensor Type) G F).obj (op j) from (x, y))

/-- `B_•(∗, D, ∗)` in `Set` (`T = ×`). -/
noncomputable abbrev pointBar (D : Type) [SmallCategory D] : SimplicialObject Type :=
  SimplicialObject.twoSidedBar (curriedTensor Type) ((Functor.const Dᵒᵖ).obj PUnit)
    ((Functor.const D).obj PUnit)

/-- The chain `d⃗` of a simplex of `B_•(∗, D, ∗)`. -/
noncomputable def pointBarChain (D : Type) [SmallCategory D] (n : SimplexCategoryᵒᵖ) :
    (pointBar D).obj n ⟶ ComposableArrows D n.unop.len :=
  Limits.Sigma.desc fun d ↦ ↾fun _ ↦ d

/-- `θ^*` on `B_•(∗, D, ∗)` restricts the chain along `θ`. -/
theorem pointBarChain_map (D : Type) [SmallCategory D] {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (pointBar D).map θ ≫ pointBarChain D m =
      pointBarChain D n ≫ ↾fun d ↦ θ.unop.toOrderHom.monotone.functor ⋙ d :=
  Limits.Sigma.hom_ext _ _ fun d ↦ by
    dsimp only [pointBar, SimplicialObject.twoSidedBar, pointBarChain]
    rw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc,
      Limits.Sigma.ι_desc_assoc]
    rfl

/-- The chain of the summand `d⃗` is `d⃗`. -/
theorem pointBarChain_ι (D : Type) [SmallCategory D] (n : SimplexCategoryᵒᵖ)
    (d : ComposableArrows D n.unop.len) (x : PUnit.{1} × PUnit.{1}) :
    pointBarChain D n (Limits.Sigma.ι (fun e : ComposableArrows D n.unop.len ↦
      (((Functor.const Dᵒᵖ).obj PUnit).prod ((Functor.const D).obj PUnit) ⋙
        Functor.uncurry.obj (curriedTensor Type)).obj (op (e.obj (Fin.last _)), e.obj 0)) d x) =
      d := by
  unfold pointBarChain
  exact ConcreteCategory.congr_hom (Limits.Sigma.ι_desc (fun e ↦ ↾fun _ ↦ e) d) _

/-- The object of `D` at which the weight vertex `v` sits in the chain, on `B(∗, D, ∗)` weighted by
vertex sets. -/
noncomputable def vertexObj (D : Type) [SmallCategory D] :
    coend (barDiagram vertexSets ((Functor.const Dᵒᵖ).obj PUnit) ((Functor.const D).obj PUnit)) ⟶
      D :=
  coend.desc (fun j ↦ ↾fun y ↦
      (pointBarChain D (op j) y.2).obj ((SSet.stdSimplex.objEquiv y.1).toOrderHom 0))
    (fun i j f ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, b⟩ ↦ by
      have := ConcreteCategory.congr_hom (pointBarChain_map D f.op) b
      change (pointBarChain D (op i) ((pointBar D).map f.op b)).obj
          ((SSet.stdSimplex.objEquiv v).toOrderHom 0) =
        (pointBarChain D (op j) b).obj
          ((SSet.stdSimplex.objEquiv (vertexSets.map f v)).toOrderHom 0)
      exact congrArg (fun c : ComposableArrows D i.len ↦
        c.obj ((SSet.stdSimplex.objEquiv v).toOrderHom 0)) this)

/-- The arrow `0 ⟶ 1` of `Fin 2` as a `1`-simplex of `B_•(∗, Fin 2, ∗)`. -/
noncomputable def arrowSimplex : (pointBar (Fin 2)).obj (op ⦋1⦌) :=
  Limits.Sigma.ι (fun e : ComposableArrows (Fin 2) 1 ↦
      (((Functor.const (Fin 2)ᵒᵖ).obj PUnit).prod ((Functor.const (Fin 2)).obj PUnit) ⋙
        Functor.uncurry.obj (curriedTensor Type)).obj (op (e.obj (Fin.last _)), e.obj 0))
    (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (PUnit.unit, PUnit.unit)

/-- The point `(k, 0 → 1)` of `B(∗, Fin 2, ∗)` weighted by vertex sets. -/
noncomputable def arrowPoint (k : Fin 2) :
    coend (barDiagram vertexSets ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)
      ((Functor.const (Fin 2)).obj PUnit)) :=
  coend.ι (barDiagram vertexSets ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)
      ((Functor.const (Fin 2)).obj PUnit)) ⦋1⦌
    (show vertexSets.obj ⦋1⦌ ⊗ (pointBar (Fin 2)).obj (op ⦋1⦌) from
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k), arrowSimplex))

/-- The point `(k, 0 → 1)` sits at the object `k`. -/
theorem vertexObj_arrowPoint (k : Fin 2) : vertexObj (Fin 2) (arrowPoint k) = k := by
  unfold vertexObj arrowPoint
  refine (ConcreteCategory.congr_hom (coend.ι_desc (F := barDiagram vertexSets
    ((Functor.const (Fin 2)ᵒᵖ).obj PUnit) ((Functor.const (Fin 2)).obj PUnit)) _ _ ⦋1⦌) _).trans ?_
  change (pointBarChain (Fin 2) (op ⦋1⦌) arrowSimplex).obj k = k
  rw [arrowSimplex, pointBarChain_ι]
  fin_cases k <;> rfl

/-- The comparison forgets the vertex `k` of the point `(k, 0 → 1)`. -/
theorem twoSidedBarComparison_arrowPoint (k : Fin 2) :
    SimplicialObject.twoSidedBarComparison (curriedTensor Type) vertexSets
      ((Functor.const (Fin 2)ᵒᵖ).obj PUnit) ((Functor.const (Fin 2)).obj PUnit) (arrowPoint k) =
    SimplicialObject.twoSidedBarComparison (curriedTensor Type) vertexSets
      ((Functor.const (Fin 2)ᵒᵖ).obj PUnit) ((Functor.const (Fin 2)).obj PUnit) (arrowPoint 0) := by
  have h := ConcreteCategory.congr_hom (coend.ι_map _ ⦋1⦌ :
    coend.ι (barDiagram vertexSets ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)
      ((Functor.const (Fin 2)).obj PUnit)) ⦋1⦌ ≫
      SimplicialObject.twoSidedBarComparison (curriedTensor Type) vertexSets
        ((Functor.const (Fin 2)ᵒᵖ).obj PUnit) ((Functor.const (Fin 2)).obj PUnit) = _)
  refine (h _).trans (Eq.trans ?_ (h _).symm)
  refine congrArg (ConcreteCategory.hom (coend.ι (barDiagram
    ((Functor.const SimplexCategory).obj (⊤_ Type)) ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)
      ((Functor.const (Fin 2)).obj PUnit)) ⦋1⦌)) (Prod.ext ?_ rfl)
  exact ConcreteCategory.congr_hom (terminal.hom_ext (↾fun _ : PUnit ↦ _) (↾fun _ ↦ _)) PUnit.unit

/-- For `D = [1]` (the walking arrow `Fin 2`), `G = F = ∗` and the vertex-set weight
`[n] ↦ Δ[n]₀`, the comparison `B(∗, D, ∗) → ∗ ⊗ B_•` is not injective: the source sees the two
objects of `D` (the points `(k, 0 → 1)`, `k = 0, 1`, sit at `0` and `1`), while the conical
target `π₀ ND` identifies them. -/
theorem twoSidedBarComparison_not_injective :
    ¬ Function.Injective (SimplicialObject.twoSidedBarComparison (curriedTensor Type) vertexSets
      ((Functor.const (Fin 2)ᵒᵖ).obj PUnit) ((Functor.const (Fin 2)).obj PUnit)) := fun hinj ↦ by
  have := congrArg (vertexObj (Fin 2)) (hinj (twoSidedBarComparison_arrowPoint 1))
  rw [vertexObj_arrowPoint, vertexObj_arrowPoint] at this
  exact absurd this (by decide)

/-- `B(D, D, F)(d)` (tensor `K₀ × −`) is inhabited when `F d` is: the `0`-simplex
`(Δ⁰, (𝟙_d, x))` of the summand of the identity of `d`. -/
theorem barResolution_nonempty {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D)
    (x : F.obj d) : Nonempty (((SimplicialObject.barResolution vertexTensor).obj F).obj d) := by
  let G := yoneda.obj d ⋙ SimplicialObject.const Type
  let B := SimplicialObject.twoSidedBar vertexTensor G F
  let f := fun e : ComposableArrows D 0 ↦
    (G.prod F ⋙ Functor.uncurry.obj vertexTensor).obj (op (e.obj (Fin.last 0)), e.obj 0)
  let b : B.obj (op ⦋0⦌) := Limits.Sigma.ι f (ComposableArrows.mk₀ d) ((𝟙 d : d ⟶ d), x)
  exact ⟨coend.ι (B ⋙ vertexTensor.flip ⋙
    (Functor.whiskeringLeft SimplexCategory SSet Type).obj SSet.stdSimplex) ⦋0⦌
      (SSet.stdSimplex.objEquiv.symm (𝟙 _), b)⟩

/-- `B(D, D, ∅) (d)` is empty: every summand `T(D(d₀, d), F d₀)` is empty, so `F` is not
dropped. -/
theorem barResolution_const_pempty_isEmpty {D : Type} [SmallCategory D] (d : D) :
    IsEmpty (((SimplicialObject.barResolution vertexTensor).obj
      ((Functor.const D).obj PEmpty)).obj d) := by
  let B := SimplicialObject.twoSidedBar vertexTensor (yoneda.obj d ⋙ SimplicialObject.const Type)
    ((Functor.const D).obj PEmpty)
  have hB : ∀ n, IsEmpty (B.obj n) := fun n ↦
    ⟨fun y ↦ ((Limits.Sigma.desc fun _ ↦ ↾fun z ↦ (z.2 : PEmpty).elim : B.obj n ⟶ PEmpty) y).elim⟩
  exact isEmpty_coend (B ⋙ vertexTensor.flip ⋙
    (Functor.whiskeringLeft SimplexCategory SSet Type).obj SSet.stdSimplex)
    fun n ↦ ⟨fun y ↦ (hB (op n)).false y.2⟩

/-- The nerve does not see `AsSmall`: `N(AsSmall C) ≅ N C`. -/
def nerveAsSmallIso (C : Type) [Category.{u} C] : nerve (AsSmall.{u} C) ≅ nerve C :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun d := d ⋙ AsSmall.down
      invFun d := d ⋙ AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- For a discrete group, `B(∗, G, ∗)` is May's classifying space `|E_•G / G|`. -/
theorem classifyingSpace_iso_may (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Nonempty (SingleObj.classifyingSpace G ≅ TopCat.classifyingSpace G) :=
  ⟨SimplicialObject.geometricRealization.mapIso (groupBIsoNerveDiscrete G ≪≫
    Functor.isoWhiskerRight (nerveAsSmallIso (SingleObj G)).symm TopCat.discrete ≪≫
    (twoSidedBarPointIsoNerveDiscrete (AsSmall.{u} (SingleObj G))).symm).symm⟩

/-- The classifying space of the trivial group is a point. -/
theorem classifyingSpace_punit :
    Nonempty (SingleObj.classifyingSpace PUnit.{u + 1} ≅ TopCat.of PUnit.{u + 1}) :=
  ⟨(classifyingSpace_iso_may PUnit.{u + 1}).some ≪≫
    classifyingSpace_universalSpace_punit.1.some⟩

end TwoSidedBarSanity
