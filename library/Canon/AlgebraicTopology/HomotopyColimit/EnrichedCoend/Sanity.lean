import Canon.AlgebraicTopology.HomotopyColimit.EnrichedCoend
import Canon.AlgebraicTopology.HomotopyColimit.EnrichedBar.Sanity

universe u₁ v₁

open CategoryTheory Limits Opposite Simplicial MonoidalCategory EnrichedBarSanity

namespace EnrichedCoendSanity

variable {V : Type u₁} [Category.{v₁} V] {D : Type} [SmallCategory D]

/-- The summand of `B_n(G, D, F)` indexed by the chain `d⃗`. -/
abbrev barSummand (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type) {n : ℕ}
    (d : ComposableArrows D n) : Type :=
  (G.prod F ⋙ Functor.uncurry.obj T).obj (op (d.obj (Fin.last n)), d.obj 0)

/-- The chain `d⃗` of a simplex of `B_•(G, D, F)` in `Set`. -/
noncomputable def barChain (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type)
    (n : SimplexCategoryᵒᵖ) :
    (SimplicialObject.twoSidedBar T G F).obj n ⟶ ComposableArrows D n.unop.len :=
  Limits.Sigma.desc fun d ↦ ↾fun _ ↦ d

/-- `θ^*` restricts the chain along `θ`. -/
theorem barChain_map (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type)
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (SimplicialObject.twoSidedBar T G F).map θ ≫ barChain T G F m =
      barChain T G F n ≫ ↾fun d ↦ θ.unop.toOrderHom.monotone.functor ⋙ d :=
  Limits.Sigma.hom_ext _ _ fun d ↦ by
    dsimp only [SimplicialObject.twoSidedBar, barChain]
    rw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc,
      Limits.Sigma.ι_desc_assoc]
    rfl

/-- The chain of the summand `d⃗` is `d⃗`. -/
theorem barChain_ι (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type) (n : SimplexCategoryᵒᵖ)
    (d : ComposableArrows D n.unop.len) (y : barSummand T G F d) :
    barChain T G F n (Limits.Sigma.ι (fun e : ComposableArrows D n.unop.len ↦
      barSummand T G F e) d y) = d := by
  unfold barChain
  exact ConcreteCategory.congr_hom (Limits.Sigma.ι_desc (fun e ↦ ↾fun _ ↦ e) d) _

/-- The diagram `([m], [n]) ↦ Δ[n]₀ × B_m(G, D, F)`, the realization of `B_•` by the vertex
tensor written out. The helpers below are typed against its coend, not against
`Limits.homotopyCoend`, so a proposition stated for `homotopyCoend`, `hoLan`, `barHocolim` or
`hoBarResolution` checks in its own span that the definition unfolds to this realization. -/
noncomputable abbrev vertexDiagram (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ Type :=
  SimplicialObject.twoSidedBar T G F ⋙ vertexTensor.flip ⋙
    (Functor.whiskeringLeft SimplexCategory SSet.{0} Type).obj SSet.stdSimplex

/-- The object of `D` under the vertex `v` of the chain of a point `(v, b)` of `G ∧^h_D F`, for
the vertex tensor. -/
noncomputable def vertexObj (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type) :
    coend (vertexDiagram T G F) ⟶ D :=
  coend.desc (fun j ↦ ↾fun y ↦
      (barChain T G F (op j) y.2).obj ((SSet.stdSimplex.objEquiv y.1).toOrderHom 0))
    (fun i j f ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, b⟩ ↦ by
      have := ConcreteCategory.congr_hom (barChain_map T G F f.op) b
      change (barChain T G F (op i) ((SimplicialObject.twoSidedBar T G F).map f.op b)).obj
          ((SSet.stdSimplex.objEquiv v).toOrderHom 0) =
        (barChain T G F (op j) b).obj
          ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map f).app (op ⦋0⦌) v)).toOrderHom 0)
      exact congrArg (fun c : ComposableArrows D i.len ↦
        c.obj ((SSet.stdSimplex.objEquiv v).toOrderHom 0)) this)

/-- The point `(k, y)` of `G ∧^h_D F` (vertex tensor): the vertex `k` of `Δⁿ` and the point `y`
of the summand `d⃗` of `B_n`. -/
noncomputable def barPoint (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type) {n : ℕ}
    (d : ComposableArrows D n) (k : Fin (n + 1)) (y : barSummand T G F d) :
    coend (vertexDiagram T G F) :=
  coend.ι (vertexDiagram T G F) ⦋n⦌
    (show (SSet.stdSimplex.obj ⦋n⦌).obj (op ⦋0⦌) ⊗
        (SimplicialObject.twoSidedBar T G F).obj (op ⦋n⦌) from
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ k),
        Limits.Sigma.ι (fun e : ComposableArrows D n ↦ barSummand T G F e) d y))

/-- The point `(k, y)` sits over the object `d_k`. -/
theorem vertexObj_barPoint (T : V ⥤ Type ⥤ Type) (G : Dᵒᵖ ⥤ V) (F : D ⥤ Type) {n : ℕ}
    (d : ComposableArrows D n) (k : Fin (n + 1)) (y : barSummand T G F d) :
    vertexObj T G F (barPoint T G F d k y) = d.obj k := by
  unfold vertexObj barPoint
  refine (ConcreteCategory.congr_hom (coend.ι_desc
    (F := vertexDiagram T G F) _ _ ⦋n⦌) _).trans ?_
  exact congrArg (fun c : ComposableArrows D n ↦ c.obj k) (barChain_ι T G F (op ⦋n⦌) d y)

/-- The walking arrow `0 → 1` as a `1`-chain of `[1] = Fin 2`. -/
abbrev arrow01 : ComposableArrows (Fin 2) 1 :=
  ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))

/-- `J'(α −, j')` as a functor to discrete simplicial sets. -/
abbrev freeWeight {J' : Type} [SmallCategory J'] (α : D ⥤ J') (j' : J') : Dᵒᵖ ⥤ SSet.{0} :=
  α.op ⋙ yoneda.obj j' ⋙ SimplicialObject.const Type

/-- `[1](−, 1)` as discrete simplicial sets. -/
abbrev idWeight : (Fin 2)ᵒᵖ ⥤ SSet.{0} := freeWeight (𝟭 (Fin 2)) 1

/-- `∗(∗, ∗)` along `[1] → ∗`, as discrete simplicial sets. -/
abbrev starWeight : (Fin 2)ᵒᵖ ⥤ SSet.{0} :=
  freeWeight ((Functor.const (Fin 2)).obj (⟨⟨⟩⟩ : Discrete PUnit.{1})) ⟨⟨⟩⟩

/-- The `0`-simplices of `B_•(Id, [1], ∗)` at `0` all lie over `0`: the summand of `i` is
`[1](i, 0)₊ ∧ ∗` (the free functor `J'(α i, −)` at `j' = 0`), which is empty for `i = 1`.
Catches a bar construction that drops the weight `J'(α iₖ, −)` (the `hocolim` bar at every `j'`).
Catalogue: ht-con-two-sided-bar-construction-5. -/
theorem kanExtensionBar_zero_lies_over
    (x : ((SimplicialObject.kanExtensionBar vertexTensor (𝟭 (Fin 2)) (point (Fin 2))).obj
      (op ⦋0⦌)).obj 0) :
    (barChain vertexTensor (freeWeight (𝟭 (Fin 2)) 0) (point (Fin 2)) (op ⦋0⦌) x).obj 0 = 0 := by
  refine ConcreteCategory.congr_hom (Limits.Sigma.hom_ext
    (barChain vertexTensor (freeWeight (𝟭 (Fin 2)) 0) (point (Fin 2)) (op ⦋0⦌) ≫
      (↾fun d ↦ d.obj 0 : ComposableArrows (Fin 2) 0 ⟶ Fin 2)) (↾fun _ ↦ (0 : Fin 2))
    fun d ↦ ?_) x
  refine ConcreteCategory.hom_ext _ _ fun ⟨f, u⟩ ↦ ?_
  exact (congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0)
    (barChain_ι vertexTensor (freeWeight (𝟭 (Fin 2)) 0) (point (Fin 2)) (op ⦋0⦌) d (f, u))).trans
      (le_antisymm (leOfHom f) (Fin.zero_le _))

/-- Over the empty category every level of `B_•(α, ∅, X)` is empty (an empty wedge). Catches a
`B_k` with a summand not indexed by chains of `J` (a basepoint or unit term added).
Catalogue: ht-con-two-sided-bar-construction-5. -/
theorem kanExtensionBar_empty_isEmpty (α : Discrete PEmpty.{1} ⥤ Fin 2)
    (X : Discrete PEmpty.{1} ⥤ Type) (n : SimplexCategoryᵒᵖ) (j' : Fin 2) :
    IsEmpty (((SimplicialObject.kanExtensionBar vertexTensor α X).obj n).obj j') :=
  ⟨fun x ↦ ((barChain vertexTensor (freeWeight α j') X n x).obj 0).as.elim⟩

/-- Over the walking arrow `[1]`, with `G = X = ∗`, `∧ = ×` and the vertex tensor, `∗ ∧^h_{[1]} ∗`
has two distinct points, over `0` and over `1`; the ordinary coend `∗ ⊗_{[1]} ∗ = π₀ N[1]` is a
point. Catches a realization against the constant weight `Δ⁰` (the conical colimit of `B_•`) and
a carrier that is not the realization of `B_•`.
Catalogue: ht-con-homotopy-coend. -/
theorem homotopyCoend_arrow_not_subsingleton :
    ¬ Subsingleton (Limits.homotopyCoend (curriedTensor Type) vertexTensor (point (Fin 2)ᵒᵖ)
      (point (Fin 2))) := fun h ↦ by
  have := congrArg (vertexObj (curriedTensor Type) (point (Fin 2)ᵒᵖ) (point (Fin 2)))
    (@Subsingleton.elim _ h (barPoint _ _ _ arrow01 0 (PUnit.unit, PUnit.unit))
      (barPoint _ _ _ arrow01 1 (PUnit.unit, PUnit.unit)))
  rw [vertexObj_barPoint, vertexObj_barPoint] at this
  exact absurd this (by decide)

/-- Over the empty category the homotopy coend is empty (the initial object), for every `∧`.
Catches a homotopy coend not built as the realization of the chain-indexed `B_•`.
Catalogue: ht-con-homotopy-coend. -/
theorem homotopyCoend_empty_isEmpty (T : V ⥤ Type ⥤ Type) (G : (Discrete PEmpty.{1})ᵒᵖ ⥤ V)
    (X : Discrete PEmpty.{1} ⥤ Type) : IsEmpty (Limits.homotopyCoend T vertexTensor G X) :=
  ⟨fun x ↦ (vertexObj T G X x).as.elim⟩

/-- For `T = R` the homotopy coend is Riehl's two-sided bar construction
`B(G, J, X) = ∫^n R(Δⁿ, B_n)` against the Yoneda embedding `Δ•`. Catches a realization against
another cosimplicial weight and a bar construction other than Riehl's.
Catalogue: ht-con-homotopy-coend. -/
theorem homotopyCoend_eq_twoSidedBarRealization {M : Type u₁} [Category.{v₁} M] {J : Type}
    [SmallCategory J] [HasCoproducts.{0} M] (R : SSet.{0} ⥤ M ⥤ M) (G : Jᵒᵖ ⥤ SSet.{0})
    (X : J ⥤ M) [HasCoend (Limits.homotopyCoendDiagram R R G X)]
    [HasCoend (SimplicialObject.twoSidedBar R G X ⋙ R.flip ⋙
      (Functor.whiskeringLeft SimplexCategory SSet.{0} M).obj SSet.stdSimplex)] :
    Limits.homotopyCoend R R G X =
      SimplicialObject.twoSidedBarRealization R SSet.stdSimplex G X :=
  rfl

/-- On `0`-simplices the augmentation `B_• → G ∧_J X` is the coend's structure map: the summand
`G(i) ∧ X(i)` of `B_0` goes to `G ∧_J X` by `ι_i`. Catches an augmentation that acts on the
summand by a map other than the identity of `G(i) ∧ X(i)` or lands in another `ι_j`.
Catalogue: ht-con-homotopy-coend. -/
theorem twoSidedBarAugmentation_zero {M : Type u₁} [Category.{v₁} M] {J : Type} [SmallCategory J]
    [HasCoproducts.{0} M] (T : V ⥤ M ⥤ M) (G : Jᵒᵖ ⥤ V) (X : J ⥤ M)
    [HasCoend (functorTensorProductDiagram T G X)] (d : ComposableArrows J 0) :
    Limits.Sigma.ι (fun e : ComposableArrows J 0 ↦
        (G.prod X ⋙ Functor.uncurry.obj T).obj (op (e.obj (Fin.last 0)), e.obj 0)) d ≫
      (SimplicialObject.twoSidedBarAugmentation T G X).app (op ⦋0⦌) =
      coend.ι (functorTensorProductDiagram T G X) (d.obj 0) := by
  have h : d.map (homOfLE (Fin.zero_le (Fin.last 0))) = 𝟙 (d.obj 0) := d.map_id 0
  dsimp only [SimplicialObject.twoSidedBarAugmentation]
  erw [Limits.Sigma.ι_desc, h]
  simp only [Nat.reduceAdd, Fin.reduceLast, Fin.isValue, Functor.comp_obj, Functor.prod_obj,
    Functor.uncurry_obj_obj, Functor.const_obj_obj, op_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app]
  exact Category.id_comp (coend.ι (functorTensorProductDiagram T G X) (d.obj 0))

/-- The cofork `B_1 ⇉ B_0 → G ∧_J X` of the two faces and the level-`0` augmentation is a colimit:
the augmentation presents the ordinary coend as the coequalizer of `d₀, d₁` (Schwede's
characterisation). Catches an augmentation whose level-`0` map is not a coequalizer (one that
forgets a summand, or one into a coend of other terms).
Catalogue: ht-con-homotopy-coend. -/
theorem twoSidedBarAugmentation_isColimit {M : Type u₁} [Category.{v₁} M] {J : Type}
    [SmallCategory J] [HasCoproducts.{0} M] (T : V ⥤ M ⥤ M) (G : Jᵒᵖ ⥤ V) (X : J ⥤ M)
    [HasCoend (functorTensorProductDiagram T G X)] :
    Nonempty (IsColimit (Cofork.ofπ (f := (SimplicialObject.twoSidedBar T G X).δ 0)
      (g := (SimplicialObject.twoSidedBar T G X).δ 1)
      ((SimplicialObject.twoSidedBarAugmentation T G X).app (op ⦋0⦌))
      (by simp only [SimplicialObject.δ, NatTrans.naturality, Functor.const_obj_map]))) := by
  let F := fun e : ComposableArrows J 0 ↦
    (G.prod X ⋙ Functor.uncurry.obj T).obj (op (e.obj (Fin.last 0)), e.obj 0)
  refine ⟨Cofork.IsColimit.mk' _ fun s ↦ ?_⟩
  let F₁ := fun e : ComposableArrows J 1 ↦
    (G.prod X ⋙ Functor.uncurry.obj T).obj (op (e.obj (Fin.last 1)), e.obj 0)
  have P : ∀ e : ComposableArrows J 0,
      Limits.Sigma.ι F e = Limits.Sigma.ι F (ComposableArrows.mk₀ (e.obj 0)) := fun e ↦ by
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective e
    rfl
  have e₀ : ∀ {i j : J} (h : i ⟶ j), Limits.Sigma.ι F₁ (ComposableArrows.mk₁ h) ≫
      (SimplicialObject.twoSidedBar T G X).δ 0 =
      (T.obj (G.obj (op j))).map (X.map h) ≫ Limits.Sigma.ι F (ComposableArrows.mk₀ j) := by
    intro i j h
    erw [Limits.Sigma.ι_desc, P]
    refine congrArg (· ≫ Limits.Sigma.ι F (ComposableArrows.mk₀ j)) (?_ :
      (G.prod X ⋙ Functor.uncurry.obj T).map ((𝟙 (op j), h) : (op j, i) ⟶ (op j, j)) = _)
    simp only [Functor.comp_map, Functor.prod_map, Functor.uncurry_obj_map]
    erw [G.map_id, T.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  have e₁ : ∀ {i j : J} (h : i ⟶ j), Limits.Sigma.ι F₁ (ComposableArrows.mk₁ h) ≫
      (SimplicialObject.twoSidedBar T G X).δ 1 =
      (T.map (G.map h.op)).app (X.obj i) ≫ Limits.Sigma.ι F (ComposableArrows.mk₀ i) := by
    intro i j h
    erw [Limits.Sigma.ι_desc, P]
    refine congrArg (· ≫ Limits.Sigma.ι F (ComposableArrows.mk₀ i)) (?_ :
      (G.prod X ⋙ Functor.uncurry.obj T).map ((h.op, 𝟙 i) : (op j, i) ⟶ (op i, i)) = _)
    simp only [Functor.comp_map, Functor.prod_map, Functor.uncurry_obj_map]
    erw [X.map_id, (T.obj _).map_id, Category.comp_id]
    rfl
  refine ⟨coend.desc (fun i ↦ Limits.Sigma.ι F (ComposableArrows.mk₀ i) ≫ s.π) fun i j h ↦ ?_,
    ?_, fun {m} hm ↦ coend.hom_ext fun i ↦ ?_⟩
  · have hc := (Category.assoc _ _ _).trans ((congrArg
      (Limits.Sigma.ι F₁ (ComposableArrows.mk₁ h) ≫ ·) s.condition).trans
        (Category.assoc _ _ _).symm)
    rw [e₀, e₁] at hc
    exact (Category.assoc _ _ _).symm.trans (hc.symm.trans (Category.assoc _ _ _))
  · refine Limits.Sigma.hom_ext _ _ fun d ↦ ?_
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective d
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [twoSidedBarAugmentation_zero T G X (ComposableArrows.mk₀ x), coend.ι_desc]
    rfl
  · erw [coend.ι_desc, ← hm, ← reassoc_of% (twoSidedBarAugmentation_zero T G X
      (ComposableArrows.mk₀ i))]
    exact Category.assoc _ _ _

/-- The cofork `B₁(α, J, X)(j') ⇉ B₀(α, J, X)(j') → J'(α −, j')₊ ∧_J X` of the faces `d₀, d₁` at
`j'` and the level-`0` augmentation is a colimit: the coequalizer of `d₀, d₁` is the coend formula
`∫^i J'(α i, j')₊ ∧ X(i)` for the ordinary left Kan extension `Lan_α X` at `j'` (Schwede's second
characterisation). Catches a bar construction whose summands carry another weight than
`J'(α iₖ, j')` (for instance a point, the `hocolim` bar) or whose outer faces are not Schwede's.
Catalogue: ht-con-two-sided-bar-construction-5. -/
theorem kanExtensionBar_coequalizer {M : Type 1} [Category.{0} M] {J' : Type} [SmallCategory J']
    [HasCoproducts.{0} M] (R : SSet.{0} ⥤ M ⥤ M) (α : D ⥤ J') (X : D ⥤ M) (j' : J')
    [HasCoend (functorTensorProductDiagram R (freeWeight α j') X)] :
    Nonempty (IsColimit (Cofork.ofπ
      (f := ((SimplicialObject.kanExtensionBar R α X).δ 0).app j')
      (g := ((SimplicialObject.kanExtensionBar R α X).δ 1).app j')
      ((SimplicialObject.twoSidedBarAugmentation R (freeWeight α j') X).app (op ⦋0⦌))
      (((SimplicialObject.twoSidedBarAugmentation R (freeWeight α j') X).naturality
          (SimplexCategory.δ 0).op).trans
        ((SimplicialObject.twoSidedBarAugmentation R (freeWeight α j') X).naturality
          (SimplexCategory.δ 1).op).symm))) :=
  twoSidedBarAugmentation_isColimit R _ X

/-- The unit `R(Δ⁰, Y) = Δ[0]₀ × Y ≅ Y` of the vertex tensor. -/
noncomputable def vertexUnit : vertexTensor.obj Δ[0] ≅ 𝟭 Type :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun p ↦ p.2
      invFun := fun y ↦ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), y)
      left_inv := fun _ ↦ Prod.ext (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) rfl
      right_inv := fun _ ↦ rfl }) fun _ ↦ rfl

/-- Over `[1]` with `G = X = ∗` (vertex tensor, unit `vertexUnit`), the comparison
`∗ ∧^h_{[1]} ∗ → ∗ ⊗_{[1]} ∗` sends the two points over `0` and over `1` (the two ends of the
edge `0 → 1`) to the same point: it collapses `Δ¹` to a point. Catches a comparison that does not
collapse `Δⁿ` (one that remembers the vertex).
Catalogue: ht-con-homotopy-coend. -/
theorem homotopyCoendToCoend_arrow_identifies :
    Limits.homotopyCoendToCoend (curriedTensor Type) vertexTensor vertexUnit (point (Fin 2)ᵒᵖ)
        (point (Fin 2)) (barPoint _ _ _ arrow01 0 (PUnit.unit, PUnit.unit)) =
      Limits.homotopyCoendToCoend (curriedTensor Type) vertexTensor vertexUnit (point (Fin 2)ᵒᵖ)
        (point (Fin 2)) (barPoint _ _ _ arrow01 1 (PUnit.unit, PUnit.unit)) := by
  unfold barPoint Limits.homotopyCoendToCoend
  refine (ConcreteCategory.congr_hom (coend.ι_desc (F := Limits.homotopyCoendDiagram
    (curriedTensor Type) vertexTensor (point (Fin 2)ᵒᵖ) (point (Fin 2))) _ _ ⦋1⦌) _).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (coend.ι_desc (F := Limits.homotopyCoendDiagram
    (curriedTensor Type) vertexTensor (point (Fin 2)ᵒᵖ) (point (Fin 2))) _ _ ⦋1⦌) _).symm
  rfl

/-- Over `[1]` with `G = X = ∗` (vertex tensor, unit `vertexUnit`), the comparison
`∗ ∧^h_{[1]} ∗ → ∗ ⊗_{[1]} ∗` is surjective: the point `ι_i` of the coend is the image of the
vertex `i` of `B_0`. Catches a comparison with a constant value or one missing a summand.
Catalogue: ht-con-homotopy-coend. -/
theorem homotopyCoendToCoend_arrow_surjective :
    Function.Surjective (Limits.homotopyCoendToCoend (curriedTensor Type) vertexTensor vertexUnit
      (point (Fin 2)ᵒᵖ) (point (Fin 2))) := by
  let c := Limits.homotopyCoendToCoend (curriedTensor Type) vertexTensor vertexUnit
    (point (Fin 2)ᵒᵖ) (point (Fin 2))
  have key : ∀ i y, coend.ι (functorTensorProductDiagram (curriedTensor Type) (point (Fin 2)ᵒᵖ)
      (point (Fin 2))) i y ∈ Set.range c := fun i y ↦
    ⟨barPoint _ _ _ (ComposableArrows.mk₀ i) 0 y, by
      unfold barPoint c Limits.homotopyCoendToCoend
      refine (ConcreteCategory.congr_hom (coend.ι_desc (F := Limits.homotopyCoendDiagram
        (curriedTensor Type) vertexTensor (point (Fin 2)ᵒᵖ) (point (Fin 2))) _ _ ⦋0⦌) _).trans ?_
      exact ConcreteCategory.congr_hom (twoSidedBarAugmentation_zero (curriedTensor Type)
        (point (Fin 2)ᵒᵖ) (point (Fin 2)) (ComposableArrows.mk₀ i)) y⟩
  have h : (↾fun x ↦ x ∈ Set.range c : _ ⟶ Prop) = ↾fun _ ↦ True :=
    coend.hom_ext fun j ↦ by
      ext y
      exact iff_of_true (key j y) trivial
  exact fun x ↦ of_eq_true (ConcreteCategory.congr_hom h x)

/-- Along the identity of `[1]`, the homotopy Kan extension of `∗` is not `∗`: at `1` it has two
points, over `0` and over `1`, whereas the ordinary Kan extension along the identity is `∗`.
Catches a realization against the constant weight `Δ⁰` (the ordinary `Lan`) and a weight-free bar.
Catalogue: ht-con-homotopy-left-kan-extension-2. -/
theorem hoLan_id_not_subsingleton :
    ¬ Subsingleton ((Functor.hoLan vertexTensor (𝟭 (Fin 2)) (point (Fin 2))).obj 1) := fun h ↦ by
  have := (vertexObj_barPoint _ _ _ _ _ _).symm.trans
    ((congrArg (vertexObj vertexTensor idWeight (point (Fin 2))) (@Subsingleton.elim _ h
      (barPoint vertexTensor idWeight (point (Fin 2)) (ComposableArrows.mk₀ 0) 0
        (homOfLE (by decide : (0 : Fin 2) ≤ 1), ⟨⟩))
      (barPoint vertexTensor idWeight (point (Fin 2)) (ComposableArrows.mk₀ 1) 0
        (𝟙 (1 : Fin 2), ⟨⟩)))).trans
      (vertexObj_barPoint _ _ _ _ _ _))
  exact absurd this (by decide)

/-- The comparison `α_*^h X → Lan_α X` is objectwise the homotopy-coend comparison for the weight
`J'(α −, j')`. Catches a natural transformation with other components.
Catalogue: ht-con-homotopy-left-kan-extension-2. -/
theorem hoLanToLan_app {M : Type u₁} [Category.{v₁} M] {J' : Type} [SmallCategory J']
    [HasCoproducts.{0} M] [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H]
    [∀ H : Dᵒᵖ ⥤ D ⥤ M, HasCoend H] (R : SSet.{0} ⥤ M ⥤ M) (η : R.obj Δ[0] ≅ 𝟭 M)
    (α : D ⥤ J') (X : D ⥤ M) (j' : J') :
    (Functor.hoLanToLan R η α X).app j' =
      Limits.homotopyCoendToCoend R R η (α.op ⋙ yoneda.obj j' ⋙ SimplicialObject.const _) X :=
  rfl

/-- The homotopy left Kan extension is the realization, levelwise in `J'`, of the two-sided bar
construction `B_•(α, J, X)`: `α_*^h X = |B_•(α, J, X)|` as functors `J' → M`. Catches a `hoLan` and
a `kanExtensionBar` that disagree (a bar construction with another weight than `J'(α −, j')`, or a
`hoLan` realizing another simplicial object).
Catalogue: ht-con-two-sided-bar-construction-5. -/
theorem hoLan_eq_kanExtensionBar_realization {M : Type u₁} [Category.{v₁} M] {J' : Type}
    [SmallCategory J'] [HasCoproducts.{0} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] (R : SSet.{0} ⥤ M ⥤ M)
    (α : D ⥤ J') (X : D ⥤ M) :
    Functor.hoLan R α X = Functor.flip (SimplicialObject.kanExtensionBar R α X) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (R.flip ⋙ (Functor.whiskeringLeft SimplexCategory SSet.{0} M).obj SSet.stdSimplex) ⋙
      coendFunctor SimplexCategory M :=
  rfl

/-- Along the identity of `[1]` with `X = ∗` (vertex tensor, unit `vertexUnit`), the comparison
`Id_*^h ∗ → Lan_{Id} ∗` at `1` sends the two points of `Id_*^h ∗ (1)` over `0` and over `1` to the
same point of `∫^i [1](i, 1) × ∗`: their images `ι₀ (0 → 1)` and `ι₁ (𝟙₁)` are identified by the
coend relation along `0 → 1`. Catches a comparison that does not collapse `Δⁿ` or that does not
land in the coend (one that remembers the vertex or the summand).
Catalogue: ht-con-homotopy-left-kan-extension-2. -/
theorem hoLanToLan_id_identifies :
    (Functor.hoLanToLan vertexTensor vertexUnit (𝟭 (Fin 2)) (point (Fin 2))).app 1
      (barPoint vertexTensor idWeight (point (Fin 2)) (ComposableArrows.mk₀ 0) 0
        (homOfLE (by decide : (0 : Fin 2) ≤ 1), ⟨⟩)) =
    (Functor.hoLanToLan vertexTensor vertexUnit (𝟭 (Fin 2)) (point (Fin 2))).app 1
      (barPoint vertexTensor idWeight (point (Fin 2)) (ComposableArrows.mk₀ 1) 0
        (𝟙 (1 : Fin 2), ⟨⟩)) := by
  let F := functorTensorProductDiagram vertexTensor idWeight (point (Fin 2))
  have step : ∀ (d : ComposableArrows (Fin 2) 0) (y : barSummand vertexTensor idWeight
      (point (Fin 2)) d),
      (Functor.hoLanToLan vertexTensor vertexUnit (𝟭 (Fin 2)) (point (Fin 2))).app 1
        (barPoint vertexTensor idWeight (point (Fin 2)) d 0 y) =
      coend.ι F (d.obj 0) y := fun d y ↦ by
    unfold barPoint Functor.hoLanToLan
    refine (ConcreteCategory.congr_hom (coend.ι_desc (F := Limits.homotopyCoendDiagram
      vertexTensor vertexTensor idWeight (point (Fin 2))) _ _ ⦋0⦌) _).trans ?_
    exact ConcreteCategory.congr_hom (twoSidedBarAugmentation_zero vertexTensor idWeight
      (point (Fin 2)) d) y
  rw [step, step]
  exact ConcreteCategory.congr_hom (coend.condition F (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    (show ((F.obj (op 1)).obj 0 : Type) from (𝟙 (1 : Fin 2), ⟨⟩))

/-- Along a functor out of the empty category the homotopy Kan extension is empty everywhere.
Catches a value at `j'` that is not the realization of the chain-indexed `B_•(α, J, X)(j')`.
Catalogue: ht-con-homotopy-left-kan-extension-2. -/
theorem hoLan_empty_isEmpty (α : Discrete PEmpty.{1} ⥤ Fin 2) (X : Discrete PEmpty.{1} ⥤ Type)
    (j' : Fin 2) : IsEmpty ((Functor.hoLan vertexTensor α X).obj j') :=
  ⟨fun x ↦ (vertexObj vertexTensor (freeWeight α j') X x).as.elim⟩

/-- The homotopy colimit of `∗` over the walking arrow `[1]` has two points, over `0` and over `1`;
the colimit `colim_{[1]} ∗` is a point. Catches the conical colimit of `B_•(∗, J, X)` (the ordinary
colimit) in place of its realization. Catalogue: ht-con-homotopy-colimit. -/
theorem barHocolim_arrow_not_subsingleton :
    ¬ Subsingleton (Functor.barHocolim vertexTensor (point (Fin 2))) := fun h ↦ by
  have := (vertexObj_barPoint _ _ _ _ _ _).symm.trans
    ((congrArg (vertexObj vertexTensor starWeight (point (Fin 2))) (@Subsingleton.elim _ h
      (barPoint vertexTensor starWeight (point (Fin 2)) (ComposableArrows.mk₀ 0) 0
        (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1}), ⟨⟩))
      (barPoint vertexTensor starWeight (point (Fin 2)) (ComposableArrows.mk₀ 1) 0
        (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1}), ⟨⟩)))).trans
      (vertexObj_barPoint _ _ _ _ _ _))
  exact absurd this (by decide)

/-- The homotopy colimit of the empty diagram is empty (the initial object). Catches a `hocolim`
not built from the chain-indexed bar construction (an added basepoint or unit term).
Catalogue: ht-con-homotopy-colimit. -/
theorem barHocolim_empty_isEmpty (X : Discrete PEmpty.{1} ⥤ Type) :
    IsEmpty (Functor.barHocolim vertexTensor X) :=
  ⟨fun x ↦ (vertexObj vertexTensor
    (freeWeight ((Functor.const _).obj (⟨⟨⟩⟩ : Discrete PUnit.{1})) ⟨⟨⟩⟩) X x).as.elim⟩

/-- `∗(∗, ∗)` along `∗ → ∗`, as discrete simplicial sets. -/
abbrev pointWeight : (Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0} :=
  freeWeight ((Functor.const (Discrete PUnit.{1})).obj (⟨⟨⟩⟩ : Discrete PUnit.{1})) ⟨⟨⟩⟩

/-- Over the one-object, one-morphism category `∗` the homotopy colimit recovers the diagram's
value: `hocolim_∗ X ≅ X(∗)` (vertex tensor). Every point `(v, b)` of `|B_•(∗, ∗, X)|` is moved to
level `0` along the vertex `v : [0] → [n]`, where `B_0 = ∗(∗, ∗) × X(∗)`. Catches a homotopy colimit
that adds or drops points over `∗` (a realization against a weight other than `Δ•`, a summand not
indexed by chains). Catalogue: ht-con-homotopy-colimit. -/
theorem barHocolim_point_iso (X : Discrete PUnit.{1} ⥤ Type) :
    Nonempty (Functor.barHocolim vertexTensor X ≅ X.obj ⟨⟨⟩⟩) := by
  have hX : ∀ (g : (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ ⟨⟨⟩⟩) (x : X.obj ⟨⟨⟩⟩), X.map g x = x := by
    intro g x
    rw [show g = 𝟙 _ from Subsingleton.elim _ _, X.map_id]
    rfl
  let B := SimplicialObject.twoSidedBar vertexTensor pointWeight X
  let πd : ∀ {k : ℕ} (d : ComposableArrows (Discrete PUnit.{1}) k),
      barSummand vertexTensor pointWeight X d ⟶ X.obj ⟨⟨⟩⟩ := fun _ ↦ ↾fun q ↦ q.2
  let π : ∀ n, B.obj n ⟶ X.obj ⟨⟨⟩⟩ := fun n ↦ Limits.Sigma.desc fun d ↦ πd d
  have hπ : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m), B.map θ ≫ π m = π n := fun θ ↦
    Limits.Sigma.hom_ext _ _ fun d ↦ by
      dsimp only [B, π, πd, SimplicialObject.twoSidedBar]
      erw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
      ext q
      exact hX _ q.2
  let hom : Functor.barHocolim vertexTensor X ⟶ X.obj ⟨⟨⟩⟩ :=
    coend.desc (F := vertexDiagram vertexTensor pointWeight X) (fun n ↦ ↾fun p ↦ π (op n) p.2)
      fun i j f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ConcreteCategory.congr_hom (hπ f.op) p.2
  let inv : X.obj ⟨⟨⟩⟩ ⟶ Functor.barHocolim vertexTensor X :=
    ↾fun x ↦ barPoint vertexTensor pointWeight X (pointString 0) 0 (𝟙 _, x)
  have hι : ∀ (n : SimplexCategory) (p),
      hom (coend.ι (vertexDiagram vertexTensor pointWeight X) n p)
      = π (op n) p.2 :=
    fun n p ↦ ConcreteCategory.congr_hom (coend.ι_desc
      (F := vertexDiagram vertexTensor pointWeight X) (fun n ↦ ↾fun p ↦ π (op n) p.2) _ n) p
  have K : ∀ (e : ComposableArrows (Discrete PUnit.{1}) 0)
      (y : barSummand vertexTensor pointWeight X e),
      barPoint vertexTensor pointWeight X e 0 y = inv y.2 := by
    intro e y
    obtain rfl := eq_pointString e
    obtain ⟨f, x⟩ := y
    have hf : f = (𝟙 _ : (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ ⟨⟨⟩⟩) :=
      Subsingleton.elim (α := (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ ⟨⟨⟩⟩) _ _
    subst hf
    rfl
  let v₀ : (SSet.stdSimplex.obj ⦋0⦌).obj (op ⦋0⦌) :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
  have K' : ∀ b₀ : B.obj (op ⦋0⦌),
      coend.ι (vertexDiagram vertexTensor pointWeight X) ⦋0⦌ (v₀, b₀) = inv (π (op ⦋0⦌) b₀) := by
    suffices h : (↾fun b₀ ↦ coend.ι (vertexDiagram vertexTensor pointWeight X) ⦋0⦌ (v₀, b₀) :
        B.obj (op ⦋0⦌) ⟶ _) = π (op ⦋0⦌) ≫ inv from fun b₀ ↦ ConcreteCategory.congr_hom h b₀
    refine Limits.Sigma.hom_ext _ _ fun e ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    exact (K e y).trans (congrArg inv (ConcreteCategory.congr_hom
      (Limits.Sigma.ι_desc (fun d ↦ πd d) e) y).symm)
  refine ⟨{ hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · refine coend.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, b⟩ ↦ ?_
    change inv (hom (coend.ι (vertexDiagram vertexTensor pointWeight X) n (v, b))) =
      coend.ι (vertexDiagram vertexTensor pointWeight X) n (v, b)
    let g : ⦋0⦌ ⟶ n := SSet.stdSimplex.objEquiv v
    have hv : (SSet.stdSimplex.map g).app (op ⦋0⦌) v₀ = v := by
      refine SSet.stdSimplex.objEquiv.injective ?_
      ext i
      fin_cases i
      rfl
    have hc := ConcreteCategory.congr_hom
      (coend.condition (vertexDiagram vertexTensor pointWeight X) g)
      (show (SSet.stdSimplex.obj ⦋0⦌).obj (op ⦋0⦌) ⊗ B.obj (op n) from (v₀, b))
    rw [hι]
    refine (congrArg inv (ConcreteCategory.congr_hom (hπ g.op) b).symm).trans ?_
    refine (K' (B.map g.op b)).symm.trans ?_
    rw [← hv]
    exact hc
  · ext x
    refine (hι ⦋0⦌ _).trans ?_
    change π (op ⦋0⦌) (Limits.Sigma.ι (barSummand vertexTensor pointWeight X) (pointString 0)
      (𝟙 _, x)) = x
    exact ConcreteCategory.congr_hom (Limits.Sigma.ι_desc (fun d ↦ πd d) (pointString 0)) _

/-- `X^♭ = Id_*^h X` as functors: the bar resolution (Riehl's `B(J, J, X)`, the value of
`SimplicialObject.barResolution`) is Schwede's homotopy Kan extension along the identity.
Catches `X^♭ = X` (the ordinary Kan extension along the identity) and `X^♭ = const (hocolim X)`.
Catalogue: ht-con-bar-resolution. -/
theorem hoBarResolution_eq_hoLan_id {M : Type u₁} [Category.{v₁} M] [HasCoproducts.{0} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] (R : SSet.{0} ⥤ M ⥤ M)
    (X : D ⥤ M) :
    Functor.hoBarResolution R X = Functor.hoLan R (𝟭 D) X :=
  rfl

/-- `X^♭ ≠ X`: for `X = ∗` on `[1]`, `X^♭(1)` has two points, over `0` and over `1`. Catches
`X^♭ = X` and any `X^♭` not realized against `Δ•`.
Catalogue: ht-con-bar-resolution. -/
theorem hoBarResolution_point_not_subsingleton :
    ¬ Subsingleton ((Functor.hoBarResolution vertexTensor (point (Fin 2))).obj 1) := fun h ↦ by
  have := (vertexObj_barPoint _ _ _ _ _ _).symm.trans
    ((congrArg (vertexObj vertexTensor idWeight (point (Fin 2))) (@Subsingleton.elim _ h
      (barPoint vertexTensor idWeight (point (Fin 2)) (ComposableArrows.mk₀ 0) 0
        (homOfLE (by decide : (0 : Fin 2) ≤ 1), ⟨⟩))
      (barPoint vertexTensor idWeight (point (Fin 2)) (ComposableArrows.mk₀ 1) 0
        (𝟙 (1 : Fin 2), ⟨⟩)))).trans
      (vertexObj_barPoint _ _ _ _ _ _))
  exact absurd this (by decide)

/-- The bar resolution of the empty diagram is empty. Catches an `X^♭` whose summands are not
`X(i₀)` smashed with a weight (a value independent of `X`).
Catalogue: ht-con-bar-resolution. -/
theorem hoBarResolution_const_pempty_isEmpty (j : D) :
    IsEmpty ((Functor.hoBarResolution vertexTensor ((Functor.const D).obj PEmpty)).obj j) := by
  let B := SimplicialObject.twoSidedBar vertexTensor (freeWeight (𝟭 D) j)
    ((Functor.const D).obj PEmpty)
  have hB : ∀ n, IsEmpty (B.obj n) := fun n ↦
    ⟨fun y ↦ ((Limits.Sigma.desc fun _ ↦ ↾fun z ↦ (z.2 : PEmpty).elim : B.obj n ⟶ PEmpty) y).elim⟩
  exact isEmpty_coend (Limits.homotopyCoendDiagram vertexTensor vertexTensor (freeWeight (𝟭 D) j)
    ((Functor.const D).obj PEmpty)) fun n ↦ ⟨fun y ↦ (hB (op n)).false y.2⟩

end EnrichedCoendSanity
