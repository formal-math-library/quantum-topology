import Canon.HigherCat.PointedMorita.Witnesses.Labelled.PowerOrdered
import Canon.Lemmas.HigherCat.AlgUpleElements
import Canon.Lemmas.InfinityCat.OrderedMonoidAlgebra

/-!
# Composite algebras of families of natural numbers

In the powers of the natural numbers with addition, for every number of multiplications, an
algebra over the objects over `I` is composite exactly when every value is the pushforward of
the value at the identity of `I`: the members at the cells, and over the degenerate cells the
unit `0`, the only algebra.

## Main definitions and results

* `InfinityCat.LabFam.orderedShapeAlg`: the algebra of the pushforwards of a family.
* `InfinityCat.LabFam.isComposite_orderedShapeAlg`
* `InfinityCat.LabFam.exists_eq_orderedShapeAlg`: every composite algebra is one.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace LabFam

variable {n : ℕ} (k : HigherCat.SegalGamma) {I : Fin n → SimplexCategory}

/-- The pushforwards of a family at the identity of `I`. -/
def orderedShapeFunctor (x : Fin (shapeCard n k I) → ℕ) :
    (Over (DeltaN.of.{0} I))ᵒᵖ ⥤ OrderedElements (shapeOrder n k) :=
  OrderedElements.lift _ (Over.forget (DeltaN.of.{0} I)).op
    (fun a => (shapeOrder n k).map a.unop.hom.op x) fun {a b} f => by
      refine le_of_eq ((OrderedElements.map_map_apply _ _ _ _).trans ?_)
      change (shapeOrder n k).map (a.unop.hom.op ≫ f.unop.left.op) x = _
      rw [← op_comp, Over.w]

/-- The algebra of the pushforwards of a family at the identity of `I`. -/
def orderedShapeAlg (x : Fin (shapeCard n k I) → ℕ) :
    NDelta.over.{0} I ⟶ nerve (OrderedElements (shapeOrder n k)) :=
  nerveMap (orderedShapeFunctor k x)

/-- Every morphism between the values carries one to the other. -/
theorem isCoCartesianEdge_orderedShapeFunctor (x : Fin (shapeCard n k I) → ℕ)
    {a b : (Over (DeltaN.of.{0} I))ᵒᵖ} (f : a ⟶ b) :
    IsCoCartesianEdge (shapeOrderProj n k)
      (ComposableArrows.mk₁ ((orderedShapeFunctor k x).map f)) := by
  refine (OrderedElements.isCoCartesianEdge_iff _ _).2 ?_
  refine (OrderedElements.map_map_apply _ _ _ _).trans ?_
  change (shapeOrder n k).map (a.unop.hom.op ≫ f.unop.left.op) x = _
  rw [← op_comp, Over.w]
  rfl

/-- The algebra of the pushforwards is an algebra. -/
theorem isDeltaAlg_orderedShapeAlg (x : Fin (shapeCard n k I) → ℕ) :
    IsDeltaAlg (NDelta.overProj I) (shapeOrderProj n k) (orderedShapeAlg k x) := by
  refine ⟨rfl, fun e _ _ => ?_⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (nerveMap_app_mk₁ (orderedShapeFunctor k x) f).symm ▸
    isCoCartesianEdge_orderedShapeFunctor k x f

/-- The algebra of the pushforwards is composite: all its values at the factorisations push
forward to one. -/
theorem isComposite_orderedShapeAlg (x : Fin (shapeCard n k I) → ℕ) :
    DeltaAlg.IsComposite (shapeOrderProj n k) I (orderedShapeAlg k x) := by
  refine ⟨isDeltaMonoidal_shapeOrder n k,
    fun i D r hr => hasGoodRelativeTensorProducts_shapeOrder n k i D r hr,
    isDeltaAlg_orderedShapeAlg k x, fun ξ => ?_⟩
  let c : Cocone ((DeltaN.ActCell.toOver ξ).op ⋙ orderedShapeFunctor k x) :=
    (orderedShapeFunctor k x).mapCocone (DeltaN.ActCell.cocone ξ)
  let y : (deltaUnderlying n (shapeOrderProj n k) : SSet.{0}) _⦋0⦌ :=
    (OrderedElements.fibreIso (shapeOrder n k) (op (DeltaN.corolla.{0} n))).hom.app _
      (nerveEquiv.symm ⟨(shapeOrder n k).map ξ.op x⟩)
  have hy : y.1 = nerveEquiv.symm c.pt := by
    have e := congrArg (fun φ : nerve (OrderedElements.Fibre (shapeOrder n k)
        (op (DeltaN.corolla.{0} n))) ⟶ nerve (OrderedElements (shapeOrder n k)) =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm ⟨(shapeOrder n k).map ξ.op x⟩))
      (OrderedElements.fibreIso_hom_ι (shapeOrder n k) (op (DeltaN.corolla.{0} n)))
    refine e.trans ?_
    apply nerveEquiv.injective
    rfl
  refine ⟨nervePrism c.ι (𝟙 _), SSet.const y, y, ?_, ?_, ?_, ?_⟩
  · rw [δ_one_nervePrism, Category.comp_id]
    exact (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) (orderedShapeFunctor k x)).symm
  · rw [δ_two_nervePrism]
    intro z
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
    rw [component_nerveHomotopy c.ι a]
    exact ⟨isCoCartesianEdge_orderedShapeFunctor k x _, a.unop.2.1⟩
  · rw [δ_zero_nervePrism, nerveHomotopy_id_const, const_comp]
    exact congrArg SSet.const hy.symm
  · refine (OrderedElements.isColimitCocone_fibre_iff _ _ y (comp_const _ _)).2 fun b hb => ?_
    refine le_of_eq_of_le (congrArg (OrderedElements.fibreVal _) ?_)
      (hb (op (DeltaN.ActCell.padded ξ)))
    rw [comp_const]
    exact (const_app_vertex y _).symm

/-- Two active morphisms from the corolla to one object are equal. -/
theorem active_corolla_hom_ext {X : DeltaN.{0} n} {f g : DeltaN.corolla.{0} n ⟶ X}
    (hf : DeltaN.IsActive f) (hg : DeltaN.IsActive g) : f = g := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  change Fin 2 at x
  fin_cases x
  · exact (hf i).1.trans (hg i).1.symm
  · exact (hf i).2.trans (hg i).2.symm

variable {k} {v : ∀ a : (Over (DeltaN.of.{0} I))ᵒᵖ, (shapeOrder n k).obj (op a.unop.left)}
  (hv : ∀ {a b : (Over (DeltaN.of.{0} I))ᵒᵖ} (f : a ⟶ b),
    (shapeOrder n k).map f.unop.left.op (v a) ≤ v b)
  (hin : ∀ {a b : (Over (DeltaN.of.{0} I))ᵒᵖ} (f : a ⟶ b), DeltaN.IsInert f.unop.left →
    (shapeOrder n k).map f.unop.left.op (v a) = v b)

/-- The object over `I` of a morphism. -/
abbrev overObj {X : DeltaN.{0} n} (c : X ⟶ DeltaN.of I) : (Over (DeltaN.of.{0} I))ᵒᵖ :=
  op (Over.mk c)

include hv hin in
/-- A value at a cell degenerate in one coordinate is `0`: twice it is below it. -/
theorem eq_zero_of_degenerate (ξ : DeltaN.corolla.{0} n ⟶ DeltaN.of I) (i : Fin n)
    (hi : (ξ i).toOrderHom (0 : Fin 2) = (ξ i).toOrderHom (1 : Fin 2))
    (l : Fin ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).obj (op (DeltaN.corolla.{0} n))).card) :
    v (overObj ξ) l = 0 := by
  classical
  let X : DeltaN.{0} n := DeltaN.of fun _ => ⦋2⦌
  let q : X ⟶ DeltaN.corolla.{0} n := fun _ => SimplexCategory.σ (0 : Fin 2)
  let act : DeltaN.corolla.{0} n ⟶ X := fun _ => SimplexCategory.δ 1
  let d₁ : DeltaN.Cell (fun _ : Fin n => ⦋2⦌) := fun _ => (1 : Fin 2)
  let d₂ : DeltaN.Cell (fun _ : Fin n => ⦋2⦌) := fun j =>
    if j = i then (0 : Fin 2) else (1 : Fin 2)
  have hd : d₁ ≠ d₂ := fun h => by
    have h' := congrFun h i
    simp only [d₁, d₂, if_pos rfl] at h'
    exact absurd (congrArg Fin.val h') (by decide)
  have key : ∀ d, (d = d₁ ∨ d = d₂) →
      DeltaN.cellHom.{0} (fun _ : Fin n => ⦋2⦌) d ≫ q ≫ ξ = ξ := fun d hd' => by
    funext j
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    change Fin 2 at x
    change (ξ j).toOrderHom ((SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((SimplexCategory.mkOfSucc (d j)).toOrderHom x)) = (ξ j).toOrderHom x
    by_cases hdj : d j = (1 : Fin 2)
    · rw [hdj]
      fin_cases x <;> rfl
    · have hj : j = i := by
        rcases hd' with rfl | rfl
        · exact absurd rfl hdj
        · by_contra hne
          exact hdj (if_neg hne)
      subst hj
      have hall : ∀ y : Fin 2, (ξ j).toOrderHom y = (ξ j).toOrderHom (0 : Fin 2) := fun y => by
        fin_cases y
        · rfl
        · exact hi.symm
      exact (hall _).trans (hall _).symm
  have hact : act ≫ q ≫ ξ = ξ := by
    funext j
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    change Fin 2 at x
    fin_cases x <;> rfl
  let w : Fin (shapeCard n k fun _ => ⦋2⦌) → ℕ := v (overObj (q ≫ ξ))
  obtain ⟨⟨p, j⟩, rfl⟩ := finProdFinEquiv.surjective l
  have hval : ∀ d, (d = d₁ ∨ d = d₂) →
      w (finProdFinEquiv (p, DeltaN.cellEquiv _ d)) = v (overObj ξ) (finProdFinEquiv (p, j)) :=
    fun d hd' => by
      let f : overObj (q ≫ ξ) ⟶ overObj ξ :=
        (Over.homMk (DeltaN.cellHom.{0} (fun _ : Fin n => ⦋2⦌) d) (key d hd') :
          Over.mk ξ ⟶ Over.mk (q ≫ ξ)).op
      exact (shapeOrder_map_cellHom n k (fun _ : Fin n => ⦋2⦌) d w p j).symm.trans
        (congrFun (hin f (DeltaN.isInert_cellHom _ d)) (finProdFinEquiv (p, j)))
  let g : overObj (q ≫ ξ) ⟶ overObj ξ :=
    (Over.homMk act hact : Over.mk ξ ⟶ Over.mk (q ≫ ξ)).op
  have hle : SumFam.push ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map act.op) w
      (finProdFinEquiv (p, j)) ≤ v (overObj ξ) (finProdFinEquiv (p, j)) :=
    hv g (finProdFinEquiv (p, j))
  have hto : ∀ d, (cutSmash n (FinPtd.ofGamma.{0}.obj k)).map act.op
      (finProdFinEquiv (p, DeltaN.cellEquiv _ d)) = some (finProdFinEquiv (p, j)) := fun d => by
    refine (cutSmash_map_finProdFinEquiv n k act.op p (DeltaN.cellEquiv _ d)).trans ?_
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1
      (DeltaN.cut_map_ne_none_of_isActive (fun _ => ⟨rfl, rfl⟩ : DeltaN.IsActive act)
        (DeltaN.cellEquiv _ d))
    have h3 : ((DeltaN.cut.{0} n).obj (op (DeltaN.corolla.{0} n))).card = 1 :=
      DeltaN.numCells_corolla.{0} n
    have hjj : j' = j := Fin.ext
      ((Nat.lt_one_iff.1 (j'.2.trans_eq h3)).trans (Nat.lt_one_iff.1 (j.2.trans_eq h3)).symm)
    exact hjj ▸ congrArg (Option.map _) hj'
  have hne : finProdFinEquiv (p, DeltaN.cellEquiv _ d₁) ≠
      finProdFinEquiv (p, DeltaN.cellEquiv _ d₂) := fun h => hd
    ((DeltaN.cellEquiv _).injective (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  have hsum : w (finProdFinEquiv (p, DeltaN.cellEquiv _ d₁)) +
      w (finProdFinEquiv (p, DeltaN.cellEquiv _ d₂)) ≤
      SumFam.push ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map act.op) w
        (finProdFinEquiv (p, j)) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ
      {finProdFinEquiv (p, DeltaN.cellEquiv _ d₁), finProdFinEquiv (p, DeltaN.cellEquiv _ d₂)}))
    refine ((Finset.sum_pair hne).trans ?_).symm
    exact congrArg₂ (· + ·) (if_pos (hto d₁)) (if_pos (hto d₂))
  rw [hval d₁ (Or.inl rfl), hval d₂ (Or.inr rfl)] at hsum
  exact Nat.le_zero.1 (Nat.le_of_add_le_add_left ((hsum.trans hle).trans (Nat.add_zero _).ge))

/-- A morphism from the corolla that is degenerate in one coordinate pushes every family to
`0`. -/
theorem map_eq_zero_of_degenerate (ξ : DeltaN.corolla.{0} n ⟶ DeltaN.of I) (i : Fin n)
    (hi : (ξ i).toOrderHom (0 : Fin 2) = (ξ i).toOrderHom (1 : Fin 2))
    (x : Fin (shapeCard n k I) → ℕ)
    (l : Fin ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).obj (op (DeltaN.corolla.{0} n))).card) :
    SumFam.push ((cutSmash n (FinPtd.ofGamma.{0}.obj k)).map ξ.op) x l = 0 := by
  refine Finset.sum_eq_zero fun a _ => if_neg fun h => ?_
  obtain ⟨⟨p, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨y, hy, -⟩ :=
    Option.map_eq_some_iff.1 ((cutSmash_map_finProdFinEquiv n k ξ.op p c).symm.trans h)
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv I).surjective c
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (DeltaN.corolla.{0} n).shape).surjective y
  have := (DeltaN.cut_map_eq_some_iff ξ c d).1 hy i
  have h0 : d i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [h0] at this
  exact Nat.not_succ_le_self _ ((this.2.trans (congrArg Fin.val hi).ge).trans this.1)

include hv hin in
/-- The values at the cellular morphisms are pushforwards of the value at the identity. -/
theorem eq_map_of_cellular {X : DeltaN.{0} n} (c : X ⟶ DeltaN.of I) (hc : DeltaN.IsCellular c) :
    v (overObj c) = (shapeOrder n k).map c.op (v (overObj (𝟙 (DeltaN.of.{0} I)))) := by
  let x := v (overObj (𝟙 (DeltaN.of.{0} I)))
  refine shapeOrder_ext n k X.shape fun d => ?_
  let f : overObj c ⟶ overObj (DeltaN.cellHom.{0} X.shape d ≫ c) :=
    (Over.homMk (DeltaN.cellHom.{0} X.shape d) rfl :
      Over.mk (DeltaN.cellHom.{0} X.shape d ≫ c) ⟶ Over.mk c).op
  refine (hin f (DeltaN.isInert_cellHom _ d)).trans (Eq.trans ?_
    (OrderedElements.map_map_apply (shapeOrder n k) c.op (DeltaN.cellHom.{0} X.shape d).op x).symm)
  let ξ : DeltaN.corolla.{0} n ⟶ DeltaN.of I := DeltaN.cellHom.{0} X.shape d ≫ c
  change v (overObj ξ) = (shapeOrder n k).map ξ.op x
  by_cases hdeg : ∃ i, (ξ i).toOrderHom (0 : Fin 2) = (ξ i).toOrderHom (1 : Fin 2)
  · obtain ⟨i, hi⟩ := hdeg
    exact funext fun l => (eq_zero_of_degenerate hv hin ξ i hi l).trans
      (map_eq_zero_of_degenerate ξ i hi x l).symm
  · let g : overObj (𝟙 (DeltaN.of.{0} I)) ⟶ overObj ξ :=
      (Over.homMk ξ (Category.comp_id _) : Over.mk ξ ⟶ Over.mk (𝟙 (DeltaN.of.{0} I))).op
    refine (hin g fun i y => ?_).symm
    change Fin 2 at y
    have h1 : ((ξ i).toOrderHom (0 : Fin 2) : ℕ) ≤ (ξ i).toOrderHom (1 : Fin 2) :=
      (ξ i).toOrderHom.monotone (Fin.zero_le _)
    have h2 : ((ξ i).toOrderHom (1 : Fin 2) : ℕ) ≤ (ξ i).toOrderHom (0 : Fin 2) + 1 :=
      hc i (d i)
    have h3 : ((ξ i).toOrderHom (0 : Fin 2) : ℕ) ≠ (ξ i).toOrderHom (1 : Fin 2) := fun h =>
      hdeg ⟨i, Fin.ext h⟩
    change ((ξ i).toOrderHom y : ℕ) = ((ξ i).toOrderHom (0 : Fin 2) : ℕ) + y
    fin_cases y
    · rfl
    · change ((ξ i).toOrderHom (1 : Fin 2) : ℕ) = ((ξ i).toOrderHom (0 : Fin 2) : ℕ) + 1
      omega

/-- Every composite algebra is the algebra of the pushforwards of its value at the identity. -/
theorem exists_eq_orderedShapeAlg (M : NDelta.over.{0} I ⟶ nerve (OrderedElements (shapeOrder n k)))
    (hM : DeltaAlg.IsComposite (shapeOrderProj n k) I M) :
    ∃ x, M = orderedShapeAlg k x := by
  obtain ⟨-, -, hA, hcomp⟩ := hM
  obtain ⟨Φ, rfl⟩ : ∃ Φ : (Over (DeltaN.of.{0} I))ᵒᵖ ⥤ OrderedElements (shapeOrder n k),
      M = nerveMap Φ := ⟨_, (nerveMap_functorOfNerveMap M).symm⟩
  obtain ⟨v, hv, rfl⟩ := OrderedElements.exists_eq_lift _ _ Φ
    (eq_of_nerveMap_eq ((nerveMap_comp' _ _).trans hA.1) :
      Φ ⋙ OrderedElements.π (shapeOrder n k) = (Over.forget (DeltaN.of.{0} I)).op)
  have hin : ∀ {a b : (Over (DeltaN.of.{0} I))ᵒᵖ} (f : a ⟶ b), DeltaN.IsInert f.unop.left →
      (shapeOrder n k).map f.unop.left.op (v a) = v b := fun f hf => by
    have := hA.2 (ComposableArrows.mk₁ f) (isCoCartesianEdge_nerveMap_over_forget_op _ f) hf
    rw [nerveMap_app_mk₁] at this
    exact (OrderedElements.isCoCartesianEdge_iff _ _).1 this
  let x := v (overObj (𝟙 (DeltaN.of.{0} I)))
  have h' : ∀ {a b : (Over (DeltaN.of.{0} I))ᵒᵖ} (f : a ⟶ b),
      (shapeOrder n k).map f.unop.left.op ((shapeOrder n k).map a.unop.hom.op x) ≤
        (shapeOrder n k).map b.unop.hom.op x := fun {a b} f => by
    refine le_of_eq ((OrderedElements.map_map_apply _ _ _ _).trans ?_)
    rw [← op_comp, Over.w]
  refine ⟨x, congrArg nerveMap (OrderedElements.lift_congr _ (h' := fun f => h' f) ?_)⟩
  funext a
  refine shapeOrder_ext n k a.unop.left.shape fun d => ?_
  let f : a ⟶ overObj (DeltaN.cellHom.{0} a.unop.left.shape d ≫ a.unop.hom) :=
    (Over.homMk (DeltaN.cellHom.{0} a.unop.left.shape d) rfl :
      Over.mk (DeltaN.cellHom.{0} a.unop.left.shape d ≫ a.unop.hom) ⟶ a.unop).op
  refine (hin f (DeltaN.isInert_cellHom _ d)).trans (Eq.trans ?_
    (OrderedElements.map_map_apply (shapeOrder n k) a.unop.hom.op
      (DeltaN.cellHom.{0} a.unop.left.shape d).op x).symm)
  let ξ : DeltaN.corolla.{0} n ⟶ DeltaN.of I :=
    DeltaN.cellHom.{0} a.unop.left.shape d ≫ a.unop.hom
  change v (overObj ξ) = (shapeOrder n k).map ξ.op x
  refine le_antisymm ?_ (hv (Over.homMk ξ (Category.comp_id _) :
    Over.mk ξ ⟶ Over.mk (𝟙 (DeltaN.of.{0} I))).op)
  obtain ⟨G, h, y, h1, h2, h0, hcol⟩ := hcomp ξ
  obtain ⟨hy, hs⟩ := hcol
  have hlub := (OrderedElements.isColimitCocone_fibre_iff _ h y hy).1 ⟨hy, hs⟩
  let Φ := OrderedElements.lift (shapeOrder n k) (Over.forget (DeltaN.of.{0} I)).op v
    fun f => hv f
  have hyv : y.1 = nerveEquiv.symm (Φ.obj (DeltaN.ActCell.cocone ξ).pt) := by
    have e : (ι₁ ≫ h) ≫ (deltaUnderlying n (shapeOrderProj n k)).ι =
        ι₁ ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ nerveMap Φ := by
      rw [Category.assoc, ← h0, ← Category.assoc, ι₁_whiskerLeft_δ_zero, Category.assoc, h1]
    rw [hy, ι₁_nerveCocone_assoc, const_comp] at e
    have e' := congrArg (fun φ : nerve (DeltaN.ActCell ξ)ᵒᵖ ⟶
      nerve (OrderedElements (shapeOrder n k)) => φ.app (op ⦋0⦌)
        (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ)))) e
    exact ((const_app_vertex _ _).symm.trans e').trans (nerveMap_app_mk₀ _ _)
  have hb : ∀ b : (DeltaN.ActCell ξ)ᵒᵖ,
      OrderedElements.fibreVal _ ((ι₀ ≫ h).app _ (nerveEquiv.symm b)) =
        (shapeOrder n k).map ξ.op x := fun b => by
    obtain ⟨e₀, e₁, φ, hφ⟩ := ComposableArrows.mk₁_surjective
      (yonedaEquiv (CartesianMonoidalCategory.lift (const (nerveEquiv.symm b)) (𝟙 Δ[1]) ≫
        (_ ◁ stdSimplex.δ 2) ≫ G))
    obtain ⟨hco, hact⟩ := h2 (nerveEquiv.symm b)
    replace hco := (congrArg (IsCoCartesianEdge (shapeOrderProj n k)) hφ).mp hco
    replace hact := (congrArg (fun e => NDelta.IsActiveEdge ((shapeOrderProj n k).app _ e)) hφ).mp
      hact
    have hsrc : (nerve (OrderedElements (shapeOrder n k))).δ 1 (ComposableArrows.mk₁ φ) =
        nerveEquiv.symm (Φ.obj (op (Over.mk b.unop.cell))) := by
      refine (congrArg ((nerve _).δ 1) hφ.symm).trans ((δ_one_component _ _).trans ?_)
      rw [← Category.assoc, ι₀_whiskerLeft_δ_two, Category.assoc, h1, ι₀_nerveCocone_assoc]
      exact (congrArg ((nerveMap Φ).app (op ⦋0⦌))
        (nerveMap_app_mk₀ (DeltaN.ActCell.toOver ξ).op b)).trans (nerveMap_app_mk₀ _ _)
    have htgt : (nerve (OrderedElements (shapeOrder n k))).δ 0 (ComposableArrows.mk₁ φ) =
        nerveEquiv.symm (⟨op (DeltaN.corolla.{0} n),
          OrderedElements.fibreVal _ ((ι₀ ≫ h).app _ (nerveEquiv.symm b))⟩ :
            OrderedElements (shapeOrder n k)) := by
      refine (congrArg ((nerve _).δ 0) hφ.symm).trans ((δ_zero_component _ _).trans ?_)
      rw [← Category.assoc, ← ι₀_whiskerLeft_δ_zero, Category.assoc, h0, ← Category.assoc]
      exact OrderedElements.eq_mk_fibreVal _ _
    obtain rfl := congrArg (fun z : (nerve (OrderedElements (shapeOrder n k))) _⦋0⦌ =>
      z.obj 0) hsrc
    obtain rfl := congrArg (fun z : (nerve (OrderedElements (shapeOrder n k))) _⦋0⦌ =>
      z.obj 0) htgt
    refine ((OrderedElements.isCoCartesianEdge_iff _ _).1 hco).symm.trans ?_
    have hbase : φ.1 = b.unop.act.op :=
      Quiver.Hom.unop_inj (active_corolla_hom_ext hact b.unop.2.1)
    change (shapeOrder n k).map φ.1 (v (overObj b.unop.cell)) = _
    rw [hbase, eq_map_of_cellular hv hin b.unop.cell b.unop.2.2.1]
    refine (OrderedElements.map_map_apply _ _ _ _).trans ?_
    exact congrArg (fun g : op (DeltaN.of.{0} I) ⟶ op (DeltaN.corolla.{0} n) =>
      (shapeOrder n k).map g x) (congrArg Quiver.Hom.op b.unop.fac)
  have key := hlub ((shapeOrder n k).map ξ.op x) fun b => (hb b).le
  rw [OrderedElements.fibreVal_eq _ (x := y) hyv] at key
  exact key

end LabFam

end InfinityCat
