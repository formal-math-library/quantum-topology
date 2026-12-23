/-
The map to presentable linear categories of coherent functors on a topological category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.LinearData
import Canon.Bridge.Proofs.FactorizationHomology.Extension.SimplexComponents

/-!
# From coherent functors to a map of simplicial sets

* `LinearData.orderData`: the diagram of presentable linear categories of a simplex of
  one-member families.
* `LinearData.toPrOp`, `LinearData.toUnderlying`: the map from the underlying ∞-category of an
  operadic nerve to that of presentable linear categories, with its value on a simplex.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

/-- Equal functors define equal morphisms of one-member families. -/
theorem ofFunctor_congr {k : Type w} [CommRing k] {A B : Pr.{w, w, w+1} k}
    {F G : A.carrier ⥤ B.carrier}
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G) (e : F = G) :
    PrOp.Fam.Hom.ofFunctor F hF = PrOp.Fam.Hom.ofFunctor G hG := by
  subst e
  rfl

section Unary

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A simplex over the one-point set, as a simplicial functor. -/
def simplexFunctor {n : ℕ} (σ : (underlying (proj U hC) : SSet.{w + 2}) _⦋n⦌) :
    EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin (n + 1))))
      (OperadicNerve.Fam U hC) :=
  σ.1

/-- The simplices over the one-point set are simplices of one-member families. -/
theorem isUnarySimplex_simplexFunctor {n : ℕ}
    (σ : (underlying (proj U hC) : SSet.{w + 2}) _⦋n⦌) :
    IsUnarySimplex (simplexFunctor σ) := by
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 σ.2
  obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
  have h : CoherentNerve.toNerveApp (Fam.isConstantOnEdges_indexFunctor U hC) n
      (simplexFunctor σ) = (CategoryTheory.Functor.const _).obj (FinPtd.of 1) := by
    exact hf.symm
  refine ⟨fun i => ?_, fun {i j} hij l => ?_⟩
  · exact congrArg (fun G : ComposableArrows FinPtd.{w + 2} n => (G.obj i.as.down).card) h
  · exact map_ne_none_of_eq_const h (homOfLE (show i.down ≤ j.down from hij)) l

end Unary

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (L : LinearData k C hC) {J : Type (w + 1)} [LinearOrder J]
  {S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC)}
  (hS : IsUnarySimplex S)

namespace LinearData

/-- The diagram of a simplex of one-member families. -/
@[implicit_reducible] def orderData : OrderData k J where
  obj i := single (L.value (hS.vertexMember ⟨i⟩))
  map h := PrOp.Fam.Hom.ofFunctor (L.fn (hS.edgeComponent h)) (L.good _)
  cell h h' := compCell (L.good _) (L.good _) (L.good _) (L.triangleIso (hS.triangleClass h h'))
  map_refl i := (ofFunctor_congr (L.good _) ⟨inferInstance, inferInstance, inferInstance⟩
    ((L.fn_congr (hS.edgeComponent_refl i)).trans (L.fn_id _))).trans
      (PrOp.Fam.Hom.ofFunctor_id _)
  cell_refl_left {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i i le_rfl ≫ CoherentNerve.edgePath i j h := by
      rw [CoherentNerve.edgePath_self, Category.id_comp]
    have he : hS.edgeComponent h = hS.edgeComponent (le_refl i) ≫ hS.edgeComponent h := by
      rw [hS.edgeComponent_refl, Category.id_comp]
    have e' : L.fn (hS.edgeComponent h) =
        L.fn (hS.edgeComponent (le_refl i)) ⋙ L.fn (hS.edgeComponent h) := by
      rw [L.fn_congr (hS.edgeComponent_refl i), L.fn_id]
      rfl
    exact compCell_eq_eqToHom _ _ _ _ _ e' (L.triangleIso_unit_left (hS.edgeComponent_refl i) he
      (hS.triangleClass_of_eq (le_refl i) h hp he) e')
  cell_refl_right {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i j h ≫ CoherentNerve.edgePath j j le_rfl := by
      rw [CoherentNerve.edgePath_self, Category.comp_id]
    have he : hS.edgeComponent h = hS.edgeComponent h ≫ hS.edgeComponent (le_refl j) := by
      rw [hS.edgeComponent_refl, Category.comp_id]
    have e' : L.fn (hS.edgeComponent h) =
        L.fn (hS.edgeComponent h) ⋙ L.fn (hS.edgeComponent (le_refl j)) := by
      rw [L.fn_congr (hS.edgeComponent_refl j), L.fn_id]
      rfl
    exact compCell_eq_eqToHom _ _ _ _ _ e' (L.triangleIso_unit_right (hS.edgeComponent_refl j) he
      (hS.triangleClass_of_eq h (le_refl j) hp he) e')
  cocycle h₁ h₂ h₃ x := funext fun _ =>
    L.triangleIso_cocycle (hS.triangleClass h₁ h₂) (hS.triangleClass h₂ h₃)
      (hS.triangleClass (h₁.trans h₂) h₃) (hS.triangleClass h₁ (h₂.trans h₃))
      (hS.triangleClass_cocycle h₁ h₂ h₃) (x 0)

/-- The diagrams are compatible with monotone maps. -/
theorem orderData_comap {J' : Type (w + 1)} [LinearOrder J'] (f : J' →o J) :
    L.orderData (hS.comap f) = (L.orderData hS).comap f :=
  OrderData.ext_of_tri fun _ _ _ h h' => L.tri_compCell_congr (hS.edgeComponent_comap f h)
    (hS.edgeComponent_comap f h') (hS.edgeComponent_comap f (h.trans h'))
    (hS.triangleClass_comap f h h')

variable {n : ℕ}

/-- The diagram of a simplex over the one-point set. -/
@[implicit_reducible] def simplexData (σ : (underlying (proj U hC) : SSet.{w + 2}) _⦋n⦌) :
    OrderData k (ULift.{w + 1} (Fin (n + 1))) :=
  L.orderData (isUnarySimplex_simplexFunctor σ)

theorem simplexData_map {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (underlying (proj U hC) : SSet.{w + 2}) _⦋n⦌) :
    L.simplexData ((underlying (proj U hC) : SSet.{w + 2}).map g.op σ) =
      (L.simplexData σ).comap g.toOrderHom.uliftMap :=
  L.orderData_comap (isUnarySimplex_simplexFunctor σ) g.toOrderHom.uliftMap

variable (U) in
/-- The map of simplicial sets of coherent functors. -/
def toPrOp : (underlying (proj U hC) : SSet.{w + 2}) ⟶ PrOp.{w} k where
  app d := ↾fun σ => OrderData.toFunctor (L.simplexData (n := d.unop.len) σ)
  naturality d d' g := by
    ext σ
    exact (congrArg OrderData.toFunctor (L.simplexData_map g.unop σ)).trans
      (OrderData.toFunctor_comap _ _)

theorem toPrOp_proj : L.toPrOp U ≫ PrOp.proj k = SSet.const (NFin.pt 1) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine nFin_eq_const (n := d.unop.len) _ (fun i => rfl) fun {i j} f x => ?_
  change ((CoherentNerve.underlying (OrderData.toFunctor
    (L.simplexData (n := d.unop.len) σ))).map
      (CoherentNerve.edgePath (ULift.up i) (ULift.up j) _)).1.1 (some x) ≠ none
  exact fun he => Option.some_ne_none _ ((congrArg (fun φ => φ.1.1 (some x))
    (CellMap.underlying_toFunctor_map (L.simplexData (n := d.unop.len) σ) (i := ULift.up i)
      (j := ULift.up j) (show i ≤ j from leOfHom f)).symm).trans he)

variable (U) in
/-- The map to the underlying ∞-category of presentable linear categories. -/
def toUnderlying :
    (underlying (proj U hC) : SSet.{w + 2}) ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) :=
  SSet.Subcomplex.lift (L.toPrOp U) (range_le_fibre _ _ _ L.toPrOp_proj)

theorem toUnderlying_ι :
    L.toUnderlying U ≫ (underlying (PrOp.proj k)).ι = L.toPrOp U :=
  SSet.Subcomplex.lift_ι _ _

end LinearData

end FactorizationHomology.Bridge

end
