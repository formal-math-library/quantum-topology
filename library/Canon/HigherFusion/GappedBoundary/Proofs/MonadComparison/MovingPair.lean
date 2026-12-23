import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.MovedCell
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingModuleMap
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedModule

/-!
# The cells that move a right module paired with an arrow

A right module paired with the source of an arrow and the module paired with the arrow are compared
at a witness and a step: the cells repeat the last vertex of the module and follow the arrow from
its source to its target there. The values move along the target of the module paired with the
arrow.

## Main results

* `HigherFusion.nonempty_movingCells_pair`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3} (m : rightModuleShape ⟶ X)
  (G : MonoidalCategory.tensorObj X X ⟶ X)

/-- Two vertices of one level, as a vertex of the product. -/
abbrev vertexPair {K : MultiSimplex 3} (a b : (X.obj (op K)) _⦋0⦌) :
    ((MonoidalCategory.tensorObj X X).obj (op K)) _⦋0⦌ :=
  ((a, b) : (X.obj (op K)) _⦋0⦌ × (X.obj (op K)) _⦋0⦌)

/-- The image of two vertices of one level under a product. -/
def pairValue {K : MultiSimplex 3} (a b : (X.obj (op K)) _⦋0⦌) : (X.obj (op K)) _⦋0⦌ :=
  (G.app (op K)).app (op ⦋0⦌) (vertexPair (X := X) a b)

theorem act_pairValue {K K' : MultiSimplex 3} (g : K' ⟶ K) (a b : (X.obj (op K)) _⦋0⦌) :
    act X g (pairValue G a b) = pairValue G (act X g a) (act X g b) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality g.op) (op ⦋0⦌))
    (vertexPair (X := X) a b)).symm

variable (v : (X.obj (op (CobordismProgram.arrowIndex 2))) _⦋0⦌)

/-- The value of a module at a cell, paired with an arrow along a map of indices. -/
def pairCell {K : MultiSimplex 3} (w : (moduleCells {0}ᶜ).obj (op K))
    (t : K ⟶ CobordismProgram.arrowIndex 2) : (X.obj (op K)) _⦋0⦌ :=
  pairValue G ((m.app (op K)).app (op ⦋0⦌) w) (act X t v)

theorem act_pairCell {K K' : MultiSimplex 3} (g : K' ⟶ K) (w : (moduleCells {0}ᶜ).obj (op K))
    (t : K ⟶ CobordismProgram.arrowIndex 2) :
    act X g (pairCell m G v w t) = pairCell m G v ((moduleCells {0}ᶜ).map g.op w) (g ≫ t) :=
  (act_pairValue G g _ _).trans
    (congrArg₂ (pairValue G) (baseValue_map m w g) (act_comp X t g v))

/-- The cells of a module paired along maps of indices that agree. -/
theorem pairCell_congr {K : MultiSimplex 3} {w w' : (moduleCells {0}ᶜ).obj (op K)} (e : w = w')
    {t t' : K ⟶ CobordismProgram.arrowIndex 2}
    (h : ∀ i, (t 0).toOrderHom i = (t' 0).toOrderHom i) :
    pairCell m G v w t = pairCell m G v w' t' := by
  subst e
  refine congrArg (pairCell m G v w) (hom_shift_ext h fun j => ?_)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))

/-- The value of a module paired with an arrow at a cell. -/
theorem lift_collapseModule_app {K : MultiSimplex 3}
    (w : (moduleCells {0}ᶜ).obj (op K)) :
    ((CartesianMonoidalCategory.lift m (collapseModule v) ≫ G).app (op K)).app (op ⦋0⦌) w =
      pairCell m G v w (collapseIndex w) := by
  refine congrArg (pairValue G _) ?_
  refine (congrArg (fun t => (X.obj (op K)).map t (act X (collapseIndex w) v))
    (?_ : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌))).trans
    (ConcreteCategory.congr_hom ((X.obj (op K)).map_id _) _)
  exact Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The value of a module paired with the source of an arrow at a cell. -/
theorem lift_collapseModule_source_app {K : MultiSimplex 3}
    (w : (moduleCells {0}ᶜ).obj (op K)) {t : K ⟶ CobordismProgram.arrowIndex 2}
    (ht : ∀ i, (t 0).toOrderHom i = 0) :
    ((CartesianMonoidalCategory.lift m (collapseModule
        ((X.map (toZero (CobordismProgram.arrowIndex 2)).op).app (op ⦋0⦌)
          ((CobordismProgram.sourceMap X).app (op ⦋0⦌) v))) ≫ G).app (op K)).app (op ⦋0⦌) w =
      pairCell m G v w t := by
  refine (lift_collapseModule_app m G _ w).trans (congrArg (pairValue G _) ?_)
  refine (congrArg (act X (collapseIndex w)) (act_comp X _ _ v)).trans
    ((act_comp X _ _ v).trans (congrArg (act X · v) (hom_shift_ext ?_ ?_)))
  · intro i; exact (ht i).symm
  · intro j; exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))

/-- A map of indices onto the arrow that is given in the first direction. -/
abbrev arrowCollapse {K : MultiSimplex 3} (f : K 0 ⟶ ⦋1⦌) : K ⟶ CobordismProgram.arrowIndex 2 :=
  Fin.cases f fun _ => SimplexCategory.const _ ⦋0⦌ 0

/-- The cell on a witness: the last vertex of the module repeated, where the arrow is followed. -/
def pairTriple (W : (moduleCells {0}ᶜ).obj (op (cubeIndex 2 0 (zeroIndex 1)))) :
    ((X.curry _⦋3⦌).obj (op (arrowIndex 0))) _⦋0⦌ :=
  pairCell m G v
    ((moduleCells {0}ᶜ).map (cubeHom (SimplexCategory.σ (2 : Fin 3)) (𝟙 ⦋0⦌) (𝟙 _)).op W)
    (arrowCollapse (SimplexCategory.Hom.mk (a := ⦋3⦌) (b := ⦋1⦌)
      ⟨![0, 0, 0, 1], by decide⟩))

/-- The cell on a step: the last vertex of the module repeated, where the arrow is followed. -/
def pairSquare (w : (moduleCells {0}ᶜ).obj (op actionIndex)) :
    ((X.curry _⦋2⦌).obj (oneIndex 1)) _⦋0⦌ :=
  pairCell m G v
    ((moduleCells {0}ᶜ).map (cubeHom (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌) (𝟙 _)).op w)
    (arrowCollapse (SimplexCategory.Hom.mk (a := ⦋2⦌) (b := ⦋1⦌) ⟨![0, 0, 1], by decide⟩))

/-- The arrow along which the values move: the target of the module, paired with the arrow. -/
def pairTargetArrow : (X.curry _⦋1⦌).Obj :=
  pairValue G (K := (consFunctor 2).obj (⦋1⦌, zeroIndex 2))
    (act X (toZero _) (targetObject (by simp) m)) (act X (arrowCollapse (𝟙 ⦋1⦌)) v)

/-- Cells restricted twice along maps with equal composites agree. -/
theorem map_map_moduleCells {S : Set (Fin 3)} {K K' K'' L : MultiSimplex 3} (g : K'' ⟶ K')
    (h : K' ⟶ K) (g' : K'' ⟶ L) (h' : L ⟶ K) (e : g ≫ h = g' ≫ h')
    (w : (moduleCells S).obj (op K)) :
    (moduleCells S).map g.op ((moduleCells S).map h.op w) =
      (moduleCells S).map g'.op ((moduleCells S).map h'.op w) :=
  congrArg (fun t => (moduleCells S).map (Quiver.Hom.op t) w) e

/-- Cells restricted three times agree with those restricted twice along an equal composite. -/
theorem map_map_map_moduleCells {S : Set (Fin 3)} {K K' K'' K''' L : MultiSimplex 3}
    (g' : K''' ⟶ L) (h' : L ⟶ K) (g : K''' ⟶ K'') (h : K'' ⟶ K') (k : K' ⟶ K)
    (e : g' ≫ h' = g ≫ h ≫ k) (w : (moduleCells S).obj (op K)) :
    (moduleCells S).map g'.op ((moduleCells S).map h'.op w) =
      (moduleCells S).map g.op ((moduleCells S).map h.op ((moduleCells S).map k.op w)) :=
  congrArg (fun t => (moduleCells S).map (Quiver.Hom.op t) w) e

/-- **The cells that move a module paired with an arrow.** -/
theorem nonempty_movingCells_pair
    (W : rightModuleCells₂.obj (op (biIndex 2 0))) (w : rightModuleCells₂.obj (op (biIndex 1 1)))
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W) :
    let u : X.Obj := (CobordismProgram.sourceMap X).app (op ⦋0⦌) v
    let m₀ : rightModuleShape ⟶ X := CartesianMonoidalCategory.lift m
      (collapseModule ((X.map (toZero (CobordismProgram.arrowIndex 2)).op).app (op ⦋0⦌) u)) ≫ G
    let m₁ : rightModuleShape ⟶ X :=
      CartesianMonoidalCategory.lift m (collapseModule v) ≫ G
    Nonempty (MovingCells ((truncation 2 1).map m₀) ((truncation 2 1).map m₁) W w
      (BarResolution.targetObject (by simp) m₀) (BarResolution.targetObject (by simp) m₁)) := by
  intro u m₀ m₁
  let W' : (moduleCells {0}ᶜ).obj (op (cubeIndex 2 0 (zeroIndex 1))) :=
    (moduleCells {0}ᶜ).map (nestInv 2 0).op W
  let w' : (moduleCells {0}ᶜ).obj (op actionIndex) :=
    (moduleCells {0}ᶜ).map (nestInv 1 1).op w
  have o₀ : w'.1.obj (0 : Fin 2) = 1 :=
    (congrArg (fun u : rightModuleCells₂.obj (op (biIndex 1 0)) => u.1.obj (0 : Fin 2)) e₀).trans
      hW₀
  have o₁ : w'.1.obj (1 : Fin 2) = 2 :=
    (congrArg (fun u : rightModuleCells₂.obj (op (biIndex 1 0)) => u.1.obj (1 : Fin 2)) e₀).trans
      hW₂
  have hc : ∀ {K : MultiSimplex 3} (x : (moduleCells {0}ᶜ).obj (op K)) (i : Fin ((K 0).len + 1)),
      (x.1.obj i = 1 → (moduleCut x).toOrderHom i = 0) ∧
        (x.1.obj i = 2 → (moduleCut x).toOrderHom i = 1) :=
    fun x i => ⟨fun h => if_neg (by rw [h]; decide), fun h => if_pos h⟩
  refine ⟨{ triple := pairTriple m G v W'
            square := pairSquare m G v w'
            arrow := pairTargetArrow m G v
            cellEnd_arrow := fun j => ?_
            triple₃ := ?_, triple₂ := ?_, square₂ := ?_, square₁ := ?_, square₀ := ?_
            row := fun r => ?_ }⟩
  · refine (act_pairValue G _ _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    fin_cases j
    · refine Eq.trans ?_ (congrArg (act X _) (lift_collapseModule_source_app m G v _
        (t := arrowCollapse (SimplexCategory.const _ _ 0)) fun _ => rfl)).symm
      refine Eq.trans ?_ (act_pairValue G _ _ _).symm
      refine congrArg₂ (pairValue G) ?_ ?_
      · exact (act_comp X _ _ _).trans (congrArg (act X · _) (hom_zeroIndex_ext _ _))
      · refine (act_comp X _ _ v).trans (Eq.trans ?_ (act_comp X _ _ v).symm)
        refine congrArg (act X · v) (hom_shift_ext ?_ ?_)
        · intro i; fin_cases i; rfl
        · intro j; exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    · refine Eq.trans ?_ (congrArg (act X _) (lift_collapseModule_app m G v _)).symm
      refine Eq.trans ?_ (act_pairValue G _ _ _).symm
      refine congrArg₂ (pairValue G) ?_ ?_
      · exact (act_comp X _ _ _).trans (congrArg (act X · _) (hom_zeroIndex_ext _ _))
      · refine (act_comp X _ _ v).trans (Eq.trans ?_ (act_comp X _ _ v).symm)
        refine congrArg (act X · v) (hom_shift_ext ?_ ?_)
        · intro i; fin_cases i
          rfl
        · intro j; exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  · refine (act_pairCell m G v _ _ _).trans (Eq.trans ?_ ((cubeValue_truncation m₀ W).trans
      (lift_collapseModule_source_app m G v W'
        (t := arrowCollapse (SimplexCategory.const _ _ 0)) fun _ => rfl)).symm)
    refine pairCell_congr m G v ((map_map_moduleCells _ _ (𝟙 _) (𝟙 _)
      (hom_shift_ext (fun i => by fin_cases i <;> rfl) fun j => by fin_cases j <;> rfl) W').trans
        rfl) fun i => ?_
    fin_cases i <;> rfl
  · refine (act_pairCell m G v _ _ _).trans (Eq.trans ?_ ((cubeValue_truncation m₁ W).trans
      (lift_collapseModule_app m G v W')).symm)
    refine pairCell_congr m G v ((map_map_moduleCells _ _ (𝟙 _) (𝟙 _)
      (hom_shift_ext (fun i => by fin_cases i <;> rfl) fun j => by fin_cases j <;> rfl) W').trans
        rfl) fun i => ?_
    fin_cases i
    · exact ((hc W' _).1 hW₀).symm
    · exact ((hc W' _).1 hW₁).symm
    · exact ((hc W' _).2 hW₂).symm
  · refine (act_pairCell m G v _ _ _).trans (Eq.trans ?_ ((cubeValue_truncation m₀ w).trans
      (lift_collapseModule_source_app m G v w'
        (t := arrowCollapse (SimplexCategory.const _ _ 0)) fun _ => rfl)).symm)
    refine pairCell_congr m G v ((map_map_moduleCells _ _ (𝟙 _) (𝟙 _)
      (hom_shift_ext (fun i => by fin_cases i <;> rfl) fun j => by fin_cases j <;> rfl) w').trans
        rfl) fun i => ?_
    fin_cases i <;> rfl
  · refine (act_pairCell m G v _ _ _).trans (Eq.trans ?_ ((cubeValue_truncation m₁ w).trans
      (lift_collapseModule_app m G v w')).symm)
    refine pairCell_congr m G v ((map_map_moduleCells _ _ (𝟙 _) (𝟙 _)
      (hom_shift_ext (fun i => by fin_cases i <;> rfl) fun j => by fin_cases j <;> rfl) w').trans
        rfl) fun i => ?_
    fin_cases i
    · exact ((hc w' _).1 o₀).symm
    · exact ((hc w' _).2 o₁).symm
  · refine (act_pairCell m G v _ _ _).trans (Eq.trans ?_ (act_pairValue G _ _ _).symm)
    refine congrArg₂ (pairValue G) ?_ ?_
    · refine ((baseValue_eq_degenerateAt (m := op ⦋0⦌) (by simp) m _ fun i => ?_).trans
        (degenerateAt_zero _ _ _)).trans (Eq.trans ?_ (act_comp X _ _ _).symm)
      · fin_cases i <;> exact o₁
      · exact congrArg (act X · _) (hom_zeroIndex_ext _ _)
    · refine Eq.trans (congrArg (act X · v) (hom_shift_ext ?_ ?_)) (act_comp X _ _ v).symm
      · intro i; fin_cases i <;> rfl
      · intro j; exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
  · refine (act_pairCell m G v _ _ _).trans (Eq.trans ?_
      ((congrArg _ (act_pairCell m G v _ _ _)).trans (act_pairCell m G v _ _ _)).symm)
    let σ' : consIndex 2 (op (zeroIndex 2)) ⟶ consIndex 1 (op (zeroIndex 2)) :=
      consMap (SimplexCategory.σ (1 : Fin 2)) _
    let p : consIndex 1 (op (zeroIndex 2)) ⟶ actionIndex :=
      indexHom (𝟙 ⦋1⦌) (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) fun _ => 𝟙 ⦋0⦌)
    let q : consIndex 1 (op (zeroIndex 2)) ⟶ cubeIndex 2 0 (zeroIndex 1) :=
      indexHom (SimplexCategory.δ (r.rev.castLE (by decide) : Fin 3))
        (Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌)
    have he : (moduleCells {0}ᶜ).map p.op w' = (moduleCells {0}ᶜ).map q.op W' := Subtype.ext (by
      fin_cases r
      · exact congrArg Subtype.val e₀
      · exact congrArg Subtype.val e₁)
    refine pairCell_congr m G v ((map_map_moduleCells _ _ σ' p ?_ w').trans
      ((congrArg ((moduleCells {0}ᶜ).map σ'.op) he).trans
        (map_map_map_moduleCells σ' q _ _ _ ?_ W'))) fun i => ?_
    · refine hom_shift_ext ?_ ?_
      · intro i; fin_cases r <;> fin_cases i <;> rfl
      · intro j; fin_cases r <;> fin_cases j <;> rfl
    · refine hom_shift_ext ?_ ?_
      · intro i; fin_cases r <;> fin_cases i <;> rfl
      · intro j; fin_cases j <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    · fin_cases r <;> fin_cases i <;> rfl

end HigherFusion

end
