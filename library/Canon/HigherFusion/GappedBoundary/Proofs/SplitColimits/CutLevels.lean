/-
The levels that are `1` exactly at `2` may be prescribed.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AppendedVertex
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.Main

/-!
# Prescribing the levels that are `1` exactly at `2`

Restriction to the cells that miss `0` or `2` or have the level `1` exactly at `2` is a fibration
of maps out of the monad with two modules at two levels. So the two modules at two levels can be
chosen with the free right module as their section at these levels.

## Main definitions

* `HigherFusion.SplitColimits.cutShape`: those cells.

## Main results

* `HigherFusion.SplitColimits.exists_levels_cut`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.stdSimplex (objEquiv)
open HigherFusion.BarResolution Canon Canon.MultiSimplicialSpace

namespace HigherFusion.SplitColimits

/-- The cells with levels that miss `0` or `2` or have the level `1` exactly at `2`. -/
def cutCells (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    ((rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape).obj K).Subcomplex where
  obj m := {y | InEnds (K := K.unop) (show (moduleCells Set.univ).obj (op K.unop) from y.2) ∨
    objEquiv y.1.2 = moduleCut (K := K.unop)
      (show (moduleCells Set.univ).obj (op K.unop) from y.2)}
  map _ := fun _ hy => hy

theorem map_mem_cutCells {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') {m : SimplexCategoryᵒᵖ}
    {y : ((rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape).obj K).obj m}
    (hy : y ∈ (cutCells K).obj m) :
    ((rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape).map f).app m y ∈ (cutCells K').obj m := by
  refine hy.imp (fun h => h.map f.unop) fun h => ?_
  refine Eq.trans ?_ ((congrArg (f.unop 0 ≫ ·) h).trans (moduleCut_map _ f.unop).symm)
  rfl

/-- Those cells, as a shape. -/
def cutShape : MultiSimplicialSpace.{0} 3 where
  obj K := (cutCells K).toSSet
  map f :=
    { app := fun m => ↾fun y => ⟨((rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape).map f).app m y.1,
        map_mem_cutCells f y.2⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  map_id K := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape).map_id K) m) y.1)
  map_comp f g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape).map_comp f g) m) y.1)

/-- The inclusion of those cells. -/
def cutShapeIncl : cutShape ⟶ rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape where
  app K := (cutCells K).ι
  naturality _ _ _ := rfl

instance : Mono cutShapeIncl :=
  have : ∀ K, Mono (cutShapeIncl.app K) := fun K => inferInstanceAs (Mono (cutCells K).ι)
  NatTrans.mono_of_mono_app _

variable {B : MultiSimplicialSpace.{0} 3} (aL aP : adjunctionShape ⟶ B)

/-- **The two modules at two levels, rigid where the levels are `1` exactly at `2`.** -/
theorem exists_levels_cut (hB : IsInjectivelyFibrant B) (hS : HigherCat.IsNUpleSegal (n := 3) B)
    (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP) :
    ∃ H : rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape ⟶ B,
      (_ ◁ leftModuleIncl) ≫ H =
        CartesianMonoidalCategory.snd _ _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL ∧
      (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP ∧
      levelSection LevelChoice.cut ≫ H =
        moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL := by
  classical
  obtain ⟨H, hl, hr⟩ := exists_levels aL aP hB hS hμ
  let Gf := moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL
  obtain ⟨val, hval, hP, hend⟩ := exists_homotopy_of_inEnds hB hS
    (G := levelSection LevelChoice.cut ≫ H) (G' := Gf)
    fun K w hw => levelSection_cut_eq_of_inEnds hμ hl hr w hw
  let W : MultiSimplicialSpace.{0} 3 := rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape
  let value : ∀ K : (Fin 3 → SimplexCategory)ᵒᵖ, (W.obj K).obj (op ⦋0⦌) → (B.obj K) _⦋1⦌ :=
    fun K y => if InEnds (K := K.unop) (show (moduleCells Set.univ).obj (op K.unop) from y.2)
      then (B.obj K).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ((H.app K).app (op ⦋0⦌) y)
      else val (K := K.unop) y.2
  have hvalue : ∀ {K : (Fin 3 → SimplexCategory)ᵒᵖ} (y : (W.obj K).obj (op ⦋0⦌)),
      y ∈ (cutCells K).obj (op ⦋0⦌) →
        (InEnds (K := K.unop) (show (moduleCells Set.univ).obj (op K.unop) from y.2) →
          value K y =
            (B.obj K).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ((H.app K).app (op ⦋0⦌) y)) ∧
        (objEquiv y.1.2 = moduleCut (K := K.unop)
            (show (moduleCells Set.univ).obj (op K.unop) from y.2) →
          value K y = val (K := K.unop) y.2) := fun {K} y _ => by
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    by_cases hw : InEnds (K := K.unop) (show (moduleCells Set.univ).obj (op K.unop) from y.2)
    · refine (if_pos hw).trans (Eq.trans ?_ (hend _ hw).symm)
      refine congrArg ((B.obj K).map _) (congrArg ((H.app K).app (op ⦋0⦌)) (Prod.ext ?_ rfl))
      exact Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _))
        (objEquiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm))
    · exact if_neg hw
  have hnat : ∀ {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') (y : (W.obj K).obj (op ⦋0⦌)),
      y ∈ (cutCells K).obj (op ⦋0⦌) →
        value K' ((W.map f).app (op ⦋0⦌) y) = (B.map f).app (op ⦋1⦌) (value K y) :=
    fun {K K'} f y hy => by
      rcases hy with h | h
      · rw [(hvalue y (.inl h)).1 h, (hvalue _ (map_mem_cutCells f (Or.inl h))).1 (h.map f.unop)]
        exact (congrArg ((B.obj K').map _) (ConcreteCategory.congr_hom
          (NatTrans.congr_app (H.naturality f) (op ⦋0⦌)) y)).trans
          (NatTrans.naturality_apply (B.map f) _ _).symm
      · rw [(hvalue y (.inr h)).2 h]
        refine ((hvalue _ (map_mem_cutCells f (Or.inr h))).2 ?_).trans
          (hval (K := K.unop) (K' := K'.unop) y.2 f.unop).symm
        refine Eq.trans ?_ ((congrArg (f.unop 0 ≫ ·) h).trans (moduleCut_map _ f.unop).symm)
        rfl
  -- the homotopy on the sub-shape
  let γ : (Canon.mapSpace cutShape B) _⦋1⦌ :=
    { app := fun K =>
        { app := fun m => ↾fun x => (B.obj K).map (objEquiv x.2).op
            (value K ((show ((cutCells K).toSSet).obj m from x.1).1))
          naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun x =>
            congrArg (fun a => a (value K ((show ((cutCells K).toSSet).obj m from x.1).1)))
              ((B.obj K).map_comp (objEquiv x.2).op ψ) }
      naturality := fun K K' f => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
        ((congrArg ((B.obj K').map _)
          (hnat f _ (show ((cutCells K).toSSet).obj m from x.1).2)).trans
          (NatTrans.naturality_apply (B.map f) _ _).symm) }
  have hγ₀ : (Canon.mapSpace cutShape B).δ (1 : Fin 2) γ =
      (Canon.mapSpace.precomp cutShapeIncl B).app (op ⦋0⦌) (Canon.mapSpace.ofHom H) := by
    refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun x => ?_)
    obtain ⟨⟨y, hy⟩, t⟩ := x
    have e : (B.obj K).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (value K y) =
        (H.app K).app (op ⦋0⦌) y := by
      rcases hy with h | h
      · rw [(hvalue y (.inl h)).1 h, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ _) (𝟙 ⦋0⦌)]
        exact ConcreteCategory.congr_hom ((B.obj K).map_id _) _
      · rw [(hvalue y (.inr h)).2 h]
        refine (hP (K := K.unop) y.2).1.trans (congrArg ((H.app K).app (op ⦋0⦌)) (Prod.ext ?_ rfl))
        exact Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _))
          (objEquiv.injective ((Equiv.apply_symm_apply _ _).trans h.symm))
    refine Eq.trans ?_ (NatTrans.naturality_apply (H.app K)
      (SimplexCategory.const m.unop ⦋0⦌ 0).op y).symm
    refine Eq.trans ?_ (congrArg ((B.obj K).map _) e)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    refine congrArg (fun a => (B.obj K).map a (value K y)) (congrArg Quiver.Hom.op ?_)
    exact congrArg₂ (· ≫ ·) (Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) (objEquiv t) _)
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have := Canon.mapSpace.fibration_precomp cutShapeIncl hB
  obtain ⟨L, -, hL⟩ := Canon.exists_lift_edge (Canon.mapSpace.precomp cutShapeIncl B)
    (Canon.mapSpace.ofHom H) 1 γ hγ₀
  obtain ⟨H', hH'⟩ := Canon.mapSpace.ofHom_surjective ((Canon.mapSpace W B).δ (0 : Fin 2) L)
  have key : ∀ {K : (Fin 3 → SimplexCategory)ᵒᵖ} (y : (W.obj K).obj (op ⦋0⦌)),
      y ∈ (cutCells K).obj (op ⦋0⦌) → (H'.app K).app (op ⦋0⦌) y =
        (B.obj K).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (value K y) := fun {K} y hy => by
    let t : (Δ[0] : SSet.{0}) _⦋0⦌ := objEquiv.symm (𝟙 _)
    refine (congrArg (fun φ => (φ.app K).app (op ⦋0⦌) (y, t)) hH').trans ?_
    refine (congrArg (fun φ => (φ.app K).app (op ⦋0⦌)
      ((⟨y, hy⟩ : ((cutCells K).toSSet).obj (op ⦋0⦌)), objEquiv.symm (SimplexCategory.δ 0)))
        hL).trans ?_
    exact congrArg (fun a => (B.obj K).map a (value K y)) (congrArg Quiver.Hom.op
      ((Equiv.apply_symm_apply _ _).trans
        (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
  have hends : ∀ {K : (Fin 3 → SimplexCategory)ᵒᵖ} (y : (W.obj K).obj (op ⦋0⦌)),
      InEnds (K := K.unop) (show (moduleCells Set.univ).obj (op K.unop) from y.2) →
        (H'.app K).app (op ⦋0⦌) y = (H.app K).app (op ⦋0⦌) y := fun {K} y hy => by
    rw [key y (.inl hy), (hvalue y (.inl hy)).1 hy, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ _) (𝟙 ⦋0⦌)]
    exact ConcreteCategory.congr_hom ((B.obj K).map_id _) _
  refine ⟨H', ?_, ?_, discreteShape_hom_ext fun K w => ?_⟩
  · refine Eq.trans (NatTrans.ext (funext fun K => SSet.hom_ext fun m =>
      ConcreteCategory.hom_ext _ _ fun y => ?_)) hl
    exact (NatTrans.naturality_apply ((_ ◁ leftModuleIncl ≫ H').app K)
      (SimplexCategory.const m.unop ⦋0⦌ 0).op y).trans ((congrArg ((B.obj K).map _)
        (hends (((_ ◁ leftModuleIncl).app K).app (op ⦋0⦌) y) (.inr fun i hi =>
          (show (moduleCells {2}ᶜ).obj K from y.2).2 i hi))).trans
          (NatTrans.naturality_apply ((_ ◁ leftModuleIncl ≫ H).app K)
            (SimplexCategory.const m.unop ⦋0⦌ 0).op y).symm)
  · refine Eq.trans (NatTrans.ext (funext fun K => SSet.hom_ext fun m =>
      ConcreteCategory.hom_ext _ _ fun y => ?_)) hr
    exact (NatTrans.naturality_apply ((_ ◁ rightModuleIncl ≫ H').app K)
      (SimplexCategory.const m.unop ⦋0⦌ 0).op y).trans ((congrArg ((B.obj K).map _)
        (hends (((_ ◁ rightModuleIncl).app K).app (op ⦋0⦌) y) (.inl fun i hi =>
          (show (moduleCells {0}ᶜ).obj K from y.2).2 i hi))).trans
          (NatTrans.naturality_apply ((_ ◁ rightModuleIncl ≫ H).app K)
            (SimplexCategory.const m.unop ⦋0⦌ 0).op y).symm)
  · exact (key (levelCell (K := K.unop) (moduleCut (K := K.unop) w) w)
      (.inr (Equiv.apply_symm_apply _ _))).trans
        ((congrArg ((B.obj K).map _) ((hvalue _ (.inr (Equiv.apply_symm_apply _ _))).2
          (Equiv.apply_symm_apply _ _))).trans (hP (K := K.unop) w).2)

end HigherFusion.SplitColimits
