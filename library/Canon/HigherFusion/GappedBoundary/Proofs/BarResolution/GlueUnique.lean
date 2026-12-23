/-
The two modules determine the map out of the monad with two modules up to homotopy.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CutPaths
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.Gluing
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance

/-!
# Uniqueness of gluing

Two maps out of the monad with two modules into an injectively fibrant Segal space that agree on
the cells missing `0` or `2` are homotopic: the constant paths there extend cell by cell.

## Main results

* `HigherFusion.BarResolution.exists_homotopy_of_inEnds`
* `HigherFusion.BarResolution.π₀_mk_ofNatTrans_eq_of_inEnds`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherFusion.Condensation HigherCat

noncomputable section

namespace HigherFusion.BarResolution

variable {B : Canon.MultiSimplicialSpace.{0} 3} (G G' : moduleShape ⟶ B)

/-- The edges from the value of `G` at a cell to that of `G'`. -/
def betweenValues : CellCondition B (op ⦋1⦌) where
  Holds K w p :=
    (B.obj (op K)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op p = (G.app (op K)).app (op ⦋0⦌) w ∧
      (B.obj (op K)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op p = (G'.app (op K)).app (op ⦋0⦌) w
  map _ _ w p f := fun h =>
    ⟨(NatTrans.naturality_apply (B.map f.op) _ p).symm.trans
      ((congrArg ((B.map f.op).app _) h.1).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (G.naturality f.op) (op ⦋0⦌)) w).symm),
    (NatTrans.naturality_apply (B.map f.op) _ p).symm.trans
      ((congrArg ((B.map f.op).app _) h.2).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (G'.naturality f.op) (op ⦋0⦌)) w).symm)⟩

variable {G G'}

/-- **Uniqueness of gluing, relative to the ends.** Maps that agree on the ends are joined by a
natural family of edges which are degenerate on the ends. -/
theorem exists_homotopy_of_inEnds (hB : Canon.IsInjectivelyFibrant B)
    (hS : IsNUpleSegal (n := 3) B)
    (h : ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)), InEnds w →
      (G.app (op K)).app (op ⦋0⦌) w = (G'.app (op K)).app (op ⦋0⦌) w) :
    ∃ val : ∀ ⦃K : Fin 3 → SimplexCategory⦄, (moduleCells Set.univ).obj (op K) →
        (B.obj (op K)) _⦋1⦌,
      (∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
        (f : K' ⟶ K), act B f (val w) = val ((moduleCells Set.univ).map f.op w)) ∧
      (∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K)),
        (betweenValues G G').Holds w (val w)) ∧
      ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)), InEnds w →
        val w = (B.obj (op K)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((G.app (op K)).app (op ⦋0⦌) w) := by
  have hfill : (betweenValues G G').Fills := fun {k} σ e he hP => by
    obtain ⟨p, hp, hp'⟩ := exists_cut_path (L := BarIndex.lastLength σ)
      ![(G.app _).app (op ⦋0⦌) (cutCellAt σ), (G'.app _).app (op ⦋0⦌) (cutCellAt σ)] e he
      (fun K g hg i => by
        fin_cases i
        · exact (hP g hg).1.trans (ConcreteCategory.congr_hom
            (NatTrans.congr_app (G.naturality g.op) (op ⦋0⦌)) _)
        · exact (hP g hg).2.trans (ConcreteCategory.congr_hom
            (NatTrans.congr_app (G'.naturality g.op) (op ⦋0⦌)) _))
      hB hS (Nat.le_add_left 2 _)
    exact ⟨p, ⟨hp 0, hp 1⟩, hp'⟩
  obtain ⟨val, hval, hP, hend⟩ := exists_natural_values (P := betweenValues G G')
    (g₀ := fun K w _ => (B.obj (op K)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      ((G.app (op K)).app (op ⦋0⦌) w)) hfill
    (fun K K' w hw f => (NatTrans.naturality_apply (B.map f.op) _ _).trans
      (congrArg ((B.obj (op K')).map _) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (G.naturality f.op) (op ⦋0⦌)) w).symm))
    (fun K w hw => by
      have : ∀ i : Fin 2, (B.obj (op K)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
          ((B.obj (op K)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            ((G.app (op K)).app (op ⦋0⦌) w)) = (G.app (op K)).app (op ⦋0⦌) w := fun i => by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ _) (𝟙 ⦋0⦌)]
        exact ConcreteCategory.congr_hom ((B.obj (op K)).map_id _) _
      exact ⟨this 0, (this 1).trans (h w hw)⟩)
  exact ⟨val, hval, hP, hend⟩

/-- **Uniqueness of gluing.** -/
theorem π₀_mk_ofNatTrans_eq_of_inEnds (hB : Canon.IsInjectivelyFibrant B)
    (hS : IsNUpleSegal (n := 3) B)
    (h : ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)), InEnds w →
      (G.app (op K)).app (op ⦋0⦌) w = (G'.app (op K)).app (op ⦋0⦌) w) :
    SSet.π₀.mk (coherentNat.ofNatTrans G) = SSet.π₀.mk (coherentNat.ofNatTrans G') := by
  obtain ⟨val, hval, hP, -⟩ := exists_homotopy_of_inEnds hB hS h
  let H : (Canon.mapSpace moduleShape B) _⦋1⦌ :=
    { app := fun K =>
        { app := fun m => ↾fun (x : (moduleCells Set.univ).obj K × (Δ[1] : SSet.{0}).obj m) =>
            (B.obj K).map (SSet.stdSimplex.objEquiv x.2).op (val (K := K.unop) x.1)
          naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _
            fun (x : (moduleCells Set.univ).obj K × (Δ[1] : SSet.{0}).obj m) =>
              congrArg (fun a => a (val (K := K.unop) x.1)) ((B.obj K).map_comp
                (SSet.stdSimplex.objEquiv x.2).op ψ) }
      naturality := fun K K' f => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
        fun (x : (moduleCells Set.univ).obj K × (Δ[1] : SSet.{0}).obj m) =>
          ((congrArg ((B.obj K').map _) (hval (K := K.unop) x.1 f.unop)).symm.trans
            (NatTrans.naturality_apply (B.map f) _ _).symm) }
  have hH : ∀ (i : Fin 2) (D : moduleShape ⟶ B),
      (∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)),
        (B.obj (op K)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (val w) =
          (D.app (op K)).app (op ⦋0⦌) w) →
      (Canon.mapSpace moduleShape B).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op H =
        Canon.mapSpace.ofHom D := fun i D hD =>
    NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun (x : (moduleCells Set.univ).obj K × (Δ[0] : SSet.{0}).obj m) => by
        refine Eq.trans ?_ (NatTrans.naturality_apply (D.app K)
          (SimplexCategory.const m.unop ⦋0⦌ 0).op x.1).symm
        refine Eq.trans ?_ (congrArg ((B.obj K).map _) (hD (K := K.unop) x.1))
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        refine congrArg (fun p => (B.obj K).map p (val (K := K.unop) x.1))
          (congrArg Quiver.Hom.op ?_)
        exact congrArg (· ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
          (Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) (SSet.stdSimplex.objEquiv x.2) _))
  have key : SSet.π₀.mk (Canon.mapSpace.ofHom G) = SSet.π₀.mk (Canon.mapSpace.ofHom G') :=
    SSet.π₀.sound (SSet.Edge.mk H
      ((congrArg (fun p : ⦋0⦌ ⟶ ⦋1⦌ => (Canon.mapSpace moduleShape B).map p.op H)
        (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
        (hH 0 G fun K w => (hP w).1))
      ((congrArg (fun p : ⦋0⦌ ⟶ ⦋1⦌ => (Canon.mapSpace moduleShape B).map p.op H)
        (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
        (hH 1 G' fun K w => (hP w).2)))
  have := congrArg (SSet.mapπ₀ (ofMapSpace moduleShape B)) key
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom] at this

end HigherFusion.BarResolution
