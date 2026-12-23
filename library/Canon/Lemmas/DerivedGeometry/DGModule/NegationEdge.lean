import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Negation in the homotopy category of modules

The edge of negation of a module is the edge of the negative of its identity chain map.  So an
endomorphism of a module is homotopic to negation exactly when it is minus the identity in the
homotopy category of modules over the algebra.

## Main results

* `DerivedGeometry.negEdge_eq_chainMapEdge`;
* `DerivedGeometry.isNegationEdge_iff_homMk`, `DerivedGeometry.isNegationEdge_iff`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat SSet DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The negative of the identity cycle. -/
abbrev negIdCycle {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (P : SemifreeModule R.1.obj) :
    DGModule.homCycles P.toDGModule P.toDGModule 0 :=
  -homCycleOfHom (𝟙 P.toDGModule)

/-- Negation of one module is the edge of the negative of its identity. -/
theorem negEdge_eq_chainMapEdge (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (P : SemifreeModule R.1.obj) :
    SemifreeTuple.negEdge ⟨R, FinPtd.of 1, fun _ => P⟩ =
      (chainMapEdge (R := R) (negIdCycle P)).edge.1.1 := by
  let X : SemifreeTuple k := ⟨R, FinPtd.of 1, fun _ => P⟩
  have h : X.negHom = (constantFormsFunctor R).map (chainMapHom (negIdCycle P)) := by
    refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    refine SemifreeTuple.hom_ext_constants
      (levelExtension_algHom (chainMapHom (negIdCycle P)) n).symm
      (levelExtension_indexHom (chainMapHom (negIdCycle P)) n).symm ?_
    refine Eq.trans ?_ (constants_levelExtension (chainMapHom (negIdCycle P)) n).symm
    refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_
    refine (SemifreeTuple.constants_comp_maps (X := X) (X.negLevel n) j x).trans ?_
    change -(P.toBaseChange _ (x j).val) =
      ((Koszul.crossing _ _ _).negOnePow : ℤ) • P.toBaseChange _ (-(x j).val)
    rw [show Koszul.crossing (chainMapHom (negIdCycle P)).1.indexHom _ _ = 0 from
      Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
    exact (map_neg (P.toBaseChange ((constIncl R.1).app n).hom) (x j).val).symm
  change (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ X.negHom) =
    (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (chainMapHom (negIdCycle P)) ⋙ constantFormsFunctor R)
  refine congrArg _ ?_
  exact ComposableArrows.ext₁ rfl rfl
    (h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A triangle of modules over `R` with two edges between single modules is one of single
modules. -/
theorem mem_underlying_of_faces {v : (DGAlgebra k) _⦋0⦌} {σ : (Mod v : SSet.{u + 1}) _⦋2⦌}
    (h₂ : (Mod v : SSet.{u + 1}).δ 2 σ ∈ (underlying (modProj v)).obj _)
    (h₀ : (Mod v : SSet.{u + 1}).δ 0 σ ∈ (underlying (modProj v)).obj _) :
    σ ∈ (underlying (modProj v)).obj _ := by
  let pr := (modProj v).app (op ⦋2⦌) σ
  let c := (NFin.{u + 1}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (NFin.pt.{u + 1} 1)
  suffices hc : pr = c from
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const ⦋2⦌ ⦋0⦌ 0, hc.symm⟩
  have key : ∀ j : Fin 3, (Mod v : SSet.{u + 1}).δ j σ ∈ (underlying (modProj v)).obj _ →
      (nerve FinPtd.{u + 1}).δ j pr = (nerve FinPtd.{u + 1}).δ j c := fun j hj => by
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hj
    refine ((SSet.δ_naturality_apply (modProj v) j σ).symm.trans hg.symm).trans ?_
    refine Eq.trans ?_ (Functor.map_comp_apply (NFin.{u + 1}) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
      (SimplexCategory.δ j).op _)
    exact congrArg (fun f => (NFin.{u + 1}).map f (NFin.pt.{u + 1} 1))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have k₂ := key 2 h₂
  have k₀ := key 0 h₀
  have k₂' := (nerve.δ₂_two pr).symm.trans (k₂.trans (nerve.δ₂_two c))
  have k₀' := (nerve.δ₂_zero pr).symm.trans (k₀.trans (nerve.δ₂_zero c))
  exact ComposableArrows.ext₂_of_arrow
    (ComposableArrows.arrowEquiv.symm.injective (by simp; exact k₂'))
    (ComposableArrows.arrowEquiv.symm.injective (by simp; exact k₀'))

/-- An endomorphism of a module is homotopic to negation exactly when its class in the homotopy
category is that of the negative of the identity. -/
theorem isNegationEdge_iff_homMk {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P : SemifreeModule R.1.obj} (e : SSet.Edge (moduleObject R P) (moduleObject R P)) :
    Prestack.IsNegationEdge (algebraVertex R) (moduleObject R P).1.1 e.edge.1.1 ↔
      (Truncated.HomotopyCategory.homMk e.toTruncated :
        (hoObj (moduleObject R P) : hoFunctor.obj (moduleCategory R)) ⟶
          hoObj (moduleObject R P)) =
        Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) (negIdCycle P)).toTruncated := by
  have := quasicategory_moduleCategory R
  have hn : SemifreeTuple.negEdge ((moduleObject R P).1.1.obj ⟨⟨0⟩⟩) =
      (chainMapEdge (R := R) (negIdCycle P)).edge.1.1 := negEdge_eq_chainMapEdge R P
  constructor
  · rintro ⟨σ, hσ, h₂, h₁, h₀⟩
    let s : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋2⦌ := ⟨σ, hσ⟩
    have e₂ : (Mod (algebraVertex R) : SSet.{u + 1}).δ 2 s = e.edge.1 := Subtype.ext h₂
    have e₀ : (Mod (algebraVertex R) : SSet.{u + 1}).δ 0 s =
      (SSet.Edge.id (moduleObject R P)).edge.1 := Subtype.ext h₀
    have hs : s ∈ (underlying (modProj (algebraVertex R))).obj _ :=
      mem_underlying_of_faces (e₂ ▸ e.edge.2) (e₀ ▸ (SSet.Edge.id (moduleObject R P)).edge.2)
    let c : SSet.Edge.CompStruct e (SSet.Edge.id _) (chainMapEdge (R := R) (negIdCycle P)) :=
      SSet.Edge.CompStruct.mk (⟨s, hs⟩ : (moduleCategory R) _⦋2⦌) (Subtype.ext e₂) (Subtype.ext e₀)
        (Subtype.ext (Subtype.ext (h₁.trans hn)))
    exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).symm.trans
        ((TwoCells.nonempty_compStruct_iff e (SSet.Edge.id _) _).1 ⟨c⟩)
  · intro h
    obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e (SSet.Edge.id _)
      (chainMapEdge (R := R) (negIdCycle P))).2
      (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        (Category.comp_id _)).trans h)
    exact ⟨c.simplex.1.1, c.simplex.1.2, congrArg (fun z => z.1.1) c.d₂,
      (congrArg (fun z => z.1.1) c.d₁).trans hn.symm, congrArg (fun z => z.1.1) c.d₀⟩

variable [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]

/-- The class of the negative of the identity is minus the identity. -/
theorem homMk_negIdCycle (P : SemifreeModule R.1.obj) :
    (Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) (negIdCycle P)).toTruncated :
      (hoObj (moduleObject R P) : hoFunctor.obj (moduleCategory R)) ⟶ hoObj (moduleObject R P)) =
        -𝟙 (hoObj (moduleObject R P) : hoFunctor.obj (moduleCategory R)) := by
  refine Eq.trans ?_ ((map_neg (hoHomEquiv (R := R) (P := P) (Q := P)) (homId P.toDGModule)).trans
    (congrArg Neg.neg hoClass_homId))
  exact congrArg (hoClass (R := R)) (congrArg homClass (Subtype.ext rfl) :
    homClass (negIdCycle P) = -homId P.toDGModule)

/-- An endomorphism is homotopic to negation exactly when it is minus the identity in the homotopy
category. -/
theorem isNegationEdge_iff {x : (moduleCategory R) _⦋0⦌} (e : SSet.Edge x x) :
    Prestack.IsNegationEdge (algebraVertex R) x.1.1 e.edge.1.1 ↔
      (Truncated.HomotopyCategory.homMk e.toTruncated :
        (hoObj x : hoFunctor.obj (moduleCategory R)) ⟶ hoObj x) =
        -𝟙 (hoObj x : hoFunctor.obj (moduleCategory R)) := by
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  rw [← homMk_negIdCycle P]
  exact isNegationEdge_iff_homMk e

end DerivedGeometry

end
