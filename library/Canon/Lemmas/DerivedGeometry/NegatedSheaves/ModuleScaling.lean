import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ModuleScalars

/-!
# Multiplication by scalars in the modules over an algebra

The simplices of the modules over an algebra have multiples by scalars at the positions of the ends
of their arrows.  For one module and the scalar minus one this is negation.

## Main definitions and results

* `DerivedGeometry.moduleScaling v`: multiples of the simplices of the modules over `v`.
* `DerivedGeometry.isNegationEdge_iff_scalarMap`: an endomorphism is homotopic to negation exactly
  when it has the class of multiplication by minus one.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
  SatakeTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Scalars for a simplex of the family of modules, on the simplex. -/
theorem yonedaEquiv_symm_scalars {d : SimplexCategoryᵒᵖ} {x : (moduleFamily k).obj d}
    {G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len}
    (hG : G ⋙ ScaledSet.forget k = (moduleFamilyToNFin k).app d x) :
    SSet.yonedaEquiv.symm (show (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}).obj (op d.unop) from
        G) ≫ ScaledSet.toNFin k = SSet.yonedaEquiv.symm x ≫ moduleFamilyToNFin k :=
  (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm hG).trans
    (SSet.yonedaEquiv_symm_comp _ _).symm)

/-- Multiples of the simplices of the family of modules. -/
def moduleFamilyScaling : Scaling k (moduleFamilyToNFin k) where
  scale x G hG := SSet.yonedaEquiv (scaledMap _ _ (yonedaEquiv_symm_scalars hG))
  app_scale x G hG := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (scaledMap_comp_nFin _ _ (yonedaEquiv_symm_scalars hG))).trans ?_)
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg ((moduleFamilyToNFin k).app _)
      (SSet.yonedaEquiv.apply_symm_apply x))
  map_scale {d d'} θ x G hG := by
    let g : Δ[d.unop.len] ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}) :=
      SSet.yonedaEquiv.symm G
    let s : Δ[d.unop.len] ⟶ moduleFamily k := SSet.yonedaEquiv.symm x
    let f : (Δ[d'.unop.len] : SSet.{u + 1}) ⟶ Δ[d.unop.len] := SSet.stdSimplex.map θ.unop
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (scaledMap_congr (f ≫ s) (f ≫ g)
      (by rw [Category.assoc, Category.assoc]
          exact congrArg (f ≫ ·) (yonedaEquiv_symm_scalars hG))
      (yonedaEquiv_symm_scalars (map_forget θ hG)) (SSet.yonedaEquiv.injective ?_)
      (SSet.yonedaEquiv.injective ?_)))
    · exact (NatTrans.naturality_apply (scaledMap s g (yonedaEquiv_symm_scalars hG)) θ _).symm.trans
        rfl
    · exact Eq.trans rfl (SSet.yonedaEquiv.apply_symm_apply _).symm
    · exact Eq.trans rfl (SSet.yonedaEquiv.apply_symm_apply _).symm
  scale_eq_self x G hG h :=
    (scaledMap_app_of_forall _ _ (yonedaEquiv_symm_scalars hG) _ fun {i j} hij => h _).trans
      (SSet.yonedaEquiv.apply_symm_apply x)

/-- Multiples have the same algebras. -/
theorem toAlgebra_scale {d : SimplexCategoryᵒᵖ} (x : (moduleFamily k).obj d)
    (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len) (hG) :
    (moduleFamilyToAlgebra k).app d (moduleFamilyScaling.scale x G hG) =
      (moduleFamilyToAlgebra k).app d x := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (scaledMap_comp_algebra _ _ (yonedaEquiv_symm_scalars hG))).trans ?_)
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg ((moduleFamilyToAlgebra k).app _)
    (SSet.yonedaEquiv.apply_symm_apply x))

/-- **Multiples of the simplices of the modules over an algebra.** -/
def moduleScaling (v : (DGAlgebra k) _⦋0⦌) : Scaling k (modProj v) where
  scale {d} x G hG := ⟨moduleFamilyScaling.scale x.1 G hG,
    (congrArg (· ∈ (Subcomplex.ofSimplex v).obj d) (toAlgebra_scale x.1 G hG)).mpr x.2⟩
  app_scale x G hG := moduleFamilyScaling.app_scale x.1 G hG
  map_scale θ x G hG := Subtype.ext (moduleFamilyScaling.map_scale θ x.1 G hG)
  scale_eq_self x G hG h := Subtype.ext (moduleFamilyScaling.scale_eq_self x.1 G hG h)

/-- Multiplication by minus one is negation. -/
theorem scaleHom_neg_one (X : (moduleTuples k).Obj) :
    scaleHom X (fun _ => -1) = SemifreeTuple.negHom X := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  refine ModuleTuple.Hom.ext rfl rfl fun j x => ?_
  let z : ((SemifreeTuple.level X n).obj j).carrier := (x j).val
  change algebraMap k (SemifreeTuple.level X n).alg.obj.carrier (-1) • z = -z
  rw [map_neg, map_one, neg_one_smul]

/-- The multiple of the identity of a tuple by minus one is the edge of negation. -/
theorem scaledFunctor_eq_negEdge {X : SemifreeTuple k}
    {E : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj}
    {g : ULift.{u} (Fin 2) ⥤ ScaledSet.{u + 1} k} (hE : IsScaledBy E g)
    (h : E = CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙
      ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from X))))
    (hc : ∀ {i j : ULift.{u} (Fin 2)} (hij : i ≤ j), i ≠ j →
      ∀ a : Fin X.index.card, scalarsAt g hij a = -1) :
    scaledFunctor hE = X.negEdge := by
  subst h
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ (scaledFunctor hE)).trans ?_
  change CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ _) =
    CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ X.negHom)
  refine congrArg (fun f => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙
    ComposableArrows.mk₁ f)) ?_
  refine (underlying_scaledFunctor_map hE _).trans ?_
  have h₀ := CoherentNerve.underlying_ofOrderFunctor_map_edgePath (CoherentNerve.down.{u} 1 ⋙
    ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from X))) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  refine (congrArg (· ≫ scaleHom (show (moduleTuples k).Obj from X) _) h₀).trans
    ((Category.id_comp _).trans ?_)
  refine (congrArg (scaleHom (show (moduleTuples k).Obj from X)) (funext fun a => hc _ ?_ a)).trans
    (scaleHom_neg_one X)
  rintro ⟨⟩

/-- The multiple of the identity of a vertex by minus one is the edge of negation. -/
theorem scaleEdge_id_neg_one {v : (DGAlgebra k) _⦋0⦌} (x : (Mod v : SSet.{u + 1}) _⦋0⦌) {p : ℕ}
    (hp : (SemifreeTuple.index (x.1.obj ⟨⟨0⟩⟩)).card = p) :
    ((moduleScaling v).scaleEdge (Edge.id x) (extendScalars fun _ : Fin p => -1)).edge.1 =
      SemifreeTuple.negEdge (x.1.obj ⟨⟨0⟩⟩) := by
  let X : SemifreeTuple k := x.1.obj ⟨⟨0⟩⟩
  have hx : x.1 = tupleVertex X := (tupleVertex_tupleOf x.1).symm
  have hid : (moduleFamily k).σ 0 x.1 = CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙
      ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from X))) := by
    rw [hx]
    exact CoherentNerve.σ_ofNerve_mk₀ (show (moduleTuples k).Obj from X)
  refine scaledFunctor_eq_negEdge (isScaledBy_app _ _ (yonedaEquiv_symm_scalars
    (edgeScalars_forget _ _)) _) ((SSet.yonedaEquiv.apply_symm_apply _).trans hid)
      fun {i j} hij hne a => ?_
  obtain ⟨rfl, rfl⟩ : i = ⟨0⟩ ∧ j = ⟨1⟩ := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    have : i ≤ j := hij
    have : i ≠ j := fun h => hne (congrArg ULift.up h)
    exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩
  have key : ∀ (F : ComposableArrows FinPtd.{u + 1} 1)
      (G : ComposableArrows (ScaledSet.{u + 1} k) 1), F.right.card = p →
        G = edgeScalars F (extendScalars fun _ : Fin p => -1) →
          extendScalars (G.map (homOfLE (Fin.zero_le (1 : Fin 2)))).scalar a = (-1 : k) := by
    rintro F _ hF rfl
    have h : ∀ {q : ℕ}, q = p → ∀ {n : ℕ}, n < p → extendScalars (fun b : Fin q =>
        extendScalars (fun _ : Fin p => (-1 : k)) b) n = -1 := by
      rintro _ rfl n hn
      exact (extendScalars_val _ ⟨n, hn⟩).trans (extendScalars_val _ ⟨n, hn⟩)
    exact h hF (a.2.trans_eq hp)
  exact key ((modProj v).app _ (Edge.id x).edge) _ hp
    (SSet.yonedaEquiv_symm_app_id (X := nerve (ScaledSet.{u + 1} k)) (edgeScalars _ _))

/-- **An endomorphism of modules is homotopic to negation** exactly when it has the class of
multiplication by minus one. -/
theorem isNegationEdge_iff_scalarMap {v : (DGAlgebra k) _⦋0⦌} [Quasicategory (Mod v : SSet.{u + 1})]
    {x : (Mod v : SSet.{u + 1}) _⦋0⦌} (e : Edge x x) :
    Prestack.IsNegationEdge v x.1 e.edge.1 ↔ HomotopyCategory.homMk e.toTruncated =
      (moduleScaling v).scalarMap (HomotopyCategory.mk x) fun _ => -1 := by
  let N := (moduleScaling v).scaleEdge (Edge.id x)
    (extendScalars fun _ : Fin (SemifreeTuple.index (x.1.obj ⟨⟨0⟩⟩)).card => -1)
  have hN : N.edge.1 = SemifreeTuple.negEdge (x.1.obj ⟨⟨0⟩⟩) := scaleEdge_id_neg_one x rfl
  have key : Nonempty (Edge.CompStruct e (Edge.id x) N) ↔
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk N.toTruncated :=
    ⟨fun h => ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
        (Category.comp_id _)).symm.trans ((TwoCells.nonempty_compStruct_iff e (Edge.id x) _).1 h),
      fun h => (TwoCells.nonempty_compStruct_iff e (Edge.id x) N).2
        (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans h)⟩
  refine Iff.trans ⟨?_, ?_⟩ key
  · rintro ⟨σ, hσ, h₂, h₁, h₀⟩
    exact ⟨Edge.CompStruct.mk ⟨σ, hσ⟩ (Subtype.ext h₂) (Subtype.ext h₀)
      (Subtype.ext (h₁.trans hN.symm))⟩
  · rintro ⟨c⟩
    exact ⟨c.simplex.1, c.simplex.2, congrArg Subtype.val c.d₂,
      (congrArg Subtype.val c.d₁).trans hN, congrArg Subtype.val c.d₀⟩

end DerivedGeometry

end
