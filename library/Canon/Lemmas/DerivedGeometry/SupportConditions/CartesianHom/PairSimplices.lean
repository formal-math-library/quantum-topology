import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.InfinityCat.CoCartesianFactor

/-!
# Simplices of supported modules from maps of semifree pairs

A chain of maps of semifree pairs lies over the chain of its maps of algebras and over the
one-element set.  Over a simplex of affines smooth over `Y` with that chain of algebras it gives a
simplex of the family of supported coherent modules as soon as its objects are coherent with
support.

## Main results

* `DerivedGeometry.SemifreePair.toFamily_toAlgebra`,
  `DerivedGeometry.SemifreePair.toFamily_toNFin`.
* `DerivedGeometry.Prestack.supportedSimplex`: the simplex of supported modules.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreePair

variable (k) in
/-- The algebra of a pair, with maps extended over the forms. -/
noncomputable def toAlgebraForms : SemifreePair k ⥤ (semifreeAlgebras k).Obj :=
  toTuples k ⋙ SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k

variable (k) in
/-- Chains of pairs lie over their chains of algebras. -/
theorem toFamily_toAlgebra : toFamily k ≫ moduleFamilyToAlgebra k =
    nerveMap (toAlgebraForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj := by
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (nerveMap (toTuples k) ≫ ·) (tupleConstantForms_toAlgebra (k := k))

variable (k) in
/-- Chains of pairs lie over the set with one element. -/
theorem toFamily_toNFin : toFamily k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d x
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans ?_
  refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact tupleExtension_indexHom _ _

variable {X Y Z : SemifreePair k}

/-- The algebra below the edge of a map of pairs. -/
theorem toAlgebra_edge (f : X ⟶ Y) :
    (moduleFamilyToAlgebra k).app _ (edge f) = (algebraEdge (algMap f)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toFamily_toAlgebra k) _) _).trans ?_
  exact congrArg ((CoherentNerve.ofNerve _).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ f)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M N : SemifreeModule R.1.obj}

/-- The algebras below a composite of a map over one algebra and a map. -/
theorem toAlgebra_mk₂_ofHom_left (f : M.toDGModule ⟶ N.toDGModule)
    (g : (⟨R, N⟩ : SemifreePair k) ⟶ Z) :
    (moduleFamilyToAlgebra k).app _
        ((toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ (ofHom f) g)) =
      (DGAlgebra k).σ 0 (algebraEdge (algMap g)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toFamily_toAlgebra k) _) _).trans ?_
  refine Eq.trans (congrArg ((CoherentNerve.ofNerve _).app (op ⦋2⦌)) ?_)
    (σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) 0 _)
  have hid : (toAlgebraForms k).map (ofHom f) = 𝟙 _ := (algebraConstantForms k).map_id R
  let a : (nerve (semifreeAlgebras k).Obj) _⦋1⦌ := (nerve.edgeMk (algebraMapHom (algMap g))).edge
  refine (nerveMap_app_mk₂ _ _ _).trans (nerve_ext_two (D := (semifreeAlgebras k).Obj)
    (y := (nerve (semifreeAlgebras k).Obj).σ 0 a) ?_ ?_)
  · refine (nerve.δ₂_mk₂_eq _ _).trans ?_
    refine Eq.trans ?_ (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide)
      _).symm
    rw [hid]
    exact (nerve.σ₀_mk₀_eq _).symm.trans (congrArg ((nerve _).σ 0)
      ((nerve.edgeMk _).src_eq).symm)
  · exact (nerve.δ₀_mk₂_eq _ _).trans
      (δ_comp_σ_self_apply (S := nerve (semifreeAlgebras k).Obj) (0 : Fin 2) a).symm

/-- The algebras below a composite of a map and a map over one algebra. -/
theorem toAlgebra_mk₂_ofHom_right (f : X ⟶ (⟨R, M⟩ : SemifreePair k))
    (g : M.toDGModule ⟶ N.toDGModule) :
    (moduleFamilyToAlgebra k).app _
        ((toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ f (ofHom g))) =
      (DGAlgebra k).σ 1 (algebraEdge (algMap f)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toFamily_toAlgebra k) _) _).trans ?_
  refine Eq.trans (congrArg ((CoherentNerve.ofNerve _).app (op ⦋2⦌)) ?_)
    (σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) 1 _)
  have hid : (toAlgebraForms k).map (ofHom g) = 𝟙 _ := (algebraConstantForms k).map_id R
  let a : (nerve (semifreeAlgebras k).Obj) _⦋1⦌ := (nerve.edgeMk (algebraMapHom (algMap f))).edge
  refine (nerveMap_app_mk₂ _ _ _).trans (nerve_ext_two (D := (semifreeAlgebras k).Obj)
    (y := (nerve (semifreeAlgebras k).Obj).σ 1 a) ?_ ?_)
  · exact (nerve.δ₂_mk₂_eq _ _).trans
      (δ_comp_σ_succ_apply (S := nerve (semifreeAlgebras k).Obj) (1 : Fin 2) a).symm
  · refine (nerve.δ₀_mk₂_eq _ _).trans ?_
    refine Eq.trans ?_ (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm
    rw [hid]
    exact (nerve.σ₀_mk₀_eq _).symm.trans (congrArg ((nerve _).σ 0)
      ((nerve.edgeMk _).tgt_eq).symm)

end SemifreePair

namespace Prestack

variable (Y : Prestack k) [Algebra ℚ k] (N : SupportCondition Y) {n : SimplexCategoryᵒᵖ}

/-- **A simplex of supported modules.**  A simplex of affines smooth over `Y` and a simplex of
single modules over its algebras, coherent with support at the vertices. -/
noncomputable def supportedSimplex (P : (smoothPoints Y : SSet.{u + 1}).obj n)
    (m : (moduleFamily k).obj n)
    (halg : (moduleFamilyToAlgebra k).app n m = (smoothPoints.algebra Y).app n P)
    (hpt : (moduleFamilyToNFin k).app n m =
      NFin.{u + 1}.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (NFin.pt.{u + 1} 1))
    (hv : ∀ i : ⦋0⦌ ⟶ n.unop, IsCoherentWithSupport
      (algebraOf ((smoothPoints.algebra Y).app _ ((smoothPoints Y : SSet.{u + 1}).map i.op P)))
      (N ((smoothPoints Y : SSet.{u + 1}).map i.op P)) ((moduleFamily k).map i.op m)) :
    (supportedModules Y N : SSet.{u + 1}).obj n :=
  ⟨⟨(P.1, m), ⟨halg.symm, (mem_ofSimplex_vertex_iff _ _).2
      hpt⟩⟩,
    P.2, fun i => ⟨((smoothPoints Y : SSet.{u + 1}).map i.op P).2, hv i⟩⟩

/-- The simplex lies over the simplex of affines. -/
theorem supportedModulesProj_supportedSimplex (P : (smoothPoints Y : SSet.{u + 1}).obj n)
    (m : (moduleFamily k).obj n) (halg hpt hv) :
    (supportedModulesProj Y N).app n (supportedSimplex Y N P m halg hpt hv) = P :=
  rfl

end Prestack

end DerivedGeometry
