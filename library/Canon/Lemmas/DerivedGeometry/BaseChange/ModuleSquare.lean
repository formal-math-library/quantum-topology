import Canon.Lemmas.DerivedGeometry.BaseChange.CellModules
import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.BaseChange.SemifreePushoutSquare
import Canon.Lemmas.InfinityCat.CartesianBaseChange

/-!
# Squares of modules over the cobase change of a cell extension

Let `E` be a cell extension of a semifree algebra `B` and `φ : B → B'` a map of semifree
algebras.  A square of single modules over the strict square of `E` and its cobase change, with
coCartesian sides along the cells, has a Cartesian side over `E → E'` as soon as its side over `φ`
is Cartesian: one such square is given by base change of a semilinear quasi-isomorphism, and
extending by the cells keeps quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.DGModule.exists_baseChange_extension`: base change of semilinear maps.
* `DerivedGeometry.SemifreePair.squareSingle`: squares of pairs as squares of single modules.
* `DerivedGeometry.CellExtension.exists_baseChangeSquare`: the square given by base change.
* `DerivedGeometry.CellExtension.isCartesianEdge_of_cobaseSquare`: the fourth side.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CoherentNerve FoundationalLemmas.SigmaInfinity

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

universe v w

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]

/-- The edges of a strict square. -/
theorem strictSquare_edge (S : Fin 2 × Fin 2 ⥤ C) (a b c e : Fin 2) (h₁ : a ≤ c) (h₂ : b ≤ e) :
    (strictSquare S).app _ (unitSquareEdge.{max w v} a b c e h₁ h₂).edge =
      (ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (S.map (homOfLE (show (a, b) ≤ (c, e) from ⟨h₁, h₂⟩)))) := by
  refine congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  show S.map _ = 𝟙 _ ≫ S.map _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact congrArg S.map (Subsingleton.elim _ _)

end CoherentNerve

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k]

/-- A map of algebras with forms determines the map of algebras. -/
theorem homOfMap_injective {R S : (semifreeAlgebras k).Obj} :
    Function.Injective (homOfMap : (R.1 ⟶ S.1) → (R ⟶ S)) := fun ψ ψ' h => by
  have h' : (constIncl R.1).app (op ⦋0⦌) ≫ formsMap (R := R) (S := S) ψ (op ⦋0⦌) =
      (constIncl R.1).app (op ⦋0⦌) ≫ formsMap (R := R) (S := S) ψ' (op ⦋0⦌) :=
    congrArg (fun g : R ⟶ S => (constIncl R.1).app (op ⦋0⦌) ≫ g.1.app (op ⦋0⦌)) h
  replace h' := (constIncl_formsMap (R := R) (S := S) ψ _).symm.trans
    (h'.trans (constIncl_formsMap (R := R) (S := S) ψ' _))
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
    DGModule.constIncl_zero_bijective.1 (congrArg (fun g : R.1 ⟶ (tensorForms S.1).obj (op ⦋0⦌) =>
      g.hom.toAlgHom a) h')))

namespace SemifreePair

variable (k) in
/-- The algebra of a pair, with forms. -/
noncomputable abbrev algebraFunctor : SemifreePair k ⥤ (semifreeAlgebras k).Obj :=
  toTuples k ⋙ SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k

/-- A commutative square of pairs as a square of single modules. -/
noncomputable def squareSingle (P : Fin 2 × Fin 2 ⥤ SemifreePair k) :
    ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}) where
  app d := ↾fun x => (toSingle k).app d ((squareVertices x).monotone.functor ⋙ P)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (toSingle k) θ ((squareVertices x).monotone.functor ⋙ P)

/-- It lies over the square of algebras. -/
theorem squareSingle_comp_proj (P : Fin 2 × Fin 2 ⥤ SemifreePair k) :
    squareSingle P ≫ moduleOneProj k = strictSquare (P ⋙ algebraFunctor k) := by
  ext d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app tupleConstantForms_toAlgebra d)
    (((squareVertices x).monotone.functor ⋙ P) ⋙ toTuples k)

/-- Its edges. -/
theorem squareSingle_edge (P : Fin 2 × Fin 2 ⥤ SemifreePair k) (a b c e : Fin 2) (h₁ : a ≤ c)
    (h₂ : b ≤ e) : (squareSingle P).app _ (unitSquareEdge a b c e h₁ h₂).edge =
      edgeOne (P.map (homOfLE (show (a, b) ≤ (c, e) from ⟨h₁, h₂⟩))) := by
  refine congrArg ((toSingle k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  show P.map _ = 𝟙 _ ≫ P.map _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact congrArg P.map (Subsingleton.elim _ _)

/-- The algebras of an edge of single modules. -/
theorem moduleOneProj_edgeOne {X Y : SemifreePair k} (f : X ⟶ Y) :
    (moduleOneProj k).app _ (edgeOne f) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((algebraFunctor k).map f)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app tupleConstantForms_toAlgebra (op ⦋1⦌))
    (ComposableArrows.mk₁ f ⋙ toTuples k)).trans ?_
  exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
    (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- The map of algebras with forms of a map of pairs. -/
theorem algebraFunctor_map {X Y : SemifreePair k} (f : X ⟶ Y) :
    (algebraFunctor k).map f =
      homOfMap (X := X.alg) (Y := Y.alg) (algMap f) :=
  Subtype.ext (NatTrans.ext (funext fun _ => rfl))

end SemifreePair

/-- A semilinear map extends to the base changes along a commutative square of algebras. -/
theorem DGModule.exists_baseChange_extension {A B C D : DGAlgCat.{u} k} (i : A ⟶ C) (φ : A ⟶ B)
    (j : B ⟶ D) (ψ : C ⟶ D)
    (w : ∀ r, ψ.toAlgHom (i.toAlgHom r) = j.toAlgHom (φ.toAlgHom r)) {M : SemifreeModule A}
    {N : SemifreeModule B} (g : M.toDGModule ⟶ N.toDGModule.restrictScalars φ) :
    ∃ G : (M.baseChange i).toDGModule ⟶ (N.baseChange j).toDGModule.restrictScalars ψ,
      ∀ m, G.toLinearMap (M.toBaseChange i m) = N.toBaseChange j (g.toLinearMap m) :=
  let h : M.toDGModule ⟶ ((N.baseChange j).toDGModule.restrictScalars ψ).restrictScalars i :=
    { toLinearMap :=
        { toFun := fun m => N.toBaseChange j (g.toLinearMap m)
          map_add' := fun m m' => (congrArg _ (g.toLinearMap.map_add m m')).trans
            (map_add (N.toBaseChange j) _ _)
          map_smul' := fun r m => (congrArg _ (g.toLinearMap.map_smul r m)).trans
            ((N.toBaseChange_smul j _ _).trans (congrArg (fun s : D.carrier =>
              s • (show (N.baseChange j).toDGModule.carrier from
                N.toBaseChange j (g.toLinearMap m))) (w r).symm)) }
      map_mem := fun hx => N.toBaseChange_mem _ (g.map_mem hx)
      map_d := fun m => (congrArg (N.toBaseChange j) (g.map_d m)).trans
        (N.toBaseChange_d j (g.toLinearMap m)) }
  ⟨DGModule.baseChangeLift i h, fun m =>
    congrArg (fun χ => χ.toLinearMap m) (DGModule.toBaseChangeHom_baseChangeLift i h)⟩

namespace CellExtension

open SemifreePair

variable [Algebra ℚ k] {B B' : (semifreeAlgebras k).Obj} (E : CellExtension B.1)

/-- The square of a cell extension, along the second coordinate, and its cobase change. -/
noncomputable abbrev cobaseSquare (φ : B.1 ⟶ B'.1) : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  squareOfMaps (homOfMap φ) (homOfMap (X := B) (Y := E.semifreeTotal) E.incl)
    (homOfMap (Y := (E.push φ).semifreeTotal) (E.push φ).incl) (homOfMap (E.pushHom φ)) (by
      rw [← homOfMap_comp, ← homOfMap_comp, E.incl_pushHom])

/-- Base change of a quasi-isomorphism over a map of algebras gives a square over the cobase
change of a cell extension with coCartesian sides along the cells and Cartesian fourth side. -/
theorem exists_baseChangeSquare {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (E : CellExtension R.1) {M : SemifreeModule R.1.obj} {N : SemifreeModule S.1.obj}
    (f : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨S, N⟩)
    (ht : DGModule.quasiIsomorphisms R.1.obj (DGModuleOver.Hom.map f)) :
    ∃ z : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}),
      z ≫ moduleOneProj k = strictSquare (E.cobaseSquare (B := R) (B' := S) (algMap f)) ∧
        z.app _ (unitSquareEdge 0 0 1 0).edge = edgeOne f ∧
        IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 0 1).edge) ∧
        IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 1 0 1 1).edge) ∧
        SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 1 1 1).edge) := by
  let E' := E.push (algMap f)
  let g := DGModuleOver.Hom.map f
  have hw : ∀ r : R.1.obj.carrier, (E.pushHom (algMap f)).hom.toAlgHom (E.incl.hom.toAlgHom r) =
      E'.incl.hom.toAlgHom ((algMap f).hom.toAlgHom r) := fun r =>
    congrArg (fun χ : R.1 ⟶ E'.total => χ.hom.toAlgHom r) (E.incl_pushHom (algMap f))
  obtain ⟨G, hG⟩ := DGModule.exists_baseChange_extension E.incl.hom (algMap f).hom E'.incl.hom
    (E.pushHom (algMap f)).hom hw g
  let b : (⟨E.semifreeTotal, M.baseChange E.incl.hom⟩ : SemifreePair k) ⟶
      ⟨E'.semifreeTotal, N.baseChange E'.incl.hom⟩ := ⟨(E.pushHom (algMap f)).hom, G⟩
  have w : SemifreePair.toBaseChange (S := E.semifreeTotal) E.incl M ≫ b =
      f ≫ SemifreePair.toBaseChange (S := E'.semifreeTotal) E'.incl N :=
    DGModuleOver.hom_ext (congrArg InducedCategory.Hom.hom (E.incl_pushHom (algMap f)) :)
      fun m => hG m
  have hsq : squareSingle (squareOfMaps _ _ _ _ w) ≫ moduleOneProj k =
      strictSquare (E.cobaseSquare (B := R) (B' := S) (algMap f)) := by
    rw [squareSingle_comp_proj, squareOfMaps_comp]
    rfl
  have hco : ∀ {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : R.1 ⟶ S.1)
      (M : SemifreeModule R.1.obj),
      IsCoCartesianEdge (moduleOneProj k) (edgeOne (SemifreePair.toBaseChange ψ M)) := fun ψ M => by
    refine IsCoCartesianEdge.of_isPullback (isPullback_moduleOneProj (k := k)) ?_
    show IsCoCartesianEdge (moduleFamilyProj k) (edge (SemifreePair.toBaseChange ψ M))
    rw [edge_toBaseChange]
    exact isCoCartesianEdge_baseChangeEdge_proj ψ 1 fun _ => M
  refine ⟨squareSingle (squareOfMaps _ _ _ _ w), hsq, ?_, ?_, ?_, ?_⟩
  · exact (squareSingle_edge _ _ _ _ _ _ _).trans (congrArg edgeOne (squareOfMaps_top _ _ _ _ w _))
  · rw [squareSingle_edge, squareOfMaps_left]
    exact hco _ _
  · rw [squareSingle_edge, squareOfMaps_right]
    exact hco _ _
  · rw [squareSingle_edge, squareOfMaps_bottom]
    refine (isCartesianEdge_edgeOne_iff b).2 (quasiIsomorphisms_push (algMap f)
      (fun m hm a ha => (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot m hm) a ha)
      (fun m hm a ha => (Submodule.eq_bot_iff _).1 (S.2.deg_eq_bot m hm) a ha) ht G hG)

/-- **The fourth side over the cobase change of a cell extension is Cartesian.** -/
theorem isCartesianEdge_of_cobaseSquare (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (φ : B.1 ⟶ B'.1)
    {z : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1})}
    (hz : z ≫ moduleOneProj k = strictSquare (E.cobaseSquare φ))
    (h₀ : IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 0 1).edge))
    (h₁ : IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 1 0 1 1).edge))
    (ht : SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 1 0).edge)) :
    SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 1 1 1).edge) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    IsCoCartesianFibration.of_isPullback (isPullback_moduleOneProj (k := k)) hM
  obtain ⟨X, Y, f, hf⟩ := exists_edgeOne_eq (z.app _ (unitSquareEdge 0 0 1 0).edge)
  rw [← hf, isCartesianEdge_edgeOne_iff] at ht
  have hbase : (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((algebraFunctor k).map f)) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (homOfMap φ)) := by
    refine (moduleOneProj_edgeOne f).symm.trans ((congrArg ((moduleOneProj k).app _) hf).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hz _) _).trans ?_))
    exact (strictSquare_edge (E.cobaseSquare φ) 0 0 1 0 _ _).trans
      (congrArg (fun g => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g)) (squareOfMaps_top _ _ _ _ _ _))
  obtain ⟨eX, eY, ehom⟩ := (mk₁_eq_mk₁_iff _ _).1
    (CoherentNerve.ofNerve_app_injective _ _ hbase)
  obtain ⟨R, M⟩ := X
  obtain ⟨S, N⟩ := Y
  dsimp at eX eY
  subst eX eY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at ehom
  obtain rfl : algMap f = φ := homOfMap_injective ((algebraFunctor_map f).symm.trans ehom)
  obtain ⟨P, hP, htop, h₀', h₁', hb⟩ := E.exists_baseChangeSquare f ht
  exact hq.isCartesianEdge_of_square (z := squareTransposition ≫ P) (z' := squareTransposition ≫ z)
    (congrArg (squareTransposition ≫ ·) (hz.trans hP.symm)) (hf.symm.trans htop.symm) h₀' h₁' h₀ h₁
    hb

end CellExtension

end DerivedGeometry
