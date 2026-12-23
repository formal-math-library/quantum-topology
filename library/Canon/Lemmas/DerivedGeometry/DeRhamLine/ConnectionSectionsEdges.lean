import Canon.Lemmas.DerivedGeometry.DG.ConnectionQuasiIsos
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.TensorEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct

/-!
# The sections of tuples of connections invert quasi-isomorphisms and keep coCartesian maps

A map of tuples of connections that is the universal map to tensor products followed by
quasi-isomorphisms gives a coCartesian edge of the sections over the points of finite type.  So
the strongly coCartesian maps go to coCartesian edges, and the quasi-isomorphisms, which lie over
bijections of positions, to invertible ones.

## Main results

* `DerivedGeometry.ConnectionTuples.exists_tensorHom_of_isStronglyCocartesian`,
  `DerivedGeometry.ConnectionTuples.exists_tensorHom_of_isQuasiIso`;
* `DerivedGeometry.DeRhamLine.isCoCartesianEdge_connectionSections`;
* `DerivedGeometry.DeRhamLine.isInvertibleEdge_connectionSections`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry

namespace ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
  {X Y : ConnectionTuples δ}

/-- The universal map followed by a quasi-isomorphism over the identity induces
quasi-isomorphisms out of the tensor products. -/
theorem exists_tensorHom_of_comp {m : ℕ} {N : Fin m → ConnectionModule δ}
    (α : X.index ⟶ FinPtd.of.{u} m) (χ : tensorTuple X α ⟶ ⟨FinPtd.of m, N⟩)
    (hI : χ.1.1.indexHom = 𝟙 (FinPtd.of.{u} m)) (hχ : ModuleTuple.IsQuasiIso χ.1.1) (j : Fin m) :
    ∃ h : (connectionTensorModule X.obj (fibre α j)).toDGModule ⟶ (N j).toSemifree.toDGModule,
      DGModule.quasiIsomorphisms R.obj h ∧ ∀ x, ((toTensor X α ≫ χ).1.1.maps j).toFun x =
        h.toLinearMap ((connectionTensorMap X.obj (fibre α j)).toFun x) := by
  obtain ⟨src, hsrc, g, hg, hgm⟩ := exists_components_of_isQuasiIso χ hχ
  have hid : ∀ l, src l = l := fun l => Option.some_injective _
    ((congrFun hI (src l)).symm.trans (mem_fibre.1 (hsrc l ▸ Finset.mem_singleton_self _)))
  obtain rfl : src = id := funext hid
  exact ⟨g j, hg j, fun x => comp_maps_of_components (toTensor X α) χ id hsrc g hgm j x⟩

/-- A strongly coCartesian map induces quasi-isomorphisms out of the tensor products. -/
theorem exists_tensorHom_of_isStronglyCocartesian (f : X ⟶ Y)
    (hf : (positions δ).IsStronglyCocartesian ((positions δ).map f) f) (j : Fin Y.index.card) :
    ∃ h : (connectionTensorModule X.obj (fibre f.1.1.indexHom j)).toDGModule ⟶
        (Y.obj j).toSemifree.toDGModule,
      DGModule.quasiIsomorphisms R.obj h ∧ ∀ x, (f.1.1.maps j).toFun x =
        h.toLinearMap ((connectionTensorMap X.obj (fibre f.1.1.indexHom j)).toFun x) := by
  obtain ⟨⟨m⟩, N⟩ := Y
  let α : X.index ⟶ FinPtd.of.{u} m := f.1.1.indexHom
  let β : (positions δ).obj X ⟶ FinPtd.of.{u + 1} m := (positions δ).map f
  have hc := isStronglyCocartesian_toTensor X α
  have hα : (positions δ).IsCocartesian β (toTensor X α) :=
    @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _ _ _ _ _ _ β _ hc
  have hfc : (positions δ).IsCocartesian β f :=
    @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _ _ _ _ _ _ β _ hf
  have : (positions δ).IsHomLift β f := hfc.toIsHomLift
  let χ := Functor.IsCocartesian.map (positions δ) β (toTensor X α) f
  have he : toTensor X α ≫ χ = f := Functor.IsCocartesian.fac (positions δ) β (toTensor X α) f
  have hlift : (positions δ).IsHomLift (𝟙 (FinPtd.of.{u + 1} m)) χ :=
    Functor.IsCocartesian.map_isHomLift (positions δ) β (toTensor X α) f
  have : IsIso χ := inferInstanceAs
    (IsIso (Functor.IsCocartesian.codomainUniqueUpToIso (positions δ) β (toTensor X α) f).hom)
  have hI : χ.1.1.indexHom = 𝟙 (FinPtd.of.{u} m) :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions δ) (tensorTuple X α)
      (⟨⟨m⟩, N⟩ : ConnectionTuples δ) (𝟙 (FinPtd.of.{u + 1} m)) χ hlift).symm
  obtain ⟨h, hq, hh⟩ := exists_tensorHom_of_comp α χ hI (isQuasiIso_of_isIso χ) j
  exact ⟨h, hq, fun x =>
    (congrArg (fun K : X ⟶ (⟨⟨m⟩, N⟩ : ConnectionTuples δ) => (K.1.1.maps j).toFun x) he.symm).trans (hh x)⟩

/-- A quasi-isomorphism induces quasi-isomorphisms out of the tensor products. -/
theorem exists_tensorHom_of_isQuasiIso (f : X ⟶ Y) (hf : ModuleTuple.IsQuasiIso f.1.1)
    (j : Fin Y.index.card) :
    ∃ h : (connectionTensorModule X.obj (fibre f.1.1.indexHom j)).toDGModule ⟶
        (Y.obj j).toSemifree.toDGModule,
      DGModule.quasiIsomorphisms R.obj h ∧ ∀ x, (f.1.1.maps j).toFun x =
        h.toLinearMap ((connectionTensorMap X.obj (fibre f.1.1.indexHom j)).toFun x) := by
  obtain ⟨⟨m⟩, N⟩ := Y
  let α : X.index ⟶ FinPtd.of.{u} m := f.1.1.indexHom
  have hαi : IsIso α := hf.1
  let β : (positions δ).obj X ⟶ FinPtd.of.{u + 1} m := (positions δ).map f
  obtain ⟨γ, hγ, hγ'⟩ := hαi.out
  have : IsIso β := ⟨γ, hγ, hγ'⟩
  have : (positions δ).IsStronglyCocartesian β (toTensor X α) := isStronglyCocartesian_toTensor X α
  have : IsIso (toTensor X α) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (positions δ) β (toTensor X α)
  let χ := inv (toTensor X α) ≫ f
  have he : toTensor X α ≫ χ = f := IsIso.hom_inv_id_assoc _ _
  have hI : χ.1.1.indexHom = 𝟙 (FinPtd.of.{u} m) := (cancel_epi α).1
    ((congrArg (fun K : X ⟶ (⟨⟨m⟩, N⟩ : ConnectionTuples δ) => K.1.1.indexHom) he).trans (Category.comp_id α).symm)
  obtain ⟨h, hq, hh⟩ :=
    exists_tensorHom_of_comp α χ hI (isQuasiIso_comp (isQuasiIso_of_isIso _) hf) j
  exact ⟨h, hq, fun x =>
    (congrArg (fun K : X ⟶ (⟨⟨m⟩, N⟩ : ConnectionTuples δ) => (K.1.1.maps j).toFun x) he.symm).trans (hh x)⟩

end ConnectionTuples

namespace DeRhamLine

variable {k : Type u} [Field k] [CharZero k] {X Y : ConnectionTuples (lineDerivation k)}

omit [CharZero k] in
/-- The values of the base change of a horizontal map. -/
theorem pushTuple_maps_baseChangeElements (F : X ⟶ Y) (z : LinePoint k) (j : Fin Y.index.card)
    (x : Inputs X.obj) :
    ((pushTuple F z).maps j).toFun
        (baseChangeElements (fun a => (X.obj a).toSemifree) (coordHom z.pt) x) =
      (Y.obj j).toSemifree.toBaseChange (coordHom z.pt) ((F.1.1.maps j).toFun x) := by
  refine (constantsAt_comp_maps (pushTuple F z) j x).symm.trans ?_
  rw [constantsAt_pushTuple]
  change ((crossing F.1.1.indexHom _ _).negOnePow : ℤ) •
    (Y.obj j).toSemifree.toBaseChange (coordHom z.pt) ((F.1.1.maps j).toFun x) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ e, e ∈ fibre (F.1.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
      F.1.1.indexHom e = some j := fun e he => by
    have he' : (F.1.1.indexHom e).bind some = some j := mem_fibre.1 he
    rwa [Option.bind_fun_some] at he'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- At every point, a map that induces quasi-isomorphisms out of tensor products gives a
coCartesian edge. -/
theorem isCoCartesianEdge_connectionFamily_of_tensor (F : X ⟶ Y)
    (hF : ∀ j, ∃ h : (connectionTensorModule X.obj (fibre F.1.1.indexHom j)).toDGModule ⟶
        (Y.obj j).toSemifree.toDGModule,
      DGModule.quasiIsomorphisms _ h ∧ ∀ x, (F.1.1.maps j).toFun x =
        h.toLinearMap ((connectionTensorMap X.obj (fibre F.1.1.indexHom j)).toFun x))
    (z : LinePoint k) :
    IsCoCartesianEdge (moduleFamilyProj k) ((connectionFamily k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (z, X)) (X₁ := (z, Y)) (𝟙 z, F))) := by
  have he : (connectionFamily k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (z, X)) (X₁ := (z, Y)) (𝟙 z, F)) =
        SemifreeTuples.edge ((connectionModel k).map (X := (z, X)) (Y := (z, Y)) (𝟙 z, F)) :=
    congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hcrys : (connectionCrystal k).map (X := (z, X)) (Y := (z, Y)) (𝟙 z, F) = pushTuple F z :=
    (congrArg (pushTuple F z ≫ ·) transportTuple_id).trans (Category.comp_id _)
  rw [he]
  change IsCoCartesianEdge _ (SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
    ((connectionCrystal k).map (X := (z, X)) (Y := (z, Y)) (𝟙 z, F))))
  rw [hcrys]
  have hG := pushTuple_maps_baseChangeElements F z
  revert hG
  have hφ := pushTuple_algHom F z
  have hα := pushTuple_indexHom F z
  revert hφ hα
  generalize pushTuple F z = P
  obtain ⟨φ, α, G⟩ := P
  rintro rfl rfl hG
  let B := CommDGAlgCat.ofAlgebra k z.alg
  let R := (polynomialDGAlgebra k 1).1
  let c := coordHom (k := k) z.pt
  choose L hL using fun j => exists_semifreeTensor_lift (R := B)
    (M := fun a => fibreAt (X.obj a) z.pt) (G j)
  refine ModuleTuple.isCoCartesianEdge_toSemifreeTuples_map_of_tensor (p := X.index.card)
    (m := Y.index.card) (M := fun a => fibreAt (X.obj a) z.pt)
    (N := fun a => fibreAt (Y.obj a) z.pt)
    (⟨𝟙 B, F.1.1.indexHom, G⟩ : crystalObj X z ⟶ crystalObj Y z)
    (fun _ hd _ ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hd.ne ha) rfl L (fun j => ?_)
    fun j x => (hL j x).symm
  obtain ⟨h, hq, hh⟩ := hF j
  let S := fibre F.1.1.indexHom j
  obtain ⟨e, he, heq⟩ := exists_tensorBaseChangeComparison (S := S) (φ' := 𝟙 R.obj)
    (φ := 𝟙 B.obj) (α := c) (β := c) ((Category.id_comp c).trans (Category.comp_id c).symm)
    fun a => (X.obj a).toSemifree
  have hL' : e ≫ L j = SemifreeModule.baseChangeHom c h := by
    refine ((connectionTensorModule X.obj S).baseChange c).hom_ext fun i => ?_
    refine (congrArg (L j).toLinearMap (he i)).trans
      (Eq.trans ?_ (SemifreeModule.baseChangeHom_gen c h i).symm)
    refine (congrArg (L j).toLinearMap
      (semifreeTensorMap_genTuple (𝟙 B.obj) (fun a => fibreAt (X.obj a) z.pt) S i).symm).trans
        ((hL j _).trans ?_)
    refine (congrArg (G j).toFun
      (baseChangeElements_genTuple (fun a => (X.obj a).toSemifree) c i).symm).trans ((hG j _).trans ?_)
    exact congrArg ((Y.obj j).toSemifree.toBaseChange c) ((hh _).trans (congrArg h.toLinearMap
      (semifreeTensorMap_genTuple (𝟙 R.obj) (fun a => (X.obj a).toSemifree) S i)))
  let W := DGModule.quasiIsomorphisms B.obj
  exact W.of_precomp (W' := W) e (L j) heq
    (hL' ▸ SemifreeModule.quasiIsomorphisms_baseChangeHom h c hq)

/-- A map that induces quasi-isomorphisms out of tensor products gives a coCartesian edge of the
sections. -/
theorem isCoCartesianEdge_connectionSections_of_tensor (F : X ⟶ Y)
    (hF : ∀ j, ∃ h : (connectionTensorModule X.obj (fibre F.1.1.indexHom j)).toDGModule ⟶
        (Y.obj j).toSemifree.toDGModule,
      DGModule.quasiIsomorphisms _ h ∧ ∀ x, (F.1.1.maps j).toFun x =
        h.toLinearMap ((connectionTensorMap X.obj (fibre F.1.1.indexHom j)).toFun x)) :
    IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ NFin.{u + 1}))
      ((connectionSections k).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) NFin.{u + 1})
  refine (isCoCartesianFibration_moduleFamilyProj (k := k)).isCoCartesianEdge_familiesProj _
    fun v => ?_
  let v' : ComposableArrows (finitePoints k).FullSubcategory 0 := v
  have h : (familiesMap (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})).app
      (op ⦋1⦌) ((nerve (finitePoints k).FullSubcategory).σ 0 v,
        (connectionSections k).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) =
      (connectionFamily k).app (op ⦋1⦌) (ComposableArrows.mk₁
        (X₀ := ((v'.obj 0).obj, X)) (X₁ := ((v'.obj 0).obj, Y)) (𝟙 _, F)) := by
    have e := congrArg (fun φ : nerve (finitePoints k).FullSubcategory ⊗
        nerve (ConnectionTuples (lineDerivation k)) ⟶ moduleFamily k => φ.app (op ⦋1⦌)
          ((nerve (finitePoints k).FullSubcategory).σ 0 v, ComposableArrows.mk₁ F))
      ((MonoidalClosed.uncurry_natural_left (connectionSections k) _).symm.trans
        (uncurry_connectionSections k))
    refine e.trans (congrArg ((connectionFamily k).app (op ⦋1⦌)) ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Prod.ext (congrArg (finitePoints k).ι.map (v'.map_id 0)) rfl
  rw [h]
  exact isCoCartesianEdge_connectionFamily_of_tensor F hF _

/-- **Strongly coCartesian maps go to coCartesian edges of the sections.** -/
theorem isCoCartesianEdge_connectionSections (φ : X ⟶ Y)
    (hφ : (ConnectionTuples.positions (lineDerivation k)).IsStronglyCocartesian
      ((ConnectionTuples.positions (lineDerivation k)).map φ) φ) :
    IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ NFin.{u + 1}))
      ((connectionSections k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) :=
  isCoCartesianEdge_connectionSections_of_tensor φ
    (ConnectionTuples.exists_tensorHom_of_isStronglyCocartesian φ hφ)

/-- **The quasi-isomorphisms go to invertible edges of the sections.** -/
theorem isInvertibleEdge_connectionSections
    {e : (nerve (ConnectionTuples (lineDerivation k))) _⦋1⦌}
    (he : e ∈ ConnectionTuples.quasiIsos (lineDerivation k)) :
    (coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) :
      SSet.{u + 1}).IsInvertibleEdge ((connectionSections k).app (op ⦋1⦌) e) := by
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hf : ModuleTuple.IsQuasiIso f.1.1 := he
  refine IsCoCartesianEdge.isInvertibleEdge_of_base
    (innerFibration_familiesProj (innerFibration_moduleFamilyProj k))
    (SSet.Edge.mk' ((connectionSections k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (isCoCartesianEdge_connectionSections_of_tensor f
      (ConnectionTuples.exists_tensorHom_of_isQuasiIso f hf)) ?_
  let β : (ConnectionTuples.positions (lineDerivation k)).obj A ⟶
      (ConnectionTuples.positions (lineDerivation k)).obj B :=
    (ConnectionTuples.positions (lineDerivation k)).map f
  obtain ⟨γ, hγ, hγ'⟩ := hf.1.out
  have : IsIso β := ⟨γ, hγ, hγ'⟩
  refine cast (congrArg NFin.{u + 1}.IsInvertibleEdge ?_) (isInvertibleEdge_nerve_mk₁ β)
  refine Eq.symm ((ConcreteCategory.congr_hom (NatTrans.congr_app (connectionSections_proj k)
    (op ⦋1⦌)) (ComposableArrows.mk₁ f)).trans ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end DeRhamLine

end DerivedGeometry

end
