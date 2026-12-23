import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionModel

/-!
# The crystal at the tautological point is the tuple of modules

At the tautological point of `k[X]` the base changes of a tuple of connections are its modules, so
the semifree replacement of the crystal maps to the tuple, naturally and over the map from the
semifree resolution of `k[X]` to the polynomial algebra.  These maps extend to quasi-isomorphisms
out of the base changes, so their edges in the family of modules are coCartesian.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.tautResolution k`: the map of algebras.
* `DerivedGeometry.DeRhamLine.forgetNatTrans k`: the natural map of semifree tuples.
* `DerivedGeometry.DeRhamLine.isCoCartesianEdge_forgetMap`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MvPolynomial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Tuples over one semifree algebra, as semifree tuples. -/
def operatorTuples (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    SemifreeOperators R.1 ⥤ SemifreeTuples k where
  obj X := X.toTuple
  map F := InducedCategory.homMk F.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Over one algebra the maps to the family are the constant forms. -/
theorem operatorTuples_tupleConstantForms (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    operatorTuples R ⋙ tupleConstantForms k = constantFormsFunctor R := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq ?_
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  show tupleExtension F.1 d = levelExtension F d
  exact SemifreeTuple.hom_ext_constants
    ((tupleExtension_algHom _ d).trans ((congrArg (formsMap · d) F.2).trans
      ((formsMap_id R d).trans (levelExtension_algHom F d).symm)))
    ((tupleExtension_indexHom _ d).trans (levelExtension_indexHom F d).symm)
    ((constants_tupleExtension _ d).trans (constants_levelExtension F d).symm)

namespace SemifreeTuples

/-- A map that keeps the positions gives a coCartesian edge if it is given at each by a
quasi-isomorphism over a surjection of algebras with acyclic kernel. -/
theorem isCoCartesianEdge_edge_of_semilinear {k : Type u} [Field k] [CharZero k]
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n : ℕ}
    (M : Fin n → SemifreeModule R.1.obj) (N : Fin n → SemifreeModule S.1.obj)
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ ⟨S, FinPtd.of n, N⟩)
    {φ : R.1 ⟶ S.1} (hA : F.hom.algHom = φ) (hI : F.hom.indexHom = 𝟙 _)
    (hs : ∀ (d : ℤ) (b : S.1.obj.carrier), b ∈ S.1.obj.deg d →
      ∃ a ∈ R.1.obj.deg d, φ.hom.toAlgHom a = b)
    (hk : ∀ (m : ℤ) (a : R.1.obj.carrier), a ∈ R.1.obj.deg (m - 1) → φ.hom.toAlgHom a = 0 →
      R.1.obj.d a = 0 → ∃ c ∈ R.1.obj.deg m, φ.hom.toAlgHom c = 0 ∧ R.1.obj.d c = a)
    (h : ∀ a, (M a).toDGModule ⟶ (N a).toDGModule.restrictScalars φ.hom)
    (hh : ∀ a, DGModule.quasiIsomorphisms R.1.obj (h a))
    (hF : ∀ (a : Fin n) (x : ∀ b, (M b).toDGModule.Homog),
      (F.hom.maps a).toFun x = (h a).toLinearMap (x a).val) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge F) := by
  subst hA
  exact isCoCartesianEdge_edge M N F hI (fun a => DGModule.baseChangeLift _ (h a))
    (fun a => DGModule.quasiIsomorphisms_baseChangeLift_of_kernel _ hs hk (hh a))
    fun a x => (hF a x).trans (congrArg (fun e => e.toLinearMap (x a).val)
      (DGModule.toBaseChangeHom_baseChangeLift _ (h a))).symm

end SemifreeTuples

namespace DGModule

variable {A B C : DGAlgCat.{u} k}

/-- A module as the restriction of itself along a map with a retraction. -/
def toRestrictRetraction (φ : A ⟶ B) (ψ : B ⟶ A)
    (h : ∀ a, ψ.toAlgHom (φ.toAlgHom a) = a) (M : DGModule A) :
    M ⟶ (M.restrictScalars ψ).restrictScalars φ where
  toLinearMap :=
    { toFun := fun u => u
      map_add' := fun _ _ => rfl
      map_smul' := fun r u =>
        congrArg (fun s : A.carrier => s • (show M.carrier from u)) (h r).symm }
  map_mem := fun hu => hu
  map_d := fun _ => rfl

/-- A semilinear map followed by a semilinear map. -/
def compRestrict {φ : A ⟶ B} {ψ : B ⟶ C} {M : DGModule A} {N : DGModule B} {P : DGModule C}
    (f : M ⟶ N.restrictScalars φ) (g : N ⟶ P.restrictScalars ψ) :
    M ⟶ P.restrictScalars (φ ≫ ψ) where
  toLinearMap :=
    { toFun := fun u => g.toLinearMap (f.toLinearMap u)
      map_add' := fun u v => (congrArg g.toLinearMap (f.toLinearMap.map_add u v)).trans
        (g.toLinearMap.map_add _ _)
      map_smul' := fun r u => (congrArg g.toLinearMap (f.toLinearMap.map_smul r u)).trans
        (g.toLinearMap.map_smul (φ.toAlgHom r) (f.toLinearMap u)) }
  map_mem := fun h => g.map_mem (f.map_mem h)
  map_d := fun u => (congrArg g.toLinearMap (f.map_d u)).trans (g.map_d _)

end DGModule

namespace DeRhamLine

variable (k) in
/-- The polynomials in `X`, as those in one variable indexed by `Fin 1`. -/
def tautCoord : CommDGAlgCat.ofAlgebra k (LinePoint.taut k).alg ⟶ (polynomialDGAlgebra k 1).1 :=
  ObjectProperty.homMk (DGModule.degreeZeroHom
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) k)))

/-- Going to the polynomials in `X` and back fixes the polynomials. -/
theorem tautCoord_coordHom (p : MvPolynomial (Fin 1) k) :
    (tautCoord k).hom.toAlgHom ((coordHom (LinePoint.taut k).pt).toAlgHom p) = p := by
  have h : ((Polynomial.aeval (X 0 : MvPolynomial (Fin 1) k) : Polynomial k →ₐ[k] _).comp
      (MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial k))) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp
  exact AlgHom.congr_fun h p

/-- The polynomials in `X` are those in one variable. -/
theorem coordHom_tautCoord (p : (LinePoint.taut k).alg) :
    (coordHom (LinePoint.taut k).pt).toAlgHom ((tautCoord k).hom.toAlgHom p) = p := by
  have h : ((MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial k)).comp
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) k) : Polynomial k →ₐ[k] _)) =
        AlgHom.id k _ :=
    Polynomial.algHom_ext (by simp)
  exact AlgHom.congr_fun h p

variable (M : ConnectionModule (lineDerivation k))

/-- A module, mapped to itself over the two changes of coordinate. -/
def toTautRestrict :
    M.toSemifree.toDGModule ⟶
      (M.toSemifree.toDGModule.restrictScalars (tautCoord k).hom).restrictScalars
        (coordHom (LinePoint.taut k).pt) :=
  DGModule.toRestrictRetraction _ _ tautCoord_coordHom M.toSemifree.toDGModule

/-- The base change at the tautological point, mapped to the module. -/
def fromTautFibre :
    (fibreAt M (LinePoint.taut k).pt).toDGModule ⟶
      M.toSemifree.toDGModule.restrictScalars (tautCoord k).hom :=
  DGModule.baseChangeLift _ (toTautRestrict M)

/-- It undoes the base change. -/
theorem fromTautFibre_toBaseChange (u : M.toSemifree.toDGModule.carrier) :
    (fromTautFibre M).toLinearMap
      (M.toSemifree.toBaseChange (coordHom (LinePoint.taut k).pt) u) = u :=
  congrArg (fun e => e.toLinearMap u)
    (DGModule.toBaseChangeHom_baseChangeLift _ (toTautRestrict M))

/-- The base change is undone by it. -/
theorem toBaseChange_fromTautFibre (v : (fibreAt M (LinePoint.taut k).pt).toDGModule.carrier) :
    M.toSemifree.toBaseChange (coordHom (LinePoint.taut k).pt)
      ((fromTautFibre M).toLinearMap v) = v := by
  obtain ⟨u, rfl⟩ : ∃ u, M.toSemifree.toBaseChange (coordHom (LinePoint.taut k).pt) u = v := by
    refine ⟨Finsupp.mapRange (tautCoord k).hom.toAlgHom (map_zero _) v, Finsupp.ext fun i => ?_⟩
    exact coordHom_tautCoord _
  exact congrArg (M.toSemifree.toBaseChange _) (fromTautFibre_toBaseChange M u)

variable (X : ConnectionTuples (lineDerivation k))

/-- The base changes at the tautological point, mapped to the tuple. -/
def fromTautTuple : crystalObj X (LinePoint.taut k) ⟶ X.toSemifree.toModuleTuple :=
  ModuleTuple.unaryHom (X := crystalObj X (LinePoint.taut k))
    (Y := X.toSemifree.toModuleTuple) (tautCoord k) (𝟙 X.index) id
    (fun j => ModuleTuple.fibre_id j) fun j => fromTautFibre (X.obj j)

variable {X}

/-- The map undoes the map to the base changes. -/
theorem constantsAt_fromTautTuple :
    constantsAt X (LinePoint.taut k) ≫ fromTautTuple X = 𝟙 X.toSemifree.toModuleTuple := by
  refine ModuleTuple.Hom.ext (InducedCategory.hom_ext (DGAlgCat.Hom.ext
    (AlgHom.ext tautCoord_coordHom))) (Category.id_comp _) fun j x => ?_
  exact (ModuleTuple.comp_unaryHom_maps (X := crystalObj X (LinePoint.taut k))
    (Y := X.toSemifree.toModuleTuple) (tautCoord k) (𝟙 X.index) id
    (fun j => ModuleTuple.fibre_id j) (fun j => fromTautFibre (X.obj j))
    (constantsAt X (LinePoint.taut k)) j x).trans (fromTautFibre_toBaseChange _ _)

variable {Y : ConnectionTuples (lineDerivation k)}

/-- The map is natural in horizontal maps. -/
theorem pushTuple_fromTautTuple (F : X ⟶ Y) :
    pushTuple F (LinePoint.taut k) ≫ fromTautTuple Y = fromTautTuple X ≫ F.1.1 := by
  refine crystal_hom_ext ?_ ?_ ?_
  · show (pushTuple F (LinePoint.taut k)).algHom ≫ tautCoord k = tautCoord k ≫ F.1.1.algHom
    rw [pushTuple_algHom, F.1.2]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · show (pushTuple F (LinePoint.taut k)).indexHom ≫ 𝟙 Y.index = 𝟙 X.index ≫ F.1.1.indexHom
    rw [pushTuple_indexHom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [← Category.assoc, constantsAt_pushTuple, Category.assoc, constantsAt_fromTautTuple,
      ← Category.assoc, constantsAt_fromTautTuple, Category.id_comp, Category.comp_id]

/-- The map from the replacement of a tuple, at one position. -/
theorem _root_.DerivedGeometry.ModuleTuple.replacementAlongMap_maps {k : Type u} [Field k]
    {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k} (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k))
    (X : ModuleTuple.{u} k) (a : Fin X.index.card)
    (x : ∀ b, (ModuleTuple.replacementModule (ModuleTuple.restrictObj π X) b).toDGModule.Homog) :
    (((ModuleTuple.replacementAlongMap π).app X).maps a).toFun x =
      (ModuleTuple.memberResolution (ModuleTuple.restrictObj π X) a).map.toLinearMap (x a).val := by
  rw [ModuleTuple.replacementAlongMap_app]
  change ((crossing (ModuleTuple.replacementApp (ModuleTuple.restrictObj π X)).indexHom _
    _).negOnePow : ℤ) • _ = _
  rw [show crossing (ModuleTuple.replacementApp (ModuleTuple.restrictObj π X)).indexHom _ _ = 0
    from Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

theorem _root_.DerivedGeometry.ModuleTuple.replacementAlongMap_algHom {k : Type u} [Field k]
    {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k} (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k))
    (X : ModuleTuple.{u} k) :
    ((ModuleTuple.replacementAlongMap π).app X).algHom = π.app X.alg := by
  rw [ModuleTuple.replacementAlongMap_app]
  exact Category.id_comp _

theorem _root_.DerivedGeometry.ModuleTuple.replacementAlongMap_indexHom {k : Type u} [Field k]
    {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k} (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k))
    (X : ModuleTuple.{u} k) :
    ((ModuleTuple.replacementAlongMap π).app X).indexHom = 𝟙 X.index := by
  rw [ModuleTuple.replacementAlongMap_app]
  exact Category.id_comp _

section

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The map from the resolution of `k[X]` to the polynomial algebra. -/
def tautResolution :
    semifreeResolution (CommDGAlgCat.ofAlgebra k (LinePoint.taut k).alg) ⟶
      (polynomialDGAlgebra k 1).1 :=
  resolutionProj _ ≫ tautCoord k

variable (X : ConnectionTuples (lineDerivation k))

/-- The replacement of the crystal at the tautological point, mapped to the tuple. -/
def forgetMap :
    (connectionModel k).obj (LinePoint.taut k, X) ⟶
      (operatorTuples (polynomialDGAlgebra k 1)).obj X.toSemifree :=
  InducedCategory.homMk
    ((ModuleTuple.toSemifreeTuplesMap k).app (crystalObj X (LinePoint.taut k)) ≫ fromTautTuple X)

theorem forgetMap_algHom : (forgetMap X).hom.algHom = tautResolution k :=
  congrArg (· ≫ tautCoord k)
    (ModuleTuple.replacementAlongMap_algHom (resolutionProjNat k)
      (crystalObj X (LinePoint.taut k)))

theorem forgetMap_indexHom : (forgetMap X).hom.indexHom = 𝟙 X.index :=
  (congrArg (· ≫ 𝟙 X.index)
    (ModuleTuple.replacementAlongMap_indexHom (resolutionProjNat k)
      (crystalObj X (LinePoint.taut k)))).trans (Category.comp_id _)

variable (k) in
/-- **The replaced crystal at the tautological point maps to the tuples of modules.** -/
def forgetNatTrans :
    CategoryTheory.Prod.sectR (LinePoint.taut k) (ConnectionTuples (lineDerivation k)) ⋙
        connectionModel k ⟶
      ConnectionTuples.forget (lineDerivation k) ⋙
        operatorTuples (polynomialDGAlgebra k 1) where
  app X := forgetMap X
  naturality X Y F := InducedCategory.hom_ext <| by
    show ((ModuleTuple.toSemifreeTuples k).map ((connectionCrystal k).map
        ((CategoryTheory.Prod.sectR (LinePoint.taut k) _).map F))).hom ≫
          (ModuleTuple.toSemifreeTuplesMap k).app (crystalObj Y (LinePoint.taut k)) ≫
            fromTautTuple Y =
      ((ModuleTuple.toSemifreeTuplesMap k).app (crystalObj X (LinePoint.taut k)) ≫
        fromTautTuple X) ≫ F.1.1
    have hF : (connectionCrystal k).map
        ((CategoryTheory.Prod.sectR (LinePoint.taut k) _).map F) =
          pushTuple F (LinePoint.taut k) :=
      (congrArg (pushTuple F (LinePoint.taut k) ≫ ·) transportTuple_id).trans
        (Category.comp_id _)
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hF]
    refine (congrArg (· ≫ fromTautTuple Y) ((ModuleTuple.toSemifreeTuplesMap k).naturality
      (pushTuple F (LinePoint.taut k)))).trans ?_
    rw [Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (pushTuple_fromTautTuple F)

/-- The semilinear map of one member. -/
def forgetComponent (a : Fin X.index.card) :
    (ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
        (crystalObj X (LinePoint.taut k))) a).toDGModule ⟶
      (X.obj a).toSemifree.toDGModule.restrictScalars (tautResolution k).hom :=
  DGModule.compRestrict
    (ModuleTuple.memberResolution (ModuleTuple.restrictObj (resolutionProjNat k)
      (crystalObj X (LinePoint.taut k))) a).map (fromTautFibre (X.obj a))

/-- The values of the map are those of the semilinear maps. -/
theorem forgetMap_maps (a : Fin X.index.card) (x) :
    ((forgetMap X).hom.maps a).toFun x = (forgetComponent X a).toLinearMap (x a).val := by
  let g := (ModuleTuple.replacementAlongMap (resolutionProjNat k)).app
    (crystalObj X (LinePoint.taut k))
  have h₁ := ModuleTuple.comp_unaryHom_maps (X := crystalObj X (LinePoint.taut k))
    (Y := X.toSemifree.toModuleTuple) (tautCoord k) (𝟙 X.index) id
    (fun j => ModuleTuple.fibre_id j) (fun j => fromTautFibre (X.obj j)) g a x
  have h₂ := ModuleTuple.replacementAlongMap_maps (resolutionProjNat k)
    (crystalObj X (LinePoint.taut k)) a x
  exact h₁.trans (congrArg (fromTautFibre (X.obj a)).toLinearMap h₂)

/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_forgetComponent (a : Fin X.index.card) :
    DGModule.quasiIsomorphisms _ (forgetComponent X a) := by
  let c := coordHom (k := k) (LinePoint.taut k).pt
  let M := (X.obj a).toSemifree
  let R := ModuleTuple.memberResolution (ModuleTuple.restrictObj (resolutionProjNat k)
    (crystalObj X (LinePoint.taut k))) a
  refine fun n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨u, hu, hdu, huy⟩ := R.exists_cycle_preimage (y := M.toBaseChange c y)
      (M.toBaseChange_mem c hy.1)
      ((M.toBaseChange_d c y).symm.trans ((congrArg _ hy.2).trans (map_zero _)))
    refine ⟨u, ⟨hu, hdu⟩, ?_⟩
    rw [show (forgetComponent X a).toLinearMap u = y from
      (congrArg (fromTautFibre (X.obj a)).toLinearMap huy).trans
        (fromTautFibre_toBaseChange _ _)]
    exact (sub_self y).symm ▸ zero_mem _
  · obtain ⟨w, hw, hdw⟩ := hb
    obtain ⟨z, hz, hdz⟩ := R.exists_primitive hx.1 hx.2 (w := M.toBaseChange c w)
      (M.toBaseChange_mem c hw) ((M.toBaseChange_d c w).symm.trans
        ((congrArg (M.toBaseChange c) hdw).trans (toBaseChange_fromTautFibre _ _)))
    exact ⟨z, hz, hdz⟩

/-- **The edge of the map is coCartesian.** -/
theorem isCoCartesianEdge_forgetMap :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge (forgetMap X)) := by
  let A := CommDGAlgCat.ofAlgebra k (LinePoint.taut k).alg
  let N := ModuleTuple.restrictObj (resolutionProjNat k) (crystalObj X (LinePoint.taut k))
  have hinj : Function.Injective (tautCoord k).hom.toAlgHom :=
    Function.LeftInverse.injective coordHom_tautCoord
  have hs : ∀ (n : ℤ) (b : (polynomialDGAlgebra k 1).1.obj.carrier),
      b ∈ (polynomialDGAlgebra k 1).1.obj.deg n →
        ∃ a ∈ (semifreeResolution A).obj.deg n, (tautResolution k).hom.toAlgHom a = b := by
    intro n b hb
    obtain ⟨a, ha, hab⟩ := CellExtension.Factorization.exists_proj_eq (fromGround A)
      (fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc) n
      ((coordHom (LinePoint.taut k).pt).toAlgHom b)
      ((coordHom (LinePoint.taut k).pt).map_mem hb)
    exact ⟨a, ha, (congrArg (tautCoord k).hom.toAlgHom hab).trans (tautCoord_coordHom b)⟩
  have hk : ∀ (m : ℤ) (a : (semifreeResolution A).obj.carrier),
      a ∈ (semifreeResolution A).obj.deg (m - 1) → (tautResolution k).hom.toAlgHom a = 0 →
        (semifreeResolution A).obj.d a = 0 → ∃ c ∈ (semifreeResolution A).obj.deg m,
          (tautResolution k).hom.toAlgHom c = 0 ∧ (semifreeResolution A).obj.d c = a := by
    intro m a ha h₀ hd
    obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive (fromGround A)
      groundAlgebra_deg_eq_zero (m - 1) a ha (hinj (h₀.trans (map_zero _).symm)) hd
    exact ⟨c, (sub_add_cancel m 1) ▸ hc, (congrArg (tautCoord k).hom.toAlgHom hc₀).trans
      (map_zero (tautCoord k).hom.toAlgHom), hdc⟩
  refine SemifreeTuples.isCoCartesianEdge_edge_of_semilinear (n := X.index.card)
    (R := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩)
    (S := polynomialDGAlgebra k 1)
    (fun a => ModuleTuple.replacementModule N a) (fun a => (X.obj a).toSemifree) (forgetMap X)
    (forgetMap_algHom X) (forgetMap_indexHom X) hs hk (fun a => forgetComponent X a)
    (fun a => quasiIsomorphisms_forgetComponent X a) fun a x => forgetMap_maps X a x

end

end DeRhamLine

end DerivedGeometry
