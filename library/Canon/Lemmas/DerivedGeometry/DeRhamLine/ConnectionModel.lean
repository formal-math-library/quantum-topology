import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Tuples
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.BaseChange
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionCrystal

/-!
# The crystal of connections in the family of modules

The crystal of tuples of connections on the line, replaced by semifree tuples over the semifree
resolutions of the algebras of the points, is a map to the family of modules over the points and
the positions.  The transports extend to isomorphisms out of the base changes, so its edges along
maps of points are coCartesian.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.connectionModel k`, `DerivedGeometry.DeRhamLine.connectionFamily k`;
* `DerivedGeometry.DeRhamLine.connectionFamily_toAlgebra`,
  `DerivedGeometry.DeRhamLine.connectionFamily_toNFin`;
* `DerivedGeometry.DeRhamLine.isCoCartesianEdge_connectionModel`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MvPolynomial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

namespace DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The semifree resolutions of the algebras of the points. -/
def pointsModel : LinePoint k ⥤ SemifreeAlgebraMaps k where
  obj z := ⟨semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg), isSemifree_semifreeResolution _⟩
  map f := InducedCategory.homMk ((semifreeResolutionFunctor k).map ((pointsAlgebra k).map f))
  map_id z := InducedCategory.hom_ext ((pointsAlgebra k ⋙ semifreeResolutionFunctor k).map_id z)
  map_comp f g :=
    InducedCategory.hom_ext ((pointsAlgebra k ⋙ semifreeResolutionFunctor k).map_comp f g)

variable (k) in
/-- The points, as simplices of semifree algebras. -/
def pointsMap : nerve (LinePoint k) ⟶ DGAlgebra k :=
  nerveMap (pointsModel k ⋙ algebraConstantForms k) ≫
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj

variable (k) in
/-- The semifree tuples of the crystal of connections. -/
def connectionModel : LinePoint k × ConnectionTuples (lineDerivation k) ⥤ SemifreeTuples k :=
  connectionCrystal k ⋙ ModuleTuple.toSemifreeTuples k

variable (k) in
/-- The crystal of connections in the family of modules. -/
def connectionFamily :
    nerve (LinePoint k × ConnectionTuples (lineDerivation k)) ⟶ moduleFamily k :=
  nerveMap (connectionModel k) ≫ SemifreeTuples.toFamily k

/-- The algebras of the semifree tuples are those of the points. -/
theorem connectionModel_toAlgebra :
    connectionModel k ⋙ SemifreeTuples.toAlgebra k =
      CategoryTheory.Prod.fst _ _ ⋙ pointsModel k := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun p q g => heq_of_eq ?_
  refine InducedCategory.hom_ext ?_
  change (semifreeResolutionFunctor k).map ((connectionCrystal k).map g).algHom = _
  refine congrArg (semifreeResolutionFunctor k).map ?_
  exact (congrArg (· ≫ _) (pushTuple_algHom g.2 p.1)).trans (Category.id_comp _)

/-- The crystal lies over the algebras of the points. -/
theorem connectionFamily_toAlgebra :
    connectionFamily k ≫ moduleFamilyToAlgebra k =
      nerveMap (CategoryTheory.Prod.fst (LinePoint k) (ConnectionTuples (lineDerivation k))) ≫
        pointsMap k := by
  have h := congrArg (nerveMap (connectionModel k) ≫ ·) (tupleConstantForms_toAlgebra (k := k))
  refine h.trans ?_
  exact congrArg (fun F => nerveMap (F ⋙ algebraConstantForms k) ≫
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj) connectionModel_toAlgebra

/-- The crystal lies over the positions of the tuples. -/
theorem connectionFamily_toNFin :
    connectionFamily k ≫ moduleFamilyToNFin k =
      nerveMap (CategoryTheory.Prod.snd (LinePoint k) (ConnectionTuples (lineDerivation k))) ≫
        ConnectionTuples.toNFin (lineDerivation k) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact (tupleExtension_indexHom _ (op ⦋0⦌)).trans (connectionCrystal_map_indexHom _)

variable (X : ConnectionTuples (lineDerivation k)) {z w : LinePoint k} (f : z ⟶ w)

/-- The transport of one member, extended to the base change, is a quasi-isomorphism. -/
theorem quasiIsomorphisms_baseChangeLift_push (a : Fin X.index.card)
    (h : (fibreAt (X.obj a) z.pt).toDGModule ⟶ (fibreAt (X.obj a) w.pt).toDGModule.restrictScalars
      (DGModule.degreeZeroHom f.toAlgHom))
    (hh : ∀ i, h.toLinearMap ((fibreAt (X.obj a) z.pt).gen i).val =
      pushLin (X.obj a) f.toAlgHom w.pt (displacement f) (Finsupp.single i 1)) :
    DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k w.alg).obj
      (DGModule.baseChangeLift (DGModule.degreeZeroHom f.toAlgHom) h) := by
  let M := X.obj a
  let e := displacement f
  have he : IsNilpotent e := isNilpotent_displacement f
  let c : w.alg := w.pt + e
  let := ((fibreAt M z.pt).baseChange (DGModule.degreeZeroHom f.toAlgHom)).toDGModule.module
  let := (fibreAt M w.pt).toDGModule.module
  let L := (DGModule.baseChangeLift (DGModule.degreeZeroHom f.toAlgHom) h).toLinearMap
  let L' : (M.toSemifree.basis →₀ w.alg) →ₗ[k] (M.toSemifree.basis →₀ w.alg) :=
    pushLin M (AlgHom.id k w.alg) w.pt e
  let I : (M.toSemifree.basis →₀ w.alg) →ₗ[k] (M.toSemifree.basis →₀ w.alg) :=
    pushLin M (AlgHom.id k w.alg) c (-e)
  have hne : IsNilpotent (-e) := he.neg
  have hw : AlgHom.id k w.alg w.pt = c + -e := by
    rw [AlgHom.id_apply, add_neg_cancel_right]
  have hL : ∀ x, L x = L' x := fun x => by
    induction (show M.toSemifree.basis →₀ w.alg from x) using Finsupp.induction_linear with
    | zero => exact (map_zero L).trans (map_zero L').symm
    | add x y hx hy =>
      exact (map_add L x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add L' x y).symm)
    | single i r =>
      have e₁ : (Finsupp.single i r : M.toSemifree.basis →₀ w.alg) = r • Finsupp.single i 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      refine (congrArg L e₁).trans ((L.map_smul' r _).trans ?_)
      refine Eq.trans ?_ (pushLin_single M i r).symm
      refine congrArg (fun v : M.toSemifree.basis →₀ w.alg => r • v) ?_
      refine (DGModule.baseChangeLift_gen _ h i).trans ((hh i).trans ?_)
      exact (pushLin_single M i 1).trans (by rw [map_one, one_smul])
  have hgen : ∀ (b : w.alg) (i : M.toSemifree.basis),
      evalLin M b (Finsupp.single i 1) = Finsupp.single i 1 := fun b i => by
    rw [evalLin, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      AlgHom.toLinearMap_apply, map_one]
  have hI : ∀ x, I (L' x) = x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single i r =>
      show I (pushLin M (AlgHom.id k w.alg) w.pt e (Finsupp.single i r)) = _
      rw [pushLin_single, AlgHom.id_apply]
      show pushLin M (AlgHom.id k w.alg) c (-e) (r • _) = _
      rw [pushLin_smul, pushLin_transportGen M he hne hw, AlgHom.id_apply, AlgHom.id_apply,
        neg_add_cancel, transportGen_zero, hgen, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hI' : ∀ x, L' (I x) = x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single i r =>
      show pushLin M (AlgHom.id k w.alg) w.pt e (I (Finsupp.single i r)) = _
      rw [show I (Finsupp.single i r) = r • transportGen M c (-e) (Finsupp.single i 1) from
        (pushLin_single M i r).trans (by rw [AlgHom.id_apply]), pushLin_smul,
        pushLin_transportGen M hne he (show AlgHom.id k w.alg c = w.pt + e from rfl),
        AlgHom.id_apply, AlgHom.id_apply, add_neg_cancel, transportGen_zero, hgen,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  refine DGModule.quasiIsomorphisms_of_bijective ⟨fun x y hxy => ?_, fun y => ⟨I y, ?_⟩⟩
    fun n y hy => ⟨I y, ?_, ?_⟩
  · refine (hI x).symm.trans ((congrArg I ?_).trans (hI y))
    exact (hL x).symm.trans (hxy.trans (hL y))
  · exact (hL _).trans (hI' y)
  · intro i
    show I y i ∈ _
    have h₁ := pushLin_mem M (f := AlgHom.id k w.alg) (b := c) (a := w.pt) hne (x := y) hy
    exact h₁ i
  · exact (hL _).trans (hI' y)

/-- The transport of one member is given by a map of modules that extends to a quasi-isomorphism
out of the base change. -/
theorem exists_transportTuple_hom (a : Fin X.index.card) :
    ∃ h : (fibreAt (X.obj a) z.pt).toDGModule ⟶
        (fibreAt (X.obj a) w.pt).toDGModule.restrictScalars
          (DGModule.degreeZeroHom f.toAlgHom),
      (∀ x, ((transportTuple X f).maps a).toFun x = h.toLinearMap (x a).val) ∧
      DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k w.alg).obj
        (DGModule.baseChangeLift (DGModule.degreeZeroHom f.toAlgHom) h) := by
  obtain ⟨h, hh⟩ := MultilinearMap.exists_semilinear_hom_eq
    ((transportTuple X f).maps a) (a := a) (ModuleTuple.fibre_id a)
  refine ⟨h, hh, quasiIsomorphisms_baseChangeLift_push X f a h fun i => ?_⟩
  let y : ∀ b, ((crystalObj X z).obj b).Homog :=
    DGModule.slot (fun b => ((crystalObj X z).obj b).zeroHomog) a
      ((fibreAt (X.obj a) z.pt).gen i)
  have hy : y a = (fibreAt (X.obj a) z.pt).gen i := by simp [y]
  rw [← hy]
  refine (hh y).symm.trans ?_
  show pushLin (X.obj a) f.toAlgHom w.pt (displacement f) (y a).val = _
  rw [hy]
  rfl

/-- **The edges along maps of points are coCartesian.** -/
theorem isCoCartesianEdge_connectionModel :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreeTuples.edge ((connectionModel k).map (X := (z, X)) (Y := (w, X))
        (f, 𝟙 X))) := by
  have hcrys : (connectionCrystal k).map (X := (z, X)) (Y := (w, X)) (f, 𝟙 X) =
      transportTuple X f :=
    (congrArg (· ≫ _) (pushTuple_id z)).trans (Category.id_comp _)
  show IsCoCartesianEdge _ (SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
    ((connectionCrystal k).map (X := (z, X)) (Y := (w, X)) (f, 𝟙 X))))
  rw [hcrys]
  choose h hT hh using fun a => exists_transportTuple_hom X f a
  exact ModuleTuple.isCoCartesianEdge_toSemifreeTuples_map
    (M := fun b => fibreAt (X.obj b) z.pt) (N := fun b => fibreAt (X.obj b) w.pt)
    (transportTuple X f) rfl h hT hh
    (fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc)
    fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc

end DeRhamLine

end DerivedGeometry
