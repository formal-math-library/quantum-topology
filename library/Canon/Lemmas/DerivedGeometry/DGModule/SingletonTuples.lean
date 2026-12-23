import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero

/-!
# Tuples with one module of a complex

A complex of modules over an algebra gives the tuple with its one dg module over the algebra in
degree zero.  A semilinear map of complexes gives a map of these tuples, an isomorphism when the
map of algebras is one and the maps are bijective.  Composites out of tuples with one position
have no signs.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.ofComplexTuple`, `ofComplexTupleHom`, `ofComplexTupleIso`;
* `DerivedGeometry.ModuleTuple.comp_maps_toFun`: composites with one position.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

namespace ModuleTuple

variable {k : Type u} [CommRing k]

/-- With one position in the source the maps of a composite are the composites. -/
theorem comp_maps_toFun {X Y Z : ModuleTuple.{u} k} [Subsingleton (Fin X.index.card)]
    (f : X ⟶ Y) (g : Y ⟶ Z) (l : Fin Z.index.card) (x : ∀ a, (X.obj a).Homog) :
    ((f ≫ g).maps l).toFun x = (g.maps l).toFun (MultilinearMap.values f.maps x) := by
  refine Eq.trans (congrArg (fun e : ℤ => ((e.negOnePow : ℤˣ) : ℤ) •
    (g.maps l).toFun (MultilinearMap.values f.maps x)) (crossing_eq_zero _ ?_)) ?_
  · rintro a - b - ⟨hab, -⟩
    exact absurd hab (not_lt.2 (le_of_eq (Subsingleton.elim b a)))
  · rw [Int.negOnePow_zero, Units.val_one, one_smul]

variable {A B : CommAlgCat.{u} k} {L : CochainComplex (ModuleCat.{u} A) ℤ}
  {L' : CochainComplex (ModuleCat.{u} B) ℤ}

/-- The tuple with the one dg module of a complex. -/
abbrev ofComplexTuple (L : CochainComplex (ModuleCat.{u} A) ℤ) : ModuleTuple.{u} k :=
  ⟨(degreeZeroAlgebras k).obj A, FinPtd.of 1, fun _ => DGModule.ofComplex k L⟩

variable (φ : A ≅ B) (f : ∀ n, L.X n →ₛₗ[φ.hom.hom.toRingHom] L'.X n)
  (hf : ∀ i j x, f j ((L.d i j).hom x) = (L'.d i j).hom (f i x))

/-- The map of tuples of a semilinear map of complexes. -/
def ofComplexTupleHom {A B : CommAlgCat.{u} k} {L : CochainComplex (ModuleCat.{u} A) ℤ}
    {L' : CochainComplex (ModuleCat.{u} B) ℤ} (φ : A ⟶ B)
    (f : ∀ n, L.X n →ₛₗ[φ.hom.toRingHom] L'.X n)
    (hf : ∀ i j x, f j ((L.d i j).hom x) = (L'.d i j).hom (f i x)) :
    ofComplexTuple L ⟶ ofComplexTuple L' where
  algHom := (degreeZeroAlgebras k).map φ
  indexHom := 𝟙 (FinPtd.of 1)
  maps a := MultilinearMap.ofSemilinear ((degreeZeroAlgebras k).map φ).hom (ofComplexTuple L).obj a
    (ModuleTuple.fibre_id a) ((ofComplexTuple L').obj a)
    (DGModule.sumMap φ.hom f).toAddMonoidHom
    (fun {n u} hu => by
      obtain ⟨y, rfl⟩ := hu
      exact ⟨f (-n) y, (DGModule.sumMap_of _ _ n y).symm⟩)
    (fun r x => (DGModule.sumMap φ.hom f).map_smulₛₗ r x)
    (DGModule.sumMap_sumDifferential _ _ hf)

theorem ofComplexTupleHom_toFun {A B : CommAlgCat.{u} k}
    {L : CochainComplex (ModuleCat.{u} A) ℤ} {L' : CochainComplex (ModuleCat.{u} B) ℤ} (φ : A ⟶ B)
    (f : ∀ n, L.X n →ₛₗ[φ.hom.toRingHom] L'.X n)
    (hf : ∀ i j x, f j ((L.d i j).hom x) = (L'.d i j).hom (f i x)) (a : Fin 1)
    (x : ∀ b, ((ofComplexTuple L).obj b).Homog) :
    ((ofComplexTupleHom φ f hf).maps a).toFun x = DGModule.sumMap φ.hom f (x a).val :=
  rfl

section Iso

variable (hb : ∀ n, Function.Bijective (f n))

/-- The inverse of a bijective semilinear map of complexes, in each degree. -/
def inverseMap (n : ℤ) : L'.X n →ₛₗ[φ.inv.hom.toRingHom] L.X n where
  toFun := (Equiv.ofBijective _ (hb n)).symm
  map_add' x y := (hb n).1 (((Equiv.ofBijective _ (hb n)).apply_symm_apply (x + y)).trans
    (((f n).map_add _ _).trans (congrArg₂ (· + ·)
      ((Equiv.ofBijective _ (hb n)).apply_symm_apply x)
      ((Equiv.ofBijective _ (hb n)).apply_symm_apply y))).symm)
  map_smul' r x := (hb n).1 (((Equiv.ofBijective _ (hb n)).apply_symm_apply (r • x)).trans
    (((f n).map_smulₛₗ _ _).trans (congrArg₂ (· • ·)
      (congrArg (fun e : B ⟶ B => e.hom r) φ.inv_hom_id)
      ((Equiv.ofBijective _ (hb n)).apply_symm_apply x))).symm)

include hf in
theorem inverseMap_d (i j : ℤ) (x : L'.X i) :
    inverseMap φ f hb j ((L'.d i j).hom x) = (L.d i j).hom (inverseMap φ f hb i x) :=
  (hb j).1 (((Equiv.ofBijective _ (hb j)).apply_symm_apply _).trans
    (((congrArg (L'.d i j).hom ((Equiv.ofBijective _ (hb i)).apply_symm_apply x)).symm.trans
      (hf i j _).symm)))

/-- **Bijective semilinear maps over an isomorphism give isomorphisms of tuples.** -/
def ofComplexTupleIso : ofComplexTuple L ≅ ofComplexTuple L' where
  hom := ofComplexTupleHom φ.hom f hf
  inv := ofComplexTupleHom φ.inv (inverseMap φ f hb) (inverseMap_d φ f hf hb)
  hom_inv_id := by
    refine ModuleTuple.Hom.ext (((degreeZeroAlgebras k).map_comp φ.hom φ.inv).symm.trans
      ((congrArg (degreeZeroAlgebras k).map φ.hom_inv_id).trans ((degreeZeroAlgebras k).map_id A)))
      (Category.comp_id _) fun a x => ?_
    refine (comp_maps_toFun _ _ a x).trans ?_
    refine (DGModule.sumMap_sumMap φ.hom.hom f φ.inv.hom (inverseMap φ f hb)
      (φ.inv.hom.comp φ.hom.hom) (fun n =>
        { toFun := fun y => inverseMap φ f hb n (f n y)
          map_add' := fun y y' => by rw [map_add, map_add]
          map_smul' := fun r y => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl })
      (fun _ _ => rfl) (x a).val).symm.trans ?_
    exact DGModule.sumMap_eq_self _ _
      (fun n y => (Equiv.ofBijective _ (hb n)).symm_apply_apply y) _
  inv_hom_id := by
    refine ModuleTuple.Hom.ext (((degreeZeroAlgebras k).map_comp φ.inv φ.hom).symm.trans
      ((congrArg (degreeZeroAlgebras k).map φ.inv_hom_id).trans ((degreeZeroAlgebras k).map_id B)))
      (Category.comp_id _) fun a x => ?_
    refine (comp_maps_toFun _ _ a x).trans ?_
    refine (DGModule.sumMap_sumMap φ.inv.hom (inverseMap φ f hb) φ.hom.hom f
      (φ.hom.hom.comp φ.inv.hom) (fun n =>
        { toFun := fun y => f n (inverseMap φ f hb n y)
          map_add' := fun y y' => by rw [map_add, map_add]
          map_smul' := fun r y => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl })
      (fun _ _ => rfl) (x a).val).symm.trans ?_
    exact DGModule.sumMap_eq_self _ _
      (fun n y => (Equiv.ofBijective _ (hb n)).apply_symm_apply y) _

end Iso

end ModuleTuple

end DerivedGeometry

end
