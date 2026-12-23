import Canon.DerivedGeometry.NegatedSheaves
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.ModuleDescentUnits
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.PairEdgeInjective
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# The structure sheaf and descent data of the rings with signs

A sign at each leg of a point of an atlas, the product of two signs being constant along maps of
points of the overlaps, gives a descent datum of the rings themselves, glued by the products.
Along a map of dg points the structure sheaf sends the generator to the generator, so its
homology in degree zero is the ring of the point.

## Main definitions and results

* `DerivedGeometry.signedDatum π q u s hs`: the descent datum of a family of signs.
* `DerivedGeometry.apply_unitGen_of_edge`: the structure sheaf on maps of dg points.
* `DerivedGeometry.freeZeroEquiv R`: the homology in degree zero of the free module.
* `DerivedGeometry.Prestack.signedEquiv`: the identification at a dg point, linear
  (`signedEquiv_smul`) and natural (`signedEquiv_natural`).
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat CoherentNerve
open scoped TensorProduct ChangeOfRings

noncomputable section

namespace DerivedGeometry

/-- A sign, as a unit of a ring. -/
abbrev signUnit (S : Type u) [CommRing S] (ε : ℤˣ) : Sˣ :=
  Units.map (Int.castRingHom S).toMonoidHom ε

/-- A sign, as an automorphism of a ring as a module over itself. -/
def signIso (S : Type u) [CommRing S] (ε : ℤˣ) : ModuleCat.of S S ≅ ModuleCat.of S S :=
  (LinearEquiv.smulOfUnit (R := S) (M := S) (signUnit S ε)).toModuleIso

theorem signIso_hom_apply (S : Type u) [CommRing S] (ε : ℤˣ) (a : S) :
    (signIso S ε).hom a = ((ε : ℤ) : S) * a := rfl

/-- The signed identification of the extension of a ring on `1 ⊗ r`. -/
theorem extendUnitSign_oneTmul {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (ε : ℤˣ)
    (r : R) :
    (extendUnitIso f ≪≫ signIso S ε).toLinearEquiv (ModuleCat.oneTmul f (ModuleCat.of R R) r) =
      ((ε : ℤ) : S) * f r := by
  refine (congrArg (signIso S ε).hom (extendUnitHom_oneTmul f r)).trans ?_
  exact signIso_hom_apply S ε (f r)

/-- The extensions of two rings to a third, identified up to a sign. -/
abbrev signedIso {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S] (f : R →+* S)
    (f' : R' →+* S) (ε : ℤˣ) : (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ≅
      (ModuleCat.extendScalars f').obj (ModuleCat.of R' R') :=
  unitIso f f' (signUnit S ε)

/-- An identification of two rings up to the product of two signs takes the one sign to the
other. -/
theorem extendUnitSign_signedIso {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S]
    (f : R →+* S) (f' : R' →+* S) (ε ε' : ℤˣ)
    (m : (ModuleCat.extendScalars f).obj (ModuleCat.of R R)) :
    (extendUnitIso f' ≪≫ signIso S ε').toLinearEquiv ((signedIso f f' (ε * ε')).hom m) =
      (extendUnitIso f ≪≫ signIso S ε).toLinearEquiv m := by
  refine (congrArg (signIso S ε').hom
    (ConcreteCategory.congr_hom (extendUnitIso f').inv_hom_id _)).trans ?_
  refine (signIso_hom_apply S ε' _).trans ?_
  change ((ε' : ℤ) : S) * ((((ε * ε' : ℤˣ) : ℤ) : S) * extendUnitHom f m) =
    ((ε : ℤ) : S) * extendUnitHom f m
  rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, mul_comm ε ε', ← mul_assoc,
    Int.units_mul_self, one_mul]

section Datum

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type (u + 1)} (v : ι → Y _⦋0⦌) [Fact (leftFibrations q)]
  (s : ∀ (i : ι) (z : Y _⦋0⦌), PointOver v i z → ℤˣ)
  (hs : ∀ (i j : ι) (w w' : (overlap v i j : SSet.{u + 1}) _⦋0⦌), SSet.Edge w w' →
    s i _ (overlap.fst w') * s j _ (overlap.snd w') =
      s i _ (overlap.fst w) * s j _ (overlap.snd w))

/-- The descent datum of the rings glued by the products of the signs of the legs. -/
def signedDatum : ModuleDescentDatum π q v :=
  OverlapUnits.datum
    { unit i j w := signUnit _ (s i _ (overlap.fst w) * s j _ (overlap.snd w))
      natural i j w w' e := (map_intCast _ _).trans (by rw [hs i j w w' e]; rfl)
      cocycle i j l w := by
        have h (a b c : ℤˣ) : a * c = a * b * (b * c) := by
          rw [mul_assoc, ← mul_assoc b, Int.units_mul_self, one_mul]
        exact (congrArg (signUnit _) (h _ _ _)).trans (map_mul _ _ _) }

/-- Its isomorphisms on `1 ⊗ 1`. -/
theorem signedDatum_iso_oneTmul_one (i j : ι) (z : Y _⦋0⦌) (x : PointOver v i z)
    (y : PointOver v j z) : ((signedDatum π q v s hs).iso i j z x y).hom
      (ModuleCat.oneTmul (projectionMap π q v x) ((signedDatum π q v s hs).obj i)
        (1 : pointRing π q (v i))) =
    (((s i z x * s j z y : ℤˣ) : ℤ) : pointRing π q z) •
      ModuleCat.oneTmul (projectionMap π q v y) ((signedDatum π q v s hs).obj j)
        (1 : pointRing π q (v j)) :=
  unitIso_extendOne _ _ _

end Datum

/-- Along an edge of the slice under a member the maps of rings of the legs commute. -/
theorem projectionMap_of_sliceEdge {k : Type u} [CommRing k] {B Y : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : Y ⟶ B) {ι : Type (u + 1)} (v : ι → Y _⦋0⦌) {i : ι}
    {z z' : Y _⦋0⦌} (x : PointOver v i z) (x' : PointOver v i z') (e : SSet.Edge x.1 x'.1)
    (ε : SSet.Edge z z') (he : (e.map (atlasMap v i)).edge = ε.edge) (r : pointRing π q (v i)) :
    projectionMap π q v x' r = (pointMap π q ε).hom (projectionMap π q v x r) := by
  obtain ⟨x, rfl⟩ := x
  obtain ⟨x', rfl⟩ := x'
  obtain rfl : ε = e.map (atlasMap v i) := SSet.Edge.ext he.symm
  exact (congrArg (fun φ => φ.hom r) (homEquiv_map_slicePointEdge (q ≫ π) e)).symm

section Generator

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The generator of the free module on one generator of degree zero. -/
abbrev unitGen (A : DGAlgCat.{u} k) : (SemifreeModule.unit A).toDGModule.carrier :=
  (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ A.carrier)

theorem unitGen_mem (A : DGAlgCat.{u} k) : unitGen A ∈ (SemifreeModule.unit A).toDGModule.deg 0 :=
  SemifreeModule.single_mem (SemifreeModule.unit A) SetLike.GradedOne.one_mem (zero_add _)

/-- A map of pairs whose edge is that of the section of free modules fixes the generator. -/
theorem apply_unitGen_of_edge
    (f : (⟨R, SemifreeModule.unit R.1.obj⟩ : SemifreePair k) ⟶ ⟨S, SemifreeModule.unit S.1.obj⟩)
    (h : SemifreePair.edge f = (freeSection fun _ : PUnit.{u + 1} => (0 : ℤ)).app _
      (algebraEdge (SemifreePair.algMap f)).edge) :
    DGModuleOver.Hom.apply f (unitGen R.1.obj) = unitGen S.1.obj := by
  let φ := SemifreePair.algMap f
  let g := (SemifreePair.toTuples k ⋙ tupleConstantForms k).map f
  let g' := (CoherentNerve.underlying (freeFunctor fun _ : PUnit.{u + 1} => (0 : ℤ))).map
    (algebraMapHom φ)
  have hg : g = g' := by
    have e : (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
        (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g') := by
      have h₁ : SemifreePair.edge f =
          (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
        congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      refine h₁.symm.trans (h.trans ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1}
          (freeFunctor fun _ : PUnit.{u + 1} => (0 : ℤ))) (op ⦋1⦌))
            (ComposableArrows.mk₁ (algebraMapHom φ))).trans ?_
      exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact Arrow.mk_injective _ _ (congrArg
      (fun F : ComposableArrows (moduleTuples k).Obj 1 =>
        Arrow.mk (F.map (homOfLE (Fin.zero_le (1 : Fin 2)))))
      (CoherentNerve.ofNerve_app_injective _ (op ⦋1⦌) e))
  have h0 : tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌) =
      freeLevel (formsMap φ (op ⦋0⦌)) := by
    refine (congrArg (fun m : (show (moduleTuples k).Obj from
      freeSectionTuple (fun _ : PUnit.{u + 1} => (0 : ℤ)) R) ⟶
        freeSectionTuple (fun _ : PUnit.{u + 1} => (0 : ℤ)) S => m.1.app (op ⦋0⦌)) hg).trans ?_
    exact congrArg (fun m => m.1.app (op ⦋0⦌))
      (CoherentNerve.underlying_map (freeFunctor fun _ : PUnit.{u + 1} => (0 : ℤ))
        (algebraMapHom φ))
  have hne : Koszul.fibre (tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌)).indexHom (0 : Fin 1) =
      ({(0 : Fin 1)} : Finset (Fin 1)) := by
    rw [tupleExtension_indexHom]
    exact ModuleTuple.fibre_id.{u} (0 : Fin 1)
  have hf := SemifreePair.coe_onDegree_tupleExtension f (op ⦋0⦌) 0 hne (unitGen_mem R.1.obj)
  refine Finsupp.mapRange_injective _ (map_zero _) DGModule.constIncl_zero_bijective.1
    (hf.symm.trans ((congrArg Subtype.val
      (DFunLike.congr_fun (ModuleTuple.onDegree_congr _ _ 0 h0 (h0 ▸ hne)) _)).trans ?_))
  refine (ModuleTuple.coe_onDegree (freeLevel (deg := fun _ : PUnit.{u + 1} => (0 : ℤ))
    (formsMap φ (op ⦋0⦌))) _ 0 _ (DGModule.slot (fun _ => ⟨0, 0, zero_mem _⟩) (0 : Fin 1)
    ⟨0, _, Subtype.property _⟩) (Function.update_self ..)).trans ?_
  change Finsupp.mapRange _ (map_zero _)
      (Finsupp.mapRange _ (map_zero _) (Finsupp.single PUnit.unit 1)) =
    Finsupp.mapRange _ (map_zero _) (Finsupp.single PUnit.unit 1)
  simp only [Finsupp.mapRange_single]
  refine congrArg (Finsupp.single PUnit.unit) (Eq.trans ?_
    (map_one ((constIncl S.1).app (op ⦋0⦌)).hom.toAlgHom).symm)
  exact (congrArg (formsMap φ (op ⦋0⦌)).hom.toAlgHom
    (map_one ((constIncl R.1).app (op ⦋0⦌)).hom.toAlgHom)).trans
      (map_one (formsMap φ (op ⦋0⦌)).hom.toAlgHom)

/-- The class of the generator. -/
def unitClass (R : CommDGAlgCat.{u} k) : (SemifreeModule.unit R.obj).toDGModule.homology 0 :=
  QuotientAddGroup.mk ⟨unitGen R.obj, unitGen_mem R.obj,
    (extendD_zero_single R.obj _ (fun _ => rfl) PUnit.unit 1).trans
      ((congrArg _ (DGAlgCat.d_unit R.obj)).trans (Finsupp.single_zero _))⟩

/-- The homology in degree zero of the free module on one generator of degree zero is that of the
algebra. -/
def freeZeroEquiv (R : CommDGAlgCat.{u} k) :
    R.zeroHomology ≃ₗ[R.zeroHomology] (SemifreeModule.unit R.obj).toDGModule.homology 0 :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (unitClass R)) <| by
    let M := (SemifreeModule.unit R.obj).toDGModule
    have hco : ∀ y : PUnit.{u + 1} →₀ R.obj.carrier,
        SemifreeModule.extendD R.obj (fun _ : PUnit.{u + 1} => 0) y PUnit.unit =
          R.obj.d (y PUnit.unit) := fun y => by
      conv_lhs => rw [Finsupp.unique_single y]
      rw [extendD_zero_single R.obj _ (fun _ => rfl) PUnit.unit]
      simp [PUnit.default_eq_unit]
    have key : ∀ (a : R.obj.carrier) (p : PUnit.{u + 1} →₀ R.obj.carrier),
        p = Finsupp.single PUnit.unit a → (p : PUnit.{u + 1} →₀ R.obj.carrier) PUnit.unit = a :=
      fun a p h => h ▸ Finsupp.single_eq_same
    have hmem : ∀ {n m : ℤ} {c : R.obj.carrier}, n = m → c ∈ R.obj.deg n → c ∈ R.obj.deg m :=
      fun h hc => h ▸ hc
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨y, hy, e⟩ := (DGModule.mk_eq_zero_iff (M := M) _).1 hc
      refine Ideal.Quotient.eq_zero_iff_mem.2
        ⟨(show PUnit.{u + 1} →₀ R.obj.carrier from y) PUnit.unit, ?_, ?_⟩
      · exact hmem (show (0 : ℤ) + 1 - 0 = 1 by decide) (hy PUnit.unit)
      · refine (hco y).symm.trans ((congrArg (fun z : PUnit.{u + 1} →₀ R.obj.carrier =>
          z PUnit.unit) e).trans ?_)
        exact (key (a.1 * 1) _ (Finsupp.smul_single _ _ _)).trans (mul_one _)
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
      refine ⟨CommDGAlgCat.toZeroHomology R
        ⟨(show PUnit.{u + 1} →₀ R.obj.carrier from x.1) PUnit.unit,
          hmem (sub_zero 0) (x.2.1 PUnit.unit), by
            rw [← hco]
            exact congrArg (fun z : PUnit.{u + 1} →₀ R.obj.carrier => z PUnit.unit) x.2.2⟩, ?_⟩
      refine congrArg QuotientAddGroup.mk
        (Subtype.ext (Finsupp.ext (α := PUnit.{u + 1}) fun _ => ?_))
      exact key _ _ ((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _)))

/-- It sends one to the class of the generator. -/
theorem freeZeroEquiv_one (R : CommDGAlgCat.{u} k) : freeZeroEquiv R 1 = unitClass R :=
  LinearMap.toSpanSingleton_apply_one (R.zeroHomology) _ (unitClass R)

/-- A map of pairs that fixes the generator acts on the homology in degree zero as its map of
algebras. -/
theorem homologyMapAlong_freeZeroEquiv
    (f : (⟨R, SemifreeModule.unit R.1.obj⟩ : SemifreePair k) ⟶ ⟨S, SemifreeModule.unit S.1.obj⟩)
    (h : DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0
      (unitClass R.1) = unitClass S.1) (b : R.1.zeroHomology) :
    DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0
        (freeZeroEquiv R.1 b) =
      freeZeroEquiv S.1 (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap f) b) :=
  ((DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0).map_smulₛₗ
    b (unitClass R.1)).trans
      (congrArg (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap f) b • ·) h)

end Generator

section Transport

variable {A B V H : Type u} [CommRing A] [CommRing B] [AddCommGroup V] [Module A V]
  [AddCommGroup H] [Module B H] (L : V ≃ₗ[A] A) (ρ : B ≃+* A) (F : B ≃ₗ[B] H)

/-- Free modules of rank one over identified rings, as identified groups. -/
def transportEquiv : V ≃+ H :=
  L.toAddEquiv.trans (ρ.symm.toAddEquiv.trans F.toAddEquiv)

theorem transportEquiv_apply (m : V) : transportEquiv L ρ F m = F (ρ.symm (L m)) :=
  rfl

theorem transportEquiv_smul (r : B) (m : V) :
    transportEquiv L ρ F (ρ r • m) = r • transportEquiv L ρ F m := by
  rw [transportEquiv_apply, transportEquiv_apply, map_smul, smul_eq_mul, map_mul,
    RingEquiv.symm_apply_apply, ← smul_eq_mul, map_smul]

end Transport

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) {ι : Type (u + 1)}
  (v : ι → Y.points _⦋0⦌)

/-- The module of the structure sheaf at a dg point is free on one generator of degree zero. -/
theorem eq_unit_of_valueTuple_freeSheaf (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    {M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj}
    (hM : valueTuple Y (freeSheaf Y 0) w = oneTuple (algebraOf ((dgPoints.algebra Y).app _ w)) M) :
    M = SemifreeModule.unit (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj :=
  eq_of_heq (SemifreePair.mk.injEq .. |>.mp (SemifreePair.tuple_injective
    (X := ⟨_, M⟩) (Y := ⟨_, SemifreeModule.unit (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj⟩)
      (hM.symm.trans (valueTuple_freeSheaf Y 0 w)))).2

/-- A map of pairs that is the map of the structure sheaf along a map of dg points lies over the
map of algebras of that map. -/
theorem algebra_edge_of_sectionMap {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge w w') {P Q : SemifreePair k} (f : P ⟶ Q)
    (hf : SemifreePair.edge f = (sectionMap Y (freeSheaf Y 0)).app _ E.edge) :
    (dgPoints.algebra Y).app _ E.edge = (algebraEdge (SemifreePair.algMap f)).edge ∧
      SemifreePair.edge f = (freeSection fun _ : PUnit.{u + 1} => (0 : ℤ)).app _
        (algebraEdge (SemifreePair.algMap f)).edge := by
  have hs : sectionMap Y (freeSheaf Y 0) =
      dgPoints.algebra Y ≫ freeSection fun _ : PUnit.{u + 1} => (0 : ℤ) :=
    (homVertexEquiv _ _).symm_apply_apply _
  have h : (dgPoints.algebra Y).app _ E.edge = (algebraEdge (SemifreePair.algMap f)).edge :=
    ((congrArg ((moduleFamilyToAlgebra k).app _) (hf.trans
      (congrArg (fun φ : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k =>
        φ.app _ E.edge) hs))).symm.trans (Prestack.moduleFamilyToAlgebra_edge f))
  refine ⟨h, (hf.trans (congrArg (fun φ : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k =>
    φ.app _ E.edge) hs)).trans ?_⟩
  exact congrArg ((freeSection fun _ : PUnit.{u + 1} => (0 : ℤ)).app _) h

/-- The extension of the ring of a member along a leg at a dg point, as the homology in degree
zero of the free module over the algebra of the point, times a sign. -/
def signedEquiv {i : ι} (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : PointOver v i ((dgPoints.point Y).app _ w)) (ε : ℤˣ) :
    (ModuleCat.extendScalars (projectionMap (animatedAlgebras.piZero k) Y.proj v x)).obj
        (ModuleCat.of (pointRing (animatedAlgebras.piZero k) Y.proj (v i))
          (pointRing (animatedAlgebras.piZero k) Y.proj (v i))) ≃+
      (SemifreeModule.unit
        (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj).toDGModule.homology 0 :=
  transportEquiv (extendUnitIso _ ≪≫ signIso _ ε).toLinearEquiv
    (dgPoints.pointRingEquiv w).toRingEquiv (freeZeroEquiv _)

/-- It is linear. -/
theorem signedEquiv_smul {i : ι} (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : PointOver v i ((dgPoints.point Y).app _ w)) (ε : ℤˣ)
    (r : (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology) (m) :
    signedEquiv Y v w x ε (dgPoints.pointRingEquiv w r • m) = r • signedEquiv Y v w x ε m :=
  transportEquiv_smul (extendUnitIso _ ≪≫ signIso _ ε).toLinearEquiv
    (dgPoints.pointRingEquiv w).toRingEquiv (freeZeroEquiv _) r m

/-- The identifications at two legs correspond under the gluing by the product of their signs. -/
theorem signedEquiv_signedIso {i j : ι} (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : PointOver v i ((dgPoints.point Y).app _ w))
    (y : PointOver v j ((dgPoints.point Y).app _ w)) (ε ε' : ℤˣ) (m) :
    signedEquiv Y v w y ε' ((signedIso (projectionMap (animatedAlgebras.piZero k) Y.proj v x)
      (projectionMap (animatedAlgebras.piZero k) Y.proj v y) (ε * ε')).hom m) =
        signedEquiv Y v w x ε m := by
  rw [signedEquiv, signedEquiv, transportEquiv_apply, transportEquiv_apply,
    extendUnitSign_signedIso]

/-- It commutes with the maps of the structure sheaf. -/
theorem signedEquiv_natural {i : ι} {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge w w') (x : PointOver v i ((dgPoints.point Y).app _ w))
    (x' : PointOver v i ((dgPoints.point Y).app _ w')) (e : SSet.Edge x.1 x'.1)
    (he : (e.map (atlasMap v i)).edge = (E.map (dgPoints.point Y)).edge) (ε : ℤˣ)
    (f : (⟨algebraOf ((dgPoints.algebra Y).app _ w),
        SemifreeModule.unit (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj⟩ : SemifreePair k) ⟶
      ⟨algebraOf ((dgPoints.algebra Y).app _ w'),
        SemifreeModule.unit (algebraOf ((dgPoints.algebra Y).app _ w')).1.obj⟩)
    (hf : SemifreePair.edge f = (sectionMap Y (freeSheaf Y 0)).app _ E.edge)
    (r : pointRing (animatedAlgebras.piZero k) Y.proj (v i)) :
    signedEquiv Y v w' x' ε (ModuleCat.oneTmul
        (projectionMap (animatedAlgebras.piZero k) Y.proj v x')
        (ModuleCat.of _ (pointRing (animatedAlgebras.piZero k) Y.proj (v i))) r) =
      DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0
        (signedEquiv Y v w x ε (ModuleCat.oneTmul
          (projectionMap (animatedAlgebras.piZero k) Y.proj v x)
          (ModuleCat.of _ (pointRing (animatedAlgebras.piZero k) Y.proj (v i))) r)) := by
  obtain ⟨hE, hf'⟩ := algebra_edge_of_sectionMap Y E f hf
  have hgen : DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0
      (unitClass _) = unitClass _ :=
    congrArg QuotientAddGroup.mk (Subtype.ext (apply_unitGen_of_edge f hf'))
  rw [signedEquiv, signedEquiv, transportEquiv_apply, transportEquiv_apply,
    extendUnitSign_oneTmul, extendUnitSign_oneTmul]
  refine Eq.trans ?_ (homologyMapAlong_freeZeroEquiv f hgen _).symm
  refine congrArg (freeZeroEquiv _) ((dgPoints.pointRingEquiv w').toRingEquiv.injective ?_)
  rw [RingEquiv.apply_symm_apply]
  refine Eq.trans ?_ (dgPoints.pointMap_pointRingEquiv E hE _)
  refine Eq.trans ?_ (congrArg (pointMap (animatedAlgebras.piZero k) Y.proj
    (E.map (dgPoints.point Y))).hom ((dgPoints.pointRingEquiv w).apply_symm_apply _)).symm
  rw [map_mul, map_intCast]
  exact congrArg (((ε : ℤ) : pointRing (animatedAlgebras.piZero k) Y.proj
    ((dgPoints.point Y).app _ w')) * ·)
      (projectionMap_of_sliceEdge (animatedAlgebras.piZero k) Y.proj v x x' e _ he r)

end Prestack

end DerivedGeometry
