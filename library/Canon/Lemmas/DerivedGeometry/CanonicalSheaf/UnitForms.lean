import Canon.Lemmas.DerivedGeometry.CanonicalModule.Functoriality
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.PairForms
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting

/-!
# Canonical homology of algebras as modules over themselves

Let the algebras of a diagram have homology in degree zero alone, and let a `d`-form on each of
these homology algebras generate the `d`-forms freely, naturally in the edges of the diagram.  Then
the algebras, as modules over themselves, have canonical homology of dimension `d` in degree zero.

## Main results

* `DerivedGeometry.bijective_smul_unitHomologyClass`: homology of degree zero is free on the unit;
* `DerivedGeometry.hasCanonicalHomology_unitSection_of_generators`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The class of the unit of an algebra in the homology of the algebra as a module. -/
def unitHomologyClass (A : CommDGAlgCat.{u} k) :
    (SemifreeModule.unit A.obj).toDGModule.homology 0 :=
  QuotientAddGroup.mk ⟨(Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ A.obj.carrier),
    SemifreeModule.single_mem_deg_unit (1 : CommDGAlgCat.zeroCycles A).2.1,
    (SemifreeModule.unit_d_single _).trans
      ((congrArg _ (1 : CommDGAlgCat.zeroCycles A).2.2).trans (Finsupp.single_zero _))⟩

/-- Homology of degree zero is generated freely by the class of the unit. -/
theorem bijective_smul_unitHomologyClass (A : CommDGAlgCat.{u} k) :
    Function.Bijective fun r : A.zeroHomology => r • unitHomologyClass A := by
  have hc : ∀ a : A.obj.carrier,
      a • (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ A.obj.carrier) =
        Finsupp.single PUnit.unit a := fun a => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨(injective_iff_map_eq_zero ((LinearMap.toSpanSingleton A.zeroHomology _
    (unitHomologyClass A)))).2 fun r hr => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hy, e⟩ := (DGModule.mk_eq_zero_iff _).1 hr
    change PUnit.{u + 1} →₀ A.obj.carrier at y
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨y PUnit.unit, SemifreeModule.mem_deg_unit_iff.1 hy, ?_⟩
    have h := e.trans (hc a.1)
    rw [Finsupp.unique_single y] at h
    exact Finsupp.single_injective PUnit.unit ((SemifreeModule.unit_d_single _).symm.trans h)
  · obtain ⟨⟨x, hx, hd⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    change PUnit.{u + 1} →₀ A.obj.carrier at x
    have e : x = Finsupp.single PUnit.unit (x PUnit.unit) := Finsupp.unique_single x
    exact ⟨CommDGAlgCat.toZeroHomology A ⟨x PUnit.unit, SemifreeModule.mem_deg_unit_iff.1 hx,
      Finsupp.single_injective PUnit.unit ((SemifreeModule.unit_d_single _).symm.trans
        ((congrArg _ e.symm).trans (Eq.trans hd (Finsupp.single_zero PUnit.unit).symm)))⟩,
      congrArg QuotientAddGroup.mk (Subtype.ext ((hc _).trans e.symm))⟩

/-- A map of algebras keeps the class of the unit. -/
theorem homologyMapAlong_unitHomologyClass {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) :
    DGModule.homologyMapAlong φ (DGModuleOver.Hom.map (SemifreePair.unitPairMap φ)) 0
      (unitHomologyClass R.1) = unitHomologyClass S.1 :=
  congrArg QuotientAddGroup.mk (Subtype.ext
    ((Finsupp.mapRange_single (hf := map_zero φ.hom.toAlgHom)).trans
      (congrArg (Finsupp.single PUnit.unit) (map_one φ.hom.toAlgHom))))

/-- Linear maps from the forms to the homology that send free generators to the classes of the
units commute with the maps induced by a map of algebras that keeps the generators. -/
theorem unitForms_natural {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) {d : ℕ}
    {ω : canonicalModule k R.1.zeroHomology d}
    (hω : Function.Surjective fun r : R.1.zeroHomology => r • ω)
    {L : canonicalModule k R.1.zeroHomology d →ₗ[R.1.zeroHomology]
      (SemifreeModule.unit R.1.obj).toDGModule.homology 0} (hL : L ω = unitHomologyClass R.1)
    {L' : canonicalModule k S.1.zeroHomology d →ₗ[S.1.zeroHomology]
      (SemifreeModule.unit S.1.obj).toDGModule.homology 0}
    (hL' : L' (canonicalModuleMap (CommDGAlgCat.zeroHomologyMap φ) d ω) = unitHomologyClass S.1)
    (η : canonicalModule k R.1.zeroHomology d) :
    L' (canonicalModuleMap (CommDGAlgCat.zeroHomologyMap φ) d η) =
      DGModule.homologyMapAlong φ (DGModuleOver.Hom.map (SemifreePair.unitPairMap φ)) 0 (L η) := by
  obtain ⟨r, rfl⟩ := hω η
  dsimp only
  rw [LinearMap.map_smulₛₗ, map_smul, map_smul, LinearMap.map_smulₛₗ, hL, hL',
    homologyMapAlong_unitHomologyClass]

/-- The value of the section of unit modules at an algebra is the vertex of the algebra and
itself. -/
theorem toFamily_unitPair (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (SemifreePair.toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ (SemifreePair.unitPair R)) =
      (unitSection k).app (op ⦋0⦌) (algebraVertex R) := by
  have e : (nerve (SemifreePair k)).δ (1 : Fin 2)
      (ComposableArrows.mk₁ (SemifreePair.unitPairMap (𝟙 R.1))) =
        ComposableArrows.mk₀ (SemifreePair.unitPair R) := ComposableArrows.ext₀ rfl
  rw [← e, ← (algebraEdge (𝟙 R.1)).src_eq]
  exact (SSet.δ_naturality_apply (SemifreePair.toFamily k) (1 : Fin 2) _).trans
    ((congrArg ((moduleFamily k).δ 1) (SemifreePair.edge_unitPairMap (𝟙 R.1))).trans
      (SSet.δ_naturality_apply (unitSection k) (1 : Fin 2) _).symm)

variable {K : SSet.{u + 1}} (g : K ⟶ DGAlgebra k) (P : Set (K _⦋0⦌)) {d : ℕ}

/-- **Algebras with free generators of their forms have canonical homology.**  On a set of
vertices where the algebras of a diagram have homology in degree zero alone, let `d`-forms on
these homology algebras, natural in the edges, generate all freely.  Then the algebras as modules
over themselves have canonical homology of dimension `d` in degree zero there. -/
theorem hasCanonicalHomology_unitSection_of_generators
    (hvan : ∀ y ∈ P, ∀ m : ℤ, m ≠ 0 → Subsingleton ((algebraOf (g.app _ y)).1.homologyModule m))
    (ω : ∀ y ∈ P, canonicalModule k (algebraOf (g.app _ y)).1.zeroHomology d)
    (hω : ∀ y hy, Function.Bijective fun r : (algebraOf (g.app _ y)).1.zeroHomology => r • ω y hy)
    (hnat : ∀ y y' hy hy' (e : SSet.Edge y y')
      (φ : (algebraOf (g.app _ y)).1 ⟶ (algebraOf (g.app _ y')).1),
      (algebraEdge φ).edge = g.app _ e.edge →
        canonicalModuleMap (CommDGAlgCat.zeroHomologyMap φ) d (ω y hy) = ω y' hy') :
    HasCanonicalHomology (g ≫ unitSection k) P d 0 := by
  let A : K _⦋0⦌ → CommDGAlgCat.{u} k := fun y => (algebraOf (g.app _ y)).1
  let E : ∀ y hy, (A y).zeroHomology ≃ₗ[(A y).zeroHomology]
      canonicalModule k (A y).zeroHomology d := fun y hy =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (ω y hy)) (hω y hy)
  let L : ∀ y hy, canonicalModule k (A y).zeroHomology d →ₗ[(A y).zeroHomology]
      (SemifreeModule.unit (A y).obj).toDGModule.homology 0 := fun y hy =>
    (LinearMap.toSpanSingleton _ _ (unitHomologyClass (A y))).comp (E y hy).symm.toLinearMap
  have hL : ∀ y hy, L y hy (ω y hy) = unitHomologyClass (A y) := fun y hy =>
    (congrArg (· • unitHomologyClass (A y)) ((E y hy).symm_apply_eq.2
      (show ω y hy = (1 : (A y).zeroHomology) • ω y hy from (one_smul _ _).symm))).trans
        (one_smul _ _)
  have hbij : ∀ y hy, Function.Bijective (L y hy) := fun y hy =>
    (bijective_smul_unitHomologyClass _).comp (E y hy).symm.bijective
  obtain ⟨L', hnat', hbij', hvan', -⟩ := SemifreePair.exists_levelForms (d := d) (n := 0)
    (fun y => (g ≫ unitSection k).app _ y)
    (fun y => SemifreePair.unitPair (algebraOf (g.app _ y)))
    (fun y => (toFamily_unitPair _).trans (congrArg ((unitSection k).app (op ⦋0⦌))
      (algebraVertex_algebraOf (g.app _ y)))) (· ∈ P) L
  refine ⟨fun y hy a => (LinearEquiv.ofBijective (L' y hy a) (hbij' y hy a (hbij y hy))).symm,
    fun y hy a m hm => hvan' y m ?_ a, fun y y' hy hy' e c c' hcc x x' hxx' => ?_⟩
  · have := hvan y hy m hm
    exact (SemifreeModule.unitClass_bijective _ m).1.subsingleton
  · obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (SSet.Edge.mk (e.map g).edge
      ((e.map g).src_eq.trans (algebraVertex_algebraOf _).symm)
      ((e.map g).tgt_eq.trans (algebraVertex_algebraOf _).symm))
    rw [LinearEquiv.symm_apply_eq]
    refine (hnat' y y' hy hy' (e.map (g ≫ unitSection k)) (SemifreePair.unitPairMap φ)
      ((SemifreePair.edge_unitPairMap φ).trans (congrArg _ hφ))
      (unitForms_natural φ (hω y hy).2 (hL y hy)
        ((congrArg (L y' hy') (hnat y y' hy hy' e φ hφ)).trans (hL y' hy'))) c c' hcc x x' hxx' _
      ?_).symm
    exact (LinearEquiv.ofBijective (L' y hy c) (hbij' y hy c (hbij y hy))).apply_symm_apply _

end DerivedGeometry

end
