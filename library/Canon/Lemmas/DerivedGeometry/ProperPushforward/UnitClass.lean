import Canon.Lemmas.DerivedGeometry.ProperPushforward.CounitHomology
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitHomology
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ValueHomology
import Canon.Lemmas.DerivedGeometry.UnitSheaf

/-!
# The class of one in the homology of a pushforward

Let `π : W ⟶ Z` be a map of prestacks, `G` a functor on sheaves with a transformation `π^* G ⟶ 𝟭`
and `η : O ⟶ G O` the adjunct of the identity of structure sheaves.  The image of one under `η` is
a class in the homology of degree zero of `G O` at every dg point, natural in the point.  Along an
arrow `c : z ⟶ π x` on which the transformation is bijective it goes to one, so it generates the
homology at `z` as soon as `c` is onto on homology rings of degree zero, with annihilator the
kernel of `c`.

## Main definitions and results

* `DerivedGeometry.Prestack.structureOne Y y`: the class of one of the structure sheaf.
* `DerivedGeometry.Prestack.pushforwardOne`: its image under `η`; `pushforwardOne_map`: natural.
* `DerivedGeometry.Prestack.counitHomologyIn_pushforwardOne`: it goes to one.
* `DerivedGeometry.Prestack.exists_smul_pushforwardOne`,
  `DerivedGeometry.Prestack.smul_pushforwardOne_eq_zero_iff`: generation and annihilator.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreePair

/-- The class of one in `H₀` of an algebra. -/
abbrev oneClass (R : CommDGAlgCat.{u} k) : R.homologyModule 0 :=
  ⟨1, (R.homologyZero).one_mem⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- Homology in degree zero of an algebra and itself is free on the class of one. -/
theorem bijective_smul_one {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P : SemifreePair k}
    (h : P = unitPair R) :
    Function.Bijective fun a : (P.ringHomologyIn 0).ring =>
      a • (unitClassEquiv 0 h).symm (oneClass R.1) := by
  subst h
  have key : ∀ a : R.1.zeroHomology, (unitClassEquiv 0 (rfl : unitPair R = unitPair R))
      (a • (unitClassEquiv 0 (rfl : unitPair R = unitPair R)).symm (oneClass R.1)) =
        (⟨(CommDGAlgCat.zeroClassEquiv R.1 a).1, (CommDGAlgCat.zeroClassEquiv R.1 a).2⟩ :
          R.1.homologyModule 0) := fun a => by
    refine (congrArg (CommDGAlgCat.selfClass R.1 0)
      ((DGModule.homologyMapDegree (SemifreeModule.unitCoefficient R.1) 0).map_smul a _)).trans
      ((CommDGAlgCat.selfClass_smul 0 a _).trans ?_)
    refine (congrArg (CommDGAlgCat.zeroClassEquiv R.1 a • ·)
      ((unitClassEquiv 0 (rfl : unitPair R = unitPair R)).apply_symm_apply _)).trans ?_
    exact Subtype.ext (mul_one _)
  refine ⟨fun a b hab => (CommDGAlgCat.zeroClassEquiv R.1).injective (Subtype.ext ?_), fun v => ?_⟩
  · exact congrArg Subtype.val ((key a).symm.trans ((congrArg _ hab).trans (key b)))
  · let r := unitClassEquiv 0 (rfl : unitPair R = unitPair R) v
    obtain ⟨a, ha⟩ := (CommDGAlgCat.zeroClassEquiv R.1).surjective ⟨r.1, r.2⟩
    refine ⟨a, (unitClassEquiv 0 (rfl : unitPair R = unitPair R)).injective ((key a).trans ?_)⟩
    exact Subtype.ext (congrArg Subtype.val ha :)

/-- The class of one does not depend on the presentation of the pair. -/
theorem map_eqToHom_one {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P P' : SemifreePair k}
    (h : P = unitPair R) (h' : P' = unitPair R') (e : P.ringHomology = P'.ringHomology)
    (hP : P = P') :
    (eqToHom e).map ((unitClassEquiv 0 h).symm (oneClass R.1)) =
      (unitClassEquiv 0 h').symm (oneClass R'.1) := by
  subst hP h
  obtain rfl : R = R' := congrArg SemifreePair.alg h'
  rfl

end SemifreePair

namespace Prestack

variable [Algebra ℚ k]

/-- The algebra of a dg point. -/
abbrev pointAlgebra (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  (exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)).choose

omit [Algebra ℚ k] in
theorem algebra_eq_pointAlgebra (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints.algebra Y).app _ y = algebraVertex (pointAlgebra Y y) :=
  (exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)).choose_spec.symm

/-- The class of one in the homology of the structure sheaf at a dg point. -/
def structureOne (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((sheafHomologyIn 0 Y).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk (structureSheaf Y))).module :=
  (structureHomology 0 (algebra_eq_pointAlgebra Y y)).symm (SemifreePair.oneClass _)

/-- Homology in degree zero of the structure sheaf is free on the class of one. -/
theorem bijective_smul_structureOne (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective fun a : ((sheafHomologyIn 0 Y).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk (structureSheaf Y))).ring =>
        a • structureOne Y y :=
  SemifreePair.bijective_smul_one (ofVertex_structureSheaf (algebra_eq_pointAlgebra Y y))

/-- The class of one is natural in the point. -/
theorem structureOne_map (Y : Prestack k) {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (c : SSet.Edge y y') :
    ((sheafHomologyIn 0 Y).map (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
      (𝟙 (HomotopyCategory.mk (structureSheaf Y))))).map (structureOne Y y) =
        structureOne Y y' := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((c.map (dgPoints.algebra Y)).ofEq
    (algebra_eq_pointAlgebra Y y) (algebra_eq_pointAlgebra Y y'))
  refine (structureHomology 0 (algebra_eq_pointAlgebra Y y')).injective ?_
  rw [structureHomology_map 0 c φ (algebra_eq_pointAlgebra Y y) (algebra_eq_pointAlgebra Y y')
    hφ.symm]
  simp only [structureOne, AddEquiv.apply_symm_apply]
  exact Subtype.ext (map_one (CommDGAlgCat.homologyZeroMap φ) |> congrArg Subtype.val :)

variable {W Z : Prestack k} (π : W ⟶ Z)

/-- The structure sheaf pulls back to the structure sheaf. -/
theorem underlyingPullback_structureSheaf :
    (underlyingPullback π).app _ (structureSheaf Z) = structureSheaf W :=
  Subtype.ext (pullback_structureSheaf π)

/-- The structure sheaf pulls back to the structure sheaf, in the homotopy categories. -/
theorem mapHomotopyCategory_structureSheaf :
    (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π))).obj
        (HomotopyCategory.mk (structureSheaf Z)) =
      HomotopyCategory.mk (structureSheaf W) :=
  congrArg (fun o => HomotopyCategory.mk (V := (SSet.truncation 2).obj
    (QCoh W : SSet.{u + 1})) o) (underlyingPullback_structureSheaf π)

variable {G : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
  (η : HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Z : SSet.{u + 1}))
      (structureSheaf Z) ⟶ G.obj (HomotopyCategory.mk (structureSheaf W)))

/-- The image of one under a map from the structure sheaf. -/
def pushforwardOne (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    ((sheafHomologyIn 0 Z).obj
      (HomotopyCategory.mk z, G.obj (HomotopyCategory.mk (structureSheaf W)))).module :=
  ((sheafHomologyIn 0 Z).map (Prod.mkHom (𝟙 (HomotopyCategory.mk z)) η)).map (structureOne Z z)

/-- **The class is natural in the point.** -/
theorem pushforwardOne_map {z z' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (c : SSet.Edge z z') :
    ((sheafHomologyIn 0 Z).map (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
        (𝟙 (G.obj (HomotopyCategory.mk (structureSheaf W)))))).map (pushforwardOne η z) =
      pushforwardOne η z' := by
  let c' := HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1}))
    c.toTruncated
  let O' := HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Z : SSet.{u + 1}))
    (structureSheaf Z)
  have h : (Prod.mkHom (𝟙 _) η : (HomotopyCategory.mk (V := (SSet.truncation 2).obj
      (dgPoints Z : SSet.{u + 1})) z, O') ⟶ _) ≫
      Prod.mkHom c' (𝟙 (G.obj (HomotopyCategory.mk (structureSheaf W)))) =
      Prod.mkHom c' (𝟙 O') ≫ Prod.mkHom (𝟙 _) η := by
    ext <;> simp
  have h' := congrArg (sheafHomologyIn 0 Z).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  refine (congrArg (fun f => f.map (structureOne Z z)) h').trans ?_
  exact congrArg (fun v => ((sheafHomologyIn 0 Z).map (Prod.mkHom (𝟙 _) η)).map v)
    (structureOne_map Z c)

variable {η} (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)) ⟶ 𝟭 _)
  (hη : (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π))).map η ≫
    ε.app (HomotopyCategory.mk (structureSheaf W)) =
      eqToHom (mapHomotopyCategory_structureSheaf π))

include hη in
/-- **Along an arrow the transformation takes the class to one.** -/
theorem counitHomologyIn_pushforwardOne {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (c : SSet.Edge z ((dgPointsMap π).app _ x)) :
    ((counitHomologyIn π G ε 0 (HomotopyCategory.homMk c.toTruncated)).app
      (HomotopyCategory.mk (structureSheaf W))).map (pushforwardOne η z) =
        structureOne W x := by
  refine (congrArg (fun f => f.map (structureOne Z z))
    (Functor.map_pairTransfer_of_adjunct (prod_sheafHomology_pullback π 0) ε
      (x := HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) x)
      (HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1}))
        c.toTruncated) η (mapHomotopyCategory_structureSheaf π) hη)).trans ?_
  have e : (sheafHomologyIn 0 Z).obj (HomotopyCategory.mk ((dgPointsMap π).app _ x),
      HomotopyCategory.mk (structureSheaf Z)) = (sheafHomologyIn 0 W).obj
        (HomotopyCategory.mk x, HomotopyCategory.mk (structureSheaf W)) :=
    (Functor.congr_obj (prod_sheafHomology_pullback π 0) (HomotopyCategory.mk x,
      HomotopyCategory.mk (structureSheaf Z))).trans
        (congrArg (fun o => (sheafHomologyIn 0 W).obj
          (HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) x, o))
          (mapHomotopyCategory_structureSheaf π))
  have h₁ := congrArg (fun v => (eqToHom e).map v) (structureOne_map Z c)
  refine Eq.trans (b := (eqToHom e).map (structureOne Z ((dgPointsMap π).app _ x))) h₁ ?_
  refine SemifreePair.map_eqToHom_one (ofVertex_structureSheaf (algebra_eq_pointAlgebra Z _))
    (ofVertex_structureSheaf (algebra_eq_pointAlgebra W x)) _ (congrArg SemifreePair.ofVertex ?_)
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (x, structureSheaf Z))
    (whiskerLeft_qcohSingle π)).symm.trans ?_
  exact congrArg (fun o => (qcohSingle W).app (op ⦋0⦌) (x, o))
    (underlyingPullback_structureSheaf π)

/-- Along an arrow the transformation is, on homology rings, the arrow followed by a bijection. -/
theorem exists_bijective_counitHomologyIn_ring {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (c : SSet.Edge z ((dgPointsMap π).app _ x))
    (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory) :
    ∃ r, Function.Bijective r ∧ ∀ a,
      ((counitHomologyIn π G ε 0 (HomotopyCategory.homMk c.toTruncated)).app M).ring.hom a =
        r (((sheafHomologyIn 0 Z).map (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
          (𝟙 (G.obj M)))).ring.hom a) := by
  let px := HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) x
  let e := Functor.congr_obj (prod_sheafHomology_pullback π 0) (px, G.obj M)
  have : IsIso (RingModule.ringFunctor.map ((sheafHomologyIn 0 W).map
      (Prod.mkHom (𝟙 px) (ε.app M)))) := by
    have hf := (eqToHom_comp_iff _ _ _).1
      (homologyAt_map_ring (algebra_eq_pointAlgebra W x) (ε.app M))
    rw [eqToHom_trans] at hf
    exact (congrArg (fun φ => IsIso φ) hf).mpr inferInstance
  let q := (RingModule.ringFunctor.mapIso (eqToIso e)).hom ≫
    RingModule.ringFunctor.map ((sheafHomologyIn 0 W).map (Prod.mkHom (𝟙 px) (ε.app M)))
  have hq : IsIso q := inferInstance
  exact ⟨q.hom, ConcreteCategory.bijective_of_isIso q, fun a => rfl⟩

variable {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
  {c : SSet.Edge z ((dgPointsMap π).app _ x)}
  (hbij : Function.Bijective ((counitHomologyIn π G ε 0
    (HomotopyCategory.homMk c.toTruncated)).app (HomotopyCategory.mk (structureSheaf W))).map)

include hη hbij in
/-- **The annihilator of the class is the kernel of the arrow** on homology rings. -/
theorem smul_pushforwardOne_eq_zero_iff
    (a : ((sheafHomologyIn 0 Z).obj
      (HomotopyCategory.mk z, G.obj (HomotopyCategory.mk (structureSheaf W)))).ring) :
    a • pushforwardOne η z = 0 ↔
      ((sheafHomologyIn 0 Z).map (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
        (𝟙 (G.obj (HomotopyCategory.mk (structureSheaf W)))))).ring.hom a = 0 := by
  obtain ⟨r, hr, hK⟩ := exists_bijective_counitHomologyIn_ring π ε c
    (HomotopyCategory.mk (structureSheaf W))
  let K : (sheafHomologyIn 0 Z).obj
        (HomotopyCategory.mk z, G.obj (HomotopyCategory.mk (structureSheaf W))) ⟶
      (sheafHomologyIn 0 W).obj
        (HomotopyCategory.mk x, HomotopyCategory.mk (structureSheaf W)) :=
    (counitHomologyIn π G ε 0 (HomotopyCategory.homMk c.toTruncated)).app
      (HomotopyCategory.mk (structureSheaf W))
  have h : K.map (a • pushforwardOne η z) = K.ring.hom a • structureOne W x :=
    (K.map_smul a _).trans (congrArg (K.ring.hom a • ·) (counitHomologyIn_pushforwardOne π ε hη c))
  have hz : r 0 = 0 :=
    ((hK 0).trans (congrArg r (map_zero _))).symm.trans (map_zero K.ring.hom)
  constructor
  · intro ha
    rw [ha, map_zero] at h
    refine hr.1 ((hK a).symm.trans (Eq.trans ?_ hz.symm))
    refine (bijective_smul_structureOne W x).1 (a₂ := 0) (h.symm.trans ?_)
    exact (zero_smul _ (structureOne W x)).symm
  · intro ha
    refine hbij.1 (h.trans ?_)
    rw [show K.ring.hom a = 0 from (hK a).trans ((congrArg r ha).trans hz)]
    exact (zero_smul _ (structureOne W x)).trans (map_zero K.map).symm

include hη hbij in
/-- **The class generates** when the arrow is onto on homology rings. -/
theorem exists_smul_pushforwardOne
    (hc : Function.Surjective ((sheafHomologyIn 0 Z).map
      (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
        (𝟙 (G.obj (HomotopyCategory.mk (structureSheaf W)))))).ring.hom)
    (v : ((sheafHomologyIn 0 Z).obj
      (HomotopyCategory.mk z, G.obj (HomotopyCategory.mk (structureSheaf W)))).module) :
    ∃ a : ((sheafHomologyIn 0 Z).obj
      (HomotopyCategory.mk z, G.obj (HomotopyCategory.mk (structureSheaf W)))).ring,
      a • pushforwardOne η z = v := by
  obtain ⟨r, hr, hK⟩ := exists_bijective_counitHomologyIn_ring π ε c
    (HomotopyCategory.mk (structureSheaf W))
  let K : (sheafHomologyIn 0 Z).obj
        (HomotopyCategory.mk z, G.obj (HomotopyCategory.mk (structureSheaf W))) ⟶
      (sheafHomologyIn 0 W).obj
        (HomotopyCategory.mk x, HomotopyCategory.mk (structureSheaf W)) :=
    (counitHomologyIn π G ε 0 (HomotopyCategory.homMk c.toTruncated)).app
      (HomotopyCategory.mk (structureSheaf W))
  obtain ⟨b, hb⟩ := (bijective_smul_structureOne W x).2 (K.map v)
  obtain ⟨a, ha⟩ := (hr.2.comp hc) b
  refine ⟨a, hbij.1 ?_⟩
  refine (K.map_smul a _).trans (Eq.trans ?_ hb)
  exact congrArg₂ (· • ·) ((hK a).trans ha) (counitHomologyIn_pushforwardOne π ε hη c)

/-- Where the algebra at `x` has no homology in degree `n`, neither has the pushforward at `z`. -/
theorem subsingleton_pushforward_of_bijective {n : ℤ}
    (hb : Function.Bijective ((counitHomologyIn π G ε n
      (HomotopyCategory.homMk c.toTruncated)).app (HomotopyCategory.mk (structureSheaf W))).map)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra W).app _ x = algebraVertex R)
    (h : Subsingleton (R.1.homologyModule n)) :
    Subsingleton ((sheafHomologyIn n Z).obj
      (HomotopyCategory.mk z, G.obj (HomotopyCategory.mk (structureSheaf W)))).module :=
  ((structureHomology n hR).injective.comp hb.1).subsingleton

end Prestack

end DerivedGeometry

end
