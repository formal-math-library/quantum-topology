import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily.Sanity
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.ClassicalLanglands.BunBorel.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.TorusReductive
import Canon.Lemmas.Comodule.TrivialInvariant
import Canon.Lemmas.LanglandsTheory.GrassmannianMaps
import Canon.Lemmas.LanglandsTheory.Grassmannian.GLTwoOrbits
import Canon.Lemmas.LanglandsTheory.Grassmannian.HeckeImage
import Canon.Lemmas.LanglandsTheory.Grassmannian.PerverseSuspension
import Canon.Lemmas.LanglandsTheory.Grassmannian.RootSign
import Canon.Lemmas.LanglandsTheory.Grassmannian.SimpleWeightExamples
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitModification
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitWeight
import Canon.Lemmas.LanglandsTheory.Grassmannian.ZeroPerverse
import Canon.Lemmas.LanglandsTheory.PerverseCrystal.StructureLine
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.Cells
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.EtaleCoverAt
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.FramedPoint
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.HalfTwisted
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.HalfTwistedSimple
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.NonzeroRestriction
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.RationalPoints
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.StructureDegree
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.TorusSimple
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.TwoCopies
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.GerbeAtPoint
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.GroundSimple
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup

/-!
# Tests for the crystals on the Grassmannian of sheaves on the local Hecke stacks

* The map to the local Hecke stacks keeps the chain of a point and forgets exactly its frame: a
  point of the Grassmannian is one of the local Hecke stack with its first bundle trivialised.
* The restriction has at a point the module of the sheaf at the image of the point.  A half-twisted
  sheaf goes to a half-twisted D-module, the structure sheaf to the structure crystal, zero to zero.
  For the trivial group some half-twisted sheaf goes to one that is not zero.
* The gerbe at a rational point of the curve holds the points over it, and over each point of the
  affine Grassmannian it has one rational point, with two automorphisms.
* The Schubert cells partition the affine Grassmannian.  They are the orbits of arcs, the Schubert
  varieties are their Zariski closures, and inclusion is the dominance order.  Examples for `GL₂`.
* Perverse sheaves have no extensions of negative degree, and their suspensions are not perverse.
  For the trivial group `O[l]` is perverse in one degree alone.  Direct sums of perverse sheaves are
  perverse and not simple.
* Zero is perverse, but neither the simple crystal of a cocharacter nor the delta crystal at the
  unit.  The structure crystal is the latter for the trivial group, and for no group with a dominant
  cocharacter other than zero.
* The delta crystal at the unit is that at every rational point with trivial modification.  It is
  the simple crystal of weight zero exactly when it is half-twisted and simple perverse.  For the
  trivial group some half-twisted sheaf is that crystal; two copies of it and the structure crystal
  are not.  The half twist is a condition of its own, which the values of a Satake functor satisfy.
* For a torus some sheaf is the delta crystal at the unit at every rational point of the curve.
  Every cocharacter has a half-twisted sheaf that is its simple crystal and that of no other one.
* A Satake functor sends the trivial representation to the suspension of a perverse sheaf other
  than zero, and the irreducible ones to the simple crystals of their highest weights.
-/

noncomputable section

namespace LanglandsStatement.GrassmannianValueSanity

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry FactorisationOperation HopfAlgebra
open GrassmannianValueFixtures ClassicalLanglands

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-! ### The map to the local Hecke stack -/

section HeckeSpace

variable [Algebra.FiniteType k H] [IsProper X.hom] {n : ℕ}

/-- The chain of a point stays. -/
theorem toHeckeSpace_toChains :
    RootedGrassmannianPoint.toHeckeSpace k H X n ≫ automorphicPoints.toChains k H X =
      (fibreProduct (grassmannianGerbe k H X n).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫
        nerveMap (RootedGrassmannianPoint.toRooted k H X n) :=
  RootedGrassmannianPoint.toHeckeSpace_toChains

/-- **The Grassmannian is the local Hecke stack with a trivialisation.**  The chain of a point is a
point `(x, E₁, E₂, β)` of the local Hecke stack, its frame a trivialisation `s` of `E₁`, and the
point of the Grassmannian is `(x, E₂, β(s))`. -/
theorem toGrassmannianPoint_eq_framed (A : RootedGrassmannianPoint k H X n) :
    A.toGrassmannianPoint = A.toLocalHeckePoint.framed A.tupleFrame A.tupleFrame_proj :=
  A.toGrassmannianPoint_eq_framed

/-- It lies over the identity operation of the colour of Hecke kind. -/
theorem toHeckeSpace_colour
    (v : (ClassicalPrestack.deRham (grassmannianGerbe k H X n)).points _⦋0⦌) :
    (colour ((RootedGrassmannianPoint.toHeckeSpace k H X n ≫
      automorphicPoints.toOperation k H X).app _ v : ComposableArrows _ 0).left).isHecke := by
  rw [RootedGrassmannianPoint.toHeckeSpace_toOperation]
  rfl

/-- The map forgets exactly the frame, and the frames of a point are a torsor under arcs. -/
theorem toHeckeSpace_forgets_frame
    (v w : (ClassicalPrestack.deRham (grassmannianGerbe k H X n)).points _⦋0⦌) :
    ((RootedGrassmannianPoint.toHeckeSpace k H X n).app _ v =
        (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ w ↔
      v.1.2 = w.1.2 ∧ (nerveMap (RootedGrassmannianPoint.toRooted k H X n)).app _ v.1.1 =
        (nerveMap (RootedGrassmannianPoint.toRooted k H X n)).app _ w.1.1) ∧
    ∀ A : RootedGrassmannianPoint k H X n,
      Function.Bijective (LanglandsTheory.GrassmannianMaps.frameAct A) :=
  ⟨LanglandsTheory.GrassmannianMaps.toHeckeSpace_app_eq_iff v w,
    LanglandsTheory.GrassmannianMaps.bijective_frameAct⟩

end HeckeSpace

/-! ### The restriction to the Grassmannian -/

section Restriction

variable [Algebra.FiniteType k H] [IsProper X.hom] {n : ℕ} [CharZero k]

variable (k H X n) in
/-- The points of the parts over the Hecke colour, where sheaves have their modules. -/
abbrev HeckeParts : SSet.{u + 1} :=
  partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))

/-- The value of a crystal at a dg point, as a vertex of the family of modules. -/
def valueAt {Y : ClassicalPrestack k} (G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) :=
  ((homVertexEquiv _ _).symm G.1.1.1).app _ y

omit [CharZero k] in
/-- The parts of the Grassmannian lie over the images of its points in the local Hecke space. -/
theorem grassmannianParts_overImage :
    grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫ fst _ _ ≫
        RootedGrassmannianPoint.toHeckeSpace k H X n :=
  LanglandsTheory.Grassmannian.grassmannianParts_point

/-- **The restriction is the pullback**: its modules on the dg points, and the maps between them
along maps of points, are those of the sheaf at the parts over the images. -/
theorem grassmannianRestriction_values {s : HeckeParts k H X n ⟶ moduleFamily k}
    (M : (localHeckeSheaves k H X) _⦋0⦌) (hM : M.1 = _) (hs : HEq M.2.1 s) :
    (homVertexEquiv _ _).symm (grassmannianRestriction M hM).1.1.1 =
      grassmannianParts k H X n ≫ s := by
  obtain ⟨σ, s', hs'⟩ := M
  obtain rfl : σ = _ := hM
  obtain rfl : s' = s := eq_of_heq hs
  exact (homVertexEquiv _ _).symm_apply_apply (grassmannianParts k H X n ≫ s')

/-- At a dg point it has the module of the sheaf at the part over the image of the point. -/
theorem grassmannianRestriction_parts {s : HeckeParts k H X n ⟶ moduleFamily k}
    (M : (localHeckeSheaves k H X) _⦋0⦌) (hM : M.1 = _) (hs : HEq M.2.1 s)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) :
    valueAt (grassmannianRestriction M hM) y =
      s.app _ ((grassmannianParts k H X n).app _ y) :=
  congrArg (fun f => f.app _ y) (grassmannianRestriction_values M hM hs)

/-- **A half-twisted sheaf goes to a half-twisted D-module**: on its restriction the change of sign
of the root acts by `-1`. -/
theorem grassmannianRestriction_halfTwisted {M : (localHeckeSheaves k H X) _⦋0⦌}
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (h : IsHalfTwisted M) :
    grassmannianRestriction M hM ∈ (Prestack.negatedSheaves _ (signLoops k H X n)).obj _ :=
  grassmannianRestriction_mem_negatedSheaves hM h

/-- **A half-twisted D-module that is not zero**: for the trivial group, on a curve with a rational
point, a half-twisted sheaf restricts to one. -/
theorem exists_halfTwisted_restriction
    (x : Fin (n + 1) → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))),
      IsHalfTwisted M ∧
        grassmannianRestriction M hM ∈ (Prestack.negatedSheaves _ (signLoops k k X n)).obj _ ∧
        ∃ y i, ¬ ValueVanishes _ (grassmannianRestriction M hM) y i := by
  obtain ⟨M, hM, ht, h⟩ := exists_isHalfTwisted_restriction_ne_zero x
  exact ⟨M, hM, ht, grassmannianRestriction_halfTwisted hM ht, h⟩

/-- A restricted sheaf takes one value at all frames of a chain. -/
theorem grassmannianRestriction_arcInvariant (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    {y z : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌}
    (hA : y.1.2 = z.1.2)
    (hc : (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ y.1.1 =
      (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ z.1.1) :
    valueAt (grassmannianRestriction M hM) y = valueAt (grassmannianRestriction M hM) z :=
  LanglandsTheory.GrassmannianMaps.grassmannianRestriction_value_eq M hM hA hc

/-- The sheaf of a section restricts to the crystal of the section. -/
theorem isConstant_restriction (s : AlgebraSection k) :
    IsConstant s (grassmannianRestriction (n := n) (sectionObject H X s _) rfl) := by
  refine (Equiv.symm_apply_apply _ _).trans ?_
  change grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ s.map = _
  rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd_assoc]

/-- The algebras as modules restrict to the structure crystal of the Grassmannian. -/
theorem grassmannianRestriction_unit :
    grassmannianRestriction (n := n) (sectionObject H X (unitModules k) _) rfl =
      Prestack.structureSheaf (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :=
  (isConstant_restriction _).eq_structureSheaf

/-- The zero sheaf restricts to zero at every dg point. -/
theorem grassmannianRestriction_zero
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌) (m : ℤ) :
    ValueVanishes _ (grassmannianRestriction (n := n) (sectionObject H X (zeroModules k) _) rfl)
      y m :=
  (isConstant_restriction _).valueVanishes y m

end Restriction

/-! ### The affine Grassmannian at a rational point -/

section Fibre

variable [Algebra.FiniteType k H] [IsProper X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}

/-- The gerbe at `x` consists of the points whose label is `x`, with all maps between them. -/
theorem mem_fibre_iff (A : (grassmannianGerbe k H X 0).obj) :
    (∃ a, (grassmannianGerbeAt.inclusion (H := H) x).toFunctor.obj a = A) ↔
      ∀ i, A.obj.point.chain.points i =
        testHom (CommAlgCat.ofHom (Algebra.ofId k A.obj.point.chain.algebra)) ≫ x :=
  ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun h => ⟨⟨A, h⟩, rfl⟩⟩

/-- **It is the fibre over `x`**: a point of the gerbe on the Grassmannian lies in it exactly when
its label factors through `x`. -/
theorem mem_fibre_iff_factors (A : (grassmannianGerbe k H X 0).obj) :
    (∃ a, (grassmannianGerbeAt.inclusion (H := H) x).toFunctor.obj a = A) ↔
      ∀ i, ∃ f, f ≫ x = A.obj.point.chain.points i := by
  refine (mem_fibre_iff A).trans (forall_congr' fun i => ⟨fun h => ⟨_, h.symm⟩, fun ⟨f, h⟩ => ?_⟩)
  rw [← h]
  refine congrArg (· ≫ x) (Over.OverMorphism.ext ?_)
  have h₁ := Over.w f
  have h₂ := Over.w (testHom (CommAlgCat.ofHom (Algebra.ofId k A.obj.point.chain.algebra)))
  rw [show (testScheme (CommAlgCat.of k k)).hom = 𝟙 _ from Spec.map_id _] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The inclusion of the gerbe at `x` is full and faithful. -/
theorem inclusion_fullyFaithful :
    (grassmannianGerbeAt.inclusion (H := H) x).toFunctor.Full ∧
      (grassmannianGerbeAt.inclusion (H := H) x).toFunctor.Faithful :=
  ⟨inferInstanceAs (RootedGrassmannianPoint.IsAt (H := H) x).ι.Full,
    inferInstanceAs (RootedGrassmannianPoint.IsAt (H := H) x).ι.Faithful⟩

/-- A rational point of the gerbe on the Grassmannian lies at exactly one rational point. -/
theorem inclusion_partition (A : (grassmannianGerbe k H X 0).obj)
    (e : A.obj.point.chain.algebra ≅ CommAlgCat.of k k) :
    ∃! x : testScheme (CommAlgCat.of k k) ⟶ X,
      ∃ a, (grassmannianGerbeAt.inclusion (H := H) x).toFunctor.obj a = A := by
  obtain ⟨x, hx, hu⟩ := LanglandsTheory.GrassmannianMaps.existsUnique_isAt A e
  refine ⟨x, ⟨⟨A, hx⟩, rfl⟩, fun y ⟨a, ha⟩ => hu y ?_⟩
  subst ha
  exact a.property

/-- It is a gerbe, not the affine Grassmannian itself: where two is not zero a point has an
automorphism of order two over the identity of its chain. -/
theorem grassmannianGerbeAt_sign (a : (grassmannianGerbeAt (H := H) x).obj)
    (h2 : (2 : a.obj.obj.point.chain.algebra) ≠ 0) :
    ∃ f : a ⟶ a, f.hom.hom.hom.chain = ChainPoint.Hom.id a.obj.obj.point.chain ∧
      f ≫ f = 𝟙 a ∧ f ≠ 𝟙 a := by
  obtain ⟨f, hc, hf, hne⟩ := LanglandsTheory.Grassmannian.exists_involution_ne_id a.obj.obj h2
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk f), hc,
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hf), fun h =>
      hne (congrArg (fun φ : a ⟶ a => φ.hom.hom) h)⟩

/-- The gerbe's points over a set of points of the affine Grassmannian are rational points. -/
theorem pointsOver_rational
    {S : Set (GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k))}
    {a : (grassmannianGerbeAt (H := H) x).obj} (ha : a ∈ pointsOver x S) :
    Nonempty (a.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k) :=
  nonempty_iso_of_mem_pointsOver ha

/-- The algebra of a rational point does not matter: isomorphic points lie over the same sets. -/
theorem mem_pointsOver_iff_of_iso
    {S : Set (GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k))}
    {a b : (grassmannianGerbeAt (H := H) x).obj} (e : a ≅ b) :
    a ∈ pointsOver x S ↔ b ∈ pointsOver x S := by
  have key {a b : (grassmannianGerbeAt (H := H) x).obj} (e : a ≅ b) (h : a ∈ pointsOver x S) :
      b ∈ pointsOver x S := by
    obtain ⟨i, hi⟩ := h
    let j : a.obj.obj.point.chain.algebra ≅ b.obj.obj.point.chain.algebra :=
      { hom := e.hom.hom.hom.hom.chain.map
        inv := e.inv.hom.hom.hom.chain.map
        hom_inv_id := congrArg (fun f : a ⟶ a => f.hom.hom.hom.chain.map) e.hom_inv_id
        inv_hom_id := congrArg (fun f : b ⟶ b => f.hom.hom.hom.chain.map) e.inv_hom_id }
    refine ⟨j.symm ≪≫ i, ?_⟩
    rw [RootedGrassmannianPoint.toGrassmannianPoint_eq_map e.hom.hom.hom, GrassmannianPoint.map_map]
    have h : e.hom.hom.hom.hom.chain.map ≫ (j.symm ≪≫ i).hom = i.hom := j.hom_inv_id_assoc i.hom
    rwa [h]
  exact ⟨key e, key e.symm⟩

variable [CharZero k]

/-- The values of the crystal on a fibre are those on the Grassmannian at the included points. -/
theorem fibreRestriction_values (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (homVertexEquiv _ _).symm (fibreRestriction M hM x).1.1.1 =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (k := k)
          (grassmannianGerbeAt.inclusion (H := H) x)) ≫
        (homVertexEquiv _ _).symm (grassmannianRestriction M hM).1.1.1 :=
  LanglandsTheory.GrassmannianMaps.fibreRestriction_value M hM x

/-- **A crystal restricted to a fibre is invariant under arcs**: it takes one value at the points of
one chain with roots, whatever their frames. -/
theorem fibreRestriction_arcInvariant (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X)
    {y z : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :
      SSet.{u + 1}) _⦋0⦌}
    (hA : y.1.2 = z.1.2) :
    let F := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (k := k)
      (grassmannianGerbeAt.inclusion (H := H) x))).app _
    (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ (F y).1.1 =
        (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ (F z).1.1 →
      valueAt (fibreRestriction M hM x) y = valueAt (fibreRestriction M hM x) z := fun hc => by
  rw [valueAt, valueAt, fibreRestriction_values M hM x, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  exact grassmannianRestriction_arcInvariant M hM hA hc

/-- The algebras as modules restrict to the structure crystal at each rational point. -/
theorem fibreRestriction_unit (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    fibreRestriction (sectionObject H X (unitModules k) _) rfl x =
      Prestack.structureSheaf (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :=
  ((isConstant_restriction _).dmodPullback _).eq_structureSheaf

/-- The zero sheaf restricts to zero on each fibre. -/
theorem fibreRestriction_zero (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :
      SSet.{u + 1}) _⦋0⦌) (m : ℤ) :
    ValueVanishes _ (fibreRestriction (sectionObject H X (zeroModules k) _) rfl x) y m :=
  ((isConstant_restriction _).dmodPullback _).valueVanishes y m

end Fibre

section Gerbe

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}

/-- **The roots add no rational points.**  Over each point of the affine Grassmannian at `x` the
gerbe has exactly one rational point up to isomorphism, with two automorphisms. -/
theorem pointsOver_singleton (hH : IsReductive k H)
    {A : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)} (hA : A.points 0 = x) :
    (pointsOver x {A}).Nonempty ∧
      ∀ a ∈ pointsOver x {A}, ∀ b ∈ pointsOver x {A}, Nat.card (a ⟶ b) = 2 :=
  LanglandsStatement.pointsOver_singleton hH hA

end Gerbe

/-! ### Schubert cells and Schubert varieties -/

section Schubert

variable [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- **The Schubert cells** of the dominant cocharacters are non-empty and partition the affine
Grassmannian at `x`. -/
theorem orbitPoints_partition (hH : IsReductive k H) :
    (∀ l : Λ →+ ℤ, P.IsDominant l → (orbitPoints P x l).Nonempty) ∧
      ∀ A : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k), A.points 0 = x →
        ∃! l : Λ →+ ℤ, A ∈ orbitPoints P x l := by
  refine ⟨fun l hl => ?_, fun A hA => ?_⟩
  · obtain ⟨A, hA, h⟩ := GrassmannianPoint.exists_hasPosition P (I := Fin 1) (fun _ => x) l
    exact ⟨A, congrFun hA 0, hl, h⟩
  · obtain ⟨l, h, hu⟩ := GrassmannianPoint.existsUnique_hasPosition P hH A (𝟙 _)
    exact ⟨l, ⟨hA, h⟩, fun m hm => hu m hm.2⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H] in
/-- Schubert cells at different rational points of the curve are disjoint. -/
theorem orbitPoints_disjoint {y : testScheme (CommAlgCat.of k k) ⟶ X} (h : x ≠ y) (l m : Λ →+ ℤ) :
    Disjoint (orbitPoints P x l) (orbitPoints P y m) :=
  Set.disjoint_left.2 fun _ hx hy => h (hx.1.symm.trans hy.1)

/-- **The cell of `m` lies in the Schubert variety of `l`**, and so does its Schubert variety,
exactly when `m` is below `l`. -/
theorem orbitClosurePoints_le_iff (hH : IsReductive k H) {l m : Λ →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) :
    (orbitPoints P x m ⊆ orbitClosurePoints P x l ↔ P.DominanceLE m l) ∧
      (orbitClosurePoints P x m ⊆ orbitClosurePoints P x l ↔ P.DominanceLE m l) := by
  have h₁ : orbitPoints P x m ⊆ orbitClosurePoints P x l → P.DominanceLE m l := fun h => by
    obtain ⟨A, hA⟩ := (orbitPoints_partition P x hH).1 m hm
    obtain ⟨-, μ, hμ, hA'⟩ := h hA
    exact ((orbitPoints_partition P x hH).2 A hA.1).unique hA hA' ▸ hμ
  have h₀ : orbitPoints P x m ⊆ orbitClosurePoints P x m := fun A hA =>
    ⟨hm, m, by change m - m ∈ AddSubmonoid.closure _; rw [sub_self]; exact zero_mem _, hA⟩
  refine ⟨⟨h₁, fun h A hA => ⟨hl, m, h, hA⟩⟩, fun h => h₁ (h₀.trans h), fun h A hA => ?_⟩
  obtain ⟨-, μ, hμ, hA⟩ := hA
  refine ⟨hl, μ, ?_, hA⟩
  change l - μ ∈ AddSubmonoid.closure P.positiveCoroots
  rw [← sub_add_sub_cancel l m μ]
  exact add_mem h hμ

attribute [local instance] zariskiTopologyPoints in
open SatakeTheory.PointFibre in
/-- **The cells are the orbits of arcs, and the Schubert varieties their closures.**  In a
uniformiser at `x` a point of the affine Grassmannian is the class of a loop `g`.  It lies in the
cell of a dominant `l` exactly when `g` lies in the arc orbit of `t^l`, and in the Schubert variety
exactly when `g` lies in the Zariski closure of that orbit. -/
theorem exists_loop_mem_orbitPoints_iff (hH : IsReductive k H)
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
    (A : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)) (hA : A.points 0 = x) :
    ∃ g : LoopGroup k H k,
      GrassmannianPoint.fibreClass ht A (GrassmannianPoint.points_eq_constantPoint hA) =
        loopTorsorClass k H (CommAlgCat.of k k) g ∧
      ∀ l : Λ →+ ℤ, P.IsDominant l →
        (A ∈ orbitPoints P x l ↔ loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) ∧
        (A ∈ orbitClosurePoints P x l ↔
          loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure (P.arcOrbit l)) :=
  LanglandsStatement.exists_loop_mem_orbitPoints_iff P hH ht A hA

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H] in
/-- A cocharacter that is not dominant has neither cell nor Schubert variety. -/
theorem empty_of_not_isDominant {l : Λ →+ ℤ} (hl : ¬ P.IsDominant l) :
    orbitPoints P x l = ∅ ∧ orbitClosurePoints P x l = ∅ :=
  ⟨Set.eq_empty_of_forall_notMem fun _ h => hl h.2.1,
    Set.eq_empty_of_forall_notMem fun _ h => hl h.1⟩

/-- The Schubert variety of zero is its cell. -/
theorem orbitClosurePoints_zero (hH : IsReductive k H) :
    orbitClosurePoints P x 0 = orbitPoints P x 0 := by
  refine subset_antisymm ?_ ?_
  · rintro A ⟨-, μ, hμ, hA⟩
    rwa [LanglandsTheory.Grassmannian.eq_zero_of_dominanceLE_zero P hH hA.2.1 hμ] at hA
  · refine (orbitClosurePoints_le_iff P x hH (fun _ _ => le_rfl) fun _ _ => le_rfl).1.2 ?_
    change 0 - 0 ∈ AddSubmonoid.closure P.positiveCoroots
    rw [sub_self]
    exact zero_mem _

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The map to the local Hecke stack keeps the modification: points with one image have one
position, so it separates the cells. -/
theorem toHeckeSpace_position (l : Λ →+ ℤ)
    (v w : (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)).points _⦋0⦌)
    (h : (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ v =
      (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ w) :
    (v.1.1.obj 0).obj.HasPosition P l ↔ (w.1.1.obj 0).obj.HasPosition P l :=
  LanglandsTheory.Grassmannian.hasPosition_iff_of_toHeckeSpace_eq P l v w h

end Schubert

/-- For `GL₂` the Schubert variety of the coroot is larger than its cell and contains the cell of
zero, and the cell lies outside the Schubert variety of zero. -/
theorem orbitClosurePoints_coroot {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (x : testScheme (CommAlgCat.of k k) ⟶ X) {c : ℤ × ℤ →+ ℤ}
    (hc : c = AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) :
    (orbitClosurePoints (GLTwoBorelTorus.glTwo k) x c \
        orbitPoints (GLTwoBorelTorus.glTwo k) x c).Nonempty ∧
      orbitPoints (GLTwoBorelTorus.glTwo k) x 0 ⊆
        orbitClosurePoints (GLTwoBorelTorus.glTwo k) x c ∧
      ¬ orbitPoints (GLTwoBorelTorus.glTwo k) x c ⊆
        orbitClosurePoints (GLTwoBorelTorus.glTwo k) x 0 := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hH := LanglandsSatake.isReductive_glTwo k
  have : Algebra.FinitePresentation k (GLTwoBorelTorus.G k) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨hd, hle, hn⟩ := hc ▸ LanglandsTheory.Grassmannian.dominanceLE_coroot_glTwo k
  have h0 : (GLTwoBorelTorus.glTwo k).IsDominant 0 := fun _ _ => le_rfl
  obtain ⟨A, hA⟩ := (orbitPoints_partition (GLTwoBorelTorus.glTwo k) x hH).1 0 h0
  have hs := (orbitClosurePoints_le_iff (GLTwoBorelTorus.glTwo k) x hH hd h0).1.2 hle
  refine ⟨⟨A, hs hA, fun h => ?_⟩, hs, fun h =>
    hn ((orbitClosurePoints_le_iff (GLTwoBorelTorus.glTwo k) x hH h0 hd).1.1 h)⟩
  have := ((orbitPoints_partition (GLTwoBorelTorus.glTwo k) x hH).2 A hA.1).unique hA h
  exact hn (this ▸ hle)

/-! ### Perversity -/

section Perverse

variable [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {n : ℕ}

variable {N N' : (Prestack.QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}

/-- Zero is perverse on the Grassmannian of any number of points. -/
theorem isPerverseOnGrassmannian_zero : IsPerverseOnGrassmannian
    (grassmannianRestriction (n := n) (sectionObject H X (zeroModules k) _) rfl) :=
  LanglandsTheory.Grassmannian.isPerverseOnGrassmannian_zeroModules n

/-- At the charts of dimension `d` a perverse sheaf has cohomology in degrees at least `d` only. -/
theorem isPerverseOnGrassmannian_degree (h : IsPerverseOnGrassmannian N) {d : ℕ}
    {y : (Prestack.dgPoints (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (grassmannianGerbe k H X n) d y) {m : ℤ} (hm : -(d : ℤ) < m) :
    ValueVanishes _ N y m :=
  h.2 d y hy m hm

/-- Perverse sheaves have no extensions of negative degree: there is no map from one to a loop of
another but zero. -/
theorem isPerverseOnGrassmannian_hom_loop (h : IsPerverseOnGrassmannian N)
    (h' : IsPerverseOnGrassmannian N')
    {L : (Prestack.QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hL : InfinityCat.IsSuspension _ L N') : Subsingleton (SSet.hoObj N ⟶ SSet.hoObj L) :=
  h.1 N' h'.2 L hL

/-- The degree is fixed: no crystal but zero is perverse together with its suspension. -/
theorem isPerverseOnGrassmannian_suspension (h : IsPerverseOnGrassmannian N)
    (h' : IsPerverseOnGrassmannian N') (hs : InfinityCat.IsSuspension _ N N')
    (y : (Prestack.dgPoints (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌) (i : ℤ) :
    ValueVanishes _ N y i :=
  have := Prestack.quasicategory_qcoh (grassmannianGerbe k H X n).deRham
  LanglandsTheory.Grassmannian.valueVanishes_of_isZero
    (isZero_hoObj (LanglandsTheory.Grassmannian.isZeroVertex_of_isPerverse_of_isSuspension h hs h'.2))
    y i

/-- **For the trivial group `O[l]` is perverse exactly for `l = -(n + 1)`**, as on the power of the
curve, whose dimension is `n + 1`. -/
theorem isPerverseOnGrassmannian_trivialGroup (x : testScheme (CommAlgCat.of k k) ⟶ X) {l : ℤ} :
    IsPerverseOnGrassmannian (Prestack.freeSheaf (grassmannianGerbe k k X n).deRham l) ↔
      l = -(n + 1 : ℤ) :=
  isPerverse_freeSheaf_grassmannianGerbe_iff x

/-- For the trivial group some coconnective crystal is not perverse: `O[-(n + 2)]`. -/
theorem exists_not_isPerverseOnGrassmannian (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ N ∈ perverseCoconnective (grassmannianGerbe k k X n), ¬ IsPerverseOnGrassmannian N := by
  refine ⟨Prestack.freeSheaf _ (-(n + 2 : ℤ)), fun d y hy m hm => ?_, fun h => ?_⟩
  · have := hy.1.isDomain
    have hd := LanglandsTheory.Grassmannian.dimension_le_of_chart hy
    have hm : -(d : ℤ) < m := hm
    exact (Prestack.homologyVanishes_freeSheaf_iff _ _ hy.1.discrete m).2 (by omega)
  · have := (isPerverseOnGrassmannian_trivialGroup x).1 h
    omega

open SatakeTheory in
/-- **A direct sum of perverse sheaves is perverse**, and not simple if neither of them is zero. -/
theorem isPerverseOnGrassmannian_directSum
    {S : (Prestack.QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : stableObj (SheafSuspensions.qcoh_stable_colimits _).1 S ≅ stableObj _ N ⊞ stableObj _ N')
    (h : IsPerverseOnGrassmannian N) (h' : IsPerverseOnGrassmannian N') :
    IsPerverseOnGrassmannian S ∧ (¬ SSet.IsZeroVertex _ N → ¬ SSet.IsZeroVertex _ N' →
      ¬ IsSimplePerverse _ S) :=
  ⟨isPerverse_of_iso_biprod e h h', not_isSimplePerverse_of_iso_biprod e h⟩

/-- **A perverse sheaf that is neither simple nor zero**: for the trivial group, two copies of
`O[-(n + 1)]`. -/
theorem exists_isPerverseOnGrassmannian_not_isSimplePerverse
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ S : (Prestack.QCoh (grassmannianGerbe k k X n).deRham : SSet.{u + 1}) _⦋0⦌,
      IsPerverseOnGrassmannian S ∧ ¬ IsSimplePerverse _ S ∧ ∃ y i, ¬ ValueVanishes _ S y i := by
  let O := Prestack.freeSheaf (grassmannianGerbe k k X n).deRham (-(n + 1 : ℤ))
  have hO : IsPerverseOnGrassmannian O := (isPerverseOnGrassmannian_trivialGroup x).2 rfl
  obtain ⟨S, hS⟩ := exists_stableObj_eq (stableObj (SheafSuspensions.qcoh_stable_colimits
    (grassmannianGerbe k k X n).deRham).1 O ⊞ stableObj _ O)
  obtain ⟨y, hy, -⟩ := exists_point_over (grassmannianGerbe k k X n)
    ⟨TrivialGroupChain.grassmannianPoint fun _ => x,
      TrivialGroupChain.hasBaseChanges_grassmannianPoint _⟩ ⟨Iso.refl _⟩
  have hc := (isChart_ground _ hy).1
  have := hc.isDomain
  have := Prestack.quasicategory_qcoh (grassmannianGerbe k k X n).deRham
  have hv : ¬ ValueVanishes _ O y (-(n + 1 : ℤ)) := fun h =>
    (Prestack.homologyVanishes_freeSheaf_iff _ _ hc.discrete _).1 h rfl
  have hz : ¬ SSet.IsZeroVertex _ O := fun hz =>
    hv (LanglandsTheory.Grassmannian.valueVanishes_of_isZero (isZero_hoObj hz) y _)
  obtain ⟨hp, hs⟩ := isPerverseOnGrassmannian_directSum (eqToIso hS) hO hO
  exact ⟨S, hp, hs hz hz, y, _, fun h => hv ((valueVanishes_iff_of_iso_biprod (eqToIso hS)).1 h).1⟩

end Perverse

/-! ### The simple crystals and the delta crystal at the unit -/

section Zero

variable [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [IsProper X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- Zero is not the simple crystal of a cocharacter. -/
theorem not_isSimpleOfWeightAt_zero (l : Λ →+ ℤ) :
    ¬ IsSimpleOfWeightAt P (sectionObject H X (zeroModules k) _) rfl x l := fun h =>
  h.2.2.2.1 (((isConstant_restriction (zeroModules k)).dmodPullback _).isSupportedIn _)

/-- At a rational point of the curve zero is perverse and the simple crystal of no cocharacter, so
perversity alone does not give a weight. -/
theorem isPerverse_not_isSimpleOfWeightAt_zero (l : Λ →+ ℤ) :
    IsPerverse _ (fibreRestriction (sectionObject H X (zeroModules k) _) rfl x) ∧
      ¬ IsSimpleOfWeightAt P (sectionObject H X (zeroModules k) _) rfl x l :=
  have h := (isConstant_restriction (zeroModules k)).dmodPullback
    (grassmannianGerbeAt.inclusion (H := H) x)
  ⟨LanglandsTheory.Grassmannian.isPerverse_of_isZeroVertex
    (LanglandsTheory.Grassmannian.isZeroVertex_of_isConstant_zeroModules h)
    fun _ y _ m _ => h.valueVanishes y m, not_isSimpleOfWeightAt_zero P x l⟩

/-- Zero is not the delta crystal at the unit. -/
theorem not_isDeltaAtUnit_zero :
    ¬ IsDeltaAtUnit P (sectionObject H X (zeroModules k) _) rfl x := by
  rintro ⟨b, -, hb, -, hl⟩
  obtain ⟨y, hy, he⟩ := exists_point_over _ b hb
  exact ((isConstant_restriction (zeroModules k)).dmodPullback _).not_valueIsLine y
    (hl y (isChart_ground _ hy) he)

end Zero

section Weights

open LanglandsTheory.Grassmannian

variable [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (x : testScheme (CommAlgCat.of k k) ⟶ X)
  {l m : Λ →+ ℤ} {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- A crystal has no weight strictly below its weight. -/
theorem isSimpleOfWeightAt_weight (hH : IsReductive k H) (h : IsSimpleOfWeightAt P M hM x l)
    (hle : P.DominanceLE m l) (hlt : ¬ P.DominanceLE l m) : ¬ IsSimpleOfWeightAt P M hM x m :=
  not_isSimpleOfWeightAt_of_dominanceLE P x hH h hle hlt

/-- The structure crystal is not the simple crystal of `l` if some dominant `m` is not below it:
it does not vanish on the cell of `m`. -/
theorem not_isSimpleOfWeightAt_unit (hH : IsReductive k H) (hm : P.IsDominant m)
    (hml : ¬ P.DominanceLE m l) :
    ¬ IsSimpleOfWeightAt P (sectionObject H X (unitModules k) _) rfl x l := by
  intro h
  obtain ⟨b, hb⟩ := exists_mem_orbitPoints hH P x hm
  obtain ⟨y, hy, ⟨i⟩⟩ := exists_point_over _ b (nonempty_iso_of_mem_pointsOver hb)
  have hs := h.2.2.1
  rw [fibreRestriction_unit] at hs
  refine (LanglandsTheory.structureSheaf_value_degree _ (isChart_ground _ hy) 0).1
    (hs 0 y (isChart_ground _ hy) (fun c hc hk => ⟨fun f => ?_⟩) 0) rfl
  obtain ⟨-, μ, hμ, hcμ⟩ := mem_pointsOver_orbitClosurePoints.1 hc
  have hcm : c ∈ pointsOver x (orbitPoints P x m) := mem_pointsOver_orbitPoints.2
    ⟨hm, LanglandsTheory.hasPosition_of_hom P m (i.inv ≫ f).hom.hom hk
      (mem_pointsOver_orbitPoints.1 hb).2⟩
  exact hml (LanglandsTheory.eq_of_mem_orbitPoints P hH hcm hcμ ▸ hμ)

/-- A delta crystal at the unit is the simple crystal of weight zero exactly when it is
half-twisted and simple perverse. -/
theorem isSimpleOfWeightAt_zero_iff (hH : IsReductive k H) (h : IsDeltaAtUnit P M hM x) :
    IsSimpleOfWeightAt P M hM x 0 ↔
      IsHalfTwisted M ∧ IsSimplePerverse _ (fibreRestriction M hM x) :=
  LanglandsTheory.Grassmannian.isSimpleOfWeightAt_zero_iff P hH h

/-- The delta crystal at the unit is the delta crystal at each point over the cell of zero. -/
theorem isDeltaAtUnit_iff_forall (hH : IsReductive k H) :
    IsDeltaAtUnit P M hM x ↔
      ∀ b ∈ pointsOver x (orbitPoints P x 0), IsDeltaCrystal _ b (fibreRestriction M hM x) := by
  refine ⟨fun ⟨a, ha, hd⟩ b hb => ?_, fun h => ?_⟩
  · obtain ⟨i⟩ := nonempty_iso_of_mem_orbitPoints_zero hH P ha hb
    exact ⟨nonempty_iso_of_mem_pointsOver hb,
      fun d y hy hav => hd.2.1 d y hy fun c ⟨j⟩ hk => hav c ⟨i.symm ≪≫ j⟩ hk,
      fun y hy ⟨j⟩ => hd.2.2 y hy ⟨j ≪≫ i.symm⟩⟩
  · obtain ⟨b, hb⟩ := exists_mem_orbitPoints hH P x (l := 0) fun _ _ => le_rfl
    exact ⟨b, hb, h b hb⟩

/-- **The unit is the point with trivial modification**: the delta crystal at the unit is that at
every rational point whose trivialisation extends over `x`. -/
theorem isDeltaAtUnit_iff_trivialModification (hH : IsReductive k H) :
    IsDeltaAtUnit P M hM x ↔
      ∀ b : (grassmannianGerbeAt (H := H) x).obj,
        Nonempty (b.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k) →
          LanglandsTheory.UnitLocus.IsTrivialModification b.obj.obj →
            IsDeltaCrystal _ b (fibreRestriction M hM x) :=
  (isDeltaAtUnit_iff_forall P x hH).trans
    ⟨fun h b hb ht => h b ((mem_orbitPoints_zero_iff hH P hb).2 ht), fun h b hb =>
      h b (nonempty_iso_of_mem_pointsOver hb)
        ((mem_orbitPoints_zero_iff hH P (nonempty_iso_of_mem_pointsOver hb)).1 hb)⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- It does not depend on the Borel torus. -/
theorem isDeltaAtUnit_independent {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
    [Module.Finite ℤ Λ'] (P' : BorelTorus k H Λ') :
    IsDeltaAtUnit P M hM x ↔ IsDeltaAtUnit P' M hM x := by
  rw [IsDeltaAtUnit, IsDeltaAtUnit, orbitPoints_zero_eq P P' x]

/-- The structure crystal is not the delta crystal at the unit if a dominant cocharacter is not
zero. -/
theorem not_isDeltaAtUnit_unit (hH : IsReductive k H) (hm : P.IsDominant m) (hne : m ≠ 0) :
    ¬ IsDeltaAtUnit P (sectionObject H X (unitModules k) _) rfl x := by
  rintro ⟨a, ha, hd⟩
  obtain ⟨b, hb⟩ := exists_mem_orbitPoints hH P x hm
  obtain ⟨y, hy, ⟨i⟩⟩ := exists_point_over _ b (nonempty_iso_of_mem_pointsOver hb)
  have hs := hd.2.1
  rw [fibreRestriction_unit] at hs
  refine (LanglandsTheory.structureSheaf_value_degree _ (isChart_ground _ hy) 0).1
    (hs 0 y (isChart_ground _ hy) (fun c ⟨j⟩ hk => ⟨fun f => hne ?_⟩) 0) rfl
  have hc {A : (grassmannianGerbeAt (H := H) x).obj} {n : Λ →+ ℤ}
      (hA : A ∈ pointsOver x (orbitPoints P x n)) (g : A ⟶ c) :
      c ∈ pointsOver x (orbitPoints P x n) := mem_pointsOver_orbitPoints.2
    ⟨(mem_pointsOver_orbitPoints.1 hA).1, LanglandsTheory.hasPosition_of_hom P n g.hom.hom hk
      (mem_pointsOver_orbitPoints.1 hA).2⟩
  exact LanglandsTheory.eq_of_mem_orbitPoints P hH (hc hb (i.inv ≫ f)) (hc ha j.hom)

end Weights

/-! ### The trivial group -/

section TrivialGroup

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The point of the trivial group at a rational point of the curve. -/
def trivialAt [IsProper X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (grassmannianGerbe k k X 0).obj :=
  ⟨TrivialGroupChain.grassmannianPoint fun _ => x,
    TrivialGroupChain.hasBaseChanges_grassmannianPoint _⟩

/-- The map to the local Hecke stack separates points over different rational points of the
curve. -/
theorem toHeckeSpace_separates [CharZero k] [IsProper X.hom]
    {x y : testScheme (CommAlgCat.of k k) ⟶ X} (h : x ≠ y) :
    ∃ v w : (ClassicalPrestack.deRham (grassmannianGerbe k k X 0)).points _⦋0⦌,
      v.1.2 = w.1.2 ∧ (RootedGrassmannianPoint.toHeckeSpace k k X 0).app _ v ≠
        (RootedGrassmannianPoint.toHeckeSpace k k X 0).app _ w := by
  have key {x y : testScheme (CommAlgCat.of k k) ⟶ X}
      (f : (trivialAt x).obj.point ⟶ (trivialAt y).obj.point) : y = x := by
    refine (f.chain.points_eq (0 : Fin 1)).trans ?_
    have h : f.chain.map = 𝟙 (CommAlgCat.of k k) :=
      CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)
    exact (congrArg (· ≫ x) ((congrArg testHom h).trans (PuncturedDiscData.testHom_id _))).trans
      (Category.id_comp _)
  obtain ⟨v, hv, ⟨i⟩⟩ := exists_point_over (grassmannianGerbe k k X 0) (trivialAt x) ⟨Iso.refl _⟩
  obtain ⟨w, hw, ⟨j⟩⟩ := exists_point_over (grassmannianGerbe k k X 0) (trivialAt y) ⟨Iso.refl _⟩
  have e : v.1.1.1.2 = w.1.1.1.2 :=
    (show v.1.1.1.2 = (toAnimated k).app _ v.1.2 from v.2).trans
      ((congrArg ((toAnimated k).app _) (show v.1.2 = w.1.2 from hv.trans hw.symm)).trans
        (show w.1.1.1.2 = (toAnimated k).app _ w.1.2 from w.2).symm)
  refine ⟨v.1.1, w.1.1, e, fun hvw => h ?_⟩
  have hc := ((LanglandsTheory.GrassmannianMaps.toHeckeSpace_app_eq_iff _ _).1 hvw).2
  have hp : (RootedGrassmannianPoint.toRooted k k X 0).obj (deRhamPointObject _ v) =
      (RootedGrassmannianPoint.toRooted k k X 0).obj (deRhamPointObject _ w) :=
    congrArg (fun z : ComposableArrows (RootedChainPoint.{u, u + 1} k k X) 0 => z.obj 0) hc
  exact (key ((RootedGrassmannianPoint.toRooted k k X 0).map i.inv ≫ eqToHom hp ≫
    (RootedGrassmannianPoint.toRooted k k X 0).map j.hom)).symm

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]

open LanglandsTheory.Grassmannian

/-- For the trivial group the structure crystal is the delta crystal at the unit, which is the
only rational point of the affine Grassmannian. -/
theorem isDeltaAtUnit_trivialGroup (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsDeltaAtUnit (TrivialGroup.borelTorus k) (sectionObject k X (unitModules k) _) rfl x := by
  have hH : IsReductive k k := LanglandsSatake.isReductive_field k
  obtain ⟨b, hb⟩ := exists_mem_orbitPoints hH (TrivialGroup.borelTorus k) x (l := 0)
    fun _ _ => le_rfl
  refine ⟨b, hb, nonempty_iso_of_mem_pointsOver hb, ?_⟩
  rw [fibreRestriction_unit]
  refine ⟨isSupportedIn_of_forall_mem _ fun c hc => ?_, fun y hy _ =>
    LanglandsTheory.valueIsLine_structureSheaf _ hy⟩
  obtain ⟨l, hl, -⟩ := LanglandsTheory.existsUnique_mem_orbitPoints
    (TrivialGroup.borelTorus k) hH c hc
  obtain rfl : l = 0 := AddMonoidHom.ext fun z => by
    rw [Subsingleton.elim z 0, map_zero, map_zero]
  exact nonempty_iso_of_mem_orbitPoints_zero hH _ hb hl

/-- **The half-twisted delta crystal**: for the trivial group some half-twisted sheaf is the delta
crystal at the unit. -/
theorem exists_isHalfTwisted_isDeltaAtUnit (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsHalfTwisted M ∧ IsDeltaAtUnit (TrivialGroup.borelTorus k) M hM x :=
  have ⟨M, hM, ht, h⟩ := exists_isHalfTwisted_restriction X 0 0
  ⟨M, hM, ht, h.isDeltaAtUnit x⟩

/-- The half twist is a condition of its own: for the trivial group the structure crystal is the
delta crystal at the unit and is not half-twisted. -/
theorem isDeltaAtUnit_not_isHalfTwisted (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsDeltaAtUnit (TrivialGroup.borelTorus k) (sectionObject k X (unitModules k) _) rfl x ∧
      ¬ IsHalfTwisted (sectionObject k X (unitModules k)
        (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) :=
  ⟨isDeltaAtUnit_trivialGroup x, AutomorphicFamilySanity.not_isHalfTwisted_unit 0
    fun _ => testHom (CommAlgCat.ofHom (Algebra.ofId k _)) ≫ x⟩

/-- **For the trivial group some half-twisted sheaf is `IC` of the cocharacter zero.** -/
theorem exists_isSimpleOfWeightAt_trivialGroup (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsSimpleOfWeightAt (TrivialGroup.borelTorus k) M hM x 0 :=
  have ⟨M, hM, ht, hs, hc, hn⟩ := exists_isHalfTwisted_isSimplePerverse x
  ⟨M, hM, fun _ _ => le_rfl, hs, hc, hn, ht⟩

/-- **The structure crystal is not half-twisted, so it is not `IC`**, although for the trivial
group it is simple perverse and has the same support. -/
theorem structureCrystal_not_isSimpleOfWeightAt (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsSimplePerverse _ (fibreRestriction (sectionObject k X (unitModules k) _) rfl x) ∧
      IsSupportedIn _ (fibreRestriction (sectionObject k X (unitModules k) _) rfl x)
        (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0)) ∧
      ¬ IsSupportedIn _ (fibreRestriction (sectionObject k X (unitModules k) _) rfl x)
        (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0 \
          orbitPoints (TrivialGroup.borelTorus k) x 0)) ∧
      ¬ IsSimpleOfWeightAt (TrivialGroup.borelTorus k) (sectionObject k X (unitModules k) _) rfl x
        0 := by
  have ⟨hc, hn⟩ := isSupportedIn_of_isDeltaAtUnit (TrivialGroup.borelTorus k)
    (LanglandsSatake.isReductive_field k) (isDeltaAtUnit_trivialGroup x)
  refine ⟨?_, hc, hn, fun h => AutomorphicFamilySanity.not_isHalfTwisted_unit 0
    (fun _ => testHom (CommAlgCat.ofHom (Algebra.ofId k _)) ≫ x) h.2.2.2.2⟩
  rw [fibreRestriction_unit]
  obtain ⟨a, hk, ha⟩ := TrivialGroupChain.exists_etaleCover_grassmannianGerbeAt x
  obtain ⟨w, hw, ⟨i⟩⟩ := exists_point_over (grassmannianGerbeAt (H := k) x) a ⟨eqToIso hk⟩
  exact isSimplePerverse_structureSheaf_of_coversReduced ha.coversReduced ⟨eqToIso hk⟩ hw ⟨i.symm⟩
    fun _ => mem_perverseCoconnective_grassmannianGerbeAt_iff hw

/-- So for the trivial group a simple perverse sheaf need not be `IC` of the cocharacter zero. -/
theorem exists_isSimplePerverse_not_isSimpleOfWeightAt (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsSimplePerverse _ (fibreRestriction M hM x) ∧
        ¬ IsSimpleOfWeightAt (TrivialGroup.borelTorus k) M hM x 0 :=
  ⟨_, rfl, (structureCrystal_not_isSimpleOfWeightAt x).1,
    (structureCrystal_not_isSimpleOfWeightAt x).2.2.2⟩

/-- For the trivial group some half-twisted sheaf has the support of `IC` of the cocharacter zero
and is not that sheaf, because it is not perverse. -/
theorem exists_supported_not_isSimpleOfWeightAt (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsHalfTwisted M ∧
        IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0)) ∧
        ¬ IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0 \
            orbitPoints (TrivialGroup.borelTorus k) x 0)) ∧
        ¬ IsSimpleOfWeightAt (TrivialGroup.borelTorus k) M hM x 0 :=
  have ⟨M, hM, ht, hs, hc, hn⟩ := exists_isHalfTwisted_not_isSimplePerverse x
  ⟨M, hM, ht, hc, hn, fun h => hs h.2.1⟩

/-- **Two copies of `IC` of the cocharacter zero are not `IC`**: for the trivial group some
half-twisted sheaf has its support and is perverse, but not simple. -/
theorem exists_isPerverse_not_isSimpleOfWeightAt (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsHalfTwisted M ∧ IsPerverse _ (fibreRestriction M hM x) ∧
        IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0)) ∧
        ¬ IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0 \
            orbitPoints (TrivialGroup.borelTorus k) x 0)) ∧
        ¬ IsSimpleOfWeightAt (TrivialGroup.borelTorus k) M hM x 0 :=
  have ⟨M, hM, ht, hp, hs, hc, hn⟩ := exists_isHalfTwisted_isPerverse_not_isSimplePerverse x
  ⟨M, hM, ht, hp, hc, hn, fun h => hs h.2.1⟩

end TrivialGroup

/-! ### Tori -/

section Torus

/-- **For a torus some sheaf is the delta crystal at the unit**, which is one of the rational points
of the affine Grassmannian, at every rational point of the curve. -/
theorem exists_isDeltaAtUnit_torus {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (hH : IsReductive k H)
    (hT : Function.Injective P.torus) :
    ∃ (M : (localHeckeSheaves k H X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      ∀ x : testScheme (CommAlgCat.of k k) ⟶ X, IsDeltaAtUnit P M hM x :=
  exists_isDeltaAtUnit X hH hT

/-- For the multiplicative group, whose affine Grassmannian has a rational point for each integer,
some sheaf is the delta crystal at the unit and the structure crystal is not. -/
theorem exists_isDeltaAtUnit_multiplicativeGroup {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ (M : (localHeckeSheaves k (AddMonoidAlgebra k ℤ) X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
        IsDeltaAtUnit (MultiplicativeGroup.borelTorus k) M hM x ∧
          ¬ IsDeltaAtUnit (MultiplicativeGroup.borelTorus k)
            (sectionObject (AddMonoidAlgebra k ℤ) X (unitModules k) _) rfl x := by
  have hH := isReductive_addMonoidAlgebra k ℤ
  have hT : Function.Injective (MultiplicativeGroup.borelTorus k).torus := Function.injective_id
  obtain ⟨M, hM, h⟩ := exists_isDeltaAtUnit_torus X hH hT
  exact ⟨M, hM, fun x => ⟨h x, not_isDeltaAtUnit_unit _ x hH (m := AddMonoidHom.id ℤ)
    (fun α hα => ((BorelTorus.roots_eq_empty_of_injective hT).le
      (BorelTorus.positiveRoots_subset _ hα)).elim)
    fun h => one_ne_zero (DFunLike.congr_fun h 1)⟩⟩

/-- **For a torus every cocharacter has its `IC`**: some half-twisted sheaf is at every rational
point of the curve the simple crystal of that cocharacter, and of no other one. -/
theorem exists_isSimpleOfWeightAt_torus {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (hH : IsReductive k H)
    (hT : Function.Injective P.torus) (l : Λ →+ ℤ) :
    ∃ (M : (localHeckeSheaves k H X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      ∀ (x : testScheme (CommAlgCat.of k k) ⟶ X) (m : Λ →+ ℤ),
        IsSimpleOfWeightAt P M hM x m ↔ m = l :=
  have ⟨M, hM, h⟩ := exists_isSimpleOfWeightAt l X hH hT
  ⟨M, hM, fun x _ => ⟨(h x).eq_of_injective hH hT, fun hm => hm ▸ h x⟩⟩

/-- So for the multiplicative group, whose affine Grassmannian has a rational point for each
integer, every cocharacter has its simple crystal.  The structure crystal is none of them. -/
theorem exists_isSimpleOfWeightAt_multiplicativeGroup {k : Type} [Field k] [IsAlgClosed k]
    [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (l : ℤ →+ ℤ) :
    ∃ (M : (localHeckeSheaves k (AddMonoidAlgebra k ℤ) X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
        (∀ m, IsSimpleOfWeightAt (MultiplicativeGroup.borelTorus k) M hM x m ↔ m = l) ∧
          ¬ IsSimpleOfWeightAt (MultiplicativeGroup.borelTorus k)
            (sectionObject (AddMonoidAlgebra k ℤ) X (unitModules k) _) rfl x l := by
  have hH := isReductive_addMonoidAlgebra k ℤ
  have hT : Function.Injective (MultiplicativeGroup.borelTorus k).torus := Function.injective_id
  obtain ⟨M, hM, h⟩ := exists_isSimpleOfWeightAt_torus X hH hT l
  refine ⟨M, hM, fun x => ⟨h x, not_isSimpleOfWeightAt_unit _ x hH
    (isDominant_of_injective hT (l + AddMonoidHom.id ℤ)) fun hl => ?_⟩⟩
  have := (dominanceLE_iff_of_injective hT).1 hl
  exact one_ne_zero (DFunLike.congr_fun (add_eq_left.1 this) 1)

end Torus

/-! ### Perverse objects that are not zero -/

section Satake

variable {k H Hd : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {Pd : BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- Perverse sheaves that are not zero, for every group: a Satake functor, whose existence is
`LanglandsStatement.satakeFunctor_exists`, sends the trivial representation to the suspension of
one.  It has a line as value at the unit over each rational point of the curve, and is itself not
coconnective. -/
theorem isPerverseOnGrassmannian_satake
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P Pd η S) {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule (FDComod.trivialRep Hd k)) F)
    (hM : ((S ≫ (automorphicFamily k H X).ι).app _ F).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (∃ N, IsShift _ (-1) (grassmannianRestriction _ hM) N ∧ IsPerverseOnGrassmannian N) ∧
      IsDeltaAtUnit P _ hM x ∧
        grassmannianRestriction _ hM ∉ perverseCoconnective (grassmannianGerbe k H X 0) := by
  have hp := hS.2.2.1 0 _ _ hF hM
  have hd := hS.2.2.2.2.1 (FDComod.trivialRep (k := k) Hd k) _ (Module.finrank_self k)
    (fun _ => rfl) hF hM x
  exact ⟨hp, hd, LanglandsTheory.Grassmannian.notMem_perverseCoconnective_of_isDeltaAtUnit hp hd⟩

/-- The values of a Satake functor are half-twisted, so for every group its value at the trivial
representation is a half-twisted delta crystal at the unit. -/
theorem isHalfTwisted_isDeltaAtUnit_satake
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P Pd η S) {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule (FDComod.trivialRep Hd k)) F)
    (hM : ((S ≫ (automorphicFamily k H X).ι).app _ F).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsHalfTwisted ((S ≫ (automorphicFamily k H X).ι).app _ F) ∧ IsDeltaAtUnit P _ hM x :=
  ⟨(AutomorphicFamilySanity.mem_automorphicFamily_iff _).1 (S.app _ F).2,
    (isPerverseOnGrassmannian_satake hS hF hM x).2.1⟩

/-- **Simple crystals of every weight**: a Satake functor sends the irreducible representation of
highest weight `μ` to that of `μ` at each rational point. -/
theorem isSimpleOfWeightAt_satake
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P Pd η S) {V : FDComod.{u, u} k Hd} (hV : Simple V)
    {μ : Module.Dual ℤ Λ} (hμ : Pd.IsHighestWeight V μ) {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F)
    (hM : ((S ≫ (automorphicFamily k H X).ι).app _ F).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsSimpleOfWeightAt P _ hM x μ.toAddMonoidHom :=
  hS.2.2.2.1 V μ F hV hμ hF hM x

/-- `M` is the value of `S` at the representation `V`. -/
def IsValueAt (η : classifyingPoints k Hd ⟶ BG.obj)
    (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
    (V : FDComod.{u, u} k Hd) (M : (localHeckeSheaves k H X) _⦋0⦌) : Prop :=
  ∃ F, IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F ∧
    (S ≫ (automorphicFamily k H X).ι).app _ F = M

/-- So the values at irreducible representations are the simple crystals of their highest
weights. -/
theorem IsValueAt.isSimpleOfWeightAt
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P Pd η S) {V : FDComod.{u, u} k Hd} (hV : Simple V)
    {μ : Module.Dual ℤ Λ} (hμ : Pd.IsHighestWeight V μ) {M : (localHeckeSheaves k H X) _⦋0⦌}
    (h : IsValueAt η S V M)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) : IsSimpleOfWeightAt P M hM x μ.toAddMonoidHom := by
  obtain ⟨F, hF, rfl⟩ := h
  exact isSimpleOfWeightAt_satake hS hV hμ hF hM x

/-- The value at the trivial representation is the suspension of a perverse sheaf. -/
theorem IsValueAt.isPerverseOnGrassmannian
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P Pd η S) {M : (localHeckeSheaves k H X) _⦋0⦌}
    (h : IsValueAt η S (FDComod.trivialRep Hd k) M)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) :
    ∃ N, IsShift _ (-1) (grassmannianRestriction M hM) N ∧ IsPerverseOnGrassmannian N := by
  obtain ⟨F, hF, rfl⟩ := h
  exact hS.2.2.1 0 _ _ hF hM

end Satake

end LanglandsStatement.GrassmannianValueSanity

end
