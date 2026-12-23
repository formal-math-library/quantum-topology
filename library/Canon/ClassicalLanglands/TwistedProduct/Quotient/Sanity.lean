/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.TwistedProduct.Quotient
import Canon.ClassicalLanglands.LoopQuotientSheaf.Sanity
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.SmoothFpqc
import Canon.Lemmas.FurtherNotions.LoopTests.GLTwoShear

/-!
# Tests for the twisted product as a quotient

The twisted product is the quotient of the pairs of loops in the category of sheaves: maps out of
it are the maps of pairs that are constant on the orbits of the arcs.  For a smooth group this holds
for the fpqc topology as well as for the fppf topology.  Two pairs give one point exactly when an
arc carries the one to the other, and every point comes from a pair on a covering.  Over each
algebra the quotient prestack is the set of orbits of a free action of the arcs.  For `GL₂` the
twist is seen on points: an arc moved from the first to the second entry changes the coset there.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry HopfPoint

namespace AlgebraicGeometry.TwistedQuotientTests

open LoopQuotientSheafTests FurtherNotions.LoopTests

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The arcs act on the pairs of a loop and a coset by `h • (g, x) = (g h⁻¹, h x)`. -/
abbrev pairAction (R : CommAlgCat.{u} k) :
    MulAction (ArcGroup k H R) (LoopGroup k H R × AffineGrassmannian k H R) where
  smul h p := (p.1 * (ArcGroup.toLoopGroup k H R h)⁻¹, ArcGroup.toLoopGroup k H R h • p.2)
  one_smul p := by
    show (p.1 * (ArcGroup.toLoopGroup k H R 1)⁻¹, ArcGroup.toLoopGroup k H R 1 • p.2) = p
    simp
  mul_smul h h' p := by
    refine Prod.ext ?_ ?_
    · show p.1 * (ArcGroup.toLoopGroup k H R (h * h'))⁻¹ = p.1 * _ * _
      rw [map_mul, mul_inv_rev, mul_assoc]
    · show ArcGroup.toLoopGroup k H R (h * h') • p.2 = _
      rw [map_mul, mul_smul]
      rfl

/-- **The quotient prestack** is over each algebra the set of orbits of the arcs. -/
theorem twistedSetoid_eq_orbitRel (R : CommAlgCat.{u} k) :
    twistedSetoid k H R = @MulAction.orbitRel _ _ _ (pairAction k H R) := by
  ext p q
  constructor
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨h⁻¹, Prod.ext ?_ ?_⟩
    · show q.1 * (ArcGroup.toLoopGroup k H R h⁻¹)⁻¹ = p.1
      rw [h₁, map_inv, inv_inv]
    · show ArcGroup.toLoopGroup k H R h⁻¹ • q.2 = p.2
      rw [h₂, map_inv, inv_smul_smul]
  · rintro ⟨h, rfl⟩
    refine ⟨h⁻¹, ?_, ?_⟩
    · show q.1 * (ArcGroup.toLoopGroup k H R h)⁻¹ = _
      rw [map_inv]
    · show q.2 = ArcGroup.toLoopGroup k H R h⁻¹ • ArcGroup.toLoopGroup k H R h • q.2
      rw [map_inv, inv_smul_smul]

/-- The arcs act freely on the pairs, so the quotient prestack has no automorphisms. -/
theorem eq_one_of_pairAction (R : CommAlgCat.{u} k) (h : ArcGroup k H R)
    (p : LoopGroup k H R × AffineGrassmannian k H R)
    (hp : (pairAction k H R).smul h p = p) : h = 1 := by
  have h₁ : (ArcGroup.toLoopGroup k H R h)⁻¹ = 1 := mul_eq_left.1 (congrArg Prod.fst hp)
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a =>
    HahnSeries.ofPowerSeries_injective (congrArg (fun g : LoopGroup k H R => g.val.ofConv a)
      ((inv_eq_one.1 h₁).trans (map_one (ArcGroup.toLoopGroup k H R)).symm))))

/-- Over each algebra the two maps `[g, x] ↦ (g, g x)` identify the pairs modulo arcs with two
cosets. -/
theorem twistedCoset_equiv_prod (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : (twistedCosetFunctor k H).obj R =>
      ((twistedCosetFst k H).app R p, (twistedCosetMul k H).app R p) :=
  bijective_twistedCoset_pair R

/-- The twisted product is a sheaf for the fppf topology. -/
theorem isSheaf :
    Presheaf.IsSheaf (affineFppfTopology (CommRingCat.of k)) (twistedSquareSheaf k H).obj :=
  (twistedSquareSheaf k H).property

/-- **The twisted product is the quotient of the pairs of loops in the category of sheaves**: a map
from the pairs to a sheaf that is constant on the orbits of the arcs, on both sides, comes from a
unique map of sheaves. -/
theorem existsUnique_desc (F : Sheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1)))
    (f : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → LoopGroup k H R → F.obj.obj (op (op R)))
    (hf : ∀ (R S : CommAlgCat.{u} k) (φ : R ⟶ S) (g x : LoopGroup k H R),
      F.obj.map φ.op.op (f R g x) =
        f S ((loopGroupPresheaf k H).map φ g) ((loopGroupPresheaf k H).map φ x))
    (h₁ : ∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) (a : ArcGroup k H R),
      f R (g * ArcGroup.toLoopGroup k H R a) x = f R g (ArcGroup.toLoopGroup k H R a * x))
    (h₂ : ∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) (a : ArcGroup k H R),
      f R g (x * ArcGroup.toLoopGroup k H R a) = f R g x) :
    ∃! m : (twistedSquareSheaf k H).obj ⟶ F.obj,
      ∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R),
        m.app (op (op R)) (twistedSquarePoint k H R g x) = f R g x := by
  let J := affineFppfTopology (CommRingCat.of k)
  let P : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1) :=
    unopUnop _ ⋙ twistedCosetFunctor k H ⋙ uliftFunctor.{u + 1}
  have hx (R : CommAlgCat.{u} k) (g x x' : LoopGroup k H R)
      (h : AffineGrassmannian.ofLoop k H R x = AffineGrassmannian.ofLoop k H R x') :
      f R g x = f R g x' := by
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h
    rw [← h₂ R g x a, ha, mul_inv_cancel_left]
  let lift (R : CommAlgCat.{u} k) : Quotient (twistedSetoid k H R) → F.obj.obj (op (op R)) :=
    Quotient.lift (fun p => Quotient.lift (s := QuotientGroup.leftRel _) (f R p.1)
      (fun x x' h => hx R p.1 x x' (Quotient.sound h)) p.2) (by
        rintro ⟨g, y⟩ ⟨g', y'⟩ ⟨a, ha, hy⟩
        obtain rfl : g = g' * ArcGroup.toLoopGroup k H R a := ha
        obtain rfl : y' = ArcGroup.toLoopGroup k H R a • y := hy
        induction y using QuotientGroup.induction_on with
        | H x => exact h₁ R g' x a)
  let η : P ⟶ F.obj :=
    { app := fun U => TypeCat.ofHom fun p => lift U.unop.unop p.down
      naturality := fun U V φ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨p⟩ := p
        induction p using Quotient.inductionOn with
        | h p =>
          obtain ⟨g, y⟩ := p
          induction y using QuotientGroup.induction_on with
          | H x => exact (hf _ _ φ.unop.unop g x).symm }
  refine ⟨sheafifyLift J η F.property, fun R g x => ?_, fun m hm => ?_⟩
  · exact congrArg (fun e => e.app (op (op R)) (ULift.up (Quotient.mk (twistedSetoid k H R)
      (g, AffineGrassmannian.ofLoop k H R x)))) (toSheafify_sheafifyLift J η F.property)
  · refine sheafifyLift_unique J η F.property m ?_
    ext U p
    obtain ⟨p⟩ := p
    induction p using Quotient.inductionOn with
    | h p =>
      obtain ⟨g, y⟩ := p
      induction y using QuotientGroup.induction_on with
      | H x => exact hm _ g x

/-- **The fpqc quotient**: for a smooth group the twisted product is a sheaf for the fpqc topology,
and a map from the pairs of loops to any fpqc sheaf that is constant on the orbits of the arcs, on
both sides, comes from a unique map of sheaves. -/
theorem isFpqcQuotient [Algebra.Smooth k H] :
    Presheaf.IsSheaf (affineFpqcTopology (CommRingCat.of k)) (twistedSquareSheaf k H).obj ∧
    ∀ (F : Sheaf (affineFpqcTopology (CommRingCat.of k)) (Type (u + 1)))
      (f : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → LoopGroup k H R → F.obj.obj (op (op R))),
      (∀ (R S : CommAlgCat.{u} k) (φ : R ⟶ S) (g x : LoopGroup k H R),
        F.obj.map φ.op.op (f R g x) =
          f S ((loopGroupPresheaf k H).map φ g) ((loopGroupPresheaf k H).map φ x)) →
      (∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) (a : ArcGroup k H R),
        f R (g * ArcGroup.toLoopGroup k H R a) x = f R g (ArcGroup.toLoopGroup k H R a * x)) →
      (∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) (a : ArcGroup k H R),
        f R g (x * ArcGroup.toLoopGroup k H R a) = f R g x) →
      ∃! m : (twistedSquareSheaf k H).obj ⟶ F.obj,
        ∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R),
          m.app (op (op R)) (twistedSquarePoint k H R g x) = f R g x :=
  ⟨(isSheaf_iff_isSheaf_of_type _ _).2 isSheaf_affineFpqcTopology_twistedSquareSheaf, fun F =>
    existsUnique_desc k H ⟨F.obj, (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
      affineFppfTopology_le_affineFpqcTopology ((isSheaf_iff_isSheaf_of_type _ _).1 F.property))⟩⟩

/-- A map `f` from the pairs of loops to a presheaf, constant on the orbits of the arcs: it is
natural, and `f (g a) x = f g (a x)` and `f g (x a) = f g x` for an arc `a`. -/
def IsConstantOnOrbits {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1)}
    (f : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → LoopGroup k H R → F.obj (op (op R))) : Prop :=
  (∀ (R S : CommAlgCat.{u} k) (φ : R ⟶ S) (g x : LoopGroup k H R), F.map φ.op.op (f R g x) =
      f S ((loopGroupPresheaf k H).map φ g) ((loopGroupPresheaf k H).map φ x)) ∧
    ∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) (a : ArcGroup k H R),
      f R (g * ArcGroup.toLoopGroup k H R a) x = f R g (ArcGroup.toLoopGroup k H R a * x) ∧
        f R g (x * ArcGroup.toLoopGroup k H R a) = f R g x

/-- The universal property of the fpqc quotient in short: these maps come from maps of sheaves. -/
theorem existsUnique_desc_fpqc [Algebra.Smooth k H]
    (F : Sheaf (affineFpqcTopology (CommRingCat.of k)) (Type (u + 1)))
    (f : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → LoopGroup k H R → F.obj.obj (op (op R)))
    (hf : IsConstantOnOrbits k H f) :
    ∃! m : (twistedSquareSheaf k H).obj ⟶ F.obj,
      ∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R),
        m.app (op (op R)) (twistedSquarePoint k H R g x) = f R g x :=
  (isFpqcQuotient k H).2 F f hf.1 (fun R g x a => (hf.2 R g x a).1) fun R g x a => (hf.2 R g x a).2

/-- **Two pairs of loops give one point exactly when an arc carries the one to the other**:
`[g, x] = [g', x']` exactly when one arc `h` has `g' = g h` and carries `x' L⁺G` to `x L⁺G`. -/
theorem twistedSquarePoint_eq_iff (R : CommAlgCat.{u} k) (g x g' x' : LoopGroup k H R) :
    twistedSquarePoint k H R g x = twistedSquarePoint k H R g' x' ↔
      ∃ a : ArcGroup k H R, g' = g * ArcGroup.toLoopGroup k H R a ∧
        loopQuotientPoint k H R (ArcGroup.toLoopGroup k H R a * x') =
          loopQuotientPoint k H R x := by
  rw [← (bijective_twistedFst_convolutionMul R).1.eq_iff, Prod.ext_iff, twistedFst_point,
    twistedFst_point, convolutionMul_point, convolutionMul_point]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨a, ha, -⟩ := existsUnique_arc_of_loopQuotientPoint_eq k H R h₁
    subst ha
    refine ⟨a, rfl, ?_⟩
    rw [loopQuotientPoint_eq_iff] at h₂ ⊢
    convert inv_mem h₂ using 1
    group
  · rintro ⟨a, rfl, h⟩
    refine ⟨(point_mul_arc k H R g a).symm, ?_⟩
    rw [loopQuotientPoint_eq_iff] at h ⊢
    convert inv_mem h using 1
    group

/-- **The twisted product is isomorphic to `Gr × Gr`**, by `[g, x] ↦ (g, g x)`. -/
theorem exists_iso_prod :
    ∃ e : twistedSquare k H ≅ FunctorToTypes.prod (loopQuotient k H) (loopQuotient k H),
      ∀ (R : CommAlgCat.{u} k) (g x : LoopGroup k H R),
        e.hom.app R (twistedSquarePoint k H R g x) =
          (loopQuotientPoint k H R g, loopQuotientPoint k H R (g * x)) := by
  let η := FunctorToTypes.prod.lift (twistedFst k H) (convolutionMul k H)
  have (R : CommAlgCat.{u} k) : IsIso (η.app R) :=
    (isIso_iff_bijective _).2 (bijective_twistedFst_convolutionMul R)
  have := NatIso.isIso_of_isIso_app η
  exact ⟨asIso η, fun R g x =>
    Prod.ext (twistedFst_point k H R g x) (convolutionMul_point k H R g x)⟩

/-- Every point of the twisted product comes from a pair of loops on an fppf covering. -/
theorem exists_cover_pair (R : CommAlgCat.{u} k) (p : (twistedSquare k H).obj R) :
    ∃ S ∈ affineFppfTopology (CommRingCat.of k) (op R), ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T),
      S φ.op → ∃ g x, (twistedSquare k H).map φ p = twistedSquarePoint k H T g x := by
  refine ⟨_, Presheaf.imageSieve_mem (affineFppfTopology (CommRingCat.of k))
    (toSheafify (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ twistedCosetFunctor k H ⋙ uliftFunctor.{u + 1})) p, ?_⟩
  rintro T φ ⟨⟨c⟩, hc⟩
  induction c using Quotient.inductionOn with
  | h a =>
    obtain ⟨g, y⟩ := a
    induction y using QuotientGroup.induction_on with
    | H x => exact ⟨g, x, hc.symm⟩

/-- **The twist is seen on the points of `GL₂`**: moving an arc from the first entry to the second
changes the coset there, so `[u, d]` is `[1, u d]` and not `[1, d]`. -/
theorem glTwo_twist (k : Type u) [Field k] :
    twistedSquarePoint k (GLTwo k) (CommAlgCat.of k k) (ArcGroup.toLoopGroup k _ k (shearArc k))
        (diagLoop k) =
      twistedSquarePoint k _ (CommAlgCat.of k k) 1
        (ArcGroup.toLoopGroup k _ k (shearArc k) * diagLoop k) ∧
    twistedSquarePoint k (GLTwo k) (CommAlgCat.of k k) (ArcGroup.toLoopGroup k _ k (shearArc k))
        (diagLoop k) ≠
      twistedSquarePoint k _ (CommAlgCat.of k k) 1 (diagLoop k) := by
  have key := twistedSquarePoint_eq_iff k (GLTwo k) (CommAlgCat.of k k)
  refine ⟨((key 1 (ArcGroup.toLoopGroup k _ k (shearArc k) * diagLoop k)
    (ArcGroup.toLoopGroup k _ k (shearArc k)) (diagLoop k)).2
      ⟨shearArc k, (one_mul (ArcGroup.toLoopGroup k (GLTwo k) k (shearArc k))).symm, rfl⟩).symm,
    fun h => ?_⟩
  obtain ⟨a, ha, h⟩ := (key (ArcGroup.toLoopGroup k _ k (shearArc k)) (diagLoop k) 1
    (diagLoop k)).1 h
  have ha' : ArcGroup.toLoopGroup k (GLTwo k) k a =
      (ArcGroup.toLoopGroup k _ k (shearArc k))⁻¹ := eq_inv_of_mul_eq_one_right ha.symm
  obtain ⟨b, hb⟩ := (loopQuotientPoint_eq_iff k (GLTwo k) (CommAlgCat.of k k) _ _).1 h
  refine diagLoop_conj_notMem k ⟨b, hb.trans ?_⟩
  change (ArcGroup.toLoopGroup k (GLTwo k) k a * diagLoop k)⁻¹ * diagLoop k = _
  rw [ha', mul_inv_rev, inv_inv]

/-- For `𝔾ₘ` the pair `(t, t⁻¹)` is not the pair `(1, 1)`, though the products agree: the twisted
product is not the affine Grassmannian. -/
theorem gm_pair_ne (k : Type u) [Field k] :
    twistedSquarePoint k (LaurentPolynomial k) (CommAlgCat.of k k) (gmLoop k) (gmLoop k)⁻¹ ≠
      twistedSquarePoint k _ (CommAlgCat.of k k) 1 1 := by
  intro h
  obtain ⟨a, ha, -⟩ := (twistedSquarePoint_eq_iff k (LaurentPolynomial k) (CommAlgCat.of k k)
    (gmLoop k) (gmLoop k)⁻¹ 1 1).1 h
  exact gmLoop_notMem_range k ⟨a⁻¹, (map_inv _ _).trans (inv_eq_of_mul_eq_one_left ha.symm)⟩

end AlgebraicGeometry.TwistedQuotientTests

end
