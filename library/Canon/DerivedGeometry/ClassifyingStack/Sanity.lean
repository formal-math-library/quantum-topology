import Canon.DerivedGeometry.ClassifyingMap
import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors
import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.BarPowers
import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.RootTwoTorsor
import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.TorsorEdges
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Algebra.Rat

/-!
# Tests for the classifying stack

The classifying prestack has the trivial torsor over the discrete ground algebra, with
automorphisms the rational points of the group: none but the identity for the trivial group, whose
classifying stack is the point, and others for the multiplicative group over the rationals.  Over
another algebra the automorphisms are the points of the group there, which are more for the cube
roots of unity.  The classifying prestack is the realisation of the bar construction of the group.

Every affine group has a classifying stack, a derived stack that receives exactly the maps that the
classifying prestack does.  Classifying stacks of one group are equivalent, and homomorphisms induce
maps of them.  For an algebraic group in characteristic zero the points of the classifying stack
over ordinary algebras are all torsors of the group, which need not be trivial.

The point of the trivial torsor exists, is unique up to homotopy over a `ℚ`-algebra and lies over
the ground algebra; its value at each ordinary algebra is the trivial torsor.  The point of another
torsor is not the trivial torsor.
-/

namespace DerivedGeometry.ClassifyingStackSanity

universe u

open CategoryTheory Simplicial Opposite

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The trivial torsor lies over the discrete algebra `k`. -/
theorem trivialTorsor_over :
    (classifyingPoints k H).hom.app (op ⦋0⦌) (trivialTorsor k H) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) := by
  refine congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) ?_
  exact ComposableArrows.ext₀ rfl

/-- The trivial torsor over `k`, as a point of the quotient of the point. -/
abbrev torsorObject : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
  ⟨CommAlgCat.of k k, PUnit.unit⟩

/-- Its automorphisms over the identity are the rational points of the group. -/
theorem automorphisms :
    Nonempty ({f : torsorObject k H ⟶ torsorObject k H // f.base = 𝟙 _} ≃
      HopfAlgebra.Points k H k) :=
  ⟨{ toFun := fun f => f.1.elem
     invFun := fun g => ⟨⟨𝟙 _, g, rfl⟩, rfl⟩
     left_inv := fun f => Subtype.ext (ActedFunctor.QuotientPoint.Hom.ext f.2.symm rfl)
     right_inv := fun _ => rfl }⟩

/-- The classifying prestack is the geometric realisation of the bar construction of the group: maps
from it to a prestack are the maps from the cosimplicial algebra of the tensor powers of `H`.  For
flat `H` these are the powers of the group among prestacks: each is the coproduct of `H` and the
previous one among animated algebras. -/
theorem isLocalAlong_barToClassifying :
    (∀ W : Over (animatedAlgebras k), SSet.leftFibrations W.hom →
      SSet.IsLocalAlong (MainEquivalence.barToClassifying k H) W) ∧
    ∀ [Algebra ℚ k] [Module.Flat k H] (n : ℕ),
      animatedAlgebras.IsPushout (MainEquivalence.barSquare k H n) :=
  ⟨fun _ => MainEquivalence.isLocalAlong_barToClassifying k H,
    MainEquivalence.isPushout_barSquare k H⟩

/-- For the trivial group the trivial torsor has no automorphism but the identity. -/
theorem subsingleton_automorphisms :
    Subsingleton {f : torsorObject k k ⟶ torsorObject k k // f.base = 𝟙 _} := by
  obtain ⟨e⟩ := automorphisms k k
  have : Subsingleton (HopfAlgebra.Points k k k) :=
    ⟨fun f g => Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := k →ₐ[k] k) _ _))⟩
  exact e.subsingleton

/-- The automorphisms of the trivial torsor over the identity are the rational points of the group,
the composite of two being their product. -/
theorem exists_automorphisms_equiv :
    ∃ e : {f : (trivialTorsor k H).obj 0 ⟶ (trivialTorsor k H).obj 0 // f.base = 𝟙 _} ≃
        HopfAlgebra.Points k H k,
      ∀ f g, e ⟨f.1 ≫ g.1, (congrArg₂ (· ≫ ·) f.2 g.2).trans (Category.comp_id _)⟩ = e g * e f :=
  ⟨{ toFun := fun f => f.1.elem
     invFun := fun g => ⟨⟨𝟙 _, g, rfl⟩, rfl⟩
     left_inv := fun f => Subtype.ext (ActedFunctor.QuotientPoint.Hom.ext f.2.symm rfl)
     right_inv := fun _ => rfl }, fun f g =>
    (congrArg (fun b : ((trivialTorsor k H).obj 0).base ⟶ ((trivialTorsor k H).obj 0).base =>
      g.1.elem * (affineGroupFunctor k H).map b f.1.elem) g.2).trans
      (congrArg (g.1.elem * ·) ((affineGroupFunctor k H).map_id_apply _ f.1.elem))⟩

variable {k H} {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- A classifying stack is a derived stack. -/
theorem isDerivedStack (h : IsClassifyingStack k H η) : IsDerivedStack Z.obj :=
  h.2.1

/-- A classifying stack receives into every derived stack exactly the maps out of the classifying
prestack. -/
theorem isLocalAlong (h : IsClassifyingStack k H η) (W : Over (animatedAlgebras k))
    (hW : IsDerivedStack W) : SSet.IsLocalAlong η W :=
  h.2.2 W hW.1 hW

/-- The trivial torsor point carries the ground ring to a point over it. -/
theorem trivialTorsorPoint_over {π : Prestack.point k ⟶ Z}
    (h : IsTrivialTorsorPoint k H η π) :
    Nonempty (SSet.Edge ((classifyingPoints k H).hom.app (op ⦋0⦌) (trivialTorsor k H))
      ((toAnimated k).app (op ⦋0⦌) (algebraVertex (groundSemifree k)))) := by
  obtain ⟨e⟩ := h
  have h₀ : Z.proj.app (op ⦋0⦌) (η.left.app _ (trivialTorsor k H)) =
      (classifyingPoints k H).hom.app (op ⦋0⦌) (trivialTorsor k H) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _
  have h₁ : Z.proj.app (op ⦋0⦌) ((Prestack.Hom.points π).app _
      ((toAnimated k).app (op ⦋0⦌) (algebraVertex (groundSemifree k)))) =
      (toAnimated k).app (op ⦋0⦌) (algebraVertex (groundSemifree k)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj π) (op ⦋0⦌)) _
  exact ⟨(h₀ ▸ h₁ ▸ e.map Z.proj)⟩

variable (k H) in
/-- Every affine group has a classifying stack. -/
theorem exists_isClassifyingStack :
    ∃ (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj), IsClassifyingStack k H η := by
  obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  exact ⟨⟨W, h.1⟩, η, h⟩

section

variable (H)

/-- The trivial torsor lies over the ground ring. -/
theorem proj_trivialTorsor (η : classifyingPoints k H ⟶ Z.obj) :
    Z.proj.app _ (η.left.app _ (trivialTorsor k H)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- Every prestack under the classifying prestack has the point of the trivial torsor. -/
theorem exists_isTrivialTorsorPoint (η : classifyingPoints k H ⟶ Z.obj) :
    ∃ π : Prestack.point k ⟶ Z, IsTrivialTorsorPoint k H η π := by
  obtain ⟨σ, hσ, hσa⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Z.property (𝟙 _)
    (isStronglyInitial_ofAlgebraFunctor_ground k) (η.left.app _ (trivialTorsor k H))
    (proj_trivialTorsor H η)
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  exact ⟨ObjectProperty.homMk (Over.homMk σ hσ), ⟨hσa ▸ e.map σ⟩⟩

/-- Over a `ℚ`-algebra any two maps from the point that are the trivial torsor are homotopic. -/
theorem areNaturallyEquivalentOver_of_isTrivialTorsorPoint [Algebra ℚ k]
    {η : classifyingPoints k H ⟶ Z.obj} {π π' : Prestack.point k ⟶ Z}
    (h : IsTrivialTorsorPoint k H η π) (h' : IsTrivialTorsorPoint k H η π') :
    InfinityCat.AreNaturallyEquivalentOver Z.proj π.hom.left π'.hom.left := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  have hx : InfinityCat.IsStronglyInitial (Z.proj.app _ (η.left.app _ (trivialTorsor k H))) :=
    (congrArg InfinityCat.IsStronglyInitial (proj_trivialTorsor H η)).mpr
      (isStronglyInitial_ofAlgebraFunctor_ground k)
  have hw (ρ : Prestack.point k ⟶ Z) : ρ.hom.left ≫ Z.proj = 𝟙 _ := Over.w ρ.hom
  have hππ' := (hw π).trans (hw π').symm
  obtain ⟨j, hj, -⟩ := InfinityCat.exists_edge_over Z.property
    (ConcreteCategory.congr_hom (NatTrans.congr_app hππ' (op ⦋0⦌)) _) (SSet.edgeClass e)
    (SSet.edgeClass e') (hx.hom_eq _ _)
  have hv := (isStronglyInitial_toAnimated_ground k).leftAnodyne
  rw [SSet.yonedaEquiv_symm_zero] at hv
  exact SSet.leftFibrations.areNaturallyEquivalentOver_of_vertex Z.property _ hv hππ'
    (SSet.leftFibrations.areNaturallyEquivalentOver_of_edges Z.property (SSet.Edge.id _) j
      ((SSet.σ_naturality_apply _ _ _).trans hj.symm))

/-- A map from the point that is homotopic to the trivial torsor is the trivial torsor. -/
theorem isTrivialTorsorPoint_of_areNaturallyEquivalentOver {η : classifyingPoints k H ⟶ Z.obj}
    {π π' : Prestack.point k ⟶ Z} (h : IsTrivialTorsorPoint k H η π)
    (h' : InfinityCat.AreNaturallyEquivalentOver Z.proj π.hom.left π'.hom.left) :
    IsTrivialTorsorPoint k H η π' := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨e⟩ := h
  obtain ⟨i⟩ := InfinityCat.nonempty_hoObj_iso_of_areNaturallyEquivalent h'.areNaturallyEquivalent
    ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  exact ⟨(InfinityCat.TwoCells.exists_homMk_eq (SSet.edgeClass e ≫ i.hom)).choose⟩

/-- Over a `ℚ`-algebra the value of the trivial torsor point at each ordinary algebra is the trivial
torsor there. -/
theorem exists_edge_of_isTrivialTorsorPoint [Algebra ℚ k] {η : classifyingPoints k H ⟶ Z.obj}
    {π : Prestack.point k ⟶ Z} (h : IsTrivialTorsorPoint k H η π)
    (x : (classifyingPoints k H).left _⦋0⦌) :
    ∃ e : SSet.Edge (η.left.app _ x)
        ((Prestack.Hom.points π).app _ ((classifyingPoints k H).hom.app _ x)),
      Z.proj.app _ e.edge =
        (animatedAlgebras k : SSet.{u + 1}).σ 0 (Z.proj.app _ (η.left.app _ x)) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨e⟩ := h
  have hx : InfinityCat.IsStronglyInitial (Z.proj.app _ (η.left.app _ (trivialTorsor k H))) :=
    (congrArg InfinityCat.IsStronglyInitial (proj_trivialTorsor H η)).mpr
      (isStronglyInitial_ofAlgebraFunctor_ground k)
  obtain ⟨a⟩ := (isStronglyInitial_toAnimated_ground k).nonempty_edge
    ((classifyingPoints k H).hom.app _ x)
  obtain ⟨b⟩ : Nonempty (SSet.Edge (trivialTorsor k H) x) := by
    obtain ⟨y, rfl⟩ : ∃ y, x = ComposableArrows.mk₀ y := ⟨_, ComposableArrows.ext₀ rfl⟩
    exact ⟨nerve.homEquiv.symm ⟨CommAlgCat.ofHom (Algebra.ofId k y.base), 1, rfl⟩⟩
  have hw : Z.proj.app _ (η.left.app _ x) = Z.proj.app _
      ((Prestack.Hom.points π).app _ ((classifyingPoints k H).hom.app _ x)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) x).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj π) (op ⦋0⦌)) _).symm
  obtain ⟨j, hj, -⟩ := InfinityCat.exists_edge_over Z.property hw (SSet.edgeClass (b.map η.left))
    (SSet.edgeClass e ≫ SSet.edgeClass (a.map (Prestack.Hom.points π))) (hx.hom_eq _ _)
  exact ⟨j, hj⟩

variable (k) in
/-- The classifying stack of the trivial group is the point. -/
theorem isClassifyingStack_point :
    IsClassifyingStack k k (Over.homMk (classifyingPoints k k).hom (Category.comp_id _) :
      classifyingPoints k k ⟶ (Prestack.point k).obj) := by
  have hp (R : CommAlgCat.{u} k) : Subsingleton ((affineGroupFunctor k k).obj R) :=
    ⟨fun f g => Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := k →ₐ[k] R) _ _))⟩
  let t : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k k)) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  have ht : Limits.IsInitial t := Limits.IsInitial.ofUniqueHom
    (fun a => ⟨CommAlgCat.ofHom (Algebra.ofId k a.base), 1, rfl⟩)
    fun a f => ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext (Subsingleton.elim _ _))
      ((hp a.base).elim _ _)
  let v : Δ[0] ⟶ (classifyingPoints k k).left := SSet.const (ComposableArrows.mk₀ t)
  refine ⟨(Prestack.point k).property, Prestack.point.isDerivedStack k, fun W hW _ =>
    SSet.isLocalAlong_of_comp_leftAnodyne
      (P := Over.mk (v ≫ (classifyingPoints k k).hom)) (Over.homMk v rfl) _
      (leftAnodyne_const_of_isInitial ht) ?_ hW⟩
  change SSet.leftAnodyne (v ≫ (classifyingPoints k k).hom)
  rw [show v ≫ (classifyingPoints k k).hom =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) from
    (SSet.const_comp _ _).trans (congrArg SSet.const
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))),
    ← SSet.yonedaEquiv_symm_zero]
  exact (isStronglyInitial_ofAlgebraFunctor_ground k).leftAnodyne

end

/-- Any two classifying stacks of a group are equivalent over algebras, compatibly with the maps
from the classifying prestack. -/
theorem exists_equivalence (h : IsClassifyingStack k H η) {Z' : Prestack k}
    {η' : classifyingPoints k H ⟶ Z'.obj} (h' : IsClassifyingStack k H η') :
    ∃ e : Z ⟶ Z', InfinityCat.IsEquivalenceOver Z.proj Z'.proj e.hom.left ∧
      InfinityCat.AreNaturallyEquivalentOver Z'.proj (η.left ≫ e.hom.left) η'.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he, he'⟩ := h.exists_isEquivalenceOver h'
  exact ⟨ObjectProperty.homMk e, he, he'⟩

/-- The classifying stack of an algebraic group in characteristic zero classifies its torsors: over
ordinary algebras its points are the torsors that are trivial étale locally, and every torsor is
one. -/
theorem exists_isEquivalenceOver_torsors {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (h : IsClassifyingStack k H η) :
    (∃ ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj,
      InfinityCat.AreNaturallyEquivalentOver Z.proj
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
        InfinityCat.IsEquivalenceOver (ClassicalPrestack.torsors k H).pointsProjection
          (SatakeTheory.DerivedFoundations.classicalPointsProjection Z.obj)
          (SatakeTheory.DerivedFoundations.toClassicalPoints ψ)) ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] (U : HopfAlgebra.AffineTorsor k H B),
        U.IsLocallyTrivial := by
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  obtain ⟨ψ, hψ⟩ := SatakeTheory.DerivedFoundations.exists_torsorsMap_isClassifyingStack h
  exact ⟨⟨ψ, hψ, SatakeTheory.DerivedFoundations.isEquivalenceOver_torsors h ψ hψ⟩,
    fun _ _ _ U => U.isLocallyTrivial_of_smooth⟩

/-- The classifying stack of the square roots of unity over the rationals has a point to which no
edge leads from the trivial torsor: the torsor of the square roots of two.  So it is more than the
classifying prestack, where the trivial torsor leads to every point. -/
theorem exists_isEmpty_edge_rootsOfUnity {Z : Prestack ℚ}
    {η : classifyingPoints ℚ (AddMonoidAlgebra ℚ (ZMod 2)) ⟶ Z.obj}
    (h : IsClassifyingStack ℚ (AddMonoidAlgebra ℚ (ZMod 2)) η) :
    ∃ z : Z.points _⦋0⦌, IsEmpty (SSet.Edge (η.left.app _ (trivialTorsor ℚ _)) z) :=
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℚ (AddMonoidAlgebra ℚ (ZMod 2))
  have ⟨z, _, hz⟩ := MainEquivalence.exists_isEmpty_edge h MainEquivalence.rootTwoTorsor
    (HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth _)
      MainEquivalence.isEmpty_trivialisation_rootTwoTorsor
  ⟨z, hz⟩

/-- Non-example: the torsor of the square roots of two is a map from the point to the classifying
stack of the square roots of unity that is not the trivial torsor. -/
theorem exists_not_isTrivialTorsorPoint_rootsOfUnity {Z : Prestack ℚ}
    {η : classifyingPoints ℚ (AddMonoidAlgebra ℚ (ZMod 2)) ⟶ Z.obj}
    (h : IsClassifyingStack ℚ (AddMonoidAlgebra ℚ (ZMod 2)) η) :
    ∃ π : Prestack.point ℚ ⟶ Z,
      ¬ IsTrivialTorsorPoint ℚ (AddMonoidAlgebra ℚ (ZMod 2)) η π := by
  have := animatedAlgebras.quasicategory ℚ
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℚ (AddMonoidAlgebra ℚ (ZMod 2))
  obtain ⟨z, hz, hz'⟩ := MainEquivalence.exists_isEmpty_edge h MainEquivalence.rootTwoTorsor
    (HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth _)
      MainEquivalence.isEmpty_trivialisation_rootTwoTorsor
  obtain ⟨σ, hσ, rfl⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Z.property (𝟙 _)
    (isStronglyInitial_ofAlgebraFunctor_ground ℚ) z hz
  obtain ⟨a⟩ := (isStronglyInitial_toAnimated_ground ℚ).nonempty_edge
    ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ)))
  refine ⟨ObjectProperty.homMk (Over.homMk σ hσ), fun ⟨e⟩ => hz'.false ?_⟩
  exact (InfinityCat.TwoCells.exists_homMk_eq
    (SSet.edgeClass e ≫ SSet.edgeClass (a.map σ))).choose

/-- A homomorphism of groups `G' ⟶ G` induces a map `pt/G' ⟶ pt/G` of classifying stacks, unique
up to homotopy. -/
theorem exists_isInducedClassifyingMap {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    (π : H →ₐc[k] H') (h : IsClassifyingStack k H η) {Z' : Prestack k}
    {η' : classifyingPoints k H' ⟶ Z'.obj} (h' : IsClassifyingStack k H' η') :
    ∃ f : Z' ⟶ Z, IsInducedClassifyingMap π η' η f ∧
      ∀ g : Z' ⟶ Z, IsInducedClassifyingMap π η' η g →
        InfinityCat.AreNaturallyEquivalentOver Z.proj g.hom.left f.hom.left := by
  have := animatedAlgebras.quasicategory k
  have hl := h'.2.2 Z.obj h.1 h.2.1
  obtain ⟨f, hf⟩ := hl.exists_comp_areNaturallyEquivalentOver h.1 (classifyingPointsMap π ≫ η)
  have hc := h.1.isCoCartesianFibration
  exact ⟨ObjectProperty.homMk f, hf, fun g hg => hl.areNaturallyEquivalentOver h.1
    (f := g.hom) (f' := f) (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hc hg
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hc hf))⟩

/-- Non-example: when the trivial torsor goes to one of two separate points, the section at the
other point is not the trivial torsor. -/
theorem exists_not_isTrivialTorsorPoint (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] :
    ∃ (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj) (π : Prestack.point k ⟶ Z),
      ¬ IsTrivialTorsorPoint k H η π :=
  ⟨_, _, _, twoPointPrestack.not_isTrivialTorsorPoint H⟩

/-- Non-example: the prestack with two separate points is no classifying stack, since it has two
components over the zero algebra. -/
theorem not_isClassifyingStack_twoPoints (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] : ¬ IsClassifyingStack k H (twoPointPrestack.ofClassifying k H false) :=
  fun h => by
    obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
    let pt (b : Bool) : (twoPointPrestack k).points _⦋0⦌ :=
      (Z, nerveEquiv.symm (Discrete.mk (ULift.up b)))
    obtain ⟨e⟩ := (isDerivedStack h).nonempty_edge_over hZ (y₀ := pt false) (y₁ := pt true) rfl rfl
    exact (twoPointPrestack.isEmpty_edge rfl rfl).false e

open WithConv in
/-- For the multiplicative group over the rationals the trivial torsor has an automorphism over
the identity that is not the identity. -/
theorem exists_automorphism_torus :
    ∃ f : (trivialTorsor ℚ (AddMonoidAlgebra ℚ ℤ)).obj 0 ⟶
        (trivialTorsor ℚ (AddMonoidAlgebra ℚ ℤ)).obj 0, f.base = 𝟙 _ ∧ f ≠ 𝟙 _ := by
  let p : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ := HopfAlgebra.Points.ofAlgHom ℚ _
    (AddMonoidAlgebra.lift ℚ ℚ ℤ
      ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))))
  refine ⟨⟨𝟙 _, p, rfl⟩, rfl, fun h => ?_⟩
  have h0 : p = 1 := congrArg ActedFunctor.QuotientPoint.Hom.elem h
  have h1 := congrArg (fun q : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ =>
    (q : WithConv (AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ)).ofConv (AddMonoidAlgebra.single 1 1)) h0
  change AddMonoidAlgebra.lift ℚ ℚ ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) =
    algebraMap ℚ ℚ (Coalgebra.counit (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ))) at h1
  rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.counit_single] at h1
  simp at h1

/-- For the multiplicative group over the rationals the classifying prestack has two different
loops at the trivial torsor. -/
theorem exists_ne_loops_torus :
    ∃ e e' : SSet.Edge (trivialTorsor ℚ (AddMonoidAlgebra ℚ ℤ))
        (trivialTorsor ℚ (AddMonoidAlgebra ℚ ℤ)), e ≠ e' := by
  obtain ⟨f, -, hf⟩ := exists_automorphism_torus
  refine ⟨nerve.homEquiv.symm f, nerve.homEquiv.symm (𝟙 _), fun h => hf ?_⟩
  exact (nerve.homEquiv (C := ActedFunctor.QuotientPoint
    (ActedFunctor.point (affineGroupFunctor ℚ (AddMonoidAlgebra ℚ ℤ))))).symm.injective h

/-- The cube roots of unity have no rational point but `1`, and yet the trivial torsor has two edges
to one point of the classifying prestack: over the algebra of functions on the group it has more
automorphisms. -/
theorem exists_ne_edges_rootsOfUnity :
    ∃ (y : (classifyingPoints ℚ (AddMonoidAlgebra ℚ (ZMod 3))).left _⦋0⦌)
      (e e' : SSet.Edge (trivialTorsor ℚ (AddMonoidAlgebra ℚ (ZMod 3))) y), e ≠ e' := by
  let H := AddMonoidAlgebra ℚ (ZMod 3)
  let t : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor ℚ H)) :=
    ⟨CommAlgCat.of ℚ ℚ, PUnit.unit⟩
  let y : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor ℚ H)) :=
    ⟨CommAlgCat.of ℚ H, PUnit.unit⟩
  let f (g : HopfAlgebra.Points ℚ H H) : t ⟶ y := ⟨CommAlgCat.ofHom (Algebra.ofId ℚ H), g, rfl⟩
  refine ⟨ComposableArrows.mk₀ y, nerve.homEquiv.symm (f (HopfAlgebra.Points.ofAlgHom ℚ H
    (AlgHom.id ℚ H))), nerve.homEquiv.symm (f 1), fun h => ?_⟩
  have h0 := congrArg ActedFunctor.QuotientPoint.Hom.elem (nerve.homEquiv.symm.injective h)
  have h1 := congrArg (fun q : HopfAlgebra.Points ℚ H H =>
    (q : WithConv (H →ₐ[ℚ] H)).ofConv (AddMonoidAlgebra.single 1 1)) h0
  change AddMonoidAlgebra.single (1 : ZMod 3) (1 : ℚ) =
    algebraMap ℚ H (Coalgebra.counit (AddMonoidAlgebra.single (1 : ZMod 3) (1 : ℚ))) at h1
  rw [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one,
    AddMonoidAlgebra.one_def] at h1
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h1)

end DerivedGeometry.ClassifyingStackSanity
