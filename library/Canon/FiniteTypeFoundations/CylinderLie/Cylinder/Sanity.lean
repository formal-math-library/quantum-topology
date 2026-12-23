/-
Tests for homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TwistedProduct
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SideTwist
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Composite
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LinkingOne
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedSum
import Canon.Lemmas.FiniteTypeFoundations.Topology.DoubleHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FurtherTheory.CylinderValues.OfLinking
import Canon.FiniteTypeFoundations.Cobordism.Composition

/-!
# Tests for homology cylinders over `F_g`

`C` contains the class of the product, is closed under the composition of cobordisms and lies in
the Lagrangian classes, where the linking matrix of the product singles it out.  The mapping
cylinder of a homeomorphism fixing the rim is in `C` exactly when the homeomorphism acts trivially
on first homology, so the Torelli group maps to `C` and the twist of a handle, whose cylinder is
Lagrangian, does not.  Over the square `F₀` the homology cylinders are the homology cubes.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderSanity

open Function Set CategoryTheory AlgebraicTopology

variable {g : ℕ}

/-- **Real example**: the product `F_g × [-1, 1]` is a homology cylinder, for every genus. -/
theorem isHomologyCylinder_identity (g : ℕ) : (Cobordism.identity g).IsHomologyCylinder :=
  Cobordism.firstHomologyMap_identity_ends g

/-- Its class is an element of `C`. -/
theorem nonempty_cylinder (g : ℕ) : Nonempty (CylinderLie.Cylinder g) :=
  ⟨CylinderLie.Cylinder.mk _ (isHomologyCylinder_identity g)⟩

/-- **Non-example**: a cobordism both of whose ends induce isomorphisms, unequal ones, for
`g ≥ 1`. -/
theorem exists_not_isHomologyCylinder (i : Fin g) :
    ∃ N : Cobordism g g, Bijective (firstHomologyMap N.top) ∧
      Bijective (firstHomologyMap N.bottom) ∧ ¬ N.IsHomologyCylinder := by
  obtain ⟨N, ht, hb, hne⟩ := exists_twistedProduct i
  exact ⟨N, ht, hb, fun h => hne h.2.2⟩

/-- The ends of a homology cylinder are Lagrangian data: a homology cylinder is a Lagrangian
cobordism. -/
theorem isLagrangian {M : Cobordism g g} (hM : M.IsHomologyCylinder) : M.IsLagrangian := by
  obtain ⟨ht, -, he⟩ := hM
  exact ⟨by rw [LinearMap.range_eq_top.2 ht.2]; exact sup_top_eq _, by rw [he]⟩

/-- A homology cylinder has the first homology of the surface. -/
theorem nonempty_linearEquiv {M : Cobordism g g} (hM : M.IsHomologyCylinder) :
    ∃ e : firstHomology (standardSurface g) ≃ₗ[ℤ] firstHomology M.carrier,
      ∀ x, e x = firstHomologyMap M.top x ∧ e x = firstHomologyMap M.bottom x :=
  ⟨LinearEquiv.ofBijective _ hM.1, fun x =>
    ⟨rfl, (congrArg (fun f => f x) hM.2.2 :)⟩⟩

/-- Being a homology cylinder is a property of the class. -/
theorem isHomologyCylinder_of_equivalent {M N : Cobordism g g} (h : M.Equivalent N)
    (hM : M.IsHomologyCylinder) : N.IsHomologyCylinder := by
  obtain ⟨F, hF, -⟩ := h
  obtain ⟨ht, hb, he⟩ := hM
  have key : ∀ (a : C(standardSurface g, M.carrier)) (b : C(standardSurface g, N.carrier)),
      (∀ x, F (a x) = b x) → firstHomologyMap b =
        (firstHomologyMap (F : C(M.carrier, N.carrier))).comp (firstHomologyMap a) := by
    intro a b hab
    have hb' : b = (F : C(M.carrier, N.carrier)).comp a :=
      ContinuousMap.ext fun x => (hab x).symm
    subst hb'
    rw [← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl
  have hF' : Bijective (firstHomologyMap (F : C(M.carrier, N.carrier))) := by
    exact ConcreteCategory.bijective_of_isIso ((singularHomologyB ℤ 1).map
      (TopCat.isoOfHomeo (X := TopCat.of M.carrier) (Y := TopCat.of N.carrier) F).hom)
  have et := key M.top N.top fun x => hF _
  have eb := key M.bottom N.bottom fun x => hF _
  refine ⟨?_, ?_, ?_⟩
  · rw [et]; exact hF'.comp ht
  · rw [eb]; exact hF'.comp hb
  · rw [et, eb, he]

/-- Every element of `C` is the class of a homology cylinder. -/
theorem exists_eq_mk (x : CylinderLie.Cylinder g) :
    ∃ (M : Cobordism g g) (hM : M.IsHomologyCylinder), x = CylinderLie.Cylinder.mk M hM := by
  obtain ⟨c, M, rfl, hM⟩ := x
  exact ⟨M, hM, rfl⟩

/-- Every cobordism in a class of `C` is a homology cylinder. -/
theorem isHomologyCylinder_of_mem (x : CylinderLie.Cylinder g) {M : Cobordism g g}
    (h : x.toClass = Quot.mk _ M) : M.IsHomologyCylinder := by
  obtain ⟨N, hN, hcyl⟩ := x.2
  exact isHomologyCylinder_of_equivalent (Cobordism.equivalent_of_mk_eq (hN.trans h)) hcyl

/-- **Non-example**: the class of the twisted product, which acts on the homology of the surface by
another isomorphism than the identity, is not in `C`. -/
theorem exists_class_notMem (i : Fin g) :
    ∃ c : CobordismClass g g, ∀ x : CylinderLie.Cylinder g, x.1 ≠ c := by
  obtain ⟨N, -, -, hne⟩ := exists_twistedProduct i
  exact ⟨Quot.mk _ N, fun x h => hne (isHomologyCylinder_of_mem x h).2.2⟩

/-- **Real example**: over a surface of positive genus `C` has more than one element, the product
with the side turned once being another class than the product. -/
theorem exists_cylinder_ne (i : Fin g) : ∃ x y : CylinderLie.Cylinder g, x ≠ y := by
  obtain ⟨N, hN, hne⟩ := exists_sideTurned i
  exact ⟨.mk N hN, .mk _ (Cobordism.firstHomologyMap_identity_ends g),
    fun h => hne (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val h))⟩

/-- **The monoid law keeps to `C`**: the composite of two classes of `C` is a class of `C`. -/
theorem exists_comp_eq (x y : CylinderLie.Cylinder g) :
    ∃ z : CylinderLie.Cylinder g, z.1 = CobordismClass.comp y.1 x.1 := by
  obtain ⟨c, M, rfl, hM⟩ := x
  obtain ⟨d, N, rfl, hN⟩ := y
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
  exact ⟨.mk P (hP.isHomologyCylinder hN hM), (CobordismClass.comp_mk hP).symm⟩

/-- **`C` lies in `LCob(g, g)`**: every cobordism in a class of `C` is Lagrangian. -/
theorem isLagrangian_of_mem (x : CylinderLie.Cylinder g) {M : Cobordism g g}
    (h : x.1 = Quot.mk _ M) : M.IsLagrangian :=
  isLagrangian (isHomologyCylinder_of_mem x h)

/-- **Homology cylinders among Lagrangian cobordisms** are those with the linking matrix of the
product. -/
theorem isHomologyCylinder_iff_isLinkingMatrix {M : Cobordism g g} :
    M.IsHomologyCylinder ↔ M.IsLinkingMatrix (Matrix.fromBlocks 0 1 1 0) :=
  ⟨Cobordism.IsHomologyCylinder.isLinkingMatrix,
    FurtherTheory.CylinderValues.isHomologyCylinder_of_isLinkingMatrix⟩

/-- **Value**: over the square `F₀` the homology cylinders are the homology cubes. -/
theorem isHomologyCylinder_iff_isHomologyCube {M : Cobordism 0 0} :
    M.IsHomologyCylinder ↔ M.IsHomologyCube := by
  have h0 := subsingleton_firstHomology_surface_zero
  constructor
  · rintro ⟨ht, -, -⟩
    have := M.compactSpace
    have := M.connectedSpace
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface 0 0)
    refine hasHomologyOfPoint_of_subsingleton_homology_one M.isTopologicalManifold ?_
      ht.2.subsingleton
    exact M.range_param.subst (motive := IsPathConnected)
      (isPathConnected_range M.param.continuous)
  · intro h
    have h1 : Subsingleton (firstHomology M.carrier) :=
      BottomTopTangle.subsingleton_of_isHomologyCube h one_ne_zero
    have hb (f : firstHomology (standardSurface 0) →ₗ[ℤ] firstHomology M.carrier) : Bijective f :=
      ⟨injective_of_subsingleton f, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    exact ⟨hb _, hb _, LinearMap.ext fun x => Subsingleton.elim _ _⟩

/-- **Non-example**: the doubled solid torus, a cobordism from the square to itself whose two ends
induce one injective map, not an isomorphism. -/
theorem exists_injective_not_isHomologyCylinder :
    ∃ N : Cobordism 0 0, Injective (firstHomologyMap N.top) ∧
      firstHomologyMap N.top = firstHomologyMap N.bottom ∧ ¬ N.IsHomologyCylinder := by
  have h0 := subsingleton_firstHomology_surface_zero
  obtain ⟨N, hN⟩ := exists_not_isHomologyCube
  exact ⟨N, injective_of_subsingleton _,
    LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero],
    fun h => hN (isHomologyCylinder_iff_isHomologyCube.1 h)⟩

/-- **The Torelli group**: the class of the mapping cylinder of a homeomorphism fixing the rim is
in `C` exactly when the homeomorphism acts as the identity on first homology. -/
theorem exists_val_eq_mappingCylinder_iff {φ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) :
    (∃ x : CylinderLie.Cylinder g, x.1 = Quot.mk _ (Cobordism.mappingCylinder φ hφ)) ↔
      firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id := by
  refine ⟨fun ⟨x, hx⟩ => ?_,
    fun h => ⟨.mk _ (Cobordism.isHomologyCylinder_mappingCylinder hφ h), rfl⟩⟩
  obtain ⟨-, -, he⟩ := isHomologyCylinder_of_mem x hx
  obtain ⟨et, eb⟩ := Cobordism.firstHomologyMap_mappingCylinder hφ
  rw [et, eb] at he
  exact LinearMap.ext fun a =>
    (Cobordism.firstHomologyMap_identity_ends g).1.1 (LinearMap.congr_fun he a)

/-- **`C` is smaller than `LCob(g, g)`**: the mapping cylinder of the twist along the meridian of a
handle is Lagrangian, and its class is not in `C`. -/
theorem exists_isLagrangian_notMem (i : Fin g) :
    ∃ N : Cobordism g g, N.IsLagrangian ∧ ∀ x : CylinderLie.Cylinder g, x.1 ≠ Quot.mk _ N :=
  ⟨Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i),
    (Cobordism.isLagrangian_mappingCylinder_iff _).2 (map_surfaceLagrangian_handleTwist i),
    fun x hx => firstHomologyMap_handleTwist_ne i
      (((exists_val_eq_mappingCylinder_iff (fixesRim_handleTwist i)).1 ⟨x, hx⟩).trans
        SingularHomology.integralH1.map_id.symm)⟩

end FiniteTypeFoundations.CylinderSanity

end
