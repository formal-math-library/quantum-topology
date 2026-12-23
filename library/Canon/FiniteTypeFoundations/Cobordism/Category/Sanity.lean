/-
Tests for the categories of cobordisms.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.FiniteTypeFoundations.Cobordism.Category
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.NoncommutingCylinders
import Canon.Lemmas.FiniteTypeFoundations.Examples.NoncommutingLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedIdentity
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Tests for the categories `Cob` and `LCob`
-/

noncomputable section

namespace FiniteTypeFoundations.CategorySanity

open AlgebraicTopology CategoryTheory Set

/-- The objects are the natural numbers. -/
theorem genus_of (g : ℕ) :
    CobObj.genus (Cob.of g) = g ∧ LCobObj.genus (LCob.of g) = g :=
  ⟨rfl, rfl⟩

/-- The bundled categories are the category structures on the natural numbers, and these are the
instances. -/
theorem category_eq :
    Cob.category = (inferInstance : Category.{1} CobObj) ∧
      LCob.category = (inferInstance : Category.{1} LCobObj) ∧
      Cob = Cat.of CobObj ∧ LCob = Cat.of LCobObj :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Morphisms of `Cob` from `g` to `f` are the classes of cobordisms from `F_g` to `F_f`. -/
theorem hom_cob (g f : ℕ) : (Cob.of g ⟶ Cob.of f) = CobordismClass g f :=
  rfl

/-- Morphisms of `LCob` from `g` to `f` are the classes of Lagrangian cobordisms. -/
theorem hom_lcob (g f : ℕ) : (LCob.of g ⟶ LCob.of f) = LagrangianClass g f :=
  rfl

/-- `a ≫ b` is represented by `M` stacked on `N`. -/
theorem comp_cob {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hP : Cobordism.IsComposite M N P) :
    CategoryStruct.comp (X := Cob.of g) (Y := Cob.of h) (Z := Cob.of f) (CobordismClass.mk M)
      (CobordismClass.mk N) = CobordismClass.mk P :=
  CobordismClass.comp_mk hP

/-- The identity of `g` is represented by the product. -/
theorem id_cob (g : ℕ) : 𝟙 (Cob.of g) = CobordismClass.mk (Cobordism.identity g) :=
  rfl

/-- The inclusion of `LCob` in `Cob`. -/
def inclusion : LCob ⥤ Cob where
  obj a := Cob.of (LCobObj.genus a)
  map φ := Subtype.val φ

/-- **`LCob` is a subcategory of `Cob`.** -/
theorem inclusion_faithful : inclusion.Faithful :=
  ⟨fun {_ _ _ _} h => Subtype.ext h⟩

/-- A morphism of `Cob` is in `LCob` exactly if it is the class of a Lagrangian cobordism. -/
theorem mem_range_inclusion {g f : ℕ} (φ : Cob.of g ⟶ Cob.of f) :
    φ ∈ range (fun ψ : LCob.of g ⟶ LCob.of f => inclusion.map ψ) ↔
      ∃ M : Cobordism g f, CobordismClass.mk M = φ ∧ M.IsLagrangian := by
  constructor
  · rintro ⟨ψ, rfl⟩; exact ψ.2
  · intro h; exact ⟨⟨φ, h⟩, rfl⟩

/-- The cube is a morphism of `LCob` from `0` to `0`. -/
theorem exists_hom_zero : ∃ φ : LCob.of 0 ⟶ LCob.of 0,
    inclusion.map φ = CobordismClass.mk cubeCobordism :=
  ⟨cubeClass, rfl⟩

/-- **The mapping cylinders are automorphisms**: that of the inverse homeomorphism is inverse. -/
theorem isIso_mappingCylinder {g : ℕ} {φ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) :
    IsIso (C := Cob) (X := Cob.of g) (Y := Cob.of g)
      (CobordismClass.mk (Cobordism.mappingCylinder φ hφ)) := by
  refine ⟨CobordismClass.mk (Cobordism.mappingCylinder φ.symm hφ.symm), ?_, ?_⟩
  · refine (CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder hφ hφ.symm)).trans ?_
    simp only [Homeomorph.self_trans_symm]
    exact Quot.sound Cobordism.equivalent_mappingCylinder_refl
  · refine (CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder hφ.symm hφ)).trans ?_
    simp only [Homeomorph.symm_trans_self]
    exact Quot.sound Cobordism.equivalent_mappingCylinder_refl

/-- **`LCob` is not all of `Cob`**: some mapping cylinder of each positive genus is not in it. -/
theorem inclusion_not_full {g : ℕ} (i : Fin g) :
    ∃ φ : Cob.of g ⟶ Cob.of g, φ ∉ range (fun ψ : LCob.of g ⟶ LCob.of g => inclusion.map ψ) := by
  obtain ⟨ψ, hψ, hn⟩ := exists_not_map_surfaceLagrangian_le i
  refine ⟨CobordismClass.mk (Cobordism.mappingCylinder ψ hψ), fun h => ?_⟩
  obtain ⟨M, e, hM⟩ := (mem_range_inclusion _).1 h
  exact hn ((Cobordism.isLagrangian_mappingCylinder_iff hψ).1
    (hM.of_equivalent (Cobordism.equivalent_of_mk_eq e)))

/-- **The category is not discrete**: every object of positive genus has an endomorphism other
than the identity, the product with its top parametrised by the twist of a handle. -/
theorem exists_ne_id {g : ℕ} (i : Fin g) : ∃ φ : Cob.of g ⟶ Cob.of g, φ ≠ 𝟙 (Cob.of g) := by
  obtain ⟨N, hN⟩ := exists_not_equivalent_identity i
  exact ⟨CobordismClass.mk N, fun h => hN (Cobordism.equivalent_of_mk_eq h)⟩

/-- **`LCob` is not discrete**: surgery along a Y-graph in the cube gives an endomorphism of the
object without handles other than the identity. -/
theorem lcob_exists_ne_id : ∃ φ : LCob.of 0 ⟶ LCob.of 0, φ ≠ 𝟙 (LCob.of 0) := by
  obtain ⟨N, -, hL, hN⟩ := exists_isYGraphSurgery_not_equivalent_cube
  exact ⟨LagrangianClass.mk N hL, fun h => hN ((Cobordism.equivalent_of_mk_eq
    (congrArg Subtype.val h)).trans identity_zero_equivalent_cube).symm⟩

/-- In `LCob` too `a ≫ b` is represented by `M` stacked on `N`, the identity by the product. -/
theorem comp_id_lcob {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hM : M.IsLagrangian) (hN : N.IsLagrangian) (hP : Cobordism.IsComposite M N P) :
    inclusion.map (CategoryStruct.comp (X := LCob.of g) (Y := LCob.of h) (Z := LCob.of f)
        (LagrangianClass.mk M hM) (LagrangianClass.mk N hN)) = CobordismClass.mk P ∧
      inclusion.map (𝟙 (LCob.of g)) = CobordismClass.mk (Cobordism.identity g) :=
  ⟨CobordismClass.comp_mk hP, rfl⟩

/-- **Mapping cylinders compose in the order of arrows**: that of `φ` followed by that of `ψ` is
that of `φ` followed by `ψ`. -/
theorem comp_cylinders {g : ℕ} {φ ψ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) (hψ : FixesRim ψ) :
    CategoryStruct.comp (X := Cob.of g) (Y := Cob.of g) (Z := Cob.of g)
        (CobordismClass.mk (Cobordism.mappingCylinder φ hφ))
        (CobordismClass.mk (Cobordism.mappingCylinder ψ hψ)) =
      CobordismClass.mk (Cobordism.mappingCylinder (φ.trans ψ) (hφ.trans hψ)) :=
  CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder hφ hψ)

/-- **`Cob` is not commutative**: in genus one two mapping cylinders do not commute. -/
theorem cob_not_commutative : ∃ a b : Cob.of 1 ⟶ Cob.of 1, a ≫ b ≠ b ≫ a := by
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := exists_cylinders_not_commute
  exact ⟨CobordismClass.mk (Cobordism.mappingCylinder φ hφ),
    CobordismClass.mk (Cobordism.mappingCylinder ψ hψ), fun e => h (Cobordism.equivalent_of_mk_eq
      ((comp_cylinders hφ hψ).symm.trans (e.trans (comp_cylinders hψ hφ))))⟩

/-- **`LCob` has morphisms between different genera**: from `1` to `0` and back. -/
theorem lcob_hom_genera :
    Nonempty (LCob.of 1 ⟶ LCob.of 0) ∧ Nonempty (LCob.of 0 ⟶ LCob.of 1) := by
  obtain ⟨M, hM, -⟩ := exists_lagrangian_cap
  obtain ⟨N, hN, -⟩ := exists_lagrangian_cup
  exact ⟨⟨LagrangianClass.mk M hM⟩, ⟨LagrangianClass.mk N hN⟩⟩

/-- **In `LCob` arrows compose with the first on top**: for endomorphisms `a ≫ b` is the class of
`M` stacked on `N`. -/
theorem lcob_stacking {g : ℕ} {M N P : Cobordism g g} (hM : M.IsLagrangian) (hN : N.IsLagrangian)
    (hP : Cobordism.IsComposite M N P) :
    CategoryStruct.comp (X := LCob.of g) (Y := LCob.of g) (Z := LCob.of g)
        (LagrangianClass.mk M hM) (LagrangianClass.mk N hN) =
      LagrangianClass.mk P (hM.of_isComposite hP hN) :=
  Subtype.ext (CobordismClass.comp_mk hP)

/-- **`LCob` is not commutative**: in genus one the composites in the two orders may differ. -/
theorem lcob_not_commutative : ∃ a b : LCob.of 1 ⟶ LCob.of 1, a ≫ b ≠ b ≫ a := by
  obtain ⟨M, N, P, Q, hM, hN, hP, hQ, hne⟩ := exists_lagrangian_not_commute
  exact ⟨LagrangianClass.mk M hM, LagrangianClass.mk N hN, fun e =>
    hne (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val
      ((lcob_stacking hM hN hP).symm.trans (e.trans (lcob_stacking hN hM hQ)))))⟩

/-- **The cylinders in `LCob`**: that of a homeomorphism is a morphism of `LCob` exactly when the
homeomorphism keeps the Lagrangian, and for each positive genus the twist of a handle gives one
other than the identity, whose square is another again. -/
theorem lcob_cylinders :
    (∀ {g : ℕ} {φ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ),
      (∃ a : LCob.of g ⟶ LCob.of g,
          inclusion.map a = CobordismClass.mk (Cobordism.mappingCylinder φ hφ)) ↔
        (surfaceLagrangian g).map
            (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
          surfaceLagrangian g) ∧
      ∀ {g : ℕ} (_ : Fin g), ∃ a : LCob.of g ⟶ LCob.of g,
        a ≠ 𝟙 (LCob.of g) ∧ a ≫ a ≠ a := by
  refine ⟨fun hφ => ⟨fun ⟨⟨c, M, e, hM⟩, hc⟩ => (Cobordism.isLagrangian_mappingCylinder_iff hφ).1
      (hM.of_equivalent (Cobordism.equivalent_of_mk_eq (e.trans hc))), fun h =>
    ⟨LagrangianClass.mk _ ((Cobordism.isLagrangian_mappingCylinder_iff hφ).2 h), rfl⟩⟩, fun i => ?_⟩
  have hne : CobordismClass.mk (Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i)) ≠
      CobordismClass.mk (Cobordism.identity _) := fun e => firstHomologyMap_handleTwist_ne i
    ((Cobordism.equivalent_of_mk_eq
      (e.trans (Quot.sound Cobordism.equivalent_mappingCylinder_refl).symm)).firstHomologyMap_eq)
  refine ⟨LagrangianClass.mk _ ((Cobordism.isLagrangian_mappingCylinder_iff
    (fixesRim_handleTwist i)).2 (map_surfaceLagrangian_handleTwist i)),
    fun e => hne (congrArg Subtype.val e), fun e => hne ?_⟩
  have e0 : CobordismClass.comp
      (CobordismClass.mk (Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i)))
      (CobordismClass.mk (Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i))) =
      CobordismClass.mk (Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i)) :=
    congrArg Subtype.val e
  have e' := congrArg (fun c => CobordismClass.comp c (CobordismClass.mk
    (Cobordism.mappingCylinder (handleTwist i).symm (fixesRim_handleTwist i).symm)))
    e0
  have hs : CobordismClass.comp
      (CobordismClass.mk (Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i)))
      (CobordismClass.mk
        (Cobordism.mappingCylinder (handleTwist i).symm (fixesRim_handleTwist i).symm)) =
      CobordismClass.mk (Cobordism.identity _) := by
    refine (CobordismClass.comp_mk
      (Cobordism.isComposite_mappingCylinder _ (fixesRim_handleTwist i).symm)).trans ?_
    simp only [Homeomorph.self_trans_symm]
    exact Quot.sound Cobordism.equivalent_mappingCylinder_refl
  rw [CobordismClass.comp_assoc, hs, CobordismClass.comp_identity] at e'
  exact e'

/-! ### The structure `LCob.category` itself -/

/-- **The morphisms of `LCob.category`** are the classes which meet the two conditions on the
first homology: the bottom Lagrangian and the top surface fill it, and the top Lagrangian goes
into the bottom one. -/
theorem lcob_category_hom_iff {g f : ℕ} (M : Cobordism g f) :
    (∃ a : LCob.category.Hom (LCobObj.of g) (LCobObj.of f), a.1 = CobordismClass.mk M) ↔
      (surfaceLagrangian f).map (firstHomologyMap M.bottom) ⊔
          LinearMap.range (firstHomologyMap M.top) = ⊤ ∧
        (surfaceLagrangian g).map (firstHomologyMap M.top) ≤
          (surfaceLagrangian f).map (firstHomologyMap M.bottom) :=
  ⟨fun ⟨⟨_, N, hN, hL⟩, e⟩ => hL.of_equivalent (Cobordism.equivalent_of_mk_eq (hN.trans e)),
    fun h => ⟨LagrangianClass.mk M h, rfl⟩⟩

/-- **Neither condition can be left out**: in positive genus there are cobordisms which meet one
of them and are no morphisms of `LCob.category`. -/
theorem lcob_category_conditions_needed {g : ℕ} (i : Fin g) :
    (∃ M : Cobordism g g, LinearMap.range (firstHomologyMap M.top) = ⊤ ∧
        ∀ a : LCob.category.Hom (LCobObj.of g) (LCobObj.of g), a.1 ≠ CobordismClass.mk M) ∧
      ∃ M : Cobordism 0 g, (surfaceLagrangian 0).map (firstHomologyMap M.top) = ⊥ ∧
        ∀ a : LCob.category.Hom (LCobObj.of 0) (LCobObj.of g), a.1 ≠ CobordismClass.mk M := by
  obtain ⟨M, hM, hn⟩ := exists_turned_not_lagrangian i
  obtain ⟨N, hN, hn'⟩ := exists_cup_not_lagrangian i
  exact ⟨⟨M, hM, fun a e => hn ((lcob_category_hom_iff M).1 ⟨a, e⟩)⟩,
    ⟨N, hN, fun a e => hn' ((lcob_category_hom_iff N).1 ⟨a, e⟩)⟩⟩

/-- **The endomorphisms of `0` in `LCob.category` are the homology cubes.** -/
theorem lcob_category_zero (M : Cobordism 0 0) :
    (∃ a : LCob.category.Hom (LCobObj.of 0) (LCobObj.of 0), a.1 = CobordismClass.mk M) ↔
      M.IsHomologyCube := by
  have h0 := subsingleton_firstHomology_surface_zero
  refine (lcob_category_hom_iff M).trans ⟨fun h => ?_, fun h => ?_⟩
  · have := M.compactSpace
    have := M.connectedSpace
    refine hasHomologyOfPoint_of_subsingleton_homology_one M.isTopologicalManifold ?_ ?_
    · show IsPathConnected (TopManifold.manifoldBoundary 3 M.carrier)
      rw [← M.range_param]
      have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface 0 0)
      exact isPathConnected_range M.param.continuous
    · refine subsingleton_of_forall_eq 0 fun y => ?_
      obtain ⟨_, ⟨a, -, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ :=
        Submodule.mem_sup.1 (h.1.ge (Submodule.mem_top (x := y)))
      simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
      rfl
  · have : Subsingleton (firstHomology M.carrier) :=
      BottomTopTangle.subsingleton_of_isHomologyCube h one_ne_zero
    exact ⟨eq_top_iff.2 fun y _ => Subsingleton.elim 0 y ▸ Submodule.zero_mem _,
      fun y _ => Subsingleton.elim 0 y ▸ Submodule.zero_mem _⟩

/-- **The mapping cylinders in `LCob.category`** are those of the homeomorphisms which send the
Lagrangian of the surface into itself. -/
theorem lcob_category_cylinder_iff {g : ℕ} {φ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) :
    (∃ a : LCob.category.Hom (LCobObj.of g) (LCobObj.of g),
        a.1 = CobordismClass.mk (Cobordism.mappingCylinder φ hφ)) ↔
      (surfaceLagrangian g).map (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
        surfaceLagrangian g :=
  (lcob_category_hom_iff _).trans (Cobordism.isLagrangian_mappingCylinder_iff hφ)

/-- **The Torelli group maps into `LCob.category`**: a homeomorphism acting trivially on first
homology gives a morphism, a homology cylinder; composed homeomorphisms give composed morphisms,
the identity gives the identity, and equal morphisms come only from homotopic homeomorphisms. -/
theorem lcob_category_torelli {g : ℕ} {φ ψ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (h : firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id)
    (h' : firstHomologyMap (ψ : C(standardSurface g, standardSurface g)) = LinearMap.id) :
    (Cobordism.mappingCylinder φ hφ).IsHomologyCylinder ∧
      ∃ a b : LCob.category.Hom (LCobObj.of g) (LCobObj.of g),
        a.1 = CobordismClass.mk (Cobordism.mappingCylinder φ hφ) ∧
        b.1 = CobordismClass.mk (Cobordism.mappingCylinder ψ hψ) ∧
        (LCob.category.comp a b).1 =
          CobordismClass.mk (Cobordism.mappingCylinder (φ.trans ψ) (hφ.trans hψ)) ∧
        (LCob.category.id (LCobObj.of g)).1 =
          CobordismClass.mk (Cobordism.mappingCylinder _ FixesRim.refl) ∧
        (a = b → (φ : C(standardSurface g, standardSurface g)).Homotopic ψ) := by
  have key : ∀ {χ : standardSurface g ≃ₜ standardSurface g} (hχ : FixesRim χ),
      firstHomologyMap (χ : C(standardSurface g, standardSurface g)) = LinearMap.id →
      (Cobordism.mappingCylinder χ hχ).IsLagrangian := fun hχ e =>
    (Cobordism.isLagrangian_mappingCylinder_iff hχ).2 (by rw [e, Submodule.map_id])
  refine ⟨Cobordism.isHomologyCylinder_mappingCylinder hφ h, LagrangianClass.mk _ (key hφ h),
    LagrangianClass.mk _ (key hψ h'), rfl, rfl,
    CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder hφ hψ),
    (Quot.sound Cobordism.equivalent_mappingCylinder_refl).symm, fun e => ?_⟩
  obtain ⟨H, e₀, e₁, -⟩ :=
    (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val e)).exists_homotopy
  exact ⟨{ toContinuousMap := H, map_zero_left := e₀, map_one_left := e₁ }⟩

/-- **Composition in `LCob.category`** stacks the first morphism on top, and the identities are
the products. -/
theorem lcob_category_comp {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f}
    {P : Cobordism g f} (hM : M.IsLagrangian) (hN : N.IsLagrangian)
    (hP : Cobordism.IsComposite M N P) :
    LCob.category.comp (X := LCobObj.of g) (Y := LCobObj.of h) (Z := LCobObj.of f)
        (LagrangianClass.mk M hM) (LagrangianClass.mk N hN) =
        LagrangianClass.mk P (hM.of_isComposite hP hN) ∧
      (LCob.category.id (LCobObj.of g)).1 = CobordismClass.mk (Cobordism.identity g) :=
  ⟨Subtype.ext (CobordismClass.comp_mk hP), rfl⟩

/-- **The condition (1') of the source**: a morphism of `LCob.category` from `g` to `f` has first
homology `A_f ⊕ B_g`, the first summand through the bottom and the second through the top. -/
theorem lcob_category_homology {g f : ℕ} (M : Cobordism g f)
    (hM : ∃ a : LCob.category.Hom (LCobObj.of g) (LCobObj.of f), a.1 = CobordismClass.mk M) :
    Function.Bijective fun p : surfaceLagrangian f × surfaceComplement g =>
      firstHomologyMap M.bottom p.1 + firstHomologyMap M.top p.2 := by
  have hL : M.IsLagrangian := (lcob_category_hom_iff M).1 hM
  -- the classes of `B_g` are told apart by their windings along the handles
  have hB : ∀ b ∈ surfaceComplement g, (∀ k, Windings.winding (Windings.alongMap k) b = 0) →
      b = 0 := fun b hb h => by
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hb
    refine Finset.sum_eq_zero fun i _ => ?_
    have := h i
    simp [Windings.along_parallelClass, Finset.sum_ite_eq] at this
    rw [this]
    exact Module.zero_smul (parallelClass i)
  have hsplit : ∀ x, ∃ a ∈ surfaceLagrangian g, ∃ b ∈ surfaceComplement g, a + b = x := by
    intro x
    refine ⟨∑ i, Windings.winding (HandleTwist.angleMap i) x • meridianClass i,
      Submodule.sum_mem _ fun i _ => zsmul_mem
        (firstHomologyMap_handlebodyInclusion_meridianClass i) _,
      -∑ i, Windings.winding (Windings.alongMap i) x • parallelClass i,
      neg_mem (Submodule.sum_mem _ fun i _ =>
        zsmul_mem (Submodule.subset_span (mem_range_self i)) _),
      (sub_eq_add_neg _ _).symm.trans (eq_winding_combination x).symm⟩
  constructor
  · suffices key : ∀ (a : surfaceLagrangian f) (b : surfaceComplement g),
        firstHomologyMap M.bottom a + firstHomologyMap M.top b = 0 → a = 0 ∧ b = 0 by
      intro p q e
      have := key (p.1 - q.1) (p.2 - q.2) (by
        simp only [AddSubgroupClass.coe_sub, map_sub]
        rw [sub_add_sub_comm]
        exact sub_eq_zero.2 e)
      exact Prod.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)
    intro a b e
    obtain ⟨a', ha', ea'⟩ := hL.2 (Submodule.mem_map_of_mem
      (add_sum_betaLoop_mem (b : firstHomology (standardSurface g))))
    have hsum : ∀ x ∈ surfaceLagrangian f, firstHomologyMap M.bottom x =
        ∑ j, Windings.winding (HandleTwist.angleMap j) x • M.meridianClass (.inr j) := fun x hx => by
      conv_lhs => rw [eq_sum_alphaLoop_of_mem hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_zsmul ..
    rw [map_add, map_sum, hsum a' ha'] at ea'
    have hzero : ∑ k : ArcIndex g f, Sum.elim
        (fun i => -Windings.winding (Windings.alongMap i) (b : firstHomology (standardSurface g)))
        (fun j => Windings.winding (HandleTwist.angleMap j) a' +
          Windings.winding (HandleTwist.angleMap j) (a : firstHomology (standardSurface f))) k •
          M.meridianClass k = 0 := by
      have e' : firstHomologyMap M.bottom a + firstHomologyMap M.top b = 0 := e
      rw [hsum a a.2] at e'
      have h1 : ∑ i : Fin g, Windings.winding (Windings.alongMap i)
            (b : firstHomology (standardSurface g)) • M.meridianClass (.inl i) =
          (∑ j, Windings.winding (HandleTwist.angleMap j) a' • M.meridianClass (.inr j)) -
            firstHomologyMap M.top b := by
        rw [eq_sub_iff_add_eq', ea']
        congr 1
        exact Finset.sum_congr rfl fun i _ => (map_zsmul ..).symm
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_zsmul, neg_zsmul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, h1]
      rw [← e']
      abel
    obtain ⟨T, hT, hTM⟩ := hL.exists_presents_isHomologyCube
    have hn := hTM.meridianClass_independent hT _ hzero
    have hb0 : (b : firstHomology (standardSurface g)) = 0 :=
      hB _ b.2 fun k => neg_eq_zero.1 (hn (.inl k))
    rw [hb0, map_zero, add_zero, hsum a a.2] at e
    have ha := hTM.meridianClass_independent hT (Sum.elim 0 fun j =>
      Windings.winding (HandleTwist.angleMap j) (a : firstHomology (standardSurface f)))
      (by simpa [Fintype.sum_sum_type] using e)
    exact ⟨Subtype.ext (eq_sum_alphaLoop_of_mem a.2 |>.trans
      (Finset.sum_eq_zero fun j _ => (congrArg (· • loopClassInt (alphaLoop j))
        (ha (.inr j) : Windings.winding (HandleTwist.angleMap j) _ = 0)).trans (zero_zsmul _))),
      Subtype.ext hb0⟩
  · intro y
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.1 (hL.1.ge (Submodule.mem_top (x := y)))
    obtain ⟨a₁, ha₁, b, hb, rfl⟩ := hsplit x
    obtain ⟨a₂, ha₂, e₂⟩ := hL.2 (Submodule.mem_map_of_mem ha₁)
    refine ⟨(⟨a + a₂, add_mem ha ha₂⟩, ⟨b, hb⟩), ?_⟩
    simp only [map_add, e₂]
    abel

end FiniteTypeFoundations.CategorySanity

end
