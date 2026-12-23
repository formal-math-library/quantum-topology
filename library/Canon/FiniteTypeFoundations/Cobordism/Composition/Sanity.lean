/-
Tests for the composition of classes of cobordisms.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Composite
import Canon.Lemmas.FiniteTypeFoundations.Examples.HandlebodyStack
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.NoncommutingCylinders
import Canon.Lemmas.FiniteTypeFoundations.Examples.NoncommutingLagrangian
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FurtherTheory.MirrorCobordism

/-!
# Tests for the composition of cobordisms

Composition is associative with the products as units, commutes with the tensor product and with
mirror images, and mapping cylinders, whose classes depend only on the isotopy class, compose as
their homeomorphisms do.  Those of homeomorphisms which carry the Lagrangian into itself are
Lagrangian.  Composites of Lagrangian classes satisfy condition (1′), and the classes which fix
the handlebodies form a subcategory.  A Lagrangian class from `F_0` to `F_0` is a homology cube.
-/

noncomputable section

namespace FiniteTypeFoundations.CompositionSanity

open Cobordism Set FurtherTheory.MirrorCobordism
open scoped unitInterval

variable {g h l f : ℕ}

/-- Composition is associative. -/
theorem comp_assoc (a : CobordismClass g h) (b : CobordismClass h l) (c : CobordismClass l f) :
    CobordismClass.comp (CobordismClass.comp a b) c =
      CobordismClass.comp a (CobordismClass.comp b c) :=
  CobordismClass.comp_assoc a b c

/-- The product `F_g × [-1, 1]` is a unit on both sides. -/
theorem comp_identity (M : Cobordism g f) :
    CobordismClass.comp (CobordismClass.mk (Cobordism.identity g)) (CobordismClass.mk M) =
        CobordismClass.mk M ∧
      CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk (Cobordism.identity f)) =
        CobordismClass.mk M :=
  ⟨CobordismClass.identity_comp _, CobordismClass.comp_identity _⟩

variable {φ ψ : standardSurface g ≃ₜ standardSurface g}

/-- **Mapping cylinders compose as homeomorphisms do**: the cylinder of `φ` on that of `ψ` is
the cylinder of `ψ ∘ φ`. -/
theorem comp_mappingCylinder (hφ : FixesRim φ) (hψ : FixesRim ψ) :
    CobordismClass.comp (CobordismClass.mk (mappingCylinder φ hφ))
        (CobordismClass.mk (mappingCylinder ψ hψ)) =
      CobordismClass.mk (mappingCylinder (φ.trans ψ) (hφ.trans hψ)) :=
  CobordismClass.comp_mk (isComposite_mappingCylinder hφ hψ)

/-- The cylinder of the inverse homeomorphism is inverse to the cylinder. -/
theorem comp_mappingCylinder_symm (hφ : FixesRim φ) :
    CobordismClass.comp (CobordismClass.mk (mappingCylinder φ hφ))
        (CobordismClass.mk (mappingCylinder φ.symm hφ.symm)) =
      CobordismClass.mk (Cobordism.identity g) := by
  rw [comp_mappingCylinder]
  have e : φ.trans φ.symm = Homeomorph.refl _ := Homeomorph.ext φ.symm_apply_apply
  simp only [e]
  exact Quot.sound equivalent_mappingCylinder_refl

/-- Cylinders with one class have homeomorphisms of one action in first homology. -/
theorem firstHomologyMap_eq_of_mk_eq {hφ : FixesRim φ} {hψ : FixesRim ψ}
    (h : CobordismClass.mk (mappingCylinder φ hφ) = CobordismClass.mk (mappingCylinder ψ hψ)) :
    firstHomologyMap (φ : C(standardSurface g, standardSurface g)) =
      firstHomologyMap (ψ : C(standardSurface g, standardSurface g)) :=
  (Cobordism.equivalent_of_mk_eq h).firstHomologyMap_eq

/-- The cylinder of the twist of a handle stacked on itself is neither the cylinder nor the
product. -/
theorem comp_twist_ne (i : Fin g) :
    CobordismClass.mk (mappingCylinder (handleTwist i) (fixesRim_handleTwist i)) ≠
        CobordismClass.mk (Cobordism.identity g) ∧
      CobordismClass.comp
          (CobordismClass.mk (mappingCylinder (handleTwist i) (fixesRim_handleTwist i)))
          (CobordismClass.mk (mappingCylinder (handleTwist i) (fixesRim_handleTwist i))) ≠
        CobordismClass.mk (mappingCylinder (handleTwist i) (fixesRim_handleTwist i)) := by
  refine ⟨fun h => firstHomologyMap_handleTwist_ne i ?_, fun h => ?_⟩
  · exact firstHomologyMap_eq_of_mk_eq (φ := handleTwist i)
      (ψ := Homeomorph.refl (standardSurface g)) (hψ := FixesRim.refl)
      (h.trans (Quot.sound equivalent_mappingCylinder_refl).symm)
  · have hs := comp_mappingCylinder_symm (fixesRim_handleTwist i)
    have e := congrArg (fun c => CobordismClass.comp c
      (CobordismClass.mk (mappingCylinder (handleTwist i).symm (fixesRim_handleTwist i).symm))) h
    rw [CobordismClass.comp_assoc, hs, CobordismClass.comp_identity] at e
    exact firstHomologyMap_handleTwist_ne i (firstHomologyMap_eq_of_mk_eq
      (φ := handleTwist i) (ψ := Homeomorph.refl (standardSurface g)) (hψ := FixesRim.refl)
      (e.trans (Quot.sound equivalent_mappingCylinder_refl).symm))

/-- Composition of Lagrangian classes is associative with the products as units. -/
theorem lagrangian_laws (a : LagrangianClass g h) (b : LagrangianClass h l)
    (c : LagrangianClass l f) :
    LagrangianClass.comp (LagrangianClass.comp a b) c =
        LagrangianClass.comp a (LagrangianClass.comp b c) ∧
      LagrangianClass.comp (LagrangianClass.mk _ (isLagrangian_identity g)) a = a ∧
      LagrangianClass.comp a (LagrangianClass.mk _ (isLagrangian_identity h)) = a :=
  ⟨Subtype.ext (CobordismClass.comp_assoc a.1 b.1 c.1),
    Subtype.ext (CobordismClass.identity_comp a.1), Subtype.ext (CobordismClass.comp_identity a.1)⟩

/-- **A mapping cylinder is Lagrangian exactly when the homeomorphism carries the Lagrangian into
itself.** -/
theorem exists_lagrangianClass_iff (hφ : FixesRim φ) :
    (∃ a : LagrangianClass g g, a.1 = CobordismClass.mk (mappingCylinder φ hφ)) ↔
      (surfaceLagrangian g).map (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
        surfaceLagrangian g := by
  refine ⟨fun ⟨⟨c, M, e, hM⟩, hc⟩ => (isLagrangian_mappingCylinder_iff hφ).1 ?_, fun h =>
    ⟨LagrangianClass.mk _ ((isLagrangian_mappingCylinder_iff hφ).2 h), rfl⟩⟩
  exact hM.of_equivalent (Cobordism.equivalent_of_mk_eq (e.trans hc))

/-- The cylinders of two homeomorphisms which keep the Lagrangian compose in Lagrangian classes to
that of the composed homeomorphism. -/
theorem lagrangian_comp_mappingCylinder (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (hφA : (mappingCylinder φ hφ).IsLagrangian) (hψA : (mappingCylinder ψ hψ).IsLagrangian) :
    ∃ h : (mappingCylinder (φ.trans ψ) (hφ.trans hψ)).IsLagrangian,
      LagrangianClass.comp (LagrangianClass.mk _ hφA) (LagrangianClass.mk _ hψA) =
        LagrangianClass.mk _ h :=
  ⟨hφA.of_isComposite (isComposite_mappingCylinder hφ hψ) hψA,
    Subtype.ext (comp_mappingCylinder hφ hψ)⟩

/-- For positive genus the twist of a handle gives a Lagrangian class other than the unit, whose
square is another again, and some mapping cylinder is not Lagrangian. -/
theorem lagrangian_examples (i : Fin g) :
    (∃ a : LagrangianClass g g, a ≠ LagrangianClass.mk _ (isLagrangian_identity g) ∧
      LagrangianClass.comp a a ≠ a) ∧
      ∃ c : CobordismClass g g, ∀ a : LagrangianClass g g, a.1 ≠ c := by
  obtain ⟨h1, h2⟩ := comp_twist_ne i
  obtain ⟨φ, hφ, hn⟩ := exists_not_map_surfaceLagrangian_le i
  exact ⟨⟨LagrangianClass.mk _ ((isLagrangian_mappingCylinder_iff (fixesRim_handleTwist i)).2
      (map_surfaceLagrangian_handleTwist i)), fun e => h1 (congrArg Subtype.val e),
      fun e => h2 (congrArg Subtype.val e)⟩,
    CobordismClass.mk (mappingCylinder φ hφ), fun a e =>
      hn ((exists_lagrangianClass_iff hφ).1 ⟨a, e⟩)⟩

/-- **Homeomorphisms acting trivially in first homology**: their cylinders are homology cylinders,
these are Lagrangian and their composites are homology cylinders again. -/
theorem torelli_cylinders (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (hφ₁ : firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id)
    (hψ₁ : firstHomologyMap (ψ : C(standardSurface g, standardSurface g)) = LinearMap.id) :
    (mappingCylinder φ hφ).IsLagrangian ∧ (mappingCylinder φ hφ).IsHomologyCylinder ∧
      (mappingCylinder (φ.trans ψ) (hφ.trans hψ)).IsHomologyCylinder := by
  have hM := isHomologyCylinder_mappingCylinder hφ hφ₁
  refine ⟨(isLagrangian_mappingCylinder_iff hφ).2 ?_, hM,
    (isComposite_mappingCylinder hφ hψ).isHomologyCylinder hM
      (isHomologyCylinder_mappingCylinder hψ hψ₁)⟩
  rw [hφ₁, Submodule.map_id]

/-- Every representative of a composite of Lagrangian cobordisms is Lagrangian. -/
theorem isLagrangian_of_comp {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hM : M.IsLagrangian) (hN : N.IsLagrangian)
    (e : CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk N) = CobordismClass.mk P) :
    P.IsLagrangian := by
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite M N
  rw [CobordismClass.comp_mk hQ] at e
  exact (hM.of_isComposite hQ hN).of_equivalent (Cobordism.equivalent_of_mk_eq e)

/-- **The mapping cylinder is injective on mapping classes**: cylinders with one class have
homeomorphisms which are homotopic relative to the rim. -/
theorem homotopic_of_mk_eq {hφ : FixesRim φ} {hψ : FixesRim ψ}
    (h : CobordismClass.mk (mappingCylinder φ hφ) = CobordismClass.mk (mappingCylinder ψ hψ)) :
    ∃ H : C(unitInterval × standardSurface g, standardSurface g),
      (∀ x, H (0, x) = φ x) ∧ (∀ x, H (1, x) = ψ x) ∧
        ∀ t, ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H (t, x) = x :=
  (Cobordism.equivalent_of_mk_eq h).exists_homotopy

/-- **The order matters**: in genus one there are two cylinders which do not commute. -/
theorem exists_comp_ne :
    ∃ a b : CobordismClass 1 1, CobordismClass.comp a b ≠ CobordismClass.comp b a := by
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := exists_cylinders_not_commute
  refine ⟨CobordismClass.mk (mappingCylinder φ hφ), CobordismClass.mk (mappingCylinder ψ hψ), ?_⟩
  rw [comp_mappingCylinder, comp_mappingCylinder]
  exact fun e => h (Cobordism.equivalent_of_mk_eq e)

/-- **Homology cylinders are Lagrangian classes closed under composition**: every homology
cylinder gives a Lagrangian class, and composites of such classes are classes of homology
cylinders. -/
theorem homologyCylinder_comp {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) :
    ∃ (hMA : M.IsLagrangian) (hNA : N.IsLagrangian) (P : Cobordism g g),
      P.IsHomologyCylinder ∧
        (LagrangianClass.comp (LagrangianClass.mk M hMA) (LagrangianClass.mk N hNA)).1 =
          CobordismClass.mk P := by
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M N
  have hL : ∀ {L : Cobordism g g}, L.IsHomologyCylinder → L.IsLagrangian := fun {L} hL =>
    ⟨by rw [LinearMap.range_eq_top.2 hL.1.2]; exact sup_top_eq _, by rw [hL.2.2]⟩
  exact ⟨hL hM, hL hN, P,
    hP.isHomologyCylinder hM hN, CobordismClass.comp_mk hP⟩

/-- **The Torelli group maps into Lagrangian classes**, injectively up to homotopy relative to the
boundary: the cylinders of homeomorphisms acting trivially in first homology compose in Lagrangian
classes as the homeomorphisms do. -/
theorem torelli_inclusion (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (hφ₁ : firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id)
    (hψ₁ : firstHomologyMap (ψ : C(standardSurface g, standardSurface g)) = LinearMap.id) :
    ∃ (ha : (mappingCylinder φ hφ).IsLagrangian) (hb : (mappingCylinder ψ hψ).IsLagrangian)
      (hab : (mappingCylinder (φ.trans ψ) (hφ.trans hψ)).IsLagrangian),
      LagrangianClass.comp (LagrangianClass.mk _ ha) (LagrangianClass.mk _ hb) =
          LagrangianClass.mk _ hab ∧
        (LagrangianClass.mk _ ha = LagrangianClass.mk _ hb →
          ∃ H : C(unitInterval × standardSurface g, standardSurface g),
            (∀ x, H (0, x) = φ x) ∧ (∀ x, H (1, x) = ψ x) ∧
              ∀ t, ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
                H (t, x) = x) := by
  have ha := (torelli_cylinders hφ hψ hφ₁ hψ₁).1
  have hb := (torelli_cylinders hψ hφ hψ₁ hφ₁).1
  obtain ⟨hab, e⟩ := lagrangian_comp_mappingCylinder hφ hψ ha hb
  exact ⟨ha, hb, hab, e, fun h => homotopic_of_mk_eq (congrArg Subtype.val h)⟩

/-- A Lagrangian stacked on a Lagrangian, the first on top, represents the composite class. -/
theorem lagrangian_stack {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hM : M.IsLagrangian) (hN : N.IsLagrangian) (hP : IsComposite M N P) :
    (LagrangianClass.comp (LagrangianClass.mk M hM) (LagrangianClass.mk N hN)).1 =
      CobordismClass.mk P :=
  CobordismClass.comp_mk hP

/-- **The composite consists of copies of the two factors**, the first on top, glued along its
bottom and the top of the second. -/
theorem comp_pieces (M : Cobordism g h) (N : Cobordism h f) :
    ∃ (P : Cobordism g f) (i : C(M.carrier, P.carrier)) (j : C(N.carrier, P.carrier)),
      CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk N) = CobordismClass.mk P ∧
        range i ∪ range j = univ ∧ (∀ x, i (M.bottom x) = j (N.top x)) ∧
        (∀ x, P.top x = i (M.top x)) ∧ ∀ x, P.bottom x = j (N.bottom x) := by
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M N
  have e := CobordismClass.comp_mk hP
  obtain ⟨i, j, -, -, hc, hm, ht, hb, -, -⟩ := hP
  exact ⟨P, i, j, e, hc, fun x => (hm _ _).2 ⟨x, rfl, rfl⟩, ht, hb⟩

/-- **Composition is monoidal**: products of stacks are stacks of products, also for Lagrangian
classes. -/
theorem comp_tensor {g' h' f' : ℕ} (a : CobordismClass g h) (b : CobordismClass g' h')
    (c : CobordismClass h f) (d : CobordismClass h' f') (a₁ : LagrangianClass g h)
    (b₁ : LagrangianClass g' h') (c₁ : LagrangianClass h f) (d₁ : LagrangianClass h' f') :
    CobordismClass.comp (a.tensor b) (c.tensor d) =
        (CobordismClass.comp a c).tensor (CobordismClass.comp b d) ∧
      LagrangianClass.comp (a₁.tensor b₁) (c₁.tensor d₁) =
        (LagrangianClass.comp a₁ c₁).tensor (LagrangianClass.comp b₁ d₁) :=
  ⟨CobordismClass.comp_tensor a b c d, LagrangianClass.comp_tensor a₁ b₁ c₁ d₁⟩

/-- **The mapping cylinder is defined on mapping classes**: isotopic homeomorphisms have one
class, so `comp_mappingCylinder` is a homomorphism of the mapping class group into the monoid of
endomorphisms. -/
theorem mk_eq_of_isotopy (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (H : C(I × standardSurface g, standardSurface g))
    (hH : ∀ t, Function.Bijective fun x => H (t, x))
    (h0 : ∀ x, H (0, x) = φ x) (h1 : ∀ x, H (1, x) = ψ x)
    (hrim : ∀ t, ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
      H (t, x) = x) :
    CobordismClass.mk (mappingCylinder φ hφ) = CobordismClass.mk (mappingCylinder ψ hψ) :=
  Quot.sound (equivalent_mappingCylinder_of_isotopy hφ hψ H hH h0 h1 hrim)

/-- **Condition (1′) for composites**: in every representative of a composite of Lagrangian
classes `A_f` at the bottom and `B_g` at the top give the first homology freely. -/
theorem comp_condition (a : LagrangianClass g h) (b : LagrangianClass h f) {P : Cobordism g f}
    (e : (LagrangianClass.comp a b).1 = CobordismClass.mk P) :
    Function.Bijective fun p : surfaceLagrangian f × surfaceComplement g =>
      firstHomologyMap P.bottom p.1 + firstHomologyMap P.top p.2 := by
  obtain ⟨Q, hQ, hL⟩ := (LagrangianClass.comp a b).2
  exact IsLagrangian.bijective_meridians_parallels
    (hL.of_equivalent (Cobordism.equivalent_of_mk_eq (hQ.trans e)))

/-- **The order matters for Lagrangian classes**: two of genus one do not commute. -/
theorem exists_lagrangian_comp_ne :
    ∃ a b : LagrangianClass 1 1, LagrangianClass.comp a b ≠ LagrangianClass.comp b a := by
  obtain ⟨M, N, P, Q, hM, hN, hP, hQ, hne⟩ := exists_lagrangian_not_commute
  refine ⟨LagrangianClass.mk M hM, LagrangianClass.mk N hN, fun e => hne ?_⟩
  exact Cobordism.equivalent_of_mk_eq ((CobordismClass.comp_mk hP).symm.trans
    ((congrArg Subtype.val e).trans (CobordismClass.comp_mk hQ)))

/-- **Special Lagrangian classes compose**: the classes which, stacked on the handlebody, give
the handlebody are closed under composition and hold the products, and a composite of such
Lagrangian classes is such a Lagrangian class. -/
theorem specialLagrangian_comp {Cg : Cobordism g 0} {Ch : Cobordism h 0} {Cf : Cobordism f 0}
    (hg : Cg.IsCap) (a : LagrangianClass g h) (b : LagrangianClass h f)
    (ha : CobordismClass.comp a.1 (CobordismClass.mk Ch) = CobordismClass.mk Cg)
    (hb : CobordismClass.comp b.1 (CobordismClass.mk Cf) = CobordismClass.mk Ch) :
    CobordismClass.comp (LagrangianClass.comp a b).1 (CobordismClass.mk Cf) =
        CobordismClass.mk Cg ∧
      ∀ C : Cobordism g 0, C.IsCap →
        CobordismClass.comp (CobordismClass.mk (Cobordism.identity g)) (CobordismClass.mk C) =
          CobordismClass.mk Cg := by
  refine ⟨?_, fun C hC => (CobordismClass.identity_comp _).trans (Quot.sound (hC.equivalent hg))⟩
  exact (CobordismClass.comp_assoc a.1 b.1 _).trans (by rw [hb]; exact ha)

/-- The handlebodies of the definition of special Lagrangian classes exist in every genus. -/
theorem exists_handlebody (n : ℕ) : ∃ C : Cobordism n 0, C.IsCap :=
  exists_isCap n

/-- **The special classes are neither all nor only products**: the handlebody itself is one, from
`g` to `0`, and for positive genus a mapping cylinder which moves the Lagrangian is none. -/
theorem specialLagrangian_examples {C : Cobordism g 0} {C₀ : Cobordism 0 0} (hC : C.IsCap)
    (hC₀ : C₀.IsCap) :
    CobordismClass.comp (CobordismClass.mk C) (CobordismClass.mk C₀) = CobordismClass.mk C ∧
      ∀ _ : Fin g, ∃ c : CobordismClass g g,
        CobordismClass.comp c (CobordismClass.mk C) ≠ CobordismClass.mk C ∧
          ∀ a : LagrangianClass g g, a.1 ≠ c := by
  refine ⟨?_, fun i => ?_⟩
  · rw [show CobordismClass.mk C₀ = CobordismClass.mk (Cobordism.identity 0) from
      Quot.sound hC₀.equivalent_identity]
    exact CobordismClass.comp_identity _
  · obtain ⟨φ, hφ, hn⟩ := exists_not_map_surfaceLagrangian_le i
    exact ⟨CobordismClass.mk (mappingCylinder φ hφ),
      fun e => hn (hC.map_le_of_comp_mappingCylinder hφ e),
      fun a e => hn ((exists_lagrangianClass_iff hφ).1 ⟨a, e⟩)⟩

/-- **The mirror image of a composite is the composite of the mirror images.** -/
theorem comp_mirror {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (e : CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk N) = CobordismClass.mk P) :
    CobordismClass.comp (CobordismClass.mk (mirror M)) (CobordismClass.mk (mirror N)) =
      CobordismClass.mk (mirror P) := by
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite M N
  rw [CobordismClass.comp_mk (isComposite_mirror hQ)]
  exact Quot.sound (equivalent_mirror
    (Cobordism.equivalent_of_mk_eq ((CobordismClass.comp_mk hQ).symm.trans e)))

/-- **What dies at an outer end of a factor dies in the composite**: the classes of the top
surface of the upper factor, and those of the bottom surface of the lower one. -/
theorem ker_le_lagrangian_comp {M N P : Cobordism g g} (hM : M.IsLagrangian)
    (hN : N.IsLagrangian)
    (e : (LagrangianClass.comp (LagrangianClass.mk M hM) (LagrangianClass.mk N hN)).1 =
      CobordismClass.mk P) :
    LinearMap.ker (firstHomologyMap M.top) ≤ LinearMap.ker (firstHomologyMap P.top) ∧
      LinearMap.ker (firstHomologyMap N.bottom) ≤ LinearMap.ker (firstHomologyMap P.bottom) := by
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite M N
  obtain ⟨F, hF, -⟩ :=
    Cobordism.equivalent_of_mk_eq ((CobordismClass.comp_mk hQ).symm.trans e)
  obtain ⟨i, j, -, -, -, -, ht, hb, -, -⟩ := hQ
  constructor
  · intro a ha
    rw [LinearMap.mem_ker, show P.top = ((F : C(Q.carrier, P.carrier)).comp i).comp M.top from
      ContinuousMap.ext fun x => (hF _).symm.trans (congrArg F (ht x)),
      firstHomologyMap_comp_apply, LinearMap.mem_ker.1 ha, map_zero]
  · intro a ha
    rw [LinearMap.mem_ker, show P.bottom = ((F : C(Q.carrier, P.carrier)).comp j).comp N.bottom
      from ContinuousMap.ext fun x => (hF _).symm.trans (congrArg F (hb x)),
      firstHomologyMap_comp_apply, LinearMap.mem_ker.1 ha, map_zero]

/-- **The Lagrangian cobordisms between squares are the homology cubes.** -/
theorem isLagrangian_zero_iff (M : Cobordism 0 0) : M.IsLagrangian ↔ M.IsHomologyCube := by
  have h0 := subsingleton_firstHomology_surface_zero
  have := M.compactSpace
  have := M.connectedSpace
  constructor
  · intro h
    have h1 : Subsingleton (firstHomology M.carrier) := subsingleton_of_forall_eq 0 fun y => by
      obtain ⟨_, ⟨a, -, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ :=
        Submodule.mem_sup.1 (h.1.ge (Submodule.mem_top (x := y)))
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, add_zero]
    refine hasHomologyOfPoint_of_subsingleton_homology_one M.isTopologicalManifold ?_ h1
    show IsPathConnected (TopManifold.manifoldBoundary 3 M.carrier)
    rw [← M.range_param]
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface 0 0)
    exact isPathConnected_range M.param.continuous
  · intro h
    have h1 : Subsingleton (firstHomology M.carrier) :=
      BottomTopTangle.subsingleton_of_isHomologyCube h one_ne_zero
    exact ⟨eq_top_iff.2 fun y _ => Subsingleton.elim 0 y ▸ zero_mem _,
      fun y _ => Subsingleton.elim 0 y ▸ zero_mem _⟩

/-- **Homology cubes form the monoid of endomorphisms of `0`**: their composites are homology
cubes. -/
theorem isHomologyCube_of_comp {M N P : Cobordism 0 0} (hM : M.IsHomologyCube)
    (hN : N.IsHomologyCube)
    (e : CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk N) = CobordismClass.mk P) :
    P.IsHomologyCube :=
  (isLagrangian_zero_iff P).1 (isLagrangian_of_comp ((isLagrangian_zero_iff M).2 hM)
    ((isLagrangian_zero_iff N).2 hN) e)

end FiniteTypeFoundations.CompositionSanity

end
