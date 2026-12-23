/-
Tests for extended morphisms of extended surfaces and their composition.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Bordism.Extended.Sanity
import Canon.Bordism.ExtendedMorphism.Witnesses.BandedPoints
import Canon.Bordism.ExtendedMorphism.Witnesses.MarkedSurface
import Canon.LinearAlgebra.WallTripleIndex.Sanity
import Canon.Lemmas.Checks.ExtendedMorphism
import Canon.Lemmas.Checks.SpherePoleSwap
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.FurtherNotions.TorusFullTurn
import Canon.Surface.MappingClassGroup

/-!
# Tests for the composition of extended morphisms

* Isotopy of oriented diffeomorphisms is an equivalence relation, so two diffeomorphisms have
  the same isotopy class exactly when they are isotopic; isotopic diffeomorphisms induce the
  same map on cohomology.  Isotopy classes compose as the diffeomorphisms of the category of
  closed oriented manifolds do, associatively and with the class of the identity as a unit.
* For diffeomorphisms of a manifold onto itself, isotopy is the smooth isotopy of the mapping
  class group: two of them have the same isotopy class exactly when they have the same class in
  `Surface.Mod`, and composition is the product of the group of diffeomorphisms; the class of a
  composite of extended automorphisms is the product of the mapping classes.
* A class carries a subspace of the first cohomology to the classes whose pull-back lies in it;
  this is functorial, and Lagrangian subspaces are carried to Lagrangian subspaces.
* The intersection form of an extended surface is every intersection form of its surface: the
  choice does not matter.  On the torus it is the form of the two periods.
* The composite of two extended morphisms has the composite class, and its integer is given by
  Wall's triple index for every intersection form of the last surface.  The integers add up when
  one of the two morphisms, or the composite, carries Lagrangian subspace onto Lagrangian
  subspace; the identity with the integer `0` is a unit on both sides.
* On the torus, the identity classes between the lines of the first winding class, of the
  second and of their sum compose with the correction `1`, and in the other order with the
  correction `-1`: the integers do not simply add up.
* Wall's triple index is carried by isotopy classes.  With its cocycle identity, which applies
  because the first cohomology of a closed surface has finite dimension, this makes the
  composition of extended morphisms associative.  The class of the identity with an integer `m`
  composes with every extended morphism, on either side, by adding `m`; every extended morphism
  has an inverse, the inverse class with the opposite integer; so the extended morphisms of an
  extended surface to itself form a group under composition.
* On the torus example the integer of the composite is the weight of every gluing of the
  mapping cylinders of the two identity maps, and the composition of three of these extended
  morphisms is associative with a non-zero correction on both sides.
* The Dehn twist of the torus is not isotopic to the identity, and the correction depends on
  the classes: with the Dehn twist in place of the identity a correction `1` appears.
* On a surface without first cohomology, such as the 2-sphere or the empty surface, there is no
  correction; the extended morphisms of the empty extended surface are the integers.
* Isotopy through marked diffeomorphisms is an equivalence relation, and the marked points do not
  move during such an isotopy.  Without marked points an extended morphism is an isotopy class with
  an integer, and a translation of the torus gives the same one as the identity.  Surfaces with
  different numbers of marked points of some colour have no extended morphism.
* On the sphere marked at its poles a half turn exchanging them is not the identity; without the
  marks it is.  It is marked only if the two colours are equal.
* On the torus marked at the origin the point reflection turns the direction round, so it is not
  marked.  The full turn of a small disc is, but it is not the identity: the isotopies which join
  them turn the direction.
* The morphisms of the marked surfaces of Andersen and Ueno are extended morphisms with marks of one
  colour, up to the sign of the integer, and without marked points their composition is that of
  extended morphisms; the extended mapping classes of a surface with coloured banded points are
  extended morphisms of the surface marked at their ends.
-/

namespace BordismB

open scoped Manifold ContDiff
open AlgebraicTopology ClosedOrientedManifold

section Isotopy

variable {n : ℕ} {M N P Q : ClosedOrientedManifold n}

/-- The composite of two oriented diffeomorphisms is their composite in the category of closed
oriented manifolds and orientation-preserving diffeomorphisms, and its map is the composite of
the two maps. -/
theorem OrientedDiffeo.trans_eq_comp (f : OrientedDiffeo M N) (g : OrientedDiffeo N P) :
    f.trans g = (manCategory n).comp f g ∧ ∀ x, (f.trans g).toFun x = g.toFun (f.toFun x) :=
  ⟨rfl, fun _ => rfl⟩

/-- Every oriented diffeomorphism is isotopic to itself, by the constant family. -/
theorem OrientedDiffeo.Isotopic.refl (f : OrientedDiffeo M N) : f.Isotopic f :=
  ⟨fun _ => f, f.1.contMDiff.comp contMDiff_snd, rfl, rfl⟩

/-- Isotopy is symmetric: run the family backwards. -/
theorem OrientedDiffeo.Isotopic.symm {f g : OrientedDiffeo M N} (h : f.Isotopic g) :
    g.Isotopic f := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  refine ⟨fun t => F (1 - t), ?_, by simp, by simp⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M.carrier => 1 - p.1) :=
    ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
  exact hF.comp (h1.prodMk contMDiff_snd)

/-- Isotopy is transitive: at each time, follow the first family by the inverse of the middle
diffeomorphism and by the second family. -/
theorem OrientedDiffeo.Isotopic.trans {f g k : OrientedDiffeo M N} (h : f.Isotopic g)
    (h' : g.Isotopic k) : f.Isotopic k := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨G, hG, hG0, rfl⟩ := h'
  refine ⟨fun t => (F t).trans
      (OrientedDiffeo.trans ⟨(F 1).1.symm, (F 1).2.diffeomorph_symm⟩ (G t)),
    hG.comp (contMDiff_fst.prodMk ((F 1).1.symm.contMDiff.comp hF)), ?_, ?_⟩
  · refine OrientedDiffeo.ext fun x => ?_
    show (G 0).toFun ((F 1).1.symm ((F 0).toFun x)) = (F 0).toFun x
    rw [hG0]
    exact (F 1).1.apply_symm_apply _
  · refine OrientedDiffeo.ext fun x => ?_
    show (G 1).toFun ((F 1).1.symm ((F 1).1 x)) = (G 1).toFun x
    rw [(F 1).1.symm_apply_apply]

/-- **Isotopy is an equivalence relation** on the oriented diffeomorphisms from `M` to `N`. -/
theorem OrientedDiffeo.isotopic_equivalence :
    Equivalence (OrientedDiffeo.Isotopic (M := M) (N := N)) :=
  ⟨OrientedDiffeo.Isotopic.refl, OrientedDiffeo.Isotopic.symm, OrientedDiffeo.Isotopic.trans⟩

/-- **Two oriented diffeomorphisms have the same isotopy class exactly when they are
isotopic.** -/
theorem IsotopyClass.mk_eq_mk_iff {f g : OrientedDiffeo M N} :
    IsotopyClass.mk f = IsotopyClass.mk g ↔ f.Isotopic g :=
  Quot.eq.trans OrientedDiffeo.isotopic_equivalence.eqvGen_iff

/-- Every isotopy class is the class of an oriented diffeomorphism. -/
theorem IsotopyClass.exists_mk_eq (c : IsotopyClass M N) :
    ∃ f : OrientedDiffeo M N, IsotopyClass.mk f = c :=
  Quot.exists_rep c

/-- **Isotopic diffeomorphisms induce the same map on cohomology**, in every degree. -/
theorem OrientedDiffeo.Isotopic.map_eq {f g : OrientedDiffeo M N} (h : f.Isotopic g) (k : ℕ) :
    singularCohomologyB.map ℝ ℝ k (⟨f.toFun, f.1.continuous⟩ : C(M.carrier, N.carrier)) =
      singularCohomologyB.map ℝ ℝ k ⟨g.toFun, g.1.continuous⟩ :=
  singularCohomologyB.map_eq_of_homotopic ℝ ℝ k h.homotopic

/-- The composite of the classes of two oriented diffeomorphisms is the class of their
composite, the first followed by the second. -/
theorem IsotopyClass.comp_mk (g : OrientedDiffeo N P) (f : OrientedDiffeo M N) :
    (IsotopyClass.mk g).comp (IsotopyClass.mk f) = IsotopyClass.mk (f.trans g) :=
  rfl

/-- The composition of isotopy classes is associative. -/
theorem IsotopyClass.comp_assoc (e : IsotopyClass P Q) (d : IsotopyClass N P)
    (c : IsotopyClass M N) : (e.comp d).comp c = e.comp (d.comp c) := by
  induction e using Quot.ind with | mk h => ?_
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  exact congrArg IsotopyClass.mk (OrientedDiffeo.ext fun _ => rfl)

/-- The class of the identity of a closed oriented manifold. -/
noncomputable def IsotopyClass.one (M : ClosedOrientedManifold n) : IsotopyClass M M :=
  IsotopyClass.mk ((manCategory n).id M)

/-- The class of the identity is a unit for the composition of isotopy classes, on both
sides. -/
theorem IsotopyClass.one_comp_and_comp_one (c : IsotopyClass M N) :
    (IsotopyClass.one N).comp c = c ∧ c.comp (IsotopyClass.one M) = c := by
  induction c using Quot.ind with | mk f => ?_
  exact ⟨congrArg IsotopyClass.mk (OrientedDiffeo.ext fun _ => rfl),
    congrArg IsotopyClass.mk (OrientedDiffeo.ext fun _ => rfl)⟩

/-- The class of a diffeomorphism `f` carries a subspace `L` of the first cohomology of `M` to
the classes of `N` whose pull-back along `f` lies in `L`. -/
theorem IsotopyClass.push_mk (f : OrientedDiffeo M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (IsotopyClass.mk f).push L =
      L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f.toFun, f.1.continuous⟩) :=
  rfl

/-- A class of `N` lies in the subspace carried by the class of `f` exactly when its pull-back
along `f` lies in the given subspace. -/
theorem IsotopyClass.mem_push_mk_iff (f : OrientedDiffeo M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (a : singularCohomologyB ℝ N.carrier ℝ 1) :
    a ∈ (IsotopyClass.mk f).push L ↔
      singularCohomologyB.map ℝ ℝ 1 ⟨f.toFun, f.1.continuous⟩ a ∈ L :=
  Iff.rfl

/-- **Carrying subspaces is functorial**: a composite class carries a subspace as the two
classes do one after the other. -/
theorem IsotopyClass.push_comp (d : IsotopyClass N P) (c : IsotopyClass M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (d.comp c).push L = d.push (c.push L) := by
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  show L.comap (singularCohomologyB.map ℝ ℝ 1
      ((⟨g.toFun, g.1.continuous⟩ : C(N.carrier, P.carrier)).comp ⟨f.toFun, f.1.continuous⟩)) = _
  rw [singularCohomologyB.map_comp, Submodule.comap_comp]
  rfl

/-- The class of the identity carries every subspace to itself. -/
theorem IsotopyClass.one_push (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (IsotopyClass.one M).push L = L := by
  show L.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id M.carrier)) = L
  rw [singularCohomologyB.map_id, Submodule.comap_id]

/-- A class which is the class of the identity carries every subspace to itself. -/
theorem IsotopyClass.push_of_eq_one {c : IsotopyClass M M} (h : c = IsotopyClass.one M)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) : c.push L = L :=
  h ▸ IsotopyClass.one_push L

end Isotopy

section MappingClassGroup

variable {n : ℕ} {M : ClosedOrientedManifold n}

/-- The homeomorphism of an oriented diffeomorphism of a closed oriented manifold `M` onto itself
belongs to the group `Diff⁺(M)` of `Surface.diffeoGroup`, with no marked points. -/
theorem OrientedDiffeo.toHomeomorph_mem_diffeoGroup (f : OrientedDiffeo M M) :
    f.1.toHomeomorph ∈ Surface.diffeoGroup M.orientation ∅ := by
  refine ⟨⟨⟨f.1.contMDiff, f.1.symm.contMDiff, f.2⟩, fun x hx => ?_⟩, Set.image_empty _⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (Set.notMem_empty x)

/-- **Isotopy of oriented diffeomorphisms is the smooth isotopy of the mapping class group.**
Two oriented diffeomorphisms of a closed oriented manifold `M` onto itself are isotopic exactly
when their homeomorphisms are smoothly isotopic through the group `Diff⁺(M)` of
`Surface.diffeoGroup`, with no marked points. -/
theorem OrientedDiffeo.isotopic_iff_smoothIsotopicThrough (f g : OrientedDiffeo M M) :
    f.Isotopic g ↔ Surface.SmoothIsotopicThrough (𝓡 n) (Surface.diffeoGroup M.orientation ∅)
      f.1.toHomeomorph g.1.toHomeomorph := by
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    exact ⟨fun t => (F t).1.toHomeomorph,
      fun t => OrientedDiffeo.toHomeomorph_mem_diffeoGroup (F t), hF, rfl, rfl⟩
  · rintro ⟨F, hF, hs, h0, h1⟩
    refine ⟨fun t => ⟨⟨(F t).toEquiv, Surface.contMDiff_of_mem_diffeoGroup (hF t),
      Surface.contMDiff_symm_of_mem_diffeoGroup (hF t)⟩, (hF t).1.1.2.2⟩, hs, ?_, ?_⟩
    · exact OrientedDiffeo.ext fun x => congrArg (fun φ : M.carrier ≃ₜ M.carrier => φ x) h0
    · exact OrientedDiffeo.ext fun x => congrArg (fun φ : M.carrier ≃ₜ M.carrier => φ x) h1

/-- **Isotopy classes and mapping classes.**  Two oriented diffeomorphisms `f` and `g` of a
closed oriented manifold `M` onto itself have the same isotopy class exactly when their classes
`a` and `b` in the mapping class group `Mod(M)` of `Surface.Mod` are equal, and the
homeomorphism of `f` followed by `g` is the product of those of `g` and `f` in the group of
homeomorphisms of `M`. -/
theorem IsotopyClass.mk_eq_mk_iff_mod (f g : OrientedDiffeo M M)
    (a b : Surface.Mod M.orientation ∅)
    (ha : a = QuotientGroup.mk
      ⟨f.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup f⟩)
    (hb : b = QuotientGroup.mk
      ⟨g.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup g⟩) :
    (IsotopyClass.mk f = IsotopyClass.mk g ↔ a = b) ∧
      (f.trans g).1.toHomeomorph = g.1.toHomeomorph * f.1.toHomeomorph := by
  subst ha hb
  exact ⟨IsotopyClass.mk_eq_mk_iff.trans
    ((OrientedDiffeo.isotopic_iff_smoothIsotopicThrough f g).trans
      (Surface.Mod.mk_eq_mk_iff (o := M.orientation) (P := ∅)
        (f := ⟨f.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup f⟩)
        (g := ⟨g.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup g⟩)).symm),
    Homeomorph.ext fun _ => rfl⟩

end MappingClassGroup

section Surface

variable {Y Y' : ExtendedSurface}

/-- **The choice of the intersection form does not matter**: the intersection form of an
extended surface is every intersection form of its surface. -/
theorem ExtendedSurface.intersectionForm_eq
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hβ : Y.surface.IsCupPairing (p := 1) (q := 1) ℝ β) : Y.intersectionForm = β :=
  Y.isIntersectionForm_intersectionForm.eq hβ

/-- The intersection form of an extended surface is alternating, and the subspace of the
extended surface is a Lagrangian subspace for it. -/
theorem ExtendedSurface.intersectionForm_isAlt_and_isLagrangian (Y : ExtendedSurface) :
    Y.intersectionForm.IsAlt ∧ Y.intersectionForm.IsLagrangianB Y.lagrangian :=
  ⟨Y.isIntersectionForm_intersectionForm.isAlt,
    (Y.isLagrangian_of_isIntersectionForm Y.isIntersectionForm_intersectionForm).1⟩

/-- **An isotopy class carries Lagrangian subspaces to Lagrangian subspaces**: the subspace onto
which a class of orientation-preserving diffeomorphisms carries the Lagrangian subspace of an
extended surface is a Lagrangian subspace of the target surface. -/
theorem ExtendedSurface.isLagrangian_push (Y : ExtendedSurface) {S : ClosedOrientedManifold 2}
    (c : IsotopyClass Y.surface S) : S.IsLagrangianB (c.push Y.lagrangian) := by
  induction c using Quot.ind with | mk f => ?_
  exact Y.isLagrangian.comap_map f.1 f.2

/-- **Wall's triple index of an extended surface is that of every intersection form of its
surface.** -/
theorem ExtendedSurface.wallIndex_eq
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hβ : Y.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    {A B C : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, β a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, β a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, β a b = 0)
    (hA' : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hB' : ∀ a ∈ B, ∀ b ∈ B, Y.intersectionForm a b = 0)
    (hC' : ∀ a ∈ C, ∀ b ∈ C, Y.intersectionForm a b = 0) :
    Y.wallIndex A B C hA' hB' hC' = β.wallTripleIndex hA hB hC := by
  obtain rfl := Y.intersectionForm_eq hβ
  rfl

end Surface

end BordismB

namespace FurtherNotions.MarkedExtendedSurface

open scoped Manifold ContDiff
open AlgebraicTopology BordismB BordismB.ClosedOrientedManifold

section MarkedClasses

variable {Y₁ Y₂ Y₃ : MarkedExtendedSurface}

/-- **Isotopy through marked diffeomorphisms is an equivalence relation.** -/
theorem MarkedDiffeo.isotopic_equivalence :
    Equivalence (MarkedDiffeo.Isotopic (Y₁ := Y₁) (Y₂ := Y₂)) where
  refl f := ⟨fun _ => f, f.1.contMDiff.comp contMDiff_snd, rfl, rfl⟩
  symm := by
    rintro _ _ ⟨F, hF, rfl, rfl⟩
    refine ⟨fun t => F (1 - t), ?_, by simp, by simp⟩
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Y₁.surface.carrier => 1 - p.1) :=
      ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
    exact hF.comp (h1.prodMk contMDiff_snd)
  trans := by
    rintro _ _ _ ⟨F, hF, rfl, rfl⟩ ⟨G, hG, hG0, rfl⟩
    refine ⟨fun t => (F t).trans ((F 1).symm.trans (G t)),
      hG.comp (contMDiff_fst.prodMk ((F 1).1.symm.contMDiff.comp hF)), ?_, ?_⟩
    · refine MarkedDiffeo.ext fun x => ?_
      show (G 0).1 ((F 1).1.symm ((F 0).1 x)) = (F 0).1 x
      rw [hG0]
      exact (F 1).1.apply_symm_apply _
    · refine MarkedDiffeo.ext fun x => ?_
      show (G 1).1 ((F 1).1.symm ((F 1).1 x)) = (G 1).1 x
      rw [(F 1).1.symm_apply_apply]

/-- **Two marked diffeomorphisms have the same class exactly when an isotopy through marked
diffeomorphisms joins them.** -/
theorem MarkedClass.mk_eq_mk_iff {f g : MarkedDiffeo Y₁ Y₂} :
    MarkedClass.mk f = MarkedClass.mk g ↔ f.Isotopic g :=
  Quot.eq.trans MarkedDiffeo.isotopic_equivalence.eqvGen_iff

/-- **The marked points do not move during an isotopy**: two diffeomorphisms of one class agree on
the marked points. -/
theorem MarkedClass.apply_eq_of_mk_eq {f g : MarkedDiffeo Y₁ Y₂}
    (h : MarkedClass.mk f = MarkedClass.mk g) (p : Y₁.points) : f.1 p = g.1 p := by
  obtain ⟨F, hF, rfl, rfl⟩ := MarkedClass.mk_eq_mk_iff.1 h
  have hc : Continuous fun t : ℝ => (F t).1 p :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  exact isPreconnected_univ.constant_of_mapsTo Y₂.points.finite_toSet.isDiscrete hc.continuousOn
    (fun t _ => ((isMarkedDiffeo_iff.1 (F t).2).2.2 p).1) (Set.mem_univ 0) (Set.mem_univ 1)

/-- A composite class carries a subspace by way of the one onto which the first class carries it. -/
theorem MarkedClass.comp_push_of_eq {d : MarkedClass Y₂ Y₃} {c : MarkedClass Y₁ Y₂}
    {L : Submodule ℝ (singularCohomologyB ℝ Y₁.surface.carrier ℝ 1)}
    {L' : Submodule ℝ (singularCohomologyB ℝ Y₂.surface.carrier ℝ 1)}
    {L'' : Submodule ℝ (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)} (hc : c.push L = L')
    (hd : d.push L' = L'') : (d.comp c).push L = L'' := by
  rw [MarkedClass.comp_push, hc, hd]

end MarkedClasses

section Tori

open Manifold.FlatTorus

/-- The torus with the line of the first winding class. -/
noncomputable abbrev torusOne : ExtendedSurface :=
  extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)

/-- The torus with the line of the second winding class. -/
noncomputable abbrev torusTwo : ExtendedSurface :=
  extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)

/-- The torus with the line of the sum of the two winding classes. -/
noncomputable abbrev torusSum : ExtendedSurface :=
  extendedTorus (windingClassOne ℝ + windingClassTwo ℝ) windingClassOne_add_windingClassTwo_ne_zero

end Tori

end FurtherNotions.MarkedExtendedSurface

namespace BordismB

open scoped Manifold ContDiff
open AlgebraicTopology ClosedOrientedManifold

section Composition

open LinearMap.BilinForm FurtherNotions FurtherNotions.MarkedExtendedSurface

variable {Y₁ Y₂ Y₃ : ExtendedSurface}

/-- The class of a composite of extended morphisms is the composite of the classes. -/
theorem ExtendedMorphism.comp_fst (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂) :
    (g.comp f).1 = g.1.comp f.1 :=
  rfl

/-- **The three subspaces of the correction term are Lagrangian subspaces of the last
surface**: the subspace onto which the class of the composite carries the Lagrangian subspace of
`Y₁`, the subspace onto which the class of `g` carries that of `Y₂`, and that of `Y₃`.  The
composite class carries a subspace as the classes of `f` and `g` do one after the other. -/
theorem ExtendedMorphism.isLagrangian_push_comp (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂) :
    Y₃.surface.IsLagrangianB ((g.comp f).1.push Y₁.lagrangian) ∧
      Y₃.surface.IsLagrangianB (g.1.push Y₂.lagrangian) ∧
      Y₃.surface.IsLagrangianB Y₃.lagrangian ∧
      (g.comp f).1.push Y₁.lagrangian = g.1.push (f.1.push Y₁.lagrangian) :=
  have h {Y Y' : MarkedExtendedSurface} (c : MarkedClass Y Y') :
      Y'.surface.IsLagrangianB (c.push Y.lagrangian) :=
    ⟨_, Y'.isIntersectionForm_intersectionForm, c.isLagrangianB_push⟩
  ⟨h (g.comp f).1, h g.1, Y₃.isLagrangian, MarkedClass.comp_push g.1 f.1 Y₁.lagrangian⟩

/-- **The integer of a composite of extended morphisms**: for every intersection form of the
last surface it is the sum of the two integers and of Wall's triple index, for this form, of the
Lagrangian subspace of the first surface carried by the composite class, the Lagrangian subspace
of the middle surface carried by the second class, and the Lagrangian subspace of the last
surface. -/
theorem ExtendedMorphism.comp_snd (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)}
    (hβ : Y₃.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    {A B C : Submodule ℝ (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)}
    (eA : (g.1.comp f.1).push Y₁.lagrangian = A) (eB : g.1.push Y₂.lagrangian = B)
    (eC : Y₃.lagrangian = C) (hA : ∀ a ∈ A, ∀ b ∈ A, β a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, β a b = 0) (hC : ∀ a ∈ C, ∀ b ∈ C, β a b = 0) :
    (g.comp f).2 = g.2 + f.2 + β.wallTripleIndex hA hB hC := by
  subst eA eB eC
  exact congrArg (fun z : ℤ => g.2 + f.2 + z) (Y₃.wallIndex_eq hβ hA hB hC _ _ _)

/-- **The integers add up when the first morphism preserves the Lagrangian subspaces**: if the
class of `f` carries the Lagrangian subspace of `Y₁` onto that of `Y₂`, the integer of `g ∘ f`
is the sum of the integers of `g` and `f`. -/
theorem ExtendedMorphism.comp_snd_of_push_eq (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂) (h : f.1.push Y₁.lagrangian = Y₂.lagrangian) :
    (g.comp f).2 = g.2 + f.2 := by
  have hB := g.1.intersectionForm_push_apply_eq_zero
  rw [g.comp_snd f Y₃.isIntersectionForm_intersectionForm
    ((g.isLagrangian_push_comp f).2.2.2.trans (congrArg g.1.push h)) rfl rfl hB hB
    Y₃.intersectionForm_apply_eq_zero,
    wallTripleIndex_rotate Y₃.intersectionForm_apply_eq_zero hB hB, wallTripleIndex_right,
    add_zero]

/-- **The integers add up when the second morphism preserves the Lagrangian subspaces**: if the
class of `g` carries the Lagrangian subspace of `Y₂` onto that of `Y₃`, the integer of `g ∘ f`
is the sum of the integers of `g` and `f`. -/
theorem ExtendedMorphism.comp_snd_of_push_eq_right (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂) (h : g.1.push Y₂.lagrangian = Y₃.lagrangian) :
    (g.comp f).2 = g.2 + f.2 := by
  rw [g.comp_snd f Y₃.isIntersectionForm_intersectionForm rfl h rfl
    (g.1.comp f.1).intersectionForm_push_apply_eq_zero Y₃.intersectionForm_apply_eq_zero
    Y₃.intersectionForm_apply_eq_zero, wallTripleIndex_right, add_zero]

/-- **The integers add up when the composite preserves the Lagrangian subspaces**: if the class
of `g ∘ f` carries the Lagrangian subspace of `Y₁` onto that of `Y₃`, the integer of `g ∘ f` is
the sum of the integers of `g` and `f`. -/
theorem ExtendedMorphism.comp_snd_of_push_comp_eq (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂)
    (h : (g.1.comp f.1).push Y₁.lagrangian = Y₃.lagrangian) :
    (g.comp f).2 = g.2 + f.2 := by
  rw [g.comp_snd f Y₃.isIntersectionForm_intersectionForm h rfl rfl
    Y₃.intersectionForm_apply_eq_zero g.1.intersectionForm_push_apply_eq_zero
    Y₃.intersectionForm_apply_eq_zero, wallTripleIndex_left, add_zero]

/-- The identity of an extended surface: the class of the identity of its surface, with the
integer `0`. -/
noncomputable def ExtendedMorphism.one (Y : ExtendedSurface) : ExtendedMorphism Y Y :=
  (MarkedClass.id Y, 0)

/-- **The identity is a unit for the composition of extended morphisms**, on both sides. -/
theorem ExtendedMorphism.one_comp_and_comp_one (f : ExtendedMorphism Y₁ Y₂) :
    (ExtendedMorphism.one Y₂).comp f = f ∧ f.comp (ExtendedMorphism.one Y₁) = f := by
  refine ⟨Prod.ext (MarkedClass.id_comp f.1) ?_, Prod.ext (MarkedClass.comp_id f.1) ?_⟩
  · exact ((ExtendedMorphism.one Y₂).comp_snd_of_push_eq_right f
      (IsotopyClass.one_push Y₂.lagrangian)).trans (zero_add _)
  · exact (f.comp_snd_of_push_eq (ExtendedMorphism.one Y₁)
      (IsotopyClass.one_push Y₁.lagrangian)).trans (add_zero _)

/-- **The class of a composite of extended automorphisms is the product of the mapping classes.**
Let `g` and `f` be extended morphisms of an unmarked extended surface `Y` to itself with the classes
of the diffeomorphisms `k₂` and `k₁`, and let `a₂`, `a₁`, `a` be the classes of `k₂`, `k₁` and of a
third diffeomorphism `k` in the mapping class group `Mod(Y)` of `Surface.Mod`.  Then the composite
`g ∘ f` has the class of `k` exactly when `a = a₂ a₁`. -/
theorem ExtendedMorphism.comp_fst_eq_mk_iff_mod {Y : ExtendedSurface}
    (g f : ExtendedMorphism Y Y) (k₂ k₁ k : OrientedDiffeo Y.surface Y.surface)
    (hg : g.1 = IsotopyClass.mk k₂) (hf : f.1 = IsotopyClass.mk k₁)
    (a₂ a₁ a : Surface.Mod Y.surface.orientation ∅)
    (h₂ : a₂ = QuotientGroup.mk
      ⟨k₂.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup k₂⟩)
    (h₁ : a₁ = QuotientGroup.mk
      ⟨k₁.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup k₁⟩)
    (h : a = QuotientGroup.mk
      ⟨k.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup k⟩) :
    (g.comp f).1 = IsotopyClass.mk k ↔ a = a₂ * a₁ := by
  subst h₂ h₁ h
  rw [ExtendedMorphism.comp_fst, hg, hf]
  exact ((IsotopyClass.mk_eq_mk_iff_mod (k₁.trans k₂) k _ _ rfl rfl).1).trans eq_comm

end Composition

section Associativity

open FurtherNotions FurtherNotions.MarkedExtendedSurface

variable {Y₁ Y₂ Y₃ Y₄ : ExtendedSurface}

/-- **Wall's triple index is carried by isotopy classes**: the triple index, on the target
surface, of the three subspaces onto which a class of orientation-preserving diffeomorphisms
carries three subspaces of the source surface is the triple index of these on the source. -/
theorem ExtendedSurface.wallIndex_push (Y' : ExtendedSurface) {Y : ExtendedSurface}
    (c : IsotopyClass Y.surface Y'.surface)
    {A B C : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, Y.intersectionForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, Y.intersectionForm a b = 0)
    (hA' : ∀ a ∈ c.push A, ∀ b ∈ c.push A, Y'.intersectionForm a b = 0)
    (hB' : ∀ a ∈ c.push B, ∀ b ∈ c.push B, Y'.intersectionForm a b = 0)
    (hC' : ∀ a ∈ c.push C, ∀ b ∈ c.push C, Y'.intersectionForm a b = 0) :
    Y'.wallIndex (c.push A) (c.push B) (c.push C) hA' hB' hC' = Y.wallIndex A B C hA hB hC :=
  (Y'.wallIndex_eq_wallIndex_push c hA hB hC hA' hB' hC').symm

/-- **The composition of extended morphisms is associative**: the two ways of composing three
extended morphisms give the same class and the same integer.  The four corrections by Wall's
triple index cancel by its cocycle identity for the four Lagrangian subspaces of the last
surface: its own, and those carried from the three other surfaces. -/
theorem ExtendedMorphism.comp_assoc (h : ExtendedMorphism Y₃ Y₄) (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂) : (h.comp g).comp f = h.comp (g.comp f) :=
  h.assoc g f

/-- **Every extended morphism has an inverse**: for the class of a diffeomorphism `k` with the
integer `n`, the class of the inverse of `k` with the integer `-n` is an inverse on both sides.
No correction appears, because each composite is the class of an identity and so carries the
Lagrangian subspace onto itself. -/
theorem ExtendedMorphism.comp_symm_eq_one (k : MarkedDiffeo Y₁ Y₂) (n : ℤ) :
    let f : ExtendedMorphism Y₁ Y₂ := (MarkedClass.mk k, n)
    let g : ExtendedMorphism Y₂ Y₁ := (MarkedClass.mk k.symm, -n)
    g.comp f = ExtendedMorphism.one Y₁ ∧ f.comp g = ExtendedMorphism.one Y₂ :=
  ⟨ExtendedMorphism.inv_comp (Y₁ := Y₁) (Y₂ := Y₂) (MarkedClass.mk k, n),
    ExtendedMorphism.comp_inv (Y₁ := Y₁) (Y₂ := Y₂) (MarkedClass.mk k, n)⟩

/-- **Composition with an extended morphism can be undone**: for every extended morphism `f`
some extended morphism `g` gives back every `h` from its composite with `f`.  With weights that
could not be negative this would fail. -/
theorem ExtendedMorphism.exists_comp_comp_eq (f : ExtendedMorphism Y₁ Y₂) :
    ∃ g : ExtendedMorphism Y₂ Y₁, ∀ (Y₀ : ExtendedSurface) (h : ExtendedMorphism Y₀ Y₁),
      g.comp (f.comp h) = h :=
  ⟨f.inv, fun _ h => by rw [← ExtendedMorphism.assoc, f.inv_comp, h.id_comp]⟩

/-- **The integers are central.**  The class of the identity with an integer `m` composes with
an extended morphism `f`, before it or after it, to the class of `f` with the integer of `f`
increased by `m`: no correction appears. -/
theorem ExtendedMorphism.comp_central (f : ExtendedMorphism Y₁ Y₂) (m : ℤ) :
    ExtendedMorphism.comp (Y₂ := Y₂) (MarkedClass.id Y₂, m) f = (f.1, m + f.2) ∧
      f.comp (Y₂ := Y₁) (MarkedClass.id Y₁, m) = (f.1, f.2 + m) :=
  ⟨Prod.ext (MarkedClass.id_comp f.1)
      (ExtendedMorphism.comp_snd_of_push_eq_right (Y₂ := Y₂) (MarkedClass.id Y₂, m) f
        (IsotopyClass.one_push Y₂.lagrangian)),
    Prod.ext (MarkedClass.comp_id f.1)
      (f.comp_snd_of_push_eq (Y₂ := Y₁) (MarkedClass.id Y₁, m)
        (IsotopyClass.one_push Y₁.lagrangian))⟩

/-- **The extended morphisms of an extended surface to itself form a group under composition**,
with the identity with the integer `0` as its unit: the extended mapping class group of the
extended surface. -/
theorem ExtendedMorphism.exists_group_mul_eq_comp (Y : ExtendedSurface) :
    ∃ _ : Group (ExtendedMorphism Y Y),
      (∀ g f : ExtendedMorphism Y Y, g * f = g.comp f) ∧
        (1 : ExtendedMorphism Y Y) = ExtendedMorphism.one Y :=
  ⟨{ mul := fun g f => g.comp f
     one := ExtendedMorphism.one Y
     inv := fun f => f.inv
     mul_assoc := fun h g f => h.assoc g f
     one_mul := fun f => f.id_comp
     mul_one := fun f => f.comp_id
     inv_mul_cancel := fun f => f.inv_comp }, fun _ _ => rfl, rfl⟩

end Associativity

section Torus

open LinearMap.BilinForm Manifold.FlatTorus FurtherNotions.MarkedExtendedSurface

/-- The intersection form of an extended torus is the form `p₁(v) p₂(w) - p₂(v) p₁(w)` of the
two periods; its value on the first and the second winding class, in this order, is `1`. -/
theorem extendedTorus_intersectionForm (u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hu : u ≠ 0) :
    (extendedTorus u hu).intersectionForm = periodForm ℝ ∧
      (extendedTorus u hu).intersectionForm (windingClassOne ℝ) (windingClassTwo ℝ) = 1 := by
  have h := ExtendedSurface.intersectionForm_eq (Y := extendedTorus u hu)
    (isIntersectionForm_flatTorus_periodForm ℝ)
  exact ⟨h, h ▸ periodForm_windingClassOne_windingClassTwo ℝ⟩

/-- **A composite with the correction `1`.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of
the first winding class, of the second, and of their sum.  The composite of an extended morphism
`f` from `L₁` to `L₂` and an extended morphism `g` from `L₂` to `L₃`, both with the class of the
identity, has the integer of `g` plus the integer of `f` plus `1`: Wall's triple index of the
three lines is `1`. -/
theorem ExtendedMorphism.comp_one_flatTorus
    (g : ExtendedMorphism torusTwo torusSum)
    (f : ExtendedMorphism torusOne torusTwo)
    (hg : g.1 = IsotopyClass.one flatTorus) (hf : f.1 = IsotopyClass.one flatTorus) :
    (g.comp f).2 = g.2 + f.2 + 1 := by
  have eA : (g.1.comp f.1).push (Submodule.span ℝ {windingClassOne ℝ}) = ℝ ∙ windingClassOne ℝ :=
    MarkedClass.comp_push_of_eq (IsotopyClass.push_of_eq_one hf _)
      (IsotopyClass.push_of_eq_one hg _)
  have eB : g.1.push (Submodule.span ℝ {windingClassTwo ℝ}) = ℝ ∙ windingClassTwo ℝ :=
    IsotopyClass.push_of_eq_one hg _
  have eC : Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} =
      ℝ ∙ (-(windingClassOne ℝ + windingClassTwo ℝ)) := by
    rw [← Set.neg_singleton, Submodule.span_neg]
  have hσ := wallTripleIndex_span_singleton (x := windingClassOne ℝ)
    (y := windingClassTwo ℝ) (z := -(windingClassOne ℝ + windingClassTwo ℝ)) (by abel)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  rw [periodForm_windingClassOne_windingClassTwo] at hσ
  have key := g.comp_snd f (isIntersectionForm_flatTorus_periodForm ℝ) eA eB eC
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  exact key.trans ((congrArg (fun z : ℤ => g.2 + f.2 + z) hσ).trans (by simp))

/-- **A composite with the correction `-1`.**  In the other order, the composite of an extended
morphism `f` from `L₃` to `L₂` and an extended morphism `g` from `L₂` to `L₁`, both with the
class of the identity, has the integer of `g` plus the integer of `f` minus `1`: the triple
index changes sign when the two outer lines are exchanged. -/
theorem ExtendedMorphism.comp_one_flatTorus_neg
    (g : ExtendedMorphism torusTwo torusOne)
    (f : ExtendedMorphism torusSum torusTwo)
    (hg : g.1 = IsotopyClass.one flatTorus) (hf : f.1 = IsotopyClass.one flatTorus) :
    (g.comp f).2 = g.2 + f.2 - 1 := by
  have eA : (g.1.comp f.1).push (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) =
      ℝ ∙ (windingClassOne ℝ + windingClassTwo ℝ) :=
    MarkedClass.comp_push_of_eq (IsotopyClass.push_of_eq_one hf _)
      (IsotopyClass.push_of_eq_one hg _)
  have eB : g.1.push (Submodule.span ℝ {windingClassTwo ℝ}) = ℝ ∙ (-windingClassTwo ℝ) := by
    rw [← Set.neg_singleton, Submodule.span_neg]
    exact IsotopyClass.push_of_eq_one hg _
  have eC : Submodule.span ℝ {windingClassOne ℝ} = ℝ ∙ (-windingClassOne ℝ) := by
    rw [← Set.neg_singleton, Submodule.span_neg]
  have hσ := wallTripleIndex_span_singleton
    (x := windingClassOne ℝ + windingClassTwo ℝ) (y := -windingClassTwo ℝ)
    (z := -windingClassOne ℝ) (by abel)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  have hv : periodForm ℝ (windingClassOne ℝ + windingClassTwo ℝ) (-windingClassTwo ℝ) = -1 := by
    rw [map_neg, map_add, LinearMap.add_apply, periodForm_windingClassOne_windingClassTwo,
      periodForm_self]
    norm_num
  rw [hv] at hσ
  have key := g.comp_snd f (isIntersectionForm_flatTorus_periodForm ℝ) eA eB eC
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  exact key.trans ((congrArg (fun z : ℤ => g.2 + f.2 + z) hσ).trans (by simp [sub_eq_add_neg]))

/-- **The integers of extended morphisms do not simply add up.**  There are composable extended
morphisms with the integer `0` whose composite has the integer `1`. -/
theorem ExtendedMorphism.exists_comp_snd_ne :
    ∃ (Y₁ Y₂ Y₃ : ExtendedSurface) (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂),
      g.2 = 0 ∧ f.2 = 0 ∧ (g.comp f).2 = 1 ∧ (g.comp f).2 ≠ g.2 + f.2 := by
  have h := ExtendedMorphism.comp_one_flatTorus
    (IsotopyClass.one flatTorus, 0)
    (IsotopyClass.one flatTorus, 0) rfl rfl
  refine ⟨torusOne, torusTwo, torusSum,
    (IsotopyClass.one flatTorus, 0),
    (IsotopyClass.one flatTorus, 0), rfl, rfl,
    h.trans (by norm_num), ?_⟩
  rw [h]
  norm_num

/-- **The composite agrees with the gluing of mapping cylinders.**  On the torus let `L₁`, `L₂`,
`L₃` be the lines of the first winding class, of the second, and of their sum.  Every gluing of
the mapping cylinders `C₁` and `C₂` of the identity from `L₁` to `L₂` and from `L₂` to `L₃`,
which are extended bordisms of weight `0`, has for weight the integer of the composite of the
extended morphisms `f` from `L₁` to `L₂` and `g` from `L₂` to `L₃` with the class of the
identity and the integer `0`. -/
theorem ExtendedMorphism.weight_eq_comp_one_flatTorus
    (C₁ : ExtendedBordismB torusOne torusTwo)
    (C₂ : ExtendedBordismB torusTwo torusSum)
    (h₁ : C₁ = ExtendedBordismB.mappingCylinder (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞)
      (preserves_refl flatTorus))
    (h₂ : C₂ = ExtendedBordismB.mappingCylinder (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞)
      (preserves_refl flatTorus))
    (g : ExtendedMorphism torusTwo torusSum)
    (f : ExtendedMorphism torusOne torusTwo)
    (hg : g.1 = IsotopyClass.one flatTorus ∧ g.2 = 0)
    (hf : f.1 = IsotopyClass.one flatTorus ∧ f.2 = 0)
    {X : ExtendedBordismB torusOne torusSum}
    {j₁ : C₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : C₂.toBordismB.carrier → X.toBordismB.carrier} (h : C₁.IsGluing C₂ X j₁ j₂) :
    X.weight = (g.comp f).2 := by
  subst h₁ h₂
  exact (exists_isGluing_mappingCylinder_flatTorus.2 X j₁ j₂ h).1.trans
    ((ExtendedMorphism.comp_one_flatTorus g f hg.1 hf.1).trans (by rw [hg.2, hf.2]; norm_num)).symm

/-- **A third composite with the correction `1`.**  The composite of an extended morphism `f`
from `L₂` to `L₃` and an extended morphism `g` from `L₃` to `L₁`, both with the class of the
identity, has the integer of `g` plus the integer of `f` plus `1`: the triple index does not
change when the three lines are permuted cyclically. -/
theorem ExtendedMorphism.comp_one_flatTorus_cyclic
    (g : ExtendedMorphism torusSum torusOne)
    (f : ExtendedMorphism torusTwo torusSum)
    (hg : g.1 = IsotopyClass.one flatTorus) (hf : f.1 = IsotopyClass.one flatTorus) :
    (g.comp f).2 = g.2 + f.2 + 1 := by
  have eA : (g.1.comp f.1).push (Submodule.span ℝ {windingClassTwo ℝ}) = ℝ ∙ windingClassTwo ℝ :=
    MarkedClass.comp_push_of_eq (IsotopyClass.push_of_eq_one hf _)
      (IsotopyClass.push_of_eq_one hg _)
  have eB : g.1.push (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) =
      ℝ ∙ (-(windingClassOne ℝ + windingClassTwo ℝ)) := by
    rw [← Set.neg_singleton, Submodule.span_neg]
    exact IsotopyClass.push_of_eq_one hg _
  have eC : Submodule.span ℝ {windingClassOne ℝ} = ℝ ∙ windingClassOne ℝ := rfl
  have hσ := wallTripleIndex_span_singleton (x := windingClassTwo ℝ)
    (y := -(windingClassOne ℝ + windingClassTwo ℝ)) (z := windingClassOne ℝ) (by abel)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  have hv : periodForm ℝ (windingClassTwo ℝ) (-(windingClassOne ℝ + windingClassTwo ℝ)) = 1 := by
    rw [map_neg, map_add, periodForm_windingClassTwo_windingClassOne, periodForm_self]
    norm_num
  rw [hv] at hσ
  have key := g.comp_snd f (isIntersectionForm_flatTorus_periodForm ℝ) eA eB eC
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  exact key.trans ((congrArg (fun z : ℤ => g.2 + f.2 + z) hσ).trans (by simp))

/-- **Associativity with non-zero corrections.**  On the torus, for extended morphisms `f` from
`L₁` to `L₂`, `g` from `L₂` to `L₃` and `h` from `L₃` back to `L₁` with the class of the
identity, the two ways of composing the three give extended morphisms of `L₁` with the same
integer, the sum of the three integers plus `1`: one way the correction comes from the triple
`L₂`, `L₃`, `L₁`, the other way from the triple `L₁`, `L₂`, `L₃`. -/
theorem ExtendedMorphism.comp_assoc_flatTorus
    (h : ExtendedMorphism torusSum torusOne)
    (g : ExtendedMorphism torusTwo torusSum)
    (f : ExtendedMorphism torusOne torusTwo)
    (hh : h.1 = IsotopyClass.one flatTorus) (hg : g.1 = IsotopyClass.one flatTorus)
    (hf : f.1 = IsotopyClass.one flatTorus) :
    ((h.comp g).comp f).2 = h.2 + g.2 + f.2 + 1 ∧ (h.comp (g.comp f)).2 = h.2 + g.2 + f.2 + 1 := by
  have h1 := (h.comp g).comp_snd_of_push_comp_eq f (MarkedClass.comp_push_of_eq
    (IsotopyClass.push_of_eq_one hf _) (MarkedClass.comp_push_of_eq
      (IsotopyClass.push_of_eq_one hg _) (IsotopyClass.push_of_eq_one hh _)))
  have h2 := h.comp_snd_of_push_comp_eq (g.comp f) (MarkedClass.comp_push_of_eq
    (MarkedClass.comp_push_of_eq (IsotopyClass.push_of_eq_one hf _)
      (IsotopyClass.push_of_eq_one hg _)) (IsotopyClass.push_of_eq_one hh _))
  rw [ExtendedMorphism.comp_one_flatTorus_cyclic h g hh hg] at h1
  rw [ExtendedMorphism.comp_one_flatTorus g f hg hf] at h2
  exact ⟨h1.trans (by ring), h2.trans (by ring)⟩

end Torus

section DehnTwist

open LinearMap.BilinForm Manifold.FlatTorus FurtherNotions.MarkedExtendedSurface

/-- The Dehn twist `(x, y) ↦ (x + y, y)` of the torus `ℝ² / ℤ²`, an oriented diffeomorphism. -/
noncomputable def dehnTwistDiffeo : OrientedDiffeo flatTorus flatTorus :=
  ⟨dehnTwist, preserves_dehnTwist⟩

/-- **The class of the Dehn twist on the lines of the torus.**  The class of the Dehn twist
carries the line of the sum `dx + dy` of the two winding classes to the line of the first
winding class `dx`, and the line of the second winding class `dy` to itself. -/
theorem IsotopyClass.mk_dehnTwistDiffeo_push :
    (IsotopyClass.mk dehnTwistDiffeo).push
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) =
        Submodule.span ℝ {windingClassOne ℝ} ∧
      (IsotopyClass.mk dehnTwistDiffeo).push (Submodule.span ℝ {windingClassTwo ℝ}) =
        Submodule.span ℝ {windingClassTwo ℝ} := by
  refine ⟨comap_map_dehnTwist_span.1, ?_⟩
  show (Submodule.span ℝ {windingClassTwo ℝ}).comap
    (singularCohomologyB.map ℝ ℝ 1 ⟨dehnTwist, dehnTwist.continuous⟩) = _
  ext v
  rw [Submodule.mem_comap, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg (periodOne ℝ) hc
    have h2 := congrArg (periodTwo ℝ) hc
    rw [map_smul, periodOne_windingClassTwo, smul_zero, periodOne_map_dehnTwist] at h1
    rw [map_smul, periodTwo_windingClassTwo, smul_eq_mul, mul_one, periodTwo_map_dehnTwist] at h2
    refine ⟨c, eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_⟩
    · rw [map_smul, periodOne_windingClassTwo, smul_zero, ← h1]
    · rw [map_smul, periodTwo_windingClassTwo, smul_eq_mul, mul_one]
      linarith
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [map_smul, map_dehnTwist_windingClassTwo]⟩

/-- **The Dehn twist is not isotopic to the identity**: it does not act as the identity on the
first cohomology of the torus.  So the torus has more than one isotopy class of oriented
diffeomorphisms. -/
theorem not_isotopic_dehnTwistDiffeo :
    ¬ dehnTwistDiffeo.Isotopic ((manCategory 2).id flatTorus) ∧
      IsotopyClass.mk dehnTwistDiffeo ≠ IsotopyClass.one flatTorus := by
  have h : ¬ dehnTwistDiffeo.Isotopic ((manCategory 2).id flatTorus) := fun h => by
    have h1 := congrArg (fun φ : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1 →ₗ[ℝ]
        singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1 => periodTwo ℝ (φ (windingClassOne ℝ)))
      (OrientedDiffeo.Isotopic.map_eq h 1)
    have h2 : periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id (Manifold.FlatTorus 2))
        (windingClassOne ℝ)) = 0 := by
      rw [singularCohomologyB.map_id, LinearMap.id_apply, periodTwo_windingClassOne]
    have h3 : periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1 ⟨dehnTwist, dehnTwist.continuous⟩
        (windingClassOne ℝ)) = 1 := by
      rw [periodTwo_map_dehnTwist, periodOne_windingClassOne, periodTwo_windingClassOne, add_zero]
    exact one_ne_zero (h3.symm.trans (h1.trans h2))
  exact ⟨h, fun h' => h (IsotopyClass.mk_eq_mk_iff.1 h')⟩

/-- **A translation of the torus is isotopic to the identity**, so that it has the isotopy class
of the identity: distinct diffeomorphisms give one mapping class. -/
theorem IsotopyClass.mk_addDiffeo_eq_mk_id (a : Manifold.FlatTorus 2) :
    IsotopyClass.mk
        (⟨Manifold.FlatTorus.addDiffeo a, Manifold.FlatTorus.preserves_addDiffeo a⟩ :
          OrientedDiffeo flatTorus flatTorus) =
      IsotopyClass.mk ((manCategory 2).id flatTorus) := by
  obtain ⟨y, rfl⟩ := Manifold.FlatTorus.proj_surjective a
  refine (IsotopyClass.mk_eq_mk_iff.2 ⟨fun t => ⟨Manifold.FlatTorus.addDiffeo
    (Manifold.FlatTorus.proj (t • y)), Manifold.FlatTorus.preserves_addDiffeo _⟩,
    Manifold.FlatTorus.contMDiff_addDiffeo_smul y, ?_, ?_⟩).symm
  · refine OrientedDiffeo.ext fun (q : Manifold.FlatTorus 2) => ?_
    change Manifold.FlatTorus.proj ((0 : ℝ) • y) + q = q
    rw [zero_smul, Manifold.FlatTorus.proj_zero, zero_add]
  · refine OrientedDiffeo.ext fun (q : Manifold.FlatTorus 2) => ?_
    change Manifold.FlatTorus.proj ((1 : ℝ) • y) + q = Manifold.FlatTorus.proj y + q
    rw [one_smul]

/-- **A composite with the Dehn twist.**  On the torus let `L₂` and `L₃` be the lines of the
second winding class and of the sum of the two winding classes.  The composite of an extended
morphism `f` from `L₃` to `L₂` with the class of the identity and an extended morphism `g` from
`L₂` to `L₃` with the class of the Dehn twist has the integer of `g` plus the integer of `f`
plus `1`: the Dehn twist carries `L₃` to the line of the first winding class and `L₂` to itself.
For an extended morphism `g'` from `L₂` to `L₃` with the class of the identity in place of `g`
the integers add up: the correction depends on the classes. -/
theorem ExtendedMorphism.comp_dehnTwist_flatTorus
    (g g' : ExtendedMorphism torusTwo torusSum)
    (f : ExtendedMorphism torusSum torusTwo)
    (hg : g.1 = IsotopyClass.mk dehnTwistDiffeo)
    (hg' : g'.1 = IsotopyClass.one flatTorus)
    (hf : f.1 = IsotopyClass.one flatTorus) :
    (g.comp f).2 = g.2 + f.2 + 1 ∧ (g'.comp f).2 = g'.2 + f.2 := by
  constructor
  · have eA : (g.1.comp f.1).push (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) =
        ℝ ∙ windingClassOne ℝ :=
      MarkedClass.comp_push_of_eq (IsotopyClass.push_of_eq_one hf _)
        ((congrArg (fun c : IsotopyClass flatTorus flatTorus => c.push _) hg).trans
          IsotopyClass.mk_dehnTwistDiffeo_push.1)
    have eB : g.1.push (Submodule.span ℝ {windingClassTwo ℝ}) = ℝ ∙ windingClassTwo ℝ :=
      (congrArg (fun c : IsotopyClass flatTorus flatTorus => c.push _) hg).trans
        IsotopyClass.mk_dehnTwistDiffeo_push.2
    have eC : Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} =
        ℝ ∙ (-(windingClassOne ℝ + windingClassTwo ℝ)) := by
      rw [← Set.neg_singleton, Submodule.span_neg]
    have hσ := wallTripleIndex_span_singleton (x := windingClassOne ℝ)
      (y := windingClassTwo ℝ) (z := -(windingClassOne ℝ + windingClassTwo ℝ)) (by abel)
      (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
      (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
      (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    rw [periodForm_windingClassOne_windingClassTwo] at hσ
    have key := g.comp_snd f (isIntersectionForm_flatTorus_periodForm ℝ) eA eB eC
      (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
      (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
      (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    exact key.trans ((congrArg (fun z : ℤ => g.2 + f.2 + z) hσ).trans (by simp))
  · exact g'.comp_snd_of_push_comp_eq f (MarkedClass.comp_push_of_eq
      (IsotopyClass.push_of_eq_one hf _) (IsotopyClass.push_of_eq_one hg' _))

end DehnTwist

section Degenerate

open FurtherNotions FurtherNotions.MarkedExtendedSurface

variable {Y₁ Y₂ Y₃ : ExtendedSurface}

/-- **No correction on a surface without first cohomology**: if the first real cohomology of
the last surface is zero, the integer of a composite is the sum of the two integers. -/
theorem ExtendedMorphism.comp_snd_of_subsingleton
    [Subsingleton (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)] (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂) : (g.comp f).2 = g.2 + f.2 :=
  g.comp_snd_of_push_comp_eq f (Subsingleton.elim _ _)

/-- **Extended morphisms into the 2-sphere**: their integers add up under composition. -/
theorem ExtendedMorphism.comp_snd_extendedTwoSphere (g : ExtendedMorphism Y₂ extendedTwoSphere)
    (f : ExtendedMorphism Y₁ Y₂) : (g.comp f).2 = g.2 + f.2 :=
  have : Subsingleton (singularCohomologyB ℝ extendedTwoSphere.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  g.comp_snd_of_subsingleton f

/-- **The extended morphisms of the empty extended surface are the integers**: the empty surface
has only one isotopy class of diffeomorphisms, and the integers add up under composition. -/
theorem ExtendedMorphism.comp_empty (g f : ExtendedMorphism ExtendedSurface.empty
    ExtendedSurface.empty) : g.1 = f.1 ∧ (g.comp f).2 = g.2 + f.2 := by
  have := subsingleton_singularCohomology_one_of_isEmpty ExtendedSurface.empty.surface
  refine ⟨?_, g.comp_snd_of_subsingleton f⟩
  obtain ⟨c, n⟩ := g
  obtain ⟨d, m⟩ := f
  induction c using Quot.ind with | mk a => ?_
  induction d using Quot.ind with | mk b => ?_
  exact congrArg MarkedClass.mk (MarkedDiffeo.ext fun x =>
    isEmptyElim (α := ExtendedSurface.empty.surface.carrier) x)

end Degenerate

end BordismB

namespace FurtherNotions.MarkedExtendedSurface

open AlgebraicTopology BordismB BordismB.ClosedOrientedManifold BordismB.MarkedSurface
open Checks.SpherePoleSwap (isMarkedDiffeo exists_rotation)
open scoped Manifold ContDiff

section Marks

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **Without marked points** an extended morphism is, by definition, a pair of an isotopy class of
oriented diffeomorphisms and an integer. -/
theorem extendedMorphism_unmarked (Y Y' : ExtendedSurface) :
    ExtendedMorphism Y Y' = (IsotopyClass Y.surface Y'.surface × ℤ) :=
  rfl

/-- **The morphisms of Andersen and Ueno.**  Their morphisms of marked surfaces, with a Lagrangian
subgroup of the first integral homology, are the extended morphisms of the surfaces with the real
span of the subgroup, the same marked points and directions, and one colour.  A morphism `(f, s)`
becomes `(f, -s)`, and the isotopy classes compose in the same way. -/
theorem bijective_ofMorphism_and_fst_comp {S₁ S₂ S₃ : MarkedSurface} :
    Function.Bijective (ofMorphism (S₁ := S₁) (S₂ := S₂)) ∧
      ∀ (g : S₂.Morphism S₃) (f : S₁.Morphism S₂),
        (ofMorphism (g.comp f)).1 = (ofMorphism g).1.comp (ofMorphism f).1 :=
  ⟨bijective_ofMorphism, fst_ofMorphism_comp⟩

/-- **The composition of Andersen and Ueno.**  On marked surfaces without marked points their
morphisms `(f, s)` are the extended morphisms `(f, -s)`, and the compositions agree: theirs subtracts
Wall's triple index from the sum of the integers. -/
theorem ofMarked_comp_and_bijective {S₁ S₂ S₃ : MarkedSurface} :
    (∀ (g : S₂.Morphism S₃) (f : S₁.Morphism S₂),
        Checks.ExtendedMorphism.ofMarked (g.comp f) =
          (Checks.ExtendedMorphism.ofMarked g).comp (Checks.ExtendedMorphism.ofMarked f)) ∧
      (S₁.points = ∅ → S₂.points = ∅ →
        Function.Bijective (Checks.ExtendedMorphism.ofMarked (S₁ := S₁) (S₂ := S₂))) :=
  ⟨Checks.ExtendedMorphism.ofMarked_comp, Checks.ExtendedMorphism.bijective_ofMarked⟩

/-- **Isotopic diffeomorphisms give one extended morphism.**  On the torus without marked points
every translation, with the integer `0`, is the identity. -/
theorem mk_addDiffeo_eq_id (a : Manifold.FlatTorus 2) :
    (.mk ⟨Manifold.FlatTorus.addDiffeo a, Manifold.FlatTorus.preserves_addDiffeo a⟩, 0) =
      ExtendedMorphism.id torusOne :=
  Prod.ext (IsotopyClass.mk_addDiffeo_eq_mk_id a) rfl

/-- The sphere marked at its poles with the colours `c`, with the direction of `v` at the north pole
and its image under the half turn which exchanges the poles at the south pole. -/
noncomputable def markedPoles {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c : spherePoles → ℕ) :
    MarkedExtendedSurface where
  toExtendedSurface := extendedTwoSphere
  points := spherePoles
  ray := poleRay hv (poleSwapDeriv_ne_zero sphereNorth hv)
  colour := c

/-- **The colours are kept.**  The half turn which exchanges the marked poles of the sphere gives an
extended morphism exactly when the colours of the poles are equal. -/
theorem exists_fst_eq_mk_spherePoleSwap_iff {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (c : spherePoles → ℕ) :
    let S := markedPoles hv c
    (∃ (f : ExtendedMorphism S S) (h : IsMarkedDiffeo S S Manifold.spherePoleSwap),
        f.1 = .mk ⟨_, h⟩) ↔
      c ⟨sphereNorth, mem_spherePoles.2 (Or.inl rfl)⟩ =
        c ⟨sphereSouth, mem_spherePoles.2 (Or.inr rfl)⟩ := by
  intro S
  have hN : (⟨sphereNorth, mem_spherePoles.2 (Or.inl rfl)⟩ : spherePoles) =
      ⟨Manifold.spherePoleSwap sphereSouth,
        mem_spherePoles.2 (Or.inl spherePoleSwap_sphereSouth)⟩ :=
    Subtype.ext spherePoleSwap_sphereSouth.symm
  have hS : (⟨sphereSouth, mem_spherePoles.2 (Or.inr rfl)⟩ : spherePoles) =
      ⟨Manifold.spherePoleSwap sphereNorth,
        mem_spherePoles.2 (Or.inr spherePoleSwap_sphereNorth)⟩ :=
    Subtype.ext spherePoleSwap_sphereNorth.symm
  have hm := isMarkedDiffeo hv
  refine ⟨fun ⟨_, h, _⟩ => ?_, fun h => ⟨(.mk ⟨_, isMarkedDiffeo_iff.2 ⟨hm.1,
    fun q => (hm.symm.apply_mem_points_iff q).2, fun ⟨p, hp⟩ =>
      (hm.ray_eq ⟨p, hp⟩).imp fun _ hr => ⟨?_, hr⟩⟩⟩, 0), _, rfl⟩⟩
  · obtain ⟨_, hc, -⟩ := (isMarkedDiffeo_iff.1 h).2.2
      ⟨sphereNorth, mem_spherePoles.2 (Or.inl rfl)⟩
    exact hc.symm.trans (congrArg c hS.symm)
  · obtain rfl | rfl := mem_spherePoles.1 hp
    · exact (congrArg c hS.symm).trans h.symm
    · exact (congrArg c hN.symm).trans h

/-- **A half turn which exchanges two marked poles is not the identity.**  On the sphere marked at
its poles, with one colour, no isotopy through marked diffeomorphisms joins the half turn to the
identity, so with the integer `0` they give distinct extended morphisms.  On the sphere without
marked points they give the same one. -/
theorem exists_mk_spherePoleSwap_ne_id {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (k : ℕ) :
    let S := markedPoles hv fun _ => k
    (∃ h : IsMarkedDiffeo S S Manifold.spherePoleSwap,
        (.mk ⟨_, h⟩, 0) ≠ ExtendedMorphism.id S) ∧
      (.mk ⟨Manifold.spherePoleSwap, Manifold.preserves_spherePoleSwap⟩, 0) =
        ExtendedMorphism.id extendedTwoSphere := by
  intro S
  obtain ⟨_, h, _⟩ := (exists_fst_eq_mk_spherePoleSwap_iff hv fun _ => k).2 rfl
  refine ⟨⟨h, fun e => ?_⟩, Prod.ext (IsotopyClass.mk_eq_mk_iff.2 exists_rotation) rfl⟩
  have e := MarkedClass.apply_eq_of_mk_eq (congrArg Prod.fst e)
    ⟨sphereNorth, mem_spherePoles.2 (Or.inl rfl)⟩
  exact sphereNorth_ne_sphereSouth (e.symm.trans spherePoleSwap_sphereNorth)

/-- A diffeomorphism carries the marks of the torus over exactly when it preserves the orientation,
and carries the marked points onto the marked points and the direction to the direction. -/
theorem isMarkedDiffeo_torus_iff {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    {P Q : Finset (Manifold.FlatTorus 2)} {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hw : w ≠ 0) (c : ℕ) (f : Manifold.FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Manifold.FlatTorus 2) :
    IsMarkedDiffeo (torus hu P hv c) (torus hu Q hw c) f ↔
      (Manifold.FlatTorus.orientation 2).Preserves (Manifold.FlatTorus.orientation 2) f ∧
        (∀ q ∈ Q, f.symm q ∈ P) ∧
          ∀ p ∈ P, f p ∈ Q ∧ SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) f p v) w := by
  have key (p : Manifold.FlatTorus 2) := Manifold.map_mfderiv_rayOfNeZero_eq_iff f (by simp) p hv hw
  refine isMarkedDiffeo_iff.trans (and_congr_right' (and_congr_right' ⟨fun h p hp => ?_,
    fun h ⟨p, hp⟩ => ?_⟩))
  · obtain ⟨hq, -, hr⟩ := h ⟨p, hp⟩
    exact ⟨hq, (key p).1 hr.symm⟩
  · exact ⟨(h p hp).1, rfl, ((key p).2 (h p hp).2).symm⟩

/-- **The directions are kept, as rays and not as lines.**  The point reflection of the torus fixes
the marked origin and turns every tangent vector there round.  So it gives an extended morphism
which carries a direction to the opposite one, and none which carries it to itself. -/
theorem exists_fst_eq_mk_pointReflection
    {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c : ℕ) :
    let S := torus hu {Manifold.FlatTorus.proj 0} hv c
    let S' := torus hu {Manifold.FlatTorus.proj 0} (neg_ne_zero.2 hv) c
    (∃ (f : ExtendedMorphism S S') (h : IsMarkedDiffeo S S' Manifold.FlatTorus.pointReflection),
        f.1 = .mk ⟨_, h⟩) ∧
      ¬ ∃ (f : ExtendedMorphism S S) (h : IsMarkedDiffeo S S Manifold.FlatTorus.pointReflection),
        f.1 = .mk ⟨_, h⟩ := by
  intro S S'
  have h₀ := Manifold.FlatTorus.pointReflection_proj_zero
  refine ⟨⟨(.mk ⟨_, (isMarkedDiffeo_torus_iff hu hv _ c _).2
    ⟨Manifold.FlatTorus.preserves_matrixDiffeo _, fun q hq => ?_, fun p hp => ?_⟩⟩, 0), _, rfl⟩,
    fun ⟨_, h, _⟩ => ?_⟩
  · rw [Finset.mem_singleton] at hq ⊢
    exact Manifold.FlatTorus.pointReflection.symm_apply_eq.2 (hq.trans h₀.symm)
  · rw [Finset.mem_singleton] at hp ⊢
    exact ⟨hp ▸ h₀, (Manifold.FlatTorus.mfderiv_pointReflection_apply p v).symm ▸ SameRay.rfl⟩
  · have h := (((isMarkedDiffeo_torus_iff hu hv hv c _).1 h).2.2 _ (Finset.mem_singleton_self _)).2
    rw [Manifold.FlatTorus.mfderiv_pointReflection_apply] at h
    have h : SameRay ℝ v (-v) := h.symm
    exact hv (eq_zero_of_sameRay_self_neg h)

/-- **The directions do not turn during an isotopy.**  Let the torus be marked at the origin with
the direction `∂/∂x`.  The full turn of a small disc about the origin is marked, and a smooth family
of diffeomorphisms which fix the marked point joins it to the identity.  But these turn the
direction, and the full turn does not have the class of the identity. -/
theorem exists_mk_fullTurn_ne_id {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hu : u ≠ 0) (c : ℕ) :
    let S := torus hu {0} Manifold.FlatTorus.single_zero_one_ne_zero c
    ∃ T : ℝ → OrientedDiffeo flatTorus flatTorus,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : ℝ × Manifold.FlatTorus 2 => (T p.1).toFun p.2) ∧
        T 0 = OrientedDiffeo.refl flatTorus ∧
          (∀ t, (T t).toFun (0 : Manifold.FlatTorus 2) = (0 : Manifold.FlatTorus 2)) ∧
            ∃ h : IsMarkedDiffeo S S (T 1).1, (.mk ⟨(T 1).1, h⟩, 0) ≠ ExtendedMorphism.id S := by
  intro S
  obtain ⟨T, hT, h₀, hfix, ho, hd, hne⟩ := Manifold.FlatTorus.exists_fullTurn
  have hmark := isMarkedDiffeo_torus_iff (P := {0}) (Q := {0}) hu
    Manifold.FlatTorus.single_zero_one_ne_zero Manifold.FlatTorus.single_zero_one_ne_zero c
  refine ⟨fun t => ⟨T t, ho t⟩, hT, Subtype.ext h₀, hfix, (hmark (T 1)).2 ⟨ho 1, ?_, ?_⟩,
    fun h => hne ?_⟩
  · simpa using (T 1).symm_apply_eq.2 (hfix 1).symm
  · intro p hp
    rw [Finset.mem_singleton.1 hp, hfix, hd]
    exact ⟨Finset.mem_singleton_self _, SameRay.rfl⟩
  · obtain ⟨G, hG, hG₀, hG₁⟩ := MarkedDiffeo.isotopic_equivalence.symm
      (MarkedClass.mk_eq_mk_iff.1 (congrArg Prod.fst h))
    refine ⟨fun t => (G t).1, hG, congrArg (·.1) hG₀, congrArg (·.1) hG₁, fun t => ?_⟩
    have h := ((hmark _).1 (G t).2).2.2 0 (Finset.mem_singleton_self 0)
    exact ⟨Finset.mem_singleton.1 h.1, h.2⟩

/-- **The marked points are carried onto the marked points, with their colours**: surfaces with
different numbers of marked points of some colour have no extended morphism. -/
theorem card_colour_eq {Y₁ Y₂ : MarkedExtendedSurface} (f : ExtendedMorphism Y₁ Y₂) (k : ℕ) :
    Nat.card {p // Y₁.colour p = k} = Nat.card {p // Y₂.colour p = k} := by
  obtain ⟨⟨f⟩, -⟩ := f
  obtain ⟨-, h₁, h₂⟩ := isMarkedDiffeo_iff.1 f.2
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨⟨f.1 p.1, (h₂ p.1).1⟩, ?_⟩) ⟨?_, ?_⟩)
  · exact (h₂ p.1).2.1.trans p.2
  · exact fun p q h => Subtype.ext (Subtype.ext (f.1.injective
      (congrArg (fun x => (x.1 : Y₂.surface.carrier)) h)))
  · rintro ⟨⟨q, hq⟩, hk⟩
    obtain ⟨p, rfl⟩ := f.1.surjective q
    have hp : p ∈ Y₁.points := by simpa using h₁ _ hq
    exact ⟨⟨⟨p, hp⟩, (h₂ ⟨p, hp⟩).2.1.symm.trans hk⟩, rfl⟩

/-- **Coloured banded points.**  The extended mapping classes of a surface with coloured banded
points, small oriented intervals, are extended morphisms of the surface marked at the first ends of
the intervals, and the isotopy class of a product is the composite of the classes. -/
theorem fst_ofRibbonClass_mul_eq_comp {S : ExtendedSurface} {P : WRT.BandedPoints S}
    (g f : StatementNotions.RibbonExtendedClass P) :
    (ofRibbonClass (g * f)).1 = (ofRibbonClass g).1.comp (ofRibbonClass f).1 :=
  fst_ofRibbonClass_mul g f

end Marks

end FurtherNotions.MarkedExtendedSurface
