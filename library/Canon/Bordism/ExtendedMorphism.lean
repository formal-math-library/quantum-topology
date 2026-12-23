/-
Extended morphisms of extended surfaces and their composition.
-/
import Canon.Bordism.Extended
import Canon.Bordism.DiffeoCategory
import Canon.LinearAlgebra.WallTripleIndex
import Canon.FurtherNotions.MarkedExtendedSurface
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Composition of extended morphisms

In Walker's resolution of the framing anomaly a surface carries a Lagrangian subspace of its
first homology, and a map of such extended surfaces is a mapping class together with an integer.
The integers do not simply add up when two maps are composed: the composite receives a correction
term, Wall's triple index of three Lagrangian subspaces of the last surface.

The surfaces are closed oriented smooth surfaces with a Lagrangian subspace, those of
`BordismB.ExtendedSurface`, on which homology classes are replaced by their Poincaré dual cohomology
classes.  Extended morphisms are defined more generally for the surfaces with coloured marked points
of `FurtherNotions.MarkedExtendedSurface`.  There the mapping classes are the classes of the marked
diffeomorphisms, those which preserve the orientation and carry the marked points over with their
directions and colours, up to smooth isotopy through marked diffeomorphisms.

## Main definitions

* `BordismB.ClosedOrientedManifold.OrientedDiffeo.Isotopic f g`: the oriented diffeomorphisms
  `f` and `g` are joined by a smooth isotopy.
* `BordismB.ClosedOrientedManifold.IsotopyClass M N`: the isotopy classes of oriented
  diffeomorphisms from `M` to `N`, with their composite `IsotopyClass.comp` and the subspace
  `IsotopyClass.push c L` of the first cohomology of `N` onto which a class `c` carries a
  subspace `L` of the first cohomology of `M`.
* `BordismB.ExtendedSurface.intersectionForm Y`: the intersection form of an extended surface,
  and `BordismB.ExtendedSurface.wallIndex Y A B C`, Wall's triple index for it.
* `FurtherNotions.MarkedExtendedSurface.MarkedClass Y₁ Y₂`: the isotopy classes of the marked
  diffeomorphisms `FurtherNotions.MarkedExtendedSurface.MarkedDiffeo Y₁ Y₂`, with their composite
  `MarkedClass.comp` and the subspace `MarkedClass.push c L` onto which a class carries a subspace.
* `BordismB.ExtendedMorphism Y₁ Y₂`: the pairs of such a class and an integer.
* `BordismB.ExtendedMorphism.comp g f`: the composite of two extended morphisms of extended surfaces
  without marked points.

## Implementation notes

The conditions on a marked diffeomorphism are joined one by one over the marked points.  So without
marked points a marked diffeomorphism is an `OrientedDiffeo` by definition, and an extended morphism
is a pair of an `IsotopyClass` and an integer.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

variable {n : ℕ} {M N P : ClosedOrientedManifold n}

/-- The composite of two oriented diffeomorphisms: `f` followed by `g`. -/
def OrientedDiffeo.trans (f : OrientedDiffeo M N) (g : OrientedDiffeo N P) : OrientedDiffeo M P :=
  ⟨f.1.trans g.1, f.2.diffeomorph_trans g.2⟩

/-- The oriented diffeomorphisms `f` and `g` from `M` to `N` are *isotopic*: there is a family
`F t` of oriented diffeomorphisms from `M` to `N`, one for each real time `t`, such that
`(t, x) ↦ F t x` is a smooth map from `ℝ × M` to `N`, with `F 0 = f` and `F 1 = g`. -/
def OrientedDiffeo.Isotopic (f g : OrientedDiffeo M N) : Prop :=
  ∃ F : ℝ → OrientedDiffeo M N,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × M.carrier => (F p.1).toFun p.2) ∧
      F 0 = f ∧ F 1 = g

/-- An isotopy composed, stage by stage, with a diffeomorphism after it. -/
theorem OrientedDiffeo.Isotopic.trans_right {f f' : OrientedDiffeo M N} (h : f.Isotopic f')
    (g : OrientedDiffeo N P) : (f.trans g).Isotopic (f'.trans g) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).trans g, g.1.contMDiff.comp hF, rfl, rfl⟩

/-- An isotopy composed, stage by stage, with a diffeomorphism before it. -/
theorem OrientedDiffeo.Isotopic.trans_left {g g' : OrientedDiffeo N P} (h : g.Isotopic g')
    (f : OrientedDiffeo M N) : (f.trans g).Isotopic (f.trans g') := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact ⟨fun t => f.trans (G t),
    hG.comp (contMDiff_fst.prodMk (f.1.contMDiff.comp contMDiff_snd)), rfl, rfl⟩

/-- Isotopic diffeomorphisms are homotopic maps: an isotopy, at the times between `0` and `1`,
is a homotopy. -/
theorem OrientedDiffeo.Isotopic.homotopic {f g : OrientedDiffeo M N} (h : f.Isotopic g) :
    (⟨f.toFun, f.1.continuous⟩ : C(M.carrier, N.carrier)).Homotopic ⟨g.toFun, g.1.continuous⟩ := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hc : Continuous (fun p : ℝ × M.carrier => (F p.1).toFun p.2) := hF.continuous
  exact ⟨⟨⟨fun p => (F p.1).toFun p.2,
    hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    fun x => congrArg (fun t => (F t).toFun x) Set.Icc.coe_zero,
    fun x => congrArg (fun t => (F t).toFun x) Set.Icc.coe_one⟩⟩

/-- The *isotopy classes* of oriented diffeomorphisms from `M` to `N`: the quotient of the
oriented diffeomorphisms from `M` to `N` by isotopy. -/
def IsotopyClass (M N : ClosedOrientedManifold n) : Type :=
  Quot (OrientedDiffeo.Isotopic (M := M) (N := N))

/-- The isotopy class of an oriented diffeomorphism. -/
def IsotopyClass.mk (f : OrientedDiffeo M N) : IsotopyClass M N :=
  Quot.mk _ f

/-- The composite `d ∘ c` of two isotopy classes: the class of a diffeomorphism of `c` followed
by a diffeomorphism of `d`. -/
def IsotopyClass.comp (d : IsotopyClass N P) (c : IsotopyClass M N) : IsotopyClass M P :=
  Quot.liftOn₂ d c (fun g f => IsotopyClass.mk (f.trans g))
    (fun g _ _ h => Quot.sound (h.trans_right g)) (fun _ _ f h => Quot.sound (h.trans_left f))

/-- The subspace of the first real cohomology of `N` onto which the isotopy class `c` carries a
subspace `L` of the first real cohomology of `M`: the classes of `N` whose pull-back along a
diffeomorphism of `c` lies in `L`.  In terms of the Poincaré dual homology classes this is the
image of `L` under the map that `c` induces on the first homology. -/
def IsotopyClass.push (c : IsotopyClass M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1) :=
  Quot.liftOn c
    (fun f => L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f.toFun, f.1.continuous⟩))
    fun _ _ h => by rw [singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 h.homotopic]

end ClosedOrientedManifold

open ClosedOrientedManifold

namespace ExtendedSurface

/-- The surface of an extended surface has an intersection form: one for which its subspace is
Lagrangian. -/
theorem exists_isIntersectionForm (Y : ExtendedSurface) :
    ∃ β, Y.surface.IsCupPairing (p := 1) (q := 1) ℝ β :=
  Y.isLagrangian.imp fun _ h => h.1

/-- The *intersection form* of an extended surface: the form `(a, b) ↦ ⟨a ∪ b, [S]⟩` on the
first real cohomology of its surface `S`.  A closed oriented surface has only one such form. -/
def intersectionForm (Y : ExtendedSurface) :
    LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1) :=
  Y.exists_isIntersectionForm.choose

/-- The intersection form of an extended surface is an intersection form of its surface. -/
theorem isIntersectionForm_intersectionForm (Y : ExtendedSurface) :
    Y.surface.IsCupPairing (p := 1) (q := 1) ℝ Y.intersectionForm :=
  Y.exists_isIntersectionForm.choose_spec

/-- The intersection form of an extended surface vanishes on its Lagrangian subspace. -/
theorem intersectionForm_apply_eq_zero (Y : ExtendedSurface) :
    ∀ a ∈ Y.lagrangian, ∀ b ∈ Y.lagrangian, Y.intersectionForm a b = 0 := by
  obtain ⟨β, hβ, hL⟩ := Y.isLagrangian
  rw [Y.isIntersectionForm_intersectionForm.eq hβ]
  exact hL.1

/-- The intersection form of an extended surface `Y'` vanishes on the subspace onto which an
isotopy class carries the Lagrangian subspace of an extended surface `Y`: a diffeomorphism which
preserves orientation preserves the intersection forms. -/
theorem intersectionForm_push_apply_eq_zero (Y' : ExtendedSurface) {Y : ExtendedSurface}
    (c : IsotopyClass Y.surface Y'.surface) :
    ∀ a ∈ c.push Y.lagrangian, ∀ b ∈ c.push Y.lagrangian, Y'.intersectionForm a b = 0 := by
  induction c using Quot.ind with
  | mk f =>
    intro a ha b hb
    rw [← Y.isIntersectionForm_intersectionForm.apply_map_map
      Y'.isIntersectionForm_intersectionForm f.1 f.2 a b]
    exact Y.intersectionForm_apply_eq_zero _ ha _ hb

/-- *Wall's triple index* `σ(A, B, C)` of three subspaces of the first real cohomology of the
surface of an extended surface on which its intersection form vanishes. -/
def wallIndex (Y : ExtendedSurface)
    (A B C : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1))
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, Y.intersectionForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, Y.intersectionForm a b = 0) : ℤ :=
  Y.intersectionForm.wallTripleIndex hA hB hC

end ExtendedSurface

end BordismB

/-! ### Diffeomorphisms of surfaces with marked points -/

namespace FurtherNotions.MarkedExtendedSurface

open BordismB BordismB.ClosedOrientedManifold

variable {Y₁ Y₂ Y₃ : MarkedExtendedSurface}

/-- The diffeomorphism `f` from the surface of `Y₁` to the surface of `Y₂` *carries the mark* at the
marked point `p` of `Y₁` over: `f p` is a marked point of `Y₂`, with the colour of `p`, and its ray
is the one to which the differential of `f` carries the ray at `p`. -/
def CarriesMark (f : Y₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y₂.surface.carrier) (p : Y₁.points) : Prop :=
  ∃ hp : f p ∈ Y₂.points, Y₂.colour ⟨f p, hp⟩ = Y₁.colour p ∧
    Y₂.ray ⟨f p, hp⟩ =
      Module.Ray.map (f.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv (Y₁.ray p)

/-- The diffeomorphism `f` from the surface of `Y₁` to the surface of `Y₂` is *marked*: it preserves
the orientation, every marked point of `Y₂` is the image of a marked point of `Y₁`, and `f` carries
the mark at every marked point of `Y₁` over.  The conditions on the marked points are joined to the
first condition one by one, so that without marked points it is the only one. -/
def IsMarkedDiffeo (Y₁ Y₂ : MarkedExtendedSurface)
    (f : Y₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y₂.surface.carrier) : Prop :=
  Y₁.points.attach.fold And
    (Y₂.points.fold And (Y₁.surface.orientation.Preserves Y₂.surface.orientation f)
      fun q => f.symm q ∈ Y₁.points)
    (CarriesMark f)

/-- The conditions on a marked diffeomorphism, as a conjunction. -/
theorem isMarkedDiffeo_iff {f : Y₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y₂.surface.carrier} :
    IsMarkedDiffeo Y₁ Y₂ f ↔ Y₁.surface.orientation.Preserves Y₂.surface.orientation f ∧
      (∀ q ∈ Y₂.points, f.symm q ∈ Y₁.points) ∧ ∀ p : Y₁.points, CarriesMark f p := by
  have h {α : Type} (s : Finset α) (b : Prop) (P : α → Prop) :
      s.fold And b P ↔ b ∧ ∀ x ∈ s, P x := by
    simpa using Finset.fold_op_rel_iff_and (op := And) (r := fun x y => x → y) (s := s) (b := b)
      (f := P) (c := True) imp_and
  simp [IsMarkedDiffeo, h, and_assoc]

/-- The composite of two marked diffeomorphisms is marked. -/
theorem IsMarkedDiffeo.trans {f : Y₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y₂.surface.carrier}
    {g : Y₂.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y₃.surface.carrier} (hf : IsMarkedDiffeo Y₁ Y₂ f)
    (hg : IsMarkedDiffeo Y₂ Y₃ g) : IsMarkedDiffeo Y₁ Y₃ (f.trans g) := by
  rw [isMarkedDiffeo_iff] at hf hg ⊢
  refine ⟨hf.1.diffeomorph_trans hg.1, fun q hq => hf.2.1 _ (hg.2.1 q hq), fun p => ?_⟩
  obtain ⟨hp, hc, hr⟩ := hf.2.2 p
  obtain ⟨hq, hc', hr'⟩ := hg.2.2 ⟨f p, hp⟩
  refine ⟨hq, hc'.trans hc, hr'.trans ?_⟩
  rw [hr]
  induction Y₁.ray p using Module.Ray.ind with | h v hv => ?_
  simp only [Module.Ray.map_apply]
  congr 1
  exact (mfderiv_comp_apply (x := (p : Y₁.surface.carrier)) (g.mdifferentiable (by simp) _)
    (f.mdifferentiable (by simp) p) v).symm

/-- The marked diffeomorphisms from `Y₁` to `Y₂`. -/
def MarkedDiffeo (Y₁ Y₂ : MarkedExtendedSurface) : Type :=
  {f : Y₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y₂.surface.carrier // IsMarkedDiffeo Y₁ Y₂ f}

/-- The composite of two marked diffeomorphisms: `f` followed by `g`. -/
def MarkedDiffeo.trans (f : MarkedDiffeo Y₁ Y₂) (g : MarkedDiffeo Y₂ Y₃) : MarkedDiffeo Y₁ Y₃ :=
  ⟨f.1.trans g.1, f.2.trans g.2⟩

/-- Two marked diffeomorphisms `f` and `g` from `Y₁` to `Y₂` are *isotopic*: there is a family `F t`
of marked diffeomorphisms from `Y₁` to `Y₂`, one for each real time `t`, such that `(t, x) ↦ F t x`
is a smooth map from `ℝ × Y₁` to `Y₂`, with `F 0 = f` and `F 1 = g`.  So during the isotopy the
marked points do not move and their directions do not turn. -/
def MarkedDiffeo.Isotopic (f g : MarkedDiffeo Y₁ Y₂) : Prop :=
  ∃ F : ℝ → MarkedDiffeo Y₁ Y₂,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × Y₁.surface.carrier => (F p.1).1 p.2) ∧
      F 0 = f ∧ F 1 = g

/-- An isotopy composed, stage by stage, with a diffeomorphism after it. -/
theorem MarkedDiffeo.Isotopic.trans_right {f f' : MarkedDiffeo Y₁ Y₂} (h : f.Isotopic f')
    (g : MarkedDiffeo Y₂ Y₃) : (f.trans g).Isotopic (f'.trans g) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).trans g, g.1.contMDiff.comp hF, rfl, rfl⟩

/-- An isotopy composed, stage by stage, with a diffeomorphism before it. -/
theorem MarkedDiffeo.Isotopic.trans_left {g g' : MarkedDiffeo Y₂ Y₃} (h : g.Isotopic g')
    (f : MarkedDiffeo Y₁ Y₂) : (f.trans g).Isotopic (f.trans g') := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact ⟨fun t => f.trans (G t),
    hG.comp (contMDiff_fst.prodMk (f.1.contMDiff.comp contMDiff_snd)), rfl, rfl⟩

/-- A marked diffeomorphism, as an oriented diffeomorphism: the marked points are forgotten. -/
def MarkedDiffeo.forget (f : MarkedDiffeo Y₁ Y₂) : OrientedDiffeo Y₁.surface Y₂.surface :=
  ⟨f.1, (isMarkedDiffeo_iff.1 f.2).1⟩

/-- An isotopy through marked diffeomorphisms is an isotopy. -/
theorem MarkedDiffeo.Isotopic.forget {f g : MarkedDiffeo Y₁ Y₂} (h : f.Isotopic g) :
    f.forget.Isotopic g.forget := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).forget, hF, rfl, rfl⟩

/-- The *isotopy classes* from `Y₁` to `Y₂`: the marked diffeomorphisms up to isotopy through marked
diffeomorphisms.  Without marked points they are those of `IsotopyClass`. -/
def MarkedClass (Y₁ Y₂ : MarkedExtendedSurface) : Type :=
  Quot (MarkedDiffeo.Isotopic (Y₁ := Y₁) (Y₂ := Y₂))

namespace MarkedClass

/-- The isotopy class of a marked diffeomorphism. -/
def mk (f : MarkedDiffeo Y₁ Y₂) : MarkedClass Y₁ Y₂ :=
  Quot.mk _ f

/-- The composite `d ∘ c` of two isotopy classes: the class of a diffeomorphism of `c` followed by
a diffeomorphism of `d`. -/
def comp (d : MarkedClass Y₂ Y₃) (c : MarkedClass Y₁ Y₂) : MarkedClass Y₁ Y₃ :=
  Quot.liftOn₂ d c (fun g f => mk (f.trans g)) (fun g _ _ h => Quot.sound (h.trans_right g))
    (fun _ _ f h => Quot.sound (h.trans_left f))

/-- The subspace of the first real cohomology of `Y₂` onto which the isotopy class `c` carries a
subspace `L` of that of `Y₁`, as in `IsotopyClass.push`: the marked points play no part. -/
def push (c : MarkedClass Y₁ Y₂) (L : Submodule ℝ (singularCohomologyB ℝ Y₁.surface.carrier ℝ 1)) :
    Submodule ℝ (singularCohomologyB ℝ Y₂.surface.carrier ℝ 1) :=
  Quot.liftOn c (fun f => (IsotopyClass.mk f.forget).push L) fun _ _ h =>
    congrArg (IsotopyClass.push · L) (Quot.sound h.forget)

/-- The intersection form of `Y₂` vanishes on the subspace onto which an isotopy class carries the
Lagrangian subspace of `Y₁`. -/
theorem intersectionForm_push_apply_eq_zero (c : MarkedClass Y₁ Y₂) :
    ∀ a ∈ c.push Y₁.lagrangian, ∀ b ∈ c.push Y₁.lagrangian, Y₂.intersectionForm a b = 0 := by
  induction c using Quot.ind with
  | mk f => exact Y₂.intersectionForm_push_apply_eq_zero (IsotopyClass.mk f.forget)

end MarkedClass

end FurtherNotions.MarkedExtendedSurface

/-! ### Extended morphisms -/

namespace BordismB

open FurtherNotions FurtherNotions.MarkedExtendedSurface

/-- The *extended morphisms* from the extended surface `Y₁` to the extended surface `Y₂`, with
coloured marked points: the pairs `(f, n)` of an isotopy class `f` of orientation-preserving
diffeomorphisms from the surface of `Y₁` to the surface of `Y₂` and an integer `n`.  The
diffeomorphisms carry the marked points of `Y₁`, with their directions and colours, onto those of
`Y₂`, and so does every stage of an isotopy.  The class `f` need not carry the Lagrangian subspace
of `Y₁` onto that of `Y₂`.

See more: andersen-ueno-rt-from-cft p.5
See more: gilmer-masbaum-integral-lattices-tqft p.25
Convention: closed surfaces, with a real Lagrangian subspace given by Poincaré dual classes; marked points have directions and colours, as for Gilmer and Masbaum, which the maps keep; isotopy is smooth; `(f, n)` is the mapping cylinder of `f` with weight `n`; the integer of Andersen and Ueno is `-n`. -/
def ExtendedMorphism (Y₁ Y₂ : MarkedExtendedSurface) : Type :=
  MarkedClass Y₁ Y₂ × ℤ

/-- The **composite of two extended morphisms** `(f₁, n₁) : (Y₁, L₁) → (Y₂, L₂)` and
`(f₂, n₂) : (Y₂, L₂) → (Y₃, L₃)` of extended surfaces: the extended morphism from `(Y₁, L₁)` to
`(Y₃, L₃)` with the composite class `f₂ f₁` and the integer

`n₂ + n₁ + σ((f₂ f₁)_* L₁, (f₂)_* L₂, L₃)`,

where `σ` is Wall's triple index, for the intersection form of `Y₃`, of three subspaces of the
first cohomology of `Y₃`: the Lagrangian subspace of `Y₁` carried by `f₂ f₁`, the Lagrangian
subspace of `Y₂` carried by `f₂`, and the Lagrangian subspace of `Y₃`.

The surfaces are oriented and have no marked points, and the maps preserve the orientations.  The
intersection form, and with it the index, changes its sign with the orientation of `Y₃`.

See more: standard textbooks
Convention: surfaces are closed, oriented and smooth; maps are orientation-preserving diffeomorphisms up to smooth isotopy; `f_* L` is a subspace of the real cohomology, by Poincaré duality, with the cup product form; `g` is `(f₂, n₂)` and `f` is `(f₁, n₁)`. -/
def ExtendedMorphism.comp {Y₁ Y₂ Y₃ : ExtendedSurface} (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂) : ExtendedMorphism Y₁ Y₃ :=
  (g.1.comp f.1,
    g.2 + f.2 + Y₃.wallIndex ((g.1.comp f.1).push Y₁.lagrangian) (g.1.push Y₂.lagrangian)
      Y₃.lagrangian (g.1.comp f.1).intersectionForm_push_apply_eq_zero
      g.1.intersectionForm_push_apply_eq_zero Y₃.intersectionForm_apply_eq_zero)

end BordismB
