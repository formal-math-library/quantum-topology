/-
Spin surfaces and spin bordisms, plain and with Walker's extension data.
-/
import Canon.Bordism.Extended
import Canon.Bordism.Cylinder
import Canon.Manifold.GeneralisedSpinStructure
import Canon.Manifold.RigidSpinStructure

/-!
# Spin surfaces and spin bordisms

An object of the spin bordism category is a closed oriented surface with a spin structure, taken
in rigid form.  A spin structure on a bordism restricts to the two ends along the collars: to a
frame of an end one adjoins the unit vector of the collar, pointing into the bordism at the
incoming end and out of it at the outgoing one, so that the frame is positive.  A spin bordism is
a bordism with a spin structure whose restrictions are those of the two surfaces, exactly and not
only up to isomorphism; this is what makes gluing of spin structures well defined.

A theory on this category is functorial only up to scalars.  To state functoriality exactly the
last part of the file adds Walker's data: a Lagrangian subspace on a surface and an integer, the
weight, on a bordism.

## Main definitions

* `BordismB.IsEndFrame W c s p p'`: the frame `p'` of `W` is made of the frame `p` of an end.
* `BordismB.IsSpinRestriction W c s q σ`: `q` restricts to `σ` on an end.
* `BordismB.SpinSurface`, `BordismB.SpinBordism S T`: spin surfaces and spin bordisms.
* `BordismB.SpinSurface.IsSum S S' σ`: `σ` is the disjoint union of the two spin structures, on
  surfaces that carry Walker's data, where the disjoint union is used; the data are ignored.
* `BordismB.SpinBordism.IsGluing W₁ W₂ X j₁ j₂`: gluings of spin bordisms.
* `BordismB.IsProductSpin σ q`: the product spin structure on a cylinder.
* `BordismB.SpinBordism.IsCylinder W`, `BordismB.SpinBordism.IsMappingCylinder W f hf`: product
  cylinders and mapping cylinders.
* `BordismB.SpinBordism.IsSpinManifold X σ`: a closed spin bordism is a given spin manifold, by
  some diffeomorphism `Φ` with `BordismB.SpinBordism.IsSpinManifoldAlong X σ Φ`.
* `BordismB.ExtendedSpinSurface`, `BordismB.ExtendedSpinBordism S T`: the same with a Lagrangian
  subspace and a weight; `toSpinSurface` and `toSpinBordism` forget them,
  `BordismB.ExtendedSpinBordism.ofSpinBordism W n` adds a weight.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace BordismB

section Ends

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The positively oriented frame `p'` of the bordism `W` is made of the frame `p` of the closed
manifold `P` by means of the collar `c` of an end: it is based at the point `c (0, x)`, where
`x` is the base point of `p`; its first vector is the image of `s` times the unit vector of the
half line, and the others are the images of the vectors of `p` under `x ↦ c (0, x)`.  One takes
`s = 1` at an incoming end and `s = -1` at an outgoing end. -/
def IsEndFrame (W : BordismB M N) (c : EuclideanHalfSpace 1 × P.carrier → W.carrier) (s : ℝ)
    (p : Manifold.OrientedFrameBundle P.orientation)
    (p' : Manifold.OrientedFrameBundle W.orientation) : Prop :=
  p'.1.1 = c (Manifold.halfLineMk 0, p.1.1) ∧
    p'.1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0) =
      tangentMap (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => c (t, p.1.1))
        ⟨Manifold.halfLineMk 0, (s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))⟩ ∧
    ∀ i : Fin m, p'.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i.succ) =
      tangentMap (𝓡 m) (𝓡∂ (m + 1)) (fun x => c (Manifold.halfLineMk 0, x))
        (p.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i))

/-- The frames of the bordism `W` made of the frames of its two ends. -/
def endFrames (W : BordismB M N) : Set (Manifold.OrientedFrameBundle W.orientation) :=
  {p' | (∃ p, W.IsEndFrame W.inCollar 1 p p') ∨ ∃ p, W.IsEndFrame W.outCollar (-1) p p'}

/-- The spin structure `q` of the bordism `W` restricts to the spin structure `σ` of `P` on the
end with collar `c` and sign `s`: along every path of frames of `P`, the transport of `σ` is the
transport of `q` along the path of the frames made of them. -/
def IsSpinRestriction (W : BordismB M N) (c : EuclideanHalfSpace 1 × P.carrier → W.carrier)
    (s : ℝ) (q : Manifold.RigidSpinStructure W.orientation)
    (σ : Manifold.RigidSpinStructure P.orientation) : Prop :=
  ∀ (p₁ p₂ : Manifold.OrientedFrameBundle P.orientation) (γ : Path p₁ p₂),
    ∃ (p₁' p₂' : Manifold.OrientedFrameBundle W.orientation) (γ' : Path p₁' p₂'),
      (∀ t, W.IsEndFrame c s (γ t) (γ' t)) ∧ q.toFun γ' = σ.toFun γ

end Ends

/-- A **spin surface**, an object `(Y, σ)` of the spin bordism category: a closed oriented
surface with a spin structure.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the surface is closed, possibly disconnected or empty; the spin structure is a lift of the frame bundle given by its transport along paths of oriented frames (`Manifold.RigidSpinStructure`). -/
structure SpinSurface where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The spin structure. -/
  spin : Manifold.RigidSpinStructure surface.orientation

namespace SpinSurface

/-- The empty spin surface: the surface without points, with its one spin structure.  It is the
monoidal unit of the spin bordism category.

See more: rowell-wang-math-tqc p.42
See more: ohtsuki-problems-invariants p.123
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the unit for disjoint union; without points there are no paths of frames, so there is no choice of spin structure. -/
def empty : SpinSurface where
  surface := ClosedOrientedManifold.empty 2
  spin :=
    haveI : IsEmpty (ClosedOrientedManifold.empty 2).carrier :=
      ExtendedSurface.isEmpty_surface_empty
    Manifold.RigidSpinStructure.ofIsEmpty (ClosedOrientedManifold.empty 2).orientation

end SpinSurface

/-- A **spin bordism** from the spin surface `S` to the spin surface `T`, a representative of a
morphism of the spin bordism category: a compact oriented 3-manifold with collars of its two
ends and a spin structure whose restrictions to the ends are those of `S` and `T`.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: a representative, not yet taken up to diffeomorphism; inward normal first at the incoming end, outward normal first at the outgoing one; restrictions are equalities of transports, so the spin structure is relative to the boundary. -/
structure SpinBordism (S T : SpinSurface) where
  /-- The bordism. -/
  toBordismB : BordismB S.surface T.surface
  /-- The spin structure. -/
  spin : Manifold.RigidSpinStructure toBordismB.orientation
  /-- The restriction to the incoming end. -/
  restricts_in : toBordismB.IsSpinRestriction toBordismB.inCollar 1 spin S.spin
  /-- The restriction to the outgoing end. -/
  restricts_out : toBordismB.IsSpinRestriction toBordismB.outCollar (-1) spin T.spin

namespace SpinBordism

/-- The maps `j₁` and `j₂` make the spin bordism `X` a **gluing** of `W₁` and `W₂`: a gluing of
bordisms in which the spin structure of `X` pulls back to those of `W₁` and `W₂`, by isomorphisms
that are the identity over the frames of their ends.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: composition, as a relation between representatives; fixing the frames of the middle surface too makes the glued spin structure unique up to isomorphism relative to the boundary. -/
def IsGluing {S S' S'' : SpinSurface} (W₁ : SpinBordism S S') (W₂ : SpinBordism S' S'')
    (X : SpinBordism S S'') (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier) : Prop :=
  BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂ ∧
    W₁.spin.IsPullback j₁ X.spin W₁.toBordismB.endFrames ∧
    W₂.spin.IsPullback j₂ X.spin W₂.toBordismB.endFrames

end SpinBordism

/-- The spin structure `q` on the cylinder over the closed manifold `M` is the product of the spin
structure `σ` of `M` and the segment: on a path of frames whose first vector is the unit vector
of the segment, the others being tangent to the slices, its transport is that of `σ` along the
projected path of frames of `M`.

See more: rowell-wang-math-tqc p.42
Convention: the spin structure of the identity bordism; the unit vector of the segment comes first, as in the orientation of the cylinder, so both restrictions are `σ`. -/
def IsProductSpin {m : ℕ} {M : ClosedOrientedManifold m}
    (σ : Manifold.RigidSpinStructure M.orientation)
    (q : Manifold.RigidSpinStructure (cylinder M).orientation) : Prop :=
  ∀ (p₁' p₂' : Manifold.OrientedFrameBundle (cylinder M).orientation) (γ' : Path p₁' p₂')
    (p₁ p₂ : Manifold.OrientedFrameBundle M.orientation) (γ : Path p₁ p₂),
    (∀ t, (cylinderDiffeomorph M (γ' t).1.1).2 = (γ t).1.1 ∧
      (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ))
        ((γ' t).1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0))).2 = (1 : ℝ) ∧
      (tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2)
        ((γ' t).1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0))).2 =
          (0 : EuclideanSpace ℝ (Fin m)) ∧
      ∀ i : Fin m,
        (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ))
          ((γ' t).1.2 (Fin.cast finrank_euclideanSpace_fin.symm i.succ))).2 = (0 : ℝ) ∧
        tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2)
          ((γ' t).1.2 (Fin.cast finrank_euclideanSpace_fin.symm i.succ)) =
          (γ t).1.2 (Fin.cast finrank_euclideanSpace_fin.symm i)) →
    q.toFun γ' = σ.toFun γ

namespace SpinBordism

/-- The spin bordism `W` from `S` to itself is a **product cylinder** over `S`, a representative
of the identity morphism: the cylinder with the product spin structure.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the identity of the spin bordism category, as a predicate; any two such spin structures differ by an isomorphism relative to the ends. -/
def IsCylinder {S : SpinSurface} (W : SpinBordism S S) : Prop :=
  ∃ (q : Manifold.RigidSpinStructure (BordismB.cylinder S.surface).orientation),
    ∃ h₀ h₁, IsProductSpin S.spin q ∧ W = ⟨BordismB.cylinder S.surface, q, h₀, h₁⟩

/-- The spin bordism `W` from `S` to `T` is a **mapping cylinder** of the orientation-preserving
diffeomorphism `f` from the surface of `S` onto that of `T`: the cylinder over `T`, its incoming
end parametrised by `f`, with a spin structure isomorphic to the product one.  So `f` carries the
spin structure of `S` to one isomorphic to that of `T`; the structure on the cylinder records the
isomorphism, as it restricts exactly at both ends.

See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the morphism of a spin diffeomorphism, which is `f` with an isomorphism of spin structures over it; each such lift of `f` gives a mapping cylinder, so one exists exactly when `f` preserves spin structures up to isomorphism; the incoming end is the one twisted by `f`. -/
def IsMappingCylinder {S T : SpinSurface} (W : SpinBordism S T)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) : Prop :=
  ∃ (q₀ q : Manifold.RigidSpinStructure (BordismB.cylinder T.surface).orientation),
    ∃ h₀ h₁, IsProductSpin T.spin q₀ ∧
      q₀.IsPullback id q ∅ ∧
      W = ⟨(BordismB.cylinder T.surface).relabelIn f hf, q, h₀, h₁⟩

/-- The orientation-preserving diffeomorphism `Φ` of the connected manifold `M` onto that of the
closed spin bordism `X` pulls the spin structure of `X` back to the class `σ`. -/
def IsSpinManifoldAlong (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    [ConnectedSpace X.toBordismB.carrier]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier) : Prop :=
  ∃ p₁ : Manifold.OrientedFrameBundle X.toBordismB.orientation,
    o.Preserves X.toBordismB.orientation Φ ∧
      Manifold.GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ Φ
        (X.spin.spinStructure p₁)

/-- The spin bordism `X` from the empty spin surface to itself **is the closed connected spin
manifold** `(M, σ)`: an orientation-preserving diffeomorphism of `M` onto the manifold of `X`
pulls the spin structure of `X` back to `σ`.

See more: ohtsuki-problems-invariants p.123
See more: rowell-wang-math-tqc p.42
Convention: closed connected spin manifolds `(M, σ)` are read as morphisms from the empty surface to itself; this says when such a morphism is one. The class `σ` fixes the spin structure of `X` up to isomorphism only. -/
def IsSpinManifold (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀) : Prop :=
  ∃ (_ : ConnectedSpace X.toBordismB.carrier)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier),
    X.IsSpinManifoldAlong σ Φ

end SpinBordism

/-! ### Walker's extension data -/

/-- An **extended spin surface**: an object of the category of spin bordisms with extension data,
in the form that Walker gives to these data, a closed oriented surface with a spin structure and
a Lagrangian subspace of its first real cohomology.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: an object carries a p₁-structure besides the spin structure, taken as Walker's Lagrangian, as in `BordismB.ExtendedSurface`, so it is more than a spin surface, and Walker's extension is not a tangential structure; rigid spin structures; possibly disconnected or empty. -/
structure ExtendedSpinSurface where
  /-- The extended surface. -/
  toExtendedSurface : ExtendedSurface
  /-- The spin structure. -/
  spin : Manifold.RigidSpinStructure toExtendedSurface.surface.orientation

namespace ExtendedSpinSurface

/-- The spin surface, the Lagrangian subspace forgotten. -/
def toSpinSurface (S : ExtendedSpinSurface) : SpinSurface :=
  ⟨S.toExtendedSurface.surface, S.spin⟩

/-- The empty extended spin surface: the empty extended surface with its one spin structure, the
monoidal unit of the category with extension data.

See more: rowell-wang-math-tqc p.42
See more: freed-teleman-gapped-boundary-3d p.3
See more: schommer-pries-invertible-tft p.61
Convention: the unit for disjoint union; its Lagrangian subspace is zero, as its cohomology is. -/
def empty : ExtendedSpinSurface :=
  ⟨ExtendedSurface.empty, SpinSurface.empty.spin⟩

end ExtendedSpinSurface

/-- For two objects `S`, `S'` of the category with extension data, the spin structure `σ` on the
disjoint union of their surfaces is the union of their spin structures: it pulls back to them
exactly along the two inclusions.  With the disjoint union of the extended surfaces it makes up
the monoidal product of these objects.  The Lagrangian subspaces do not enter the condition, and
every spin surface has one, so on the spin surfaces underneath it is their disjoint union.

See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
Convention: the arguments are extended spin surfaces, which carry a Lagrangian besides the source's `(Y, σ)`; it is ignored here, and every spin surface has one; this is the monoidal product used on the category with Walker's data, as a predicate; pull-backs are equal transports, so `σ` is unique. -/
def SpinSurface.IsSum (S S' : ExtendedSpinSurface)
    (σ : Manifold.RigidSpinStructure
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation) : Prop :=
  S.spin.IsPullback (M' := (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier)
      Sum.inl σ Set.univ ∧
    S'.spin.IsPullback (M' := (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier)
      Sum.inr σ Set.univ

/-- An **extended spin bordism**, a representative of a morphism between extended spin surfaces:
a bordism with an integer weight and a spin structure that restricts to those of the two ends.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: a morphism carries a p₁-structure besides the spin structure, taken as Walker's weight, extra data over a spin bordism; a representative, not up to diffeomorphism; inward normal first at the incoming end, outward at the outgoing one; restrictions are equal transports, relative to the boundary. -/
structure ExtendedSpinBordism (S T : ExtendedSpinSurface) where
  /-- The extended bordism. -/
  toExtendedBordismB : ExtendedBordismB S.toExtendedSurface T.toExtendedSurface
  /-- The spin structure. -/
  spin : Manifold.RigidSpinStructure toExtendedBordismB.toBordismB.orientation
  /-- The restriction to the incoming end. -/
  restricts_in : toExtendedBordismB.toBordismB.IsSpinRestriction
    toExtendedBordismB.toBordismB.inCollar 1 spin S.spin
  /-- The restriction to the outgoing end. -/
  restricts_out : toExtendedBordismB.toBordismB.IsSpinRestriction
    toExtendedBordismB.toBordismB.outCollar (-1) spin T.spin

namespace ExtendedSpinBordism

variable {S T : ExtendedSpinSurface}

/-- The spin bordism, the weight forgotten. -/
def toSpinBordism (W : ExtendedSpinBordism S T) :
    SpinBordism S.toSpinSurface T.toSpinSurface :=
  ⟨W.toExtendedBordismB.toBordismB, W.spin, W.restricts_in, W.restricts_out⟩

/-- A spin bordism between the spin surfaces of `S` and `T`, given the weight `n`. -/
def ofSpinBordism (W : SpinBordism S.toSpinSurface T.toSpinSurface)
    (n : ℤ) : ExtendedSpinBordism S T :=
  ⟨⟨W.toBordismB, n⟩, W.spin, W.restricts_in, W.restricts_out⟩

/-- The maps `j₁` and `j₂` make `X` a gluing of `W₁` and `W₂`: a gluing of extended bordisms, so
with weights that add up to Walker's correction, in which the spin structure of `X` pulls back to
those of `W₁` and `W₂`, by isomorphisms that are the identity over the frames of their ends.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: composition in the category with p1-structures in Walker's form, so weights add with the Maslov correction; a relation between representatives; fixing the frames of the middle surface too makes the glued spin structure unique up to isomorphism relative to the boundary. -/
def IsGluing {S S' S'' : ExtendedSpinSurface} (W₁ : ExtendedSpinBordism S S')
    (W₂ : ExtendedSpinBordism S' S'') (X : ExtendedSpinBordism S S'')
    (j₁ : W₁.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier)
    (j₂ : W₂.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier) :
    Prop :=
  W₁.toExtendedBordismB.IsGluing W₂.toExtendedBordismB X.toExtendedBordismB j₁ j₂ ∧
    W₁.spin.IsPullback j₁ X.spin W₁.toExtendedBordismB.toBordismB.endFrames ∧
    W₂.spin.IsPullback j₂ X.spin W₂.toExtendedBordismB.toBordismB.endFrames

/-- The product cylinder of weight `0` over `S`, a representative of the identity morphism of
`S`: the spin bordism without its weight is a product cylinder.

See more: Gunningham, Spin Hurwitz numbers and topological quantum field theory, arXiv:1201.1273,
Definition 1.22 and Section 2; Freed, Bordism: old and new, Lecture 9, Definition 9.19 (after
Blanchet and Masbaum, 1996)
See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the identity of the category with p1-structures in Walker's form has weight `0`: gluing it on adds nothing to a weight; the spin structure is that of `BordismB.SpinBordism.IsCylinder`. -/
def IsCylinder {S : ExtendedSpinSurface} (W : ExtendedSpinBordism S S) : Prop :=
  W.toExtendedBordismB.weight = 0 ∧ W.toSpinBordism.IsCylinder

/-- A product cylinder is the cylinder of weight `0` over the extended surface, with a product
spin structure. -/
theorem isCylinder_iff {S : ExtendedSpinSurface} {W : ExtendedSpinBordism S S} :
    W.IsCylinder ↔
      ∃ q : Manifold.RigidSpinStructure (BordismB.cylinder S.toExtendedSurface.surface).orientation,
        ∃ h₀ h₁, IsProductSpin S.spin q ∧
          W = ⟨ExtendedBordismB.cylinder S.toExtendedSurface.surface
            S.toExtendedSurface.isLagrangian S.toExtendedSurface.isLagrangian, q, h₀, h₁⟩ := by
  constructor
  · obtain ⟨⟨B, n⟩, p, g₀, g₁⟩ := W
    rintro ⟨hn, q, h₀, h₁, hq, hW⟩
    cases hn
    cases hW
    exact ⟨p, g₀, g₁, hq, rfl⟩
  · rintro ⟨q, h₀, h₁, hq, rfl⟩
    exact ⟨rfl, q, h₀, h₁, hq, rfl⟩

/-- The mapping cylinder of weight `0` of a diffeomorphism `f` that carries the spin structure of
`S` exactly to that of `T`, with the product spin structure.  The canonical diffeomorphisms of
disjoint unions are of this kind, and exactness picks the lift that is the identity.

See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the morphism of a diffeomorphism, used for the canonical maps of disjoint unions, of weight `0`; the incoming end is twisted by `f`; `f` carries the spin structure exactly, the lift being the identity (by an isomorphism: `SpinBordism.IsMappingCylinder`); it need not respect the Lagrangians. -/
def IsMappingCylinder {S T : ExtendedSpinSurface} (W : ExtendedSpinBordism S T)
    (f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hf : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation
      f) : Prop :=
  ∃ (q : Manifold.RigidSpinStructure
      (ExtendedBordismB.mappingCylinder f hf).toBordismB.orientation),
    ∃ h₀ h₁, IsProductSpin T.spin q ∧
      W = ⟨ExtendedBordismB.mappingCylinder f hf, q, h₀, h₁⟩

end ExtendedSpinBordism

end BordismB
