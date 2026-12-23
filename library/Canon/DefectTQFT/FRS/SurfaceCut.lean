import Canon.DGGPR.CobordismOperations
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.RoundCap

/-!
# Cutting decorated surfaces along circles

A decorated surface is cut along circles and the holes are closed by hemispheres with one marked
point each.  The cylinder over the new surface in which, on top, the hemispheres are identified in
pairs is a cobordism back to the old surface, and the Lagrangian subspace is pulled back through
it.  A second cut, along the rims of the lower hemispheres, splits off spheres.

## Main definitions

* `FurtherTheory.FRSGluing.SurfaceCut E f ε U Γ`: `Γ` is `E` cut along the circles of `f`.
* `FurtherTheory.FRSGluing.TwiceCut E f ε U U' S H`: `S ⊔ H` is `E` cut twice.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (flipZ pole side)
open DefectTQFT.RoundSphere (S2 ofSpace)
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

/-- The height `z` of a point `(x, y, z)` of the round sphere. -/
def height (u : S2) : ℝ :=
  (spacePoint u).2.2

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of the round sphere. -/
def mirror (u : S2) : S2 :=
  ofSpace (flipZ (spacePoint u))

/-- The half-turn `(x, y, z) ↦ (-x, y, -z)` of the round sphere. -/
def halfTurn (u : S2) : S2 :=
  ofSpace (-(spacePoint u).1, (spacePoint u).2.1, -(spacePoint u).2.2)

/-- The round sphere above `z = -ε` (`upper = true`) or below `z = ε`. -/
def polarCap (ε : ℝ) (upper : Bool) : Set S2 :=
  {u | -ε < side upper * height u}

/-- The images of the equator under the maps `f i`. -/
def equators {ι X : Type} (f : ι → S2 → X) : Set X :=
  ⋃ i, f i '' {u | height u = 0}

/-- The map `g` of oriented surfaces is smooth at `x`, with invertible differential, and preserves
orientation there. -/
def IsOrientedAt {M N : ClosedOrientedManifold 2} (g : M.carrier → N.carrier)
    (x : M.carrier) : Prop :=
  ContMDiffAt (𝓡 2) (𝓡 2) ∞ g x ∧ M.orientation.PreservesAt N.orientation g x

/-- The decorated surface `Γ` has at `x` a marked point of this sign and colour, framed by a
positive multiple of `v`. -/
def HasMark {C : Type u} (Γ : DecoratedSurface C) (x : Γ.surface.carrier) (positive : Bool)
    (v : EuclideanSpace ℝ (Fin 2)) (U : C) : Prop :=
  ∃ m ∈ Γ.marks, m.pt = x ∧ m.positive = positive ∧ m.colour = U ∧
    ∃ c > (0 : ℝ), (m.vec : EuclideanSpace ℝ (Fin 2)) = c • v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The decorated surface `Γ` is `E` **cut along circles**, together with the cobordism from `Γ`
to `E`.  The maps `f i` embed the annulus `|z| < ε` of the round sphere disjointly in `E`.  The
images of the equator are removed; on each circle an upper hemisphere, with the point `(U i, +)` at
its pole, is glued where `f i` has `z < 0`, and a lower one, with `(U i, -)`, where it has `z > 0`.
The cobordism is the cylinder over `Γ` in which, on top, the two hemispheres of each circle are
identified by `z ↦ -z`; what is left of the top is `E`.  Its ribbons are vertical: the two over the
poles of a pair are one `U i`-ribbon through the identified discs.  The Lagrangian subspace of `Γ`
is that of `E` pulled back through the cobordism.

See more: ffrs-tft-construction-rcft p.11
See more: ffrs-tft-construction-rcft p.12
See more: ffrs-tft-construction-rcft p.13
Convention: any number of disjoint circles at once, the source's case being one; smooth collars, `0 < ε < 1`, no marked point on a circle; quotients given by maps of their pieces; outward normals, all 2-orientations being the source's reversed; `(U, +)` is `positive = false`, as in `Double`; germs become band normals, along `(0, 1, 0)`, up to positive multiples; weight `0`; subspaces in Poincaré dual form. -/
structure SurfaceCut (E : DecoratedSurface C) {ι : Type} (f : ι → S2 → E.surface.carrier) (ε : ℝ)
    (U : ι → C) (Γ : DecoratedSurface C) where
  /-- The width of the annuli is admissible. -/
  width : 0 < ε ∧ ε < 1
  /-- On the annuli the maps `f i` are smooth and preserve orientation. -/
  collar_oriented : ∀ i u, |height u| < ε →
    IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := E.surface) (f i) u
  /-- The annuli are embedded disjointly. -/
  collar_injective : ∀ i j u v, |height u| < ε → |height v| < ε → f i u = f j v → i = j ∧ u = v
  /-- The circles avoid the marked points. -/
  marks_notMem : ∀ m ∈ E.marks, m.pt ∉ equators f
  /-- The map of what is left of `E`. -/
  rest : E.surface.carrier → Γ.surface.carrier
  /-- The maps of the upper and lower hemispheres, continued over the annulus. -/
  cap : ι → Bool → S2 → Γ.surface.carrier
  /-- The rest is smooth and keeps its orientation. -/
  rest_oriented : ∀ x ∉ equators f, IsOrientedAt (M := E.surface) (N := Γ.surface) rest x
  /-- The rest is embedded. -/
  rest_injOn : InjOn rest (equators f)ᶜ
  /-- The caps are smooth and keep their orientation. -/
  cap_oriented : ∀ i b, ∀ u ∈ polarCap ε b,
    IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := Γ.surface) (cap i b) u
  /-- The caps are embedded disjointly. -/
  cap_injective : ∀ i j b c, ∀ u ∈ polarCap ε b, ∀ v ∈ polarCap ε c,
    cap i b u = cap j c v → i = j ∧ b = c ∧ u = v
  /-- A cap meets the rest exactly in its half of the annulus, through `f`. -/
  overlap : ∀ x ∉ equators f, ∀ i b, ∀ u ∈ polarCap ε b,
    rest x = cap i b u ↔ side b * height u < 0 ∧ x = f i u
  /-- The pieces cover the surface. -/
  cover : ∀ y, (∃ x ∉ equators f, rest x = y) ∨ ∃ i b, ∃ u ∈ polarCap ε b, cap i b u = y
  /-- The marked points of `E` are kept. -/
  marks_old : ∀ m ∈ E.marks,
    HasMark Γ (rest m.pt) m.positive (mfderiv (𝓡 2) (𝓡 2) rest m.pt m.vec) m.colour
  /-- The upper and lower poles carry the points `(U i, +)` and `(U i, -)`. -/
  marks_new : ∀ i b, HasMark Γ (cap i b (ofSpace (pole b))) (!b)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (cap i b ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) (U i)
  /-- There is no other marked point. -/
  marks_only : ∀ m ∈ Γ.marks, (∃ m' ∈ E.marks, m.pt = rest m'.pt) ∨
    ∃ i b, m.pt = cap i b (ofSpace (pole b))
  /-- The cobordism back to `E`. -/
  cobordism : DecoratedCobordism Γ E
  /-- The map of the cylinder over `Γ` onto it. -/
  proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → cobordism.toBordismB.carrier
  /-- It is continuous. -/
  proj_continuous : Continuous proj
  /-- It is onto. -/
  proj_surjective : Function.Surjective proj
  /-- It identifies just the mirror images on top in the two hemispheres of each circle. -/
  proj_eq_iff : ∀ a b, proj a = proj b ↔ a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧
    ∃ i u, 0 ≤ height u ∧ ((a.2 = cap i true u ∧ b.2 = cap i false (mirror u)) ∨
      (b.2 = cap i true u ∧ a.2 = cap i false (mirror u))))
  /-- Off the rims on top it is smooth and preserves the product orientation. -/
  proj_oriented : ∀ a, ((a.1 : ℝ) = 1 → ∀ i b u, height u = 0 → a.2 ≠ cap i b u) →
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ proj a ∧
      ((Orientation.icc 0 1).prod Γ.surface.orientation).PreservesAt
        cobordism.toBordismB.orientation proj a
  /-- The two sides of an identified disc fit smoothly. -/
  proj_across : ∀ i u, 0 < height u → ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
    (fun a : ℝ × S2 => proj (projIcc (0 : ℝ) 1 zero_le_one (1 - |a.1|),
      if a.1 < 0 then cap i false (mirror a.2) else cap i true a.2)) (0, u)
  /-- The incoming collar is that of the cylinder. -/
  proj_bottom : ∀ p, proj (cylinderInCollar _ p) = cobordism.toBordismB.inCollar p
  /-- What is left of the top is `E`. -/
  proj_top : ∀ x ∉ equators f,
    proj (⟨1, right_mem_Icc.2 zero_le_one⟩, rest x) = cobordism.toBordismB.outEnd x
  /-- Near the marked points of `E` the outgoing collar is that of the cylinder. -/
  proj_collar : ∀ m ∈ E.marks, ∀ᶠ p in 𝓝 (halfLineMk 0, m.pt),
    proj (cylinderOutCollar _ (p.1, rest p.2)) = cobordism.toBordismB.outCollar p
  /-- The ribbons are vertical, and cross the identified discs at their centres. -/
  ribbons : {z ∈ cobordism.graph.figure.1 |
      ∀ i, z.1 ≠ proj (⟨1, right_mem_Icc.2 zero_le_one⟩, cap i true (ofSpace (pole true)))} =
    (verticalFigure Γ fun t x => proj (projIcc (0 : ℝ) 1 zero_le_one t, x)).1
  /-- There are no coupons. -/
  coupons : cobordism.graph.figure.2 = ∅
  /-- The weight is `0`. -/
  weight : cobordism.weight = 0
  /-- The Lagrangian subspace is pulled back through the cobordism. -/
  lagrangian : Γ.lagrangian = cobordism.toBordismB.pullLagrangian E.lagrangian

/-- The decorated surface `S ⊔ H` is `E` **cut twice**: first along the circles of `f`, with
hemispheres coloured `U`, then along the rims of the lower hemispheres, turned by
`(x, y, z) ↦ (-x, y, -z)`, with hemispheres coloured `U'`.  So `S` is what is left of `E`, with the
points `(U i, +)` and `(U' i, +)` on its upper and lower hemispheres, and `H` consists of one round
sphere for each circle, with `(U' i, -)` at the north and `(U i, -)` at the south pole.

See more: ffrs-tft-construction-rcft p.13
See more: ffrs-tft-construction-rcft p.17
See more: ffrs-tft-construction-rcft p.16
Convention: any disjoint circles and any colours, the source's being one circle with `U_k` and `U_k̄`; the canonical isomorphism with `S ⊔ H` is built in: the second cut surface is this union, through the maps of its pieces; conventions of `SurfaceCut`. -/
structure TwiceCut (E : DecoratedSurface C) {ι : Type} (f : ι → S2 → E.surface.carrier) (ε : ℝ)
    (U U' : ι → C) (S H : DecoratedSurface C) where
  /-- The surface after the first cut. -/
  middle : DecoratedSurface C
  /-- The first cut. -/
  first : SurfaceCut E f ε U middle
  /-- The second cut. -/
  second : SurfaceCut middle (fun i u => first.cap i false (halfTurn u)) ε U' (S.sum H)
  /-- The map of what is left of `E`. -/
  rest : E.surface.carrier → S.surface.carrier
  /-- The maps of the upper and lower hemispheres of `S`, continued over the annulus. -/
  cap : ι → Bool → S2 → S.surface.carrier
  /-- The maps of the spheres. -/
  sphere : ι → S2 → H.surface.carrier
  /-- What is left of `E` lies in `S`. -/
  second_rest : ∀ x ∉ equators f, second.rest (first.rest x) = Sum.inl (rest x)
  /-- So do the upper hemispheres of the first cut. -/
  second_upper : ∀ i, ∀ u ∈ polarCap ε true,
    second.rest (first.cap i true u) = Sum.inl (cap i true u)
  /-- The upper hemispheres of the second cut are the lower ones of `S`. -/
  second_lower : ∀ i, ∀ u ∈ polarCap ε false,
    second.cap i true (halfTurn u) = Sum.inl (cap i false u)
  /-- The lower hemispheres of the first cut are the southern ones of the spheres. -/
  second_south : ∀ i u, height u < 0 →
    second.rest (first.cap i false u) = Sum.inr (sphere i u)
  /-- The lower hemispheres of the second cut are the northern ones. -/
  second_north : ∀ i u, -ε < height u →
    second.cap i false (halfTurn u) = Sum.inr (sphere i u)

end FurtherTheory.FRSGluing

end
