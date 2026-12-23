/-
Link homologies for links in 3-spheres that extend Khovanov–Rozansky homology.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.FurtherTheorems.LinksInSpheres.Category

/-!
# Extensions of Khovanov–Rozansky homology to links in 3-spheres

Inverse stereographic projection puts the links of `ℝ³` in the unit sphere of `ℝ⁴` and their
cobordisms in its product with the segment.  A link homology for links in 3-spheres extends
Khovanov–Rozansky homology if it agrees with it on them.  As Khovanov–Rozansky homology has maps of
all oriented link cobordisms, framed or not, so has the link homology then.

## Main definitions

* `FurtherTheorems.LinksInSpheres.ofSphereLink K`: a link of the unit sphere as a link in a 3-sphere.
* `FurtherTheorems.LinksInSpheres.OrientedCobordism.IsEuclidean C S`: a cobordism of `ℝ³ × [0, 1]` in
  `S³ × [0, 1]`.
* `FurtherTheorems.LinksInSpheres.IsOrientedExtension F T`: the maps `T` of all oriented link
  cobordisms extend those of the link homology `F`.
* `FurtherTheorems.LinksInSpheres.ExtendsKhR N F`: `F` extends Khovanov–Rozansky homology.
-/

open scoped Manifold ContDiff DirectSum
open BordismB CategoryTheory FoamCat Lasagna Metric

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- A framed oriented link of the unit sphere of `ℝ⁴` as a link in a 3-sphere.  The sphere has its
standard orientation. -/
def ofSphereLink (K : SphereLink) : LinkInSphere where
  sphere :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
  isSphere' := ⟨Diffeomorph.refl _ _ _⟩
  link := K

/-- The cobordism `C` between links in 3-spheres is the link cobordism `S` of `ℝ³ × [0, 1]`: in
product coordinates on its 4-manifold that are the identity at both ends, its surface is the image
of `S` under inverse stereographic projection.

The boundary of `S` is its lower link minus the upper one, that of the surface of `C` is the upper
link minus the lower one; so a positive basis of the surface of `C` is, reversed, positive for
`S`. -/
def OrientedCobordism.IsEuclidean {K K' : SphereLink}
    (C : OrientedCobordism (ofSphereLink K) (ofSphereLink K')) {n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} (S : Knot.LinkCobordism L L') : Prop :=
  ∃ e : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯
      (Set.Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (∀ x, e (C.space.inCollar (Manifold.halfLineMk 0, x)) = (0, x)) ∧
    (∀ x, e (C.space.outCollar (Manifold.halfLineMk 0, x)) = (1, x)) ∧
    (∀ w, w ∈ C.surface.carrier ↔ ∃ x, Knot.stereoInv x = foot e w ∧ (x, height e w) ∈ S.carrier) ∧
    ∀ p ∈ C.surface.frames, ∀ q q' : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot e) p.1 = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv q →
      tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot e) p.2 = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv q' →
      0 < Knot.wedge (S.coframe (q.proj, height e p.1.proj))
        (q'.2, mvfderiv (𝓡∂ (3 + 1)) (height e) p.2.proj p.2.2)
        (q.2, mvfderiv (𝓡∂ (3 + 1)) (height e) p.1.proj p.1.2)

/-- The maps `T` of all oriented link cobordisms, framed or not, extend those of the link homology
`F`, which are maps of framed ones.

* The map of a gluing is the composite of the two maps.
* The map of a framed link cobordism is that of `F`, for every framing.

So isotopic cobordisms have the same map: each is glued from the other and a cylinder. -/
def IsOrientedExtension (F : LinkHomology)
    (T : ∀ X Y : LinkInSphere, OrientedCobordism X Y → (F.obj X ⟶ F.obj Y)) : Prop :=
  (∀ (X Y Z : LinkInSphere) (C₁ : OrientedCobordism X Y) (C₂ : OrientedCobordism Y Z)
    (C : OrientedCobordism X Z) (j₁ : C₁.space.carrier → C.space.carrier)
    (j₂ : C₂.space.carrier → C.space.carrier), C₁.IsGluingBy C₂ C j₁ j₂ →
      T X Z C = T X Y C₁ ≫ T Y Z C₂) ∧
  ∀ (X Y : LinkInSphere) (C : Cobordism X Y), T X Y C.toOrientedCobordism = F.map (Hom.mk C)

/-- The link homology `F` for links in 3-spheres extends the Khovanov–Rozansky homology `KhR_N` of
links of `ℝ³`, with integral coefficients: it agrees with it, together with its maps of cobordisms,
on the links of `ℝ³`, the unit sphere of `ℝ⁴` without a point.

* The maps of `F` extend to all oriented link cobordisms, framed or not, as `KhR_N` has maps of all
  of them.
* For each drawn link `X` the group of `F` at the link is isomorphic to `KhR_N` of the diagram, with
  its bigrading.
* For each link cobordism `S` of `ℝ³ × [0, 1]` between drawn links these isomorphisms turn the map
  of `S` in 3-spheres into the map of `S` on `KhR_N`.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
Convention: `ℝ³` lies in the sphere by inverse stereographic projection; drawn links have the blackboard framing; the q-degree is the framed one of p.11, that of `KhR.part` less `(N - 1)` times the writhe. -/
def ExtendsKhR (N : ℕ) (F : LinkHomology) : Prop :=
  ∃ T : ∀ X Y : LinkInSphere, OrientedCobordism X Y → (F.obj X ⟶ F.obj Y), IsOrientedExtension F T ∧
  ∃ e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      ((⨁ p, (F.obj (ofSphereLink K)).part p) ≃ₗ[ℤ] KhR N ℤ X.diagram),
    (∀ (X : DrawnLink) (K : SphereLink) (hK : IsVerticalLink K X.link) (p : ℤ × ℤ)
      (x : (F.obj (ofSphereLink K)).part p),
      e X K hK (DirectSum.lof ℤ (ℤ × ℤ) (fun p => (F.obj (ofSphereLink K)).part p) p x) ∈
        LinearMap.range (KhR.of N ℤ X.diagram p.1 (p.2 + KhR.shift N X.diagram))) ∧
    ∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalLink K X.link)
      (hK' : IsVerticalLink K' Y.link) (S : Knot.LinkCobordism X.link Y.link)
      (C : OrientedCobordism (ofSphereLink K) (ofSphereLink K')), C.IsEuclidean S →
      ∀ f : KhR N ℤ X.diagram →ₗ[ℤ] KhR N ℤ Y.diagram, IsMovieMap N ℤ X Y S f ↔
        ∀ x, f (e X K hK x) = e Y K' hK' ((T _ _ C).toLinearMap x)

end FurtherTheorems.LinksInSpheres

end
