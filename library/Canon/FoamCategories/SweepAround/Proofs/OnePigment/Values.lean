/-
The signs of maps of movies with one pigment.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMaps
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.FloerLinks.Ball.MovieCore
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.FloerLinks.OnePigment.FlatValue
import Canon.Lemmas.FloerLinks.TangleMaps.RootPowers
import Canon.Lemmas.FurtherNotions.CobordismSign

/-!
# Signs of maps of movies with one pigment

With one pigment the elementary foam of a sphere has the value minus one.  A map of a movie, with
the sign of its cobordism, has the monochrome value in which twice the power of minus one is the
Euler characteristic of the cobordism with the growth of the circles of the oriented resolution and
of the writhe, as soon as the maps of the three kinds of events do; the powers add when cobordisms
are stacked, so movies presenting one cobordism then have one map.

## Main definitions

* `FloerLinks.OnePigment.HasSphereValue`: the value of a map for an Euler characteristic.
* `FloerLinks.OnePigment.HasEventValues`: events have the values of their cobordisms.

## Main results

* `FloerLinks.OnePigment.hasSphereValue_of_isMovieMap`: so do all movies.
* `FloerLinks.OnePigment.eq_of_isMovieMap`: and they have one map.
-/

noncomputable section

open GlFoam FoamCat Knot AlgebraicTopology
open FloerLinks.Monochrome FloerLinks.TangleMaps FurtherNotions.CobordismSign

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [CommRing k]

/-- The map is that of a chain map whose monochrome value is the power of the value of a sphere
of which twice the exponent is `χ` with the growth of circles and writhe. -/
def HasSphereValue (X Y : DrawnLink) (χ : ℤ)
    (f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram) : Prop :=
  ∃ (p d : ℤ) (F : GradedChainMap 1 X.diagram Y.diagram d), f = F.homologyMap k ∧
    2 * p = χ + (LocalMaps.rootLevel Y.diagram - LocalMaps.rootLevel X.diagram) ∧ IsRootNormal p F

/-- For one Euler characteristic there is one map. -/
theorem HasSphereValue.unique {X Y : DrawnLink} {χ : ℤ}
    {f g : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram} (hf : HasSphereValue X Y χ f)
    (hg : HasSphereValue X Y χ g) : f = g := by
  obtain ⟨p, d, F, rfl, hp, hF⟩ := hf
  obtain ⟨q, e, G, rfl, hq, hG⟩ := hg
  obtain rfl : p = q := by omega
  exact homologyMap_eq_of_monochromeValue_eq k X.uncoloured Y.uncoloured
    ((hF X.uncoloured 0).trans (hG X.uncoloured 0).symm)

/-- Composites add the Euler characteristics. -/
theorem HasSphereValue.comp {X Y Z : DrawnLink} {χ χ' : ℤ}
    {f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram}
    {g : KhR 1 k Y.diagram →ₗ[k] KhR 1 k Z.diagram} (hf : HasSphereValue X Y χ f)
    (hg : HasSphereValue Y Z χ' g) : HasSphereValue X Z (χ + χ') (g.comp f) := by
  obtain ⟨p, d, F, rfl, hp, hF⟩ := hf
  obtain ⟨q, e, G, rfl, hq, hG⟩ := hg
  exact ⟨p + q, d + e, FoamKom.compose F G, (FoamKom.homologyMap_compose F G).symm, by omega,
    (isRootBalanced_of_isRootNormal hF).compose_isRootNormal Y.uncoloured Z.uncoloured hG⟩

/-- Planar isotopies, moves and flat pieces, with the signs of their cobordisms, have the values of
their cobordisms. -/
def HasEventValues (k : Type) [CommRing k] : Prop :=
  ∀ (X Y : DrawnLink) (E : LinkCobordism X.link Y.link)
    (f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram),
    IsPlanarEvent 1 k X Y E f ∨ IsMoveEvent 1 k X Y E f ∨ IsFlatEvent 1 k X Y E f →
      HasSphereValue X Y (eulerCharacteristic E.surface) (sign E • f)

/-- The map of a movie, with the sign of the cobordism, has the value of the cobordism. -/
theorem hasSphereValue_of_isMovieMap (hev : HasEventValues k) {X Y : DrawnLink}
    {S : LinkCobordism X.link Y.link} {f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram}
    (h : IsMovieMap 1 k X Y S f) :
    HasSphereValue X Y (eulerCharacteristic S.surface) (sign S • f) := by
  induction h with
  | @event X Y E S f he hiso =>
    rw [LinkCobordism.eulerCharacteristic_congr hiso, sign_congr hiso]
    exact hev X Y E f he
  | @comp X Y Z S₁ S₂ S f g _ _ hiso ih₁ ih₂ =>
    rw [LinkCobordism.eulerCharacteristic_congr hiso, sign_congr hiso, sign_stack,
      LinkCobordism.eulerCharacteristic_surface_stack, ← smul_comp_smul]
    exact ih₁.comp ih₂

/-- Movies presenting one cobordism have one map. -/
theorem eq_of_isMovieMap (hev : HasEventValues k) {X Y : DrawnLink}
    {S : LinkCobordism X.link Y.link} {f g : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram}
    (hf : IsMovieMap 1 k X Y S f) (hg : IsMovieMap 1 k X Y S g) : f = g :=
  smul_left_cancel (sign S)
    ((hasSphereValue_of_isMovieMap hev hf).unique (hasSphereValue_of_isMovieMap hev hg))

end FloerLinks.OnePigment

end
