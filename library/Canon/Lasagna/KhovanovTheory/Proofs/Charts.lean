/-
Khovanov homology of links of space, read in charts.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Lasagna.KhovanovTheory.Proofs.IntegralFunctor
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory

/-!
# Khovanov homology of links in space

Every link of space is carried by a track to a drawn link.  The Khovanov groups of these drawn
links, extended to a field, with the maps of the cobordisms carried along the tracks, do not
depend on these choices up to canonical isomorphisms.

## Main definitions

* `Lasagna.GlTwo.Chart`: a track from a link to a drawn one.
* `Lasagna.GlTwo.Chart.value`: the map of a cobordism read in two charts.
-/

noncomputable section

open CategoryTheory
open scoped Manifold TensorProduct

namespace Lasagna.GlTwo

/-- A track from a link of space to a drawn link. -/
structure Chart (L : SpaceLink) where
  /-- The drawn link. -/
  record : DrawnRecord
  /-- The cobordism to it. -/
  track : Knot.LinkCobordism L.2 record.link
  /-- It is a track. -/
  isTrack' : track.IsTrack

/-- Every link of space has a chart. -/
theorem Chart.nonempty (L : SpaceLink) : Nonempty (Chart L) :=
  let ⟨D⟩ := ClarkMorrisonWalker.nonempty_diagramChoice L.2
  ⟨⟨⟨D.diagram, D.frame, D.showsFrame⟩, D.track, D.track_isTrack⟩⟩

/-- The chart chosen for a link. -/
def chart (L : SpaceLink) : Chart L :=
  Classical.choice (Chart.nonempty L)

namespace Chart

variable (so : StateOrders) {L M N : SpaceLink} (c : Chart L) (d : Chart M) (e : Chart N)

/-- A cobordism read in two charts. -/
abbrev carried (S : Knot.LinkCobordism L.2 M.2) :
    Knot.LinkCobordism c.record.link d.record.link :=
  c.track.reverse.stack (S.stack d.track)

/-- The class of a carried cobordism. -/
theorem toHom_carried (S : Knot.LinkCobordism L.2 M.2) :
    (c.carried d S).toCollared.toHom =
      c.track.reverse.toCollared.toHom ≫ S.toCollared.toHom ≫ d.track.toCollared.toHom := by
  rw [carried, Knot.LinkCobordism.toHom_toCollared_stack,
    Knot.LinkCobordism.toHom_toCollared_stack]

/-- The map of a cobordism read in two charts. -/
def value (S : Knot.LinkCobordism L.2 M.2) (r : ℤ) :
    khTotal so c.record.diagram r →ₗ[ℤ] khTotal so d.record.diagram r :=
  DrawnRecord.value so c.record d.record (c.carried d S) r

/-- Isotopic cobordisms have one map. -/
theorem value_isotopic {S S' : Knot.LinkCobordism L.2 M.2} (h : S.IsotopicB S') :
    c.value so d S = c.value so d S' :=
  DrawnRecord.value_eq_of_toHom so (by
    rw [toHom_carried, toHom_carried, Knot.LinkCobordism.toHom_toCollared_eq h])

/-- A stack has the composite of the maps. -/
theorem value_stack (S : Knot.LinkCobordism L.2 M.2) (T : Knot.LinkCobordism M.2 N.2) (r : ℤ) :
    c.value so e (S.stack T) r = d.value so e T r ∘ₗ c.value so d S r := by
  refine (congrFun (DrawnRecord.value_eq_of_toHom so ?_) r).trans
    (DrawnRecord.value_stack so (c.carried d S) (d.carried e T) r)
  simp only [carried, Knot.LinkCobordism.toHom_toCollared_stack, Category.assoc]
  rw [← Category.assoc d.track.toCollared.toHom, d.isTrack'.toHom_comp_reverse, Category.id_comp]

/-- A product has the identity. -/
theorem value_cylinder (r : ℤ) :
    c.value so c (Knot.LinkCobordism.cylinder L.2) r = LinearMap.id := by
  refine (congrFun (DrawnRecord.value_eq_of_toHom so ?_) r).trans
    (DrawnRecord.value_cylinder so r)
  rw [toHom_carried, Knot.LinkCobordism.toHom_cylinder, Category.id_comp,
    c.isTrack'.toHom_reverse_comp, Knot.LinkCobordism.toHom_cylinder]

/-- A cobordism raises the quantum degree by its Euler characteristic. -/
theorem map_khPart_le (S : Knot.LinkCobordism L.2 M.2) (r j : ℤ) :
    (khPart so c.record.diagram r j).map (c.value so d S r) ≤
      khPart so d.record.diagram r (j + AlgebraicTopology.eulerCharacteristic S.surface) := by
  rw [← c.isTrack'.eulerCharacteristic_carried d.isTrack' S]
  exact DrawnRecord.map_khPart_le so (c.carried d S) r j

/-- Tracks of isotopies that are isotopic in the 3-sphere have one map. -/
theorem value_toSphere {n : ℕ} {A B : Knot.Link (𝓡 3) R3 n} (f g : Knot.Link.Isotopy A B)
    (S T : Knot.LinkCobordism L.2 M.2) (hS : S.IsTrackOf f) (hT : T.IsTrackOf g)
    (h : f.toSphere.IsIsotopic g.toSphere) : c.value so d S = c.value so d T :=
  (DrawnRecord.isIntegralValue_value so (c.carried d S)).eq_of_carried c.isTrack' d.isTrack'
    (DrawnRecord.isIntegralValue_value so (c.carried d T)) hS hT h

/-- The product of a link has Euler characteristic zero. -/
theorem eulerCharacteristic_cylinder {L : SpaceLink} (c : Chart L) :
    AlgebraicTopology.eulerCharacteristic (Knot.LinkCobordism.cylinder L.2).surface = 0 := by
  have h : (c.carried c (Knot.LinkCobordism.cylinder L.2)).toSlab.IsIsotopicRelBoundary
      (Knot.LinkCobordism.cylinder c.record.link).toSlab :=
    Canon.LinkCobordism.IsIsotopicRelCollars.isIsotopicRelBoundary
      (Quotient.exact (show
        (c.carried c (Knot.LinkCobordism.cylinder L.2)).toCollared.toHom =
          (Knot.LinkCobordism.cylinder c.record.link).toCollared.toHom by
        rw [toHom_carried, Knot.LinkCobordism.toHom_cylinder, Category.id_comp,
          c.isTrack'.toHom_reverse_comp, Knot.LinkCobordism.toHom_cylinder]))
  rw [← c.isTrack'.eulerCharacteristic_carried c.isTrack',
    ← Knot.LinkCobordism.eulerCharacteristic_toSlab,
    Canon.LinkCobordism.eulerCharacteristic_eq_of_isotopic c.record.frame.toDrawing
      c.record.frame.toDrawing h, Knot.LinkCobordism.eulerCharacteristic_toSlab]
  exact c.record.frame.isPlanarIsotopy_cylinder_self.eulerCharacteristic_eq

/-- The change from one chart to another and back is the identity. -/
theorem value_change (r : ℤ) (d : Chart L) :
    d.value so c (Knot.LinkCobordism.cylinder L.2) r ∘ₗ
      c.value so d (Knot.LinkCobordism.cylinder L.2) r = LinearMap.id :=
  ((c.value_stack so d c _ _ r).symm.trans (congrFun (c.value_isotopic so c
    (Knot.LinkCobordism.isotopic_cylinder_stack _).symm) r)).trans (c.value_cylinder so r)

variable (k : Type) [Field k]

/-- The change from one chart to another and back is the identity over a field too. -/
theorem map_change (r : ℤ) (d : Chart L) :
    (d.value so c (Knot.LinkCobordism.cylinder L.2) r).baseChange k ∘ₗ
      (c.value so d (Knot.LinkCobordism.cylinder L.2) r).baseChange k = LinearMap.id := by
  rw [← LinearMap.baseChange_comp, c.value_change so r d, LinearMap.baseChange_id]

/-- The map over a field of a cobordism read in two charts. -/
def map (S : Knot.LinkCobordism L.2 M.2) (r : ℤ) :
    k ⊗[ℤ] khTotal so c.record.diagram r →ₗ[k] k ⊗[ℤ] khTotal so d.record.diagram r :=
  (c.value so d S r).baseChange k

/-- Over a field a stack has the composite of the maps. -/
theorem map_stack (S : Knot.LinkCobordism L.2 M.2) (T : Knot.LinkCobordism M.2 N.2) (r : ℤ) :
    c.map so e k (S.stack T) r = d.map so e k T r ∘ₗ c.map so d k S r := by
  rw [map, c.value_stack so d e, LinearMap.baseChange_comp]
  rfl

/-- Over a field a product has the identity. -/
theorem map_cylinder (r : ℤ) :
    c.map so c k (Knot.LinkCobordism.cylinder L.2) r = LinearMap.id := by
  rw [map, c.value_cylinder, LinearMap.baseChange_id]

/-- Over a field the quantum degree is raised by the Euler characteristic. -/
theorem map_part_le (S : Knot.LinkCobordism L.2 M.2) (r j : ℤ) :
    ((khPart so c.record.diagram r j).baseChange k).map (c.map so d k S r) ≤
      (khPart so d.record.diagram r
        (j + AlgebraicTopology.eulerCharacteristic S.surface)).baseChange k := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact Submodule.tmul_mem_baseChange_of_mem (1 : k)
    (c.map_khPart_le so d S r j ⟨x, hx, rfl⟩)

end Chart

end Lasagna.GlTwo

end
