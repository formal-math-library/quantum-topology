/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Sites

/-!
# The links of points and the spheres of their labels

The link of a point is the sphere of its label with labels of every dimension and, for a positive
point, all orientations reversed; an isomorphism of two such links is a symmetry of the sphere.

## Main definitions

* `DefectTQFT.PointLabel.sphereIso`: the symmetry of the sphere.

## Main results

* `DefectTQFT.PointLabel.orient_linkModel`: the orientations of the link;
* `DefectTQFT.PointLabel.support_linkModel`: its points and their simplices.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- The labels above dimension zero are distinct labels of the theory. -/
theorem higherLabel_injective :
    ∀ i, Function.Injective (higherLabel (k := k) i)
  | 0 => fun x => x.elim
  | 1 => fun _ _ h => h
  | 2 => fun _ _ h => h
  | 3 => fun _ _ h => h

namespace PointLabel

variable (x : PointLabel k) (ε : ℤˣ)

/-- The simplices of the link of a point are those of the sphere. -/
theorem faces_linkModel : (x.linkModel ε).faces = x.sphere.faces := by
  ext s
  simp [mem_faces, label_linkModel]

/-- The vertices of the link of a point are those of the sphere. -/
theorem vertexFinset_linkModel : (x.linkModel ε).vertexFinset = x.sphere.vertexFinset := by
  ext v
  simp [vertexFinset, vertices, faces_linkModel]

/-- The simplex of a point of the link is that in the sphere. -/
theorem support_linkModel (w : ℕ → ℝ) : (x.linkModel ε).support w = x.sphere.support w := by
  simp [support, vertexFinset_linkModel]

/-- The points of the link of a point are those of the sphere. -/
theorem points_linkModel : (x.linkModel ε).points = x.sphere.points := by
  ext w
  simp [points, support_linkModel, faces_linkModel, vertexFinset_linkModel]

/-- The labels of the sphere are read off those of the link. -/
theorem label_eq_of_linkModel {s : Finset ℕ} {i : Fin 4} {y : trivialRTLabels k PEmpty.{u + 2} i}
    (h : (x.linkModel ε).label s = some ⟨i, higherLabel i y⟩) :
    x.sphere.label s = some ⟨i, y⟩ := by
  rw [label_linkModel, Option.map_eq_some_iff] at h
  obtain ⟨⟨j, y'⟩, hy, hj⟩ := h
  obtain rfl : j = i := (Sigma.ext_iff.1 hj).1
  obtain rfl : y' = y := higherLabel_injective _ (eq_of_heq (Sigma.ext_iff.1 hj).2)
  exact hy

/-- The top simplices of the link are those of the sphere. -/
theorem isTop_linkModel {s : Finset ℕ} : (x.linkModel ε).IsTop s ↔ x.sphere.IsTop s := by
  constructor
  · rintro ⟨y, hy, hc⟩
    rw [label_linkModel, Option.map_eq_some_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, hc⟩
  · rintro ⟨y, hy, hc⟩
    exact ⟨⟨y.1, higherLabel y.1 y.2⟩, by rw [label_linkModel, hy]; rfl, hc⟩

/-- The orientations of the link of a point. -/
theorem orient_linkModel {s : Finset ℕ} (h : x.sphere.IsTop s) :
    (x.linkModel ε).orient s = -ε * x.sphere.orient s := by
  have ho : (x.sphere.mapLabel higherLabel).orient s = x.sphere.orient s := rfl
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [show x.linkModel 1 = (x.sphere.mapLabel higherLabel).reverse from if_pos rfl,
      orient_reverse ((isTop_mapLabel higherLabel).2 h), ho, neg_one_mul]
  · rw [show x.linkModel (-1) = x.sphere.mapLabel higherLabel from if_neg (by decide), ho,
      neg_neg, one_mul]

/-- An isomorphism of the link of a point is a symmetry of the sphere. -/
def sphereIso {ε : ℤˣ} (e : (x.linkModel ε).Iso (x.linkModel ε)) : x.sphere.Iso x.sphere where
  toHomeomorph := (Homeomorph.setCongr (x.points_linkModel ε).symm).trans
    (e.toHomeomorph.trans (Homeomorph.setCongr (x.points_linkModel ε)))
  isPL y := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL (Homeomorph.setCongr (x.points_linkModel ε).symm y)
    exact ⟨_, (Homeomorph.setCongr (x.points_linkModel ε).symm).continuous.continuousAt hU, A,
      fun z hz => hA _ hz⟩
  isPL_symm y := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL_symm (Homeomorph.setCongr (x.points_linkModel ε).symm y)
    exact ⟨_, (Homeomorph.setCongr (x.points_linkModel ε).symm).continuous.continuousAt hU, A,
      fun z hz => hA _ hz⟩
  labelAt_eq y := by
    have h := e.labelAt_eq (Homeomorph.setCongr (x.points_linkModel ε).symm y)
    simp only [labelAt, support_linkModel, label_linkModel] at h ⊢
    refine (Option.map_injective (f := fun z : Σ i, trivialRTLabels k PEmpty.{u + 2} i =>
      (⟨z.1, higherLabel z.1 z.2⟩ : Σ i, trivialRTLabel k i)) ?_) h
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    obtain rfl : i = j := (Sigma.ext_iff.1 hab).1
    obtain rfl : a = b := higherLabel_injective _ (eq_of_heq (Sigma.ext_iff.1 hab).2)
    rfl
  orientation_eq s t m hs ht p hsT htT hps hpt ha h0 h0' := by
    have h := e.orientation_eq s t m hs ht
      (fun a => Homeomorph.setCongr (x.points_linkModel ε).symm (p a))
      ((x.isTop_linkModel ε).2 hsT) ((x.isTop_linkModel ε).2 htT)
      (fun a => (x.support_linkModel ε _).trans_subset (hps a))
      (fun a => (x.support_linkModel ε _).trans_subset (hpt a)) (fun w hw => by
        obtain ⟨y, hy, hy'⟩ := ha w hw
        exact ⟨Homeomorph.setCongr (x.points_linkModel ε).symm y, hy, hy'⟩) h0 h0'
    rw [x.orient_linkModel ε hsT, x.orient_linkModel ε htT] at h
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at h <;> exact h

/-- The symmetry maps simplices as the isomorphism of the links does. -/
theorem mapsTo_sphereIso {ε : ℤˣ} {e : (x.linkModel ε).Iso (x.linkModel ε)} {s t : Finset ℕ}
    (h : e.MapsTo s t) : (x.sphereIso e).MapsTo s t := fun _ hy =>
  (x.support_linkModel ε _).symm.trans (h _ ((x.support_linkModel ε _).trans hy))

/-- The symmetry maps germs as the isomorphism of the links does. -/
theorem germMapsTo_sphereIso_iff {ε : ℤˣ} {e : (x.linkModel ε).Iso (x.linkModel ε)} {v : ℕ}
    {s t : Finset ℕ} : (x.sphereIso e).GermMapsTo v s t ↔ e.GermMapsTo v s t := by
  constructor <;> rintro ⟨δ, hδ, h⟩ <;> refine ⟨δ, hδ, fun y hy hv => ?_⟩
  · exact (x.support_linkModel ε _).trans (h (Homeomorph.setCongr (x.points_linkModel ε) y)
      ((x.support_linkModel ε _).symm.trans hy) hv)
  · exact (x.support_linkModel ε _).symm.trans (h _ ((x.support_linkModel ε _).trans hy) hv)

end PointLabel

end DefectTQFT
