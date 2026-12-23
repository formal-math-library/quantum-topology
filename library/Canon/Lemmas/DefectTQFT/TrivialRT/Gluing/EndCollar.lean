/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.Lemmas.DefectTQFT.Bord.Contract
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Germs
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The triangles at the ends of decorated bordisms

Near an end the surfaces of a decorated bordism are products with an interval: an edge of a
surface of the end lies in one triangle, and every triangle at a vertex of the end is joined
there to the triangle of an edge of the end.

## Main results

* `DefectTQFT.StratifiedComplex.reflTransGen_support`: points joined within a stratum have
  supports linked by faces within it;
* `DefectTQFT.existsUnique_surfaceCell_of_end`: one triangle contains an edge of the end;
* `DefectTQFT.exists_surfaceJoined_of_end`: every triangle at an end vertex reaches one.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

/-- One of the simplices is a face of the other and the second is in the stratum labelled `x`. -/
def IsStratumStep (P : StratifiedComplex L c) (x : Σ i, L i) (s t : Finset ℕ) : Prop :=
  P.label t = some x ∧ (s ⊆ t ∨ t ⊆ s)

/-- Points joined within a stratum have supports linked by faces within it. -/
theorem reflTransGen_support {x : Σ i, L i} {C : Set P.Space} (hC : IsPreconnected C)
    (hx : ∀ y ∈ C, P.labelAt y = some x) {a b : P.Space} (ha : a ∈ C) (hb : b ∈ C) :
    Relation.ReflTransGen (IsStratumStep P x) (P.support a.1) (P.support b.1) := by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  let good : C → Prop := fun y =>
    Relation.ReflTransGen (IsStratumStep P x) (P.support a.1) (P.support y.1.1)
  have hloc : IsLocallyConstant good := (IsLocallyConstant.iff_eventually_eq good).2 fun y => by
    let O : Set P.Space := ⋂ v ∈ P.support y.1.1, {z | z.1 v ≠ 0}
    have hO : IsOpen O := isOpen_biInter_finset fun v _ =>
      isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const
    filter_upwards [(hO.preimage continuous_subtype_val).mem_nhds
      (show y ∈ (Subtype.val : C → P.Space) ⁻¹' O from
        Set.mem_iInter₂.2 fun v hv => (mem_filter.1 hv).2)] with z hz
    have hsub : P.support y.1.1 ⊆ P.support z.1.1 := fun v hv =>
      (P.ne_zero_iff_mem_support z.1 v).1 (Set.mem_iInter₂.1 hz v hv)
    exact propext ⟨fun h => h.tail ⟨hx _ y.2, Or.inr hsub⟩,
      fun h => h.tail ⟨hx _ z.2, Or.inl hsub⟩⟩
  exact (hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩).mp Relation.ReflTransGen.refl

/-- The germ of an edge at a vertex that goes to a vertex goes into an edge. -/
theorem Iso.GermMapsTo.card_eq_two {Q : StratifiedComplex L c} {Φ : P.Iso Q} {u u' : ℕ}
    {s t : Finset ℕ} (h : Φ.GermMapsTo u s t) (hs : s ∈ P.faces) (hc : s.card = 2) (hu : u ∈ s)
    (hu' : u' ∈ t) (ht : t.card ≤ 2) : t.card = 2 := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨x, hx, hxu⟩ := exists_support_eq_near hs hc hu hδ
  have h1 : x.1 u < 1 := by
    obtain ⟨w, hw⟩ : ∃ w, s.erase u = {w} :=
      card_eq_one.1 (by rw [card_erase_of_mem hu, hc])
    have hsum := sum_eq_one P x (subset_vertexFinset hs) hx.subset
    rw [← add_sum_erase _ _ hu, hw, sum_singleton] at hsum
    have : x.1 w ≠ 0 := (P.ne_zero_iff_mem_support x w).2
      (hx ▸ mem_of_mem_erase (hw ▸ mem_singleton_self w))
    linarith [(x.2.1 w).lt_of_ne' this]
  obtain ⟨y, hy, hyu⟩ := exists_support_eq_near hs hc hu (sub_pos.2 h1)
  by_contra h2
  have ht1 : t = {u'} := by
    obtain ⟨a, rfl⟩ := card_eq_one.1
      (show t.card = 1 by have := card_pos.2 ⟨u', hu'⟩; omega)
    rw [mem_singleton.1 hu']
  have key : ∀ z : P.Space, P.support z.1 = s → 1 - δ < z.1 u →
      (Φ.toHomeomorph z).1 = Pi.single u' 1 := fun z hz hzu =>
    eq_single_of_support_subset_singleton _ ((h z hz hzu).trans ht1).subset
  have hxy : x = y := Φ.toHomeomorph.injective
    (Subtype.ext ((key x hx hxu).trans (key y hy (by linarith)).symm))
  exact (show x.1 u < y.1 u by linarith).ne (by rw [hxy])

/-- A vertex at which two markings agree is kept. -/
theorem Iso.Fixes.mapsTo_singleton {Q : StratifiedComplex L c} {Φ : P.Iso Q}
    {B : Set (Finset ℕ)} {f f' : ℕ → ℕ} (h : Φ.Fixes B f f') {w : ℕ} (hw : {w} ∈ B) :
    f w ∈ P.vertices ∧ Φ.MapsTo {f w} {f' w} := by
  have hone : ∀ (g : ℕ → ℕ), markPoint g {w} (Pi.single w 1) = Pi.single (g w) 1 := fun g =>
    funext fun p => by
      rw [markPoint, filter_singleton]
      by_cases hp : g w = p
      · simp [hp]
      · simp [hp, Ne.symm hp]
  obtain ⟨x, hx, hx'⟩ := h {w} hw (Pi.single w 1)
    (fun v => by by_cases hv : v = w <;> simp [hv]) (by simp)
  rw [hone] at hx hx'
  have hsupp : ∀ {R : StratifiedComplex L c} (y : R.Space) (b : ℕ), y.1 = Pi.single b 1 →
      R.support y.1 = {b} := fun {R} y b hy => by
    ext v
    rw [← R.ne_zero_iff_mem_support y v, hy]
    by_cases hv : v = b <;> simp [hv]
  refine ⟨mem_vertices_of_mem x.2.2.2.1 (by rw [hsupp x _ hx]; exact mem_singleton_self _),
    fun y hy => ?_⟩
  obtain rfl : y = x := Subtype.ext ((eq_single_of_support_subset_singleton y hy.subset).trans
    hx.symm)
  exact hsupp _ _ hx'

end StratifiedComplex

open StratifiedComplex

variable {k : Type u} [Field k]

/-- A vertex of an object inside a surface has a surface edge at it. -/
theorem exists_edge_of_surface_vertex {M : DefectObj (trivialRTData k)} {a : ℕ}
    {σ : SurfaceLabel k} (ha : M.complex.label {a} = some ⟨2, σ⟩) :
    ∃ w, w ≠ a ∧ M.complex.label {a, w} = some ⟨2, σ⟩ := by
  obtain ⟨x, o, hx, -, hcase⟩ := M.isModelled a (mem_faces.2 (by rw [ha]; rfl))
  have key : ∀ (z : Σ i, trivialRTLabel k i), z = ⟨2, σ⟩ → ∀ S,
      Equivalent (M.complex.link a) (joinSphere 2 z o S) →
      ∃ w, w ≠ a ∧ M.complex.label {a, w} = some ⟨2, σ⟩ := by
    rintro z rfl S ⟨e⟩
    have hlab : (joinSphere 2 (⟨2, σ⟩ : Σ i, trivialRTLabel k i) o S).label {0} =
        some ⟨2, σ⟩ := by
      simp only [joinSphere]
      unfold joinLabel
      rw [if_neg, if_pos]
      · ext m; simp [mem_oddPart]
      · simp only [singleton_ne_empty, false_or, not_not, not_or,
          show evenPart ({0} : Finset ℕ) = {0} by ext m; simp [mem_evenPart]]
        exact ⟨by decide, by decide⟩
    obtain ⟨t, ht⟩ := e.symm.exists_label_eq hlab
    have htf : t ∈ (M.complex.link a).faces := mem_faces.2 (by rw [ht]; rfl)
    have hc := (M.complex.link a).card_le ht
    obtain ⟨hat, hne, -⟩ := mem_faces_link.1 htf
    obtain ⟨w, rfl⟩ := card_eq_one.1
      (show t.card = 1 by have := hne.card_pos; simp only [Fin.val_two] at hc; omega)
    rw [label_link_of_mem htf] at ht
    exact ⟨w, fun h => hat (by simp [h]), ht⟩
  rcases hcase with ⟨-, -, he⟩ | ⟨i, y, ε, S, hxy, -, -, -, -, he⟩
  · exact key x (Option.some.inj (hx.symm.trans ha)) _ he
  · exact key _ (hxy ▸ Option.some.inj (hx.symm.trans ha)) S he

variable {K : StratifiedComplex (trivialRTLabel k) 0} {M : StratifiedComplex (trivialRTLabel k) 1}
  {f : ℕ → ℕ} {κ : ℤˣ}

/-- The surface simplices of the model of an end. -/
theorem eq_of_mem_endCone {a w : ℕ} {t : Finset ℕ}
    {σ : SurfaceLabel k} (ht : (M.endCone a κ).label t = some ⟨2, σ⟩)
    (hw : w + 1 ∈ t) : t ⊆ {0, w + 1} ∧ M.label {a, w} = some ⟨2, σ⟩ ∧ w ≠ a := by
  have htf : t ∈ (M.endCone a κ).faces := mem_faces.2 (by rw [ht]; rfl)
  rw [label_endCone htf] at ht
  obtain ⟨-, hnot, -⟩ := mem_faces_endCone.1 htf
  set u := (t.erase 0).image (· - 1) with hu
  have hwu : w ∈ u := mem_image.2 ⟨w + 1, mem_erase.2 ⟨by omega, hw⟩, by omega⟩
  have hc := M.card_le ht
  rw [card_insert_of_notMem hnot] at hc
  obtain ⟨b, hb⟩ := card_eq_one.1
    (show u.card = 1 by
      have := card_pos.2 ⟨w, hwu⟩; simp only [Fin.isValue, Fin.val_two] at hc; omega)
  obtain rfl : w = b := mem_singleton.1 (hb ▸ hwu)
  rw [hb] at ht
  refine ⟨fun p hp => ?_, ht, fun h => hnot (by rw [hb, h]; exact mem_singleton_self a)⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  · have := mem_singleton.1 (hb ▸ mem_image_of_mem (· - 1) (mem_erase.2 ⟨hp0, hp⟩) :
      p - 1 ∈ ({w} : Finset ℕ))
    simp
    omega

/-- The labels of the model of an end over a surface edge of the end. -/
theorem label_endCone_edge {a w : ℕ} (hwa : w ≠ a) {σ : SurfaceLabel k}
    (h : M.label {a, w} = some ⟨2, σ⟩) :
    (M.endCone a κ).label {0, w + 1} = some ⟨2, σ⟩ ∧
      (M.endCone a κ).label {w + 1} = some ⟨2, σ⟩ := by
  have hf : ({a, w} : Finset ℕ) ∈ M.faces := mem_faces.2 (by rw [h]; rfl)
  have h1 : (({0, w + 1} : Finset ℕ).erase 0).image (· - 1) = {w} := by simp
  have h2 : (({w + 1} : Finset ℕ).erase 0).image (· - 1) = {w} := by simp
  refine ⟨?_, ?_⟩
  · rw [label_endCone (mem_faces_endCone.2 ⟨by simp, by rw [h1]; exact
      ⟨by simpa using hwa.symm, hf⟩⟩), h1]
    exact h
  · rw [label_endCone (mem_faces_endCone.2 ⟨by simp, by rw [h2]; exact
      ⟨by simpa using hwa.symm, hf⟩⟩), h2]
    exact h

variable (hcone : ∀ v ∈ M.vertices, EquivalentRel (M.link v).faces
    (K.link (f v), f) (M.endCone v κ, (· + 1)))
include hcone

/-- The one triangle that contains the image of an edge of a surface of an end carries the label of
the edge. -/
theorem exists_surfaceCell_of_end (s : SurfaceCell M) :
    ∃ t : SurfaceCell K, s.cell.image f ⊆ t.cell ∧ t.label = s.label ∧
      ∀ t' : SurfaceCell K, s.cell.image f ⊆ t'.cell → t' = t := by
  obtain ⟨a, w, haw, hs⟩ := card_eq_two.1 (show s.cell.card = 2 by have := s.card_eq; omega)
  have hsf := s.mem_faces
  have ha : a ∈ M.vertices := mem_vertices_of_mem hsf (by simp [hs])
  have hsl : M.label {a, w} = some ⟨2, s.label⟩ := by rw [← hs]; exact s.label_eq
  obtain ⟨(Φ : (K.link (f a)).Iso (M.endCone a κ)),
    (hΦ : Φ.Fixes (M.link a).faces f (· + 1))⟩ := hcone a ha
  have hwl : ({w} : Finset ℕ) ∈ (M.link a).faces :=
    mem_faces_link.2 ⟨by simpa using haw, singleton_nonempty w, by
      rw [show insert a ({w} : Finset ℕ) = s.cell from hs.symm]; exact hsf⟩
  obtain ⟨hfwV, hmaps⟩ := hΦ.mapsTo_singleton hwl
  obtain ⟨hcl, -⟩ := label_endCone_edge (κ := κ) haw.symm hsl
  have hcf : ({0, w + 1} : Finset ℕ) ∈ (M.endCone a κ).faces :=
    mem_faces.2 (by rw [hcl]; rfl)
  obtain ⟨r, hr, hfwr, hrl⟩ :=
    Φ.symm.exists_germMapsTo (hmaps.symm hfwV) hcf (by simp)
      (by simp : w + 1 ∈ ({0, w + 1} : Finset ℕ))
  rw [hcl] at hrl
  have hrc : r.card = 2 := hr.card_eq_two hcf (by simp) (by simp) hfwr (by
    have := (K.link (f a)).card_le hrl; simp only [Fin.isValue, Fin.val_two] at this; omega)
  have hrf : r ∈ (K.link (f a)).faces := mem_faces.2 (by rw [hrl]; rfl)
  have hins : K.label (insert (f a) r) = some ⟨2, s.label⟩ := (label_link_of_mem hrf).symm.trans hrl
  refine ⟨SurfaceCell.mk (insert (f a) r) s.label hins
    (by rw [card_insert_of_notMem (mem_faces_link.1 hrf).1, hrc]), ?_, rfl, fun t ht => ?_⟩
  · change s.cell.image f ⊆ insert (f a) r
    rw [hs, image_insert, image_singleton]
    exact insert_subset_insert _ (singleton_subset_iff.2 hfwr)
  · have hfat : f a ∈ t.cell := ht (by simp [hs])
    have hfwt : f w ∈ t.cell := ht (by simp [hs])
    have hne : f w ≠ f a := fun h => (mem_faces_link.1 hfwV).1 (by simp [h])
    set r' := t.cell.erase (f a) with hr'
    have ht3 : t.cell.card = 3 := t.card_eq
    have hr'c : r'.card = 2 := by rw [hr', card_erase_of_mem hfat, ht3]
    have hr'w : f w ∈ r' := mem_erase.2 ⟨hne, hfwt⟩
    have hr'f : r' ∈ (K.link (f a)).faces := mem_faces_link.2
      ⟨notMem_erase _ _, card_pos.1 (by omega), by rw [insert_erase hfat]; exact t.mem_faces⟩
    have hr'l : (K.link (f a)).label r' = some ⟨2, t.label⟩ := by
      rw [label_link_of_mem hr'f, insert_erase hfat]; exact t.label_eq
    obtain ⟨q, hq, hwq, hql⟩ := Φ.exists_germMapsTo hmaps hr'f hr'c hr'w
    rw [hr'l] at hql
    have hqc : q.card = 2 := hq.card_eq_two hr'f hr'c hr'w hwq (by
      have := (M.endCone a κ).card_le hql
      simp only [Fin.isValue, Fin.val_two] at this; omega)
    obtain rfl : q = {0, w + 1} :=
      eq_of_subset_of_card_le (eq_of_mem_endCone hql hwq).1 (by simp [hqc])
    obtain rfl := Iso.GermMapsTo.unique hcf (by simp) (by simp) hr
      (hq.symm hmaps hr'f hr'c hr'w (by simp) hwq)
    exact SurfaceCell.ext_cell (insert_erase hfat).symm

/-- Exactly one triangle contains the image of an edge of a surface of an end. -/
theorem existsUnique_surfaceCell_of_end (s : SurfaceCell M) :
    ∃! t : SurfaceCell K, s.cell.image f ⊆ t.cell :=
  let ⟨t, ht, _, huniq⟩ := exists_surfaceCell_of_end hcone s
  ⟨t, ht, huniq⟩

/-- Every triangle at a vertex of an end is joined there to the triangle of an edge of the
end. -/
theorem exists_surfaceJoined_of_end
    (hM : ∀ (a : ℕ) (σ : SurfaceLabel k), M.label {a} = some ⟨2, σ⟩ →
      ∃ w, w ≠ a ∧ M.label {a, w} = some ⟨2, σ⟩)
    {a : ℕ} (ha : a ∈ M.vertices) (t : SurfaceCell K)
    (hat : f a ∈ t.cell) :
    ∃ (s : SurfaceCell M) (t₁ : SurfaceCell K),
      a ∈ s.cell ∧ SurfaceJoined K {f a} t t₁ ∧ s.cell.image f ⊆ t₁.cell := by
  obtain ⟨(Φ : (K.link (f a)).Iso (M.endCone a κ)),
    (hΦ : Φ.Fixes (M.link a).faces f (· + 1))⟩ := hcone a ha
  set r := t.cell.erase (f a) with hr
  have hrc : r.card = 2 := by
    rw [hr, card_erase_of_mem hat, show t.cell.card = 3 from t.card_eq]
  have hrf : r ∈ (K.link (f a)).faces := mem_faces_link.2
    ⟨notMem_erase _ _, card_pos.1 (by omega), by rw [insert_erase hat]; exact t.mem_faces⟩
  have hrl : (K.link (f a)).label r = some ⟨2, t.label⟩ := by
    rw [label_link_of_mem hrf, insert_erase hat]; exact t.label_eq
  obtain ⟨x, hx⟩ := exists_support_eq hrf
  set y := Φ.toHomeomorph x with hy
  have hyl : (M.endCone a κ).labelAt y = some ⟨2, t.label⟩ := by
    rw [hy, Φ.labelAt_eq, labelAt, hx, hrl]
  -- an edge of the end over which the image lies
  obtain ⟨w, hwa, hw, hsub⟩ : ∃ w, w ≠ a ∧ M.label {a, w} = some ⟨2, t.label⟩ ∧
      (M.endCone a κ).support y.1 ⊆ {0, w + 1} := by
    by_cases h : ∃ p ∈ (M.endCone a κ).support y.1, p ≠ 0
    · obtain ⟨p, hp, hp0⟩ := h
      obtain ⟨w, rfl⟩ : ∃ w, p = w + 1 := ⟨p - 1, by omega⟩
      obtain ⟨h1, h2, h3⟩ := eq_of_mem_endCone hyl hp
      exact ⟨w, h3, h2, h1⟩
    · simp only [not_exists, not_and, not_not] at h
      have hf0 := y.2.2.2.1
      have he0 : ((M.endCone a κ).support y.1).erase 0 = ∅ :=
        eq_empty_of_forall_notMem fun p hp => (mem_erase.1 hp).1 (h p (mem_erase.1 hp).2)
      rw [labelAt, label_endCone hf0, he0, image_empty, insert_empty_eq] at hyl
      obtain ⟨w, hwa, hw⟩ := hM a _ hyl
      exact ⟨w, hwa, hw, fun p hp => by simp [h p hp]⟩
  obtain ⟨hcl, hcl'⟩ := label_endCone_edge (κ := κ) hwa hw
  have hcf : ({0, w + 1} : Finset ℕ) ∈ (M.endCone a κ).faces :=
    mem_faces.2 (by rw [hcl]; rfl)
  have hne : (0 : ℕ) ≠ w + 1 := by omega
  let E : ℝ → (M.endCone a κ).Space := edgePoint hne hcf
  -- the segment from the image to the end
  set τ := y.1 (w + 1) with hτ
  have hE : y = E τ := eq_edgePoint y hsub
  have hτ1 : τ ≤ 1 := by
    have := sum_eq_one _ y (subset_vertexFinset hcf) hsub
    rw [sum_pair hne] at this
    linarith [y.2.1 0]
  have hEsupp : ∀ b, 0 < b → b ≤ 1 → (M.endCone a κ).labelAt (E b) = some ⟨2, t.label⟩ := by
    intro b h0 h1
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rw [labelAt, show (E 1).1 = Pi.single (w + 1) 1 from edgePoint_one,
        show (M.endCone a κ).support (Pi.single (w + 1) 1) = {w + 1} from ?_]
      · exact hcl'
      · ext p
        simp only [support, mem_filter, mem_singleton]
        refine ⟨fun h => by_contra fun hp => h.2 (by simp [hp]), ?_⟩
        rintro rfl
        exact ⟨subset_vertexFinset hcf (by simp), by simp⟩
    · rw [labelAt, support_edgePoint h0 h1]
      exact hcl
  have hC : ∀ z ∈ Φ.toHomeomorph.symm '' (E '' Set.Icc τ 1),
      (K.link (f a)).labelAt z = some ⟨2, t.label⟩ := by
    rintro _ ⟨_, ⟨b, ⟨hb, hb1⟩, rfl⟩, rfl⟩
    rw [← Φ.labelAt_eq, Homeomorph.apply_symm_apply]
    rcases eq_or_lt_of_le hb with rfl | hb
    · rw [← hE]; exact hyl
    · exact hEsupp b (lt_of_le_of_lt (y.2.1 _) hb) hb1
  have hchain := reflTransGen_support
    (((isPreconnected_Icc).image _ continuous_edgePoint.continuousOn).image _
      Φ.toHomeomorph.symm.continuous.continuousOn) hC
    (a := x) (b := Φ.toHomeomorph.symm (E 1))
    ⟨E τ, ⟨τ, ⟨le_rfl, hτ1⟩, rfl⟩, by rw [← hE, hy, Homeomorph.symm_apply_apply]⟩
    ⟨E 1, ⟨1, ⟨hτ1, le_rfl⟩, rfl⟩, rfl⟩
  -- follow it with triangles
  have follow : ∀ r', Relation.ReflTransGen (IsStratumStep (K.link (f a)) ⟨2, t.label⟩) r r' →
      (K.link (f a)).label r' = some ⟨2, t.label⟩ ∧
        ∃ t' : SurfaceCell K, SurfaceJoined K {f a} t t' ∧ insert (f a) r' ⊆ t'.cell := by
    intro r' h
    induction h with
    | refl => exact ⟨hrl, t, Relation.ReflTransGen.refl, by rw [hr, insert_erase hat]⟩
    | @tail p q _ hpq ih =>
      obtain ⟨hp, t', ht', hpt'⟩ := ih
      obtain ⟨hql, hpq | hqp⟩ := hpq
      swap
      · exact ⟨hql, t', ht', (insert_subset_insert _ hqp).trans hpt'⟩
      have hqf : q ∈ (K.link (f a)).faces := mem_faces.2 (by rw [hql]; rfl)
      have hqc := (K.link (f a)).card_le hql
      simp only [Fin.isValue, Fin.val_two] at hqc
      have hpf : p ∈ (K.link (f a)).faces := mem_faces.2 (by rw [hp]; rfl)
      have hpne := (mem_faces_link.1 hpf).2.1
      rcases eq_or_ssubset_of_subset hpq with rfl | hlt
      · exact ⟨hql, t', ht', hpt'⟩
      have hpc : p.card = 1 := by
        have := card_lt_card hlt; have := hpne.card_pos; omega
      have hq2 : q.card = 2 := by have := card_lt_card hlt; omega
      refine ⟨hql, SurfaceCell.mk (insert (f a) q) t.label ((label_link_of_mem hqf).symm.trans hql)
        (by rw [card_insert_of_notMem (mem_faces_link.1 hqf).1, hq2]), ?_, subset_rfl⟩
      refine ht'.tail ⟨insert (f a) p, t.label, by simp, hpt', insert_subset_insert _ hpq, ?_,
        (label_link_of_mem hpf).symm.trans hp⟩
      rw [card_insert_of_notMem (mem_faces_link.1 hpf).1, hpc]
  obtain ⟨-, t', ht', hsub'⟩ := follow _ (hx ▸ hchain)
  have hwl : ({w} : Finset ℕ) ∈ (M.link a).faces :=
    mem_faces_link.2 ⟨by simpa using hwa.symm, singleton_nonempty w, mem_faces.2 (by
      rw [show insert a ({w} : Finset ℕ) = {a, w} from rfl, hw]; rfl)⟩
  obtain ⟨hfwV, hmaps⟩ := hΦ.mapsTo_singleton hwl
  have hlast : (K.link (f a)).support (Φ.toHomeomorph.symm (E 1)).1 = {f w} := by
    refine hmaps.symm hfwV (E 1) ?_
    ext p
    rw [← StratifiedComplex.ne_zero_iff_mem_support, show (E 1).1 = Pi.single (w + 1) 1 from
      edgePoint_one]
    by_cases hp : p = w + 1 <;> simp [hp]
  rw [hlast] at hsub'
  exact ⟨SurfaceCell.mk {a, w} t.label hw (by simp [hwa.symm]), t', by simp, ht',
    by rwa [SurfaceCell.cell_mk, image_insert, image_singleton]⟩

end DefectTQFT

end
