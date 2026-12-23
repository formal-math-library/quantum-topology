/-
Images of placed patterns under simplicial automorphisms.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.LeastPlaced

/-!
# Simplicial images of placed patterns

A permutation of the vertices that takes tetrahedra to tetrahedra and keeps the order inside each,
as a simplicial map of a barycentric subdivision does with vertices ordered by dimension, takes a
pattern to a pattern, places to places and keeps the energy. So the image of a least placed
pattern is least placed in every invariant class.

## Main definitions

* `SmithConjecture.Engine.IsSimplicial`, `SmithConjecture.Engine.mapPattern`: the images.

## Main results

* `SmithConjecture.Engine.IsLeastPlaced.map`: images of least placed patterns are least placed.
-/

open Finset

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {g : Equiv.Perm V}

/-- A permutation of the vertices that keeps the tetrahedra and the order within each. -/
structure IsSimplicial (K : TetraComplex V) (g : Equiv.Perm V) : Prop where
  map_mem : ∀ s ∈ K.tets, s.image g ∈ K.tets
  strictMonoOn : ∀ s ∈ K.tets, StrictMonoOn g s

/-- Images of images. -/
theorem image_symm_image (g : Equiv.Perm V) (s : Finset V) : (s.image g).image g.symm = s := by
  simp [Finset.image_image]

/-- The inverse of a simplicial permutation is simplicial. -/
theorem IsSimplicial.symm (hg : IsSimplicial K g) : IsSimplicial K g.symm := by
  have hsurj : ∀ s ∈ K.tets, ∃ r ∈ K.tets, r.image g = s := by
    intro s hs
    obtain ⟨r, hr, e⟩ := Finset.surj_on_of_inj_on_of_card_le (fun r (_ : r ∈ K.tets) => r.image g)
      hg.map_mem (fun r r' _ _ e => Finset.image_injective g.injective e) le_rfl s hs
    exact ⟨r, hr, e.symm⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hsurj s hs
    rwa [image_symm_image]
  · obtain ⟨r, hr, rfl⟩ := hsurj s hs
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    simpa using ((hg.strictMonoOn r hr).lt_iff_lt ha' hb').1 hab

/-- Faces go to faces. -/
theorem IsSimplicial.image_mem_triangles (hg : IsSimplicial K g) {F : Finset V}
    (hF : F ∈ K.triangles) : F.image g ∈ K.triangles := by
  obtain ⟨s, hs, hFs, h3⟩ := K.mem_triangles.1 hF
  exact K.mem_triangles.2 ⟨_, hg.map_mem s hs, Finset.image_subset_image hFs,
    (Finset.card_image_of_injective F g.injective).trans h3⟩

/-- Edges go to edges. -/
theorem IsSimplicial.image_mem_edges (hg : IsSimplicial K g) {e : Finset V}
    (he : e ∈ K.edges) : e.image g ∈ K.edges := by
  obtain ⟨s, hs, hes, h2⟩ := K.mem_edges.1 he
  exact K.mem_edges.2 ⟨_, hg.map_mem s hs, Finset.image_subset_image hes,
    (Finset.card_image_of_injective e g.injective).trans h2⟩

/-- The image of a point. -/
def mapPoint (g : Equiv.Perm V) (x : Finset V × ℤ) : Finset V × ℤ := (x.1.image g, x.2)

/-- Back and forth. -/
@[simp] theorem mapPoint_symm_mapPoint (g : Equiv.Perm V) (x : Finset V × ℤ) :
    mapPoint g.symm (mapPoint g x) = x :=
  Prod.ext (image_symm_image g x.1) rfl

/-- Forth and back. -/
@[simp] theorem mapPoint_mapPoint_symm (g : Equiv.Perm V) (x : Finset V × ℤ) :
    mapPoint g (mapPoint g.symm x) = x :=
  mapPoint_symm_mapPoint g.symm x

/-- The rim of an image triangle is the image of the rim. -/
theorem IsSimplicial.rimKey_map (hg : IsSimplicial K g) {F : Finset V} (hF : F ∈ K.triangles)
    (x : Finset V × ℤ) : rimKey (F.image g) (mapPoint g x) = rimKey F x := by
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hF
  have le : ∀ a ∈ F, ∀ b ∈ F, g a ≤ g b ↔ a ≤ b := fun a ha b hb =>
    (hg.strictMonoOn s hs).le_iff_le (hFs ha) (hFs hb)
  simp only [rimKey, mapPoint, Finset.forall_mem_image, g.injective.mem_finset_image]
  refine if_congr (forall₂_congr fun a ha => forall_congr' fun _ => forall₂_congr fun b hb =>
    le b hb a ha) rfl (if_congr (forall₂_congr fun a ha => forall_congr' fun _ =>
    forall₂_congr fun b hb => le a ha b hb) rfl rfl)

/-- The image of a pattern. -/
def mapPattern (hg : IsSimplicial K g) (P : K.Pattern) : K.Pattern where
  pts := P.pts.image (mapPoint g)
  partner F y := mapPoint g (P.partner (F.image g.symm) (mapPoint g.symm y))
  mem_edges y hy := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hg.image_mem_edges (P.mem_edges x hx)
  partner_mem F hF y hy hyF := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [mapPoint_symm_mapPoint]
    refine Finset.mem_image_of_mem _ (P.partner_mem _ (hg.symm.image_mem_triangles hF) x hx ?_)
    simpa [image_symm_image, mapPoint] using Finset.image_subset_image (f := g.symm) hyF
  partner_subset F hF y hy hyF := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [mapPoint_symm_mapPoint]
    have h := P.partner_subset _ (hg.symm.image_mem_triangles hF) x hx
      (by simpa [image_symm_image, mapPoint] using Finset.image_subset_image (f := g.symm) hyF)
    simpa [mapPoint, Finset.image_image] using Finset.image_subset_image (f := g) h
  partner_partner F hF y hy hyF := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    simp only [mapPoint_symm_mapPoint]
    rw [P.partner_partner _ (hg.symm.image_mem_triangles hF) x hx
      (by simpa [image_symm_image, mapPoint] using Finset.image_subset_image (f := g.symm) hyF)]
  partner_ne F hF y hy hyF h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    refine P.partner_ne _ (hg.symm.image_mem_triangles hF) x hx
      (by simpa [image_symm_image, mapPoint] using Finset.image_subset_image (f := g.symm) hyF) ?_
    simpa using congrArg (mapPoint g.symm) h
  noncrossing F hF y hy hyF w hw hwF hwy hwy' := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    have hF' := hg.symm.image_mem_triangles hF
    have back : ∀ {a : Finset V × ℤ}, (mapPoint g a).1 ⊆ F → a.1 ⊆ F.image g.symm := fun {a} h => by
      simpa [image_symm_image, mapPoint] using Finset.image_subset_image (f := g.symm) h
    have h := P.noncrossing _ hF' x hx (back hyF) z hz (back hwF) (fun e => hwy (by rw [e]))
      (fun e => hwy' (by simp [e]))
    have key : ∀ a b : Finset V × ℤ, before F (mapPoint g a) (mapPoint g b) =
        before (F.image g.symm) a b := fun a b => by
      unfold before
      rw [← hg.rimKey_map hF', ← hg.rimKey_map hF']
      simp [Finset.image_image]
    simpa only [mapPoint_symm_mapPoint, key] using h

variable {P : K.Pattern} {F : Finset V} {x : Finset V × ℤ}

/-- The weight of an image. -/
theorem weight_mapPattern (hg : IsSimplicial K g) (P : K.Pattern) :
    (mapPattern hg P).weight = P.weight :=
  Finset.card_image_of_injective _ (Function.LeftInverse.injective (mapPoint_symm_mapPoint g))

/-- The incidences of an image. -/
theorem isIncidence_mapPattern (hg : IsSimplicial K g) :
    (mapPattern hg P).IsIncidence (F.image g) (mapPoint g x) ↔ P.IsIncidence F x := by
  refine and_congr ⟨fun h => ?_, hg.image_mem_triangles⟩ (and_congr ?_ ?_)
  · simpa [Finset.image_image] using hg.symm.image_mem_triangles h
  · exact (Function.LeftInverse.injective (mapPoint_symm_mapPoint g)).mem_finset_image
  · exact Finset.image_subset_image_iff g.injective

/-- The arcs of an image. -/
theorem partner_mapPattern (hg : IsSimplicial K g) :
    (mapPattern hg P).partner (F.image g) (mapPoint g x) = mapPoint g (P.partner F x) := by
  simp [mapPattern, image_symm_image]

/-- The coordinates of an image place. -/
theorem IsSimplicial.location_map (hg : IsSimplicial K g) {e : Finset V} (he : e ∈ K.edges)
    (t : ℝ) (v : V) : location (e.image g) t (g v) = location e t v := by
  obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 he
  unfold location
  by_cases hv : v ∈ e
  · rw [if_pos (Finset.mem_image_of_mem g hv), if_pos hv]
    refine if_congr ?_ rfl rfl
    rw [Finset.forall_mem_image]
    exact forall₂_congr fun u hu => (hg.strictMonoOn s hs).le_iff_le (hes hv) (hes hu)
  · rw [if_neg (by simpa using hv), if_neg hv]

/-- The places of an image. -/
def mapPlaces (g : Equiv.Perm V) (u : Finset V × ℤ → ℝ) (y : Finset V × ℤ) : ℝ :=
  u (mapPoint g.symm y)

/-- Images of placings are placings. -/
theorem IsPlacing.map {u : Finset V × ℤ → ℝ} (hu : IsPlacing P u) (hg : IsSimplicial K g) :
    IsPlacing (mapPattern hg P) (mapPlaces g u) := by
  have mem : ∀ y ∈ (mapPattern hg P).pts, mapPoint g.symm y ∈ P.pts := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rwa [mapPoint_symm_mapPoint]
  exact ⟨fun y hy => hu.pos _ (mem y hy), fun y hy => hu.lt_one _ (mem y hy),
    fun y hy w hw he hl => hu.strictMono _ (mem y hy) _ (mem w hw)
      (congrArg (Finset.image g.symm) he) hl⟩

/-- **The energy of an image.** -/
theorem energy_map (hg : IsSimplicial K g) (P : K.Pattern) (u : Finset V × ℤ → ℝ) :
    energy (mapPattern hg P) (mapPlaces g u) = energy P u := by
  have hinj : Function.Injective (mapPoint g) :=
    Function.LeftInverse.injective (mapPoint_symm_mapPoint g)
  unfold energy
  refine congrArg₂ (· + ·) (congrArg (· / 2) ?_) ?_
  · refine (Finset.sum_bij (fun q _ => (q.1.image g, mapPoint g q.2))
      (fun q hq => Pattern.mem_incidences.2 ((isIncidence_mapPattern hg).2
        (Pattern.mem_incidences.1 hq))) ?_ ?_ ?_).symm
    · exact fun q _ q' _ h => Prod.ext (Finset.image_injective g.injective (Prod.ext_iff.1 h).1)
        (hinj (Prod.ext_iff.1 h).2)
    · intro w hw
      have e₁ : (w.1.image g.symm).image g = w.1 := by simp [Finset.image_image]
      refine ⟨(w.1.image g.symm, mapPoint g.symm w.2), Pattern.mem_incidences.2
        ((isIncidence_mapPattern hg).1 ?_), by simp [e₁]⟩
      simpa [e₁] using Pattern.mem_incidences.1 hw
    · intro q hq
      have hi := Pattern.mem_incidences.1 hq
      rw [partner_mapPattern hg]
      unfold chordAt chordLength
      simp only [mapPlaces, mapPoint_symm_mapPoint]
      rw [Finset.sum_image fun a _ b _ h => g.injective h]
      refine congrArg (fun a => √(a / 2)) (Finset.sum_congr rfl fun v _ => ?_)
      simp only [mapPoint, hg.location_map (P.mem_edges _ hi.2.1),
        hg.location_map (P.mem_edges _ hi.partner.2.1)]
  · show ∑ y ∈ P.pts.image (mapPoint g), _ = _
    rw [Finset.sum_image fun a _ b _ h => hinj h]
    exact Finset.sum_congr rfl fun x _ => by rw [mapPlaces, mapPoint_symm_mapPoint]

/-- Images of least placed patterns are least placed in an invariant class. -/
theorem IsLeastPlaced.map {C : K.Pattern → Prop} {u : Finset V × ℤ → ℝ}
    (h : IsLeastPlaced C P u) (hg : IsSimplicial K g) (hC : C (mapPattern hg P)) :
    IsLeastPlaced C (mapPattern hg P) (mapPlaces g u) where
  mem := hC
  placing := h.placing.map hg
  weight_le Q hQ := (weight_mapPattern hg P).trans_le (h.weight_le Q hQ)
  energy_le Q v hQ hv hw := (energy_map hg P u).trans_le
    (h.energy_le Q v hQ hv (hw.trans (weight_mapPattern hg P)))

end SmithConjecture.Engine
