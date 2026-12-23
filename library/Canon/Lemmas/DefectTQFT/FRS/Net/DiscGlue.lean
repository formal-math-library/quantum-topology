/-
Homeomorphisms of complements glued from maps of discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc
import Mathlib.Topology.LocallyFinite

/-!
# Complements changed inside discs

Two sets which agree outside finitely many disjoint discs have homeomorphic complements if in each
disc their complements correspond by a map fixed on the circle; the components then correspond.

## Main results

* `DefectTQFT.Net.exists_homeomorph_compl`: the homeomorphism of the complements.
* `DefectTQFT.Net.homeomorph_connectedComponentIn`: components correspond.
-/

open Set Metric Topology
open scoped Manifold

namespace DefectTQFT.Net

noncomputable section

/-- A homeomorphism of two subspaces takes components to components. -/
theorem homeomorph_connectedComponentIn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {F : Set α} {G : Set β} (e : F ≃ₜ G) {x : α} (hx : x ∈ F) :
    Nonempty (connectedComponentIn F x ≃ₜ connectedComponentIn G (e ⟨x, hx⟩).1) := by
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image (e ⟨x, hx⟩).2]
  refine ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans (e.image _)).trans
    ((Homeomorph.setCongr (Subset.antisymm ?_ ?_)).trans
      (Topology.IsEmbedding.subtypeVal.homeomorphImage _))⟩
  · exact (isPreconnected_connectedComponent.image _ e.continuous.continuousOn
      ).subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent)
  · intro z hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    have h := (isPreconnected_connectedComponent.image _ e.symm.continuous.continuousOn
      ).subset_connectedComponent
      (mem_image_of_mem e.symm (mem_connectedComponent (x := e ⟨x, hx⟩)))
      (mem_image_of_mem e.symm hz)
    rwa [e.symm_apply_apply] at h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]
  {J : Type*}

/-- The map given by `f` in the discs, read from their centres, and fixed elsewhere. -/
def glueMap (D : J → Disc X) (f : J → Plane → Plane) (x : X) : X :=
  open Classical in
  if h : ∃ i, x ∈ (D i).carrier then
    (D h.choose).coord.symm ((D h.choose).centre + f h.choose ((D h.choose).coord x -
      (D h.choose).centre))
  else x

variable {D : J → Disc X} {f : J → Plane → Plane}

omit [T2Space X] in
theorem glueMap_of_notMem {x : X} (hx : ∀ i, x ∉ (D i).carrier) : glueMap D f x = x :=
  dif_neg fun ⟨i, hi⟩ => hx i hi

omit [T2Space X] in
theorem glueMap_of_mem (hd : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier) {i : J}
    {x : X} (hx : x ∈ (D i).carrier) :
    glueMap D f x = (D i).coord.symm ((D i).centre + f i ((D i).coord x - (D i).centre)) := by
  have h : ∃ j, x ∈ (D j).carrier := ⟨i, hx⟩
  have he : h.choose = i := by
    by_contra hne
    exact disjoint_left.1 (hd hne) h.choose_spec hx
  rw [glueMap, dif_pos h, he]

omit [T2Space X] in
/-- In an interior disc the glued map has the coordinates given. -/
theorem glueMap_spec (hd : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier)
    (hin : ∀ i, (D i).radius < (D i).centre 0) {i : J} {x : X} (hx : x ∈ (D i).carrier)
    (hf : ‖f i ((D i).coord x - (D i).centre)‖ ≤ (D i).radius) :
    glueMap D f x ∈ (D i).carrier ∧
      (D i).coord (glueMap D f x) - (D i).centre = f i ((D i).coord x - (D i).centre) := by
  rw [glueMap_of_mem hd hx]
  set z := (D i).centre + f i ((D i).coord x - (D i).centre) with hz
  have hzb : z ∈ closedBall (D i).centre (D i).radius := by
    rw [mem_closedBall, dist_eq_norm, hz, add_sub_cancel_left]
    exact hf
  have hzu : z ∈ upper := by
    have h1 : dist (z 0) ((D i).centre 0) ≤ dist z (D i).centre := PiLp.dist_apply_le z _ 0
    rw [Real.dist_eq] at h1
    show 0 ≤ z 0
    linarith [(abs_le.1 (h1.trans hzb)).1, hin i]
  have ht := (D i).mem_target hzb hzu
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← (D i).coord_source]
    exact (D i).coord.map_target ht
  · rw [mem_preimage, (D i).coord.right_inv ht]
    exact hzb
  · rw [(D i).coord.right_inv ht, hz, add_sub_cancel_left]

/-- The glued map is continuous on a set if it is so in the discs and is fixed on the circles. -/
theorem continuousOn_glueMap [Finite J]
    (hd : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier)
    (hin : ∀ i, (D i).radius < (D i).centre 0) {S : Set X}
    (hfc : ∀ i, ContinuousOn (f i) ((fun x => (D i).coord x - (D i).centre) '' (S ∩ (D i).carrier)))
    (hfn : ∀ i, ∀ x ∈ S ∩ (D i).carrier,
      ‖f i ((D i).coord x - (D i).centre)‖ ≤ (D i).radius)
    (hrim : ∀ i, ∀ x ∈ S ∩ (D i).rim,
      f i ((D i).coord x - (D i).centre) = (D i).coord x - (D i).centre) :
    ContinuousOn (glueMap D f) S := by
  let C : Option J → Set X := fun o => o.elim ((⋃ i, (D i).openPart)ᶜ) fun i => (D i).carrier
  have hcov : S ⊆ ⋃ o, C o := fun x _ => by
    by_cases h : x ∈ ⋃ i, (D i).openPart
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, (D i).openPart_subset_carrier hi⟩
    · exact mem_iUnion.2 ⟨none, h⟩
  have hC : ∀ o, IsClosed (C o) := by
    rintro (_ | i)
    exacts [(isOpen_iUnion fun i => (D i).isOpen_openPart).isClosed_compl, (D i).isClosed_carrier]
  have hpiece : ∀ o, ContinuousOn (glueMap D f) (S ∩ C o) := by
    rintro (_ | i)
    · refine continuousOn_id.congr fun x hx => ?_
      by_cases h : ∃ i, x ∈ (D i).carrier
      · obtain ⟨i, hi⟩ := h
        have hr : x ∈ (D i).rim := by
          rw [← (D i).openPart_union_rim] at hi
          exact hi.resolve_left fun ho => hx.2 (mem_iUnion.2 ⟨i, ho⟩)
        rw [glueMap_of_mem hd hi, hrim i x ⟨hx.1, hr⟩, add_sub_cancel,
          (D i).coord.left_inv (by rw [(D i).coord_source]; exact hi.1)]
        rfl
      · exact glueMap_of_notMem (not_exists.1 h)
    · refine ContinuousOn.congr ?_ fun x hx => glueMap_of_mem hd hx.2
      refine (D i).continuousOn_coord_symm.comp (continuousOn_const.add ((hfc i).comp
        (((D i).continuousOn_coord.mono inter_subset_right).sub continuousOn_const)
        (mapsTo_image _ _))) fun x hx => ?_
      have hb : (D i).centre + f i ((D i).coord x - (D i).centre) ∈
          closedBall (D i).centre (D i).radius := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hfn i x hx
      refine ⟨hb, ?_⟩
      have h1 := PiLp.dist_apply_le (p := 2)
        ((D i).centre + f i ((D i).coord x - (D i).centre)) (D i).centre 0
      rw [Real.dist_eq] at h1
      show 0 ≤ ((D i).centre + f i ((D i).coord x - (D i).centre)) 0
      linarith [(abs_le.1 (h1.trans hb)).1, hin i]
  intro x hx
  have hx' : ∀ o, ContinuousWithinAt (glueMap D f) (S ∩ C o) x := fun o => by
    by_cases h : x ∈ C o
    · exact hpiece o x ⟨hx, h⟩
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      exact (hC o).closure_subset_iff.2 inter_subset_right hc
  have hSe : S = ⋃ o, S ∩ C o := by rw [← inter_iUnion, inter_eq_self_of_subset_left hcov]
  rw [hSe]
  rw [ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
  exact hx'

/-- **Complements changed in discs.** The sets `A` and `B` agree outside the open discs; in each
disc the maps `f` and `g` exchange the points outside `A` and outside `B` and fix the circle. -/
theorem exists_homeomorph_compl [Finite J]
    (hd : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier)
    (hin : ∀ i, (D i).radius < (D i).centre 0) {g : J → Plane → Plane} {A B : Set X}
    (hagree : ∀ x, (∀ i, x ∉ (D i).openPart) → (x ∈ A ↔ x ∈ B))
    (hfc : ∀ i, ContinuousOn (f i)
      ((fun x => (D i).coord x - (D i).centre) '' (Aᶜ ∩ (D i).carrier)))
    (hgc : ∀ i, ContinuousOn (g i)
      ((fun x => (D i).coord x - (D i).centre) '' (Bᶜ ∩ (D i).carrier)))
    (hf : ∀ i, ∀ x ∈ (D i).carrier, x ∉ A → ∃ y ∈ (D i).carrier, y ∉ B ∧
      f i ((D i).coord x - (D i).centre) = (D i).coord y - (D i).centre ∧
      g i (f i ((D i).coord x - (D i).centre)) = (D i).coord x - (D i).centre)
    (hg : ∀ i, ∀ y ∈ (D i).carrier, y ∉ B → ∃ x ∈ (D i).carrier, x ∉ A ∧
      g i ((D i).coord y - (D i).centre) = (D i).coord x - (D i).centre ∧
      f i (g i ((D i).coord y - (D i).centre)) = (D i).coord y - (D i).centre)
    (hrim : ∀ i, ∀ x ∈ (D i).rim, x ∉ A →
      f i ((D i).coord x - (D i).centre) = (D i).coord x - (D i).centre ∧
      g i ((D i).coord x - (D i).centre) = (D i).coord x - (D i).centre) :
    ∃ e : (Aᶜ : Set X) ≃ₜ (Bᶜ : Set X), ∀ x : (Aᶜ : Set X),
      ((∀ i, x.1 ∉ (D i).carrier) ∧ (e x).1 = x.1) ∨ ∃ i, x.1 ∈ (D i).carrier ∧
        (e x).1 ∈ (D i).carrier ∧
        (D i).coord (e x).1 - (D i).centre = f i ((D i).coord x.1 - (D i).centre) := by
  have key : ∀ (A B : Set X) (f g : J → Plane → Plane),
      (∀ x, (∀ i, x ∉ (D i).openPart) → (x ∈ A ↔ x ∈ B)) →
      (∀ i, ∀ x ∈ (D i).carrier, x ∉ A → ∃ y ∈ (D i).carrier, y ∉ B ∧
        f i ((D i).coord x - (D i).centre) = (D i).coord y - (D i).centre ∧
        g i (f i ((D i).coord x - (D i).centre)) = (D i).coord x - (D i).centre) →
      ∀ x ∉ A, glueMap D f x ∉ B ∧ glueMap D g (glueMap D f x) = x := by
    intro A B f g hagree hf x hx
    by_cases h : ∃ i, x ∈ (D i).carrier
    · obtain ⟨i, hi⟩ := h
      obtain ⟨y, hy, hyB, hfy, hgf⟩ := hf i x hi hx
      have hself : ∀ z ∈ (D i).carrier,
          (D i).coord.symm ((D i).centre + ((D i).coord z - (D i).centre)) = z := fun z hz => by
        rw [add_sub_cancel, (D i).coord.left_inv (by rw [(D i).coord_source]; exact hz.1)]
      have he : glueMap D f x = y := by rw [glueMap_of_mem hd hi, hfy, hself y hy]
      rw [he]
      exact ⟨hyB, by rw [glueMap_of_mem hd hy, ← hfy, hgf, hself x hi]⟩
    · have h' := not_exists.1 h
      rw [glueMap_of_notMem h', glueMap_of_notMem h']
      exact ⟨fun hB => hx ((hagree x fun i hi =>
        h' i ((D i).openPart_subset_carrier hi)).2 hB), rfl⟩
  have h₁ := key A B f g hagree hf
  have h₂ := key B A g f (fun x hx => (hagree x hx).symm) hg
  have hnorm : ∀ i, ∀ y ∈ (D i).carrier, ‖(D i).coord y - (D i).centre‖ ≤ (D i).radius :=
    fun i y hy => by rw [← dist_eq_norm]; exact hy.2
  have c₁ : ContinuousOn (glueMap D f) Aᶜ := by
    refine continuousOn_glueMap hd hin hfc (fun i x hx => ?_)
      fun i x hx => (hrim i x hx.2 hx.1).1
    obtain ⟨y, hy, -, he, -⟩ := hf i x hx.2 hx.1
    rw [he]
    exact hnorm i y hy
  have c₂ : ContinuousOn (glueMap D g) Bᶜ := by
    refine continuousOn_glueMap hd hin hgc (fun i x hx => ?_) fun i x hx =>
      (hrim i x hx.2 fun hA => hx.1 ((hagree x fun j hj => ?_).1 hA)).2
    · obtain ⟨y, hy, -, he, -⟩ := hg i x hx.2 hx.1
      rw [he]
      exact hnorm i y hy
    · rcases eq_or_ne j i with rfl | hne
      · exact (mem_ball.1 hj.2).ne (mem_sphere.1 hx.2.2)
      · exact disjoint_left.1 (hd hne) ((D j).openPart_subset_carrier hj)
          ((D i).rim_subset_carrier hx.2)
  let e : (Aᶜ : Set X) ≃ₜ (Bᶜ : Set X) :=
    { toFun := fun x => ⟨glueMap D f x.1, (h₁ x.1 x.2).1⟩
      invFun := fun y => ⟨glueMap D g y.1, (h₂ y.1 y.2).1⟩
      left_inv := fun x => Subtype.ext (h₁ x.1 x.2).2
      right_inv := fun y => Subtype.ext (h₂ y.1 y.2).2
      continuous_toFun := (c₁.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
      continuous_invFun := (c₂.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _ }
  refine ⟨e, fun x => ?_⟩
  by_cases h : ∃ i, x.1 ∈ (D i).carrier
  · obtain ⟨i, hi⟩ := h
    obtain ⟨y, hy, -, he, -⟩ := hf i x.1 hi x.2
    have hs := glueMap_spec (f := f) hd hin hi (by rw [he]; exact hnorm i y hy)
    exact Or.inr ⟨i, hi, hs.1, hs.2⟩
  · exact Or.inl ⟨not_exists.1 h, glueMap_of_notMem (not_exists.1 h)⟩

end

end DefectTQFT.Net
