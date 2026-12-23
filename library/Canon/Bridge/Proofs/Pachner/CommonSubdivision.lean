/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Pachner.PLEquiv
import Canon.Bridge.Proofs.Stellar.PLHomeomorph
import Canon.Lemmas.SimplicialComplex.Relabel
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Piecewise linearly homeomorphic complexes are stellar equivalent

A common subdivision by starrings of edges and renamings of labelled complexes is read on a given
infinite vertex type, where renamings become the choice of the injection of the labels.

## Main definitions

* `PreAbstractSimplicialComplex.generated`: the complex of a downward closed family.
* `PreAbstractSimplicialComplex.Transports`: stellar equivalence read on a vertex type.

## Main results

* `PreAbstractSimplicialComplex.exists_stellarEquivalent_of_plEquiv`: stellar equivalence up to
  isomorphism.
-/

open Set Canon.Stellar Geometry.SimplicialComplex

noncomputable section

namespace PreAbstractSimplicialComplex

variable {U ι κ : Type*}

/-- The complex of the sets all of whose nonempty subsets are in a family. -/
def generated (A : Set (Finset U)) : PreAbstractSimplicialComplex U where
  faces := {s | s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ A}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, fun u hu => hs.2 u (hu.trans hts)⟩⟩

/-- The complex of a downward closed family. -/
theorem mem_generated {A : Set (Finset U)} (hA : IsComplex A) {s : Finset U} :
    s ∈ (generated A).faces ↔ s.Nonempty ∧ s ∈ A :=
  ⟨fun h => ⟨h.1, h.2 s subset_rfl h.1⟩, fun h => ⟨h.1, fun _ ht _ => hA.mono h.2 ht⟩⟩

/-- The vertices of a face of the complex of a family lie in the family. -/
theorem subset_verts {A : Set (Finset U)} {s : Finset U} (hs : s ∈ (generated A).faces) :
    (s : Set U) ⊆ verts A :=
  fun _ hx => ⟨s, hs.2 s subset_rfl hs.1, hx⟩

variable [DecidableEq U] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq U] in
/-- Renamings agreeing on the vertices give the same complex. -/
theorem map_congr_of_eqOn {K : PreAbstractSimplicialComplex U} {f g : U → ι}
    (h : ∀ s ∈ K.faces, ∀ x ∈ s, f x = g x) : K.map f = K.map g :=
  PreAbstractSimplicialComplex.ext (Set.image_congr fun s hs => Finset.image_congr fun x hx =>
    h s hs x hx)

omit [DecidableEq U] in
/-- Renamings compose. -/
theorem map_map_comp (K : PreAbstractSimplicialComplex U) (f : U → ι) (g : ι → κ) :
    (K.map f).map g = K.map (g ∘ f) :=
  PreAbstractSimplicialComplex.ext <| by
    simp only [map, Set.image_image, Finset.image_image]

/-- Stellar subdivision commutes with renamings injective on all vertices involved. -/
theorem map_stellarSubdivision_of_injOn (K : PreAbstractSimplicialComplex U) (σ : Finset U)
    (a : U) {f : U → ι} {D : Set U} (hf : InjOn f D) (hK : ∀ s ∈ K.faces, (s : Set U) ⊆ D)
    (hσ : (σ : Set U) ⊆ D) :
    (K.stellarSubdivision σ a).map f = (K.map f).stellarSubdivision (σ.image f) (f a) := by
  have hsub : ∀ {s t : Finset U}, (s : Set U) ⊆ D → (t : Set U) ⊆ D →
      (s.image f ⊆ t.image f ↔ s ⊆ t) := fun {s t} hs ht =>
    ⟨fun h x hx => by
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hx))
      exact hf (hs hx) (ht hy) hxy.symm ▸ hy, Finset.image_subset_image⟩
  ext t
  constructor
  · rintro ⟨s, (⟨hs, hn⟩ | ⟨u, ⟨hu, hn⟩, rfl⟩), rfl⟩
    · exact Or.inl ⟨⟨s, hs, rfl⟩, fun h => hn ((hsub hσ (hK s hs)).1 h)⟩
    · refine Or.inr ⟨u.image f, ⟨⟨σ ∪ u, hu, Finset.image_union _ _⟩, fun h => hn ?_⟩,
        (Finset.image_insert _ _ _).symm⟩
      exact (hsub hσ fun x hx => hK _ hu (Finset.mem_union_right σ hx)).1 h
  · rintro (⟨⟨s, hs, rfl⟩, hn⟩ | ⟨u, ⟨⟨w, hw, hwu⟩, hn⟩, rfl⟩)
    · exact ⟨s, Or.inl ⟨hs, fun h => hn (Finset.image_subset_image h)⟩, rfl⟩
    · change w.image f = σ.image f ∪ u at hwu
      obtain ⟨v, hv, rfl⟩ :=
        Finset.subset_image_iff.1 (Finset.subset_union_right.trans hwu.symm.le)
      rw [← Finset.image_union] at hwu
      have hvD : (v : Set U) ⊆ D := fun x hx => hK w hw (hv hx)
      have hσv : ((σ ∪ v : Finset U) : Set U) ⊆ D := by
        rw [Finset.coe_union]
        exact Set.union_subset hσ hvD
      obtain rfl : w = σ ∪ v := ((hsub (hK w hw) hσv).1 hwu.le).antisymm
        ((hsub hσv (hK w hw)).1 hwu.ge)
      exact ⟨insert a v, Or.inr ⟨v, ⟨hw, fun h => hn (Finset.image_subset_image h)⟩, rfl⟩,
        Finset.image_insert _ _ _⟩

omit [DecidableEq U] [DecidableEq ι] in
/-- An injection on a finite set extends to one on a larger finite set. -/
theorem exists_injOn_extension [Infinite ι] {f : U → ι} {S : Set U} (hS : S.Finite)
    (hf : InjOn f S) {T : Set U} (hT : T.Finite) :
    ∃ g : U → ι, EqOn g f S ∧ InjOn g (S ∪ T) := by
  classical
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨f, eqOn_refl _ _, by simpa using hf⟩
  | @insert x T _ hT ih =>
    obtain ⟨g, hgf, hg⟩ := ih
    by_cases hx : x ∈ S ∪ T
    · exact ⟨g, hgf, by rwa [union_insert, insert_eq_of_mem hx]⟩
    obtain ⟨y, hy⟩ := ((hS.union hT).image g).exists_notMem
    refine ⟨Function.update g x y, fun z hz => ?_, ?_⟩
    · rw [Function.update_of_ne fun h => hx (Or.inl (by rwa [h] at hz)), hgf hz]
    · rw [union_insert, injOn_insert hx]
      have heq : EqOn (Function.update g x y) g (S ∪ T) := fun z hz =>
        Function.update_of_ne (fun h => hx (by rwa [h] at hz)) _ _
      rw [heq.image_eq, Function.update_self]
      exact ⟨hg.congr heq.symm, hy⟩

variable (ι) in
/-- One family transports to another when, read on `ι` by any injection, the complex of the first
is joined by stellar moves to the complex of the second read by some injection. -/
def Transports (A B : Set (Finset U)) : Prop :=
  ∀ f : U → ι, InjOn f (verts A) → ∃ g : U → ι, InjOn g (verts B) ∧
    Relation.ReflTransGen (fun X Y => IsStellarSubdivision X Y ∨ IsStellarSubdivision Y X)
      ((generated A).map f) ((generated B).map g)

omit [DecidableEq U] in
/-- Transports compose. -/
theorem Transports.trans {A B C : Set (Finset U)} (h : Transports ι A B)
    (h' : Transports ι B C) : Transports ι A C := fun f hf =>
  let ⟨g, hg, hfg⟩ := h f hf
  let ⟨g', hg', hgg'⟩ := h' g hg
  ⟨g', hg', hfg.trans hgg'⟩

variable [Infinite ι]

/-- Starring an edge is transported in both directions. -/
theorem transports_starEdge {A : Set (Finset U)} {u v w : U} (hA : IsComplex A) (hwu : w ≠ u)
    (hwv : w ≠ v) (hw : w ∉ verts A) :
    Transports ι A (starEdge u v w A) ∧ Transports ι (starEdge u v w A) A := by
  by_cases he : ({u, v} : Finset U) ∈ A
  swap
  · rw [starEdge_eq_self (fun s hs h => he (hA.mono hs h)) hw]
    exact ⟨fun f hf => ⟨f, hf, .refl⟩, fun f hf => ⟨f, hf, .refl⟩⟩
  set B := starEdge u v w A
  have hB : IsComplex B := hA.starEdge
  have hwe : w ∉ ({u, v} : Finset U) := by simp [hwu, hwv]
  have hgen : generated B = (generated A).stellarSubdivision {u, v} w := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
    rw [mem_generated hB]
    constructor
    · rintro ⟨hne, hns, hs⟩
      by_cases hws : w ∈ s
      · rw [if_pos hws] at hs
        exact Or.inr ⟨s.erase w, ⟨(mem_generated hA).2 ⟨(Finset.insert_nonempty u {v}).mono
          Finset.subset_union_left, by rwa [Finset.union_comm]⟩,
          fun h => hns (h.trans (Finset.erase_subset _ _))⟩, Finset.insert_erase hws⟩
      · rw [if_neg hws] at hs
        exact Or.inl ⟨(mem_generated hA).2 ⟨hne, hs⟩, hns⟩
    · rintro (⟨hs, hns⟩ | ⟨t, ⟨ht, hnt⟩, rfl⟩)
      · obtain ⟨hne, hs⟩ := (mem_generated hA).1 hs
        exact ⟨hne, hns, by rwa [if_neg (notMem_of_notMem_verts hw hs)]⟩
      · have ht' := ((mem_generated hA).1 ht).2
        refine ⟨Finset.insert_nonempty _ _, fun h => hnt fun x hx =>
          (Finset.mem_insert.1 (h hx)).resolve_left fun hxw => hwe (hxw ▸ hx), ?_⟩
        rw [if_pos (Finset.mem_insert_self _ _), Finset.erase_insert (notMem_of_notMem_verts hw
          (hA.mono ht' Finset.subset_union_right))]
        rwa [Finset.union_comm]
  have hfin : ({u, v, w} : Set U).Finite := Set.toFinite _
  have hAfin : (verts A).Finite := finite_verts hA.finite
  have hBsub : verts B ⊆ verts A ∪ {u, v, w} := by
    rintro x ⟨s, ⟨-, hs⟩, hx⟩
    by_cases hws : w ∈ s
    · rw [if_pos hws] at hs
      rcases eq_or_ne x w with rfl | hxw
      · simp
      · exact Or.inl ⟨_, hs, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxw, hx⟩)⟩
    · rw [if_neg hws] at hs
      exact Or.inl ⟨s, hs, hx⟩
  -- one injection of all vertices involved gives a stellar subdivision of the copies
  have hstep : ∀ g : U → ι, InjOn g (verts A ∪ {u, v, w}) →
      IsStellarSubdivision ((generated A).map g) ((generated B).map g) := by
    intro g hg
    refine ⟨({u, v} : Finset U).image g, ⟨_, (mem_generated hA).2 ⟨Finset.insert_nonempty _ _, he⟩,
      rfl⟩, g w, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩ hwt
      obtain ⟨x, hx, hxw⟩ := Finset.mem_image.1 hwt
      exact notMem_of_notMem_verts hw ((mem_generated hA).1 ht).2
        (hg (Or.inl (subset_verts ht hx)) (by simp) hxw ▸ hx)
    · rw [hgen, map_stellarSubdivision_of_injOn _ _ _ hg
        fun s hs => (subset_verts hs).trans Set.subset_union_left]
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp
  constructor
  · intro f hf
    obtain ⟨g, hgf, hg⟩ := exists_injOn_extension hAfin hf hfin
    refine ⟨g, hg.mono hBsub, .single (Or.inl ?_)⟩
    rw [← map_congr_of_eqOn (K := generated A) fun s hs x hx => hgf (subset_verts hs hx)]
    exact hstep g hg
  · intro f hf
    obtain ⟨g, hgf, hg⟩ := exists_injOn_extension (finite_verts hB.finite) hf
      (hAfin.union hfin)
    refine ⟨g, hg.mono (Set.subset_union_left.trans Set.subset_union_right), .single (Or.inr ?_)⟩
    rw [← map_congr_of_eqOn (K := generated B) fun s hs x hx => hgf (subset_verts hs hx)]
    exact hstep g (hg.mono Set.subset_union_right)

omit [DecidableEq U] [DecidableEq ι] [DecidableEq κ] [Infinite ι] in
/-- A renamed complex is a complex. -/
theorem isComplex_image {A : Set (Finset U)} (hA : IsComplex A) {W : Type*} [DecidableEq W]
    (e : U → W) : IsComplex (Finset.image e '' A) where
  finite := hA.finite.image _
  empty_mem := ⟨∅, hA.empty_mem, Finset.image_empty e⟩
  mono {s t} hs hts := by
    obtain ⟨u, hu, rfl⟩ := hs
    obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 hts
    exact Set.mem_image_of_mem _ (hA.mono hu hr)

omit [DecidableEq U] [Infinite ι] in
/-- The complex of a renamed family. -/
theorem generated_image {A : Set (Finset U)} (hA : IsComplex A) {W : Type*} [DecidableEq W]
    (e : U → W) : generated (Finset.image e '' A) = (generated A).map e := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
  · obtain ⟨t, ht, rfl⟩ := hs.2 s subset_rfl hs.1
    exact ⟨t, (mem_generated hA).2 ⟨Finset.image_nonempty.1 hs.1, ht⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨((mem_generated hA).1 ht).1.image e, fun r hr _ => ?_⟩
    obtain ⟨r', hr', rfl⟩ := Finset.subset_image_iff.1 hr
    exact Set.mem_image_of_mem _ (hA.mono ((mem_generated hA).1 ht).2 hr')

omit [DecidableEq U] [DecidableEq ι] [DecidableEq κ] [Infinite ι] in
/-- The vertices of a renamed family. -/
theorem verts_image (A : Set (Finset U)) {W : Type*} [DecidableEq W] (e : U → W) :
    verts (Finset.image e '' A) = e '' verts A := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨y, ⟨s, hs, hy⟩, rfl⟩
  · rintro ⟨y, ⟨s, hs, hy⟩, rfl⟩
    exact ⟨_, Set.mem_image_of_mem _ hs, Finset.mem_image_of_mem e hy⟩

omit [DecidableEq U] [DecidableEq ι] in
/-- An injection passes along a renaming. -/
theorem exists_injOn_comp_eqOn {W : Type*} {A : Set U} {e : U → W} (he : InjOn e A) {f : U → ι}
    (hf : InjOn f A) : ∃ f' : W → ι, InjOn f' (e '' A) ∧ EqOn (f' ∘ e) f A := by
  classical
  refine ⟨fun y => if h : ∃ x ∈ A, e x = y then f h.choose else Classical.arbitrary ι, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have hx' : ∃ z ∈ A, e z = e x := ⟨x, hx, rfl⟩
    have hy' : ∃ z ∈ A, e z = e y := ⟨y, hy, rfl⟩
    simp only [dif_pos hx', dif_pos hy'] at h
    rw [← hx'.choose_spec.2, ← hy'.choose_spec.2, hf hx'.choose_spec.1 hy'.choose_spec.1 h]
  · intro x hx
    have hx' : ∃ z ∈ A, e z = e x := ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, dif_pos hx']
    rw [he hx'.choose_spec.1 hx hx'.choose_spec.2]

/-- Linked families are transported in both directions. -/
theorem transports_of_linked {V : Type*} [DecidableEq V] {car : U → Finset V}
    {K : Set (Finset V)} {A B : Set (Finset U)} (h : Linked car K A B) :
    Transports ι A B ∧ Transports ι B A := by
  induction h with
  | rel A B h =>
    cases h with
    | edge u v w hA huv hwu hwv hw hcw hc hc' => exact transports_starEdge hA hwu hwv hw
    | rename e hA he hcar hc hc' =>
      constructor <;> intro f hf
      · obtain ⟨f', hf', heq⟩ := exists_injOn_comp_eqOn he hf
        refine ⟨f', by rwa [verts_image], ?_⟩
        rw [generated_image hA, map_map_comp,
          map_congr_of_eqOn (f := f' ∘ e) (g := f) fun s hs x hx => heq (subset_verts hs hx)]
      · rw [verts_image] at hf
        exact ⟨f ∘ e, hf.comp he (Set.mapsTo_image e _), by rw [generated_image hA, map_map_comp]⟩
  | refl A => exact ⟨fun f hf => ⟨f, hf, .refl⟩, fun f hf => ⟨f, hf, .refl⟩⟩
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

omit [DecidableEq U] [DecidableEq κ] [Infinite ι] in
/-- The vertices of a renamed complex. -/
theorem vertices_map_eq (R : PreAbstractSimplicialComplex U) (h : U → ι) :
    (R.map h).vertices = h '' R.vertices := by
  ext x
  constructor
  · rintro ⟨s, hs, hsx⟩
    obtain ⟨y, hy⟩ := (R.isRelLowerSet_faces hs).1
    refine ⟨y, (R.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hy)
      (Finset.singleton_nonempty y), ?_⟩
    exact Finset.mem_singleton.1 ((congrArg (fun z => h y ∈ z) hsx).mp
      (Finset.mem_image_of_mem h hy))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨{y}, hy, Finset.image_singleton h y⟩

omit [DecidableEq U] [Infinite ι] in
/-- Two copies of a complex by injections of its vertices are isomorphic. -/
theorem isIsomorphic_map (R : PreAbstractSimplicialComplex U) {f : U → ι} {g : U → κ}
    (hf : InjOn f R.vertices) (hg : InjOn g R.vertices) :
    IsIsomorphic (R.map f) (R.map g) := by
  classical
  let ef := (Equiv.Set.imageOfInjOn f R.vertices hf).trans (Equiv.setCongr (vertices_map_eq R f).symm)
  let eg := (Equiv.Set.imageOfInjOn g R.vertices hg).trans (Equiv.setCongr (vertices_map_eq R g).symm)
  refine ⟨ef.symm.trans eg, fun s => ?_⟩
  set t : Finset U := (s.map ef.symm.toEmbedding).map (Function.Embedding.subtype _) with htdef
  have ht : (t : Set U) ⊆ R.vertices := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  have h1 : s.map (Function.Embedding.subtype _) = t.image f := by
    rw [htdef, Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    exact (congrArg Subtype.val (ef.apply_symm_apply x)).symm
  have h2 : s.map ((ef.symm.trans eg).toEmbedding.trans (Function.Embedding.subtype _))
      = t.image g := by
    rw [htdef, Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun x _ => rfl
  rw [h1, h2, image_mem_faces_map_of_injOn hf ht, image_mem_faces_map_of_injOn hg ht]

omit [DecidableEq U] [DecidableEq ι] [DecidableEq κ] [Infinite ι] in
/-- A finite complex has finitely many vertices. -/
theorem finite_subtype_singleton_mem {R : PreAbstractSimplicialComplex U} (hR : R.faces.Finite) :
    Finite {i // ({i} : Finset U) ∈ R.faces} :=
  have := hR.to_subtype
  Finite.of_injective (fun v => (⟨{v.1}, v.2⟩ : R.faces))
    fun _ _ h => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))

omit [DecidableEq U] [DecidableEq ι] [DecidableEq κ] [Infinite ι] in
/-- The faces of a finite complex, with the empty set, form a complex. -/
theorem isComplex_baseFaces [Finite U] (R : AbstractSimplicialComplex U) :
    IsComplex (baseFaces R) :=
  { finite :=
      have := Fintype.ofFinite U
      Set.toFinite _
    empty_mem := empty_mem_baseFaces R
    mono := fun hs hts => isLowerSet_baseFaces R hts hs }

omit [DecidableEq ι] [DecidableEq κ] [Infinite ι] in
/-- The complex of the labelled faces is the copy on the labels. -/
theorem generated_labelledFaces [Finite U] (R : AbstractSimplicialComplex U) :
    generated (labelledFaces R) = R.toPreAbstractSimplicialComplex.map baseLabel := by
  rw [labelledFaces, generated_image (isComplex_baseFaces R)]
  congr 1
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  rw [mem_generated (isComplex_baseFaces R)]
  exact ⟨fun ⟨hne, hs⟩ => hs.resolve_left hne.ne_empty,
    fun hs => ⟨(R.isRelLowerSet_faces hs).1, Or.inr hs⟩⟩

omit [DecidableEq ι] [DecidableEq κ] [Infinite ι] in
/-- Linking preserves being a complex. -/
theorem isComplex_iff_of_linked {V : Type*} [DecidableEq V] {car : U → Finset V}
    {K : Set (Finset V)} {A B : Set (Finset U)} (h : Linked car K A B) :
    IsComplex A ↔ IsComplex B := by
  induction h with
  | rel A B h =>
    cases h with
    | edge u v w hA huv hwu hwv hw hcw hc hc' => exact iff_of_true hA hA.starEdge
    | rename e hA he hcar hc hc' => exact iff_of_true hA (isComplex_image hA e)
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

/-- **Finite complexes with piecewise linearly homeomorphic realisations are joined by stellar
moves and an isomorphism.** -/
theorem exists_stellarEquivalent_of_plEquiv {P : PreAbstractSimplicialComplex ι}
    {Q : PreAbstractSimplicialComplex κ} (hP : P.faces.Finite) (hQ : Q.faces.Finite)
    (e : PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q)) :
    ∃ Q' : PreAbstractSimplicialComplex ι, P.StellarEquivalent Q' ∧ IsIsomorphic Q' Q := by
  classical
  have := finite_subtype_singleton_mem hP
  have := finite_subtype_singleton_mem hQ
  have := Fintype.ofFinite {i // ({i} : Finset ι) ∈ P.faces}
  have := Fintype.ofFinite {i // ({i} : Finset κ) ∈ Q.faces}
  obtain ⟨g⟩ := nonempty_plHomeomorph e
  obtain ⟨A, r, -, hLA, hr, hLB, -, -⟩ := exists_common_subdivision g
  have hA : IsComplex A := (isComplex_iff_of_linked hLA).1 (isComplex_image (isComplex_baseFaces _) _)
  -- read the labels of the first complex as its vertices
  obtain ⟨f₀, hf₀⟩ : ∃ f : Label {i // ({i} : Finset ι) ∈ P.faces} → ι,
      ∀ v, f (baseLabel v) = v.1 :=
    ⟨Function.extend baseLabel Subtype.val fun _ => Classical.arbitrary ι,
      fun v => baseLabel_injective.extend_apply _ _ v⟩
  obtain ⟨f₁, hf₁, h₁⟩ := (transports_of_linked (ι := ι) hLA).1 f₀ (by
    rw [labelledFaces, verts_image]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    rw [hf₀, hf₀] at h
    rw [Subtype.ext h])
  -- and the common subdivision as a subdivision of the second
  obtain ⟨f', hf', heq⟩ := exists_injOn_comp_eqOn hr hf₁
  obtain ⟨f₂, hf₂, h₂⟩ := (transports_of_linked (ι := ι) hLB).2 f' (by rwa [verts_image])
  refine ⟨(generated (labelledFaces Q.vertexComplex)).map f₂, ⟨hP, ?_⟩, ?_⟩
  · rw [generated_image hA, map_map_comp, map_congr_of_eqOn (f := f' ∘ r) (g := f₁)
      fun s hs x hx => heq (subset_verts hs hx)] at h₂
    have hstart : (generated (labelledFaces P.vertexComplex)).map f₀ = P := by
      rw [generated_labelledFaces, map_map_comp,
        show f₀ ∘ baseLabel = Subtype.val from funext hf₀, map_val_vertexComplex]
    rw [hstart] at h₁
    exact h₁.trans h₂
  · rw [generated_labelledFaces, map_map_comp]
    have key := isIsomorphic_map Q.vertexComplex.toPreAbstractSimplicialComplex
      (f := f₂ ∘ baseLabel) (g := Subtype.val) ?_ Subtype.val_injective.injOn
    · rwa [map_val_vertexComplex] at key
    rw [labelledFaces, verts_image] at hf₂
    exact hf₂.comp baseLabel_injective.injOn fun v _ =>
      Set.mem_image_of_mem _ ⟨{v}, Or.inr (Q.vertexComplex.singleton_mem v),
        Finset.mem_singleton_self v⟩

end PreAbstractSimplicialComplex
