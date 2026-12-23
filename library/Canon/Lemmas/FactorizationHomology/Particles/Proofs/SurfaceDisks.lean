import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskExchange
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscFinality

/-!
# The open disks of a surface

The open disks of a surface are the images of disjoint unions of planes.  For every family of
simplicial sets on the open subsets that is modelled by covers, the open disks model the value at
the points that lie in planes.

## Main results

* `FactorizationHomology.Surface.isDiskClass_isDiscOpen`: disjoint unions and parts of open disks.
* `FactorizationHomology.Surface.exists_isDiskStep`: boxes in the open disks.
* `FactorizationHomology.IsModelledByCovers.models_isDiscOpen`
-/

open CategoryTheory Set TopologicalSpace

universe u

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool} {M : Surface.{u} s}

/-- Finitely many disjoint planes are an open disk. -/
theorem isDiscOpen_iUnion {ι : Type} [Finite ι] {f : ι → (plane.{u} s ⟶ M)}
    (hf : Pairwise fun i j =>
      Disjoint (range (Hom.toContinuousMap (f i))) (range (Hom.toContinuousMap (f j))))
    {V : Opens M} (hV : ⋃ i, range (Hom.toContinuousMap (f i)) = (V : Set M)) : M.IsDiscOpen V :=
  let ⟨D, g, hD, hg⟩ := exists_isDiskUnion_range_eq false f hf
  ⟨D, g, hD, hg.trans hV⟩

/-- Open disks are the unions of finitely many disjoint planes. -/
theorem IsDiscOpen.exists_planes {V : Opens M} (hV : M.IsDiscOpen V) :
    ∃ (k : ℕ) (f : Fin k → (plane.{u} s ⟶ M)), (Pairwise fun i j =>
      Disjoint (range (Hom.toContinuousMap (f i))) (range (Hom.toContinuousMap (f j)))) ∧
        ⋃ i, range (Hom.toContinuousMap (f i)) = (V : Set M) := by
  obtain ⟨D, g, hD, hg⟩ := hV
  obtain ⟨k, φ, hφ⟩ := hD.exists_isDisjointUnion
  have h (i) : range (Hom.toContinuousMap (φ i ≫ g)) =
      Hom.toContinuousMap g '' range (Hom.toContinuousMap (φ i)) := by
    rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp]
  refine ⟨k, fun i => φ i ≫ g, fun i j hij => ?_, ?_⟩
  · simp only [h]
    exact disjoint_image_of_injective (Hom.injective g) (hφ.2.1 hij)
  · simp only [h, ← image_iUnion]
    exact (congrArg _ hφ.2.2.1).trans (image_univ.trans hg)

variable (M) in
/-- The open disks of a surface are a class of disks. -/
theorem isDiskClass_isDiscOpen : IsDiskClass {V | M.IsDiscOpen V} := by
  refine ⟨isDiscOpen_iUnion (ι := Empty) (f := fun i => i.elim) (fun i => i.elim) (by simp),
    fun V hV V' hV' hd => ?_, fun V hV U R hd h => ?_⟩
  · obtain ⟨k, f, hf, hfV⟩ := IsDiscOpen.exists_planes hV
    obtain ⟨k', f', hf', hfV'⟩ := IsDiscOpen.exists_planes hV'
    refine isDiscOpen_iUnion (ι := Fin k ⊕ Fin k') (f := Sum.elim f f') ?_ ?_
    · have hd' : Disjoint (V : Set M) V' := Opens.coe_disjoint.2 hd
      rintro (i | i) (j | j) hij
      · exact hf fun e => hij (congrArg _ e)
      · exact hd'.mono (iUnion_subset_iff.1 hfV.le i) (iUnion_subset_iff.1 hfV'.le j)
      · exact hd'.symm.mono (iUnion_subset_iff.1 hfV'.le i) (iUnion_subset_iff.1 hfV.le j)
      · exact hf' fun e => hij (congrArg _ e)
    · rw [iUnion_sum]
      exact congrArg₂ _ hfV hfV'
  · obtain ⟨k, f, hf, hfV⟩ := IsDiscOpen.exists_planes hV
    refine isDiscOpen_iUnion (ι := {i // range (Hom.toContinuousMap (f i)) ⊆ R})
      (f := fun i => f i.1) (fun i j hij => hf fun e => hij (Subtype.ext e)) (subset_antisymm
        (iUnion_subset fun i => subset_inter (iUnion_subset_iff.1 hfV.le i.1) i.2) fun x hx => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hfV.ge hx.1)
    refine mem_iUnion.2 ⟨⟨i, ?_⟩, hi⟩
    exact (isPreconnected_range (Hom.toContinuousMap (f i)).continuous).subset_right_of_subset_union
      U.2 R.2 (Opens.coe_disjoint.2 hd) ((iUnion_subset_iff.1 hfV.le i).trans h) ⟨x, hi, hx.2⟩

variable (M) in
/-- The open disks are charts at the points in planes, with open disks as boxes. -/
theorem exists_isDiskStep : ∃ boxes,
    IsDiskStep {V | M.IsDiscOpen V} ⊥ M.planePoints {V | M.IsDiscOpen V} boxes := by
  have h (V : Opens M) (hV : M.IsDiscOpen V) : ∃ B : Set (Opens M),
      (∀ b ∈ B, b ≤ V) ∧ (∀ b ∈ B, M.IsDiscOpen b) ∧ (∀ b ∈ B, ∀ b' ∈ B, b ⊓ b' ∈ B) ∧
        ∀ x ∈ V, ∀ N : Opens M, x ∈ N → ∃ b ∈ B, x ∈ b ∧ b ≤ N := by
    obtain ⟨D, g, hD, hg⟩ := hV
    obtain ⟨B, hB, hBd, hBb⟩ := hD.exists_box_family
    have hgo := Hom.isOpenEmbedding g
    let j (b : Opens D) : Opens M := ⟨Hom.toContinuousMap g '' (b : Set D), hgo.isOpenMap _ b.2⟩
    refine ⟨j '' B, ?_, ?_, ?_, fun x hx N hxN => ?_⟩
    · rintro _ ⟨b, -, rfl⟩
      exact (image_subset_range _ _).trans hg.le
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨D', f, hD', hf⟩ := hBd b hb
      refine ⟨D', f ≫ g, hD', ?_⟩
      rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp, hf]
      rfl
    · rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      exact ⟨b ⊓ b', hB b hb b' hb', Opens.ext (image_inter hgo.injective)⟩
    · obtain ⟨y, rfl⟩ := hg.ge hx
      obtain ⟨b, hb, hyb, hbN⟩ := hBb (Hom.toContinuousMap g ⁻¹' N)
        (N.2.preimage hgo.continuous) {y} (finite_singleton y) (singleton_subset_iff.2 hxN)
      exact ⟨j b, ⟨b, hb, rfl⟩, ⟨y, hyb rfl, rfl⟩, image_subset_iff.2 hbN⟩
  choose! B hBV hB hBi hBb using h
  refine ⟨B, hBV, hB, fun V hV b hb b' hb' => .inl (hBi V hV b hb b' hb'),
    fun V hV x hx _ => hBb V hV x hx, fun x hx _ N hxN => ?_, fun V hV _ => ⟨{V}, by simpa using hV,
      by simp, by simp⟩⟩
  obtain ⟨D, g, hD, hxg, hgN⟩ := exists_isDiskUnion_of_finite N.2 (finite_singleton x)
    (singleton_subset_iff.2 hxN) (by simpa using mem_planePoints_iff.1 hx)
  exact ⟨⟨_, (Hom.isOpenEmbedding g).isOpen_range⟩, ⟨D, g, hD, rfl⟩, hxg rfl, hgN⟩

end Surface

/-- **The open disks of a surface** model the value at the points in planes of every family that is
modelled by covers. -/
theorem IsModelledByCovers.models_isDiscOpen {s : Bool} {M : Surface.{u} s} {K : SSet.{u}}
    {A : Opens M → K.Subcomplex} (hA : IsModelledByCovers A) :
    Models A {V | M.IsDiscOpen V} (A M.planePoints) := by
  obtain ⟨boxes, h⟩ := M.exists_isDiskStep
  have h1 := h.models_disks M.isDiskClass_isDiscOpen (fun A' hA' Q hQ => by
    obtain rfl := le_bot_iff.1 hQ
    exact models_of_top hA'.monotone ⟨M.isDiskClass_isDiscOpen.bot_mem, le_rfl⟩ fun V hV => hV.2) hA
      le_rfl
  convert h1 using 1
  refine subset_antisymm (fun V hV => ⟨hV, fun x hx => ?_⟩) fun V hV => hV.1
  obtain ⟨D, g, hD, hg⟩ := hV
  obtain ⟨z, rfl⟩ := hg.ge hx
  exact Surface.mem_planePoints_iff.2 (Surface.exists_plane_apply_mem_range hD g z)

end FactorizationHomology
