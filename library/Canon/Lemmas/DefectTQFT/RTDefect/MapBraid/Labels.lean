/-
Homeomorphisms of decorated spheres that keep the labels near the punctures.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.SphereCharts
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallDirections
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallPieces
import Canon.Lemmas.Supplements.RTDefect.Punctured
import Canon.Lemmas.FurtherNotions.RTDefect.SphereCycles

/-!
# Labels near the punctures

Every wall and every region of a decorated sphere comes near a puncture.  So a homeomorphism that
carries walls to walls and keeps the labels and the directions of walls near the punctures keeps all
labels and directions.

## Main results

* `DefectTQFT.RTDefect.mem_decoratedGroup`: these homeomorphisms are maps of the decorated sphere.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT.StratifiedComplex Homeomorph ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}

/-- Every wall comes to a puncture. -/
theorem exists_mem_closure {x : d.sphere.Space} (hx : x ∈ wallPoints d.sphere) :
    ∃ q : Puncture d.marks, ∀ y : d.sphere.Space, d.sphere.support y.1 = {(d.marks q.1)[q.2]} →
      y ∈ closure (connectedComponentIn (wallPoints d.sphere) x) := by
  obtain ⟨w, hw⟩ := id hx
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  obtain ⟨u, hu⟩ : ∃ u, IsWallEdge d.sphere v u := by
    by_cases h : d.sphere.support x.1 = {v}
    · rw [labelAt, h] at hw
      obtain ⟨a, b, -, hn, -⟩ := exists_wallEdges (isModelledAt_sphere d) hw
      exact ⟨a, (hn a).2 (.inl rfl)⟩
    · exact (exists_isWallEdge hv (labelAt_ne hw (by decide)) h).imp fun _ h => h.1
  obtain ⟨p, b, hp, h⟩ := d.exists_mark v u hu
  clear hu hw
  have hmark {v : ℕ} {b : Bool} (h : v ∈ d.marks b) {x : d.sphere.Space}
      (hx : x ∈ wallPoints d.sphere) (hv : v ∈ d.sphere.support x.1) :
      ∃ q : Puncture d.marks, ∀ y : d.sphere.Space, d.sphere.support y.1 = {(d.marks q.1)[q.2]} →
        y ∈ closure (connectedComponentIn (wallPoints d.sphere) x) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    exact ⟨⟨b, i, hi⟩, fun y hy => mem_closure_of_mem_support hx hv hy⟩
  induction h using Relation.ReflTransGen.head_induction_on generalizing x with
  | refl => exact hmark hp hx hv
  | @head a c hac _ ih =>
    rcases label_of_isWallEdge (isModelledAt_sphere d) hac with ⟨w, hw⟩ | ⟨l, hl⟩
    · obtain ⟨hac, w', hw'⟩ := hac
      obtain ⟨z, hz⟩ := exists_support_eq (mem_faces.2 (by rw [hw]; rfl) : {a} ∈ d.sphere.faces)
      obtain ⟨y, hy⟩ := exists_support_eq (mem_faces.2 (by rw [hw']; rfl) : {a, c} ∈ d.sphere.faces)
      have hzW : z ∈ wallPoints d.sphere := ⟨w, by rw [labelAt, hz]; exact hw⟩
      have hyW : y ∈ wallPoints d.sphere := ⟨w', by rw [labelAt, hy]; exact hw'⟩
      have h {x} (hx : x ∈ wallPoints d.sphere) (hv : a ∈ d.sphere.support x.1) :
          connectedComponentIn (wallPoints d.sphere) x = connectedComponentIn _ z :=
        connectedComponentIn_eq (mem_connectedComponentIn_of_mem_closure hzW
          (mem_closure_of_mem_support hx hv hz))
      rw [h hx hv, ← h hyW (by simp [hy])]
      exact ih hyW (by simp [hy])
    · exact hmark (d.mem_marks _ l hl) hx hv

section Region

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1}

/-- The points of a connected part of a wall have one label. -/
theorem labelAt_eq_of_isPreconnected (hF : S.Frontier) {C : Set S.Space} (hC : IsPreconnected C)
    (hCW : C ⊆ wallPoints S) {x y : S.Space} (hx : x ∈ C) (hy : y ∈ C) :
    S.labelAt x = S.labelAt y := by
  refine hC.induction₂' (fun x y => S.labelAt x = S.labelAt y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => Eq.trans) hx hy
  filter_upwards [nhdsWithin_le_nhds ((isOpen_star (S.support x.1)).mem_nhds
    (Finset.Subset.refl (S.support x.1))), self_mem_nhdsWithin] with y h hy
  obtain ⟨w, hw⟩ := hCW hx
  obtain ⟨w', hw'⟩ := hCW hy
  have e : S.labelAt x = S.labelAt y := by
    rcases hF hw' h hw with h | h
    · rw [hw, hw', h]
    · exact absurd h (by simp)
  exact ⟨e, e.symm⟩

end Region

/-- A homeomorphism that carries regions to regions and punctures to punctures and keeps the labels
near them keeps all labels. -/
theorem labelAt_eq {f : d.sphere.Space ≃ₜ d.sphere.Space}
    {π : Puncture d.marks → Puncture d.marks}
    (hfR : ∀ x, (∀ c, d.sphere.labelAt (f x) ≠ some ⟨3, c⟩) ↔ ∀ c, d.sphere.labelAt x ≠ some ⟨3, c⟩)
    (hπ : ∀ q x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
      d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2]})
    (hl : ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} →
      ∀ᶠ x in 𝓝 x₀, d.sphere.labelAt (f x) = d.sphere.labelAt x) (x : d.sphere.Space) :
    d.sphere.labelAt (f x) = d.sphere.labelAt x := by
  have hF := frontier_sphere d
  set W := wallPoints d.sphere
  choose pt hpt using exists_support_eq_mark d
  have hfpt (q) : f (pt q) = pt (π q) := eq_of_support_eq_singleton (hπ q _ (hpt q)) (hpt _)
  have hπs : Function.Surjective π := Finite.injective_iff_surjective.1 fun q q' h => by
    have h := f.injective ((hfpt q).trans (h ▸ (hfpt q').symm))
    exact Supplements.injective_getElem d.nodup_marks (Finset.singleton_injective (by
      rw [← hpt q, ← hpt q', h]))
  have hline {x : d.sphere.Space} {l} (hx : d.sphere.labelAt x = some ⟨1, l⟩) : ∃ q, x = pt q :=
    (exists_puncture d hx).imp fun q hq => eq_of_support_eq_singleton hq (hpt q)
  have hcase (x : d.sphere.Space) : (∃ c, d.sphere.labelAt x = some ⟨3, c⟩) ∨ x ∈ W ∨
      ∃ q, x = pt q := by
    obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
    match i, z, hz with
    | 0, z, _ => exact z.elim
    | 1, z, hz => exact .inr (.inr (hline hz))
    | 2, z, hz => exact .inr (.inl ⟨z, hz⟩)
    | 3, z, hz => exact .inl ⟨z, hz⟩
  have hfW : MapsTo f W W := fun x hx => by
    by_cases hxp : ∃ q, x = pt q
    · obtain ⟨q, rfl⟩ := hxp
      exact hx.imp fun w hw => (hl q _ (hpt q)).self_of_nhds.trans hw
    obtain ⟨w, hw⟩ := hx
    rcases hcase (f x) with ⟨c, hc⟩ | h | ⟨q, hq⟩
    · exact ((hfR x).2 (labelAt_ne hw (by decide)) c hc).elim
    · exact h
    · obtain ⟨q', rfl⟩ := hπs q
      exact (hxp ⟨q', f.injective (hq.trans (hfpt q').symm)⟩).elim
  rcases hcase x with hx | hx | ⟨q, rfl⟩
  · by_contra hne
    -- the points of regions that change the label
    let D : Set d.sphere.Space := {x | (∃ c, d.sphere.labelAt x = some ⟨3, c⟩) ∧
      d.sphere.labelAt (f x) ≠ d.sphere.labelAt x}
    have hloc {y : d.sphere.Space} (hy : ∃ c, d.sphere.labelAt y = some ⟨3, c⟩) :
        ∀ᶠ z in 𝓝 y, d.sphere.labelAt z = d.sphere.labelAt y ∧
          d.sphere.labelAt (f z) = d.sphere.labelAt (f y) := by
      obtain ⟨c, hc⟩ := hy
      obtain ⟨c', hc'⟩ : ∃ c, d.sphere.labelAt (f y) = some ⟨3, c⟩ := by
        by_contra! h
        exact (hfR y).1 h c hc
      rw [hc, hc']
      exact (eventually_labelAt_eq hF hc).and
        (f.continuous.continuousAt.eventually (eventually_labelAt_eq hF hc'))
    have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [hloc hy.1] with z hz
      exact ⟨hz.1 ▸ hy.1, by rw [hz.1, hz.2]; exact hy.2⟩
    have hconn : PreconnectedSpace d.sphere.Space := by
      obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
      obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hT
      have : PreconnectedSpace T.Space := preconnectedSpace (D := higherData P E) hT'
      exact e.toHomeomorph.surjective.denseRange.preconnectedSpace e.toHomeomorph.continuous
    obtain ⟨y, hy, hyD⟩ : ∃ y ∈ closure D, y ∉ D := by
      by_contra! h
      have hD' := (isClopen_iff.1 ⟨isClosed_of_closure_subset h, hD⟩).resolve_left
        (nonempty_iff_ne_empty.1 ⟨x, hx, hne⟩)
      refine hne (IsLocallyConstant.apply_eq_of_preconnectedSpace
        ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) _ _)
      exact (hloc (hD' ▸ mem_univ y : y ∈ D).1).mono fun z hz => hz.1
    have hfar (q : Puncture d.marks) : pt q ∉ closure D := fun h => by
      obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.1 h _ (hl q _ (hpt q))
      exact hzD.2 hz
    rcases hcase y with hyR | hyW | ⟨q, rfl⟩
    · obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.1 hy _ (hloc hyR)
      exact hyD ⟨hyR, by rw [← hz.1, ← hz.2]; exact hzD.2⟩
    · obtain ⟨q, hq⟩ := exists_mem_closure hyW
      refine hfar q (closure_minimal (fun z hz => ?_) isClosed_closure (hq _ (hpt q)))
      obtain ⟨g, hg, rfl⟩ := exists_isotopicThrough hF
        (fun t w ht => exists_isWallArc (isModelledAt_sphere d) ht) (exists_isOpenEmbedding d)
        isClosed_empty isPreconnected_connectedComponentIn (connectedComponentIn_subset W y)
        (disjoint_empty _) (mem_connectedComponentIn hyW) hz
      refine closure_mono ?_ (image_closure_subset_closure_image g.continuous
        (mem_image_of_mem g hy))
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨F, h₀, h₁, hF'⟩ := isotopicThrough_iff.1 hg
      have hlab (t) : d.sphere.labelAt (F (t, x)) = d.sphere.labelAt x := by
        obtain ⟨g, hg, hg'⟩ := hF' t
        rw [← hg', hg.1.1]
      have hloc : IsLocallyConstant fun t => d.sphere.labelAt (f (F (t, x))) :=
        (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
          have hc : Continuous fun t => F (t, x) := by fun_prop
          exact (hc.continuousAt.eventually (hloc (y := F (t, x)) (by rw [hlab]; exact hx.1))).mono
            fun _ h => h.2
      have h := hloc.apply_eq_of_preconnectedSpace 1 0
      have hl := hlab 1
      simp only [h₀, h₁] at h hl
      exact ⟨hl ▸ hx.1, by rw [h, hl]; exact hx.2⟩
    · exact hfar q hy
  · obtain ⟨q, hq⟩ := exists_mem_closure hx
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 (hq _ (hpt q)) _ (hl q _ (hpt q))
    have hC := isPreconnected_connectedComponentIn (F := W) (x := x)
    have hCW := connectedComponentIn_subset W x
    have hxC := mem_connectedComponentIn hx
    rw [labelAt_eq_of_isPreconnected hF hC hCW hxC hyC, ← hy]
    exact labelAt_eq_of_isPreconnected hF (hC.image f f.continuous.continuousOn)
      (hfW.mono_left hCW).image_subset (mem_image_of_mem f hxC) (mem_image_of_mem f hyC)
  · exact (hl q _ (hpt q)).self_of_nhds

/-- **Labels near the punctures.**  A homeomorphism is a map of the decorated sphere to itself if it
carries regions to regions and punctures to punctures and keeps the labels and the directions of the
walls near the punctures. -/
theorem mem_decoratedGroup {f : d.sphere.Space ≃ₜ d.sphere.Space}
    {π : Puncture d.marks → Puncture d.marks}
    (hfR : ∀ x, (∀ c, d.sphere.labelAt (f x) ≠ some ⟨3, c⟩) ↔ ∀ c, d.sphere.labelAt x ≠ some ⟨3, c⟩)
    (hπ : ∀ q, (π q).1 = q.1 ∧ ∀ x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
      d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2]})
    (hl : ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} →
      (∀ᶠ x in 𝓝 x₀, d.sphere.labelAt (f x) = d.sphere.labelAt x) ∧
        ∀ u, IsWallEdge d.sphere (d.marks q.1)[q.2] u → ∃ u',
          IsWallEdge d.sphere (d.marks (π q).1)[(π q).2] u' ∧
          (IsInward d.sphere (d.marks (π q).1)[(π q).2] u' ↔
            IsInward d.sphere (d.marks q.1)[q.2] u) ∧
          ∀ᶠ x in 𝓝 x₀, d.sphere.support x.1 = {(d.marks q.1)[q.2], u} →
            d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2], u'}) :
    f ∈ decoratedGroup d.sphere := by
  have hF := frontier_sphere d
  have hlab := labelAt_eq hfR (fun q => (hπ q).2) fun q x hx => (hl q x hx).1
  choose pt hpt using exists_support_eq_mark d
  have hnear (q : Puncture d.marks) : ∀ᶠ x in 𝓝 (pt q), KeepsDirection f x :=
    eventually_keepsDirection hF f.continuous f.injective hfR (hpt q) ((hπ q).2 _ (hpt q))
      (hl q _ (hpt q)).2
  refine ⟨hlab, fun x => ?_, fun x l hx => ?_⟩
  · change KeepsDirection f x
    obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
    match i, z, hz with
    | 0, z, _ => exact z.elim
    | 1, z, hz =>
      obtain ⟨q, hq⟩ := exists_puncture d hz
      rw [eq_of_support_eq_singleton hq (hpt q)]
      exact (hnear q).self_of_nhds
    | 2, z, hz =>
      have hx : x ∈ wallPoints d.sphere := ⟨z, hz⟩
      obtain ⟨q, hq⟩ := exists_mem_closure hx
      obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 (hq _ (hpt q)) _ (hnear q)
      exact (keepsDirection_iff hF f.continuous f.injective hfR
        (fun t w ht => exists_isWallArc (isModelledAt_sphere d) ht)
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ x)
        (fun y hy => (connectedComponentIn_subset _ x hy).imp fun w hw => (hlab y).trans hw)
        (mem_connectedComponentIn hx) hyC).2 hy
    | 3, z, hz =>
      exact .of_forall fun _ => ⟨isAhead_iff_of_region hF hfR fun h => h.1 z hz,
        isAhead_iff_of_region hF hfR fun h => h.2 z hz⟩
  · have key (q : Puncture d.marks) {x : d.sphere.Space}
        (hq : d.sphere.support x.1 = {(d.marks q.1)[q.2]})
        (hx : d.sphere.labelAt x = some ⟨1, l⟩) :
        d.sphere.orient (d.sphere.support x.1) = if q.1 then 1 else -1 := by
      rw [labelAt, hq] at hx
      rcases label_mark d q with ⟨z, -, -, h⟩ | ⟨w, -, hw⟩
      · rw [hq, h]
      · rw [hw] at hx
        simpa using congrArg Sigma.fst (Option.some.inj hx)
    obtain ⟨q, hq⟩ := exists_puncture d hx
    rw [key q hq hx, key (π q) ((hπ q).2 x hq) ((hlab x).trans hx), (hπ q).1]

end DefectTQFT.RTDefect
