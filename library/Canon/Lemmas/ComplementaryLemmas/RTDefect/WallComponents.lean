/-
The components of the walls of a decorated sphere and the punctures on them.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallMotion

/-!
# Components of walls

On the realisation of a decorated sphere the walls are curves.  A puncture is on a wall in the sense
of `DefectTQFT.RTDefect.IsOn` if it lies on the component of the curves or at its end, and all
punctures on a wall are its own if and only if its component is closed.

## Main results

* `ComplementaryLemmas.RTDefect.mem_closure_of_isOn`: a puncture on a wall is in the closure of it.
* `ComplementaryLemmas.RTDefect.forall_isRight_iff`: the closed walls.
* `ComplementaryLemmas.RTDefect.mem_connectedComponentIn_of_isChain`: paths of edges of walls.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect Homeomorph
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat

noncomputable section

universe v

namespace ComplementaryLemmas.RTDefect

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {marks : Bool → List ℕ}
  {q : Puncture marks}

/-- A point of a wall and a point of an edge there are on the same wall. -/
theorem isOn_congr (hF : S.Frontier) {t t' : Finset ℕ} {w w' : L 2} (ht : S.label t = some ⟨2, w⟩)
    (ht' : S.label t' = some ⟨2, w'⟩) (h : t ⊆ t') : IsOn S q t ↔ IsOn S q t' := by
  have e : S.label t = S.label t' := by
    rcases hF ht' h ht with h | h
    · rw [ht, ht', h]
    · exact absurd h (by simp)
  have hf : t' ∈ S.faces := mem_faces.2 (by rw [ht']; rfl)
  have h₂ := card_le_two hf fun c hc => by
    rw [ht'] at hc
    simpa using congrArg Sigma.fst (Option.some.inj hc)
  obtain ⟨p, hp⟩ := nonempty_of_mem_faces (P := S) (s := t) (mem_faces.2 (by rw [ht]; rfl))
  by_cases hu : ∃ u ∈ t', u ∉ t
  swap
  · push Not at hu
    rw [h.antisymm hu]
  obtain ⟨u, hu, hut⟩ := hu
  have hpu : p ≠ u := fun e => hut (e ▸ hp)
  obtain rfl : {p, u} = t' := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (h hp) (Finset.singleton_subset_iff.2 hu)) (by rwa [Finset.card_pair hpu])
  obtain rfl : {p} = t := by
    refine (Finset.singleton_subset_iff.2 hp).antisymm fun v hv => ?_
    rcases Finset.mem_insert.1 (h hv) with rfl | hv'
    · simp
    · exact absurd (Finset.mem_singleton.1 hv' ▸ hv) hut
  unfold IsOn
  rw [e]
  refine ⟨fun ⟨v, hv, h⟩ => ⟨v, by simp [Finset.mem_singleton.1 hv], h⟩, fun ⟨v, hv, h⟩ => ?_⟩
  refine ⟨p, by simp, ?_⟩
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact h
  · obtain rfl := Finset.mem_singleton.1 hv
    exact h.tail ⟨e, by rw [Finset.pair_comm]⟩

/-- The points of a connected part of a wall are on the same walls. -/
theorem isOn_iff_of_isPreconnected (hF : S.Frontier) {C : Set S.Space} (hC : IsPreconnected C)
    (hCW : C ⊆ wallPoints S) {x y : S.Space} (hx : x ∈ C) (hy : y ∈ C) :
    IsOn S q (S.support x.1) ↔ IsOn S q (S.support y.1) := by
  refine hC.induction₂' (fun x y => IsOn S q (S.support x.1) ↔ IsOn S q (S.support y.1))
    (fun x hx => ?_) (fun _ _ _ _ _ _ => Iff.trans) hx hy
  filter_upwards [nhdsWithin_le_nhds ((isOpen_star (S.support x.1)).mem_nhds
    (Finset.Subset.refl (S.support x.1))), self_mem_nhdsWithin] with y h hy
  obtain ⟨w, hw⟩ := hCW hx
  obtain ⟨w', hw'⟩ := hCW hy
  exact ⟨isOn_congr hF hw hw' h, (isOn_congr hF hw hw' h).symm⟩

/-- A component of the walls is closed in the walls. -/
theorem mem_connectedComponentIn_of_mem_closure {X : Type*} [TopologicalSpace X] {W : Set X}
    {x y : X} (hy : y ∈ W) (h : y ∈ closure (connectedComponentIn W x)) :
    y ∈ connectedComponentIn W x := by
  by_cases hx : x ∈ W
  · exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert y _)
      (insert_subset h subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem y (mem_connectedComponentIn hx))
        (insert_subset hy (connectedComponentIn_subset W x)) (mem_insert _ _)
  · rw [connectedComponentIn_eq_empty hx, closure_empty] at h
    exact h.elim

/-- The points of a part of an edge. -/
theorem isPreconnected_edgePoint {a b : ℕ} (h : {a, b} ∈ S.faces) (J : Set ℝ)
    (hJ : J.OrdConnected) : IsPreconnected (edgePoint h '' J) :=
  hJ.isPreconnected.image _ (continuous_edgePoint h).continuousOn

theorem eq_of_support_eq_singleton {a : ℕ} {x y : S.Space} (hx : S.support x.1 = {a})
    (hy : S.support y.1 = {a}) : x = y := by
  have key {z : S.Space} (hz : S.support z.1 = {a}) : z.1 = Pi.single a 1 := funext fun v => by
    have ha : {a} ⊆ S.vertexFinset := hz ▸ subset_vertexFinset z.2.2.2.1
    by_cases h : v = a
    · subst h
      simpa using sum_eq_one S z ha hz.le
    · simpa [h] using eq_zero_of_support_subset z hz.le (by simpa using h)
  exact Subtype.ext ((key hx).trans (key hy).symm)

theorem support_edgePoint_one {a b : ℕ} (h : {a, b} ∈ S.faces) :
    S.support (edgePoint h 1).1 = {b} := by
  ext v
  rw [← ne_zero_iff_mem_support, edgePoint_apply h (right_mem_Icc.2 zero_le_one)]
  simp

/-- The vertices of the simplex of a point of a wall are on the wall or at its end. -/
theorem mem_closure_of_mem_support {x y : S.Space} {v : ℕ} (hx : x ∈ wallPoints S)
    (hv : v ∈ S.support x.1) (hy : S.support y.1 = {v}) :
    y ∈ closure (connectedComponentIn (wallPoints S) x) := by
  obtain ⟨w, hw⟩ := id hx
  by_cases h : S.support x.1 = {v}
  · rw [eq_of_support_eq_singleton hy h]
    exact subset_closure (mem_connectedComponentIn hx)
  obtain ⟨u, ⟨hvu, -⟩, hs⟩ := exists_isWallEdge hv (labelAt_ne hw (by decide)) h
  have hf : {v, u} ∈ S.faces := hs ▸ x.2.2.2.1
  obtain ⟨r, hr, he⟩ := exists_eq_edgePoint hf hvu hs
  rw [eq_of_support_eq_singleton hy (support_edgePoint_zero hf)]
  refine closure_mono ((isPreconnected_edgePoint hf (Ioo 0 1)
    ordConnected_Ioo).subset_connectedComponentIn ⟨r, hr, he⟩ ?_)
    (image_closure_subset_closure_image (continuous_edgePoint hf) (mem_image_of_mem _
      (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one)))
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨w, by rw [labelAt, support_edgePoint hf hvu hr, ← hs]; exact hw⟩

/-- The next vertex on a wall is on the wall or at its end. -/
theorem mem_closure_of_isWallEdge {a c : ℕ} (h : IsWallEdge S a c) {x y : S.Space}
    (hx : S.support x.1 = {c}) (hxW : x ∈ wallPoints S) (hy : S.support y.1 = {a}) :
    y ∈ closure (connectedComponentIn (wallPoints S) x) := by
  obtain ⟨hac, w, hw⟩ := h
  have hf : {a, c} ∈ S.faces := mem_faces.2 (by rw [hw]; rfl)
  obtain rfl := eq_of_support_eq_singleton (support_edgePoint_one hf) hx
  rw [eq_of_support_eq_singleton hy (support_edgePoint_zero hf)]
  refine closure_mono ((isPreconnected_edgePoint hf (Ioc 0 1)
    ordConnected_Ioc).subset_connectedComponentIn ⟨1, by norm_num, rfl⟩ ?_)
    (image_closure_subset_closure_image (continuous_edgePoint hf) (mem_image_of_mem _
      (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one)))
  rintro _ ⟨r, hr, rfl⟩
  rcases hr.2.eq_or_lt with rfl | hr'
  · exact hxW
  · exact ⟨w, by rw [labelAt, support_edgePoint hf hac ⟨hr.1, hr'⟩, hw]⟩

/-- A puncture of a wall is on the wall or at its end. -/
theorem mem_closure_of_isOn {x y : S.Space} {w : L 2} (hx : S.labelAt x = some ⟨2, w⟩)
    (h : IsOn S q (S.support x.1)) (hy : S.support y.1 = {(marks q.1)[q.2]}) :
    y ∈ closure (connectedComponentIn (wallPoints S) x) := by
  obtain ⟨v, hv, h⟩ := h
  have hx' : S.label (S.support x.1) = some ⟨2, w⟩ := hx
  rw [hx'] at h
  generalize (marks q.1)[q.2] = p at h hy
  induction h using Relation.ReflTransGen.head_induction_on generalizing y with
  | refl => exact mem_closure_of_mem_support ⟨w, hx⟩ hv hy
  | @head a c h _ ih =>
    by_cases hac : a = c
    · subst hac
      exact ih hy
    obtain ⟨z, hz⟩ := exists_support_eq (mem_faces.2 (by rw [h.1]; rfl) : {c} ∈ S.faces)
    have hz' : z ∈ wallPoints S := ⟨w, by rw [labelAt, hz, h.1]⟩
    rw [connectedComponentIn_eq (mem_connectedComponentIn_of_mem_closure hz' (ih hz))]
    exact mem_closure_of_isWallEdge ⟨hac, w, h.2⟩ hz hz' hy

/-- The points of a path of edges of walls are in one component of the walls without the points of
`F`. -/
theorem mem_connectedComponentIn_of_isChain {F : Set S.Space}
    (hF : ∀ z ∈ F, ∃ v, S.support z.1 = {v}) {l : List ℕ} :
    ∀ {a : ℕ} {x y : S.Space}, (a :: l).IsChain (IsWallEdge S) →
      (∀ v ∈ a :: l, ∀ z : S.Space, S.support z.1 = {v} → z ∈ wallPoints S \ F) →
      S.support x.1 = {a} → S.support y.1 = {(a :: l).getLast (by simp)} →
        y ∈ connectedComponentIn (wallPoints S \ F) x := by
  induction l with
  | nil =>
    intro a x y _ hv hx hy
    rw [eq_of_support_eq_singleton hy hx]
    exact mem_connectedComponentIn (hv a (by simp) x hx)
  | cons c l ih =>
    intro a x y hc hv hx hy
    obtain ⟨⟨hac, w, hw⟩, hc⟩ := List.isChain_cons_cons.1 hc
    have hf : {a, c} ∈ S.faces := mem_faces.2 (by rw [hw]; rfl)
    have h := ih hc (fun v hv' => hv v (List.mem_cons_of_mem a hv')) (support_edgePoint_one hf)
      (by simpa using hy)
    rwa [← connectedComponentIn_eq ((isPreconnected_edgePoint hf (Icc 0 1)
      ordConnected_Icc).subset_connectedComponentIn ?_ ?_ ⟨1, by norm_num, rfl⟩)] at h
    · exact ⟨0, by norm_num, eq_of_support_eq_singleton (support_edgePoint_zero hf) hx⟩
    · rintro _ ⟨r, hr, rfl⟩
      rcases hr.1.eq_or_lt with rfl | h₀
      · exact hv a (by simp) _ (support_edgePoint_zero hf)
      rcases hr.2.eq_or_lt with rfl | h₁
      · exact hv c (by simp) _ (support_edgePoint_one hf)
      have hs := support_edgePoint hf hac ⟨h₀, h₁⟩
      refine ⟨⟨w, by rw [labelAt, hs, hw]⟩, fun h => ?_⟩
      obtain ⟨v, hv⟩ := hF _ h
      exact absurd (congrArg Finset.card (hs.symm.trans hv)) (by simp [Finset.card_pair hac])

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} (d : SphereDrawing P E)

/-- The vertices of a decorated sphere have the neighbourhoods of its labels. -/
theorem isModelledAt_sphere :
    ∀ v ∈ d.sphere.vertices, IsModelledAt (higherData P E).adjacency d.sphere v := by
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  exact isModelledAt_of_isDefectSphere hT hT'

theorem frontier_sphere : d.sphere.Frontier :=
  frontier_of_isModelledAt (higherData P E).exists_isDefectSphere d.sphere (isModelledAt_sphere d)

/-- The punctures of lines and walls are in the strata of dimension zero and one. -/
theorem label_mark (q : Puncture d.marks) :
    (∃ x, d.strand q.1 q.2 = .inl x ∧ d.sphere.label {(d.marks q.1)[q.2]} = some ⟨1, x.1⟩ ∧
      d.sphere.orient {(d.marks q.1)[q.2]} = if q.1 then 1 else -1) ∨
    ∃ w, d.strand q.1 q.2 = .inr w ∧ d.sphere.label {(d.marks q.1)[q.2]} = some ⟨2, w.1.1⟩ := by
  have h := (d.isPuncture q.1 q.2).label_point
  match hs : d.strand q.1 q.2, h with
  | .inl x, h => exact .inl ⟨x, rfl, h⟩
  | .inr w, h => exact .inr ⟨w, rfl, h.1⟩

theorem exists_support_eq_mark (q : Puncture d.marks) :
    ∃ x : d.sphere.Space, d.sphere.support x.1 = {(d.marks q.1)[q.2]} :=
  exists_support_eq (mem_faces.2 (by
    rcases label_mark d q with ⟨x, -, h, -⟩ | ⟨w, -, h⟩ <;> rw [h] <;> rfl))

/-- The points of lines are punctures. -/
theorem exists_puncture {x : d.sphere.Space} {l} (hx : d.sphere.labelAt x = some ⟨1, l⟩) :
    ∃ q : Puncture d.marks, d.sphere.support x.1 = {(d.marks q.1)[q.2]} := by
  obtain ⟨v, hv⟩ : ∃ v, d.sphere.support x.1 = {v} := Finset.card_eq_one.1 (le_antisymm
    (Nat.le_of_succ_le_succ (d.sphere.card_le hx)) (nonempty_of_mem_faces x.2.2.2.1).card_pos)
  rw [labelAt, hv] at hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (d.mem_marks v l hx)
  exact ⟨⟨_, i, hi⟩, hv.trans (congrArg _ he.symm)⟩

/-- All punctures on a wall are its own if and only if it is closed. -/
theorem forall_isRight_iff {x : d.sphere.Space} (hx : x ∈ wallPoints d.sphere) :
    (∀ q, IsOn d.sphere q (d.sphere.support x.1) → (d.strand q.1 q.2).isRight) ↔
      closure (connectedComponentIn (wallPoints d.sphere) x) ⊆ wallPoints d.sphere := by
  have hF := frontier_sphere d
  obtain ⟨w, hw⟩ := hx
  refine ⟨fun h p hp => ?_, fun h q hq => ?_⟩
  · obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 p.2.2.2.1
    match i, z, hz with
    | 0, z, _ => exact z.elim
    | 1, z, hz =>
      obtain ⟨q, hv⟩ := exists_puncture d hz
      obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 hp _ ((isOpen_star _).mem_nhds hv.ge)
      have hqx := (isOn_iff_of_isPreconnected (q := q) hF isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hyC (mem_connectedComponentIn ⟨w, hw⟩)).1
          ⟨_, Finset.singleton_subset_iff.1 hy, .refl⟩
      rcases label_mark d q with ⟨z, hz', -⟩ | ⟨z', -, hz'⟩
      · have h' := h q hqx
        rw [hz'] at h'
        simp at h'
      · rw [hv, hz'] at hz
        simpa using congrArg Sigma.fst (Option.some.inj hz)
    | 2, z, hz => exact ⟨z, hz⟩
    | 3, z, hz =>
      obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 hp _ (eventually_labelAt_eq hF hz)
      obtain ⟨w', hw'⟩ := connectedComponentIn_subset _ _ hyC
      exact (labelAt_ne hw' (by decide) z hy).elim
  · rcases label_mark d q with ⟨z, -, hz, -⟩ | ⟨z, hz, -⟩
    · obtain ⟨y, hy⟩ := exists_support_eq (mem_faces.2 (by rw [hz]; rfl) :
        {(d.marks q.1)[q.2]} ∈ d.sphere.faces)
      obtain ⟨w', hw'⟩ := h (mem_closure_of_isOn hw hq hy)
      rw [labelAt, hy, hz] at hw'
      simpa using congrArg Sigma.fst (Option.some.inj hw')
    · rw [hz]
      rfl

end ComplementaryLemmas.RTDefect
