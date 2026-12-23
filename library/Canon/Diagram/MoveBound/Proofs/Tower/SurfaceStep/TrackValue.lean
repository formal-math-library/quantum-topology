/-
The values of tracks through matched components of two cut surfaces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Carriers
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutValue
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Pullback
import Canon.Lemmas.LowDimensionalTopology.Tower.PathEquivalence

/-!
# The values of tracks

On a component of the cut of an anchored lettered surface the values between anchors are the
differences of a potential.  A copy over a carrier vertex of a point and a carrier vertex of the
point among the old triangles then have a value that does not depend on the copy, and a walk
through two matched components carries the quotient of two such values.

## Main definitions

* `LowDimensionalTopology.Tower.anchorValue`: the value of a copy against an old vertex.

## Main results

* `LowDimensionalTopology.Tower.anchorValue_mul`: its change from point to point.
* `LowDimensionalTopology.Tower.exists_arcEdge`: an edge of an arc under a point carried by arcs.
* `LowDimensionalTopology.Tower.exists_track`: **the track through two components**.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A connected set of triangles joins two of its vertices by a short walk. -/
theorem exists_walk_of_isConnected {γ : Type*} [DecidableEq γ] {D : Finset (Finset γ)}
    (hD : IsConnected D) {p q : γ} (hp : p ∈ TriangleSurface.vertices D)
    (hq : q ∈ TriangleSurface.vertices D) :
    ∃ w : List γ, w.head? = some p ∧ w.getLast? = some q ∧
      w.IsChain (fun x y => ∃ f ∈ D, x ∈ f ∧ y ∈ f) ∧
      w.length ≤ (TriangleSurface.vertices D).card := by
  classical
  let r : TriangleSurface.vertices D → TriangleSurface.vertices D → Prop := fun x y =>
    ∃ f ∈ D, (x : γ) ∈ f ∧ (y : γ) ∈ f
  have hjoin : ∃ hq : q ∈ TriangleSurface.vertices D, Relation.EqvGen r ⟨p, hp⟩ ⟨q, hq⟩ := by
    refine vertex_induction hD
      (P := fun v => ∃ hv : v ∈ TriangleSurface.vertices D, Relation.EqvGen r ⟨p, hp⟩ ⟨v, hv⟩)
      (fun e he a ha b hb ⟨hav, h⟩ => ?_) hp ⟨hp, .refl _⟩ hq
    obtain ⟨-, f, hf, hef⟩ := TriangleSurface.mem_edges.1 he
    exact ⟨TriangleSurface.mem_vertices.2 ⟨f, hf, hef hb⟩,
      h.trans _ _ _ (.rel _ _ ⟨f, hf, hef ha, hef hb⟩)⟩
  obtain ⟨hq', hpq⟩ := hjoin
  obtain ⟨l, h₀, h₁, hc, hlen⟩ :=
    exists_chain_length_le_card (fun x y ⟨f, hf, hx, hy⟩ => ⟨f, hf, hy, hx⟩) hpq
  exact ⟨l.map Subtype.val, by rw [List.head?_map, h₀]; rfl, by rw [List.getLast?_map, h₁]; rfl,
    (List.isChain_map _).2 hc, by simpa using hlen⟩

/-- A walk along which the values are differences of a potential has the difference as value. -/
theorem walkProd_map_of_potential {γ β G : Type*} [Group G] {σ : β → β → G} {g : γ → β}
    {A : γ → G} {r : γ → γ → Prop} (h : ∀ x y, r x y → σ (g x) (g y) = A x * (A y)⁻¹) :
    ∀ {w : List γ} {p q : γ}, w.head? = some p → w.getLast? = some q → w.IsChain r →
      walkProd σ (w.map g) = A p * (A q)⁻¹
  | [], _, _, h₀, _, _ => by simp at h₀
  | [x], p, q, h₀, h₁, _ => by
    obtain rfl : x = p := by simpa using h₀
    obtain rfl : x = q := by simpa using h₁
    simp [walkProd_singleton]
  | x :: y :: w, p, q, h₀, h₁, hc => by
    obtain rfl : x = p := by simpa using h₀
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
    rw [List.map_cons, List.map_cons, walkProd_cons_cons, ← List.map_cons,
      walkProd_map_of_potential h (w := y :: w) (p := y) (q := q) rfl
        (by simpa [List.getLast?_cons_cons] using h₁) hc', h x y hxy]
    group

variable {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]

/-- The value of a copy with a potential against an old vertex. -/
def anchorValue (φ : V → V → G) (ρ : V → V) (A : V × Option Bool → G) (p : V × Option Bool)
    (a : V) : G :=
  (A p)⁻¹ * φ (ρ p.1) a

variable [DecidableEq V] {κ : Type*} {T S : Finset (Finset V)} {M t : Finset V}
  {ψ : V → V → FreeGroup κ} {D : Finset (Finset (V × Option Bool))} {ρ : V → V} {z z' : V}

/-- The points under a part of the cut are under its triangles. -/
theorem exists_cut_triangle (hD : D ⊆ cutSurface S M ψ)
    (hz : z ∈ ⋃ f ∈ D, convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool)))) :
    ∃ t ∈ S, t.image (cutLift S M ψ t) ∈ D ∧ z ∈ convexHull ℝ (t : Set V) := by
  simp only [Set.mem_iUnion] at hz
  obtain ⟨f, hf, hzf⟩ := hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (hD hf)
  rw [← Finset.coe_image, image_fst_cutLift] at hzf
  exact ⟨t, ht, hf, hzf⟩

/-- A point of a triangle is under its copy. -/
theorem mem_iUnion_fst_cutLift (htD : t.image (cutLift S M ψ t) ∈ D)
    (hz : z ∈ convexHull ℝ (t : Set V)) :
    z ∈ ⋃ f ∈ D, convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool))) := by
  refine Set.mem_iUnion₂.2 ⟨_, htD, ?_⟩
  rwa [← Finset.coe_image, image_fst_cutLift]

/-- A copy over a carrier vertex is a corner of the triangle under the point. -/
theorem eq_cutLift_of_carrier
    (hinj : Set.InjOn Prod.fst (TriangleSurface.vertices D : Set (V × Option Bool)))
    (hS : HasUniqueWeights S) (ht : t ∈ S) (htD : t.image (cutLift S M ψ t) ∈ D)
    (hz : z ∈ convexHull ℝ (t : Set V)) {p : V × Option Bool}
    (hp : p ∈ TriangleSurface.vertices D) (hpz : IsCarrierVertex S z p.1) :
    p = cutLift S M ψ t p.1 ∧ p.1 ∈ t := by
  have hx := hpz.mem_of_mem_convexHull hS ht Finset.Subset.rfl hz
  exact ⟨hinj hp (TriangleSurface.mem_vertices.2 ⟨_, htD, Finset.mem_image_of_mem _ hx⟩)
    cutLift_fst.symm, hx⟩

/-- Anchors of one triangle of the cut span an edge of the old triangles. -/
theorem triangleFill_anchor (hanch : IsAnchored T S ρ) (hD : D ⊆ cutSurface S M ψ)
    {p q : V × Option Bool} (h : ∃ f ∈ D, p ∈ f ∧ q ∈ f) :
    triangleFill T (ρ p.1) (ρ p.1) (ρ q.1) := by
  obtain ⟨f, hf, hp, hq⟩ := h
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (hD hf)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨t₀, ht₀, hρ, -⟩ := hanch t ht
  rw [cutLift_fst, cutLift_fst]
  exact ⟨t₀, ht₀, hρ (Finset.mem_image_of_mem ρ hx), hρ (Finset.mem_image_of_mem ρ hx),
    hρ (Finset.mem_image_of_mem ρ hy)⟩

/-- **The change of the value** from a point to another one in the same triangle. -/
theorem anchorValue_mul {φ : V → V → G} (hφ : IsCocycle T φ) (hT : HasUniqueWeights T)
    (hS : HasUniqueWeights S) (hanch : IsAnchored T S ρ) {A : V × Option Bool → G}
    (hA : ∀ f ∈ D, ∀ p ∈ f, ∀ q ∈ f, φ (ρ p.1) (ρ q.1) = A p * (A q)⁻¹)
    (hinj : Set.InjOn Prod.fst (TriangleSurface.vertices D : Set (V × Option Bool)))
    (ht : t ∈ S) (htD : t.image (cutLift S M ψ t) ∈ D)
    (hz : z ∈ convexHull ℝ (t : Set V)) (hz' : z' ∈ convexHull ℝ (t : Set V)) {a a' : V}
    (ha : IsCarrierVertex T z a) (ha' : IsCarrierVertex T z' a') {p p' : V × Option Bool}
    (hp : p ∈ TriangleSurface.vertices D) (hpz : IsCarrierVertex S z p.1)
    (hp' : p' ∈ TriangleSurface.vertices D) (hpz' : IsCarrierVertex S z' p'.1) :
    anchorValue φ ρ A p a * φ a a' = anchorValue φ ρ A p' a' := by
  obtain ⟨hpe, hpt⟩ := eq_cutLift_of_carrier hinj hS ht htD hz hp hpz
  obtain ⟨hpe', hpt'⟩ := eq_cutLift_of_carrier hinj hS ht htD hz' hp' hpz'
  obtain ⟨t₀, ht₀, hρ, hhull⟩ := hanch t ht
  have hat := ha.mem_of_mem_convexHull hT ht₀ Finset.Subset.rfl (hhull hz)
  have hat' := ha'.mem_of_mem_convexHull hT ht₀ Finset.Subset.rfl (hhull hz')
  have hx := hρ (Finset.mem_image_of_mem ρ hpt)
  have hx' := hρ (Finset.mem_image_of_mem ρ hpt')
  have hval := hA _ htD p (by rw [hpe]; exact Finset.mem_image_of_mem _ hpt) p'
    (by rw [hpe']; exact Finset.mem_image_of_mem _ hpt')
  rw [anchorValue, anchorValue, mul_assoc, hφ.mul t₀ ht₀ _ hx a hat a' hat',
    ← hφ.mul t₀ ht₀ _ hx _ hx' a' hat', hval]
  group

/-- **An edge of an arc** under a point whose carrier vertices are on arcs. -/
theorem exists_arcEdge {β : Type*} [LinearOrder β] {ψ : V → V → FreeGroup (β × β)}
    {lab : V → β × β} {L : V → β → ZMod 2} (hA : IsLetteredSurface S M ψ lab L)
    (hS : HasUniqueWeights S) (ht : t ∈ S) (hz : z ∈ convexHull ℝ (t : Set V)) {x : V}
    (hx : IsCarrierVertex S z x) (hall : ∀ w, IsCarrierVertex S z w → w ∈ arcVertices S M) :
    ∃ e ∈ (edges S).filter (fun e => e ⊆ arcVertices S M ∧ ∀ w ∈ e, lab w = lab x),
      z ∈ convexHull ℝ (e : Set V) := by
  classical
  have hxt := hx.mem_of_mem_convexHull hS ht Finset.Subset.rfl hz
  have hxA := hall x hx
  obtain ⟨u, hu, hsum⟩ := mem_convexHull_iff_exists_weight.1 hz
  have hcar : ∀ y ∈ t, u y ≠ 0 → y ∈ arcVertices S M := fun y _ hne =>
    hall y ⟨t, ht, u, hu, hsum, (hu.nonneg y).lt_of_ne' hne⟩
  have hsmall : ∀ e ⊆ t, (∀ y ∈ t, y ∉ e → u y = 0) → z ∈ convexHull ℝ (e : Set V) :=
    fun e he hout => mem_convexHull_iff_exists_weight.2 ⟨u, ⟨hu.nonneg,
      fun y hy => if hyt : y ∈ t then hout y hyt hy else hu.support y hyt,
      (Finset.sum_subset he hout).trans hu.sum⟩,
      (Finset.sum_subset he fun y hy hye => by rw [hout y hy hye, zero_smul]).trans hsum⟩
  obtain ⟨o, hot, hoM⟩ := hA.marked.exists_old t ht
  have hxM := arcVertices_subset hxA
  by_cases hw : ∃ w ∈ t, w ≠ x ∧ u w ≠ 0
  · obtain ⟨w, hwt, hwx, hw0⟩ := hw
    have hwA := hcar w hwt hw0
    have hsub : ({x, w} : Finset V) ⊆ t := by simp [Finset.insert_subset_iff, hxt, hwt]
    refine ⟨{x, w}, Finset.mem_filter.2 ⟨TriangleSurface.mem_edges.2
      ⟨Finset.card_pair hwx.symm, t, ht, hsub⟩, by simp [Finset.insert_subset_iff, hxA, hwA],
      fun y hy => ?_⟩, hsmall _ hsub fun y hy hyxw => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · rfl
      · obtain rfl := Finset.mem_singleton.1 hy
        exact ((hA.marked.value t ht x hxt hxM y hwt).2 (arcVertices_subset hwA)).2
    · by_contra hy0
      have hyM := arcVertices_subset (hcar y hy hy0)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyxw
      have h3 := hA.surface.card_eq t ht
      have hox : o ≠ x := fun e => hoM (e ▸ hxM)
      have how : o ≠ w := fun e => hoM (e ▸ arcVertices_subset hwA)
      have hoy : o ≠ y := fun e => hoM (e ▸ hyM)
      have h4 : ({o, x, w, y} : Finset V) ⊆ t := by
        simp [Finset.insert_subset_iff, hot, hxt, hwt, hy]
      have h5 := Finset.card_le_card h4
      rw [Finset.card_insert_of_notMem (by simp [hox, how, hoy]),
        Finset.card_eq_three.2 ⟨x, w, y, hwx.symm, Ne.symm hyxw.1, Ne.symm hyxw.2, rfl⟩] at h5
      omega
  · push Not at hw
    obtain ⟨e, he⟩ : ((edges S).filter fun e => x ∈ e ∧ e ⊆ M).Nonempty := Finset.card_pos.1 (by
      rw [hA.marked.card_curve_at hA.surface hA.zero hxM]; split_ifs <;> omega)
    obtain ⟨he, hxe, heM⟩ := Finset.mem_filter.1 he
    have hcurve : e ∈ curveEdges S M := Finset.mem_filter.2 ⟨he, heM⟩
    refine ⟨e, Finset.mem_filter.2 ⟨he, subset_arcVertices hcurve hxe hxA, fun y hy =>
      lab_eq_of_curve hA.marked (.single ⟨e, hcurve, hxe, hy⟩)⟩, ?_⟩
    exact convexHull_mono (by simpa using hxe : ({x} : Set V) ⊆ e) (by
      simpa using hsmall {x} (by simpa using hxt) fun y hy hyx => hw y hy (by simpa using hyx))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A component of a cut has at most three vertices for each triangle. -/
theorem card_vertices_cut_le (hS : IsSurface S) (hD : D ⊆ cutSurface S M ψ) :
    (TriangleSurface.vertices D).card ≤ 3 * S.card := by
  classical
  refine (Finset.card_biUnion_le_card_mul D id 3 fun f hf => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (hD hf)
    exact (Finset.card_image_le).trans (hS.card_eq t ht).le
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left 3 ((Finset.card_le_card hD).trans Finset.card_image_le)

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [DecidableEq W]

/-- **The track through two components.** -/
theorem exists_track {R S' : Finset (Finset W)} {M' : Finset W} {ψ' : W → W → FreeGroup κ}
    {D' : Finset (Finset (W × Option Bool))} {ρ' : W → W} {σ : W → W → G} {f : V → W}
    {π : V → V → List W} {L n : ℕ} (hσ : IsCocycle R σ)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L n f π)
    (hfR : ∀ x ∈ TriangleSurface.vertices T, triangleFill R (f x) (f x) (f x))
    (hS : IsSurface S) (hS' : IsSurface S') (hanch : IsAnchored T S ρ)
    (hanch' : IsAnchored R S' ρ') (hD : D ⊆ cutSurface S M ψ) (hD' : D' ⊆ cutSurface S' M' ψ')
    (hc : IsConnected D) (hc' : IsConnected D') {A : V × Option Bool → G}
    {A' : W × Option Bool → G}
    (hA : ∀ s ∈ D, ∀ p ∈ s, ∀ q ∈ s, pullbackValue T σ π (ρ p.1) (ρ q.1) = A p * (A q)⁻¹)
    (hA' : ∀ s ∈ D', ∀ p ∈ s, ∀ q ∈ s, σ (ρ' p.1) (ρ' q.1) = A' p * (A' q)⁻¹)
    {p p₀ : V × Option Bool} {q q₀ : W × Option Bool} (hp : p ∈ TriangleSurface.vertices D)
    (hp₀ : p₀ ∈ TriangleSurface.vertices D) (hq : q ∈ TriangleSurface.vertices D')
    (hq₀ : q₀ ∈ TriangleSurface.vertices D') (hjoin : ρ' q₀.1 = f (ρ p₀.1))
    (hA₀ : A' q₀ = A p₀) {a : V} (ha : ∃ t ∈ T, ρ p.1 ∈ t ∧ a ∈ t) {b : W}
    (hb : ∃ r ∈ R, ρ' q.1 ∈ r ∧ b ∈ r) :
    ∃ τ, IsTrack (triangleFill R) (4 * (L + 2) * (3 * (S.card + S'.card) + 4)) τ b (f a) ∧
      walkProd σ τ =
        (anchorValue σ ρ' A' q b)⁻¹ * anchorValue (pullbackValue T σ π) ρ A p a := by
  classical
  have hF := isFaceRel_triangleFill R
  obtain ⟨w', hw'₀, hw'₁, hw'c, hw'len⟩ := exists_walk_of_isConnected hc' hq hq₀
  obtain ⟨w, hw₀, hw₁, hwc, hwlen⟩ := exists_walk_of_isConnected hc hp₀ hp
  obtain ⟨r, hr, hqr, hbr⟩ := hb
  obtain ⟨t, ht, hpt, hat⟩ := ha
  set m := w.map (fun x => ρ x.1) ++ [a] with hm
  have hmchain : m.IsChain fun x y => triangleFill T x x y := by
    refine ((List.isChain_map _).2 (hwc.imp fun x y h =>
        triangleFill_anchor (p := x) (q := y) hanch hD h)).append
      (List.isChain_singleton a) fun x hx y hy => ?_
    rw [List.getLast?_map, hw₁, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact hx ▸ hy ▸ ⟨t, ht, hpt, hpt, hat⟩
  have hmhead : m.head? = some (ρ p₀.1) := by
    rw [hm, List.head?_append, List.head?_map, hw₀]
    rfl
  have hmlast : m.getLast? = some a := by simp [hm]
  -- the three pieces
  have h₁ : IsTrack (triangleFill R) 2 [b, ρ' q.1] b (ρ' q.1) :=
    IsTrack.of_edges (w := [b, ρ' q.1]) hF rfl rfl
      (.cons_cons ⟨r, hr, hbr, hbr, hqr⟩ (List.isChain_singleton _))
  have h₂ : IsTrack (triangleFill R) (w'.map fun x => ρ' x.1).length (w'.map fun x => ρ' x.1)
      (ρ' q.1) (ρ' q₀.1) :=
    IsTrack.of_edges hF (by rw [List.head?_map, hw'₀]; rfl)
      (by rw [List.getLast?_map, hw'₁]; rfl)
      ((List.isChain_map _).2 (hw'c.imp fun x y h =>
        triangleFill_anchor (p := x) (q := y) hanch' hD' h))
  have h₃ := hπ.isTrack_walkImage hF hmhead hmlast hmchain le_rfl
  have hp₀T : ρ p₀.1 ∈ TriangleSurface.vertices T := by
    obtain ⟨s, hs, hps⟩ := TriangleSurface.mem_vertices.1 hp₀
    obtain ⟨t₁, ht₁, h₁, -⟩ := triangleFill_anchor hanch hD ⟨s, hs, hps, hps⟩
    exact TriangleSurface.mem_vertices.2 ⟨t₁, ht₁, h₁⟩
  have hjunc : triangleFill R (ρ' q₀.1) (ρ' q₀.1) (ρ' q₀.1) := hjoin ▸ hfR _ hp₀T
  have hqjunc : triangleFill R (ρ' q.1) (ρ' q.1) (ρ' q.1) := ⟨r, hr, hqr, hqr, hqr⟩
  rw [← hjoin] at h₃
  refine ⟨_, ((h₁.append h₂ hqjunc).append h₃ hjunc).mono ?_, ?_⟩
  · have hl₁ := hw'len.trans (card_vertices_cut_le hS' hD')
    have hl₂ := hwlen.trans (card_vertices_cut_le hS hD)
    simp only [hm, List.length_append, List.length_map, List.length_singleton]
    nlinarith [Nat.mul_le_mul_left L hl₂]
  have hglue : ∀ {u v : List W} {x : W}, u.getLast? = some x → v.head? = some x →
      walkProd σ (u ++ v) = walkProd σ u * walkProd σ v := fun hu hv => by
    obtain ⟨l, rfl⟩ := exists_eq_cons hv
    rw [walkProd_join σ _ hu, walkProd_cons_cons, hσ.self, one_mul]
  rw [hglue (h₁.append h₂ hqjunc).last h₃.head, hglue h₁.last h₂.head, walkProd_cons_cons,
    walkProd_singleton, mul_one,
    walkProd_map_of_potential (fun x y ⟨s, hs, hx, hy⟩ => hA' s hs x hx y hy) hw'₀ hw'₁ hw'c,
    walkProd_walkImage hπ hmchain, hm,
    walkProd_join (pullbackValue T σ π) [a] (x := ρ p.1) (by rw [List.getLast?_map, hw₁]; rfl),
    walkProd_map_of_potential (fun x y ⟨s, hs, hx, hy⟩ => hA s hs x hx y hy) hw₀ hw₁ hwc,
    walkProd_cons_cons, walkProd_singleton, mul_one, anchorValue, anchorValue,
    hσ.inv (ρ' q.1) b, hA₀]
  group

end LowDimensionalTopology.Tower
