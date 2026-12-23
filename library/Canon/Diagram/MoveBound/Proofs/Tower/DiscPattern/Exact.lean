/-
The pattern of a simply connected piece is exact.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Arcs
import Canon.Lemmas.NormalSurfaces.Knottedness.SurfaceExact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exactness of the pattern of a cut piece

A closed cochain on the arcs is put on one triangle of each.  It extends to the triangles inside
the cells with sum zero on every tetrahedron, as the polygons bound in their cells, so on a simply
connected piece it is a change of values at the crossed edges.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.isExact_pattern`.
-/

open Set Canon NormalSurfaces.Knottedness PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower.IsPlacedCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : PatternedComplex} {pos : Fin Q.size → E} {K : Geometry.SimplicialComplex ℝ E}
  {h : E → ℝ} {D : Set E} (C : IsPlacedCut Q pos K h D) {a τ t : Finset E} {d e : Fin Q.size}
  {p q : Point C.count}

include C

open scoped Classical in
/-- The links of the arc at a point. -/
def arcLinks (p : Point C.count) : Finset (Finset E) :=
  (C.links (Tower.facet Q pos p.1)).filter fun τ => ∃ a ∈ C.nodes (Tower.facet Q pos p.1),
    a ⊆ τ ∧ C.Joined (Tower.facet Q pos p.1) (C.node p) a

omit [FiniteDimensional ℝ E] in
/-- Membership among the links of an arc. -/
theorem mem_arcLinks : τ ∈ C.arcLinks p ↔ τ ∈ C.links (Tower.facet Q pos p.1) ∧
    ∃ a ∈ C.nodes (Tower.facet Q pos p.1), a ⊆ τ ∧
      C.Joined (Tower.facet Q pos p.1) (C.node p) a := by
  simp [arcLinks]

/-- The two ends of an arc have one set of links. -/
theorem arcLinks_arcFun (p : Point C.count) : C.arcLinks (C.arcFun p) = C.arcLinks p := by
  obtain ⟨h1, -, h3⟩ := C.arcFun_spec p
  ext τ
  rw [C.mem_arcLinks, C.mem_arcLinks, ← facet_congr h1]
  exact and_congr_right' ⟨fun ⟨a, ha, haτ, hj⟩ => ⟨a, ha, haτ, h3.trans hj⟩,
    fun ⟨a, ha, haτ, hj⟩ => ⟨a, ha, haτ, h3.symm.trans hj⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Glued regions see one set of links of an arc. -/
theorem arcLinks_glue (p : Point C.count) :
    C.arcLinks (reversePoint Q.glue Q.glue_glue C.count_glue p) = C.arcLinks p := by
  ext τ
  rw [C.mem_arcLinks, C.mem_arcLinks, fst_reversePoint, C.placed.facet_glue, C.node_glue]

/-- The link at a point is one of its arc. -/
theorem exists_link_at (p : Point C.count) :
    ∃ τ ∈ C.arcLinks p, C.node p ⊆ τ ∧ ∀ τ' ∈ C.links (Tower.facet Q pos p.1),
      C.node p ⊆ τ' → τ' = τ := by
  classical
  have hp : Q.SameRegion p.1 p.1 := Equiv.Perm.SameCycle.refl _ _
  obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1
    (C.card_linksAt_rim (C.node_mem p hp) (C.isRimNode_node p hp))
  obtain ⟨hτl, hτp⟩ := Finset.mem_filter.1 (hτ.symm ▸ Finset.mem_singleton_self τ)
  exact ⟨τ, C.mem_arcLinks.2 ⟨hτl, _, C.node_mem p hp, hτp, C.joined_refl (C.node_mem p hp)⟩,
    hτp, fun τ' h1 h2 => Finset.mem_singleton.1 (hτ ▸ Finset.mem_filter.2 ⟨h1, h2⟩)⟩

/-- In one cell a link is of one arc only. -/
theorem eq_or_eq_of_mem_arcLinks (hp : τ ∈ C.arcLinks p) (hq : τ ∈ C.arcLinks q)
    (hc : Q.cellSetoid p.1 q.1) : q = p ∨ q = C.arcFun p := by
  obtain ⟨hτ, a, ha, haτ, hpa⟩ := C.mem_arcLinks.1 hp
  obtain ⟨hτ', b, hb, hbτ, hqb⟩ := C.mem_arcLinks.1 hq
  obtain ⟨hτP, h3, hτA⟩ := C.mem_links.1 hτ
  have hpq := C.sameRegion_of_cellSetoid (C.piece.mem_faces.1 hτP).1 h3 hτA
    (C.mem_links.1 hτ').2.2 hc
  rw [← facet_congr hpq] at hb hqb
  exact or_iff_not_imp_left.2 fun hne => C.eq_arcFun hpq hne
    ((hpa.trans (C.joined_of_link hτ haτ hbτ ha hb)).trans hqb.symm)

/-- A link is of one arc, seen from one or two glued regions. -/
theorem eq_cases_of_mem_arcLinks (hp : τ ∈ C.arcLinks p) (hq : τ ∈ C.arcLinks q) :
    C.arcLinks q = C.arcLinks p ∧
      ((q = p ∨ q = C.arcFun p) ∨ q = reversePoint Q.glue Q.glue_glue C.count_glue p ∨
        q = reversePoint Q.glue Q.glue_glue C.count_glue (C.arcFun p)) := by
  obtain ⟨hτ, -⟩ := C.mem_arcLinks.1 hp
  obtain ⟨hτP, h3, hτA⟩ := C.mem_links.1 hτ
  rcases C.sameRegion_or_glue (C.piece.mem_faces.1 hτP).1 h3 hτA
    (C.mem_links.1 (C.mem_arcLinks.1 hq).1).2.2 with hs | ⟨-, hs⟩
  · rcases C.eq_or_eq_of_mem_arcLinks hp hq (cellSetoid_of_sameRegion hs) with rfl | rfl
    · exact ⟨rfl, .inl (.inl rfl)⟩
    · exact ⟨C.arcLinks_arcFun p, .inl (.inr rfl)⟩
  · rcases C.eq_or_eq_of_mem_arcLinks (p := reversePoint Q.glue Q.glue_glue C.count_glue p)
      (C.arcLinks_glue p ▸ hp) hq (by
        rw [fst_reversePoint]; exact cellSetoid_of_sameRegion hs) with rfl | rfl
    · exact ⟨C.arcLinks_glue p, .inr (.inl rfl)⟩
    · exact ⟨(C.arcLinks_arcFun _).trans (C.arcLinks_glue p), .inr (.inr (C.arcFun_glue p))⟩

/-- The chosen link of an arc. -/
def chosenLink (p : Point C.count) : Finset E :=
  Classical.epsilon fun τ => τ ∈ C.arcLinks p

/-- The chosen link is one of the arc. -/
theorem chosenLink_mem (p : Point C.count) : C.chosenLink p ∈ C.arcLinks p :=
  Classical.epsilon_spec (p := fun τ => τ ∈ C.arcLinks p)
    (let ⟨τ, hτ, _⟩ := C.exists_link_at p; ⟨τ, hτ⟩)

omit [FiniteDimensional ℝ E] in
/-- A crossed triangle of a cell is inside it or in one of its polygons. -/
theorem inner_or_facet (hτ : τ ∈ K.faces) (hd : (τ : Set E) ⊆ cellBody Q pos d) :
    (∀ e, ¬ (τ : Set E) ⊆ Tower.facet Q pos e) ∨
      ∃ e, Q.cellSetoid d e ∧ (τ : Set E) ⊆ Tower.facet Q pos e := by
  rcases C.facet_or_unique hτ hd with he | hu
  · exact .inr he
  · by_cases hex : ∃ e, (τ : Set E) ⊆ Tower.facet Q pos e
    · obtain ⟨e, he⟩ := hex
      exact .inr ⟨e, hu e (he.trans (facet_subset_cellBody (Setoid.refl' _ _))), he⟩
    · exact .inl fun e he => hex ⟨e, he⟩

open scoped Classical in
/-- A crossed edge of a tetrahedron is in two crossed triangles of it. -/
theorem card_between (ha : a ∈ C.piece.faces) (ha₂ : a.card = 2) (ht : t ∈ C.piece.faces)
    (ht₄ : t.card = 4) (hat : a ⊆ t) :
    (C.piece.faces.filter fun τ => τ.card = 3 ∧ a ⊆ τ ∧ τ ⊆ t).card = 2 := by
  have hac := (C.piece.mem_faces.1 ha).2.1
  rw [← show (t \ a).card = 2 by rw [Finset.card_sdiff_of_subset hat]; omega]
  refine (Finset.card_bij (fun v _ => t.erase v) (fun v hv => ?_) (fun v hv w hw he => ?_)
    fun τ hτ => ?_).symm
  · obtain ⟨hvt, hva⟩ := Finset.mem_sdiff.1 hv
    have hsub : a ⊆ t.erase v := Finset.subset_erase.2 ⟨hat, hva⟩
    exact Finset.mem_filter.2 ⟨C.piece.mem_faces_of_subset ht (Finset.erase_subset _ _)
      (hac.mono hsub), by rw [Finset.card_erase_of_mem hvt]; omega, hsub, Finset.erase_subset _ _⟩
  · exact Finset.erase_injOn t (Finset.mem_coe.2 (Finset.mem_sdiff.1 hv).1)
      (Finset.mem_coe.2 (Finset.mem_sdiff.1 hw).1) he
  · obtain ⟨-, hτ₃, haτ, hτt⟩ := Finset.mem_filter.1 hτ
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (t \ τ).card = 1 by
      rw [Finset.card_sdiff_of_subset hτt]; omega)
    obtain ⟨hvt, hvτ⟩ := Finset.mem_sdiff.1 (hv.symm.subset (Finset.mem_singleton_self v))
    exact ⟨v, Finset.mem_sdiff.2 ⟨hvt, fun hva => hvτ (haτ hva)⟩, (Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.2 ⟨hτt, hvτ⟩) (by rw [Finset.card_erase_of_mem hvt]; omega)).symm⟩

open scoped Classical in
/-- The values on the tetrahedra at a triangle in a cell. -/
def cellSum (B : Finset E → ZMod 2) (d : Fin Q.size) (τ : Finset E) : ZMod 2 :=
  ∑ t ∈ C.piece.faces with t.card = 4 ∧ τ ⊆ t ∧ (t : Set E) ⊆ cellBody Q pos d, B t

open scoped Classical in
/-- Values that agree across the triangles inside the cells add to zero on the sides at a crossed
edge. -/
theorem sum_cellSum {B : Finset E → ZMod 2} (hB : ∀ τ ∈ C.piece.faces, τ.card = 3 →
      (∀ e, ¬ (τ : Set E) ⊆ Tower.facet Q pos e) →
      ∑ t ∈ C.piece.faces with t.card = 4 ∧ τ ⊆ t, B t = 0)
    (ha : a ∈ C.piece.faces) (ha₂ : a.card = 2) (d : Fin Q.size) :
    ∑ τ ∈ C.piece.faces with τ.card = 3 ∧ a ⊆ τ ∧
      ∃ e, Q.cellSetoid d e ∧ (τ : Set E) ⊆ Tower.facet Q pos e, C.cellSum B d τ = 0 := by
  have hall : ∑ τ ∈ C.piece.faces with τ.card = 3 ∧ a ⊆ τ, C.cellSum B d τ = 0 := by
    simp only [cellSum]
    rw [Finset.sum_comm' (t' := C.piece.faces.filter fun t =>
        t.card = 4 ∧ a ⊆ t ∧ (t : Set E) ⊆ cellBody Q pos d)
      (s' := fun t => C.piece.faces.filter fun τ => τ.card = 3 ∧ a ⊆ τ ∧ τ ⊆ t)]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨htP, ht₄, hat, -⟩ := Finset.mem_filter.1 ht
      rw [Finset.sum_const, C.card_between ha ha₂ htP ht₄ hat, two_nsmul,
        CharTwo.add_self_eq_zero]
    · intro τ t
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hτ, h3, haτ⟩, ht, h4, hτt, hts⟩ =>
          ⟨⟨hτ, h3, haτ, hτt⟩, ht, h4, haτ.trans hτt, hts⟩,
        fun ⟨⟨hτ, h3, haτ, hτt⟩, ht, h4, _, hts⟩ => ⟨⟨hτ, h3, haτ⟩, ht, h4, hτt, hts⟩⟩
  refine Eq.trans (Finset.sum_subset (fun τ hτ => ?_) fun τ hτ hτ' => ?_) hall
  · obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hτ
    exact Finset.mem_filter.2 ⟨h1, h2, h3⟩
  obtain ⟨hτP, h3, haτ⟩ := Finset.mem_filter.1 hτ
  have hτK := (C.piece.mem_faces.1 hτP).1
  by_cases hτd : (τ : Set E) ⊆ cellBody Q pos d
  swap
  · exact Finset.sum_eq_zero fun t ht => absurd ((Finset.coe_subset.2
      (Finset.mem_filter.1 ht).2.2.1).trans (Finset.mem_filter.1 ht).2.2.2) hτd
  rcases C.inner_or_facet hτK hτd with hin | he
  swap
  · exact absurd (Finset.mem_filter.2 ⟨hτP, h3, haτ, he⟩) hτ'
  refine Eq.trans (Finset.sum_congr (Finset.filter_congr fun t ht => ?_) fun _ _ => rfl)
    (hB τ hτP h3 hin)
  refine ⟨fun ⟨h4, hτt, _⟩ => ⟨h4, hτt⟩, fun ⟨h4, hτt⟩ => ⟨h4, hτt, ?_⟩⟩
  obtain ⟨e, he⟩ := C.exists_cell (C.piece.mem_faces.1 ht).1
  rcases C.facet_or_unique hτK hτd with ⟨f, -, hf⟩ | hu
  · exact absurd hf (hin f)
  · rw [cellBody_congr (hu e ((Finset.coe_subset.2 hτt).trans he))]
    exact he

open scoped Classical in
/-- Such values are one along an arc and across the edge at its ends. -/
theorem cellSum_spec {B : Finset E → ZMod 2} (hB : ∀ τ ∈ C.piece.faces, τ.card = 3 →
      (∀ e, ¬ (τ : Set E) ⊆ Tower.facet Q pos e) →
      ∑ t ∈ C.piece.faces with t.card = 4 ∧ τ ⊆ t, B t = 0) (p : Point C.count) :
    (∀ τ ∈ C.arcLinks p, C.cellSum B p.1 τ = C.cellSum B p.1 (C.chosenLink p)) ∧
      C.cellSum B p.1 (C.chosenLink (reversePoint Q.flip Q.flip_flip C.count_flip p)) =
        C.cellSum B p.1 (C.chosenLink p) := by
  -- along an arc
  have key : ∀ r : Point C.count, Q.cellSetoid p.1 r.1 → ∀ τ ∈ C.arcLinks r,
      ∀ σ ∈ C.links (Tower.facet Q pos r.1), C.node r ⊆ σ →
        C.cellSum B p.1 τ = C.cellSum B p.1 σ := by
    intro r hr τ hτ σ hσ hrσ
    set A := Tower.facet Q pos r.1
    have hat : ∀ a ∈ C.nodes A, ∀ τ₁ ∈ C.links A, ∀ τ₂ ∈ C.links A, a ⊆ τ₁ → a ⊆ τ₂ →
        C.cellSum B p.1 τ₁ = C.cellSum B p.1 τ₂ := by
      intro a ha τ₁ h1 τ₂ h2 ha1 ha2
      by_cases hra : IsRimNode Q pos r.1 a
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (C.card_linksAt_rim ha hra)
        have hm : ∀ {τ'}, τ' ∈ C.links A → a ⊆ τ' → τ' = u := fun hl hs =>
          Finset.mem_singleton.1 (hu.subset (Finset.mem_filter.2 ⟨hl, hs⟩))
        rw [hm h1 ha1, hm h2 ha2]
      by_cases h12 : τ₁ = τ₂
      · rw [h12]
      obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 ha
      have hset : (C.piece.faces.filter fun τ => τ.card = 3 ∧ a ⊆ τ ∧
          ∃ e, Q.cellSetoid p.1 e ∧ (τ : Set E) ⊆ Tower.facet Q pos e) = {τ₁, τ₂} := by
        rw [Finset.eq_of_subset_of_card_le (s := {τ₁, τ₂}) (t := (C.links A).filter (a ⊆ ·))
          (by simp [Finset.insert_subset_iff, h1, h2, ha1, ha2])
          (by rw [C.card_linksAt_inner ha hra, Finset.card_pair h12])]
        ext τ'
        simp only [Finset.mem_filter, C.mem_links]
        refine ⟨fun ⟨hP, h3, haτ', e, hce, he⟩ => ⟨⟨hP, h3, ?_⟩, haτ'⟩,
          fun ⟨⟨hP, h3, hA⟩, haτ'⟩ => ⟨hP, h3, haτ', r.1, hr, hA⟩⟩
        have hxe : zeroPoint K h a ∈ Tower.facet Q pos e :=
          mem_facet_of_subset ((Finset.coe_subset.2 haτ').trans he) (C.zeroPoint_spec haP).1
        rcases C.placed.region_of_mem_inner r.1 e
          ⟨_, C.mem_interior_of_not_rim ha hra, hxe⟩ with hs | ⟨hk, hs⟩
        · rwa [show A = Tower.facet Q pos e from facet_congr hs]
        · exact absurd (Setoid.trans' _ (Setoid.trans' _ (Setoid.symm' _ hr) hce)
            (Setoid.symm' _ (cellSetoid_of_sameRegion hs))) (C.placed.not_cellSetoid_glue hk)
      have hsum := C.sum_cellSum hB haP ha₂ p.1
      rw [hset, Finset.sum_pair h12] at hsum
      exact CharTwo.add_eq_zero.1 hsum
    obtain ⟨hτA, a, ha, haτ, hra⟩ := C.mem_arcLinks.1 hτ
    let g : Finset E → ZMod 2 → Prop := fun c s =>
      ∀ τ' ∈ C.links A, c ⊆ τ' → C.cellSum B p.1 τ' = s
    have hg : g (C.node r) = g a := by
      refine C.eq_of_joined (g := g) (fun τ₀ hτ₀ b hb b' hb' hbτ hb'τ => funext fun s => ?_) hra
      exact propext ⟨fun hs τ' hτ' h' => (hat b' hb' τ' hτ' τ₀ hτ₀ h' hb'τ).trans (hs τ₀ hτ₀ hbτ),
        fun hs τ' hτ' h' => (hat b hb τ' hτ' τ₀ hτ₀ h' hbτ).trans (hs τ₀ hτ₀ hb'τ)⟩
    have h1 : g a (C.cellSum B p.1 σ) := hg ▸ fun τ' hτ' h' =>
      hat _ (C.node_mem r (Equiv.Perm.SameCycle.refl _ _)) τ' hτ' σ hσ h' hrσ
    exact h1 τ hτA haτ
  obtain ⟨σ, hσ, hpσ, -⟩ := C.exists_link_at p
  have hσA := (C.mem_arcLinks.1 hσ).1
  refine ⟨fun τ hτ => (key p (Setoid.refl' _ _) τ hτ σ hσA hpσ).trans
    (key p (Setoid.refl' _ _) _ (C.chosenLink_mem p) σ hσA hpσ).symm, ?_⟩
  -- across the edge
  set p' := reversePoint Q.flip Q.flip_flip C.count_flip p
  have hp'1 : p'.1 = Q.flip p.1 := fst_reversePoint _ _ p
  have hnode : C.node p' = C.node p := C.node_flip p
  obtain ⟨σ', hσ', hpσ', huσ'⟩ := C.exists_link_at p'
  have hσ'A := (C.mem_arcLinks.1 hσ').1
  have hc' : Q.cellSetoid p.1 p'.1 := by
    rw [hp'1]; exact StateCircles.circleSetoid_right _ _ _
  rw [key p' hc' _ (C.chosenLink_mem p') σ' hσ'A hpσ',
    key p (Setoid.refl' _ _) _ (C.chosenLink_mem p) σ hσA hpσ]
  obtain ⟨haP, ha₂, haseg⟩ := C.mem_nodes.1 (C.node_spec p).1
  have hne : σ ≠ σ' := fun e => by
    obtain ⟨hP, h3, hA⟩ := C.mem_links.1 hσA
    have := C.sameRegion_of_cellSetoid (C.piece.mem_faces.1 hP).1 h3 hA
      (e ▸ (C.mem_links.1 hσ'A).2.2) hc'
    rw [hp'1] at this
    exact C.placed.not_sameRegion_flip _ this
  have hset : (C.piece.faces.filter fun τ => τ.card = 3 ∧ C.node p ⊆ τ ∧
      ∃ e, Q.cellSetoid p.1 e ∧ (τ : Set E) ⊆ Tower.facet Q pos e) = {σ, σ'} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hP, h3, hpτ, e, hce, he⟩
      rcases C.placed.region_of_mem_openEdge p.1 e hce ⟨_, C.zeroPoint_mem_openEdge
        (C.node_spec p).1, mem_facet_of_subset ((Finset.coe_subset.2 hpτ).trans he)
          (C.zeroPoint_spec haP).1⟩ with hs | hs
      · obtain ⟨σ₀, -, -, hu₀⟩ := C.exists_link_at p
        have hmem : τ ∈ C.links (Tower.facet Q pos p.1) :=
          C.mem_links.2 ⟨hP, h3, by rw [facet_congr hs]; exact he⟩
        exact .inl ((hu₀ τ hmem hpτ).trans (hu₀ σ hσA hpσ).symm)
      · refine .inr (huσ' τ (C.mem_links.2 ⟨hP, h3, ?_⟩) (hnode.symm ▸ hpτ))
        rw [hp'1, facet_congr hs]
        exact he
    · rintro (rfl | rfl)
      · obtain ⟨hP, h3, hA⟩ := C.mem_links.1 hσA
        exact ⟨hP, h3, hpσ, p.1, Setoid.refl' _ _, hA⟩
      · obtain ⟨hP, h3, hA⟩ := C.mem_links.1 hσ'A
        exact ⟨hP, h3, hnode ▸ hpσ', p'.1, hc', hA⟩
  have hsum := C.sum_cellSum hB haP ha₂ p.1
  rw [hset, Finset.sum_pair hne] at hsum
  exact (CharTwo.add_eq_zero.1 hsum).symm

variable [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]

/-- **The pattern of a simply connected piece is exact.** -/
theorem isExact_pattern (hcap : ∀ d, Q.kind d = .cap → C.count d = 0) :
    (C.pattern hcap).IsExact := by
  classical
  intro z hz
  have hzarc : ∀ p, z (C.arcFun p) = z p := hz.arc
  have hzglue : ∀ p, z (reversePoint Q.glue Q.glue_glue C.count_glue p) = z p := hz.glue
  let c : Finset E → ZMod 2 := fun τ =>
    if hex : ∃ p, C.chosenLink p = τ then z hex.choose else 0
  have hc : ∀ p, c (C.chosenLink p) = z p := fun p => by
    have hex : ∃ q, C.chosenLink q = C.chosenLink p := ⟨p, rfl⟩
    simp only [c, dif_pos hex]
    have hq : C.chosenLink p ∈ C.arcLinks hex.choose :=
      (congrArg (fun τ => τ ∈ C.arcLinks hex.choose) hex.choose_spec).mp (C.chosenLink_mem _)
    rcases (C.eq_cases_of_mem_arcLinks (C.chosenLink_mem p) hq).2 with (e | e) | e | e <;> rw [e]
    exacts [hzarc p, hzglue p, (hzglue _).trans (hzarc p)]
  set Inn := C.piece.faces.filter fun τ : Finset E =>
    τ.card = 3 ∧ ∀ e, ¬ (τ : Set E) ⊆ Tower.facet Q pos e with hInn
  set Tet := C.piece.faces.filter fun t : Finset E => t.card = 4 with hTet
  set Tri := C.piece.faces.filter fun τ : Finset E => τ.card = 3 with hTri
  let δ : (Inn → ZMod 2) →ₗ[ZMod 2] (Tet → ZMod 2) :=
    { toFun := fun y t => ∑ τ : Inn, if τ.1 ⊆ t.1 then y τ else 0
      map_add' := fun y y' => funext fun t => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by split <;> simp
      map_smul' := fun r y => funext fun t => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite,
          mul_zero] }
  let r : Tet → ZMod 2 := fun t => ∑ τ ∈ Tri with τ ⊆ t.1, c τ
  obtain ⟨y, hy⟩ : r ∈ LinearMap.range δ := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range δ) _).1
      fun φ hφ => ?_
    let B : Finset E → ZMod 2 := fun t =>
      if ht : t ∈ Tet then φ (Pi.single ⟨t, ht⟩ 1) else 0
    have hφB : ∀ v : Tet → ZMod 2, φ v = ∑ t : Tet, B t.1 * v t := fun v => by
      conv_lhs => rw [show v = ∑ t : Tet, v t • (Pi.single t 1 : Tet → ZMod 2) from
        funext fun t => by simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [map_smul, smul_eq_mul, mul_comm]; simp [B, t.2]
    have hB : ∀ τ ∈ C.piece.faces, τ.card = 3 → (∀ e, ¬ (τ : Set E) ⊆ Tower.facet Q pos e) →
        ∑ t ∈ C.piece.faces with t.card = 4 ∧ τ ⊆ t, B t = 0 := by
      intro τ hτ h3 hin
      have hτI : τ ∈ Inn := Finset.mem_filter.2 ⟨hτ, h3, hin⟩
      have hann := (Submodule.mem_dualAnnihilator φ).1 hφ _ ⟨Pi.single ⟨τ, hτI⟩ 1, rfl⟩
      rw [hφB] at hann
      rw [← Finset.filter_filter, ← hTet, ← hann, Finset.sum_filter, ← Finset.sum_coe_sort Tet]
      refine Finset.sum_congr rfl fun t _ => ?_
      show _ = B t.1 * ∑ σ : Inn, if σ.1 ⊆ t.1 then (Pi.single ⟨τ, hτI⟩ 1 : Inn → ZMod 2) σ else 0
      rw [Finset.sum_eq_single ⟨τ, hτI⟩ (fun σ _ hσ => by simp [Pi.single_eq_of_ne hσ])
        fun hn => absurd (Finset.mem_univ _) hn]
      simp
    let m : Point C.count → ZMod 2 := fun p => C.cellSum B p.1 (C.chosenLink p)
    have hm1 : ∀ p, m (C.arcFun p) = m p := fun p => by
      have hl : C.chosenLink (C.arcFun p) = C.chosenLink p :=
        congrArg (fun s => Classical.epsilon fun τ => τ ∈ s) (C.arcLinks_arcFun p)
      simp only [m, hl, cellSum,
        cellBody_congr (pos := pos) (cellSetoid_of_sameRegion (C.arcFun_spec p).1)]
    have hm2 : ∀ p, m (reversePoint Q.flip Q.flip_flip C.count_flip p) = m p := fun p => by
      simp only [m, fst_reversePoint]
      refine Eq.trans ?_ (C.cellSum_spec hB p).2
      simp only [cellSum, cellBody_congr (pos := pos) (show Q.cellSetoid (Q.flip p.1) p.1 from
        Setoid.symm' _ (StateCircles.circleSetoid_right _ _ _))]
    have h0 := Pattern.IsClosedCochain.sum_mul_eq_zero _ hz (m := m) hm1 hm2
    rw [hφB]
    refine Eq.trans ?_ h0
    -- both sums, tetrahedron by tetrahedron
    let hv : Point C.count → ZMod 2 := fun p => (C.pattern hcap).halfValue z p
    have hhv : ∀ p, hv p + hv (C.arcFun p) = z p := (C.pattern hcap).halfValue_add_arc hz.arc
    have hL : ∀ t : Tet, r t =
        ∑ p : Point C.count with C.chosenLink p ⊆ t.1 ∧ (t.1 : Set E) ⊆ cellBody Q pos p.1,
          hv p := by
      rintro ⟨t, ht⟩
      obtain ⟨htP, ht4⟩ := Finset.mem_filter.1 ht
      have htK := (C.piece.mem_faces.1 htP).1
      simp only [r]
      rw [← Finset.sum_fiberwise_of_maps_to (g := C.chosenLink)
        (t := Tri.filter (· ⊆ t)) fun p hp => Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨(C.mem_links.1 (C.mem_arcLinks.1 (C.chosenLink_mem p)).1).1,
            (C.mem_links.1 (C.mem_arcLinks.1 (C.chosenLink_mem p)).1).2.1⟩,
            (Finset.mem_filter.1 hp).2.1⟩]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      obtain ⟨hτT, hτt⟩ := Finset.mem_filter.1 hτ
      rw [Finset.filter_filter]
      by_cases hex : ∃ p : Point C.count, C.chosenLink p = τ ∧ (t : Set E) ⊆ cellBody Q pos p.1
      · obtain ⟨p, rfl, hp⟩ := hex
        have hl : C.chosenLink (C.arcFun p) = C.chosenLink p :=
          congrArg (fun s => Classical.epsilon fun τ => τ ∈ s) (C.arcLinks_arcFun p)
        rw [show (Finset.univ.filter fun q : Point C.count =>
            (C.chosenLink q ⊆ t ∧ (t : Set E) ⊆ cellBody Q pos q.1) ∧
              C.chosenLink q = C.chosenLink p) = {p, C.arcFun p} by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨-, hq⟩, he⟩
            exact C.eq_or_eq_of_mem_arcLinks (C.chosenLink_mem p) (he ▸ C.chosenLink_mem q)
              (C.cell_unique htK ht4 hp hq)
          · rintro (rfl | rfl)
            · exact ⟨⟨hτt, hp⟩, rfl⟩
            · exact ⟨⟨hl ▸ hτt, cellBody_congr (pos := pos)
                (cellSetoid_of_sameRegion (C.arcFun_spec p).1) ▸ hp⟩, hl⟩,
          Finset.sum_pair (C.arcFun_spec p).2.1.symm, hhv, hc]
      · rw [Finset.sum_eq_zero fun q hq => absurd
          ⟨q, (Finset.mem_filter.1 hq).2.2, (Finset.mem_filter.1 hq).2.1.2⟩ hex]
        by_cases hc0 : ∃ p, C.chosenLink p = τ
        swap
        · exact dif_neg hc0
        refine absurd ?_ hex
        obtain ⟨p, rfl⟩ := hc0
        obtain ⟨hP, h3, hA⟩ := C.mem_links.1 (C.mem_arcLinks.1 (C.chosenLink_mem p)).1
        obtain ⟨e, he⟩ := C.exists_cell htK
        rcases C.facet_or_unique (C.piece.mem_faces.1 hP).1
          ((Finset.coe_subset.2 hτt).trans he) with ⟨f, hef, hf⟩ | hu
        · rcases C.sameRegion_or_glue (C.piece.mem_faces.1 hP).1 h3 hA hf with hs | ⟨-, hs⟩
          · refine ⟨p, rfl, ?_⟩
            rw [cellBody_congr (cellSetoid_of_sameRegion hs), ← cellBody_congr hef]
            exact he
          · refine ⟨reversePoint Q.glue Q.glue_glue C.count_glue p,
              congrArg (fun s => Classical.epsilon fun τ => τ ∈ s) (C.arcLinks_glue p), ?_⟩
            rw [fst_reversePoint, cellBody_congr (cellSetoid_of_sameRegion hs),
              ← cellBody_congr hef]
            exact he
        · refine ⟨p, rfl, ?_⟩
          rw [← cellBody_congr (hu p.1 (hA.trans (facet_subset_cellBody (Setoid.refl' _ _))))]
          exact he
    simp only [hL, Finset.mul_sum, m, cellSum, Finset.sum_mul]
    rw [Finset.sum_comm'
      (t' := (Finset.univ : Finset (Point C.count)))
      (s' := fun p => (Finset.univ : Finset Tet).filter fun t =>
        C.chosenLink p ⊆ t.1 ∧ (t.1 : Set E) ⊆ cellBody Q pos p.1)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_)
        (fun _ _ _ _ e => Subtype.ext e) (fun t ht => ?_) fun _ _ => rfl
      · obtain ⟨hP, h4⟩ := Finset.mem_filter.1 t.2
        exact Finset.mem_filter.2 ⟨hP, h4, (Finset.mem_filter.1 ht).2⟩
      · obtain ⟨hP, h4, h5⟩ := Finset.mem_filter.1 ht
        exact ⟨⟨t, Finset.mem_filter.2 ⟨hP, h4⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩, rfl⟩
    · intro t p
      simp [and_comm]
  let y' : Finset E → ZMod 2 := fun τ => if hτ : τ ∈ Inn then y ⟨τ, hτ⟩ else 0
  obtain ⟨f, hf⟩ := C.piece.exists_potential (fun τ => c τ + y' τ) fun t ht ht4 => by
    have htT : t ∈ Tet := Finset.mem_filter.2 ⟨ht, ht4⟩
    have h1 := congrFun hy ⟨t, htT⟩
    have h2 : ∑ τ ∈ Tri with τ ⊆ t, y' τ = δ y ⟨t, htT⟩ := by
      show _ = ∑ τ : Inn, if τ.1 ⊆ t then y τ else 0
      rw [← Finset.sum_filter_of_ne (p := fun τ => τ ∈ Inn) fun τ _ hne => by_contra fun hn =>
          hne (dif_neg hn), Finset.sum_coe_sort_eq_attach, ← Finset.sum_filter]
      refine Finset.sum_bij' (fun τ hτ => ⟨τ, (Finset.mem_filter.1 hτ).2⟩) (fun τ _ => τ.1)
        (fun τ hτ => ?_) (fun τ hτ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) fun τ hτ => ?_
      · exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _,
          (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).2⟩
      · obtain ⟨hP, h3, -⟩ := Finset.mem_filter.1 τ.2
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨hP, h3⟩, (Finset.mem_filter.1 hτ).2⟩, τ.2⟩
      · exact dif_pos (Finset.mem_filter.1 hτ).2
    have h3 : ∑ τ ∈ Tri with τ ⊆ t, (c τ + y' τ) = 0 := by
      rw [Finset.sum_add_distrib, h2, h1]
      exact CharTwo.add_self_eq_zero _
    refine Eq.trans ?_ h3
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ => t.erase v) (fun v hv => ?_) (fun v hv w hw he => ?_)
      (fun τ hτ => ?_) fun _ _ => rfl
    · obtain ⟨hv, hvc⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨C.piece.mem_faces_of_subset ht
        (Finset.erase_subset _ _) hvc, by rw [Finset.card_erase_of_mem hv]; omega⟩,
        Finset.erase_subset _ _⟩
    · exact Finset.erase_injOn t (Finset.mem_coe.2 (Finset.mem_filter.1 hv).1)
        (Finset.mem_coe.2 (Finset.mem_filter.1 hw).1) he
    · obtain ⟨hτT, hτt⟩ := Finset.mem_filter.1 hτ
      obtain ⟨hτP, hτ₃⟩ := Finset.mem_filter.1 hτT
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (t \ τ).card = 1 by
        rw [Finset.card_sdiff_of_subset hτt]; omega)
      obtain ⟨hvt, hvτ⟩ := Finset.mem_sdiff.1 (hv.symm.subset (Finset.mem_singleton_self v))
      have he : τ = t.erase v := Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.2 ⟨hτt, hvτ⟩) (by rw [Finset.card_erase_of_mem hvt]; omega)
      exact ⟨v, Finset.mem_filter.2 ⟨hvt, he ▸ (C.piece.mem_faces.1 hτP).2.1⟩, he.symm⟩
  refine ⟨fun p : Point C.count => f (C.node p), fun p => congrArg f (C.node_flip p),
    fun p => congrArg f (C.node_glue p), fun (p : Point C.count) => ?_⟩
  set A := Tower.facet Q pos p.1
  -- the changes along the arc add up to the value of the side
  have hone : ∑ τ ∈ C.arcLinks p, (c τ + y' τ) = z p := by
    rw [Finset.sum_eq_single (C.chosenLink p) (fun τ hτ hne => ?_)
      fun hn => absurd (C.chosenLink_mem p) hn, hc]
    · rw [show y' (C.chosenLink p) = 0 from dif_neg fun hI => (Finset.mem_filter.1 hI).2.2 p.1
        (C.mem_links.1 (C.mem_arcLinks.1 (C.chosenLink_mem p)).1).2.2, add_zero]
    · rw [show y' τ = 0 from dif_neg fun hI => (Finset.mem_filter.1 hI).2.2 p.1
        (C.mem_links.1 (C.mem_arcLinks.1 hτ).1).2.2, add_zero]
      refine dif_neg fun ⟨q, hq⟩ => hne ?_
      have := (C.eq_cases_of_mem_arcLinks hτ (hq ▸ C.chosenLink_mem q)).1
      rw [← hq]
      exact congrArg (fun s => Classical.epsilon fun τ => τ ∈ s) this
  set S := (C.nodes A).filter fun a => C.Joined A (C.node p) a
  have hlinks : ∀ τ ∈ C.arcLinks p, c τ + y' τ = ∑ a ∈ S with a ⊆ τ, f a := fun τ hτ => by
    obtain ⟨hτA, b, hb, hbτ, hj⟩ := C.mem_arcLinks.1 hτ
    obtain ⟨hτP, h3, -⟩ := C.mem_links.1 hτA
    rw [hf τ hτP h3]
    refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_powersetCard, S]
    constructor
    · rintro ⟨⟨haτ, ha₂⟩, hac⟩
      have haA := C.mem_nodes_of_link hτA haτ ha₂ hac
      exact ⟨⟨haA, hj.trans (C.joined_of_link hτA hbτ haτ hb haA)⟩, haτ⟩
    · rintro ⟨⟨ha, -⟩, haτ⟩
      obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 ha
      exact ⟨⟨haτ, ha₂⟩, (C.piece.mem_faces.1 haP).2.1⟩
  have hrim : ∀ a ∈ S, IsRimNode Q pos p.1 a → a = C.node p ∨ a = C.node (C.arcFun p) :=
    fun a ha hr => by
      obtain ⟨ha, hj⟩ := Finset.mem_filter.1 ha
      obtain ⟨q, hq, rfl⟩ := C.exists_point ha hr
      by_cases hqp : q = p
      · exact .inl (by rw [hqp])
      · exact .inr (by rw [← C.eq_arcFun hq hqp hj])
  obtain ⟨hpq, hqne, hqj⟩ := C.arcFun_spec p
  have hpS : ∀ q : Point C.count, C.Joined A (C.node p) (C.node q) → C.node q ∈ S :=
    fun q hq => Finset.mem_filter.2 ⟨hq.2.1, hq⟩
  calc z p = ∑ τ ∈ C.arcLinks p, ∑ a ∈ S with a ⊆ τ, f a :=
        hone.symm.trans (Finset.sum_congr rfl hlinks)
    _ = ∑ a ∈ S, ∑ τ ∈ (C.links A).filter (a ⊆ ·), f a := by
        refine Finset.sum_comm' fun τ a => ?_
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hτ, ha, haτ⟩ => ⟨⟨(C.mem_arcLinks.1 hτ).1, haτ⟩, ha⟩,
          fun ⟨⟨hτ, haτ⟩, ha⟩ => ⟨C.mem_arcLinks.2 ⟨hτ, a, (Finset.mem_filter.1 ha).1, haτ,
            (Finset.mem_filter.1 ha).2⟩, ha, haτ⟩⟩
    _ = ∑ a ∈ ({C.node p, C.node (C.arcFun p)} : Finset (Finset E)), f a := by
        rw [← Finset.sum_subset (s₁ := ({C.node p, C.node (C.arcFun p)} : Finset (Finset E)))
          (s₂ := S) (f := fun a => ∑ τ ∈ (C.links A).filter (a ⊆ ·), f a) ?_ fun a ha hne => ?_]
        · refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.sum_const]
          rcases Finset.mem_insert.1 ha with rfl | ha'
          · rw [C.card_linksAt_rim (C.node_mem p (Equiv.Perm.SameCycle.refl _ _))
              (C.isRimNode_node p (Equiv.Perm.SameCycle.refl _ _)), one_smul]
          · rw [Finset.mem_singleton.1 ha', C.card_linksAt_rim (C.node_mem _ hpq)
              (C.isRimNode_node _ hpq), one_smul]
        · simp [Finset.insert_subset_iff, hpS p
            (C.joined_refl (C.node_mem p (Equiv.Perm.SameCycle.refl _ _))), hpS _ hqj]
        · rw [Finset.sum_const, C.card_linksAt_inner (Finset.mem_filter.1 ha).1 fun hr =>
            hne (by rcases hrim a ha hr with e | e <;> simp [e]), two_nsmul,
            CharTwo.add_self_eq_zero]
    _ = _ := Finset.sum_pair fun e => hqne (C.eq_of_node_eq hpq.symm e.symm)

end LowDimensionalTopology.Tower.IsPlacedCut
