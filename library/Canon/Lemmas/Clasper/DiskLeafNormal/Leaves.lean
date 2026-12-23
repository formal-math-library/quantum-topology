/-
Two atlases of one graph clasper, moved so that they become atlases of one graph clasper without
disk-leaves in the complement of the link.
-/
import Canon.Lemmas.Clasper.DiskLeafNormal.Region
import Canon.Lemmas.Clasper.DiskLeafNormal.Shrink
import Canon.Lemmas.Clasper.SurgeryStage

/-!
# Disk-leaves as leaves in the complement of the link

A disk-leaf without its hole is an annulus which misses the link, and the star chart of the
disk-leaf, restricted to the domain of a leaf, is a star chart of this annulus.  So an atlas in
whose disk-leaf charts the link runs within radius `2/5` is also an atlas of a graph clasper
without disk-leaves which avoids the link.  For two atlases of one clasper this gives, after
diffeomorphisms fixing the link, two atlases of one such graph clasper.

## Main results

* `Clasper.IsAtlas.holed`: the atlas with the disk-leaves made into leaves.
* `Clasper.IsAtlas.exists_holed_pair`: two atlases of one surface made into atlases of one
  surface without disk-leaves.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The constituent of the original surface from which a constituent of the surface with the
disk-leaves made into leaves comes. -/
def holedSource {α : Type*} : Fin (nl + nd) ⊕ Fin 0 ⊕ α → Fin nl ⊕ Fin nd ⊕ α :=
  Sum.elim (Fin.addCases Sum.inl fun d => Sum.inr (Sum.inl d))
    (Sum.elim (fun i => i.elim0) fun a => Sum.inr (Sum.inr a))

/-- The numbering of the constituents, or of the places, after the disk-leaves are made into
leaves. -/
def holedEquiv (α : Type*) : Fin (nl + nd) ⊕ Fin 0 ⊕ α ≃ Fin nl ⊕ Fin nd ⊕ α where
  toFun := holedSource
  invFun := Sum.elim (fun l => Sum.inl (Fin.castAdd nd l))
    (Sum.elim (fun d => Sum.inl (Fin.natAdd nl d)) fun a => Sum.inr (Sum.inr a))
  left_inv := by
    rintro (i | i | a)
    · induction i using Fin.addCases <;> simp [holedSource]
    · exact i.elim0
    · rfl
  right_inv := by
    rintro (l | d | a) <;> simp [holedSource]

/-- The constituent at a place comes from the constituent at the place it comes from. -/
theorem endConstituent_holedEquiv (x : Fin (nl + nd) ⊕ Fin 0 ⊕ Fin nn × Fin 3) :
    endConstituent (holedEquiv (Fin nn × Fin 3) x) =
      holedEquiv (Fin nn) (endConstituent x) := by
  rcases x with i | i | a
  · induction i using Fin.addCases <;> simp [holedEquiv, holedSource, endConstituent]
  · exact i.elim0
  · rfl

/-- The slot of a place is that of the place it comes from. -/
theorem endSlot_holedEquiv (x : Fin (nl + nd) ⊕ Fin 0 ⊕ Fin nn × Fin 3) :
    endSlot (holedEquiv (Fin nn × Fin 3) x) = endSlot x := by
  rcases x with i | i | a
  · induction i using Fin.addCases <;> simp [holedEquiv, holedSource, endSlot]
  · exact i.elim0
  · rfl

/-- The domains shrink when disk-leaves are made into leaves. -/
theorem chartDomain_subset_holedEquiv (c : Fin (nl + nd) ⊕ Fin 0 ⊕ Fin nn) :
    chartDomain c ⊆ chartDomain (holedEquiv (Fin nn) c) := by
  rcases c with i | i | v
  · induction i using Fin.addCases with
    | left l => simp [holedEquiv, holedSource, chartDomain]
    | right d =>
      simp only [holedEquiv, Equiv.coe_fn_mk, holedSource, chartDomain, Sum.elim_inl,
        Sum.elim_inr, Fin.addCases_right]
      exact fun p hp => hp.1
  · exact i.elim0
  · exact Subset.rfl

/-- The standard disc without the hole is the standard annulus. -/
theorem stdDisc_diff_discHole : stdDisc \ discHole = stdAnnulus := by
  ext p
  simp only [stdAnnulus, discHole, Set.mem_sdiff, mem_prod, mem_singleton_iff, mem_ofPred_eq,
    mem_ball_zero_iff, not_and, not_lt]
  exact ⟨fun h => ⟨h.1, h.2 h.1.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- The leaves after the disk-leaves are made into leaves by removing the sets `hole d`. -/
def holedLeaf (leaf : Fin nl → Set M) (diskLeaf hole : Fin nd → Set M) : Fin (nl + nd) → Set M :=
  Fin.addCases leaf fun d => diskLeaf d \ hole d

/-- **Disk-leaves as leaves.**  An atlas in whose disk-leaf charts `γ` runs over points of the
closed disc of radius `2/5` is, restricted to the domains of leaves, an atlas of the surface with
the holes removed from its disk-leaves. -/
theorem IsAtlas.holed (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {hole : Fin nd → Set M} (hhole : ∀ d, hole d = χ (Sum.inr (Sum.inl d)) '' discHole)
    (hF : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ ≤ 2 / 5) ∧
      ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    IsAtlas o γ (holedLeaf leaf diskLeaf hole) (fun i : Fin 0 => i.elim0) node edge
      ((holedEquiv (Fin nn × Fin 3)).trans ends) twist
      (χ ∘ holedEquiv (Fin nn)) := by
  have hinj : ∀ d, InjOn (χ (Sum.inr (Sum.inl d))) stdDisc :=
    fun d => h.injOn_stdPiece (Sum.inr (Sum.inl d))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  have hs := chartDomain_subset_holedEquiv (nl := nl) (nd := nd) (nn := nn)
  refine ⟨fun c => (h1 _).mono (hs c), fun c p hp => h2 _ p (hs c hp), fun i => ?_,
    fun i => i.elim0, fun v => ?_, fun x => ?_, fun c c' p p' hp hp' => ?_, fun i => ?_,
    fun v => h9 v, fun i => i.elim0⟩
  · induction i using Fin.addCases with
    | left l => simpa [holedLeaf, holedEquiv, holedSource] using h3 l
    | right d =>
      simp only [holedLeaf, holedEquiv, Equiv.coe_fn_mk, holedSource, Sum.elim_inl,
        Fin.addCases_right, comp_apply]
      rw [h4 d, hhole d, ← stdDisc_diff_discHole, (hinj d).image_sdiff_subset]
      exact fun p hp => mem_stdDisc_iff.2 ⟨hp.1, interior_subset
        (closedBall_subset_interior_planarDisc (by norm_num : (1 / 2 : ℝ) < 2)
          (ball_subset_closedBall hp.2))⟩
  · exact h5 v
  · have h := h6 (holedEquiv (Fin nn × Fin 3) x)
    rw [endConstituent_holedEquiv, endSlot_holedEquiv] at h
    exact h
  · show χ (holedEquiv _ c) p = χ (holedEquiv _ c') p' ↔ _
    rw [h7 _ _ p p' (hs c hp) (hs c' hp')]
    refine or_congr (by rw [(holedEquiv (Fin nn)).injective.eq_iff]) ?_
    constructor
    · rintro ⟨x, y, hxy, he, hx, hy, q, hq, e1, e2⟩
      obtain ⟨x, rfl⟩ := (holedEquiv (Fin nn × Fin 3)).surjective x
      obtain ⟨y, rfl⟩ := (holedEquiv (Fin nn × Fin 3)).surjective y
      rw [endConstituent_holedEquiv, (holedEquiv (Fin nn)).injective.eq_iff] at hx hy
      rw [endSlot_holedEquiv] at e1 e2
      exact ⟨x, y, fun e => hxy (congrArg _ e), he, hx, hy, q, hq, e1, e2⟩
    · rintro ⟨x, y, hxy, he, hx, hy, q, hq, e1, e2⟩
      refine ⟨holedEquiv _ x, holedEquiv _ y, (holedEquiv _).injective.ne hxy, he, ?_, ?_,
        q, hq, ?_, ?_⟩
      · rw [endConstituent_holedEquiv, hx]
      · rw [endConstituent_holedEquiv, hy]
      · rw [endSlot_holedEquiv]
        exact e1
      · rw [endSlot_holedEquiv]
        exact e2
  · induction i using Fin.addCases with
    | left l => simpa [holedEquiv, holedSource] using h8 l
    | right d =>
      intro p hp hm
      simp only [comp_apply, holedEquiv, Equiv.coe_fn_mk, holedSource, Sum.elim_inl,
        Fin.addCases_right] at hm
      obtain ⟨F, hF1, hF2⟩ := hF d
      exact absurd (hF1 _ ((hF2 p hp.1).1 hm)) (not_le.2 hp.2)

/-- The neighbourhood covered by an atlas of a surface without disk-leaves misses `γ`. -/
theorem IsAtlas.notMem_of_noDiskLeaf {nl' : ℕ} {leaf' : Fin nl' → Set M}
    {ends' : Fin nl' ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {diskLeaf' : Fin 0 → Set M}
    {χ' : Fin nl' ⊕ Fin 0 ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf' diskLeaf' node edge ends' twist χ') {z : M}
    (hz : z ∈ ⋃ c, χ' c '' chartDomain c) : z ∉ γ := by
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
  rcases c with l | i | v
  · exact h.2.2.2.2.2.2.2.1 l p hp
  · exact i.elim0
  · exact h.2.2.2.2.2.2.2.2.1 v p hp

variable [T2Space M] [IsManifold I ∞ M]

/-- **Two atlases made into atlases of one surface without disk-leaves.**  There are
diffeomorphisms supported in the neighbourhoods of two atlases of one surface, preserving the
orientation and fixing `γ`, which carry the solid tori of the atlases to those of two atlases of
one surface without disk-leaves whose neighbourhoods lie in the given ones. -/
theorem IsAtlas.exists_holed_pair (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist' : Fin ne → Bool}
    {χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h' : IsAtlas o γ leaf diskLeaf node edge ends' twist' χ') :
    ∃ (Φ Φ' : M ≃ₘ⟮I, I⟯ M) (C C' : Set M) (L : Fin (nl + nd) → Set M)
      (ξ ξ' : Fin (nl + nd) ⊕ Fin 0 ⊕ Fin nn → ℝ × ℂ → M),
      (o.Preserves o Φ ∧ IsCompact C ∧ C ⊆ ⋃ c, χ c '' chartDomain c ∧
        (∀ z, z ∉ C → Φ z = z) ∧ (∀ z ∈ γ, Φ z = z) ∧
        IsAtlas o γ L (fun i : Fin 0 => i.elim0) node edge
          ((holedEquiv (Fin nn × Fin 3)).trans ends) twist ξ ∧
        (⋃ c, ξ c '' chartDomain c) ⊆ ⋃ c, χ c '' chartDomain c ∧
        ∀ x t w, ‖w‖ ≤ 1 → ξ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
          Φ (χ (endConstituent (holedEquiv (Fin nn × Fin 3) x))
            (slotRot (endSlot (holedEquiv (Fin nn × Fin 3) x)) (stdTube (t, w))))) ∧
      (o.Preserves o Φ' ∧ IsCompact C' ∧ C' ⊆ ⋃ c, χ' c '' chartDomain c ∧
        (∀ z, z ∉ C' → Φ' z = z) ∧ (∀ z ∈ γ, Φ' z = z) ∧
        IsAtlas o γ L (fun i : Fin 0 => i.elim0) node edge
          ((holedEquiv (Fin nn × Fin 3)).trans ends') twist' ξ' ∧
        (⋃ c, ξ' c '' chartDomain c) ⊆ ⋃ c, χ' c '' chartDomain c ∧
        ∀ x t w, ‖w‖ ≤ 1 → ξ' (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
          Φ' (χ' (endConstituent (holedEquiv (Fin nn × Fin 3) x))
            (slotRot (endSlot (holedEquiv (Fin nn × Fin 3) x)) (stdTube (t, w))))) := by
  obtain ⟨η, hη, hηim, hηtube, hηF⟩ := h.exists_isAtlas_crossings_le
  obtain ⟨η', hη', hη'im, hη'tube, hη'F⟩ := h'.exists_isAtlas_crossings_le
  obtain ⟨Φ, Φ', C, C', ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, hhole⟩ := hη.exists_normalising hη'
  rw [iUnion_congr hηim] at a3
  rw [iUnion_congr hη'im] at b3
  obtain ⟨c1, c2, c3⟩ :=
    side h hη hηim hηtube hηF Φ a1 a3 a4 a5 a6 a7 a8 a9 (fun d => rfl)
  obtain ⟨d1, d2, d3⟩ := side h' hη' hη'im hη'tube hη'F Φ' b1 b3 b4 b5 b6 b7 b8 b9
    (hole := fun d => Φ '' (η (Sum.inr (Sum.inl d)) '' discHole)) hhole
  exact ⟨Φ, Φ', C, C', _, _, _, ⟨a1, a2, a3, a4, a5, c1, c2, c3⟩,
    b1, b2, b3, b4, b5, d1, d2, d3⟩
where
  side {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
      {χ η : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
      (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
      (hη : IsAtlas o γ leaf diskLeaf node edge ends twist η)
      (him : ∀ c, η c '' chartDomain c = χ c '' chartDomain c)
      (htube : ∀ x t w, ‖w‖ ≤ 1 → η (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
      (hF : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ ≤ 2 / 5) ∧
        ∀ p ∈ diskLeafDomain, η (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F)
      (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) {C : Set M}
      (hCN : C ⊆ ⋃ c, χ c '' chartDomain c) (hC : ∀ z, z ∉ C → Φ z = z)
      (hγ : ∀ z ∈ γ, Φ z = z) (hl : ∀ l, Φ '' leaf l = leaf l)
      (hd : ∀ d, Φ '' diskLeaf d = diskLeaf d) (hv : ∀ v, Φ '' node v = node v)
      (he : ∀ e, Φ '' edge e = edge e) {hole : Fin nd → Set M}
      (hhole : ∀ d, hole d = Φ '' (η (Sum.inr (Sum.inl d)) '' discHole)) :
      IsAtlas o γ (holedLeaf leaf diskLeaf hole) (fun i : Fin 0 => i.elim0) node edge
          ((holedEquiv (Fin nn × Fin 3)).trans ends) twist
          ((fun c => Φ ∘ η c) ∘ holedEquiv (Fin nn)) ∧
        (⋃ c, ((fun c => Φ ∘ η c) ∘ holedEquiv (Fin nn)) c '' chartDomain c) ⊆
          ⋃ c, χ c '' chartDomain c ∧
        ∀ x t w, ‖w‖ ≤ 1 → ((fun c => Φ ∘ η c) ∘ holedEquiv (Fin nn)) (endConstituent x)
            (slotRot (endSlot x) (stdTube (t, w))) =
          Φ (χ (endConstituent (holedEquiv (Fin nn × Fin 3) x))
            (slotRot (endSlot (holedEquiv (Fin nn × Fin 3) x)) (stdTube (t, w)))) := by
    set N := ⋃ c, χ c '' chartDomain c with hN
    have hmemN : ∀ z ∈ N, Φ z ∈ N := fun z hz => by
      by_contra hn
      have h1 : Φ (Φ z) = Φ z := hC _ fun hm => hn (hCN hm)
      exact hn (by rwa [Φ.injective h1])
    have hηN : ∀ c, ∀ p ∈ chartDomain c, η c p ∈ N := fun c p hp =>
      mem_iUnion.2 ⟨c, him c ▸ mem_image_of_mem _ hp⟩
    have hA := hη.mapOn (j := Φ) (V := N) (o' := o) (γ' := γ) hηN
      (fun x _ => Φ.contMDiff.contMDiffAt) Φ.injective.injOn (fun x _ => hor x)
      (fun x hx => by
        obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 (hmemN x hx)
        rw [← e]
        exact (h.2.1 c p hp).1)
      (fun x _ => ⟨fun hx => by rwa [← Φ.injective (hγ _ hx)], fun hx => by rwa [hγ x hx]⟩)
    rw [funext hl, funext hd, funext hv, funext he] at hA
    refine ⟨hA.holed (fun d => by rw [hhole d, image_comp]) (fun d => ?_), ?_, fun x t w hw => ?_⟩
    · obtain ⟨F, hF1, hF2⟩ := hF d
      refine ⟨F, hF1, fun p hp => Iff.trans ?_ (hF2 p hp)⟩
      exact ⟨fun hm => by rwa [← Φ.injective (hγ _ hm)],
        fun hm => by rwa [comp_apply, hγ _ hm]⟩
    · intro z hz
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
      exact hmemN _ (hηN _ p (chartDomain_subset_holedEquiv c hp))
    · show Φ (η (holedEquiv _ (endConstituent x)) _) = _
      rw [← endConstituent_holedEquiv, ← endSlot_holedEquiv (nl := nl) (nd := nd) x,
        htube _ t w hw]

end Clasper
