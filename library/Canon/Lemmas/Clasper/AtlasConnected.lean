/-
The surface of a graph clasper is connected when its constituents are joined by edges.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.HexLattice

/-!
# Connected surfaces

The constituents and bands of a graph clasper are images of connected standard pieces under the
charts of an atlas, and the band of an edge meets the constituents at its two ends.

## Main results

* `Clasper.slotRot_two_mem_stdAnnulus`: the midpoint of the chord at a slot.
* `Clasper.IsAtlas.isPreconnected_carrier`: the surface is connected as soon as every constituent
  is reached from one constituent through constituents joined by edges.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The midpoint of the chord at a slot lies in the standard annulus. -/
theorem slotRot_two_mem_stdAnnulus (s : Fin 3) : slotRot s (0, 2) ∈ stdAnnulus := by
  have hn : ‖slotDir s * (2 : ℂ)‖ = 2 := by
    rw [norm_mul, norm_slotDir]
    simp
  refine ⟨⟨rfl, ?_, fun j => ?_⟩, ?_⟩
  · show ‖slotDir s * (2 : ℂ)‖ ≤ 29 / 10
    rw [hn]
    norm_num
  · refine (Complex.re_le_norm _).trans ?_
    show ‖(starRingEnd ℂ) (slotDir j) * (slotDir s * (2 : ℂ))‖ ≤ 2
    rw [norm_mul, hn, RCLike.norm_conj, norm_slotDir, one_mul]
  · show 1 / 2 ≤ ‖slotDir s * (2 : ℂ)‖
    rw [hn]
    norm_num

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The surface of the pieces of an atlas is connected as soon as every constituent is reached
from one constituent through constituents joined by edges. -/
theorem IsAtlas.isPreconnected_carrier (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c₀ : Fin nl ⊕ Fin nd ⊕ Fin nn) (hc : ∀ c, Relation.ReflTransGen (IsJoined ends) c₀ c) :
    IsPreconnected ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) := by
  obtain ⟨hsm, -, hl, hd, hn, hedge, -⟩ := h
  -- the standard piece of a constituent, and the band at a place
  let std : Fin nl ⊕ Fin nd ⊕ Fin nn → Set (ℝ × ℂ) :=
    Sum.elim (fun _ => stdAnnulus) (Sum.elim (fun _ => stdDisc) (fun _ => stdDisc))
  let piece : Fin nl ⊕ Fin nd ⊕ Fin nn → Set M := fun c => χ c '' std c
  let band : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → Set M := fun x =>
    χ (endConstituent x) '' (slotRot (endSlot x) '' stdBand)
  have hdisc : stdDisc ⊆ diskLeafDomain := stdDisc_subset_diskLeafDomain
  have hstrip : stdBand ⊆ stdStrip := fun p hp =>
    ⟨by rw [hp.1]; norm_num, by linarith [hp.2.1], by linarith [hp.2.2.1],
      hp.2.2.2.trans_lt (by norm_num)⟩
  have hpc : ∀ c, IsPreconnected (piece c) := by
    rintro (l | d | v)
    · exact isPreconnected_stdAnnulus.image _ ((hsm (Sum.inl l)).continuousOn.mono
        fun p hp => ⟨hdisc hp.1, lt_of_lt_of_le (by norm_num) hp.2⟩)
    · exact convex_stdDisc.isPreconnected.image _
        ((hsm (Sum.inr (Sum.inl d))).continuousOn.mono hdisc)
    · exact convex_stdDisc.isPreconnected.image _ ((hsm (Sum.inr (Sum.inr v))).continuousOn.mono
        fun p hp => Or.inl ⟨by rw [hp.1]; norm_num, hp.2.1.trans_lt (by norm_num)⟩)
  have hbc : ∀ x, IsPreconnected (band x) := by
    intro x
    refine (convex_stdBand.isPreconnected.image _
      (contDiff_slotRot _).continuous.continuousOn).image _ ((hsm _).continuousOn.mono ?_)
    rintro _ ⟨p, hp, rfl⟩
    rcases x with l | d | ⟨v, k⟩
    · show slotRot 0 p ∈ leafDomain
      rw [slotRot_zero]
      exact ⟨Or.inr (hstrip hp), lt_of_lt_of_le (by norm_num)
        (hp.2.1.trans (Complex.re_le_norm _))⟩
    · show slotRot 0 p ∈ diskLeafDomain
      rw [slotRot_zero]
      exact Or.inr (hstrip hp)
    · exact Or.inr (mem_iUnion.2 ⟨k, p, hstrip hp, rfl⟩)
  have hmem : ∀ c (s : Fin 3), slotRot s (0, 2) ∈ std c := by
    rintro (l | d | v) s
    · exact slotRot_two_mem_stdAnnulus s
    · exact (slotRot_two_mem_stdAnnulus s).1
    · exact (slotRot_two_mem_stdAnnulus s).1
  have hbandne : ∀ x, χ (endConstituent x) (slotRot (endSlot x) (0, 2)) ∈ band x := fun x =>
    ⟨_, ⟨_, two_mem_stdBand, rfl⟩, rfl⟩
  -- the star of a constituent: the constituent with the bands at its places
  let star : Fin nl ⊕ Fin nd ⊕ Fin nn → Set M := fun c =>
    piece c ∪ ⋃ x : {x // endConstituent x = c}, band x.1
  have hstar : ∀ c, IsPreconnected (star c) := by
    intro c
    have hU : ∀ x : {x // endConstituent x = c}, IsPreconnected (piece c ∪ band x.1) := by
      rintro ⟨x, rfl⟩
      exact IsPreconnected.union _ ⟨_, hmem _ _, rfl⟩ (hbandne x) (hpc _) (hbc x)
    by_cases hne : Nonempty {x // endConstituent x = c}
    · have : star c = ⋃ x : {x // endConstituent x = c}, (piece c ∪ band x.1) := by
        rw [← Set.union_iUnion]
      rw [this]
      exact isPreconnected_iUnion
        ⟨χ c (slotRot 0 (0, 2)), Set.mem_iInter.2 fun x => Or.inl ⟨_, hmem c 0, rfl⟩⟩ hU
    · have : star c = piece c := by
        rw [not_nonempty_iff] at hne
        simp [star]
      rw [this]
      exact hpc c
  -- the surface is the union of the stars
  have hcar : (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ (⋃ e, edge e) = ⋃ c, star c := by
    ext p
    simp only [Set.mem_union, Set.mem_iUnion, star]
    constructor
    · rintro (((⟨l, hp⟩ | ⟨d, hp⟩) | ⟨v, hp⟩) | ⟨e, hp⟩)
      · exact ⟨Sum.inl l, Or.inl (by rw [hl l] at hp; exact hp)⟩
      · exact ⟨Sum.inr (Sum.inl d), Or.inl (by rw [hd d] at hp; exact hp)⟩
      · exact ⟨Sum.inr (Sum.inr v), Or.inl (by rw [hn v] at hp; exact hp)⟩
      · refine ⟨endConstituent (ends.symm (e, false)), Or.inr ⟨⟨ends.symm (e, false), rfl⟩, ?_⟩⟩
        have he := hedge (ends.symm (e, false))
        rw [Equiv.apply_symm_apply] at he
        rwa [he] at hp
    · rintro ⟨(l | d | v), hp | ⟨x, hp⟩⟩
      · exact Or.inl (Or.inl (Or.inl ⟨l, by rw [hl l]; exact hp⟩))
      · exact Or.inr ⟨(ends x.1).1, by rw [hedge x.1]; exact hp⟩
      · exact Or.inl (Or.inl (Or.inr ⟨d, by rw [hd d]; exact hp⟩))
      · exact Or.inr ⟨(ends x.1).1, by rw [hedge x.1]; exact hp⟩
      · exact Or.inl (Or.inr ⟨v, by rw [hn v]; exact hp⟩)
      · exact Or.inr ⟨(ends x.1).1, by rw [hedge x.1]; exact hp⟩
  rw [hcar]
  -- stars of joined constituents meet
  have hjoin : ∀ c c', IsJoined ends c c' → (star c ∩ star c').Nonempty := by
    rintro c c' ⟨x, y, hxy, rfl, rfl⟩
    have hxy' : band x = band y := by
      have h1 := hedge x
      rw [hxy, hedge y] at h1
      exact h1.symm
    refine ⟨_, Or.inr (Set.mem_iUnion.2 ⟨⟨x, rfl⟩, hbandne x⟩),
      Or.inr (Set.mem_iUnion.2 ⟨⟨y, rfl⟩, ?_⟩)⟩
    show _ ∈ band y
    rw [← hxy']
    exact hbandne x
  have hreach : ∀ c, Relation.ReflTransGen (fun c c' => (star c ∩ star c').Nonempty) c₀ c :=
    fun c => Relation.ReflTransGen.mono hjoin _ _ (hc c)
  have hback : ∀ c, Relation.ReflTransGen (fun c c' => (star c ∩ star c').Nonempty) c c₀ := by
    intro c
    induction hreach c with
    | refl => exact .refl
    | tail _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rw [Set.inter_comm]
      exact hbc
  exact IsPreconnected.iUnion_of_reflTransGen hstar fun i j => (hback i).trans (hreach j)

end Clasper
