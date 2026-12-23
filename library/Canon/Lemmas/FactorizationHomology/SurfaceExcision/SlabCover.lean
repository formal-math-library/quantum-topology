/-
Covers of an open set by an open part and strips over small sets.
-/
import Canon.Lemmas.Topology.OpenIntervals
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Slab covers

Let `W'` be contained in the open set `W` of a space `X`, and let `k : Y × ℝ → X` be an open
embedding in `W` that covers `W \ W'`, with `k ⁻¹' W' = Y × (-∞, 0)`.  A *slab subset* is the
disjoint union of an open subset of `W'` and of finitely many strips `k (a × (v, ∞))` with `a`
open and interval-like and `v < 0`.  Every finite subset of `W` lies in a slab subset, the
intersection of two slab subsets is one, and `W'` cuts every strip in a contractible set.

## Main definition and result

* `Topology.IsSlabSubset`
* `Topology.exists_isSlabSubset`
* `Topology.IsSlabSubset.inter`
-/

open Set

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set `O` is the disjoint union of an open part `Z` of `W'` and of finitely many strips
`k (a × (v, ∞))` over interval-like open sets `a`, with `v < 0`. -/
def IsSlabSubset (W' : Set X) (k : Y × ℝ → X) (O : Set X) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Set Y) (v : Fin n → ℝ) (Z : Set X),
    (∀ i, IsOpen (a i) ∧ IsIntervalLike (a i) ∧ v i < 0) ∧ IsOpen Z ∧ Z ⊆ W' ∧
      (Pairwise fun i j => Disjoint (k '' (a i ×ˢ Ioi (v i))) (k '' (a j ×ˢ Ioi (v j)))) ∧
      (∀ i, Disjoint Z (k '' (a i ×ˢ Ioi (v i)))) ∧ O = Z ∪ ⋃ i, k '' (a i ×ˢ Ioi (v i))

variable {W W' : Set X} {k : Y × ℝ → X}

/-- A slab subset is open. -/
theorem IsSlabSubset.isOpen (hk : IsOpenEmbedding k) {O : Set X} (hO : IsSlabSubset W' k O) :
    IsOpen O := by
  obtain ⟨n, a, v, Z, ha, hZ, -, -, -, rfl⟩ := hO
  exact hZ.union (isOpen_iUnion fun i => hk.isOpenMap _ ((ha i).1.prod isOpen_Ioi))

/-- A finite subset of `W` lies in a slab subset of `W`. -/
theorem exists_isSlabSubset [T2Space Y] [RegularSpace Y] (hk : IsOpenEmbedding k)
    (hkW : range k ⊆ W) (hcover : W ⊆ W' ∪ range k) (hW' : IsOpen W') (hW'W : W' ⊆ W)
    (hW'k : k ⁻¹' W' = univ ×ˢ Iio 0)
    (hclosed : ∀ K : Set Y, IsClosed K → ∀ v : ℝ, v < 0 →
      ∃ C : Set X, IsClosed C ∧ C ∩ W = k '' (K ×ˢ Ici v))
    (hY : ∀ (y : Y) (U : Set Y), IsOpen U → y ∈ U →
      ∃ a : Set Y, IsOpen a ∧ y ∈ a ∧ a ⊆ U ∧ IsIntervalLike a)
    {S : Set X} (hS : S.Finite) (hSW : S ⊆ W) :
    ∃ O : Set X, IsSlabSubset W' k O ∧ S ⊆ O ∧ O ⊆ W := by
  classical
  let P : Set (Y × ℝ) := k ⁻¹' S
  have hP : P.Finite := hS.preimage hk.injective.injOn
  let col : Set Y := Prod.fst '' (P ∩ k ⁻¹' W'ᶜ)
  have hcol : col.Finite := (hP.inter_of_left _).image _
  obtain ⟨v, hv0, hvP⟩ : ∃ v < (0 : ℝ), ∀ z ∈ P, z.2 ≠ v := by
    obtain ⟨v, hv, hvP⟩ := ((Set.Iio_infinite (0 : ℝ)).sdiff (hP.image Prod.snd)).nonempty
    exact ⟨v, hv, fun z hz h => hvP ⟨z, hz, h⟩⟩
  obtain ⟨D, hD, hDd⟩ := hcol.t2_separation
  have hnear : ∀ y ∈ col, ∃ a : Set Y, IsOpen a ∧ y ∈ a ∧ IsIntervalLike a ∧
      closure a ⊆ D y \ (Prod.fst '' P \ {y}) := fun y hy => by
    have hU : IsOpen (D y \ (Prod.fst '' P \ {y})) :=
      (hD y).2.sdiff (((hP.image _).sdiff).isClosed)
    have hyU : y ∈ D y \ (Prod.fst '' P \ {y}) := ⟨(hD y).1, fun h => h.2 rfl⟩
    obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hyU)
    obtain ⟨a, ha, hya, haK, hac⟩ := hY y (interior K) isOpen_interior
      (mem_interior_iff_mem_nhds.2 hK)
    exact ⟨a, ha, hya, hac,
      fun x hx => hKU (closure_minimal (haK.trans interior_subset) hKc hx)⟩
  choose! a ha hya hac hacl using hnear
  choose! C hC hCW using fun y (_ : y ∈ col) => hclosed (closure (a y)) isClosed_closure v hv0
  let e := hcol.toFinset.equivFin.symm
  have he : ∀ i, (e i : Y) ∈ col := fun i => hcol.mem_toFinset.1 (e i).2
  let Z : Set X := W' \ ⋃ y ∈ col, C y
  refine ⟨Z ∪ ⋃ i, k '' (a (e i) ×ˢ Ioi v), ⟨_, fun i => a (e i), fun _ => v, Z,
    fun i => ⟨ha _ (he i), hac _ (he i), hv0⟩,
    hW'.sdiff (hcol.isClosed_biUnion hC), fun x hx => hx.1, ?_, ?_, rfl⟩, ?_, ?_⟩
  · intro i j hij
    refine (disjoint_image_iff hk.injective).2 (disjoint_left.2 fun z hz hz' => ?_)
    exact disjoint_left.1 (hDd (he i) (he j) fun h => hij (e.injective (Subtype.ext h)))
      (hacl _ (he i) (subset_closure hz.1)).1 (hacl _ (he j) (subset_closure hz'.1)).1
  · intro i
    refine disjoint_left.2 ?_
    rintro _ hZ ⟨z, hz, rfl⟩
    refine hZ.2 (mem_biUnion (he i) ?_)
    have : k z ∈ C (e i) ∩ W :=
      (hCW _ (he i)).symm ▸ mem_image_of_mem k (prod_mono subset_closure Ioi_subset_Ici_self hz)
    exact this.1
  · intro x hx
    by_cases hxC : x ∈ ⋃ y ∈ col, C y
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxC
      obtain ⟨z, hz, rfl⟩ : x ∈ k '' (closure (a y) ×ˢ Ici v) := hCW y hy ▸ ⟨hxy, hSW hx⟩
      have hzy : z.1 = y := by
        by_contra h
        exact (hacl y hy hz.1).2 ⟨⟨z, hx, rfl⟩, h⟩
      have hzv : v < z.2 := lt_of_le_of_ne hz.2 (hvP z hx).symm
      refine Or.inr (mem_iUnion.2 ⟨e.symm ⟨y, hcol.mem_toFinset.2 hy⟩, z, ⟨?_, hzv⟩, rfl⟩)
      rw [e.apply_symm_apply, hzy]
      exact hya y hy
    · by_cases hxW : x ∈ W'
      · exact Or.inl ⟨hxW, hxC⟩
      · obtain ⟨⟨y, t⟩, rfl⟩ := (hcover (hSW hx)).resolve_left hxW
        have hy : y ∈ col := ⟨(y, t), ⟨hx, hxW⟩, rfl⟩
        have ht : 0 ≤ t := le_of_not_gt fun ht => hxW
          (show (y, t) ∈ k ⁻¹' W' from hW'k ▸ ⟨mem_univ _, ht⟩)
        refine absurd (mem_biUnion hy ?_) hxC
        have : k (y, t) ∈ C y ∩ W := (hCW y hy).symm ▸
          mem_image_of_mem k ⟨subset_closure (hya y hy), hv0.le.trans ht⟩
        exact this.1
  · exact union_subset (fun x hx => hW'W hx.1)
      (iUnion_subset fun i => (image_subset_range _ _).trans hkW)

/-- The intersection of two slab subsets is a slab subset. -/
theorem IsSlabSubset.inter [T2Space Y] (hk : IsOpenEmbedding k) {O O' : Set X}
    (hO : IsSlabSubset W' k O) (hO' : IsSlabSubset W' k O') : IsSlabSubset W' k (O ∩ O') := by
  classical
  have hOo := hO.isOpen hk
  have hOo' := hO'.isOpen hk
  obtain ⟨n, a, v, Z, ha, hZ, hZW, hd, hZd, hOe⟩ := hO
  obtain ⟨m, b, w, Z', hb, hZ', hZW', hd', hZd', hOe'⟩ := hO'
  choose N c hc hcd hab using fun p : Fin n × Fin m =>
    (ha p.1).2.1.exists_eq_iUnion_inter (ha p.1).1 (hb p.2).2.1 (hb p.2).1
  let e := (Fintype.equivFin (Σ p : Fin n × Fin m, Fin (N p))).symm
  let box : (Σ p : Fin n × Fin m, Fin (N p)) → Set X := fun q =>
    k '' (c q.1 q.2 ×ˢ Ioi (max (v q.1.1) (w q.1.2)))
  have hbox : ∀ q, box q ⊆ k '' (a q.1.1 ×ˢ Ioi (v q.1.1)) ∩ k '' (b q.1.2 ×ˢ Ioi (w q.1.2)) := by
    intro q
    have hcab : c q.1 q.2 ⊆ a q.1.1 ∩ b q.1.2 := (hab q.1).symm ▸ subset_iUnion (c q.1) q.2
    exact subset_inter
      (image_mono (prod_mono (hcab.trans inter_subset_left) (Ioi_subset_Ioi (le_max_left _ _))))
      (image_mono (prod_mono (hcab.trans inter_subset_right) (Ioi_subset_Ioi (le_max_right _ _))))
  have hcover : ∀ i j, k '' (a i ×ˢ Ioi (v i)) ∩ k '' (b j ×ˢ Ioi (w j)) ⊆
      ⋃ l, box ⟨(i, j), l⟩ := by
    intro i j
    rw [← image_inter hk.injective, prod_inter_prod, hab (i, j), Ioi_inter_Ioi, iUnion_prod_const,
      image_iUnion]
  refine ⟨_, fun l => c (e l).1 (e l).2, fun l => max (v (e l).1.1) (w (e l).1.2),
    (Z ∩ O') ∪ (O ∩ Z'), fun l => ⟨(hc _ _).1, (hc _ _).2,
      max_lt (ha _).2.2 (hb _).2.2⟩, (hZ.inter hOo').union (hOo.inter hZ'),
    union_subset (inter_subset_left.trans hZW) (inter_subset_right.trans hZW'), ?_, ?_, ?_⟩
  · intro i j hij
    show Disjoint (box (e i)) (box (e j))
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    generalize e i = p at hne ⊢
    generalize e j = q at hne ⊢
    obtain ⟨⟨p₁, p₂⟩, p₃⟩ := p
    obtain ⟨⟨q₁, q₂⟩, q₃⟩ := q
    by_cases h₁ : p₁ = q₁
    · by_cases h₂ : p₂ = q₂
      · subst h₁ h₂
        refine (disjoint_image_iff hk.injective).2 (Disjoint.set_prod_left ?_ _ _)
        exact hcd _ fun h => hne (congrArg (Sigma.mk _) h)
      · exact (hd' h₂).mono ((hbox _).trans inter_subset_right) ((hbox _).trans inter_subset_right)
    · exact (hd h₁).mono ((hbox _).trans inter_subset_left) ((hbox _).trans inter_subset_left)
  · intro l
    exact disjoint_union_left.2
      ⟨(hZd _).mono inter_subset_left ((hbox (e l)).trans inter_subset_left),
        (hZd' _).mono inter_subset_right ((hbox (e l)).trans inter_subset_right)⟩
  · refine Subset.antisymm (fun x hx => ?_) (union_subset (union_subset
      (fun x hx => ⟨hOe.ge (Or.inl hx.1), hx.2⟩) fun x hx => ⟨hx.1, hOe'.ge (Or.inl hx.2)⟩)
      (iUnion_subset fun l x hx => ⟨hOe.ge (Or.inr (mem_iUnion.2 ⟨_, ((hbox (e l)) hx).1⟩)),
        hOe'.ge (Or.inr (mem_iUnion.2 ⟨_, ((hbox (e l)) hx).2⟩))⟩))
    rcases hOe.le hx.1 with h | h
    · exact Or.inl (Or.inl ⟨h, hx.2⟩)
    · rcases hOe'.le hx.2 with h' | h'
      · exact Or.inl (Or.inr ⟨hx.1, h'⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hcover i j ⟨hi, hj⟩)
        refine Or.inr (mem_iUnion.2 ⟨e.symm ⟨(i, j), l⟩, ?_⟩)
        show x ∈ box _
        rwa [e.apply_symm_apply]

end Topology
