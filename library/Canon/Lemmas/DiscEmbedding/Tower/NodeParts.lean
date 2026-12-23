/-
Trimmed parts of a storey with hung caps.
-/
import Canon.Lemmas.DiscEmbedding.Tower.Hung
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Trimmed parts of a storey with hung caps

A storey with sets hung on its caps falls into one part on each circle.  Cutting a part at a small
level off its collar leaves the part, with what hangs on it, of the trimmed storey on the shifted
circle.  So the trimmed parts at different levels are nested, squeeze from their shifted circles
onto graphs, are pieces with null loops where their hung sets are, and give the shifted circles
null caps over the complement of any room which holds them.

## Main definitions

* `DiscEmbedding.trimPart`: a part less the collar below a level.

## Main results

* `DiscEmbedding.IsStorey.exists_trimmed_parts`: the parts and their trimmings.
-/

open Set Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M]

/-- The part `K` on the framed circle `C` less the collar below the level `ε`. -/
def trimPart (C : ℂ × ℂ → M) (K : Set M) (ε : ℝ) : Set M :=
  K \ (fun q : ℝ × ℝ => C ((q.1 : ℂ), (q.2 : ℂ))) '' (univ ×ˢ Ico 0 ε)

variable [ChartedSpace HM M] [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

omit [T2Space M] [CompleteSpace EM] in
/-- The parts of a storey are connected. -/
private theorem isPreconnected_parts {X S : Set M} {κ : Type*} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type _, PlumbedDiscs J M ι)} (h : IsStorey J X C n P S) {K : κ → Set M}
    (hS : S = ⋃ k, K k)
    (hnull : ∀ W : Set M, (∀ x : ↥W, ∃ V ∈ nhds x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
          l.Homotopic (Path.refl a)) →
        S ⊆ W → ∀ (G : Type) [Group G] (τ : PathTransport ↥W G),
        (∀ d ∈ P, ∀ pq ∈ d.2.pairs, pq.1.1 = pq.2.1 → ∀ (x : ↥W) (γ : Path x x),
          (∀ t : I, (γ t : M) = d.2.toFun pq.1.1
            ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) → τ.toFun γ = 1) →
        ∀ k, IsPotentialPiece τ (Subtype.val ⁻¹' K k : Set ↥W)) (k : κ) :
    IsPreconnected (K k) := by
  have hW : IsOpen (J.interior M) := J.isOpen_interior (n := ∞) (by simp)
  have hk : K k ⊆ J.interior M := fun y hy => h.subset_interior (hS ▸ mem_iUnion.2 ⟨k, hy⟩)
  let τ : PathTransport ↥(J.interior M) PUnit :=
    { toFun := fun _ => 1
      map_trans := fun _ _ => (one_mul _).symm
      map_homotopic := fun _ => rfl }
  have := (hnull _ (exists_nhds_loops_null J hW) h.subset_interior PUnit τ
    (fun _ _ _ _ _ _ _ _ => rfl) k).isPathConnected.isConnected.isPreconnected
  have := this.image _ continuous_subtype_val.continuousOn
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hk] at this

/-- A connected set in finitely many disjoint compact sets through a point of one of them lies
in it. -/
private theorem subset_of_mem_parts {κ : Type*} [Finite κ] {K : κ → Set M} {A : Set M}
    (hd : Pairwise (Disjoint on K)) (hc : ∀ k, IsCompact (K k)) (hA : IsPreconnected A)
    (hsub : A ⊆ ⋃ k, K k) {k : κ} {y : M} (hyA : y ∈ A) (hyK : y ∈ K k) : A ⊆ K k := by
  refine Disjoint.subset_left_of_subset_union (s := A) (t := K k)
    (u := ⋃ l : {l // l ≠ k}, K l) (fun z hz => ?_) ?_
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hz)
    by_cases hlk : l = k
    · exact Or.inl (hlk ▸ hl)
    · exact Or.inr (mem_iUnion.2 ⟨⟨l, hlk⟩, hl⟩)
  · refine disjoint_left.2 fun z hz hz' => ?_
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _ (hc k).isClosed
      (isClosed_iUnion_of_finite fun l : {l // l ≠ k} => (hc l).isClosed)
      (fun w hw => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hw)
        by_cases hlk : l = k
        · exact Or.inl (hlk ▸ hl)
        · exact Or.inr (mem_iUnion.2 ⟨⟨l, hlk⟩, hl⟩))
      (by rw [(disjoint_iUnion_right.2 fun l : {l // l ≠ k} => hd (Ne.symm l.2)).inter_eq,
        inter_empty]) with h' | h'
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hz'
      exact disjoint_left.1 (hd (Ne.symm l.2)) (h' hz) hl
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (h' hyA)
      exact disjoint_left.1 (hd (Ne.symm l.2)) hyK hl

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The double point loops of the caps of one part of a storey die where what hangs on them is. -/
private theorem IsHung.homotopic_refl_of_subset {ι : Type*} {D : PlumbedDiscs J M ι} {i : ι}
    {Z U W : Set M} (h : IsHung J D i Z U) (hW : IsOpen W) (hWi : W ⊆ J.interior M)
    (hdisc : (fun x : ℂ => D.toFun i (x, 0)) '' ball 0 1 ⊆ W) (hZ : Z ⊆ W)
    {pq : (ι × ℂ) × (ι × ℂ)} (hpq : pq ∈ D.pairs) (hi : pq.1.1 = i) (x : ↥W) (γ : Path x x)
    (hγ : ∀ t : I, (γ t : M) = D.toFun i ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) :
    γ.Homotopic (Path.refl x) :=
  h.homotopic_refl W hW hWi (union_subset hdisc hZ) pq hpq hi x γ hγ

/-- A slot of a cap: a cap and one of its discs. -/
private abbrev Slot (J : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] :=
  Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1

/-- The caps of a storey whose discs lie in the part `K`. -/
private def slots (P : Set (Σ ι : Type, PlumbedDiscs J M ι)) (K : Set M) : Set (Slot J M) :=
  {s | s.1 ∈ P ∧ s.1.2.disc s.2 ⊆ K}

/-- The loops of a part with what hangs on its caps die with those of the hung sets. -/
private theorem loopNullPiece_hung {X : Set M} {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S U : Set M} (h : IsStorey J X C n P S)
    [LocallyPathConnectedSpace M]
    {K : κ → Set M} (hS : S = ⋃ k, K k) (hKd : Pairwise (Disjoint on K))
    (hKc : ∀ k, IsCompact (K k)) (hKX : ∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0))
    {Z : Slot J M → Set M}
    (hZ : ∀ s, s.1 ∈ P → IsHung J s.1.2 s.2 (Z s) U ∧
      Z s ∩ (S ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1)
    (hZd : ∀ s t, s.1 ∈ P → t.1 ∈ P → s ≠ t → Disjoint (Z s) (Z t)) (k : κ)
    (hfin : (slots P (K k)).Finite) {W : Set M} (hW : IsOpen W) (hWi : W ⊆ J.interior M)
    (hUW : U ⊆ W) (hsub : K k ∪ (⋃ s ∈ slots P (K k), Z s) ⊆ W) :
    LoopNullPiece (Subtype.val ⁻¹' (K k ∪ ⋃ s ∈ slots P (K k), Z s) : Set ↥W) := by
  classical
  have hsmall := exists_nhds_loops_null J hW
  have hKW : K k ⊆ W := subset_union_left.trans hsub
  have hball : ∀ s : Slot J M,
      (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 ⊆ s.1.2.disc s.2 :=
    fun s => image_mono ball_subset_closedBall
  obtain ⟨P'', hP'', hsub'', -⟩ := h.restrict hS hKd hKc hKX (fun _ : Unit => k)
    (injective_of_subsingleton _)
  obtain ⟨L, hL, -, -, -, -, -, hcaps'', hnull''⟩ := hP''.exists_components
  rw [iUnion_const] at hL hnull'' hcaps''
  have hLk : K k = L () := hL.trans (Subset.antisymm (iUnion_subset fun u => subset_rfl)
    (subset_iUnion L ()))
  have hbase : LoopNullPiece (Subtype.val ⁻¹' K k : Set ↥W) := by
    rw [hLk]
    refine hnull'' W hsmall hKW (fun d' hd' => ?_) ()
    have hsupp := (hcaps'' d' hd').2
    obtain ⟨d, hd, g, hg, he⟩ := hsub'' d' hd'
    rw [he] at hsupp ⊢
    refine PlumbedDiscs.HasNullDoubleLoops.comap fun pq hpq _ hi x γ hγ => ?_
    obtain ⟨i, hi⟩ := hi
    have hdK : d.2.disc pq.1.1 ⊆ K k := by
      rw [← hi]
      exact (subset_iUnion (d.2.comap g hg).disc i).trans hsupp
    have hs : (⟨d, pq.1.1⟩ : Slot J M) ∈ slots P (K k) := ⟨hd, hdK⟩
    exact (hZ _ hd).1.homotopic_refl_of_subset hW hWi
      ((hball ⟨d, pq.1.1⟩).trans (hdK.trans hKW))
      ((subset_biUnion_of_mem (u := Z) hs).trans (subset_union_right.trans hsub))
      hpq rfl x γ hγ
  suffices hall : ∀ t : Finset ↥(slots P (K k)),
      LoopNullPiece (Subtype.val ⁻¹' (K k ∪ ⋃ a ∈ t, Z a.1) : Set ↥W) by
    have := hfin.fintype
    have huniv : (⋃ a ∈ (Finset.univ : Finset ↥(slots P (K k))), Z a.1) =
        ⋃ s ∈ slots P (K k), Z s :=
      Subset.antisymm (iUnion₂_subset fun a _ => subset_biUnion_of_mem (u := Z) a.2)
        (iUnion₂_subset fun s hs => subset_iUnion₂ (s := fun a _ => Z a.1)
          (⟨s, hs⟩ : ↥(slots P (K k))) (Finset.mem_univ _))
    exact huniv ▸ hall Finset.univ
  intro t
  induction t using Finset.induction with
  | empty =>
    rw [show (⋃ a ∈ (∅ : Finset ↥(slots P (K k))), Z a.1) = ∅ by simp only
      [Finset.notMem_empty, iUnion_false, iUnion_empty], union_empty]
    exact hbase
  | insert a t hat ih =>
    have hdW : a.1.1.2.disc a.1.2 ⊆ W := a.2.2.trans hKW
    have hZW : Z a.1 ⊆ W :=
      (subset_biUnion_of_mem (u := Z) a.2).trans (subset_union_right.trans hsub)
    have hpiece := (hZ a.1 a.2.1).1.loopNullPiece W hW hWi hUW (union_subset hdW hZW)
    have heq : K k ∪ ⋃ b ∈ insert a t, Z b.1 =
        (K k ∪ ⋃ b ∈ t, Z b.1) ∪ (a.1.1.2.disc a.1.2 ∪ Z a.1) := by
      rw [Finset.set_biUnion_insert]
      refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
      · rcases hy with hy | hy | hy
        exacts [Or.inl (Or.inl hy), Or.inr (Or.inr hy), Or.inl (Or.inr hy)]
      · rcases hy with (hy | hy) | (hy | hy)
        exacts [Or.inl hy, Or.inr (Or.inr hy), Or.inl (a.2.2 hy), Or.inr (Or.inl hy)]
    rw [heq, preimage_union]
    refine ih.union hsmall hpiece ?_
    have hpc : IsPathConnected (a.1.1.2.disc a.1.2) :=
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩).image' fun x hx =>
        (a.1.1.2.contMDiffAt_disc a.1.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two)).1
          |>.continuousAt.continuousWithinAt
    convert hpc.preimage_coe hdW using 1
    rw [← preimage_inter]
    refine congrArg _ (Subset.antisymm ?_ fun y hy => ⟨Or.inl (a.2.2 hy), Or.inl hy⟩)
    rintro y ⟨hy, hy' | hy'⟩
    · exact hy'
    rcases hy with hy | hy
    · exact hball a.1 ((hZ a.1 a.2.1).2 ⟨hy', Or.inl (hS ▸ mem_iUnion.2 ⟨k, hy⟩)⟩)
    · obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
      exact absurd hy' (disjoint_left.1 (hZd b.1 a.1 b.2.1 a.2.1
        fun e => hat ((Subtype.ext e : b = a) ▸ hb)) hyb)

/-- A circle of a high storey with hung caps has null caps over the complement of any room which
holds its part and what hangs on that. -/
private theorem hasNullCaps_hung {X : Set M} {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S U : Set M} (h : IsStorey J X C n P S)
    [LocallyPathConnectedSpace M] (hn : 6 ≤ n) (hC : ∀ k, IsTube J circlePeriods (C k))
    {K : κ → Set M} (hS : S = ⋃ k, K k) (hKd : Pairwise (Disjoint on K))
    (hKc : ∀ k, IsCompact (K k)) (hKX : ∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0))
    {Z : Slot J M → Set M}
    (hZ : ∀ s, s.1 ∈ P → IsHung J s.1.2 s.2 (Z s) U ∧
      Z s ∩ (S ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1) (k : κ)
    {R : Set M} (hR : IsOpen R) (hRi : R ⊆ J.interior M)
    (hsub : (K k ∪ ⋃ s ∈ slots P (K k), Z s) \ (range fun s : ℝ => C k ((s : ℂ), 0)) ⊆ R)
    (hcoreR : Disjoint (range fun s : ℝ => C k ((s : ℂ), 0)) R) :
    HasNullCaps J Rᶜ fun _ : Unit => C k := by
  obtain ⟨hcl, -⟩ := h.storeyBody_spec hC
  set W := (J.interior M \ Rᶜ) \ (storeyBody P S ∩ K k) with hWdef
  have hW : IsOpen W := by
    rw [hWdef, sdiff_compl, inter_eq_right.2 hRi]
    exact hR.sdiff (hcl.inter (hKc k).isClosed)
  have hmem : ∀ y ∈ K k ∪ ⋃ s ∈ slots P (K k), Z s, y ∉ X →
      (y ∈ S → y ∉ storeyBody P S) → y ∈ W := fun y hy hyX hyb => by
    have hyR : y ∈ R := hsub ⟨hy, fun hyc => hyX ((hKX k).superset hyc).2⟩
    exact ⟨⟨hRi hyR, fun h => h hyR⟩, fun h => hyb h.1.1 h.1⟩
  refine h.hasNullCaps_component hn hS hKd hKc hKX k
    (fun y hy => disjoint_left.1 hcoreR hy)
    (disjoint_left.2 fun y hy hyR => hyR (hsub ⟨Or.inl hy.1, hy.2⟩)) ?_
  intro d hd pq hpq _ hdK x γ hγ
  have hs : (⟨d, pq.1.1⟩ : Slot J M) ∈ slots P (K k) := ⟨hd, hdK⟩
  refine (hZ ⟨d, pq.1.1⟩ hd).1.homotopic_refl_of_subset hW (fun y hy => hy.1.1) ?_ ?_ hpq rfl x γ hγ
  · rintro _ ⟨z, hz, rfl⟩
    refine hmem _ (Or.inl (hdK ⟨z, ball_subset_closedBall hz, rfl⟩))
      (h.toFun_cap_notMem d hd _ z hz) fun _ hb => hb.2 ?_
    exact mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨_, z, hz, rfl⟩⟩
  · intro y hy
    refine hmem _ (Or.inr (mem_iUnion₂.2 ⟨_, hs, hy⟩)) (fun hyX => ?_) fun hyS hb => hb.2 ?_
    · obtain ⟨z, hz, rfl⟩ := (hZ ⟨d, pq.1.1⟩ hd).2 ⟨hy, Or.inr hyX⟩
      exact h.toFun_cap_notMem d hd _ z hz hyX
    · obtain ⟨z, hz, rfl⟩ := (hZ ⟨d, pq.1.1⟩ hd).2 ⟨hy, Or.inl hyS⟩
      exact mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨_, z, hz, rfl⟩⟩

/-- **Trimmed parts.**  A storey with sets hung on its caps has one part on each circle.  At all
small levels the part less the collar below the level is compact, squeezes from the shifted circle
onto graphs, is a piece with null loops in open sets with `U`, and gives the shifted circle null
caps over the complement of any room holding the rest of it. -/
theorem IsStorey.exists_trimmed_parts {X : Set M} {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M}
    {n : ℕ} {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S U : Set M}
    (h : IsStorey J X C n P S) (hn : 6 ≤ n) (hC : ∀ k, IsTube J circlePeriods (C k))
    {Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M}
    (hZ : ∀ s, s.1 ∈ P → IsHung J s.1.2 s.2 (Z s) U ∧
      Z s ∩ (S ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1)
    (hZd : ∀ s t, s.1 ∈ P → t.1 ∈ P → s ≠ t → Disjoint (Z s) (Z t)) :
    ∃ δ > (0 : ℝ), ∃ K : κ → Set M,
      Pairwise (Disjoint on K) ∧ (∀ k, IsCompact (K k)) ∧
      (S ∪ ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ P}, Z s) = ⋃ k, K k ∧
      (∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0)) ∧
      (∀ k, ∀ ρ ∈ Icc 0 δ, ∀ s : ℝ, C k ((s : ℂ), (ρ : ℂ)) ∈ K k) ∧
      ∀ k, ∀ ε ∈ Ioo (0 : ℝ) δ,
        IsCompact (trimPart (C k) (K k) ε) ∧
        IsGraphCollapsible J (trimPart (C k) (K k) ε)
          (range fun s : ℝ => shiftCircle (C k) ε ((s : ℂ), 0)) ∧
        (∀ W, IsOpen W → W ⊆ J.interior M → U ⊆ W → trimPart (C k) (K k) ε ⊆ W →
          LoopNullPiece (Subtype.val ⁻¹' trimPart (C k) (K k) ε : Set ↥W)) ∧
        ∀ R, IsOpen R → R ⊆ J.interior M →
          trimPart (C k) (K k) ε \ range (fun s : ℝ => shiftCircle (C k) ε ((s : ℂ), 0)) ⊆ R →
          Disjoint (range fun s : ℝ => shiftCircle (C k) ε ((s : ℂ), 0)) R →
          HasNullCaps J Rᶜ fun _ : Unit => shiftCircle (C k) ε := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J M
  have hn0 : 0 < n := by omega
  obtain ⟨K₀, hS, hKd, hKc, hKX, hslot, -, hfin, hcaps, hnull⟩ :=
    IsStorey.exists_components_hung.{0, _, _, _, 0} h
  obtain ⟨ε₀, hε₀, htrim⟩ := h.exists_trim
  -- the collars lie in the parts
  have hcollar : ∀ ε ∈ Ioo 0 ε₀, ∀ k, rimCollar (C k) ε ⊆ K₀ k := by
    intro ε hε k
    obtain ⟨P', S', -, hSS, -⟩ := htrim ε hε
    refine subset_of_mem_parts hKd hKc ?_ ?_ ⟨0, 0, ⟨le_rfl, hε.1.le⟩, rfl⟩
      ((hKX k).symm.subset ⟨0, by simp⟩).1
    · have hr : rimCollar (C k) ε =
          (fun q : ℝ × ℝ => C k ((q.1 : ℂ), (q.2 : ℂ))) '' (univ ×ˢ Icc 0 ε) := by
        ext y
        exact ⟨fun ⟨s, t, ht, he⟩ => ⟨(s, t), ⟨mem_univ _, ht⟩, he⟩,
          fun ⟨⟨s, t⟩, ⟨_, ht⟩, he⟩ => ⟨s, t, ht, he⟩⟩
      rw [hr]
      exact (isPreconnected_univ.prod isPreconnected_Icc).image _
        ((hC k).contMDiff.continuous.comp (by fun_prop)).continuousOn
    · rw [← hS, hSS]
      exact (subset_iUnion (fun k => rimCollar (C k) ε) k).trans subset_union_right
  -- the caps of one part and the sets on them
  let sl : κ → Set (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) := fun k =>
    {s | s.1 ∈ P ∧ s.1.2.disc s.2 ⊆ K₀ k}
  have hslfin : {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ P}.Finite := by
    have := hfin.to_subtype
    have : ∀ d : ↥P, Finite d.1.1 := fun d => (hslot d d.2).1
    exact (finite_range fun q : Σ d : ↥P, d.1.1 =>
      (⟨q.1.1, q.2⟩ : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1)).subset
      fun s hs => ⟨⟨⟨s.1, hs⟩, s.2⟩, rfl⟩
  have hball : ∀ s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1,
      (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 ⊆ s.1.2.disc s.2 :=
    fun s => image_mono ball_subset_closedBall
  have hZK : ∀ s, s.1 ∈ P → Z s ∩ S ⊆ s.1.2.disc s.2 := fun s hs y hy =>
    hball s ((hZ s hs).2 ⟨hy.1, Or.inl hy.2⟩)
  have hone : ∀ {s k l}, s ∈ sl k → s.1.2.disc s.2 ⊆ K₀ l → l = k := by
    intro s k l hs hl
    obtain ⟨y, hy⟩ := (s.1.2.infinite_disc s.2).nonempty
    by_contra hne
    exact disjoint_left.1 (hKd hne) (hl hy) (hs.2 hy)
  let K : κ → Set M := fun k => K₀ k ∪ ⋃ s ∈ sl k, Z s
  refine ⟨ε₀ / 2, by linarith, K, fun k l hkl => ?_, fun k => ?_, ?_, fun k => ?_,
    fun k ρ hρ s => ?_, fun k ε hε => ?_⟩
  · refine disjoint_left.2 ?_
    rintro y (hy | hy) (hy' | hy')
    · exact disjoint_left.1 (hKd hkl) hy hy'
    · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (hKd hkl) hy
        (ht.2 (hZK t ht.1 ⟨hyt, hS ▸ mem_iUnion.2 ⟨k, hy⟩⟩))
    · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
      exact disjoint_left.1 (hKd hkl)
        (ht.2 (hZK t ht.1 ⟨hyt, hS ▸ mem_iUnion.2 ⟨l, hy'⟩⟩)) hy'
    · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
      obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy'
      obtain rfl : a = b := by_contra fun hab =>
        disjoint_left.1 (hZd a b ha.1 hb.1 hab) hya hyb
      exact hkl (hone hb ha.2)
  · exact (hKc k).union ((hslfin.subset fun s hs => hs.1).isCompact_biUnion
      fun s hs => (hZ s hs.1).1.isCompact)
  · rw [hS]
    refine Subset.antisymm (union_subset (iUnion_mono fun k => subset_union_left)
      (iUnion₂_subset fun s hs => ?_)) (iUnion_subset fun k => union_subset_union
      (subset_iUnion K₀ k) (biUnion_subset_biUnion_left fun s hs => hs.1))
    obtain ⟨k, hk⟩ := (hslot s.1 hs).2 s.2
    exact Subset.trans (Subset.trans (subset_biUnion_of_mem (u := Z) (⟨hs, hk⟩ : s ∈ sl k))
      subset_union_right) (subset_iUnion K k)
  · refine Subset.antisymm ?_ fun y hy => ⟨Or.inl ((hKX k).superset hy).1,
      ((hKX k).superset hy).2⟩
    rintro y ⟨hy | hy, hyX⟩
    · exact (hKX k).subset ⟨hy, hyX⟩
    · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
      obtain ⟨x, hx, rfl⟩ := (hZ s hs.1).2 ⟨hys, Or.inr hyX⟩
      exact absurd hyX (h.toFun_cap_notMem s.1 hs.1 s.2 x hx)
  · exact Or.inl (hcollar (ε₀ / 2) ⟨by linarith, by linarith⟩ k ⟨s, ρ, hρ, rfl⟩)
  · have hε' : ε ∈ Ioo 0 ε₀ := ⟨hε.1, by linarith [hε.2]⟩
    obtain ⟨P', S', h', hSS, hbody⟩ := htrim ε hε'
    obtain ⟨rfl, -⟩ := hbody hn0
    obtain ⟨K', hS', hKd', hKc', hKX', hslot', hcol', -, hcaps', hnull'⟩ :=
      IsStorey.exists_components_hung.{0, _, _, _, 0} h'
    have hC' : ∀ k, IsTube J circlePeriods (shiftCircle (C k) ε) := fun k => (hC k).shiftCircle ε
    set col : Set M := (fun q : ℝ × ℝ => C k ((q.1 : ℂ), (q.2 : ℂ))) '' (univ ×ˢ Ico 0 ε)
      with hcoldef
    have hcorek : ∀ l, (range fun s : ℝ => shiftCircle (C l) ε ((s : ℂ), 0)) ⊆
        rimCollar (C l) ε := by
      rintro l _ ⟨s, rfl⟩
      exact ⟨s, ε, ⟨hε.1.le, le_rfl⟩, by simp [shiftCircle]⟩
    have hcolrim : col ⊆ rimCollar (C k) ε := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨s, t, ⟨ht.1, ht.2.le⟩, rfl⟩
    -- the parts of the trimmed storey
    have hK'K : ∀ l, K' l ⊆ K₀ l := fun l => by
      have hp : shiftCircle (C l) ε (((0 : ℝ) : ℂ), 0) ∈ K' l :=
        ((hKX' l).superset (mem_range_self (0 : ℝ))).1
      refine subset_of_mem_parts hKd hKc (isPreconnected_parts h' hS' hnull' l) ?_ hp
        (hcollar ε hε' l (hcorek l (mem_range_self (0 : ℝ))))
      rw [← hS, hSS, hS']
      exact (subset_iUnion K' l).trans subset_union_left
    have hcolK' : ∀ y ∈ col, ∀ l, y ∉ K' l := by
      intro y hy l hyl
      have hyc : y ∈ rimCollar (C k) ε := hcolrim hy
      obtain rfl : l = k := by_contra fun hne =>
        disjoint_left.1 (hKd hne) (hK'K l hyl) (hcollar ε hε' k hyc)
      obtain ⟨s, hs⟩ := (hKX' l).subset ⟨hyl, Or.inr (mem_iUnion.2 ⟨l, hyc⟩)⟩
      obtain ⟨⟨s', t⟩, ⟨-, ht⟩, rfl⟩ := hy
      have he := ((hC l).eq_iff _ _).1 hs
      have : (ε : ℂ) = (t : ℂ) := by simpa using he.1
      exact ht.2.ne (Complex.ofReal_injective this).symm
    have hZX' : ∀ s, s.1 ∈ P' → ∀ y ∈ Z s, y ∈ X ∪ ⋃ l, rimCollar (C l) ε → False := by
      intro s hs y hy hy'
      have hyS : y ∈ S ∪ X := hy'.elim Or.inr fun hy' => Or.inl (hSS ▸ Or.inr hy')
      obtain ⟨x, hx, rfl⟩ := (hZ s hs).2 ⟨hy, hyS⟩
      exact h'.toFun_cap_notMem s.1 hs s.2 x hx hy'
    have hpart : K₀ k \ col = K' k := by
      refine Subset.antisymm (fun y hy => ?_) fun y hy =>
        ⟨hK'K k hy, fun h => hcolK' y h k hy⟩
      rcases hSS.subset (hS ▸ mem_iUnion.2 ⟨k, hy.1⟩) with hy' | hy'
      · obtain ⟨l, hl⟩ := mem_iUnion.1 (hS' ▸ hy')
        obtain rfl : l = k := by_contra fun hne =>
          disjoint_left.1 (hKd hne) (hK'K l hl) hy.1
        exact hl
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hy'
        obtain rfl : l = k := by_contra fun hne =>
          disjoint_left.1 (hKd hne) (hcollar ε hε' l hl) hy.1
        obtain ⟨s, t, ht, rfl⟩ := hl
        rcases ht.2.lt_or_eq with hlt | rfl
        · exact absurd ⟨(s, t), ⟨mem_univ _, ht.1, hlt⟩, rfl⟩ hy.2
        · exact ((hKX' l).superset ⟨s, by simp [shiftCircle]⟩).1
    have hsl : ∀ s, s.1 ∈ P' → (s.1.2.disc s.2 ⊆ K' k ↔ s ∈ sl k) := fun s hs => by
      refine ⟨fun hd => ⟨hs, hd.trans (hK'K k)⟩, fun hd => ?_⟩
      obtain ⟨l, hl⟩ := (hslot' s.1 hs).2 s.2
      obtain rfl := hone hd (hl.trans (hK'K l))
      exact hl
    have hslEq : slots P' (K' k) = sl k := ext fun s =>
      ⟨fun hs => (hsl s hs.1).1 hs.2, fun hs => ⟨hs.1, (hsl s hs.1).2 hs⟩⟩
    have htrimEq : trimPart (C k) (K k) ε = K' k ∪ ⋃ s ∈ slots P' (K' k), Z s := by
      rw [hslEq]
      show (K₀ k ∪ _) \ col = _
      rw [union_sdiff_distrib, hpart]
      congr 1
      refine sdiff_eq_left.2 (disjoint_left.2 fun y hy hy' => ?_)
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
      exact hZX' s hs.1 y hys (Or.inr (mem_iUnion.2 ⟨k, hcolrim hy'⟩))
    have hslk : (slots P' (K' k)).Finite := hslfin.subset fun s hs => hs.1
    have hZ' : ∀ s, s.1 ∈ P' → IsHung J s.1.2 s.2 (Z s) U ∧
        Z s ∩ (S' ∪ (X ∪ ⋃ l, rimCollar (C l) ε)) ⊆
          (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 := fun s hs =>
      ⟨(hZ s hs).1, fun y ⟨hy, hy'⟩ => hy'.elim
        (fun hy' => (hZ s hs).2 ⟨hy, Or.inl (hSS ▸ Or.inl hy')⟩)
        fun hy' => (hZX' s hs y hy hy').elim⟩
    rw [htrimEq]
    refine ⟨(hKc' k).union (hslk.isCompact_biUnion fun s hs => (hZ s hs.1).1.isCompact), ?_,
      fun W hW hWi hUW hsub => loopNullPiece_hung h' hS' hKd' hKc' hKX' hZ' hZd k hslk hW hWi hUW
        hsub,
      fun R hR hRi hsub hcoreR =>
        hasNullCaps_hung h' hn hC' hS' hKd' hKc' hKX' hZ' k hR hRi hsub hcoreR⟩
    exact hcol' Z (fun s hs => ⟨(hZ s hs).1.isCompact.isClosed,
      fun y hy => hball s ((hZ' s hs).2 hy), (hZ s hs).1.isGraphCollapsible⟩) hZd k

end DiscEmbedding

end
