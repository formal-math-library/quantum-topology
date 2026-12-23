/-
Paths pushed off closed sets with simply connected neighbourhoods.
-/
import Canon.Lemmas.Topology.FinitePuncture
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Pushing curves off scars

A closed set all whose neighbourhoods hold an open simply connected one that stays path-connected
without the set, as a closed disc in a surface, can be left by every path with ends off it, without
moving through a second closed set.  So a closed curve that is essential in a surface and null in
a larger space gives one off finitely many disjoint such sets.

## Main definitions

* `LowDimensionalTopology.Tower.HasPushNhds`.

## Main results

* `LowDimensionalTopology.Tower.exists_homotopic_off`: paths leave finitely many such sets.
* `LowDimensionalTopology.Tower.exists_circleMap_off`: an essential null curve off them.
-/

open Set Topology unitInterval Canon

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every open set about `E` holds an open simply connected neighbourhood of `E` that stays
path-connected without `E`. -/
def HasPushNhds (E : Set X) : Prop :=
  ∀ O, IsOpen O → E ⊆ O →
    ∃ W, IsOpen W ∧ E ⊆ W ∧ W ⊆ O ∧ IsSimplyConnected W ∧ IsPathConnected (W \ E)

/-- A set with push neighbourhoods lies inside or outside every open and closed set. -/
theorem HasPushNhds.subset_or_disjoint {E C : Set X} (hE : HasPushNhds E) (hC : IsClopen C) :
    E ⊆ C ∨ Disjoint E C := by
  obtain ⟨W, -, hEW, -, hsc, -⟩ := hE univ isOpen_univ (subset_univ E)
  have hW := hsc.isPathConnected.isConnected.isPreconnected
  rcases (W ∩ C).eq_empty_or_nonempty with h | h
  · exact Or.inr ((disjoint_iff_inter_eq_empty.2 h).mono_left hEW)
  · exact Or.inl (hEW.trans (hW.subset_isClopen hC h))

/-- An open embedding pulls back a set in its range with push neighbourhoods to one. -/
theorem HasPushNhds.preimage {E : Set X} (hE : HasPushNhds E) {f : Y → X} (hf : IsOpenEmbedding f)
    (hEf : E ⊆ range f) : HasPushNhds (f ⁻¹' E) := by
  intro O hO hEO
  obtain ⟨W, hW, hEW, hWO, hsc, hpc⟩ := hE (f '' O) (hf.isOpenMap O hO) fun x hx => by
    obtain ⟨y, rfl⟩ := hEf hx
    exact mem_image_of_mem f (hEO hx)
  have himg : f '' (f ⁻¹' W) = W :=
    image_preimage_eq_of_subset (hWO.trans (image_subset_range f O))
  refine ⟨f ⁻¹' W, hW.preimage hf.continuous, preimage_mono hEW, fun y hy => ?_, ?_, ?_⟩
  · exact hf.injective.mem_set_image.1 (hWO hy)
  · rw [← hf.isEmbedding.isSimplyConnected_image, himg]
    exact hsc
  · rw [hf.isEmbedding.isInducing.isPathConnected_iff, ← preimage_sdiff,
      image_preimage_eq_of_subset (sdiff_subset.trans (hWO.trans (image_subset_range f O)))]
    exact hpc

/-- An open embedding carries a set with push neighbourhoods to one. -/
theorem HasPushNhds.image {E : Set X} (hE : HasPushNhds E) {f : X → Y} (hf : IsOpenEmbedding f) :
    HasPushNhds (f '' E) := by
  intro O hO hEO
  obtain ⟨W, hW, hEW, hWO, hsc, hpc⟩ :=
    hE (f ⁻¹' O) (hO.preimage hf.continuous) (image_subset_iff.1 hEO)
  refine ⟨f '' W, hf.isOpenMap W hW, image_mono hEW, image_subset_iff.2 hWO, ?_, ?_⟩
  · rw [hf.isEmbedding.isSimplyConnected_image]
    exact hsc
  · rw [← image_sdiff hf.injective, ← hf.isEmbedding.isInducing.isPathConnected_iff]
    exact hpc

/-- A path with ends off a closed set with a push neighbourhood is homotopic to one off it that
moves only through the neighbourhood. -/
theorem exists_homotopic_off_nhd {E G W : Set X} (hE : IsClosed E) (hG' : IsClosed G)
    (hW : IsOpen W) (hEW : E ⊆ W)
    (hsc : IsSimplyConnected W) (hpc : IsPathConnected (W \ E)) (hWG : Disjoint W G)
    {a b : X} (γ : Path a b) (ha : a ∉ E) (hb : b ∉ E) (hG : ∀ s, γ s ∉ G) :
    ∃ γ' : Path a b, γ'.Homotopic γ ∧ ∀ s, γ' s ∉ E ∪ G := by
  let C : Bool → Set X := fun i => bif i then W else (E ∪ G)ᶜ
  have hC : ∀ x ∉ G, ∃ i, x ∈ C i := fun x hxG =>
    (em (x ∈ E)).elim (fun h => ⟨true, hEW h⟩) fun h => ⟨false, fun h' => h'.elim h hxG⟩
  -- every point off `G` is joined to one off both inside every member that contains it
  have hout : ∀ x ∉ G, ∃ y, y ∉ E ∪ G ∧ ∃ δ : Path y x, ∀ i, x ∈ C i → ∀ s, δ s ∈ C i :=
    fun x hxG => by
      by_cases hx : x ∈ E
      · obtain ⟨y, hy, hy'⟩ := hpc.nonempty
        refine ⟨y, fun h => h.elim hy' fun h => disjoint_left.1 hWG hy h,
          (hsc.isPathConnected.joinedIn y hy x (hEW hx)).somePath, ?_⟩
        rintro (_ | _) hi s
        · exact absurd (Or.inl hx) hi
        · exact (hsc.isPathConnected.joinedIn y hy x (hEW hx)).somePath_mem s
      · exact ⟨x, fun h => h.elim hx hxG, Path.refl x, fun i hi _ => hi⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => γ ⁻¹' C i)
      (fun i => (by cases i; exacts [(hE.union hG').isOpen_compl, hW] : IsOpen (C i)).preimage
        γ.continuous)
      fun s _ => mem_iUnion.2 (hC (γ s) (hG s))
  have key : ∀ m, ∃ y, ∃ η : Path (γ 0) y, (∀ s, η s ∉ E ∪ G) ∧ ∃ δ : Path y (γ (t m)),
      (∀ i, γ (t m) ∈ C i → ∀ s, δ s ∈ C i) ∧ (η.trans δ).Homotopic (γ.subpath 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht0]
      refine ⟨γ 0, Path.refl _, fun _ h => ?_, Path.refl _, fun i hi _ => hi, ?_⟩
      · rcases h with h | h
        · exact ha (by simpa using h)
        · exact hG 0 h
      · rw [Path.subpath_self, Path.refl_trans_refl]
    | succ m ih =>
      obtain ⟨y, η, hη, δ, hδ, hh⟩ := ih
      obtain ⟨y', hy', δ', hδ'⟩ := hout (γ (t (m + 1))) (hG _)
      obtain ⟨i, hi⟩ := ht m
      have hle := htmono (Nat.le_succ m)
      have hseg : ∀ s, γ.subpath (t m) (t (m + 1)) s ∈ C i := fun s => by
        have hs : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le γ _ _ hle] at hs
        obtain ⟨r, hr, hrs⟩ := hs
        exact hrs ▸ hi hr
      let c := δ.trans ((γ.subpath (t m) (t (m + 1))).trans δ'.symm)
      have hc : ∀ s, c s ∈ C i := Path.trans_mem (hδ i (hi ⟨le_rfl, hle⟩))
        (Path.trans_mem hseg (Path.symm_mem (hδ' i (hi ⟨hle, le_rfl⟩))))
      obtain ⟨e, heD, he⟩ : ∃ e : Path y y', (∀ s, e s ∉ E ∪ G) ∧ e.Homotopic c := by
        have hyE : y ∉ E ∪ G := η.target ▸ hη 1
        cases i with
        | true =>
          have hy₀ : y ∈ W := by simpa [C] using hc 0
          have hy₁ : y' ∈ W := by simpa [C] using hc 1
          have hj := hpc.joinedIn y ⟨hy₀, fun h => hyE (Or.inl h)⟩ y'
            ⟨hy₁, fun h => hy' (Or.inl h)⟩
          exact ⟨hj.somePath, fun s h => h.elim (hj.somePath_mem s).2
              fun h => disjoint_left.1 hWG (hj.somePath_mem s).1 h,
            Path.Homotopic.of_forall_mem_of_isSimplyConnected hsc _ _
              (fun s => (hj.somePath_mem s).1) hc⟩
        | false => exact ⟨c, hc, Path.Homotopic.refl c⟩
      refine ⟨y', η.trans e, Path.trans_mem (s := (E ∪ G)ᶜ) hη heD, δ', hδ', ?_⟩
      have hs : ((γ.subpath 0 (t m)).trans (γ.subpath (t m) (t (m + 1)))).Homotopic
          (γ.subpath 0 (t (m + 1))) := ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩
      refine Path.Homotopic.trans ?_ ((hh.hcomp (Path.Homotopic.refl _)).trans hs)
      refine Path.Homotopic.trans
        (((Path.Homotopic.refl η).hcomp he).hcomp (Path.Homotopic.refl _)) ?_
      rw [← Path.Homotopic.Quotient.eq]
      simp only [c, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  obtain ⟨y, η, hη, δ, hδ, hh⟩ := key N
  have hend : γ (t N) = b := by rw [hN N le_rfl, γ.target]
  refine ⟨(η.trans δ).cast γ.source.symm hend.symm, ?_, ?_⟩
  · have h2 : ((γ.subpath 0 (t N)).cast γ.source.symm hend.symm) = γ := by
      ext s
      simp [Path.subpath, hN N le_rfl]
    exact (hh.pathCast γ.source.symm hend.symm).trans (h2.symm ▸ Path.Homotopic.refl _)
  · intro s
    refine Path.trans_mem (s := (E ∪ G)ᶜ) hη (hδ false ?_) s
    show γ (t N) ∉ E ∪ G
    exact fun h => h.elim (by rw [hend]; exact hb) (hG _)

/-- **Paths leave finitely many disjoint closed sets with push neighbourhoods.** -/
theorem exists_homotopic_off {ι : Type*} (A : Finset ι) {E : ι → Set X}
    (hE : ∀ i ∈ A, IsClosed (E i)) (hd : (A : Set ι).PairwiseDisjoint E)
    (hp : ∀ i ∈ A, HasPushNhds (E i)) {a b : X} (γ : Path a b)
    (ha : ∀ i ∈ A, a ∉ E i) (hb : ∀ i ∈ A, b ∉ E i) :
    ∃ γ' : Path a b, γ'.Homotopic γ ∧ ∀ i ∈ A, ∀ s, γ' s ∉ E i := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨γ, .refl γ, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j J hj ih =>
    simp only [Finset.forall_mem_insert] at hE hp ha hb ⊢
    rw [Finset.coe_insert] at hd
    obtain ⟨γ₁, h₁, hoff⟩ := ih hE.2 (hd.subset (Set.subset_insert _ _)) hp.2 ha.2 hb.2
    have hG : IsClosed (⋃ i ∈ J, E i) := J.finite_toSet.isClosed_biUnion hE.2
    have hdj : E j ⊆ (⋃ i ∈ J, E i)ᶜ := fun x hx h => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hd (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hi)
        fun e => hj (e ▸ hi)) hx hxi
    obtain ⟨W, hW, hEW, hWG, hsc, hpc⟩ := hp.1 _ hG.isOpen_compl hdj
    obtain ⟨γ', h', hoff'⟩ := exists_homotopic_off_nhd hE.1 hG hW hEW hsc hpc
      (disjoint_compl_left.mono_left hWG) γ₁ ha.1 hb.1
      fun s h => by obtain ⟨i, hi, hs⟩ := mem_iUnion₂.1 h; exact hoff i hi s hs
    exact ⟨γ', h'.trans h₁, fun s h => hoff' s (Or.inl h),
      fun i hi s h => hoff' s (Or.inr (mem_biUnion hi h))⟩

/-- **An essential null curve off scars.**  A map that is not injective on fundamental groups has
a closed curve off finitely many disjoint closed sets with push neighbourhoods that is essential
and has null-homotopic image. -/
theorem exists_circleMap_off {ι : Type*} (A : Finset ι) {E : ι → Set X}
    (hE : ∀ i ∈ A, IsClosed (E i)) (hd : (A : Set ι).PairwiseDisjoint E)
    (hp : ∀ i ∈ A, HasPushNhds (E i)) (f : C(X, Y)) {γ : C(Circle, X)}
    (hγ : ¬ γ.Nullhomotopic) (hnull : (f.comp γ).Nullhomotopic) :
    ∃ γ' : C(Circle, X), (∀ t, ∀ i ∈ A, γ' t ∉ E i) ∧ ¬ γ'.Nullhomotopic ∧
      (f.comp γ').Nullhomotopic := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, ¬ Function.Injective (FundamentalGroup.map f x) :=
    ⟨γ 1, fun h => hγ (nullhomotopic_of_injective f γ h hnull)⟩
  obtain ⟨y, hxy, hy⟩ : ∃ y, Joined x y ∧ ∀ i ∈ A, y ∉ E i := by
    by_cases h : ∃ i ∈ A, x ∈ E i
    · obtain ⟨i, hi, hxi⟩ := h
      have hcl : IsClosed (⋃ k ∈ A.erase i, E k) :=
        (A.erase i).finite_toSet.isClosed_biUnion fun k hk => hE k (Finset.mem_of_mem_erase hk)
      obtain ⟨W, -, hEW, hWG, hsc, hpc⟩ := hp i hi _ hcl.isOpen_compl fun z hz h => by
        obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd hi (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm)
          hz hzk
      obtain ⟨y, hy, hyE⟩ := hpc.nonempty
      refine ⟨y, (hsc.isPathConnected.joinedIn x (hEW hxi) y hy).joined, fun k hk => ?_⟩
      rcases eq_or_ne k i with rfl | hki
      · exact hyE
      · exact fun h => hWG hy (mem_biUnion (Finset.mem_erase.2 ⟨hki, hk⟩) h)
    · push Not at h
      exact ⟨x, .refl x, h⟩
  rw [fundamentalGroup_map_injective_iff] at hx
  push Not at hx
  obtain ⟨q, hq, hne⟩ := hx
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  let δ := hxy.somePath
  obtain ⟨p', hp', hoff⟩ := exists_homotopic_off A hE hd hp ((δ.symm.trans p).trans δ) hy hy
  refine ⟨p'.circleCurve, fun t i hi => ?_, fun h => hne ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := surjective_exp_two_pi t
    rw [Path.circleCurve_exp]
    exact hoff i hi s
  · have h1 := Path.Homotopic.Quotient.eq.2 (hp'.symm.trans
      (homotopic_refl_of_nullhomotopic_circleCurve h))
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at h1
    have h2 := congrArg (fun u => ((Path.Homotopic.Quotient.mk δ).trans u).trans
      (Path.Homotopic.Quotient.mk δ).symm) h1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h2
    rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans] at h2
  · refine ⟨f y, ?_⟩
    have h1 : (p'.map f.continuous).Homotopic (Path.refl (f y)) := by
      refine (hp'.map f).trans ?_
      rw [← Path.Homotopic.Quotient.eq]
      have hq' : Path.Homotopic.Quotient.mk (p.map f.continuous) =
          Path.Homotopic.Quotient.refl (f x) := hq
      rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, hq', ← Path.map_symm, Path.Homotopic.Quotient.mk_symm]
      simp
    have h2 : f.comp p'.circleCurve = (p'.map f.continuous).circleCurve :=
      ContinuousMap.ext fun z => by
        obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
        simp [Path.circleCurve_exp]
    have h3 : (Path.refl (f y)).circleCurve = ContinuousMap.const Circle (f y) :=
      ContinuousMap.ext fun z => by
        obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
        simp [Path.circleCurve_exp]
    rw [h2, ← h3]
    exact homotopic_circleCurve h1

end LowDimensionalTopology.Tower
