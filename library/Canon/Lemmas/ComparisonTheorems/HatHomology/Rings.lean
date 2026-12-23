/-
Round circles around a tube of a surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles

/-!
# Rings in a surface

A ring is a disc of radius two without its centre in a surface, for instance one half of a tube.
The two circles of radius one about `-1 / 2` and `1 / 2` run once around it.  When such a circle is
erased from a diagram, the components on its two sides are joined, so one of the basepoints at `-1`
and `1` has to go too.

## Main definitions

* `ComparisonTheorems.HatHomology.IsRing φ`: the map `φ` shows a ring.

## Main results

* `ComparisonTheorems.HatHomology.existsUnique_mem_component_erase`: erasing a closed set with a basepoint
  on each side.
* `ComparisonTheorems.HatHomology.existsUnique_mem_component_of_rings`: erasing one of the two circles of
  some of finitely many rings.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

/-- Erasing a closed set `c` joins the components of the two basepoints `p` and `q` on its two
sides.  If every component holds one basepoint, it holds one basepoint other than `p`
afterwards. -/
theorem existsUnique_mem_component_erase {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {A c V W : Set X} (hA : IsClosed A) (hc : IsClosed c) (hV : IsOpen V) (hVc : IsPreconnected V)
    (hVA : Disjoint V A) (hcV : c ⊆ V) {p q : X} (hp : p ∈ V) (hq : q ∈ V) (hqW : q ∈ W)
    (hpW : p ∈ W) (hpq : p ≠ q) (hWc : Disjoint W c)
    (hside : V \ c ⊆ connectedComponentIn (c ∪ A)ᶜ p ∪ connectedComponentIn (c ∪ A)ᶜ q)
    (h : ∀ x ∉ c ∪ A, ∃! w, w ∈ W ∧ w ∈ connectedComponentIn (c ∪ A)ᶜ x) :
    ∀ x ∉ A, ∃! w, w ∈ W \ {p} ∧ w ∈ connectedComponentIn Aᶜ x := by
  intro x hx
  set C : X → Set X := connectedComponentIn (c ∪ A)ᶜ
  have hCo : ∀ y, IsOpen (C y) := fun y => (hc.union hA).isOpen_compl.connectedComponentIn
  have hmem : ∀ y ∈ V, y ∈ W → y ∉ c ∪ A := fun y hy hyW hn =>
    hn.elim (disjoint_left.1 hWc hyW) (disjoint_left.1 hVA hy)
  by_cases hxV : (connectedComponentIn Aᶜ x ∩ V).Nonempty
  · obtain ⟨y, hyx, hyV⟩ := hxV
    have hsub : V ⊆ connectedComponentIn Aᶜ x := by
      rw [connectedComponentIn_eq hyx]
      exact hVc.subset_connectedComponentIn hyV fun z hz => disjoint_left.1 hVA hz
    have hall : connectedComponentIn Aᶜ x ⊆ C p ∪ C q ∪ V := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (v := (c ∪ A)ᶜ \ (C p ∪ C q)) (((hCo p).union (hCo q)).union hV)
        (isOpen_iff_mem_nhds.2 fun z hz => ?_)
        (disjoint_left.2 fun z hz hz' => hz'.2 ?_) (fun z hz => ?_) ⟨y, hyx, Or.inr hyV⟩
      · refine Filter.mem_of_superset ((hCo z).mem_nhds (mem_connectedComponentIn hz.1))
          fun v hv => ⟨connectedComponentIn_subset _ _ hv, fun hn => hz.2 (hn.imp ?_ ?_)⟩ <;>
        · intro hn
          rw [show C _ = C z from
            (connectedComponentIn_eq hn).trans (connectedComponentIn_eq hv).symm]
          exact mem_connectedComponentIn hz.1
      · exact hz.elim id fun hzV => hside ⟨hzV, fun hzc => hz'.1 (Or.inl hzc)⟩
      · by_cases hzc : z ∈ c
        · exact Or.inl (Or.inr (hcV hzc))
        · by_cases hzC : z ∈ C p ∪ C q
          · exact Or.inl (Or.inl hzC)
          · exact Or.inr ⟨fun hn => hn.elim hzc (connectedComponentIn_subset _ _ hz), hzC⟩
    refine ⟨q, ⟨⟨hqW, hpq.symm⟩, hsub hq⟩, fun w hw => ?_⟩
    have hw' : w ∈ C p ∪ C q := (hall hw.2).elim id fun hwV =>
      hside ⟨hwV, disjoint_left.1 hWc hw.1.1⟩
    rcases hw' with hw' | hw'
    · exact absurd ((h p (hmem p hp hpW)).unique ⟨hw.1.1, hw'⟩
        ⟨hpW, mem_connectedComponentIn (hmem p hp hpW)⟩) hw.1.2
    · exact (h q (hmem q hq hqW)).unique ⟨hw.1.1, hw'⟩
        ⟨hqW, mem_connectedComponentIn (hmem q hq hqW)⟩
  · have hxc : ∀ y ∈ connectedComponentIn Aᶜ x, y ∉ V := fun y hy hyV => hxV ⟨y, hy, hyV⟩
    have he : connectedComponentIn Aᶜ x = C x := by
      refine subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) fun y hy hn => ?_)
        (connectedComponentIn_mono x (compl_subset_compl.2 subset_union_right))
      exact hn.elim (fun hn => hxc y hy (hcV hn)) (connectedComponentIn_subset _ _ hy)
    obtain ⟨w, hw, hu⟩ := h x fun hn => hn.elim
      (fun hn => hxc x (mem_connectedComponentIn hx) (hcV hn)) hx
    rw [he]
    exact ⟨w, ⟨⟨hw.1, fun e => hxc w (he ▸ hw.2) (mem_singleton_iff.1 e ▸ hp)⟩, hw.2⟩,
      fun v hv => hu v ⟨hv.1.1, hv.2⟩⟩

/-- The inner side of a unit circle about a point at distance `1 / 2` from the origin, without the
origin. -/
theorem isPreconnected_ball_diff_singleton {c : ℂ} (hc : ‖c‖ = 1 / 2) :
    IsPreconnected (ball c 1 \ {0}) := by
  refine isPreconnected_diff_of_neighbourhood (convex_ball c 1).isPreconnected isClosed_singleton
    isOpen_ball (singleton_subset_iff.2 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
    (ball_subset_ball' (by rw [dist_zero_left, hc]; norm_num)) ?_
  simpa using isPreconnected_ball_diff_closedBall (0 : ℂ) (r := 0) (R := 1 / 2) le_rfl

/-- The outer side of a unit circle about a point at distance `1 / 2` from the origin, in a
connected set that contains the open disc of radius two. -/
theorem isPreconnected_diff_closedBall {c : ℂ} (hc : ‖c‖ = 1 / 2) {U : Set ℂ}
    (hU : IsPreconnected U) (h : ball 0 2 ⊆ U) : IsPreconnected (U \ closedBall c 1) :=
  isPreconnected_diff_of_neighbourhood hU isClosed_closedBall isOpen_ball
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2))
    ((ball_subset_ball' (by rw [dist_zero_right, hc]; norm_num)).trans h)
    (isPreconnected_ball_diff_closedBall c zero_le_one)

/-- The closed disc of radius two is connected without its centre. -/
theorem isPreconnected_closedBall_diff_singleton :
    IsPreconnected (closedBall (0 : ℂ) 2 \ {0}) := by
  refine isPreconnected_diff_of_neighbourhood (convex_closedBall (0 : ℂ) 2).isPreconnected
    isClosed_singleton isOpen_ball (singleton_subset_iff.2 (mem_ball_self one_pos))
    (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)) ?_
  simpa using isPreconnected_ball_diff_closedBall (0 : ℂ) (r := 0) (R := 1) le_rfl

/-- The two circles of a ring lie in it. -/
theorem sphere_subset_ring {c : ℂ} (hc : ‖c‖ = 1 / 2) : sphere c 1 ⊆ ball (0 : ℂ) 2 \ {0} := by
  intro z hz
  have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
  rw [mem_sphere_iff_norm] at hz
  refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
  rintro rfl
  rw [zero_sub, norm_neg, hc] at hz
  norm_num at hz

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The map `φ` shows a disc of radius at least two without its centre in the surface. -/
def IsRing {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (φ : ℂ → S) : Prop :=
  ∃ O, closedBall (0 : ℂ) 2 ⊆ O ∧ IsDisc φ (O \ {0})

/-- Erasing one of the two round circles of a ring. -/
theorem IsRing.existsUnique_mem_component [T2Space S] {φ : ℂ → S} (hφ : IsRing φ) {A W : Set S}
    (hA : IsClosed A) (hφA : Disjoint (φ '' (closedBall 0 2 \ {0})) A) (h1 : φ 1 ∈ W)
    (h1' : φ (-1) ∈ W) {c : ℂ} (hc : c = 1 / 2 ∨ c = -(1 / 2))
    (hWc : Disjoint W (range (discCircle φ c)))
    (h : ∀ x ∉ range (discCircle φ c) ∪ A,
      ∃! w, w ∈ W ∧ w ∈ connectedComponentIn (range (discCircle φ c) ∪ A)ᶜ x) :
    ∀ x ∉ A, ∃! w, w ∈ W \ {φ 1} ∧ w ∈ connectedComponentIn Aᶜ x := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨O, hO, hφ⟩ := hφ
  have hsub : ball (0 : ℂ) 2 \ {0} ⊆ O \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_closedBall.trans hO)
  have hn : ‖c‖ = 1 / 2 := by rcases hc with rfl | rfl <;> simp
  have hin := isPreconnected_ball_diff_singleton hn
  have hout := isPreconnected_diff_closedBall hn (convex_ball (0 : ℂ) 2).isPreconnected subset_rfl
  have hsph := sphere_subset_ring hn
  have hin' : ball c 1 \ {0} ⊆ ball (0 : ℂ) 2 \ {0} := sdiff_subset_sdiff_left
    (ball_subset_ball' (by rw [dist_zero_right, hn]; norm_num))
  have hout' : ball (0 : ℂ) 2 \ closedBall c 1 ⊆ ball (0 : ℂ) 2 \ {0} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.2 (by simp [hn]; norm_num))
  have hmem : ∀ z ∈ ball (0 : ℂ) 2 \ {0}, φ z ∉ A := fun z hz => disjoint_left.1 hφA
    (mem_image_of_mem φ ⟨ball_subset_closedBall hz.1, hz.2⟩)
  have hside : ∀ T ⊆ ball (0 : ℂ) 2 \ {0}, IsPreconnected T → Disjoint T (sphere c 1) → ∀ z ∈ T,
      φ '' T ⊆ connectedComponentIn (range (discCircle φ c) ∪ A)ᶜ (φ z) := by
    intro T hT hTc hTs z hz
    refine (hTc.image φ (hφ.contMDiffOn.continuousOn.mono
      (hT.trans hsub))).subset_connectedComponentIn (mem_image_of_mem φ hz) ?_
    rintro _ ⟨v, hv, rfl⟩ (hn | hn)
    · rw [range_discCircle] at hn
      obtain ⟨u, hu, he⟩ := hn
      exact disjoint_left.1 hTs hv (hφ.injOn (hsub (hsph hu)) (hsub (hT hv)) he ▸ hu)
    · exact hmem v (hT hv) hn
  have h1m : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ε ∈ ball (0 : ℂ) 2 \ {0} := by
    rintro _ (rfl | rfl) <;> simp
  have hcont : ContinuousOn φ (ball 0 2 \ {0}) := hφ.contMDiffOn.continuousOn.mono hsub
  refine existsUnique_mem_component_erase hA (range_discCircle φ c ▸
      ((isCompact_sphere c 1).image_of_continuousOn (hcont.mono hsph)).isClosed)
    (hφ.isOpen_image (isOpen_ball.sdiff isClosed_singleton) hsub) (IsPreconnected.image ?_ φ hcont)
    (disjoint_left.2 ?_) (range_discCircle φ c ▸ image_mono hsph)
    (mem_image_of_mem φ (h1m 1 (Or.inl rfl))) (mem_image_of_mem φ (h1m (-1) (Or.inr rfl))) h1' h1
    (fun he => ?_) hWc ?_ h
  · simpa using isPreconnected_ball_diff_closedBall (0 : ℂ) (r := 0) (R := 2) le_rfl
  · rintro _ ⟨z, hz, rfl⟩
    exact hmem z hz
  · have := hφ.injOn (hsub (h1m 1 (Or.inl rfl))) (hsub (h1m (-1) (Or.inr rfl))) he
    norm_num at this
  · rintro _ ⟨⟨z, hz, rfl⟩, hzc⟩
    rw [range_discCircle] at hzc
    have hzs : z ∉ sphere c 1 := fun hn => hzc (mem_image_of_mem φ hn)
    have hds : Disjoint (ball c 1 \ {0}) (sphere c 1) :=
      sphere_disjoint_ball.symm.mono_left sdiff_subset
    have hds' : Disjoint (ball (0 : ℂ) 2 \ closedBall c 1) (sphere c 1) :=
      disjoint_left.2 fun v hv hv' => hv.2 (sphere_subset_closedBall hv')
    by_cases hzb : z ∈ ball c 1
    · have hz' : φ z ∈ φ '' (ball c 1 \ {0}) := mem_image_of_mem φ ⟨hzb, hz.2⟩
      rcases hc with rfl | rfl
      · exact Or.inl (hside _ hin' hin hds 1 (by norm_num [Complex.dist_eq]) hz')
      · exact Or.inr (hside _ hin' hin hds (-1) (by norm_num [Complex.dist_eq]) hz')
    · have hz' : φ z ∈ φ '' (ball 0 2 \ closedBall c 1) := mem_image_of_mem φ
        ⟨hz.1, fun hn => hzs (le_antisymm hn (not_lt.1 hzb))⟩
      rcases hc with rfl | rfl
      · exact Or.inr (hside _ hout' hout hds' (-1) (by norm_num [Complex.dist_eq]) hz')
      · exact Or.inl (hside _ hout' hout hds' 1 (by norm_num [Complex.dist_eq]) hz')

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The points of a ring are distinct. -/
theorem IsRing.injOn {φ : ℂ → S} (hφ : IsRing φ) : InjOn φ (closedBall 0 2 \ {0}) :=
  let ⟨_, hO, hφ⟩ := hφ
  hφ.injOn.mono (sdiff_subset_sdiff_left hO)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The circles of a ring are closed. -/
theorem IsRing.isClosed_range_discCircle [T2Space S] {φ : ℂ → S} (hφ : IsRing φ) {c : ℂ}
    (hc : ‖c‖ = 1 / 2) : IsClosed (range (discCircle φ c)) := by
  obtain ⟨O, hO, hφ⟩ := hφ
  rw [range_discCircle]
  exact ((isCompact_sphere c 1).image_of_continuousOn (hφ.contMDiffOn.continuousOn.mono
    ((sphere_subset_ring hc).trans
      (sdiff_subset_sdiff_left (ball_subset_closedBall.trans hO))))).isClosed

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The basepoints of a ring are off its circles. -/
theorem IsRing.notMem_range_discCircle {φ : ℂ → S} (hφ : IsRing φ) {c : ℂ}
    (hc : c = 1 / 2 ∨ c = -(1 / 2)) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    φ ε ∉ range (discCircle φ c) := by
  intro h
  rw [range_discCircle] at h
  obtain ⟨z, hz, he⟩ := h
  have hz' := sphere_subset_ring (by rcases hc with rfl | rfl <;> simp) hz
  obtain rfl := hφ.injOn ⟨ball_subset_closedBall hz'.1, hz'.2⟩
    (by rcases hε with rfl | rfl <;> simp) he
  rw [mem_sphere_iff_norm] at hz
  rcases hε with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num at hz

/-- The circles of a ring lie in it. -/
theorem range_discCircle_subset {S : Type*} (φ : ℂ → S) {c : ℂ} (hc : ‖c‖ = 1 / 2) :
    range (discCircle φ c) ⊆ φ '' (closedBall 0 2 \ {0}) := by
  rw [range_discCircle]
  exact image_mono ((sphere_subset_ring hc).trans (sdiff_subset_sdiff_left ball_subset_closedBall))

/-- Erasing one of the two circles of some of the rings. -/
theorem existsUnique_mem_component_of_rings [T2Space S] {m : ℕ} {φ : Fin m → ℂ → S}
    (hφ : ∀ t, IsRing (φ t)) (hd : Pairwise fun t t' =>
      Disjoint (φ t '' (closedBall 0 2 \ {0})) (φ t' '' (closedBall 0 2 \ {0})))
    {A W : Set S} (hA : IsClosed A) (hφA : ∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) A)
    (hW : ∀ t, φ t (-1) ∈ W) (hWφ : ∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) (W \ {φ t (-1)}))
    {c : ℂ} (hc : c = 1 / 2 ∨ c = -(1 / 2))
    (h : ∀ x ∉ A ∪ ⋃ t, range (discCircle (φ t) c), ∃! w, w ∈ W ∪ range (fun t => φ t 1) ∧
      w ∈ connectedComponentIn (A ∪ ⋃ t, range (discCircle (φ t) c))ᶜ x)
    (J : Finset (Fin m)) :
    ∀ x ∉ A ∪ ⋃ t ∈ J, range (discCircle (φ t) c), ∃! w, w ∈ W ∪ (fun t => φ t 1) '' J ∧
      w ∈ connectedComponentIn (A ∪ ⋃ t ∈ J, range (discCircle (φ t) c))ᶜ x := by
  classical
  rw [← sdiff_sdiff_eq_self (Finset.subset_univ J)]
  induction Finset.univ \ J using Finset.induction_on with
  | empty => simpa using h
  | @insert t I ht ih =>
    set J := Finset.univ \ insert t I with hJ
    have hJt : Finset.univ \ I = insert t J := by
      ext s
      by_cases hs : s = t <;> simp [hJ, hs, ht]
    rw [hJt] at ih
    have htJ : t ∉ J := by simp [hJ]
    have hn : ‖c‖ = 1 / 2 := by rcases hc with rfl | rfl <;> simp
    have hring := fun s => range_discCircle_subset (φ s) hn
    have h1 : ∀ s, φ s 1 ∈ φ s '' (closedBall 0 2 \ {0}) := fun s =>
      mem_image_of_mem _ (by simp)
    have hJset : range (discCircle (φ t) c) ∪ (A ∪ ⋃ s ∈ J, range (discCircle (φ s) c)) =
        A ∪ ⋃ s ∈ insert t J, range (discCircle (φ s) c) := by
      rw [Finset.set_biUnion_insert, union_left_comm]
    have hne : ∀ s, s ≠ t → φ s 1 ≠ φ t 1 := fun s hs he =>
      disjoint_left.1 (hd hs) (h1 s) (he ▸ h1 t)
    have h1W : φ t 1 ∉ W := fun hn => disjoint_left.1 (hWφ t) (h1 t) ⟨hn, fun he => by
      have := (hφ t).injOn (by simp) (by simp) (mem_singleton_iff.1 he)
      norm_num at this⟩
    have hWJ : (W ∪ (fun s => φ s 1) '' ↑(insert t J)) \ {φ t 1} = W ∪ (fun s => φ s 1) '' J := by
      rw [Finset.coe_insert, image_insert_eq, union_insert, insert_sdiff_of_mem _ (mem_singleton _),
        sdiff_singleton_eq_self]
      rintro (hn | ⟨s, hs, he⟩)
      · exact h1W hn
      · exact hne s (fun e => htJ (e ▸ hs)) he
    have := (hφ t).existsUnique_mem_component (A := A ∪ ⋃ s ∈ J, range (discCircle (φ s) c))
      (W := W ∪ (fun s => φ s 1) '' ↑(insert t J)) ?_ ?_ (Or.inr ⟨t, by simp, rfl⟩) (Or.inl (hW t))
      hc ?_ (hJset ▸ ih)
    · rwa [hWJ] at this
    · exact hA.union (isClosed_biUnion_finset fun s _ => (hφ s).isClosed_range_discCircle hn)
    · refine disjoint_union_right.2 ⟨hφA t, disjoint_iUnion₂_right.2 fun s hs => ?_⟩
      exact (hd fun e : t = s => htJ (e ▸ hs)).mono_right (hring s)
    · refine disjoint_left.2 ?_
      rintro w (hw | ⟨s, -, rfl⟩) hwt
      · by_cases he : w = φ t (-1)
        · exact (hφ t).notMem_range_discCircle hc (Or.inr rfl) (he ▸ hwt)
        · exact disjoint_left.1 (hWφ t) (hring t hwt) ⟨hw, he⟩
      · by_cases he : s = t
        · exact (hφ t).notMem_range_discCircle hc (Or.inl rfl) (he ▸ hwt)
        · exact disjoint_left.1 (hd he) (h1 s) (hring t hwt)

end ComparisonTheorems.HatHomology
