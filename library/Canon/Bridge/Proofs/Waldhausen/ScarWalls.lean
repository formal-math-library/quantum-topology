import Canon.Bridge.Proofs.Waldhausen.CapPatch
import Canon.Bridge.Proofs.Waldhausen.SphereComponents

/-!
# The walls of the slabs of a disc system

The surface meets each slab in a wall, the product of the rim with the heights; off the rim it
falls into two halves, whose ends are the rims of the two caps.  A rim null in the surface bounds
a disc there that holds one half.  Across null rims caps of essential rims cannot all be kept
apart: where two families of essential rims are given, some component of the surgered surface
holds caps of both.

* `WaldhausenSphere.DiscSystem.wall`, `WaldhausenSphere.DiscSystem.half`.
* `WaldhausenSphere.exists_mixed_component`: the component with caps of both families.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- A connected part of a surface off the rim of a disc lies in the disc when it meets it. -/
theorem subset_diff_of_meets {S E C P : Set N} (hE : IsClosed E)
    (hopen : ∃ O, IsOpen O ∧ O ∩ S = E \ C) (hP : IsPreconnected P) (hPS : P ⊆ S)
    (hPC : Disjoint P C) (hne : (P ∩ E).Nonempty) : P ⊆ E \ C := by
  obtain ⟨O, hO, hOS⟩ := hopen
  obtain ⟨y, hyP, hyE⟩ := hne
  intro x hx
  refine ⟨by_contra fun hn => ?_, disjoint_left.1 hPC hx⟩
  obtain ⟨u, hu, hu1, hu2⟩ := hP O Eᶜ hO hE.isOpen_compl
    (fun u hu => by
      by_cases huE : u ∈ E
      · exact Or.inl (hOS.ge ⟨huE, disjoint_left.1 hPC hu⟩).1
      · exact Or.inr huE)
    ⟨y, hyP, (hOS.ge ⟨hyE, disjoint_left.1 hPC hyP⟩).1⟩ ⟨x, hx, hn⟩
  exact hu2 (hOS.le ⟨hu1, hPS hu⟩).1

/-- When a connected set is glued from the closure of an open part and finitely many walls, each
null wall has a disc that swallows one of its halves, and two families of essential walls are
given, some component of the capped set holds caps of both families. -/
theorem exists_mixed_component {J : Type*} [Finite J] {S T Z : Set N}
    (hSc : IsPreconnected S) (hTc : IsClosed T)
    (hTo : ∀ x ∈ T, ∃ O, IsOpen O ∧ O ∩ T = connectedComponentIn T x) (ess : J → Prop)
    (kind : J → Bool) {r W : J → Set N} {H C : J → Bool → Set N}
    (hZT : closure Z ⊆ T) (hcov : S ⊆ closure Z ∪ ⋃ j, W j) (hW : ∀ j, IsClosed (W j))
    (hWS : ∀ j, W j ⊆ S) (hWd : Pairwise (Disjoint on W)) (hrW : ∀ j, r j ⊆ W j)
    (hrne : ∀ j, (r j).Nonempty) (hrpre : ∀ j, IsPreconnected (r j))
    (hCT : ∀ j b, C j b ⊆ T) (hCpre : ∀ j b, IsPreconnected (C j b))
    (hCne : ∀ j b, (C j b).Nonempty)
    (hend : ∀ j, ∀ x ∈ W j ∩ closure Z, ∃ b, x ∈ C j b ∧ x ∈ H j b)
    (hnull : ∀ j, ¬ ess j → ∃ (E : Set N) (b : Bool), IsClosed E ∧ r j ⊆ E ∧ E ⊆ S ∧
      (∃ O, IsOpen O ∧ O ∩ S = E \ r j) ∧ H j b ⊆ E \ r j ∧ ∀ k, ess k → Disjoint (r k) E)
    {k₁ k₂ : J} (h₁ : ess k₁) (h₁' : kind k₁ = true) (h₂ : ess k₂) (h₂' : kind k₂ = false) :
    ∃ x ∈ T, ∃ (j₁ j₂ : J) (b₁ b₂ : Bool), ess j₁ ∧ kind j₁ = true ∧ ess j₂ ∧ kind j₂ = false ∧
      C j₁ b₁ ⊆ connectedComponentIn T x ∧ C j₂ b₂ ⊆ connectedComponentIn T x := by
  classical
  by_contra hno
  have hcomp : ∀ j b, ∀ x ∈ C j b, C j b ⊆ connectedComponentIn T x := fun j b x hx =>
    (hCpre j b).subset_connectedComponentIn hx (hCT j b)
  let ι := {q : J × Bool // ess q.1 ∧ kind q.1 = true}
  let p : ι → N := fun q => (hCne q.1.1 q.1.2).choose
  have hp : ∀ q : ι, p q ∈ C q.1.1 q.1.2 := fun q => (hCne q.1.1 q.1.2).choose_spec
  choose O hO hOT using fun q : ι => hTo (p q) (hCT _ _ (hp q))
  -- the components with caps of the first family, and the others
  set A : Set N := ⋃ q, connectedComponentIn T (p q)
  have hA : IsClosed A := isClosed_iUnion_of_finite fun q => closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn (hCT _ _ (hp q))))
      (closure_minimal (connectedComponentIn_subset _ _) hTc))
  set B : Set N := T \ ⋃ q, O q
  have hB : IsClosed B := hTc.sdiff (isOpen_iUnion hO)
  have hAB : ∀ x ∈ T, x ∈ A ∨ x ∈ B := fun x hx => by
    by_cases h : x ∈ ⋃ q, O q
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨q, (hOT q).le ⟨hq, hx⟩⟩)
    · exact Or.inr ⟨hx, h⟩
  have hABd : Disjoint A B := disjoint_left.2 fun x hxA hxB => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 hxA
    exact hxB.2 (mem_iUnion.2 ⟨q, ((hOT q).ge hq).1⟩)
  have hAsame : ∀ x ∈ A, ∀ y ∈ connectedComponentIn T x, y ∈ A := fun x hx y hy => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨q, connectedComponentIn_eq hq ▸ hy⟩
  -- the surface off the insides of the null discs
  let κ := {j : J // ¬ ess j}
  choose E s hEc hrE hES hEo hHE hEd using fun i : κ => hnull i.1 i.2
  set X : Set N := S \ ⋃ i, (E i \ r i.1)
  have hrX : ∀ j, ess j → r j ⊆ X := fun j hj x hx => ⟨hWS j (hrW j hx), fun hn => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hn
    exact disjoint_left.1 (hEd i j hj) hx hi.1⟩
  obtain ⟨a, ha⟩ := hrne k₁
  have hX : IsPreconnected X := isPreconnected_diff_insides hSc (fun i => hrpre i.1) hEc hrE hES
    hEo (fun i i' hii => (hWd fun e => hii (Subtype.ext e)).mono (hrW _) (hrW _))
    (hWS k₁ (hrW k₁ ha)) fun i => disjoint_left.1 (hEd i k₁ h₁) ha
  -- the value of a wall
  let v : J → Prop := fun j => if hj : ess j then kind j = true else
    ∃ y ∈ C j (!(s ⟨j, hj⟩)), y ∈ A
  have hkey : ∀ j, ∀ x ∈ X ∩ (W j ∩ closure Z), (x ∈ A ↔ v j) := fun j x ⟨hxX, hx⟩ => by
    obtain ⟨b, hxC, hxH⟩ := hend j x hx
    by_cases hj : ess j
    · simp only [v, dif_pos hj]
      refine ⟨fun hxA => by_contra fun hk => hno ?_, fun hk => ?_⟩
      · obtain ⟨q, hq⟩ := mem_iUnion.1 hxA
        refine ⟨p q, hCT _ _ (hp q), q.1.1, j, q.1.2, b, q.2.1, q.2.2, hj,
          Bool.eq_false_iff.2 hk, hcomp _ _ _ (hp q), ?_⟩
        rw [connectedComponentIn_eq hq]
        exact hcomp _ _ _ hxC
      · refine mem_iUnion.2 ⟨⟨(j, b), hj, hk⟩, ?_⟩
        exact hcomp _ _ _ (hp ⟨(j, b), hj, hk⟩) hxC
    · simp only [v, dif_neg hj]
      have hb : b = !(s ⟨j, hj⟩) := by
        rw [eq_comm, Bool.not_eq_iff]
        rintro rfl
        exact hxX.2 (mem_iUnion.2 ⟨⟨j, hj⟩, hHE ⟨j, hj⟩ hxH⟩)
      subst hb
      exact ⟨fun hxA => ⟨x, hxC, hxA⟩,
        fun ⟨y, hy, hyA⟩ => hAsame y hyA x (hcomp _ _ _ hy hxC)⟩
  have hWj : ∀ j k x, x ∈ W j → x ∈ W k → j = k := fun j k x hj hk =>
    by_contra fun hne => disjoint_left.1 (hWd hne) hj hk
  obtain ⟨x, hxX, hx1, hx2⟩ := isPreconnected_closed_iff.1 hX
    ((A ∩ closure Z) ∪ ⋃ j ∈ {j | v j}, W j) ((B ∩ closure Z) ∪ ⋃ j ∈ {j | ¬ v j}, W j)
    ((hA.inter isClosed_closure).union (toFinite _ |>.isClosed_biUnion fun j _ => hW j))
    ((hB.inter isClosed_closure).union (toFinite _ |>.isClosed_biUnion fun j _ => hW j))
    (fun x hx => (hcov hx.1).elim
      (fun h => (hAB x (hZT h)).imp (fun h' => Or.inl ⟨h', h⟩) fun h' => Or.inl ⟨h', h⟩)
      fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        by_cases hv : v j
        · exact Or.inl (Or.inr (mem_biUnion (show j ∈ {j | v j} from hv) hj))
        · exact Or.inr (Or.inr (mem_biUnion (show j ∈ {j | ¬ v j} from hv) hj)))
    ⟨a, hrX k₁ h₁ ha, Or.inr (mem_biUnion (show k₁ ∈ {j | v j} from
      (dif_pos h₁).mpr h₁') (hrW k₁ ha))⟩
    (by
      obtain ⟨b, hb⟩ := hrne k₂
      refine ⟨b, hrX k₂ h₂ hb, Or.inr (mem_biUnion (show k₂ ∈ {j | ¬ v j} from ?_) (hrW k₂ hb))⟩
      simp [v, h₂, h₂'])
  rcases hx1 with ⟨hxA, hxZ⟩ | hx1 <;> rcases hx2 with ⟨hxB, hxZ'⟩ | hx2
  · exact disjoint_left.1 hABd hxA hxB
  · obtain ⟨j, hv, hj⟩ := mem_iUnion₂.1 hx2
    exact hv ((hkey j x ⟨hxX, hj, hxZ⟩).1 hxA)
  · obtain ⟨j, hv, hj⟩ := mem_iUnion₂.1 hx1
    exact disjoint_left.1 hABd ((hkey j x ⟨hxX, hj, hxZ'⟩).2 hv) hxB
  · obtain ⟨j, hv, hj⟩ := mem_iUnion₂.1 hx1
    obtain ⟨k, hv', hk⟩ := mem_iUnion₂.1 hx2
    exact hv' (hWj j k x hj hk ▸ hv)

namespace DiscSystem

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} (D : DiscSystem h)

/-- The part of the surface in a slab. -/
def wall (i : Fin D.card) : Set N :=
  D.chart i '' (sphere 0 1 ×ˢ Icc (-D.height i) (D.height i))

/-- The part of a wall above, or below, the rim. -/
def half (i : Fin D.card) (b : Bool) : Set N :=
  D.chart i '' (sheet b '' (sphere 0 1 ×ˢ Ioc 0 (D.height i)))

/-- The cylinder over the rim lies in the slab. -/
theorem cylinder_subset_slab (i : Fin D.card) :
    sphere (0 : ℂ) 1 ×ˢ Icc (-D.height i) (D.height i) ⊆ slab (D.height i) :=
  Set.prod_mono (sphere_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [D.height_pos i]))) subset_rfl

/-- A wall is where the surface meets the slab. -/
theorem wall_eq (i : Fin D.card) :
    D.wall i = {x | h x = 0} ∩ D.chart i '' slab (D.height i) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨((D.isMeridianChart i).eq_zero_iff p (D.slab_subset i (D.cylinder_subset_slab i hp))).2
      (mem_sphere_zero_iff_norm.1 hp.1), mem_image_of_mem _ (D.cylinder_subset_slab i hp)⟩
  · rintro ⟨hx, p, hp, rfl⟩
    exact mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2
      (((D.isMeridianChart i).eq_zero_iff p (D.slab_subset i hp)).1 hx), hp.2⟩

/-- A wall lies in the surface. -/
theorem wall_subset_zeros (i : Fin D.card) : D.wall i ⊆ {x | h x = 0} :=
  (D.wall_eq i).le.trans inter_subset_left

/-- A wall is connected. -/
theorem isPreconnected_wall (i : Fin D.card) : IsPreconnected (D.wall i) :=
  ((isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1).prod
    isPreconnected_Icc).image _
    ((D.chart i).continuousOn.mono fun _ hp => D.slab_subset i (D.cylinder_subset_slab i hp))

/-- A wall is closed. -/
theorem isClosed_wall [T2Space N] (i : Fin D.card) : IsClosed (D.wall i) :=
  (((isCompact_sphere 0 1).prod isCompact_Icc).image_of_continuousOn
    ((D.chart i).continuousOn.mono fun _ hp =>
      D.slab_subset i (D.cylinder_subset_slab i hp))).isClosed

/-- The rim lies in its wall. -/
theorem rim_subset_wall (i : Fin D.card) : D.rim i ⊆ D.wall i := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_image_of_mem _ ⟨hz, by linarith [D.height_pos i], (D.height_pos i).le⟩

/-- A rim is connected. -/
theorem isPreconnected_rim (i : Fin D.card) : IsPreconnected (D.rim i) :=
  (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1).image _
    ((D.chart i).continuousOn.comp (by fun_prop) fun _ hz =>
      D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)

/-- Either sheet of a point over the rim lies in the cylinder. -/
theorem sheet_mem_cylinder {i : Fin D.card} {b : Bool} {p : ℂ × ℝ}
    (hp : p ∈ sphere (0 : ℂ) 1 ×ˢ Ioc 0 (D.height i)) :
    sheet b p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-D.height i) (D.height i) := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  refine ⟨hp1, abs_le.1 ?_⟩
  cases b <;> simp [sheet, abs_of_pos hp2, hp3]

/-- A half lies in its wall. -/
theorem half_subset_wall (i : Fin D.card) (b : Bool) : D.half i b ⊆ D.wall i :=
  image_mono (image_subset_iff.2 fun _ hp => D.sheet_mem_cylinder hp)

/-- A half of a wall is connected. -/
theorem isPreconnected_half (i : Fin D.card) (b : Bool) : IsPreconnected (D.half i b) := by
  refine (((isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1).prod
    isPreconnected_Ioc).image _ (contDiff_sheet b).continuous.continuousOn).image _
    ((D.chart i).continuousOn.mono ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact D.slab_subset i (D.cylinder_subset_slab i (D.sheet_mem_cylinder hp))

/-- A half misses the rim. -/
theorem disjoint_half_rim (i : Fin D.card) (b : Bool) : Disjoint (D.half i b) (D.rim i) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨z, hz, he⟩
  have h := congrArg Prod.snd ((D.chart i).injOn
    (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)
    (D.slab_subset i (D.cylinder_subset_slab i (D.sheet_mem_cylinder hp))) he)
  cases b <;> simp [sheet] at h <;> linarith [hp.2.1]

/-- A point of a wall off the rim lies in one of the halves. -/
theorem exists_half_of_wall {i : Fin D.card} {x : N} (hx : x ∈ D.wall i) (hn : x ∉ D.rim i) :
    ∃ b, x ∈ D.half i b := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hne : p.2 ≠ 0 := fun h0 => hn ⟨p.1, hp.1, congrArg _ (Prod.ext rfl h0.symm)⟩
  refine ⟨decide (0 < p.2), mem_image_of_mem _
    ⟨(p.1, |p.2|), ⟨hp.1, abs_pos.2 hne, abs_le.2 hp.2⟩, ?_⟩⟩
  rcases hne.lt_or_gt with h0 | h0
  · simp [sheet, h0.not_gt, abs_of_neg h0]
  · simp [sheet, h0, abs_of_pos h0]

/-- The walls are neighbourhoods of the rims in the surface. -/
theorem exists_isOpen_inter_subset_wall (i : Fin D.card) :
    ∃ U, IsOpen U ∧ D.rim i ⊆ U ∧ U ∩ {x | h x = 0} ⊆ D.wall i := by
  set V : Set (ℂ × ℝ) :=
    (D.chart i).source ∩ (ball 0 (1 + D.height i) ×ˢ Ioo (-D.height i) (D.height i))
  refine ⟨D.chart i '' V, (D.chart i).isOpen_image_of_subset_source
    ((D.chart i).open_source.inter (isOpen_ball.prod isOpen_Ioo)) inter_subset_left, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ ⟨D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le,
      mem_ball_zero_iff.2 (by linarith [mem_sphere_zero_iff_norm.1 hz, D.height_pos i]),
      by linarith [D.height_pos i], D.height_pos i⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
    exact mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2
      (((D.isMeridianChart i).eq_zero_iff p hp.1).1 hx), Ioo_subset_Icc_self hp.2.2⟩

/-- Where a wall meets the closure of the surface off the slabs it ends in the rim of a cap. -/
theorem exists_cap_of_wall {i : Fin D.card} {Z : Set N} (hZ : Disjoint Z D.slabs) {x : N}
    (hx : x ∈ D.wall i) (hcl : x ∈ closure Z) : ∃ b, x ∈ D.cap i b ∧ x ∈ D.half i b := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hτ := D.height_pos i
  have hsrc := D.slab_subset i (D.cylinder_subset_slab i hp)
  have habs : |p.2| = D.height i := by
    refine (abs_le.2 hp.2).antisymm (not_lt.1 fun hlt => ?_)
    set V : Set (ℂ × ℝ) := (D.chart i).source ∩
      (ball 0 (1 + D.height i) ×ˢ Ioo (-D.height i) (D.height i))
    have hxV : D.chart i p ∈ D.chart i '' V := mem_image_of_mem _ ⟨hsrc,
      mem_ball_zero_iff.2 (by linarith [mem_sphere_zero_iff_norm.1 hp.1]), abs_lt.1 hlt⟩
    obtain ⟨y, ⟨q, hq, rfl⟩, hy⟩ := mem_closure_iff.1 hcl _
      ((D.chart i).isOpen_image_of_subset_source
        ((D.chart i).open_source.inter (isOpen_ball.prod isOpen_Ioo)) inter_subset_left) hxV
    exact disjoint_left.1 hZ hy
      (D.mem_slabs ⟨ball_subset_closedBall hq.2.1, Ioo_subset_Icc_self hq.2.2⟩)
  obtain ⟨b, hb⟩ := D.exists_half_of_wall (mem_image_of_mem _ hp) fun ⟨z, hz, he⟩ => by
    have h0 := congrArg Prod.snd ((D.chart i).injOn
      (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le) hsrc he)
    simp only at h0
    rw [← h0, abs_zero] at habs
    linarith
  obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := id hb
  obtain rfl := (D.chart i).injOn
    (D.slab_subset i (D.cylinder_subset_slab i (D.sheet_mem_cylinder hq))) hsrc he
  refine ⟨b, mem_image_of_mem _ ⟨D.cylinder_subset_slab i hp, ?_, ?_⟩, hb⟩
  · rw [handleModel_of_le hτ habs.ge, mem_sphere_zero_iff_norm.1 hp.1]
    norm_num
  · rw [sheet_sheet]
    exact hq.2.1

/-- A cap lies in the slab of its disc. -/
theorem cap_subset_slab (i : Fin D.card) (b : Bool) :
    D.cap i b ⊆ D.chart i '' slab (D.height i) :=
  image_mono inter_subset_left

/-- The caps lie in the slabs. -/
theorem cap_subset_slabs (i : Fin D.card) (b : Bool) : D.cap i b ⊆ D.slabs :=
  (D.cap_subset_slab i b).trans (subset_iUnion (fun i => D.chart i '' slab (D.height i)) i)

/-- A cap is connected. -/
theorem isPreconnected_cap [T2Space N] (i : Fin D.card) (b : Bool) :
    IsPreconnected (D.cap i b) := by
  obtain ⟨c, hc, -, -, -, -, hcap, -⟩ := D.exists_capPatches isOpen_univ (subset_univ _)
  rw [← hcap (i, b)]
  exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _
    ((hc _).continuousOn.mono (closedBall_subset_ball one_lt_two))

/-- A cap is not empty. -/
theorem cap_nonempty (i : Fin D.card) (b : Bool) : (D.cap i b).Nonempty := by
  have hτ := D.height_pos i
  have hp : ((1 : ℂ), D.height i) ∈ sphere (0 : ℂ) 1 ×ˢ Ioc 0 (D.height i) :=
    ⟨by simp, hτ, le_rfl⟩
  refine ⟨_, mem_image_of_mem _ ⟨D.cylinder_subset_slab i (D.sheet_mem_cylinder (b := b) hp),
    ?_, ?_⟩⟩
  · rw [handleModel_sheet, handleModel_of_le hτ (le_abs_self _)]
    simp
  · rw [sheet_sheet]
    exact hτ

/-- The caps lie in the side where the function is not negative. -/
theorem cap_subset_nonneg (i : Fin D.card) (b : Bool) : D.cap i b ⊆ {x | 0 ≤ h x} := by
  rintro _ ⟨p, ⟨hp, hm, -⟩, rfl⟩
  exact ((D.isMeridianChart i).nonneg_iff (D.slab_subset i hp)).2
    (by nlinarith [hm ▸ handleModel_le (D.height i) p, norm_nonneg p.1])

variable [T2Space N]

/-- A rim null in the surface bounds an embedded disc there which holds a half of its wall. -/
theorem exists_rim_disc [IsManifold (𝓡 3) ∞ N] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {i : Fin D.card} {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hFS : MapsTo F (closedBall 0 1) {x | h x = 0})
    (hF1 : ∀ z ∈ sphere (0 : ℂ) 1, F z = D.chart i (z, 0)) :
    ∃ (G : ℂ → N) (b : Bool), IsDiscMap G ∧ G '' closedBall 0 1 ⊆ {x | h x = 0} ∧
      D.rim i ⊆ G '' closedBall 0 1 ∧
      (∃ O, IsOpen O ∧ O ∩ {x | h x = 0} = G '' closedBall 0 1 \ D.rim i) ∧
      D.half i b ⊆ G '' closedBall 0 1 \ D.rim i := by
  obtain ⟨G, hG, hGS, hGF, O, hO, hOG⟩ := exists_isDiscMap_level
    (hasPlaneCharts_regularLevel hh hreg) hF hFS fun z hz w hw e => by
      rw [hF1 z hz, hF1 w hw] at e
      exact congrArg Prod.fst ((D.chart i).injOn
        (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)
        (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hw).le) e)
  have hr : G '' sphere 0 1 = D.rim i := hGF.trans (image_congr hF1)
  rw [hr] at hOG
  have hrG : D.rim i ⊆ G '' closedBall 0 1 := hr ▸ image_mono sphere_subset_closedBall
  -- a point of the inside in the wall
  obtain ⟨U, hU, hrU, hUw⟩ := D.exists_isOpen_inter_subset_wall i
  obtain ⟨z, hz, hzr⟩ : ∃ z ∈ sphere (0 : ℂ) 1, G z ∈ D.rim i :=
    ⟨1, by simp, hr ▸ mem_image_of_mem G (by simp)⟩
  obtain ⟨y, hyU, w, hw, rfl⟩ := mem_closure_iff.1
    (hG.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le) U hU (hrU hzr)
  have hyr : G w ∉ D.rim i := by
    rw [← hr]
    rintro ⟨v, hv, e⟩
    rw [hG.injOn (sphere_subset_closedBall hv) (ball_subset_closedBall hw) e] at hv
    exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)
  obtain ⟨b, hb⟩ := D.exists_half_of_wall (hUw ⟨hyU, hGS (ball_subset_closedBall hw)⟩) hyr
  exact ⟨G, b, hG, hGS.image_subset, hrG, ⟨O, hO, hOG⟩, subset_diff_of_meets
    hG.isCompact_image.isClosed ⟨O, hO, hOG⟩ (D.isPreconnected_half i b)
    ((D.half_subset_wall i b).trans (D.wall_subset_zeros i)) (D.disjoint_half_rim i b)
    ⟨G w, hb, mem_image_of_mem G (ball_subset_closedBall hw)⟩⟩

end DiscSystem

end WaldhausenSphere
