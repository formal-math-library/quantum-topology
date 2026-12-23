import Canon.Lemmas.BordismPresentation.StringNet.Normal.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reparam
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimChange
import Canon.Lemmas.BordismPresentation.StringNet.Normal.SquareLocal

/-!
# The frame of a polygon at a side

A change of the rim makes four times the corners of the square.  Legs on the sides of the square
go to five stretches of the rim, the left side to the first and the last.  Seen through the change
at the two ends of a side, the cone of a shrunk polygon is the kite of the side.

## Main results

* `BordismPresentation.StringNets.isTransverse_comp`: general position in the changed square.
* `BordismPresentation.StringNets.exists_frame_split`: the five stretches.
* `BordismPresentation.StringNets.faceDisc_cone`: the kite in the frame.
* `BordismPresentation.StringNets.edgeKite_flip_of_pos`: the kite of the reversed dart.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u}

/-- Legs with points at the times of a set. -/
def LegsIn (R : Set ℝ) (L : List (Leg C)) : Prop :=
  ∀ x ∈ L, ∃ t ∈ R, rim t = x.point

/-- A list followed by another is split by a set of times. -/
theorem append_split {R R' : Set ℝ} (hR : R ⊆ Ico 0 1) (hR' : R' ⊆ Ico 0 1) (hd : Disjoint R R')
    {A A' B B' : List (Leg C)} (hA : LegsIn R A) (hA' : LegsIn R A') (hB : LegsIn R' B)
    (hB' : LegsIn R' B') (e : A ++ B = A' ++ B') : A = A' ∧ B = B' := by
  classical
  have key : ∀ {A B : List (Leg C)}, LegsIn R A → LegsIn R' B →
      (A ++ B).filter (fun x => decide (∃ t ∈ R, rim t = x.point)) = A := fun {A B} hA hB => by
    rw [List.filter_append, List.filter_eq_self.2 fun x hx => decide_eq_true (hA x hx),
      List.filter_eq_nil_iff.2 fun x hx => ?_, List.append_nil]
    simp only [decide_eq_true_eq, not_exists, not_and]
    intro t ht e
    obtain ⟨t', ht', e'⟩ := hB x hx
    exact disjoint_left.1 hd ht (rim_injOn (hR ht) (hR' ht') (e.trans e'.symm) ▸ ht')
  have h1 : A = A' := by rw [← key hA hB, e, key hA' hB']
  exact ⟨h1, List.append_cancel_left (h1 ▸ e)⟩

theorem LegsIn.append {R R' : Set ℝ} {A B : List (Leg C)} (hA : LegsIn R A) (hB : LegsIn R' B) :
    LegsIn (R ∪ R') (A ++ B) :=
  fun x hx => (List.mem_append.1 hx).elim (fun h => let ⟨t, ht, e⟩ := hA x h; ⟨t, .inl ht, e⟩)
    fun h => let ⟨t, ht, e⟩ := hB x h; ⟨t, .inr ht, e⟩

/-- A list with a monotone property splits at the property. -/
theorem exists_list_split {A : Type*} {p : A → Prop} {L : List A}
    (h : L.Pairwise fun x y => p y → p x) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ (∀ x ∈ L₁, p x) ∧ ∀ x ∈ L₂, ¬ p x := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    by_cases ha : p a
    · obtain ⟨L₁, L₂, rfl, p₁, p₂⟩ := ih h₂
      exact ⟨a :: L₁, L₂, rfl, List.forall_mem_cons.2 ⟨ha, p₁⟩, p₂⟩
    · exact ⟨[], a :: L, rfl, by simp,
        List.forall_mem_cons.2 ⟨ha, fun x hx hp => ha (h₁ x hx hp)⟩⟩

variable {κ : ℂ → ℂ} {θ : ℝ → ℝ} {s e s' e' : ℝ}

/-- **The five stretches.** -/
theorem exists_frame_split (hs : 0 < s) (he' : e' < 1) (hθ : StrictMonoOn θ (Icc 0 1))
    (h0 : θ 0 = s) (h1 : θ (1 / 4) = e) (h2 : θ (1 / 2) = s') (h3 : θ (3 / 4) = e')
    (h4 : θ 1 = s + 1)
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ (rim t) = rim (if θ t < 1 then θ t else θ t - 1))
    {b r t l : List (Leg C)} (H : IsSideLegs b r t l) :
    ∃ lQ lP, l = lQ ++ lP ∧ LegsIn (Ioo e' 1) (lQ.map (moveLeg κ)) ∧
      LegsIn (Ico 0 s) (lP.map (moveLeg κ)) ∧ LegsIn (Ioo s e) (b.map (moveLeg κ)) ∧
      LegsIn (Ioo e s') (r.map (moveLeg κ)) ∧ LegsIn (Ioo s' e') (t.map (moveLeg κ)) ∧
      IsRimList ((lP ++ (b ++ (r ++ (t ++ lQ)))).map (moveLeg κ)) := by
  classical
  let time : Leg C → ℝ := fun x => (4 - x.point.im) / 4
  have hl : ∀ x ∈ l, time x ∈ Ioo (3 / 4 : ℝ) 1 ∧ rim (time x) = x.point := fun x hx => by
    obtain ⟨e, hu⟩ := H.left x hx
    exact ⟨⟨by simp only [time]; linarith [hu.2], by simp only [time]; linarith [hu.1]⟩,
      (atTime_left e hu).2⟩
  obtain ⟨lQ, lP, rfl, hQ, hP⟩ := exists_list_split (p := fun x => θ (time x) < 1)
    (H.left_order.imp_of_mem fun {x y} hx hy hxy hp => lt_of_le_of_lt
      (hθ.monotoneOn ⟨by linarith [(hl x hx).1.1], (hl x hx).1.2.le⟩
        ⟨by linarith [(hl y hy).1.1], (hl y hy).1.2.le⟩ (by simp only [time]; linarith)) hp)
  have inc : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → θ a < θ b := fun ha hab hb =>
    hθ ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
  have hlt : e' < s + 1 := h4 ▸ h3 ▸ inc (by norm_num) (by norm_num) le_rfl
  have hse : s < e := h0 ▸ h1 ▸ inc le_rfl (by norm_num) (by norm_num)
  have hes : e < s' := h1 ▸ h2 ▸ inc (by norm_num) (by norm_num) (by norm_num)
  have hse' : s' < e' := h2 ▸ h3 ▸ inc (by norm_num) (by norm_num) (by norm_num)
  -- the time of a moved leg
  have small : ∀ {x : Leg C} {a : ℝ}, a ∈ Ico (0 : ℝ) 1 → rim a = x.point → θ a < 1 →
      rim (θ a) = (moveLeg κ x).point := fun {x a} ha e hlt => by
    show _ = κ x.point
    rw [← e, hκ a (Ico_subset_Icc_self ha), if_pos hlt]
  have big : ∀ {x : Leg C} {a : ℝ}, a ∈ Ico (0 : ℝ) 1 → rim a = x.point → ¬ θ a < 1 →
      rim (θ a - 1) = (moveLeg κ x).point := fun {x a} ha e hlt => by
    show _ = κ x.point
    rw [← e, hκ a (Ico_subset_Icc_self ha), if_neg hlt]
  have Mb : ∀ x ∈ b, ∃ a ∈ Ioo (0 : ℝ) (1 / 4), rim a = x.point ∧ a = x.point.re / 4 :=
    fun x hx => by
      obtain ⟨e, u, v⟩ := H.bottom x hx
      exact ⟨_, ⟨by linarith, by linarith⟩, (atTime_bottom e ⟨u.le, v⟩).2, rfl⟩
  have Mr : ∀ x ∈ r, ∃ a ∈ Ioo (1 / 4 : ℝ) (1 / 2), rim a = x.point ∧
      a = (1 + x.point.im) / 4 := fun x hx => by
    obtain ⟨e, u, v⟩ := H.right x hx
    exact ⟨_, ⟨by linarith, by linarith⟩, (atTime_right e ⟨u, v.le⟩).2, rfl⟩
  have Mt : ∀ x ∈ t, ∃ a ∈ Ioo (1 / 2 : ℝ) (3 / 4), rim a = x.point ∧
      a = (3 - x.point.re) / 4 := fun x hx => by
    obtain ⟨e, u, v⟩ := H.top x hx
    exact ⟨_, ⟨by linarith, by linarith⟩, (atTime_top e ⟨u.le, v⟩).2, rfl⟩
  have Ib : LegsIn (Ioo s e) (b.map (moveLeg κ)) := List.forall_mem_map.2 fun x hx => by
    obtain ⟨a, ⟨a0, a1⟩, ea, -⟩ := Mb x hx
    have u := inc le_rfl a0 (by linarith)
    have v := inc a0.le a1 (by norm_num)
    rw [h0] at u
    rw [h1] at v
    exact ⟨θ a, ⟨u, v⟩, small ⟨a0.le, by linarith⟩ ea (by linarith)⟩
  have Ir : LegsIn (Ioo e s') (r.map (moveLeg κ)) := List.forall_mem_map.2 fun x hx => by
    obtain ⟨a, ⟨a0, a1⟩, ea, -⟩ := Mr x hx
    have u := inc (by norm_num) a0 (by linarith)
    have v := inc (by linarith) a1 (by norm_num)
    rw [h1] at u
    rw [h2] at v
    exact ⟨θ a, ⟨u, v⟩, small ⟨by linarith, by linarith⟩ ea (by linarith)⟩
  have It : LegsIn (Ioo s' e') (t.map (moveLeg κ)) := List.forall_mem_map.2 fun x hx => by
    obtain ⟨a, ⟨a0, a1⟩, ea, -⟩ := Mt x hx
    have u := inc (by norm_num) a0 (by linarith)
    have v := inc (by linarith) a1 (by norm_num)
    rw [h2] at u
    rw [h3] at v
    exact ⟨θ a, ⟨u, v⟩, small ⟨by linarith, by linarith⟩ ea (by linarith)⟩
  have Ml : ∀ x ∈ lQ ++ lP, e' < θ (time x) ∧ θ (time x) < s + 1 := fun x hx => by
    obtain ⟨⟨a0, a1⟩, -⟩ := hl x hx
    have u := inc (by norm_num) a0 a1.le
    have v := inc (by linarith) a1 le_rfl
    rw [h3] at u
    rw [h4] at v
    exact ⟨u, v⟩
  have IQ : LegsIn (Ioo e' 1) (lQ.map (moveLeg κ)) := List.forall_mem_map.2 fun x hx => by
    obtain ⟨⟨a0, a1⟩, ea⟩ := hl x (List.mem_append_left _ hx)
    exact ⟨θ (time x), ⟨(Ml x (List.mem_append_left _ hx)).1, hQ x hx⟩,
      small ⟨by linarith, a1⟩ ea (hQ x hx)⟩
  have IP : LegsIn (Ico 0 s) (lP.map (moveLeg κ)) := List.forall_mem_map.2 fun x hx => by
    obtain ⟨⟨a0, a1⟩, ea⟩ := hl x (List.mem_append_right _ hx)
    exact ⟨θ (time x) - 1, ⟨by linarith [not_lt.1 (hP x hx)],
      by linarith [(Ml x (List.mem_append_right _ hx)).2]⟩, big ⟨by linarith, a1⟩ ea (hP x hx)⟩
  refine ⟨lQ, lP, rfl, IQ, IP, Ib, Ir, It, ?_⟩
  obtain ⟨oQ, oP, -⟩ := List.pairwise_append.1 H.left_order
  have pw : ∀ (M : List (Leg C)) (τ : Leg C → ℝ) (f : ℝ → ℝ),
      M.Pairwise (fun x y => τ x < τ y) →
      (∀ x ∈ M, f (τ x) ∈ Ico (0 : ℝ) 1 ∧ rim (f (τ x)) = (moveLeg κ x).point) →
      (∀ x ∈ M, ∀ y ∈ M, τ x < τ y → f (τ x) < f (τ y)) → IsRimList (M.map (moveLeg κ)) :=
    fun M τ f hM hf hmono => List.pairwise_map.2 (hM.imp_of_mem fun {x y} hx hy hxy =>
      ⟨f (τ x), f (τ y), (hf x hx).1.1, hmono x hx y hy hxy, (hf y hy).1.2, (hf x hx).2,
        (hf y hy).2⟩)
  have before : ∀ {R R' : Set ℝ} {A B : List (Leg C)}, LegsIn R A → LegsIn R' B →
      (∀ a ∈ R, ∀ b ∈ R', 0 ≤ a ∧ a < b ∧ b < 1) →
      ∀ x ∈ A, ∀ y ∈ B, RimBefore x.point y.point := fun {R R' A B} hA hB h x hx y hy => by
    obtain ⟨a, ha, ea⟩ := hA x hx
    obtain ⟨c, hc, ec⟩ := hB y hy
    obtain ⟨u, v, w⟩ := h a ha c hc
    exact ⟨a, c, u, v, w, ea, ec⟩
  simp only [List.map_append]
  refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨?_,
    List.pairwise_append.2 ⟨?_, ?_, before It IQ ?_⟩, before Ir (It.append IQ) ?_⟩,
    before Ib (Ir.append (It.append IQ)) ?_⟩, before IP (Ib.append (Ir.append (It.append IQ))) ?_⟩
  · refine pw lP time (fun a => θ a - 1) (oP.imp fun h => by simp only [time]; linarith)
      (fun x hx => ?_) fun x hx y hy h => sub_lt_sub_right (inc ?_ h ?_) 1
    · obtain ⟨⟨a0, a1⟩, ea⟩ := hl x (List.mem_append_right _ hx)
      exact ⟨⟨by linarith [not_lt.1 (hP x hx)],
        by linarith [(Ml x (List.mem_append_right _ hx)).2]⟩, big ⟨by linarith, a1⟩ ea (hP x hx)⟩
    · linarith [(hl x (List.mem_append_right _ hx)).1.1]
    · exact (hl y (List.mem_append_right _ hy)).1.2.le
  · refine pw b (fun x => x.point.re / 4) θ (H.bottom_order.imp fun h => by linarith)
      (fun x hx => ?_) fun x hx y hy h => inc ?_ h ?_
    · obtain ⟨a, ⟨a0, a1⟩, ea, rfl⟩ := Mb x hx
      have v := inc a0.le a1 (by norm_num)
      have u := inc le_rfl a0 (by linarith)
      exact ⟨⟨by linarith, by linarith⟩, small ⟨a0.le, by linarith⟩ ea (by linarith)⟩
    · linarith [(H.bottom x hx).2.1]
    · linarith [(H.bottom y hy).2.2]
  · refine pw r (fun x => (1 + x.point.im) / 4) θ (H.right_order.imp fun h => by linarith)
      (fun x hx => ?_) fun x hx y hy h => inc ?_ h ?_
    · obtain ⟨a, ⟨a0, a1⟩, ea, rfl⟩ := Mr x hx
      have v := inc (by linarith) a1 (by norm_num)
      have u := inc (by norm_num) a0 (by linarith)
      exact ⟨⟨by linarith, by linarith⟩, small ⟨by linarith, by linarith⟩ ea (by linarith)⟩
    · linarith [(H.right x hx).2.1]
    · linarith [(H.right y hy).2.2]
  · refine pw t (fun x => (3 - x.point.re) / 4) θ (H.top_order.imp fun h => by linarith)
      (fun x hx => ?_) fun x hx y hy h => inc ?_ h ?_
    · obtain ⟨a, ⟨a0, a1⟩, ea, rfl⟩ := Mt x hx
      have v := inc (by linarith) a1 (by norm_num)
      have u := inc (by norm_num) a0 (by linarith)
      exact ⟨⟨by linarith, by linarith⟩, small ⟨by linarith, by linarith⟩ ea (by linarith)⟩
    · linarith [(H.top x hx).2.2]
    · linarith [(H.top y hy).2.1]
  · refine pw lQ time θ (oQ.imp fun h => by simp only [time]; linarith) (fun x hx => ?_)
      fun x hx y hy h => inc ?_ h ?_
    · obtain ⟨⟨a0, a1⟩, ea⟩ := hl x (List.mem_append_left _ hx)
      exact ⟨⟨by linarith [(Ml x (List.mem_append_left _ hx)).1], hQ x hx⟩,
        small ⟨by linarith, a1⟩ ea (hQ x hx)⟩
    · linarith [(hl x (List.mem_append_left _ hx)).1.1]
    · exact (hl y (List.mem_append_left _ hy)).1.2.le
  all_goals
    intro a ha c hc
    simp only [mem_union, mem_Ioo, mem_Ico] at ha hc
    repeat' rcases hc with hc | hc
    all_goals exact ⟨by linarith, by linarith, by linarith⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- General position in the changed square. -/
theorem isTransverse_comp [T2Space S] (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hκ : IsSquareChange κ) (ht : IsTransverse G.toGraphData h unitSquare) :
    IsTransverse G.toGraphData (h ∘ κ) unitSquare := by
  refine isTransverse_unitSquare G (hκ.isEmbeddedDisc hd)
    (fun z hz v => ht.2.1 _ (hκ.mem_frontier hz) v) fun e τ hτ z hz he => ?_
  obtain ⟨d, ς, ε, hε, hς, hin⟩ := ht.2.2 e τ hτ _ (hκ.mem_frontier hz) he
  refine ⟨ς, hς, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε] with x hx
  obtain ⟨hi, h1, h2⟩ := hin x hx
  rw [interior_unitSquare] at hi
  exact ⟨by rw [image_comp, hκ.image_open, h1]; exact mem_image_of_mem h hi,
    by rwa [hκ.image_comp h]⟩

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)

/-- The first time of a frame at a side. -/
noncomputable def frameStart (base : {b : F → D // ∀ f, M.face (b f) = f}) (η : ℝ) (d : D) : ℝ :=
  sideStart base d + sideDuration base d * (η / (1 - 2 * η))

/-- The last time of a frame at a side. -/
noncomputable def frameEnd (base : {b : F → D // ∀ f, M.face (b f) = f}) (η : ℝ) (d : D) : ℝ :=
  sideStart base d + sideDuration base d * ((1 - 3 * η) / (1 - 2 * η))

/-- **The kite of a side in the frame.** -/
theorem faceDisc_cone {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) {u w : ℝ} (hw : η ≤ w)
    (hw' : w < 1 / 2) :
    faceDisc Δ η (M.face d) (rimCone squareCentre (frameStart base η d) (frameEnd base η d)
      ⟨(u - 2 * η) / (1 - 4 * η), (w - η) / (1 - 2 * η)⟩) = edgeKite Δ d ⟨u, w⟩ := by
  obtain ⟨h0, h4⟩ := hη
  have d1 : (1 - 2 * η) ≠ 0 := by linarith
  have d2 : (1 - 4 * η) ≠ 0 := by linarith
  have d3 : (1 - 2 * w) ≠ 0 := by linarith
  have a : (1 : ℝ) - 2 * ((w - η) / (1 - 2 * η)) = (1 - 2 * w) / (1 - 2 * η) := by
    field_simp
    ring
  have b : frameStart base η d + (frameEnd base η d - frameStart base η d) *
      coneTime ⟨(u - 2 * η) / (1 - 4 * η), (w - η) / (1 - 2 * η)⟩ =
      sideStart base d + sideDuration base d * ((u - w) / (1 - 2 * w)) := by
    have ct : coneTime ⟨(u - 2 * η) / (1 - 4 * η), (w - η) / (1 - 2 * η)⟩ =
        ((u - 2 * η) / (1 - 4 * η) * (1 - 2 * η) - (w - η)) / (1 - 2 * w) := by
      rw [coneTime, a, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ d1]
    have du : frameEnd base η d - frameStart base η d =
        sideDuration base d * (1 - 4 * η) / (1 - 2 * η) := by
      rw [frameEnd, frameStart]
      field_simp
      ring
    rw [ct, du, frameStart]
    generalize hp : (u - 2 * η) / (1 - 4 * η) = p
    have hu : u = p * (1 - 4 * η) + 2 * η := by rw [← hp, div_mul_cancel₀ _ d2]; ring
    subst hu
    have d1' : 1 - η * 2 ≠ 0 := by rwa [mul_comm] at d1
    have d3' : 1 - w * 2 ≠ 0 := by rwa [mul_comm] at d3
    field_simp
    ring
  rw [edgeKite, edgeMap, if_pos (h0.le.trans hw), faceDisc, Function.comp_apply,
    AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, rimCone, rimCone, b, a,
    add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ d1, add_comm, coneTime, sideStart,
    sideDuration]
  congr 5
  ring_nf

/-- The upper half of the kite of the reversed dart is the lower half of that of the dart. -/
theorem edgeKite_flip_of_pos (d : D) {u w : ℝ} (hw : 0 < w) :
    edgeKite Δ (M.flip d) ⟨u, w⟩ = edgeKite Δ d ⟨1 - u, -w⟩ := by
  have e : similarity (-1) 1 (⟨1 - u, -w⟩ : ℂ) = ⟨u, w⟩ :=
    Complex.ext (by simp) (by simp)
  rw [edgeKite, edgeMap, if_pos hw.le, edgeKite, edgeMap,
    if_neg (show ¬ (0 : ℝ) ≤ -w by linarith), e]

end BordismPresentation.StringNets
