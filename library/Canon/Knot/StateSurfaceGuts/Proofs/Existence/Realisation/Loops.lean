/-
Loops of sides followed by three faces or more.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing

/-!
# Loops of sides and their polygons

Three sides of one ball do not share three faces, as the utility graph is not planar.  So a side
with three given faces has one other side with the same three, and a loop of sides followed by
three edges is determined by any of its steps, as are the edges that follow it.  A polygon of a
loop is carried onto the next one along the faces.

## Main results

* `SkeinStructure.Guts.DiscSystem.false_of_three_sides`: three sides do not share three faces.
* `SkeinStructure.Guts.DiscSystem.IsLift.ext`: a lift is determined by one edge.
* `SkeinStructure.Guts.DiscSystem.ncard_polygon`: the polygons of a loop have one number of
  edges.
* `SkeinStructure.Guts.DiscSystem.mk_mem_chords_of_polygon`: pairs of edges of a polygon are
  chords of the greatest set.
* `SkeinStructure.Guts.DiscSystem.next_eq_of_faces`: the next side is the only one on three of
  the faces of a polygon.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **Three sides do not share three faces.** -/
theorem false_of_three_sides (hX : IsPared P) {w : Fin 3 → Fin m × Bool}
    (hw : Function.Injective w) (j : ∀ a, Fin 3 → Fin (D.sides (w a).1)) {F : Fin 3 → Set X}
    (hF : Function.Injective F) (h : ∀ a c, D.edgeFace (w a).1 (w a).2 (j a c) = F c) : False := by
  have := hX.t2Space
  obtain ⟨ι, e, hι, hec, hei, he, hS⟩ := exists_sphere_of_side (D := D) hX (w 0).1 (w 0).2
  let O : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let g : Fin 3 → Fin 3 → Set X := fun a c =>
    D.side (w a).1 (w a).2 '' chordSet O (D.edgePoint _ (j a c)) ∪ F c
  have hFc : ∀ c, IsClosed (F c) := fun c => h 0 c ▸ isClosed_edgeFace hX.isClosed _ _ _
  have hFp : ∀ c, IsPreconnected (F c) := fun c => h 0 c ▸ isPreconnected_connectedComponentIn
  have hFcut : ∀ c, F c ⊆ P ∩ D.cut := fun c => h 0 c ▸ connectedComponentIn_subset _ _
  have hjF : ∀ a c, D.side (w a).1 (w a).2 (D.edgePoint _ (j a c)) ∈ F c := fun a c =>
    h a c ▸ side_mem_edgeFace _ _ _
  have hgc : ∀ a c, IsClosed (g a c) := fun a c =>
    ((isClosed_chordSet _ _).isCompact.image (continuous_side _ _)).isClosed.union (hFc c)
  have hgp : ∀ a c, IsPreconnected (g a c) := fun a c =>
    IsPreconnected.union _ (mem_image_of_mem _ (right_mem_chordSet _ _)) (hjF a c)
      ((isPreconnected_chordSet _ _).image _ (continuous_side _ _).continuousOn) (hFp c)
  -- the drawing lies on the sphere of the ball of the first side
  have hF0 : ∀ c, F c ⊆ range ι ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → D.side (w 0).1 (w 0).2 z ∉ F c := fun c =>
    hS _ (hFp c) (fun x hx => Or.inl (hFcut c hx)) ⟨_, hjF 0 c⟩
  have hg : ∀ a c, g a c ⊆ range ι := by
    intro a c
    refine union_subset ?_ (hF0 c).1
    rcases eq_or_ne a 0 with rfl | ha
    · rintro _ ⟨z, -, rfl⟩
      exact ⟨e z, he z⟩
    · refine (hS _ (hgp a c) ?_ ⟨_, Or.inr (hjF 0 c)⟩).1.trans' subset_union_left
      rintro x (⟨z, -, rfl⟩ | hx)
      · exact Or.inr ⟨w a, hw.ne ha, mem_range_self z⟩
      · exact Or.inl (hFcut c hx)
  -- two of its pieces meet only at a common vertex
  have hoff : ∀ a c c', c ≠ c' →
      Disjoint (D.side (w a).1 (w a).2 '' chordSet O (D.edgePoint _ (j a c))) (F c') := by
    intro a c c' hne
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzF
    have hn := ((D.slab_mem_iff _ _).1 (hFcut c' hzF).1).1
    rcases eq_or_eq_of_mem_chordSet hz hn with rfl | rfl
    · simp [O] at hn
    · rw [← h 0 c'] at hzF
      exact hne (hF ((h a c).symm.trans ((edgeFace_eq_of_mem (side_mem_edgeFace _ _ _) hzF).trans
        (h 0 c'))))
  have hgd : ∀ a a' c c', a ≠ a' → c ≠ c' → Disjoint (g a c) (g a' c') := by
    intro a a' c c' ha hc
    refine Disjoint.union_left (Disjoint.union_right (disjoint_left.2 ?_) (hoff a c c' hc))
      (Disjoint.union_right (hoff a' c' c hc.symm).symm (disjoint_left.2 fun x hx hx' => hc (hF ?_)))
    · rintro _ ⟨z, -, rfl⟩ ⟨z', -, hz'⟩
      exact hw.ne ha (side_inj hz'.symm).1
    · rw [← h 0 c] at hx ⊢
      rw [← h 0 c'] at hx' ⊢
      exact edgeFace_eq_of_mem hx hx'
  -- the vertices
  choose pc hpc using fun c : Fin 3 => (hF0 c).1 (hjF 0 c)
  choose pw hpw using fun a : Fin 3 =>
    hg a 0 (Or.inl (mem_image_of_mem (D.side (w a).1 (w a).2) (left_mem_chordSet O _)))
  let p : Fin 6 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ![pw 0, pw 1, pw 2, pc 0, pc 1, pc 2]
  let S : Fin 9 → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun s =>
    ι ⁻¹' g ⟨(s : ℕ) / 3, by omega⟩ ⟨(s : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hpa : ∀ a c, pw a ∈ ι ⁻¹' g a c := fun a c => by
    rw [mem_preimage, hpw]
    exact Or.inl (mem_image_of_mem _ (left_mem_chordSet _ _))
  have hpb : ∀ a c, pc c ∈ ι ⁻¹' g a c := fun a c => by
    rw [mem_preimage, hpc]
    exact Or.inr (hjF 0 c)
  -- a point of the first side off the drawing
  let θ : ℝ := Real.pi * (2 * (0 : ℝ) + 3 / 2) / D.sides (w 0).1
  let z₀ := radiusPoint θ ⟨1 / 2, by constructor <;> norm_num⟩
  have hz₀n : ‖(z₀ : ℂ)‖ = 1 / 2 := norm_radiusPoint _ _
  have hz₀ : ∀ a c, e z₀ ∉ ι ⁻¹' g a c := by
    intro a c hm
    rw [mem_preimage, he] at hm
    rcases hm with ⟨z, hz, hzz⟩ | hm
    · obtain ⟨hwa, rfl⟩ := side_inj hzz
      obtain rfl : a = 0 := hw (Prod.ext (Prod.ext_iff.1 hwa).1 (Prod.ext_iff.1 hwa).2)
      obtain ⟨u, v, hu, hv, huv, hzv⟩ := hz
      have hzv' : (z₀ : ℂ) = v • (D.edgePoint (w 0).1 (j 0 c) : ℂ) := by
        rw [← hzv]; simp [O]
      have hrim : rimPoint θ = D.edgePoint (w 0).1 (j 0 c) := by
        have hnz := congrArg norm hzv'
        rw [hz₀n, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv,
          show ‖(D.edgePoint (w 0).1 (j 0 c) : ℂ)‖ = 1 from Circle.norm_coe _, mul_one] at hnz
        refine Subtype.ext ((smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)) ?_)
        rw [← hnz] at hzv'
        exact hzv'
      rw [edgePoint_eq_rimPoint] at hrim
      have hk : (0 : ℝ) < D.sides (w 0).1 := Nat.cast_pos.2 (j 0 c).pos
      have hlt : ((j 0 c : ℕ) : ℝ) + 1 ≤ D.sides (w 0).1 := by exact_mod_cast (j 0 c).isLt
      have hsub : θ - D.edgeAngle (w 0).1 (j 0 c) =
          Real.pi * (1 - 2 * (j 0 c : ℕ)) / D.sides (w 0).1 := by
        simp only [θ, edgeAngle]
        ring
      have hπ := Real.pi_pos
      have hnn : (0 : ℝ) ≤ (j 0 c : ℕ) := Nat.cast_nonneg _
      rcases Nat.eq_zero_or_pos (j 0 c : ℕ) with h0 | h0
      · exact rimPoint_ne (by rw [hsub, h0]; simp; positivity)
          (by rw [hsub, div_lt_iff₀ hk]; nlinarith) hrim
      · have h1 : (1 : ℝ) ≤ (j 0 c : ℕ) := by exact_mod_cast h0
        refine rimPoint_ne ?_ ?_ hrim.symm
        · rw [← neg_sub, hsub, neg_div']
          exact div_pos (by nlinarith) hk
        · rw [← neg_sub, hsub, neg_div', div_lt_iff₀ hk]
          nlinarith
    · exact (hF0 c).2 z₀ (by rw [hz₀n]; norm_num) hm
  have hne : ∀ a a', a ≠ a' → pw a ≠ pw a' := fun a a' ha he' => hw.ne ha <| by
    have := (hpw a).symm.trans ((congrArg ι he').trans (hpw a'))
    exact (side_inj this).1
  have hnc : ∀ c c', c ≠ c' → pc c ≠ pc c' := fun c c' hc he' => hc <| hF <| by
    have := (hpc c).symm.trans ((congrArg ι he').trans (hpc c'))
    rw [← h 0 c, ← h 0 c']
    exact edgeFace_eq_of_mem (side_mem_edgeFace _ _ _) (this ▸ side_mem_edgeFace _ _ _)
  have hwc : ∀ a c, pw a ≠ pc c := fun a c he' => by
    have := (hpw a).symm.trans ((congrArg ι he').trans (hpc c))
    have hn := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) (side_inj this).2
    rw [edgePoint_eq_rimPoint, ← radiusPoint_one, norm_radiusPoint] at hn
    simp [O] at hn
  refine false_of_sets_k33 (o := e z₀) p ?_ S (fun s => (hgc _ _).preimage hι.continuous)
    (fun s => hι.isInducing.isPreconnected_image.1 <| by
      rw [image_preimage_eq_of_subset (hg _ _)]
      exact hgp _ _) ?_ ?_ ?_ (fun s => hz₀ _ _) ?_
  · intro u v huv
    fin_cases u <;> fin_cases v <;> first
      | rfl
      | exact absurd huv (hne _ _ (by decide))
      | exact absurd huv (hnc _ _ (by decide))
      | exact absurd huv (hwc _ _)
      | exact absurd huv.symm (hwc _ _)
  · intro s
    fin_cases s <;> exact hpa _ _
  · intro s
    fin_cases s <;> exact hpb _ _
  · intro s t
    fin_cases s <;> fin_cases t <;> rintro ⟨a, b, c, d⟩ <;> first
      | exact absurd rfl a | exact absurd rfl d
      | exact (hgd _ _ _ _ (by decide) (by decide)).preimage ι
  · intro v hv
    have hpv : ∀ v, ∃ a c, p v ∈ ι ⁻¹' g a c := fun v => by
      fin_cases v <;> first
        | exact ⟨_, 0, hpa _ 0⟩
        | exact ⟨0, _, hpb 0 _⟩
    obtain ⟨a, c, hac⟩ := hpv v
    exact hz₀ a c (hv ▸ hac)

/-- A partner is determined by its side. -/
theorem Partner.eq_of_side_eq (hD : D.IsPrime) {c d d' : D.Chord} {b v v' : Bool}
    (h : Partner c b d v) (h' : Partner c b d' v') (he : (d.disc, v) = (d'.disc, v')) : d = d' := by
  obtain ⟨i, f, g, hn⟩ := d
  obtain ⟨i', f', g', hn'⟩ := d'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
  obtain rfl : f = f' := hD.edgeFace_injective i v (h.2.1.symm.trans h'.2.1)
  obtain rfl : g = g' := hD.edgeFace_injective i v (h.2.2.symm.trans h'.2.2)
  rfl

/-- Where the partners are on one side there is one partner. -/
theorem Partner.eq_of_subsingleton (hD : D.IsPrime) {c d d' : D.Chord} {b v v' : Bool}
    (hs : (partners c b).Subsingleton) (hd : d ∈ D.chords) (hd' : d' ∈ D.chords)
    (h : Partner c b d v) (h' : Partner c b d' v') : d = d' ∧ v = v' := by
  have he : (d.disc, v) = (d'.disc, v') := hs ⟨d, hd, h, rfl⟩ ⟨d', hd', h', rfl⟩
  exact ⟨h.eq_of_side_eq hD h' he, (Prod.ext_iff.1 he).2⟩

variable (D) in
/-- The edges of the polygons of a loop, with their discs. -/
def slots (γ : ℤ → Fin m × Bool) (n : ℤ) : Set (Σ i, Fin (D.sides i)) :=
  Sigma.mk (γ n).1 '' D.polygon γ n

/-- A lift is determined by one edge. -/
theorem IsLift.ext (hD : D.IsPrime) {γ : ℤ → Fin m × Bool} {e e' : ∀ n, Fin (D.sides (γ n).1)}
    (h : D.IsLift γ e) (h' : D.IsLift γ e') {n : ℤ} (he : e n = e' n) : e = e' := by
  have hs : ∀ k, e k = e' k → e (k + 1) = e' (k + 1) := fun k hk =>
    hD.edgeFace_injective _ _ ((h k).symm.trans (hk ▸ h' k))
  have hp : ∀ k, e (k + 1) = e' (k + 1) → e k = e' k := fun k hk =>
    hD.edgeFace_injective _ _ ((h k).trans (hk ▸ (h' k).symm))
  funext k
  refine Int.inductionOn' (motive := fun k => e k = e' k) k n he (fun k _ => hs k) fun k _ hk => ?_
  exact hp (k - 1) (by rwa [sub_add_cancel])

/-- The polygons of a loop have one number of edges. -/
theorem ncard_polygon (hD : D.IsPrime) (γ : ℤ → Fin m × Bool) (n : ℤ) :
    (D.polygon γ n).ncard = Nat.card {e // D.IsLift γ e} := by
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun e : {e // D.IsLift γ e} => (⟨e.1 n, e.1, e.2, rfl⟩ : D.polygon γ n)) ⟨?_, ?_⟩)).symm
  · exact fun e e' h => Subtype.ext (e.2.ext hD e'.2 (congrArg Subtype.val h))
  · rintro ⟨j, e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

/-- Edges and slots of a polygon are equally many. -/
theorem ncard_slots (hD : D.IsPrime) (γ : ℤ → Fin m × Bool) (n : ℤ) :
    (D.slots γ n).ncard = (D.polygon γ 0).ncard := by
  rw [slots, ncard_image_of_injective _ sigma_mk_injective, ncard_polygon hD, ncard_polygon hD]

/-- A loop with its direction reversed. -/
def reverseLoop (γ : ℤ → Fin m × Bool) (n : ℤ) : Fin m × Bool :=
  ((γ (-n)).1, !(γ (-n)).2)

/-- The reverse of a loop is a loop. -/
theorem IsLoop.reverse {γ : ℤ → Fin m × Bool} (h : IsLoop γ) : IsLoop (reverseLoop γ) := by
  obtain ⟨⟨p, hp, hper⟩, hne⟩ := h
  refine ⟨⟨p, hp, fun n => ?_⟩, fun n e => ?_⟩
  · have := hper (-(n + p))
    rw [show -(n + (p : ℤ)) + p = -n by ring] at this
    simp only [reverseLoop, this]
  · simp only [reverseLoop, Bool.not_not, Prod.ext_iff] at e
    refine hne (-(n + 1)) ?_
    rw [show -(n + 1) + 1 = -n by ring]
    exact Prod.ext e.1.symm e.2.symm

/-- Lifts reverse with the loop. -/
theorem IsLift.reverse {γ : ℤ → Fin m × Bool} {e : ∀ n, Fin (D.sides (γ n).1)}
    (h : D.IsLift γ e) : D.IsLift (reverseLoop γ) fun n => e (-n) := by
  intro n
  have h' := h (-(n + 1))
  rw [show -(n + 1) + 1 = -n by ring] at h'
  simp only [reverseLoop, Bool.not_not]
  exact h'.symm

/-- The polygons of the reversed loop are those of the loop. -/
theorem slots_reverseLoop_subset (γ : ℤ → Fin m × Bool) (n : ℤ) :
    D.slots γ (-n) ⊆ D.slots (reverseLoop γ) n := by
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  exact ⟨e (-n), ⟨_, he.reverse, rfl⟩, rfl⟩

/-- The polygons of a reversed loop. -/
theorem slots_reverseLoop (γ : ℤ → Fin m × Bool) (n : ℤ) :
    D.slots (reverseLoop γ) n = D.slots γ (-n) := by
  refine Subset.antisymm ?_ (slots_reverseLoop_subset γ n)
  have h := slots_reverseLoop_subset (D := D) (reverseLoop γ) (-n)
  have hγ : reverseLoop (reverseLoop γ) = γ := funext fun k => by simp [reverseLoop]
  rwa [hγ, neg_neg] at h

/-- An edge of a polygon and the one following it on the next disc share their face. -/
theorem exists_slot_next {γ : ℤ → Fin m × Bool} {n : ℤ} {s : Σ i, Fin (D.sides i)}
    (hs : s ∈ D.slots γ n) : ∃ t ∈ D.slots γ (n + 1),
      D.edgeFace s.1 (γ n).2 s.2 = D.edgeFace t.1 (!(γ (n + 1)).2) t.2 := by
  obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := hs
  exact ⟨_, ⟨e (n + 1), ⟨e, he, rfl⟩, rfl⟩, he n⟩

/-- The disc of a slot. -/
theorem fst_eq_of_mem_slots {γ : ℤ → Fin m × Bool} {n : ℤ} {s : Σ i, Fin (D.sides i)}
    (hs : s ∈ D.slots γ n) : s.1 = (γ n).1 := by
  obtain ⟨j, -, rfl⟩ := hs
  rfl

/-- A partner of two edges of a polygon on the next disc. -/
theorem exists_partner_next (hD : D.IsPrime) {γ : ℤ → Fin m × Bool} (h : IsLoop γ) {n : ℤ}
    {c : D.Chord} (hf : ⟨c.disc, c.fst⟩ ∈ D.slots γ n) (hg : ⟨c.disc, c.snd⟩ ∈ D.slots γ n) :
    ∃ d : D.Chord, d.disc = (γ (n + 1)).1 ∧ Partner c (γ n).2 d (!(γ (n + 1)).2) ∧
      ⟨d.disc, d.fst⟩ ∈ D.slots γ (n + 1) ∧ ⟨d.disc, d.snd⟩ ∈ D.slots γ (n + 1) := by
  obtain ⟨i, f, g, hne⟩ := c
  obtain ⟨_, ⟨e, he, rfl⟩, hs⟩ := hf
  obtain ⟨hi, hs⟩ := Sigma.mk.inj_iff.1 hs
  subst hi
  obtain rfl := eq_of_heq hs
  obtain ⟨_, ⟨e', he', rfl⟩, hs'⟩ := hg
  obtain rfl := sigma_mk_injective hs'
  refine ⟨⟨(γ (n + 1)).1, e (n + 1), e' (n + 1), fun h' => hne (congrFun (he.ext hD he' h') n)⟩,
    rfl, ⟨fun h' => h.2 n h'.symm, he n, he' n⟩, ⟨_, ⟨e, he, rfl⟩, rfl⟩, ⟨_, ⟨e', he', rfl⟩, rfl⟩⟩

/-- Two edges of a polygon make a chord of the greatest set. -/
theorem mk_mem_chords_of_polygon (hD : D.IsPrime) {γ : ℤ → Fin m × Bool} (h : IsLoop γ) {n : ℤ}
    {c : D.Chord} (hf : ⟨c.disc, c.fst⟩ ∈ D.slots γ n) (hg : ⟨c.disc, c.snd⟩ ∈ D.slots γ n) :
    c ∈ D.chords := by
  refine IsPartnerClosed.subset_chords (S := {c : D.Chord | ∃ n, ⟨c.disc, c.fst⟩ ∈ D.slots γ n ∧
    ⟨c.disc, c.snd⟩ ∈ D.slots γ n}) ?_ ⟨n, hf, hg⟩
  rintro c ⟨n, hf, hg⟩ b
  by_cases hb : b = (γ n).2
  · obtain ⟨d, -, hd, h1, h2⟩ := exists_partner_next hD h hf hg
    exact ⟨d, ⟨_, h1, h2⟩, _, hb ▸ hd⟩
  · rw [← neg_neg n, ← slots_reverseLoop] at hf hg
    obtain ⟨d, -, hd, h1, h2⟩ := exists_partner_next hD h.reverse hf hg
    rw [slots_reverseLoop] at h1 h2
    refine ⟨d, ⟨_, h1, h2⟩, !(reverseLoop γ (-n + 1)).2, ?_⟩
    have : b = (reverseLoop γ (-n)).2 := by
      simp only [reverseLoop, neg_neg]
      revert hb
      cases b <;> cases (γ n).2 <;> simp
    exact this ▸ hd

/-- A property kept along two loops while they agree makes their polygons agree. -/
private theorem slots_subset_of_step {γ δ : ℤ → Fin m × Bool}
    {R : ℤ → Prop} (step : ∀ k, γ k = δ k → R k → γ (k + 1) = δ (k + 1) ∧ R (k + 1))
    (back : ∀ k, γ k = δ k → R k → γ (k - 1) = δ (k - 1) ∧ R (k - 1))
    {n : ℤ} (h : γ n = δ n) (hR : R n) : D.slots γ n = D.slots δ n := by
  have hall : ∀ k, γ k = δ k ∧ R k := fun k =>
    Int.inductionOn' (motive := fun k => γ k = δ k ∧ R k) k n ⟨h, hR⟩
      (fun k _ ih => step k ih.1 ih.2) fun k _ ih => back k ih.1 ih.2
  obtain rfl : γ = δ := funext fun k => (hall k).1
  rfl

/-- **The next side is the only one on three faces of a polygon.** -/
theorem next_eq_of_faces (hX : IsPared P) (hD : D.IsPrime) {γ : ℤ → Fin m × Bool} (h : IsLoop γ)
    {n : ℤ} {w : Fin m × Bool} (hw : w ≠ γ n) {S : Set (Σ i, Fin (D.sides i))}
    (hS : S ⊆ D.slots γ n) (hS3 : 3 ≤ S.ncard)
    (hF : ∀ s ∈ S, ∃ j, D.edgeFace s.1 (γ n).2 s.2 = D.edgeFace w.1 w.2 j) :
    w = ((γ (n + 1)).1, !(γ (n + 1)).2) := by
  by_contra hne
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hS3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.1 hT
  let s : Fin 3 → Σ i, Fin (D.sides i) := ![a, b, c]
  have hsS : ∀ k, s k ∈ S := fun k => hTS (by fin_cases k <;> simp [s])
  have hsi : Function.Injective s := fun k l hkl => by
    fin_cases k <;> fin_cases l <;> first
      | rfl
      | (exfalso; simp [s] at hkl; first
          | exact hab hkl | exact hab hkl.symm | exact hac hkl | exact hac hkl.symm
          | exact hbc hkl | exact hbc hkl.symm)
  have hex : ∀ k, ∃ j : Fin (D.sides (γ n).1), s k = ⟨_, j⟩ := fun k => by
    obtain ⟨j, -, hj⟩ := hS (hsS k)
    exact ⟨j, hj.symm⟩
  choose j hj using hex
  choose jw hjw using fun k => hF _ (hsS k)
  choose t ht hjt using fun k => exists_slot_next (hS (hsS k))
  have hex' : ∀ k, ∃ j : Fin (D.sides (γ (n + 1)).1), t k = ⟨_, j⟩ := fun k => by
    obtain ⟨j, -, hj⟩ := ht k
    exact ⟨j, hj.symm⟩
  choose jt hjt' using hex'
  let w3 : Fin 3 → Fin m × Bool := ![γ n, ((γ (n + 1)).1, !(γ (n + 1)).2), w]
  let J : ∀ a, Fin 3 → Fin (D.sides (w3 a).1) :=
    Fin.cons (α := fun a => Fin 3 → Fin (D.sides (w3 a).1)) j
      (Fin.cons (α := fun a => Fin 3 → Fin (D.sides (w3 a.succ).1)) jt
        (Fin.cons (α := fun a => Fin 3 → Fin (D.sides (w3 a.succ.succ).1)) jw finZeroElim))
  refine false_of_three_sides hX (w := w3) ?_ J
    (F := fun k => D.edgeFace (γ n).1 (γ n).2 (j k)) ?_ fun a k => ?_
  · intro u v huv
    fin_cases u <;> fin_cases v <;> first
      | rfl
      | (exfalso; simp [w3] at huv; first
          | exact hw huv | exact hw huv.symm | exact hne huv | exact hne huv.symm
          | exact h.2 n huv | exact h.2 n huv.symm)
  · intro k l hkl
    exact hsi (by rw [hj k, hj l, hD.edgeFace_injective _ _ hkl])
  · have h1 := hjt k
    have h2 := hjw k
    rw [hj k] at h1 h2
    rw [hjt' k] at h1
    fin_cases a
    exacts [rfl, h1.symm, h2.symm]

/-- Loops agree once they share three edges of a polygon and the side after it. -/
private theorem step_of_three (hX : IsPared P) (hD : D.IsPrime) {γ δ : ℤ → Fin m × Bool}
    (hγ : IsLoop γ) (hδ : IsLoop δ) {k : ℤ} (h : γ k = δ k)
    (hR : 3 ≤ (D.slots γ k ∩ D.slots δ k).ncard) :
    γ (k + 1) = δ (k + 1) ∧ 3 ≤ (D.slots γ (k + 1) ∩ D.slots δ (k + 1)).ncard := by
  classical
  choose t ht hts using fun s (hs : s ∈ D.slots γ k ∩ D.slots δ k) => exists_slot_next hs.1
  choose t' ht' hts' using fun s (hs : s ∈ D.slots γ k ∩ D.slots δ k) => exists_slot_next hs.2
  have hw := next_eq_of_faces hX hD hγ (n := k) (w := ((δ (k + 1)).1, !(δ (k + 1)).2))
    (h ▸ hδ.2 k) inter_subset_left hR fun s hs => by
      obtain ⟨j, -, hj⟩ := ht' s hs
      have := hts' s hs
      rw [← hj, ← h] at this
      exact ⟨j, this⟩
  have heq : γ (k + 1) = δ (k + 1) := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
    exact Prod.ext h1.symm (Bool.not_inj h2).symm
  refine ⟨heq, hR.trans (ncard_le_ncard_of_injOn (fun s => if hs : s ∈ _ then t s hs else s)
    (fun s hs => ?_) (fun s hs s' hs' he => ?_))⟩
  · rw [dif_pos hs]
    refine ⟨ht s hs, ?_⟩
    have h1 := hts s hs
    have h2 := hts' s hs
    rw [h] at h1
    obtain ⟨j, -, hj⟩ := ht s hs
    obtain ⟨j', hj'm, hj'⟩ := ht' s hs
    rw [← hj] at h1 ⊢
    rw [← hj'] at h2
    have hd : (γ (k + 1)).1 = (δ (k + 1)).1 := congrArg Prod.fst heq
    have hb : (γ (k + 1)).2 = (δ (k + 1)).2 := congrArg Prod.snd heq
    rw [hb] at h1
    generalize (γ (k + 1)).1 = i at hd j h1 ⊢
    subst hd
    obtain rfl := hD.edgeFace_injective _ _ (h1.symm.trans h2)
    exact ⟨j, hj'm, rfl⟩
  · simp only [dif_pos hs, dif_pos hs'] at he
    have h1 := hts s hs
    have h2 := hts s' hs'
    rw [he] at h1
    obtain ⟨i, j⟩ := s
    obtain ⟨i', j'⟩ := s'
    obtain rfl : i = (γ k).1 := fst_eq_of_mem_slots hs.1
    obtain rfl : i' = (γ k).1 := fst_eq_of_mem_slots hs'.1
    exact congrArg (Sigma.mk (γ k).1) (hD.edgeFace_injective _ _ (h1.trans h2.symm))

/-- Loops agreeing one step on agree one step back when reversed. -/
private theorem back_of_reverse {γ δ : ℤ → Fin m × Bool} {k : ℤ}
    (h : reverseLoop γ (-k + 1) = reverseLoop δ (-k + 1)) : γ (k - 1) = δ (k - 1) := by
  simp only [reverseLoop, Prod.ext_iff, Bool.not_inj_iff] at h
  rw [show -(-k + 1) = k - 1 by ring] at h
  exact Prod.ext h.1 h.2

/-- Slots of a polygon by sequences of slots. -/
theorem mem_slots_iff {γ : ℤ → Fin m × Bool} {n : ℤ} {s : Σ i, Fin (D.sides i)} :
    s ∈ D.slots γ n ↔ ∃ f : ℤ → Σ i, Fin (D.sides i), f n = s ∧ (∀ k, (f k).1 = (γ k).1) ∧
      ∀ k, D.edgeFace (f k).1 (γ k).2 (f k).2 =
        D.edgeFace (f (k + 1)).1 (!(γ (k + 1)).2) (f (k + 1)).2 := by
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨fun k => ⟨_, e k⟩, rfl, fun _ => rfl, he⟩
  · rintro ⟨f, rfl, hf, hface⟩
    have key : ∀ t : Σ i, Fin (D.sides i), ∀ i, t.1 = i → ∃ j : Fin (D.sides i), t = ⟨i, j⟩ := by
      rintro ⟨i, j⟩ _ rfl
      exact ⟨j, rfl⟩
    have hex : ∀ k, ∃ j : Fin (D.sides (γ k).1), f k = ⟨(γ k).1, j⟩ := fun k => key _ _ (hf k)
    choose e he using hex
    refine ⟨e n, ⟨e, fun k => ?_, rfl⟩, (he n).symm⟩
    have := hface k
    rwa [he k, he (k + 1)] at this

/-- The polygons of a shifted loop. -/
theorem slots_shift (γ : ℤ → Fin m × Bool) (d n : ℤ) :
    D.slots (fun k => γ (k + d)) n = D.slots γ (n + d) := by
  ext s
  simp only [mem_slots_iff]
  constructor
  · rintro ⟨f, hf, h1, h2⟩
    refine ⟨fun k => f (k - d), by simpa using hf, fun k => ?_, fun k => ?_⟩
    · simpa using h1 (k - d)
    · have := h2 (k - d)
      rw [show k - d + 1 = k + 1 - d by ring] at this
      simpa using this
  · rintro ⟨f, hf, h1, h2⟩
    refine ⟨fun k => f (k + d), by simpa using hf, fun k => h1 _, fun k => ?_⟩
    have := h2 (k + d)
    rwa [show k + d + 1 = k + 1 + d by ring] at this

/-- A shifted loop is a loop. -/
theorem IsLoop.shift {γ : ℤ → Fin m × Bool} (h : IsLoop γ) (d : ℤ) :
    IsLoop fun k => γ (k + d) := by
  obtain ⟨⟨p, hp, hper⟩, hne⟩ := h
  refine ⟨⟨p, hp, fun k => ?_⟩, fun k => ?_⟩
  · simp only [add_right_comm k (p : ℤ) d, hper (k + d)]
  · simpa only [add_right_comm k 1 d] using hne (k + d)

/-- A loop through a disc can be shifted and turned to any step through it. -/
private theorem exists_aligned {γ δ : ℤ → Fin m × Bool} (hδ : IsLoop δ) {n n' : ℤ}
    (hd : (γ n).1 = (δ n').1) :
    ∃ δ' : ℤ → Fin m × Bool, IsLoop δ' ∧ δ' n = γ n ∧ D.slots δ' n = D.slots δ n' := by
  by_cases hb : (δ n').2 = (γ n).2
  · refine ⟨_, hδ.shift (n' - n), ?_, ?_⟩
    · simp only [add_sub_cancel]
      exact Prod.ext hd.symm hb
    · rw [slots_shift, add_sub_cancel]
  · refine ⟨_, hδ.reverse.shift (-n' - n), ?_, ?_⟩
    · simp only [add_sub_cancel, reverseLoop, neg_neg]
      refine Prod.ext hd.symm ?_
      revert hb
      cases (δ n').2 <;> cases (γ n).2 <;> simp
    · rw [slots_shift, add_sub_cancel, slots_reverseLoop, neg_neg]

/-- **Polygons that share three edges are one.** -/
theorem slots_eq_of_three (hX : IsPared P) (hD : D.IsPrime) {γ δ : ℤ → Fin m × Bool}
    (hγ : IsLoop γ) (hδ : IsLoop δ) {n n' : ℤ} (h3 : 3 ≤ (D.slots γ n ∩ D.slots δ n').ncard) :
    D.slots γ n = D.slots δ n' := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt h3)
  obtain ⟨δ', hδ', he, hs'⟩ := exists_aligned (D := D) hδ (n' := n')
    ((fst_eq_of_mem_slots hs.1).symm.trans (fst_eq_of_mem_slots hs.2))
  rw [← hs'] at h3 ⊢
  refine slots_subset_of_step (R := fun k => 3 ≤ (D.slots γ k ∩ D.slots δ' k).ncard)
    (fun k hk hR => step_of_three hX hD hγ hδ' hk hR) (fun k hk hR => ?_) he.symm h3
  obtain ⟨h1, h2⟩ := step_of_three hX hD hγ.reverse hδ'.reverse (k := -k)
    (by simp [reverseLoop, hk]) (by simpa [slots_reverseLoop] using hR)
  refine ⟨back_of_reverse h1, ?_⟩
  rwa [slots_reverseLoop, slots_reverseLoop, show -(-k + 1) = k - 1 by ring] at h2

variable (D) in
/-- Every chord joined to `c` has one partner side on each side. -/
def Pure (c : D.Chord) : Prop :=
  ∀ d, D.Joined c d → ∀ b, (partners d b).Subsingleton

/-- A partner of a pure chord is pure. -/
theorem Pure.of_partner {c d : D.Chord} (h : D.Pure c) (hc : c ∈ D.chords) (hd : d ∈ D.chords)
    {b b' : Bool} (hp : Partner c b d b') : D.Pure d := fun e he =>
  h e (.trans _ _ _ (.rel _ _ ⟨hc, hd, Or.inr ⟨b, b', hp⟩⟩) he)

/-- Loops agree one step on when they share a pure chord. -/
private theorem step_of_pure (hD : D.IsPrime) {γ δ : ℤ → Fin m × Bool} (hγ : IsLoop γ)
    (hδ : IsLoop δ) {k : ℤ} (h : γ k = δ k) {c : D.Chord} (hc : D.Pure c)
    (h1 : ⟨c.disc, c.fst⟩ ∈ D.slots γ k ∩ D.slots δ k)
    (h2 : ⟨c.disc, c.snd⟩ ∈ D.slots γ k ∩ D.slots δ k) :
    γ (k + 1) = δ (k + 1) ∧ ∃ d : D.Chord, D.Pure d ∧
      ⟨d.disc, d.fst⟩ ∈ D.slots γ (k + 1) ∩ D.slots δ (k + 1) ∧
      ⟨d.disc, d.snd⟩ ∈ D.slots γ (k + 1) ∩ D.slots δ (k + 1) := by
  have hcc := mk_mem_chords_of_polygon hD hγ h1.1 h2.1
  obtain ⟨d, hdd, hp, hf, hg⟩ := exists_partner_next hD hγ h1.1 h2.1
  obtain ⟨d', hdd', hp', hf', hg'⟩ := exists_partner_next hD hδ h1.2 h2.2
  rw [← h] at hp'
  have hdc := mk_mem_chords_of_polygon hD hγ hf hg
  obtain ⟨rfl, hv⟩ := hp.eq_of_subsingleton hD (hc c (.refl c) _) hdc
    (mk_mem_chords_of_polygon hD hδ hf' hg') hp'
  exact ⟨Prod.ext (hdd.symm.trans hdd') (Bool.not_inj hv), d, hc.of_partner hcc hdc hp,
    ⟨hf, hf'⟩, ⟨hg, hg'⟩⟩

/-- **Polygons that share a pure chord are one.** -/
theorem slots_eq_of_pure (hD : D.IsPrime) {γ δ : ℤ → Fin m × Bool} (hγ : IsLoop γ) (hδ : IsLoop δ)
    {n n' : ℤ} {c : D.Chord} (hc : D.Pure c) (h1 : ⟨c.disc, c.fst⟩ ∈ D.slots γ n ∩ D.slots δ n')
    (h2 : ⟨c.disc, c.snd⟩ ∈ D.slots γ n ∩ D.slots δ n') : D.slots γ n = D.slots δ n' := by
  obtain ⟨δ', hδ', he, hs'⟩ := exists_aligned (D := D) hδ (n' := n')
    ((fst_eq_of_mem_slots h1.1).symm.trans (fst_eq_of_mem_slots h1.2))
  rw [← hs'] at h1 h2 ⊢
  refine slots_subset_of_step (R := fun k => ∃ d : D.Chord, D.Pure d ∧
      ⟨d.disc, d.fst⟩ ∈ D.slots γ k ∩ D.slots δ' k ∧ ⟨d.disc, d.snd⟩ ∈ D.slots γ k ∩ D.slots δ' k)
    (fun k hk ⟨d, hd, h1, h2⟩ => step_of_pure hD hγ hδ' hk hd h1 h2)
    (fun k hk ⟨d, hd, h1, h2⟩ => ?_) he.symm ⟨c, hc, h1, h2⟩
  obtain ⟨e1, d', hd', g1, g2⟩ := step_of_pure hD hγ.reverse hδ'.reverse (k := -k)
    (by simp [reverseLoop, hk]) hd (by simpa [slots_reverseLoop] using h1)
    (by simpa [slots_reverseLoop] using h2)
  refine ⟨back_of_reverse e1, d', hd', ?_⟩
  rw [slots_reverseLoop, slots_reverseLoop, show -(-k + 1) = k - 1 by ring] at g1 g2
  exact ⟨g1, g2⟩

end SkeinStructure.Guts.DiscSystem

end
