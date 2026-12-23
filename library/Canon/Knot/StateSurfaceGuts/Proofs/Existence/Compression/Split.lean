/-
A ball split along the two new discs of a compression.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Band
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Join

/-!
# The ball split along a bigon

The slabs of the two new discs cut the ball into a middle part beside the old disc and two parts
beyond them, each a ball, with known traces on the sphere.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.middleRegion`, `SkeinStructure.Guts.DiscSystem.outerRegion`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit`: such a split.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_isBigonSplit`.
-/

open Set Metric Topology Filter TopManifold BallCut
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

/-- The part of the plane between the two bands. -/
def middleRegion (ε : ℝ) : Set ℂ :=
  {w | ‖w‖ ≤ 2 ∧ 1 / 4 ≤ bandLevel ε w ∧ 1 / 4 ≤ bandLevel ε (-w)}

/-- The part of the plane beyond the upper band. -/
def outerRegion (ε : ℝ) : Set ℂ :=
  {w | ‖w‖ ≤ 2 ∧ bandLevel ε w ≤ -1 / 4}

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The slabs `s` and `s'` of two new discs inside the ball at the side `b` of the disc `i`, with
the middle part `M` and the outer parts `O` and `O'`, over the straightened sphere `τ`. -/
structure IsBigonSplit (D : DiscSystem P m) (i : Fin m) (b : Bool) (j j' : Fin (D.sides i))
    (ε : ℝ) (τ : ℂ → X) (s s' : closedBall (0 : ℂ) 1 × ℝ → X) (M O O' : Set X) : Prop where
  isOpenEmbedding_fst : IsOpenEmbedding s
  isOpenEmbedding_snd : IsOpenEmbedding s'
  range_fst : range s ⊆ connectedComponentIn D.cut (D.side i b 0) \ ⋃ l, ⋃ c, range (D.side l c)
  range_snd : range s' ⊆ connectedComponentIn D.cut (D.side i b 0) \ ⋃ l, ⋃ c, range (D.side l c)
  disjoint_range : Disjoint (range s) (range s')
  avoid : ∃ r > 1, ∀ l, Disjoint (range s) (D.slab l '' (univ ×ˢ Icc (-r) r)) ∧
    Disjoint (range s') (D.slab l '' (univ ×ˢ Icc (-r) r))
  boundary_fst : ∀ p, s p ∈ boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1
  boundary_snd : ∀ p, s' p ∈ boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1
  mem_fst : ∀ p, s p ∈ P ↔ ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ edgeSteps j j').im
  mem_snd : ∀ p, s' p ∈ P ↔ ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ edgeSteps j' j).im
  rim_fst : ∀ p, ‖(p.1 : ℂ)‖ = 1 → ∃ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
    s p = τ (turnedCurve ε (edgeSteps j j') (p.1, u)) ∧
      (p.2 ∈ Icc (-1 : ℝ) 1 → u = height (!b) * p.2 / 4)
  rim_snd : ∀ p, ‖(p.1 : ℂ)‖ = 1 → ∃ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
    s' p = τ (-turnedCurve ε (edgeSteps j' j) (p.1, u)) ∧
      (p.2 ∈ Icc (-1 : ℝ) 1 → u = height (!b) * p.2 / 4)
  split : connectedComponentIn D.cut (D.side i b 0) \
    (s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∪ s' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) = M ∪ O ∪ O'
  disjoint_fst : Disjoint M O
  disjoint_snd : Disjoint M O'
  disjoint_outer : Disjoint O O'
  ball_middle : Nonempty (M ≃ₜ closedBall (0 : ℂ × ℝ) 1)
  ball_fst : Nonempty (O ≃ₜ closedBall (0 : ℂ × ℝ) 1)
  ball_snd : Nonempty (O' ≃ₜ closedBall (0 : ℂ × ℝ) 1)
  side_fst : ∀ z, s (z, height (!b)) ∈ M ∧ s (z, height b) ∈ O
  side_snd : ∀ z, s' (z, height (!b)) ∈ M ∧ s' (z, height b) ∈ O'
  side_subset : range (D.side i b) ⊆ M
  sphere_middle : M ∩ (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) =
    range (D.side i b) ∪ τ '' middleRegion ε
  sphere_fst : O ∩ (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) = τ '' outerRegion ε
  sphere_snd : O' ∩ (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) =
    (fun w => τ (-w)) '' outerRegion ε

/-- A slab disjoint from a closed set stays disjoint from it when it is made slightly thicker. -/
theorem exists_squeeze {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace Y]
    {f : Z × ℝ → Y} (hf : Continuous f) {K : Set Y} (hK : IsClosed K)
    (h : Disjoint K (f '' (univ ×ˢ Icc (-1) 1))) :
    ∃ δ > 0, ∀ r ≤ 1 + δ, Disjoint K (f '' (univ ×ˢ Icc (-r) r)) := by
  obtain ⟨U, V, -, hV, hU, hIV, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Z))
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (hK.isOpen_compl.preimage hf)
    (fun p hp hpK => disjoint_left.1 h hpK (mem_image_of_mem f hp))
  obtain ⟨δ, hδ, hball⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_thickening_subset_open
    hV hIV
  refine ⟨δ / 2, by linarith, fun r hr => disjoint_left.2 ?_⟩
  rintro _ hy ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
  refine hUV (show (z, t) ∈ U ×ˢ V from ⟨hU (mem_univ z), hball ?_⟩) hy
  rw [mem_thickening_iff]
  refine ⟨projIcc (-1) 1 (by norm_num) t, (projIcc (-1 : ℝ) 1 (by norm_num) t).2, ?_⟩
  rw [Real.dist_eq, coe_projIcc, abs_lt]
  constructor <;> rcases max_cases (-1 : ℝ) (min 1 t) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
    rcases min_cases (1 : ℝ) t with ⟨e', _⟩ | ⟨e', _⟩ <;>
    linarith [ht.1, ht.2]

variable [T2Space X] {D : DiscSystem P m}

/-- The ball beside a bigon splits along the two new discs. -/
theorem exists_isBigonSplit (hX : IsPared P) {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)}
    (hne : j ≠ j') (hface : D.edgeFace i b j = D.edgeFace i b j') {c ε : ℝ} {τ : ℂ → X}
    (h : IsBigonDisc D i b j j' c ε τ) :
    ∃ s s' M O O', IsBigonSplit D i b j j' ε τ s s' M O O' := by
  have hM := hX.isManifold
  have hε := h.pos
  have h' := h.neg hne hface
  set B := connectedComponentIn D.cut (D.side i b 0) with hBdef
  set SD : Set X := ⋃ l, ⋃ c, range (D.side l c) with hSD
  have hB : IsBallPair (ℂ × ℝ) B (boundary 3 X ∪ SD) :=
    isBallPair_component hM (range_side_subset_cut i b ⟨0, rfl⟩)
  have hball : ∀ {w : ℂ}, bandLevel ε w ≤ 1 / 2 → w ∈ closedBall (0 : ℂ) 2 := fun hw =>
    mem_closedBall_zero_iff.2 (norm_lt_two_of_bandLevel_le hε hw).1.le
  have hball' : ∀ {w : ℂ}, bandLevel ε w ≤ 1 / 2 → -w ∈ closedBall (0 : ℂ) 2 := fun hw => by
    simpa using hball hw
  have hintB : ∀ w : ℂ, bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2) → τ w ∈ interior B := fun w hw =>
    mem_interior_component hM (h.mapsTo (hball hw.2)).1 (h.notMem_sides hw)
  obtain ⟨s₁, A₁, A₂, hs₁, hr₁, hb₁, hP₁, hrim₁, hcl₁, hclB₁, hsp₁, hd₁, hA₁, hA₂, hu₁, hl₁,
    hside₁⟩ := h.exists_bandSlab hne hX hB hintB subset_rfl
  -- the part below the first band
  have hA₁B : A₁ ⊆ B ∧ A₂ ⊆ B := ⟨fun x hx => (hsp₁.symm.subset (Or.inl hx)).1,
    fun x hx => (hsp₁.symm.subset (Or.inr hx)).1⟩
  set K₁ := s₁ '' (univ ×ˢ Icc (-1 : ℝ) 1) with hK₁
  have hK₁c : IsClosed K₁ := ((isCompact_univ.prod isCompact_Icc).image s₁.continuous).isClosed
  have hlevne : ∀ w : ℂ, bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2) → τ (-w) ∉ range s₁ := by
    rintro w hw ⟨p, hp⟩
    have hn : ‖(p.1 : ℂ)‖ = 1 := (hb₁ p).1 (hp ▸ (h.mapsTo (hball' hw.2)).2.resolve_right
      (h'.notMem_sides hw))
    rw [hrim₁ p hn] at hp
    have hs := abs_lt.1 (abs_squeeze_lt one_lt_two p.2)
    have hmem : ((p.1 : ℂ), squeeze 2 p.2 / 4) ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-1 / 2) (1 / 2) :=
      ⟨mem_sphere_zero_iff_norm.2 hn, by linarith, by linarith⟩
    obtain ⟨hd, hεd⟩ := h.small' hne
    have hlv := bandLevel_turnedCurve hd hε hεd hmem
    have hle : bandLevel ε (turnedCurve ε (edgeSteps j j') (p.1, squeeze 2 p.2 / 4)) ≤ 1 / 2 :=
      hlv ▸ hmem.2.2
    have := h.injOn (hball hle) (hball' hw.2) hp
    rw [this] at hle
    linarith [half_le_bandLevel_neg hε hw.2]
  have hlow : τ '' {w | ‖w‖ ≤ 2 ∧ 1 / 4 ≤ bandLevel ε w} ⊆ A₁ := by
    refine (hside₁ _ ?_ (fun w hw => mem_closedBall_zero_iff.2 hw.1)
      (image_subset_iff.2 fun w hw => (h.mapsTo (mem_closedBall_zero_iff.2 hw.1)).1)).1
      (fun w hw => hw.2) ?_
    · exact isPreconnected_le_bandLevel hε (by constructor <;> norm_num)
    · refine ⟨(bandRadius (1 / 4) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
      all_goals
        try rw [bandLevel]
        norm_num [bandRadius, bandHeight]
      all_goals
        have : (25 / 16 : ℝ) / ε ≥ 7 / 16 := by
          rw [ge_iff_le, le_div_iff₀ hε]
          have := h.small
          have : (1 : ℝ) ≤ D.sides i := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 j.pos.ne')
          nlinarith
        linarith
  have hintA : ∀ w : ℂ, bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2) → τ (-w) ∈ interior A₁ := by
    intro w hw
    have hmem : τ (-w) ∈ A₁ := hlow ⟨-w, ⟨mem_closedBall_zero_iff.1 (hball' hw.2), by
      linarith [half_le_bandLevel_neg hε hw.2]⟩, rfl⟩
    have hint := mem_interior_component hM (h.mapsTo (hball' hw.2)).1 (h'.notMem_sides hw)
    refine mem_interior.2 ⟨interior B ∩ K₁ᶜ ∩ A₂ᶜ, ?_, ((isOpen_interior.inter hK₁c.isOpen_compl
      ).inter hA₂.isClosed.isOpen_compl), ⟨hint, ?_⟩, fun h2 => disjoint_left.1 hd₁ hmem h2⟩
    · rintro x ⟨⟨hxB, hxK⟩, hx2⟩
      refine (hsp₁.subset ⟨interior_subset hxB, fun hx => hxK ?_⟩).resolve_right hx2
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩, rfl⟩
    · exact fun hx => hlevne w hw (image_subset_range _ _ hx)
  obtain ⟨s₂, A₃, A₄, hs₂, hr₂, hb₂, hP₂, hrim₂, hcl₂, hclA₂, hsp₂, hd₂, hA₃, hA₄, hu₂, hl₂,
    hside₂⟩ := h'.exists_bandSlab hne.symm hX hA₁ hintA hA₁B.1
  have hA₃A : A₃ ⊆ A₁ ∧ A₄ ⊆ A₁ := ⟨fun x hx => (hsp₂.symm.subset (Or.inl hx)).1,
    fun x hx => (hsp₂.symm.subset (Or.inr hx)).1⟩
  -- squeezes
  have hsq : ∀ (s : C(closedBall (0 : ℂ) 1 × ℝ, X)) (K : Set X),
      (∀ x ∈ closure (range s), x ∉ K) → ∀ x ∈ range s, x ∉ K :=
    fun s K hK x hx => hK x (subset_closure hx)
  have havoid : ∀ (s : C(closedBall (0 : ℂ) 1 × ℝ, X)) (A TA : Set X) (f : ℂ → X),
      closure (range s) ⊆ A → A ⊆ B →
      closure (range s) ∩ TA ⊆ f '' {w | bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2)} →
      (boundary 3 X ∪ SD ⊆ TA) → (∀ w, bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2) → f w ∉ SD) →
      ∀ l, Disjoint (closure (range s)) (D.slab l '' (univ ×ˢ Icc (-1) 1)) := by
    intro s A TA f hsA hAB hsT hT hf l
    refine disjoint_left.2 fun x hx hxl => ?_
    obtain ⟨c', z, hz⟩ := exists_side_eq_of_mem (connectedComponentIn_subset _ _ (hAB (hsA hx))) hxl
    have hxS : x ∈ SD := mem_iUnion₂.2 ⟨l, c', z, hz⟩
    obtain ⟨w, hw, rfl⟩ := hsT ⟨hx, hT (Or.inr hxS)⟩
    exact hf w hw hxS
  have hav₁ := havoid s₁ B _ τ hclB₁ subset_rfl hcl₁ subset_rfl fun w hw => h.notMem_sides hw
  have hav₂ := havoid s₂ A₁ _ (fun w => τ (-w)) hclA₂ hA₁B.1 hcl₂ subset_union_left
    fun w hw => h'.notMem_sides hw
  have hav₁₂ : Disjoint (closure (range s₂)) K₁ := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have hxA := hclA₂ hx
    rcases eq_or_ne t 1 with rfl | ht1
    · obtain ⟨w, hw, hwx⟩ := hcl₂ ⟨hx, Or.inr ⟨(z, 1), rfl, rfl⟩⟩
      exact hlevne w hw ⟨(z, 1), hwx.symm⟩
    rcases eq_or_ne t (-1) with rfl | ht2
    · exact disjoint_left.1 hd₁ hxA (hl₁ ⟨(z, -1), rfl, rfl⟩)
    · exact (hsp₁.symm.subset (Or.inl hxA)).2
        ⟨(z, t), ⟨lt_of_le_of_ne ht.1 ht2.symm, lt_of_le_of_ne ht.2 ht1⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_squeeze s₁.continuous isClosed_closure hav₁₂
  have hex : ∀ l : Fin m, ∃ δ > 0, ∀ r ≤ 1 + δ,
      Disjoint (closure (range s₁) ∪ closure (range s₂)) (D.slab l '' (univ ×ˢ Icc (-r) r)) :=
    fun l => exists_squeeze (D.isOpenEmbedding_slab l).continuous
      (isClosed_closure.union isClosed_closure) (disjoint_union_left.2 ⟨hav₁ l, hav₂ l⟩)
  choose δ hδ hδ' using hex
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ l, η ≤ δ l := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun l => hm.elim l⟩
    · obtain ⟨l₀, hl₀⟩ := Finite.exists_min δ
      exact ⟨δ l₀, hδ l₀, hl₀⟩
  set r := 1 + min δ₀ η with hr
  have hr1 : 1 < r := by have := lt_min hδ₀ hη0; linarith
  set σ := height (!b) with hσ
  have hσ1 : σ * σ = 1 := by cases b <;> simp [σ, height]
  -- the new slabs
  let q : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 × ℝ := fun p =>
    (p.1, squeeze r (σ * p.2))
  have hq : IsOpenEmbedding q := IsOpenEmbedding.id.prodMap
    ((isOpenEmbedding_squeeze hr1).comp
      (Homeomorph.mulLeft₀ σ (left_ne_zero_of_mul (hσ1.symm ▸ one_ne_zero))).isOpenEmbedding)
  have hqr : ∀ p, (q p).2 ∈ Icc (-r) r := fun p => by
    have := abs_lt.1 (abs_squeeze_lt hr1 (σ * p.2))
    exact ⟨this.1.le, this.2.le⟩
  have hσabs : ∀ t : ℝ, |σ * t| = |t| := fun t => by
    rw [abs_mul, show |σ| = 1 by cases b <;> simp [σ, height], one_mul]
  have hqI : ∀ t : ℝ, q '' {p | p.2 = t ∧ |t| ≤ 1} = {p | p.2 = σ * t ∧ |t| ≤ 1} := by
    intro t
    ext p
    constructor
    · rintro ⟨p, ⟨hp, ht⟩, rfl⟩
      exact ⟨by simp [q, hp, squeeze_of_abs_le ((hσabs t).trans_le ht)], ht⟩
    · rintro ⟨hp, ht⟩
      refine ⟨(p.1, t), ⟨rfl, ht⟩, Prod.ext rfl ?_⟩
      simp [q, squeeze_of_abs_le ((hσabs t).trans_le ht), hp]
  have hqO : q '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : |p.2| < 1 := abs_lt.2 hp
      simp only [q, mem_ofPred_eq, squeeze_of_abs_le ((hσabs p.2).trans_le hp'.le)]
      exact abs_lt.1 (by rwa [hσabs])
    · intro hp
      have hp' : |p.2| < 1 := abs_lt.2 hp
      refine ⟨(p.1, σ * p.2), mem_ofPred.2 (abs_lt.1 (by rwa [hσabs])), Prod.ext rfl ?_⟩
      simp only [q]
      rw [← mul_assoc, hσ1, one_mul, squeeze_of_abs_le hp'.le]
  have hqside : ∀ z : closedBall (0 : ℂ) 1, q (z, σ) = (z, 1) ∧ q (z, -σ) = (z, -1) := fun z => by
    simp [q, hσ1, squeeze_of_abs_le]
  have hnb : height b = -σ := by cases b <;> simp [σ, height]
  have hrim : ∀ (s : C(closedBall (0 : ℂ) 1 × ℝ, X)) (d : ℕ) (f : ℂ → X),
      (∀ p, ‖(p.1 : ℂ)‖ = 1 → s p = f (turnedCurve ε d (p.1, squeeze 2 p.2 / 4))) →
      ∀ p, ‖(p.1 : ℂ)‖ = 1 → ∃ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        s (q p) = f (turnedCurve ε d (p.1, u)) ∧ (p.2 ∈ Icc (-1 : ℝ) 1 → u = σ * p.2 / 4) := by
    intro s d f hs p hp
    refine ⟨squeeze 2 (q p).2 / 4, ?_, hs (q p) hp, fun ht => ?_⟩
    · have := abs_lt.1 (abs_squeeze_lt one_lt_two (q p).2)
      constructor <;> linarith
    · have ht' : |σ * p.2| ≤ 1 := (hσabs p.2).trans_le (abs_le.2 ht)
      simp only [q]
      rw [squeeze_of_abs_le ht', squeeze_of_abs_le ht']
  have hopen₁ : ∀ {w : ℂ}, bandLevel ε w ∈ Ioo (-1 / 4 : ℝ) (1 / 4) →
      τ w ∈ s₁ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∧ τ (-w) ∈ s₂ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    intro w hw
    have hw' : bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have ht : |4 * bandLevel ε w| < 1 := abs_lt.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have e : squeeze 2 (4 * bandLevel ε w) / 4 = bandLevel ε w := by
      rw [squeeze_of_abs_le ht.le]
      ring
    obtain ⟨hd, hεd⟩ := h.small' hne
    obtain ⟨hd', hεd'⟩ := h'.small' hne.symm
    obtain ⟨z, hz, ez⟩ := exists_turnedCurve_eq (d := edgeSteps j j') hd hε hεd hw'
    obtain ⟨z', hz', ez'⟩ := exists_turnedCurve_eq (d := edgeSteps j' j) hd' hε hεd' hw'
    refine ⟨⟨(⟨z, mem_closedBall_zero_iff.2 hz.le⟩, _), abs_lt.1 ht, ?_⟩,
      ⟨(⟨z', mem_closedBall_zero_iff.2 hz'.le⟩, _), abs_lt.1 ht, ?_⟩⟩
    · rw [hrim₁ _ hz, e, ez]
    · rw [hrim₂ _ hz', e, ez']
  -- the regions of the sphere
  have hmidc : IsPreconnected (middleRegion ε) :=
    isPreconnected_middle hε (by constructor <;> norm_num)
  have hquarter : bandLevel ε ((bandRadius (1 / 4) : ℂ) * Complex.I) = 1 / 4 ∧
      bandLevel ε ((bandRadius (-1 / 4) : ℂ) * Complex.I) = -1 / 4 := by
    have : (1 : ℝ) ≤ D.sides i := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 j.pos.ne')
    have hεs : 2 * ε ≤ 1 := by nlinarith [h.small]
    have hlevR : ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        bandLevel ε ((bandRadius s : ℂ) * Complex.I) = s := fun s hs => by
      have hR := bandRadius_mem hs
      have hn : ‖(bandRadius s : ℂ) * Complex.I‖ = bandRadius s := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hR.1])]
      refine le_antisymm ((bandLevel_le_iff hε).2 ⟨hn.le, ?_⟩)
        ((le_bandLevel_iff hε).2 (Or.inl hn.ge))
      simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      linarith [(bandHeight_mem hε hs).2, hR.1]
    exact ⟨hlevR _ (by constructor <;> norm_num), hlevR _ (by constructor <;> norm_num)⟩
  have hM₂ : τ '' middleRegion ε ⊆ A₁ := fun x ⟨w, hw, e⟩ => hlow ⟨w, ⟨hw.1, hw.2.1⟩, e⟩
  have hneg : ∀ Z : Set ℂ, (fun w => τ (-w)) '' (-Z) = τ '' Z := fun Z => by
    rw [← image_neg_eq_neg, image_image]
    simp
  have hA₃mid : τ '' middleRegion ε ⊆ A₃ := by
    rw [← hneg]
    refine (hside₂ (-middleRegion ε) ?_ ?_ (hneg _ ▸ hM₂)).1 (fun w hw => ?_) ?_
    · rw [← image_neg_eq_neg]
      exact hmidc.image _ continuousOn_neg
    · intro w hw
      exact mem_closedBall_zero_iff.2 (by simpa using hw.1)
    · exact le_of_le_of_eq hw.2.2 (by rw [neg_neg])
    · refine ⟨(bandRadius (1 / 4) : ℂ) * Complex.I, ?_, hquarter.1⟩
      refine ⟨?_, ?_, ?_⟩
      · norm_num [bandRadius]
      · linarith [half_le_bandLevel_neg hε (w := (bandRadius (1 / 4) : ℂ) * Complex.I)
          (by rw [hquarter.1]; norm_num)]
      · simp only [neg_neg]
        exact hquarter.1.ge
  have hOc : IsPreconnected (outerRegion ε) := by
    have : outerRegion ε = {w | bandLevel ε w ≤ -1 / 4} := Subset.antisymm (fun w hw => hw.2)
      fun w hw => ⟨mem_closedBall_zero_iff.1 (hball (le_trans hw (by norm_num))), hw⟩
    rw [this]
    exact (convex_bandLevel_le hε _).isPreconnected
  have hO : τ '' outerRegion ε ⊆ A₂ :=
    (hside₁ _ hOc (fun w hw => mem_closedBall_zero_iff.2 hw.1)
      (image_subset_iff.2 fun w hw => (h.mapsTo (mem_closedBall_zero_iff.2 hw.1)).1)).2
      (fun w hw => hw.2) ⟨(bandRadius (-1 / 4) : ℂ) * Complex.I,
        ⟨by norm_num [bandRadius], hquarter.2.le⟩, hquarter.2⟩
  have hO' : (fun w => τ (-w)) '' outerRegion ε ⊆ A₄ := by
    refine (hside₂ _ hOc (fun w hw => mem_closedBall_zero_iff.2 hw.1) ?_).2 (fun w hw => hw.2)
      ⟨(bandRadius (-1 / 4) : ℂ) * Complex.I,
        ⟨by norm_num [bandRadius], hquarter.2.le⟩, hquarter.2⟩
    rintro _ ⟨w, hw, rfl⟩
    refine hlow ⟨-w, ⟨by simpa using hw.1, ?_⟩, rfl⟩
    linarith [half_le_bandLevel_neg hε (le_trans hw.2 (by norm_num : (-1 : ℝ) / 4 ≤ 1 / 2))]
  have hdA : Disjoint A₃ A₂ := hd₁.mono_left hA₃A.1
  have hdA' : Disjoint A₄ A₂ := hd₁.mono_left hA₃A.2
  -- the side is in the middle
  have hsideB : range (D.side i b) ⊆ B := by
    rintro _ ⟨z, rfl⟩
    rw [hBdef, ← connectedComponentIn_side_eq i b z 0]
    exact mem_connectedComponentIn (range_side_subset_cut i b ⟨z, rfl⟩)
  have hsideM : range (D.side i b) ⊆ A₃ := by
    have hnot : ∀ x ∈ range (D.side i b), x ∉ range s₁ ∧ x ∉ range s₂ := fun x hx => by
      obtain ⟨z, rfl⟩ := hx
      have hK : D.side i b z ∈ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
        ⟨(z, height b), ⟨mem_univ _, by cases b <;> simp [height]⟩, rfl⟩
      exact ⟨fun h => disjoint_left.1 (hav₁ i) (subset_closure h) hK,
        fun h => disjoint_left.1 (hav₂ i) (subset_closure h) hK⟩
    have htwo : D.side i b (bigonRim D j j' 2) = τ 2 := by
      rw [h.collar 2 (by simp) (by simp)]
      simp [side]
    have h2M : (2 : ℂ) ∈ middleRegion ε := by
      refine ⟨by simp, ?_, ?_⟩ <;> refine le_max_of_le_left ?_ <;> norm_num
    have h2 := hA₃mid ⟨2, h2M, rfl⟩
    have h1 : range (D.side i b) ⊆ A₁ := subset_of_isPreconnected_union
      (isPreconnected_range_side i b) hA₁.isClosed hA₂.isClosed hd₁
      (fun x hx => hsp₁.subset ⟨hsideB hx, fun h => (hnot x hx).1 (image_subset_range _ _ h)⟩)
      ⟨_, ⟨_, rfl⟩, htwo ▸ hA₃A.1 h2⟩
    exact subset_of_isPreconnected_union (isPreconnected_range_side i b) hA₃.isClosed hA₄.isClosed
      hd₂ (fun x hx => hsp₂.subset ⟨h1 hx, fun h => (hnot x hx).2 (image_subset_range _ _ h)⟩)
      ⟨_, ⟨_, rfl⟩, htwo ▸ h2⟩
  -- the levels of the first slab
  have hcb : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have hlev₁ : s₁ '' {p | p.2 = 1} ⊆ A₃ := by
    refine subset_of_isPreconnected_union ?_ hA₃.isClosed hA₄.isClosed hd₂ ?_ ?_
    · rw [show {p : closedBall (0 : ℂ) 1 × ℝ | p.2 = 1} = univ ×ˢ {1} by ext p; simp]
      exact (isPreconnected_univ.prod isPreconnected_singleton).image _ s₁.continuous.continuousOn
    · rintro _ ⟨p, hp, rfl⟩
      rw [← hsp₂]
      refine ⟨hu₁ ⟨p, hp, rfl⟩, fun h2 => disjoint_left.1 hav₁₂
        (subset_closure (image_subset_range _ _ h2)) ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩⟩
      rw [show p.2 = 1 from hp]
      norm_num
    · obtain ⟨hd, hεd⟩ := h.small' hne
      obtain ⟨z, hz, ez⟩ := exists_turnedCurve_eq (d := edgeSteps j j') hd hε hεd
        (w := (bandRadius (1 / 4) : ℂ) * Complex.I) (by rw [hquarter.1]; constructor <;> norm_num)
      refine ⟨_, ⟨(⟨z, mem_closedBall_zero_iff.2 hz.le⟩, 1), rfl, rfl⟩, ?_⟩
      rw [hrim₁ _ hz, squeeze_of_abs_le (by norm_num)]
      rw [hquarter.1] at ez
      rw [ez]
      refine hA₃mid ⟨_, ⟨by norm_num [bandRadius], hquarter.1.ge, ?_⟩, rfl⟩
      linarith [half_le_bandLevel_neg hε (w := (bandRadius (1 / 4) : ℂ) * Complex.I)
        (by rw [hquarter.1]; norm_num)]
  -- the traces on the sphere
  set T := boundary 3 X ∪ SD with hT
  have hcases : ∀ x ∈ B ∩ T, x ∈ range (D.side i b) ∪ τ '' middleRegion ε ∨
      x ∈ τ '' outerRegion ε ∨ x ∈ (fun w => τ (-w)) '' outerRegion ε ∨
      x ∈ s₁ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∪ s₂ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    intro x hx
    rcases h.sphere_subset hx with hx | ⟨w, hw, rfl⟩
    · exact Or.inl (Or.inl hx)
    rw [mem_closedBall_zero_iff] at hw
    rcases le_or_gt (bandLevel ε w) (-1 / 4) with h1 | h1
    · exact Or.inr (Or.inl ⟨w, ⟨hw, h1⟩, rfl⟩)
    rcases lt_or_ge (bandLevel ε w) (1 / 4) with h2 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hopen₁ ⟨h1, h2⟩).1)))
    rcases le_or_gt (bandLevel ε (-w)) (-1 / 4) with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨-w, ⟨by rwa [norm_neg], h3⟩, by simp⟩))
    rcases lt_or_ge (bandLevel ε (-w)) (1 / 4) with h4 | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa using (hopen₁ ⟨h3, h4⟩).2))))
    exact Or.inl (Or.inr ⟨w, ⟨hw, h2, h4⟩, rfl⟩)
  have hsubT : ∀ Z : Set ℂ, Z ⊆ closedBall 0 2 → τ '' Z ⊆ T := fun Z hZ =>
    image_subset_iff.2 fun w hw => (h.mapsTo (hZ hw)).2
  have hout : ∀ x ∈ A₃ ∪ A₄ ∪ A₂,
      x ∉ s₁ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∪ s₂ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    intro x hx
    have h1 : x ∈ A₁ ∪ A₂ := by
      rcases hx with (hx | hx) | hx
      exacts [Or.inl (hA₃A.1 hx), Or.inl (hA₃A.2 hx), Or.inr hx]
    rintro (h | h)
    · exact (hsp₁.symm.subset h1).2 h
    · rcases hx with hx | hx
      · exact (hsp₂.symm.subset hx).2 h
      · exact disjoint_left.1 hd₁ (interior_subset (hr₂ (image_subset_range _ _ h))) hx
  refine ⟨s₁ ∘ q, s₂ ∘ q, A₃, A₂, A₄, hs₁.comp hq, hs₂.comp hq, ?_, ?_, ?_, ⟨r, hr1, fun l => ?_⟩,
    fun p => hb₁ (q p), fun p => hb₂ (q p), fun p => hP₁ (q p), fun p => hP₂ (q p),
    hrim s₁ _ τ hrim₁, hrim s₂ _ (fun w => τ (-w)) hrim₂, ?_, hdA, hd₂, hdA'.symm,
    hA₃.elim fun a _ => ⟨a⟩, hA₂.elim fun a _ => ⟨a⟩, hA₄.elim fun a _ => ⟨a⟩,
    fun z => ?_, fun z => ?_, hsideM, ?_, ?_, ?_⟩
  · intro x hx
    have h1 := range_comp_subset_range q s₁ hx
    refine ⟨interior_subset (hr₁ h1), fun hS => ?_⟩
    obtain ⟨l, c', z, hz⟩ := mem_iUnion₂.1 hS
    exact disjoint_left.1 (hav₁ l) (subset_closure h1)
      (hz ▸ ⟨(z, height c'), ⟨mem_univ _, by cases c' <;> simp [height]⟩, rfl⟩)
  · intro x hx
    have h2 := range_comp_subset_range q s₂ hx
    refine ⟨hA₁B.1 (interior_subset (hr₂ h2)), fun hS => ?_⟩
    obtain ⟨l, c', z, hz⟩ := mem_iUnion₂.1 hS
    exact disjoint_left.1 (hav₂ l) (subset_closure h2)
      (hz ▸ ⟨(z, height c'), ⟨mem_univ _, by cases c' <;> simp [height]⟩, rfl⟩)
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ hp
    exact disjoint_left.1 (hδ₀' r (by linarith [min_le_left δ₀ η]))
      (subset_closure (range_comp_subset_range q s₂ hp)) ⟨q p, ⟨mem_univ _, hqr p⟩, rfl⟩
  · have := disjoint_union_left.1 (hδ' l r (by linarith [min_le_right δ₀ η, hη l]))
    exact ⟨this.1.mono_left ((range_comp_subset_range q s₁).trans subset_closure),
      this.2.mono_left ((range_comp_subset_range q s₂).trans subset_closure)⟩
  · rw [image_comp, image_comp, hqO, ← sdiff_sdiff, hsp₁, union_sdiff_distrib, hsp₂,
      sdiff_eq_left.2 (disjoint_left.2 fun x hx h => hout x (Or.inr hx) (Or.inr h))]
    rw [union_assoc, union_comm A₄ A₂, ← union_assoc]
  · rw [Function.comp_apply, Function.comp_apply, hnb, (hqside z).1, (hqside z).2]
    exact ⟨hlev₁ ⟨_, rfl, rfl⟩, hl₁ ⟨_, rfl, rfl⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, hnb, (hqside z).1, (hqside z).2]
    exact ⟨hu₂ ⟨_, rfl, rfl⟩, hl₂ ⟨_, rfl, rfl⟩⟩
  · refine Subset.antisymm (fun x hx => ?_) (union_subset (subset_inter hsideM ?_)
      (subset_inter hA₃mid (hsubT _ fun w hw => mem_closedBall_zero_iff.2 hw.1)))
    · rcases hcases x ⟨(hA₁B.1 (hA₃A.1 hx.1)), hx.2⟩ with h | h | h | h
      · exact h
      · exact absurd (hO h) (disjoint_left.1 hdA hx.1)
      · exact absurd (hO' h) (disjoint_left.1 hd₂ hx.1)
      · exact absurd h (hout x (Or.inl (Or.inl hx.1)))
    · rintro _ ⟨z, rfl⟩
      exact Or.inr (mem_iUnion₂.2 ⟨i, b, z, rfl⟩)
  · refine Subset.antisymm (fun x hx => ?_)
      (subset_inter hO (hsubT _ fun w hw => mem_closedBall_zero_iff.2 hw.1))
    rcases hcases x ⟨hA₁B.2 hx.1, hx.2⟩ with (h | h) | h | h | h
    · exact absurd hx.1 (disjoint_left.1 hdA (hsideM h))
    · exact absurd hx.1 (disjoint_left.1 hdA (hA₃mid h))
    · exact h
    · exact absurd hx.1 (disjoint_left.1 hdA' (hO' h))
    · exact absurd h (hout x (Or.inr hx.1))
  · refine Subset.antisymm (fun x hx => ?_) (subset_inter hO' ?_)
    · rcases hcases x ⟨hA₁B.1 (hA₃A.2 hx.1), hx.2⟩ with (h | h) | h | h | h
      · exact absurd hx.1 (disjoint_left.1 hd₂ (hsideM h))
      · exact absurd hx.1 (disjoint_left.1 hd₂ (hA₃mid h))
      · exact absurd (hO h) (disjoint_left.1 hdA' hx.1)
      · exact h
      · exact absurd h (hout x (Or.inl (Or.inr hx.1)))
    · rintro _ ⟨w, hw, rfl⟩
      exact (h.mapsTo (mem_closedBall_zero_iff.2 (by simpa using hw.1))).2

omit [T2Space X] in
/-- The two edges of a split can be exchanged. -/
theorem IsBigonSplit.swap {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {ε : ℝ} {τ : ℂ → X}
    {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}
    (h : IsBigonSplit D i b j j' ε τ s s' M O O') :
    IsBigonSplit D i b j' j ε (fun w => τ (-w)) s' s M O' O := by
  have hmid : (fun w => τ (-w)) '' middleRegion ε = τ '' middleRegion ε := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨-w, ⟨by rwa [norm_neg], h3, by rwa [neg_neg]⟩, rfl⟩
    · rintro _ ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨-w, ⟨by rwa [norm_neg], h3, by rwa [neg_neg]⟩, by simp⟩
  refine ⟨h.isOpenEmbedding_snd, h.isOpenEmbedding_fst, h.range_snd, h.range_fst,
    h.disjoint_range.symm, ?_, h.boundary_snd, h.boundary_fst, h.mem_snd, h.mem_fst, h.rim_snd,
    fun p hp => by simpa using h.rim_fst p hp, ?_, h.disjoint_snd, h.disjoint_fst,
    h.disjoint_outer.symm, h.ball_middle, h.ball_snd, h.ball_fst, h.side_snd, h.side_fst,
    h.side_subset, by rw [hmid]; exact h.sphere_middle, h.sphere_snd,
    by simpa using h.sphere_fst⟩
  · obtain ⟨r, hr, hav⟩ := h.avoid
    exact ⟨r, hr, fun l => ⟨(hav l).2, (hav l).1⟩⟩
  · rw [union_comm (s' '' _), h.split, union_right_comm]

end SkeinStructure.Guts.DiscSystem

end
