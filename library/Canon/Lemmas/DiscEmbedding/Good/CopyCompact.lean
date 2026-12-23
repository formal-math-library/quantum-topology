/-
The union of the copies of the static construction is compact.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyDisjoint
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The union of the copies is compact

Finitely many copies and moves with compact arcs and slides, on compact surfaces, have a compact
union.

## Main results

* `DiscEmbedding.CopyLayout.isCompact_support`.
-/

open Set Complex
open scoped Pointwise

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

theorem continuous_squareNorm : Continuous squareNorm :=
  (continuous_abs.comp Complex.continuous_re).max (continuous_abs.comp Complex.continuous_im)

theorem norm_le_two_mul_squareNorm (w : ℂ) : ‖w‖ ≤ 2 * squareNorm w :=
  (Complex.norm_le_abs_re_add_abs_im w).trans
    (by linarith [le_max_left |w.re| |w.im|, le_max_right |w.re| |w.im|,
      show squareNorm w = max |w.re| |w.im| from rfl])

theorem isCompact_setOf_squareNorm_eq (r : ℝ) : IsCompact {w : ℂ | squareNorm w = r} := by
  refine (isCompact_closedBall (0 : ℂ) (2 * r)).of_isClosed_subset
    (isClosed_eq continuous_squareNorm continuous_const) fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  exact (norm_le_two_mul_squareNorm w).trans_eq (by rw [show squareNorm w = r from hw])

/-- A representative in the half open square of a point of the closed one. -/
theorem exists_mem_torusSquare {z : ℂ} (h₁ : z.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (h₂ : z.im ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ∃ z' ∈ torusSquare, z' - z ∈ gaussLattice ∧
      ∀ h, |acrossCoord h z'| = |acrossCoord h z| ∧
        (|alongCoord h z| < 1 / 2 → alongCoord h z' = alongCoord h z) := by
  have key : ∀ x : ℝ, x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) → ∃ x' : ℝ, ∃ n : ℤ,
      x' ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) ∧ x' = x + n ∧ |x'| = |x| ∧ (|x| < 1 / 2 → x' = x) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst h
      exact ⟨1 / 2, 1, ⟨by norm_num, le_rfl⟩, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨x, 0, ⟨h, hx.2⟩, by simp, rfl, fun _ => rfl⟩
  obtain ⟨x, a, hx, hxe, hxa, hxs⟩ := key z.re h₁
  obtain ⟨y, b, hy, hye, hya, hys⟩ := key z.im h₂
  refine ⟨⟨x, y⟩, ⟨hx, hy⟩, mem_gaussLattice.2 ⟨⟨a, by simp [hxe]⟩, b, by simp [hye]⟩, fun h => ?_⟩
  cases h
  · exact ⟨hya, hxs⟩
  · exact ⟨hxa, hys⟩

namespace CopyLayout

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {L : CopyLayout A}

/-- The points kept by a copy of a cap form a compact set. -/
theorem isCompact_sheetDomain (L : CopyLayout A) (hL : L.IsValid) (i : L.CapCopy) :
    IsCompact (L.sheetDomain i) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun x hx => ?_
  · have heq : L.sheetDomain i = {x | ‖x‖ + L.capVal i ≤ 1} ∩
        ((⋂ m, ⋂ (_ : L.src m = i), {x | L.r m ≤ squareNorm (x - (L.site m).2.1)}) ∩
        ⋂ s, ⋂ j, ⋂ (_ : L.Small i s j),
          {x | L.ε ≤ squareNorm (x - s.2.1 - sheetFlip s.2.2.2.2.2 (diagPoint (L.capVal j)))}) := by
      ext x
      simp [sheetDomain]
    rw [heq]
    refine (isClosed_le (continuous_norm.add continuous_const) continuous_const).inter
      (IsClosed.inter (isClosed_iInter fun m => isClosed_iInter fun _ => ?_)
        (isClosed_iInter fun s => isClosed_iInter fun j => isClosed_iInter fun _ => ?_))
    · exact isClosed_le continuous_const
        (continuous_squareNorm.comp (continuous_id.sub continuous_const))
    · exact isClosed_le continuous_const
        (continuous_squareNorm.comp ((continuous_id.sub continuous_const).sub continuous_const))
  · rw [mem_closedBall_zero_iff]
    linarith [hx.1, (hL.capVal_mem i).1]

/-- **The union of the copies is compact.** -/
theorem isCompact_support [ContinuousConstSMul G E] [Finite A.ι] [Finite L.CapCopy]
    [Finite L.StageCopy] [Finite L.Move] [CompactSpace A.Ω₀] [∀ c, CompactSpace (A.Ω₁ c)] (hL : L.IsValid)
    (harc : ∀ m, IsCompact (L.arc m)) (hpath : ∀ m, IsCompact (L.path m)) :
    IsCompact L.support := by
  have hrm : ∀ m, L.r m < A.δ ∧ L.p m < A.δ ∧ L.q m < A.δ := fun m => by
    obtain ⟨-, h1, h2, h3, -⟩ := hL.move_mem m
    exact ⟨by linarith, by linarith, h3⟩
  have hdiag : ∀ a : ℝ, a ∈ Ioo 0 A.δ → squareNorm (diagPoint a) < A.δ := fun a ha => by
    rw [squareNorm_diagPoint ha.1.le]; exact ha.2
  -- the closed band
  let band : Bool → ℝ → ℝ → Set (ℂ × ℂ) := fun h r p =>
    {u | u.1.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ u.1.im ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      alongCoord h u.1 = p ∧ squareNorm u.2 = p ∧
      ((sideFlip h u.2).re = -p ∨ r ≤ |acrossCoord h u.1| ∨ r ≤ |u.2.im|)}
  have hband : ∀ h r p, IsCompact (band h r p) := by
    intro h r p
    refine ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) (2 * p))
      ).of_isClosed_subset ?_ ?_
    · have hal : Continuous fun u : ℂ × ℂ => alongCoord h u.1 := by
        cases h
        exacts [Complex.continuous_re.comp continuous_fst, Complex.continuous_im.comp continuous_fst]
      have hac : Continuous fun u : ℂ × ℂ => |acrossCoord h u.1| := by
        cases h
        exacts [continuous_abs.comp (Complex.continuous_im.comp continuous_fst),
          continuous_abs.comp (Complex.continuous_re.comp continuous_fst)]
      have hside : Continuous fun u : ℂ × ℂ => (sideFlip h u.2).re := by
        cases h
        exacts [Complex.continuous_re.comp continuous_snd,
          (Complex.continuous_re.comp continuous_snd).neg]
      exact (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_fst)).inter
        ((isClosed_Icc.preimage (Complex.continuous_im.comp continuous_fst)).inter
          ((isClosed_eq hal continuous_const).inter
            ((isClosed_eq (continuous_squareNorm.comp continuous_snd) continuous_const).inter
              ((isClosed_eq hside continuous_const).union
                ((isClosed_le continuous_const hac).union (isClosed_le continuous_const
                  (continuous_abs.comp (Complex.continuous_im.comp continuous_snd))))))))
    · rintro u ⟨h1, h2, -, h4, -⟩
      simp only [mem_prod, mem_closedBall_zero_iff]
      exact ⟨(Complex.norm_le_abs_re_add_abs_im _).trans
        (by linarith [abs_le.2 h1, abs_le.2 h2]), (norm_le_two_mul_squareNorm _).trans_eq (by rw [h4])⟩
  have hbandEq : ∀ {X : Type} (τ : ℂ → X), (∀ z, ∀ l ∈ gaussLattice, τ (z + l) = τ z) →
      ∀ h r p, r < p → 0 < p → p < A.δ →
      {v : X × ℂ | ∃ z ∈ torusSquare, v.1 = τ z ∧ (z, v.2) ∈ bandTorus h r p} =
        (fun u : ℂ × ℂ => (τ u.1, u.2)) '' band h r p := by
    intro X τ hτ h r p hrp hp hpδ
    ext v
    constructor
    · rintro ⟨z, hz, hv, h1, h2, h3⟩
      refine ⟨(z, v.2), ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2, h1, h2, ?_⟩,
        Prod.ext hv.symm rfl⟩
      by_contra hc
      simp only [not_or, not_le] at hc
      have h4 : max |(sideFlip h v.2).re| |v.2.im| = p := by rw [abs_sideFlip_re]; exact h2
      rcases max_choice |(sideFlip h v.2).re| |v.2.im| with h5 | h5 <;> rw [h5] at h4
      · rcases (abs_eq hp.le).1 h4 with h6 | h6
        · exact h3 ⟨h6, hc.2.1, hc.2.2⟩
        · exact hc.1 h6
      · linarith [hc.2.2]
    · rintro ⟨⟨z, w⟩, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
      obtain ⟨z', hz', hl, hc⟩ := exists_mem_torusSquare h1 h2
      have hlong : |alongCoord h z| < 1 / 2 := by
        rw [h3, abs_of_pos hp]; linarith [A.δ_pos.2]
      refine ⟨z', hz', ?_, ((hc h).2 hlong).trans h3, h4, ?_⟩
      · show τ z = τ z'
        rw [← hτ z _ hl, add_sub_cancel]
      · rintro ⟨h6, h7, h8⟩
        rw [(hc h).1] at h7
        rcases h5 with h5 | h5 | h5
        · linarith [h5.symm.trans h6]
        · linarith
        · linarith
  have hnear : ∀ h r p, p < A.δ → 0 < p → ∀ u ∈ band h r p,
      u.1 ∈ {z | ∃ l ∈ gaussLattice, z - l ∈ nearCurves A.δ} := by
    intro h r p hp hp0 u hu
    refine ⟨0, gaussLattice.zero_mem, ?_⟩
    rw [sub_zero]
    exact mem_nearCurves (h := h) (Or.inr (by rw [hu.2.2.1, abs_of_pos hp0]; exact hp))
  -- the parts as finitely many images of compact sets
  have hcap : ∀ i, IsCompact ((fun x => L.capPos i • A.φ₂ (L.cap i) (x, diagPoint (L.capVal i))) ''
      L.sheetDomain i) := fun i => by
    refine (L.isCompact_sheetDomain hL i).image_of_continuousOn ?_
    exact ((A.continuous_φ₂ _).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨(by linarith [hx.1, (hL.capVal_mem i).1] : ‖x‖ ≤ 1),
        hdiag _ (hL.capVal_mem i)⟩).const_smul _
  have hslide : ∀ m, IsCompact ((fun u => L.movePos m • A.φ₂ (L.target m) u) ''
      ((L.arc m ∩ Metric.closedBall 0 1) ×ˢ {w | squareNorm w = L.r m})) := fun m => by
    refine (((harc m).inter_right Metric.isClosed_closedBall).prod
      (isCompact_setOf_squareNorm_eq _)).image_of_continuousOn ?_
    refine ((A.continuous_φ₂ _).mono fun u hu => ⟨mem_closedBall_zero_iff.1 hu.1.2, ?_⟩).const_smul _
    exact (show squareNorm u.2 = L.r m from hu.2).trans_lt (hrm m).1
  have hstage : ∀ i, IsCompact ((fun ω => L.stagePos i • A.φ₁ (L.stage i)
      (ω, diagPoint (L.stageVal i))) '' L.stageDomain i) := fun i => by
    have hc : IsClosed (L.stageDomain i) := by
      have heq : L.stageDomain i = ((fun u : ℝ × ℝ => A.rim (L.stage i) u.1 u.2) ''
          (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 (L.stageVal i)))ᶜ := by
        ext ω
        simp only [stageDomain, mem_ofPred_eq, mem_compl_iff, mem_image, mem_prod, Prod.exists,
          not_exists, not_and]
        constructor
        · intro h s ρ hsρ he
          exact absurd (h s hsρ.1 ρ ⟨hsρ.2.1, hsρ.2.2.trans (hL.stageVal_mem i).2⟩ he.symm)
            (not_le.2 hsρ.2.2)
        · intro h s hs ρ hρ he
          by_contra hlt
          exact h s ρ ⟨hs, hρ.1, not_le.1 hlt⟩ he.symm
      rw [heq]
      exact (A.isOpen_rim _ _ (hL.stageVal_mem i).2.le).isClosed_compl
    refine hc.isCompact.image_of_continuousOn ?_
    exact ((A.continuous_φ₁ _).comp (continuousOn_id.prodMk continuousOn_const)
      fun ω _ => hdiag _ (hL.stageVal_mem i)).const_smul _
  have hT : ∀ m, IsCompact ((fun u : ℂ × ℂ => L.movePos m • A.φ₁ _
      (A.τ (L.target m).1 (L.target m).2.1 u.1, u.2)) ''
      band (L.target m).2.2 (L.r m) (L.p m)) := fun m => by
    obtain ⟨h0, h1, -⟩ := hL.move_mem m
    refine (hband _ _ _).image_of_continuousOn (ContinuousOn.const_smul ?_ _)
    exact (A.continuous_φ₁ _).comp (((A.continuous_τ _ _).comp continuousOn_fst
      (hnear _ _ _ (hrm m).2.1 (h0.trans h1))).prodMk continuousOn_snd)
      fun u hu => (show squareNorm u.2 = L.p m from hu.2.2.2.1).trans_lt (hrm m).2.1
  have hmer : ∀ m, IsCompact ((fun u => L.movePos m • A.φ₁ (L.target m).1 u) ''
      (L.path m ×ˢ {w | squareNorm w = L.p m})) := fun m => by
    refine ((hpath m).prod (isCompact_setOf_squareNorm_eq _)).image_of_continuousOn
      (ContinuousOn.const_smul ((A.continuous_φ₁ _).mono fun u hu => ?_) _)
    exact (show squareNorm u.2 = L.p m from hu.2).trans_lt (hrm m).2.1
  have hroot : IsCompact ((fun ω => A.φ₀ (ω, diagPoint L.a₀)) '' univ) :=
    isCompact_univ.image_of_continuousOn (A.continuous_φ₀.comp
      (continuousOn_id.prodMk continuousOn_const) fun ω _ => hdiag _ hL.a₀_mem)
  -- the bands of the root
  let wall : Set (ℂ × ℂ) := {u | u.1.re = L.a₀ ∧ u.1.im ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
    u.2.im = L.a₀ ∧ |u.2.re| ≤ L.a₀}
  have hwall : IsCompact wall := by
    refine ((isCompact_closedBall (0 : ℂ) (|L.a₀| + 1)).prod
      (isCompact_closedBall (0 : ℂ) (|L.a₀| + |L.a₀|))).of_isClosed_subset
      ((isClosed_eq (Complex.continuous_re.comp continuous_fst) continuous_const).inter
        ((isClosed_Icc.preimage (Complex.continuous_im.comp continuous_fst)).inter
          ((isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const).inter
            (isClosed_le (continuous_abs.comp (Complex.continuous_re.comp continuous_snd))
              continuous_const)))) ?_
    rintro u ⟨h1, h2, h3, h4⟩
    simp only [mem_prod, mem_closedBall_zero_iff]
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_,
      (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    · rw [h1]; linarith [abs_le.2 (show -1 ≤ u.1.im ∧ u.1.im ≤ 1 from
        ⟨by linarith [h2.1], by linarith [h2.2]⟩)]
    · rw [h3]; linarith [le_abs_self L.a₀]
  have hwallNear : ∀ u ∈ wall, u.1 ∈ {z | ∃ l ∈ gaussLattice, z - l ∈ nearCurves A.δ} :=
    fun u hu => ⟨0, gaussLattice.zero_mem, Or.inl (by
      rw [sub_zero, hu.1, abs_of_pos hL.a₀_mem.1]; exact hL.a₀_mem.2)⟩
  have hW : ∀ i, IsCompact ((fun u : ℂ × ℂ => A.φ₀ (A.σ i u.1, u.2)) '' wall) := fun i =>
    hwall.image_of_continuousOn <| A.continuous_φ₀.comp
      (((A.continuous_σ i).comp continuousOn_fst hwallNear).prodMk continuousOn_snd)
      fun u hu => by
        show squareNorm u.2 < A.δ
        rw [squareNorm, hu.2.2.1, abs_of_pos hL.a₀_mem.1]
        exact max_lt (hu.2.2.2.trans_lt hL.a₀_mem.2) hL.a₀_mem.2
  have hT' : ∀ m, IsCompact ((fun u : ℂ × ℂ => L.movePos m • A.φ₀
      (A.σ (L.target m).1.1 u.1, u.2)) '' band (L.target m).1.2 (L.p m) (L.q m)) := fun m => by
    obtain ⟨h0, h1, h2, -⟩ := hL.move_mem m
    refine (hband _ _ _).image_of_continuousOn (ContinuousOn.const_smul ?_ _)
    exact A.continuous_φ₀.comp (((A.continuous_σ _).comp continuousOn_fst
      (hnear _ _ _ (hrm m).2.2 (by linarith))).prodMk continuousOn_snd)
      fun u hu => (show squareNorm u.2 = L.q m from hu.2.2.2.1).trans_lt (hrm m).2.2
  convert ((isCompact_iUnion hcap).union (isCompact_iUnion hslide)).union
    (((isCompact_iUnion hstage).union ((isCompact_iUnion hT).union (isCompact_iUnion hmer))).union
      ((hroot.union (isCompact_iUnion hW)).union (isCompact_iUnion hT'))) using 1
  apply Subset.antisymm
  · simp only [support, union_subset_iff, iUnion_subset_iff, image_subset_iff]
    refine ⟨⟨fun g k u hu => ?_, fun g c u hu => ?_⟩, fun g u hu => ?_⟩
    · rcases hu with ⟨i, rfl, rfl, hx, hv⟩ | ⟨m, rfl, rfl, hx, hx1, hv⟩
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, u.1, hx, by rw [← hv]⟩))
      · exact Or.inl (Or.inr (mem_iUnion.2
          ⟨m, u, ⟨⟨hx, mem_closedBall_zero_iff.2 hx1⟩, hv⟩, rfl⟩))
    · rcases hu with ⟨i, rfl, rfl, hx, hv⟩ | ⟨m, rfl, rfl, z, hz, hω, hb⟩ | ⟨m, rfl, rfl, hx, hv⟩
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion.2 ⟨i, u.1, hx, by rw [← hv]⟩)))
      · obtain ⟨h0, h1, -⟩ := hL.move_mem m
        obtain ⟨v, hv, hvu⟩ : u ∈ (fun v : ℂ × ℂ => (A.τ _ (L.target m).2.1 v.1, v.2)) ''
            band (L.target m).2.2 (L.r m) (L.p m) := by
          rw [← hbandEq _ (A.τ_periodic _ _) _ _ _ h1 (h0.trans h1) (hrm m).2.1]
          exact ⟨z, hz, hω, hb⟩
        exact Or.inr (Or.inl (Or.inr (Or.inl (mem_iUnion.2 ⟨m, v, hv, by rw [← hvu]⟩))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (mem_iUnion.2 ⟨m, u, ⟨hx, hv⟩, rfl⟩))))
    · rcases hu with ⟨rfl, hv | ⟨i, z, hz, hω, hac, him, hre⟩⟩ | ⟨m, rfl, z, hz, hω, hb⟩
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨u.1, mem_univ _, by simp [← hv]⟩)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨i, (z, u.2),
          ⟨hac, Ioc_subset_Icc_self hz.2, him, hre⟩, by simp [← hω]⟩))))
      · obtain ⟨h0, h1, h2, -⟩ := hL.move_mem m
        obtain ⟨v, hv, hvu⟩ : u ∈ (fun v : ℂ × ℂ => (A.σ (L.target m).1.1 v.1, v.2)) ''
            band (L.target m).1.2 (L.p m) (L.q m) := by
          rw [← hbandEq _ (A.σ_periodic _) _ _ _ h2 (by linarith) (hrm m).2.2]
          exact ⟨z, hz, hω, hb⟩
        exact Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨m, v, hv, by rw [← hvu]⟩)))
  · simp only [support, union_subset_iff, iUnion_subset_iff, image_subset_iff]
    refine ⟨⟨fun i x hx => ?_, fun m u hu => ?_⟩, ⟨fun i ω hω => ?_, fun m u hu => ?_,
      ?_⟩, ⟨fun ω _ => ?_, fun i u hu => ?_⟩, fun m u hu => ?_⟩
    · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨L.capPos i, L.cap i, (x, diagPoint (L.capVal i)),
        Or.inl ⟨i, rfl, rfl, hx, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨L.movePos m, L.target m, u,
        Or.inr ⟨m, rfl, rfl, hu.1.1, mem_closedBall_zero_iff.1 hu.1.2, hu.2⟩, rfl⟩))
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨L.stagePos i, L.stage i,
        (ω, diagPoint (L.stageVal i)), Or.inl ⟨i, rfl, rfl, hω, rfl⟩, rfl⟩))
    · obtain ⟨h0, h1, -⟩ := hL.move_mem m
      obtain ⟨z, hz, hω, hb⟩ := ((hbandEq _ (A.τ_periodic _ (L.target m).2.1) _ _ _ h1
        (h0.trans h1) (hrm m).2.1).symm ▸ mem_image_of_mem _ hu :
        (A.τ (L.target m).1 (L.target m).2.1 u.1, u.2) ∈ {v : A.Ω₁ (L.target m).1 × ℂ |
          ∃ z ∈ torusSquare, v.1 = A.τ _ (L.target m).2.1 z ∧
            (z, v.2) ∈ bandTorus (L.target m).2.2 (L.r m) (L.p m)})
      exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨L.movePos m, (L.target m).1, _,
        Or.inr (Or.inl ⟨m, rfl, rfl, z, hz, hω, hb⟩), rfl⟩))
    · rintro m _ ⟨u, hu, rfl⟩
      exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨L.movePos m, (L.target m).1, u,
        Or.inr (Or.inr ⟨m, rfl, rfl, hu.1, hu.2⟩), rfl⟩))
    · exact Or.inr (mem_iUnion.2 ⟨1, (ω, diagPoint L.a₀), Or.inl ⟨rfl, Or.inl rfl⟩, one_smul G _⟩)
    · obtain ⟨h1, h2, h3, h4⟩ := hu
      have hre : u.1.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        rw [h1]; constructor <;> linarith [hL.a₀_mem.1, hL.a₀_mem.2, A.δ_pos.2]
      obtain ⟨z, hz, hl, hc⟩ := exists_mem_torusSquare hre h2
      have hzre : z.re = u.1.re := (hc false).2 (by
        show |u.1.re| < 1 / 2
        rw [h1, abs_of_pos hL.a₀_mem.1]; linarith [hL.a₀_mem.2, A.δ_pos.2])
      refine Or.inr (mem_iUnion.2 ⟨1, (A.σ i u.1, u.2),
        Or.inl ⟨rfl, Or.inr ⟨i, z, hz, ?_, hzre.trans h1, h3, h4⟩⟩, one_smul G _⟩)
      show A.σ i u.1 = A.σ i z
      rw [← A.σ_periodic i u.1 _ hl, add_sub_cancel]
    · obtain ⟨h0, h1, h2, -⟩ := hL.move_mem m
      obtain ⟨z, hz, hω, hb⟩ := ((hbandEq _ (A.σ_periodic (L.target m).1.1) _ _ _ h2
        (by linarith) (hrm m).2.2).symm ▸ mem_image_of_mem _ hu :
        (A.σ (L.target m).1.1 u.1, u.2) ∈ {v : A.Ω₀ × ℂ |
          ∃ z ∈ torusSquare, v.1 = A.σ (L.target m).1.1 z ∧
            (z, v.2) ∈ bandTorus (L.target m).1.2 (L.p m) (L.q m)})
      exact Or.inr (mem_iUnion.2 ⟨L.movePos m, _, Or.inr ⟨m, rfl, z, hz, hω, hb⟩, rfl⟩)

end CopyLayout

end DiscEmbedding
