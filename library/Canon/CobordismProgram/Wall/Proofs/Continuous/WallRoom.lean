import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedIntervals
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Room along the wall

The wall is where the first coordinate of the position vanishes.  A member crosses it inside its
cuts, with room `δ`, when at every point of the wall within `δ` of an interval of a direction some
tangent vector leaves the wall and moves no time from that direction on.  Like room for the cuts,
room along the wall comes from shrinking the intervals, is kept by further shrinking and follows
affine changes of time.

## Main definitions

* `CobordismProgram.Wall.CutsWall μ δ`: crossing the wall inside the enlarged cuts.
* `CobordismProgram.Wall.IsWallRoomy v`: locally uniform room along the wall.

## Main results

* `CobordismProgram.Wall.exists_forall_mem_of_mem_shrink_one`: shrinking makes room.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace CobordismProgram.Wall

variable {d m : ℕ} {k : Fin d → ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- A member crosses the wall inside its cuts, with the intervals enlarged by `δ`. -/
def CutsWall (μ : FamilyMember d m k) (δ : ℝ) : Prop :=
  ∀ e ∈ μ.union, e.1 0 = 0 → ∀ i j, e.2 i ∈ Icc (μ.lo i j - δ) (μ.hi i j + δ) →
    ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ μ.union e), v.1 0 ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0

/-- Enlarging less keeps a member crossing the wall inside its cuts. -/
theorem CutsWall.mono {μ : FamilyMember d m k} {δ δ' : ℝ} (h : CutsWall μ δ) (hle : δ' ≤ δ) :
    CutsWall μ δ' :=
  fun e he h0 i j hj ↦ h e he h0 i j ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- A family has room along the wall when, near each parameter, its members cross the wall inside
their cuts enlarged by a fixed amount. -/
def IsWallRoomy (v : P → FamilyMember d m k) : Prop :=
  ∀ s₀, ∃ δ > 0, ∀ᶠ s in 𝓝 s₀, CutsWall (v s) δ

/-- Room along the wall gives crossing inside the cuts themselves. -/
theorem IsWallRoomy.cutsWall_zero {v : P → FamilyMember d m k} (h : IsWallRoomy v) (s : P) :
    CutsWall (v s) 0 :=
  let ⟨_, hδ, hev⟩ := h s; hev.self_of_nhds.mono hδ.le

/-- Room along the wall pulls back. -/
theorem IsWallRoomy.comp {v : P → FamilyMember d m k} (h : IsWallRoomy v) (φ : C(Q, P)) :
    IsWallRoomy (v ∘ φ) :=
  fun s₀ ↦ (h (φ s₀)).imp fun _ hδ ↦ ⟨hδ.1, φ.continuous.continuousAt.eventually hδ.2⟩

/-- Room along the wall is local for finite closed covers. -/
theorem IsWallRoomy.of_closedCover {ι : Type} [Finite ι] {v : P → FamilyMember d m k}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsWallRoomy fun x : C j ↦ v x) : IsWallRoomy v := by
  intro s₀
  have h : ∀ j, ∃ δ > 0, ∀ᶠ s in 𝓝 s₀, s ∈ C j → CutsWall (v s) δ := fun j ↦ by
    by_cases h₀ : s₀ ∈ C j
    · obtain ⟨δ, hδ, hev⟩ := hv j ⟨s₀, h₀⟩
      exact ⟨δ, hδ, eventually_nhdsWithin_iff.1 <| (eventually_nhds_subtype_iff (C j) ⟨s₀, h₀⟩
        fun s ↦ CutsWall (v s) δ).1 hev⟩
    · exact ⟨1, one_pos,
        ((hC j).isOpen_compl.eventually_mem h₀).mono fun s hs h ↦ absurd h hs⟩
  choose δ hδ hev using h
  cases nonempty_fintype ι
  have : Nonempty ι := (hcov s₀).nonempty
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun j _ ↦ hδ j,
    (eventually_all.2 hev).mono fun s hs ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov s
  exact (hs j hj).mono (Finset.inf'_le _ (Finset.mem_univ j))

variable {n : ℕ} {v : P → FamilyMember d m k}

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i :=
  ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (eventually_all.2 fun i ↦ nhdsWithin_le_nhds (eventually_le_nhds (hf i)))).exists

/-- After full shrinking, points close to a shrunk interval are in the original one. -/
theorem exists_forall_mem_of_mem_shrink_one (hv : IsMemberFamily n v) (s₀ : P) :
    ∃ δ > 0, ∀ᶠ s in 𝓝 s₀, ∀ e ∈ (v s).union, ∀ i j,
      e.2 i ∈ Icc (((v s).shrink 1).lo i j - δ) (((v s).shrink 1).hi i j + δ) →
        e.2 i ∈ Icc ((v s).lo i j) ((v s).hi i j) := by
  obtain ⟨F, rfl⟩ := hv
  have hpos : ∀ s i, 0 < (F.member s).gap i := fun s i ↦
    FamilyMember.gap_pos (fun i j ↦ F.grid.lo_lt_hi i j s) i
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le fun i ↦ hpos s₀ i
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [eventually_all.2 fun i ↦ continuousAt_const.eventually_lt
    (F.continuous_gap i).continuousAt ((half_lt_self hδ).trans_le (hδle i))]
    with s hs e he i j hj
  obtain ⟨β, hβ⟩ := mem_iUnion.1 he
  obtain ⟨N, hN⟩ := F.isFamily β
  have hbox := hN.mem_box (e, s) hβ i
  simp only [FamilyMember.shrink, Real.smoothTransition.one, one_mul] at hj
  constructor
  · rcases eq_or_ne j 0 with rfl | hj0
    · exact hbox.1.le
    · have h1 : (1 : ℝ) ≤ (j : ℕ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ hj0 (Fin.ext h)
      nlinarith [hj.1, hs i, hpos s i]
  · rcases eq_or_ne j (Fin.last (k i)) with rfl | hjk
    · exact hbox.2.le
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ k i := by
        exact_mod_cast Fin.val_lt_last hjk
      nlinarith [hj.2, hs i, hpos s i]

/-- Full shrinking makes room along the wall. -/
theorem isWallRoomy_shrink_one (hv : IsMemberFamily n v) (h : ∀ s, CutsWall (v s) 0) :
    IsWallRoomy fun s ↦ (v s).shrink 1 := fun s₀ ↦ by
  obtain ⟨δ, hδ, hev⟩ := exists_forall_mem_of_mem_shrink_one hv s₀
  refine ⟨δ, hδ, hev.mono fun s hs e he h0 i j hj ↦ h s e he h0 i j ?_⟩
  simpa using hs e he i j hj

/-- Shrinking keeps crossing the wall inside the cuts. -/
theorem cutsWall_shrink (hv : IsMemberFamily n v) {s : P} {δ : ℝ} (h : CutsWall (v s) δ) (θ : ℝ) :
    CutsWall ((v s).shrink θ) δ := by
  obtain ⟨F, rfl⟩ := hv
  have hlt : ∀ i j, (F.member s).lo i j < (F.member s).hi i j := fun i j ↦ F.grid.lo_lt_hi i j s
  exact fun e he h0 i j hj ↦ h e he h0 i j
    ⟨(sub_le_sub_right (FamilyMember.lo_le_shrink_lo hlt θ i j) δ).trans hj.1,
      hj.2.trans (add_le_add_left (FamilyMember.shrink_hi_le_hi hlt θ i j) δ)⟩

/-- An affine change of time keeps crossing the wall inside the cuts, with the room scaled. -/
theorem CutsWall.affineTime {μ : FamilyMember d m k} {δ δ' : ℝ} (h : CutsWall μ δ)
    {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hδ : ∀ i, δ' ≤ a i * δ) :
    CutsWall (μ.affineTime a b) δ' := by
  have hu : (μ.affineTime a b).union = affinePointTime a b '' μ.union :=
    (image_iUnion (f := affinePointTime a b) (s := μ.part)).symm
  intro e he h0 i j hj
  rw [hu] at he ⊢
  obtain ⟨e₀, he₀, rfl⟩ := he
  have hmem : e₀.2 i ∈ Icc (μ.lo i j - δ) (μ.hi i j + δ) := by
    simp only [FamilyMember.affineTime, affinePointTime, mem_Icc] at hj ⊢
    constructor <;> nlinarith [hδ i, ha i, hj.1, hj.2]
  obtain ⟨v, hv, hv0, hvt⟩ := h e₀ he₀ h0 i j hmem
  rw [span_tangentConeAt_affinePointTime (fun i ↦ (ha i).ne')]
  exact ⟨timeScale a v, Submodule.mem_map_of_mem hv, hv0, fun i' hi' ↦ by
    simp [timeScale_apply, hvt i' hi']⟩

/-- Affine changes of time keep room along the wall. -/
theorem IsWallRoomy.affineTime (h : IsWallRoomy v) (a b : C(P, Fin d → ℝ))
    (ha : ∀ s i, 0 < a s i) : IsWallRoomy fun s ↦ (v s).affineTime (a s) (b s) := fun s₀ ↦ by
  obtain ⟨δ, hδ, hev⟩ := h s₀
  obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le fun i ↦ ha s₀ i
  refine ⟨c / 2 * δ, mul_pos (half_pos hc) hδ, ?_⟩
  filter_upwards [hev, eventually_all.2 fun i ↦ continuousAt_const.eventually_lt
    ((continuous_apply i).comp a.continuous).continuousAt
      ((half_lt_self hc).trans_le (hcle i))] with s hs ha'
  exact hs.affineTime (ha s) fun i ↦ mul_le_mul_of_nonneg_right (ha' i).le hδ.le

/-- Over an extended simplex one continuous function gives both kinds of room. -/
theorem exists_continuous_room {l : ℕ} {v : ExtSimplex l → FamilyMember d m k}
    (hr : IsRoomyFamily v) (hw : IsWallRoomy v) :
    ∃ ε : C(ExtSimplex l, ℝ), ∀ s, 0 < ε s ∧ (v s).Cuts (ε s) ∧ CutsWall (v s) (ε s) := by
  let ch := ExtSimplex.chart l
  obtain ⟨ε, hε⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : Fin l → ℝ ↦
      {δ : ℝ | 0 < δ ∧ (v (ch.symm x)).Cuts δ ∧ CutsWall (v (ch.symm x)) δ})
    (fun x ↦ OrdConnected.convex ⟨fun _ ha _ hb _ hc ↦
      ⟨ha.1.trans_le hc.1, hb.2.1.mono hc.2, hb.2.2.mono hc.2⟩⟩)
    fun x ↦ by
      obtain ⟨δ₁, hδ₁, hev₁⟩ := hr.2 (ch.symm x)
      obtain ⟨δ₂, hδ₂, hev₂⟩ := hw (ch.symm x)
      exact ⟨min δ₁ δ₂, (ch.symm.continuous.continuousAt.eventually (hev₁.and hev₂)).mono
        fun y hy ↦ ⟨lt_min hδ₁ hδ₂, hy.1.mono (min_le_left _ _), hy.2.mono (min_le_right _ _)⟩⟩
  exact ⟨ε.comp ⟨ch, ch.continuous⟩, fun s ↦ by simpa [ch] using hε (ch s)⟩

end CobordismProgram.Wall
