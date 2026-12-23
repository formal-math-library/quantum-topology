/-
Two bends of one flat side have bends which are moved into one another.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence.Basic
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Bridge.Proofs.Heegaard.Stable.Joined
import Mathlib.Logic.Relation

/-!
# Bends can be brought to one side

A point of the frontier of a locally flat set is moved to any point of a preconnected piece of the
frontier through it by moves that keep the set, and the ball of a bend is shrunk into any
neighbourhood of its centre by one. So of two bends of a locally flat set the second can be moved
off the first, and then both together are a bend of each. All moves have compact support, so the
manifold need not be compact and the frontier need not be connected. As any two middle surfaces
are joined by moves and bends, some bends of the two are moved into one another: the stable
equivalence of Reidemeister and Singer for middle surfaces.

## Main results

* `Bridge.Stable.IsBend.exists_common`: the common bend of two bends;
* `Bridge.Stable.exists_bends_of_eqvGen`: sets joined by moves with compact support and bends have
  bends which are moved into one another with compact support;
* `Bridge.Stable.exists_bends_isFlowMovable`: common bends of any two middle surfaces.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel Sutured.Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {U : Set M}

/-- The graph points of norm at most `r` lie over a star-shaped, so connected, part of the
plane. -/
private theorem isPreconnected_setOf_norm_graphPoint_le {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℝ × ℝ | ‖graphPoint z‖ ≤ r} := by
  have hn : ∀ z : ℝ × ℝ, ‖graphPoint z‖ ^ 2 =
      cubicRoot (-(z.1 ^ 2 - z.2 ^ 2)) ^ 2 + z.1 ^ 2 + z.2 ^ 2 := fun z => by
    simp [graphPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 : graphPoint 0 = 0 := by
    have hspec := cubicRoot_spec (-((0 : ℝ) ^ 2 - 0 ^ 2))
    set u := cubicRoot (-((0 : ℝ) ^ 2 - 0 ^ 2))
    have hu : u * (u ^ 2 / 3 + 1) = 0 := by linarith
    have hu0 : u = 0 := (mul_eq_zero.1 hu).resolve_right (by positivity)
    ext i
    fin_cases i
    · exact hu0
    · rfl
    · rfl
  have hstar : StarConvex ℝ (0 : ℝ × ℝ) {z | ‖graphPoint z‖ ≤ r} := by
    refine starConvex_zero_iff.2 fun z hz t ht0 ht1 => ?_
    refine le_trans (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_) hz
    rw [hn, hn]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hu := cubicRoot_spec (-(z.1 ^ 2 - z.2 ^ 2))
    have hv := cubicRoot_spec (-((t * z.1) ^ 2 - (t * z.2) ^ 2))
    set u := cubicRoot (-(z.1 ^ 2 - z.2 ^ 2))
    set v := cubicRoot (-((t * z.1) ^ 2 - (t * z.2) ^ 2))
    have ht : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    have hvu : v ^ 2 ≤ u ^ 2 := by
      by_contra! hlt
      have h1 : v * (v ^ 2 / 3 + 1) = t ^ 2 * (u * (u ^ 2 / 3 + 1)) := by
        linear_combination hv - t ^ 2 * hu
      have h2 : u ^ 2 * (u ^ 2 / 3 + 1) ^ 2 < v ^ 2 * (v ^ 2 / 3 + 1) ^ 2 :=
        calc u ^ 2 * (u ^ 2 / 3 + 1) ^ 2 ≤ u ^ 2 * (v ^ 2 / 3 + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg u)
          _ < v ^ 2 * (v ^ 2 / 3 + 1) ^ 2 := mul_lt_mul_of_pos_right hlt (by positivity)
      have h3 : v ^ 2 * (v ^ 2 / 3 + 1) ^ 2 ≤ u ^ 2 * (u ^ 2 / 3 + 1) ^ 2 := by
        calc v ^ 2 * (v ^ 2 / 3 + 1) ^ 2 = (t ^ 2) ^ 2 * (u ^ 2 * (u ^ 2 / 3 + 1) ^ 2) := by
              linear_combination (v * (v ^ 2 / 3 + 1) + t ^ 2 * (u * (u ^ 2 / 3 + 1))) * h1
          _ ≤ 1 * (u ^ 2 * (u ^ 2 / 3 + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg t) ht) (by positivity)
          _ = _ := one_mul _
      linarith
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  exact ((hstar.isPathConnected (by simpa [h0] using hr)).isConnected).isPreconnected

/-- Two bends of a locally flat set have a common bend up to moves. -/
theorem IsBend.exists_common {V₁ V₂ : Set M} (hU : IsLocallyFlat U) (h₁ : IsBend U V₁)
    (h₂ : IsBend U V₂) : ∃ V W, IsCompactlyMovable V₂ V ∧ IsBend V₁ W ∧ IsBend V W := by
  classical
  obtain ⟨ψ₁, hψ₁, hball₁, hin₁, hout₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂, hball₂, hin₂, hout₂⟩ := h₂
  set K₁ := ψ₁.symm '' closedBall 0 128
  set K₂ := ψ₂.symm '' closedBall 0 128
  have hK₁ : IsClosed K₁ :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ₁.continuousOn_symm.mono hball₁)).isClosed
  -- a point of the frontier off the first ball, and the centre of the second
  obtain ⟨δ, hδ, hδt⟩ :=
    (isCompact_closedBall (0 : Space) 128).exists_cthickening_subset_open ψ₁.open_target hball₁
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδt
  set a : ℝ := √((128 + δ / 2) ^ 2 / 2)
  set y₀ : Space := !₂[0, a, a]
  have hy₀n : ‖y₀‖ ^ 2 = (128 + δ / 2) ^ 2 := by
    have ha : a ^ 2 = (128 + δ / 2) ^ 2 / 2 := Real.sq_sqrt (by positivity)
    simp [y₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ha]
  have hy₀f : flat 1 (-1) y₀ = 0 := by simp [flat, y₀]
  have hy₀t : y₀ ∈ ψ₁.target := hδt (mem_closedBall_zero_iff.2 (by
    nlinarith [norm_nonneg y₀]))
  set q := ψ₁.symm y₀
  have hqK : q ∉ K₁ := by
    rintro ⟨y, hy, hyq⟩
    have := ψ₁.symm.injOn (hball₁ hy) hy₀t hyq
    rw [this, mem_closedBall_zero_iff] at hy
    nlinarith [norm_nonneg y₀]
  have h0₂ : (0 : Space) ∈ ψ₂.target := hball₂ (mem_closedBall_self (by norm_num))
  have hpU : ψ₂.symm 0 ∈ frontier U := (mem_frontier_iff_flat hψ₂ (fun x hx => (hin₂ x hx).1)
    (ψ₂.map_target h0₂)).2 (by rw [ψ₂.right_inv h0₂]; simp [flat])
  -- the move
  obtain ⟨h, hh, hhK⟩ : ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMove U h ∧ h (ψ₂.symm 0) ∉ K₁ := by
    by_cases hpK : ψ₂.symm 0 ∈ K₁
    swap
    · exact ⟨_, IsMove.refl U, hpK⟩
    obtain ⟨y, hy, hyp⟩ := hpK
    have hin : ∀ x ∈ ψ₁.source, x ∈ U ↔ flat 1 (-1) (ψ₁ x) < 0 := fun x hx => (hin₁ x hx).1
    have hyf : flat 1 (-1) y = 0 := by
      have := (mem_frontier_iff_flat hψ₁ hin (ψ₁.map_target (hball₁ hy))).1 (hyp ▸ hpU)
      rwa [ψ₁.right_inv (hball₁ hy)] at this
    set Z : Set (ℝ × ℝ) := {z | ‖graphPoint z‖ ≤ 128 + δ / 2}
    have hZt : ∀ z ∈ Z, graphPoint z ∈ ψ₁.target := fun z hz =>
      hδt (mem_closedBall_zero_iff.2 (le_trans hz (by linarith)))
    have hZ : ∀ {y}, flat 1 (-1) y = 0 → ‖y‖ ≤ 128 + δ / 2 →
        ψ₁.symm y ∈ (fun z => ψ₁.symm (graphPoint z)) '' Z := fun {y} h hn =>
      ⟨(y 1, y 2), by rwa [mem_ofPred_eq, ← (flat_eq_zero_iff y).1 h],
        congrArg ψ₁.symm ((flat_eq_zero_iff y).1 h).symm⟩
    obtain ⟨h, hh, hhq⟩ := exists_isMove_apply_eq_of_isPreconnected hU
      ((isPreconnected_setOf_norm_graphPoint_le (r := 128 + δ / 2) (by linarith)).image
        (fun z => ψ₁.symm (graphPoint z))
        (ψ₁.continuousOn_symm.comp continuous_graphPoint.continuousOn hZt))
      (by
        rintro _ ⟨z, hz, rfl⟩
        refine (mem_frontier_iff_flat hψ₁ hin (ψ₁.map_target (hZt z hz))).2 ?_
        rw [ψ₁.right_inv (hZt z hz)]
        exact (flat_eq_zero_iff _).2 (by simp [graphPoint]))
      (hZ hyf ((mem_closedBall_zero_iff.1 hy).trans (by linarith)))
      (hZ hy₀f ((pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 hy₀n.le))
    refine ⟨h, hh, ?_⟩
    rw [← hyp, hhq]
    exact hqK
  obtain ⟨k, hk, hkK, -⟩ := exists_isMove_shrink hψ₂ (by norm_num : (0 : ℝ) ≤ 128) hball₂
    (fun x hx => (hin₂ x hx).1) (N := h ⁻¹' K₁ᶜ)
    ((hK₁.isOpen_compl.preimage h.continuous).mem_nhds hhK)
  set g := k.trans h
  have hg : IsMove U g := hk.trans hh
  set L := g '' K₂
  have hLK : ∀ x ∈ L, x ∉ K₁ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hkK ⟨x, hx, rfl⟩
  have hL : IsClosed L := (((isCompact_closedBall _ _).image_of_continuousOn
    (ψ₂.continuousOn_symm.mono hball₂)).image g.continuous).isClosed
  -- the second bend carried along
  set χ := g.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₂
  have hmem : ∀ (S : Set M) x, x ∈ g '' S ↔ g.symm x ∈ S := fun S x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (g.symm_apply_apply y).symm ▸ hy,
      fun hx => ⟨_, hx, g.apply_symm_apply x⟩⟩
  have hgU : ∀ x, x ∈ U ↔ g.symm x ∈ U := fun x => by rw [← hmem, hg.1]
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := χ.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hψ₂).comp g.symm.contMDiff.contMDiffOn fun x hx => hx.2)
    (g.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ₂).mono fun y hy => hy.1))
  have hV₁ : ∀ x, x ∉ K₁ → (x ∈ V₁ ↔ x ∈ U) := fun x hx =>
    mem_iff_of_notMem_core hin₁ hout₁ fun hxs => le_of_not_gt fun hlt => hx
      ⟨ψ₁ x, mem_closedBall_zero_iff.2 (by linarith), ψ₁.left_inv hxs⟩
  have hV₂ : ∀ x, x ∉ L → (x ∈ g '' V₂ ↔ x ∈ U) := fun x hx => by
    rw [hmem, hgU x]
    refine mem_iff_of_notMem_core hin₂ hout₂ fun hxs => le_of_not_gt fun hlt => hx ?_
    exact (hmem _ x).2 ⟨ψ₂ (g.symm x), mem_closedBall_zero_iff.2 (by linarith), ψ₂.left_inv hxs⟩
  set W : Set M := {x | (x ∈ L → x ∈ g '' V₂) ∧ (x ∉ L → x ∈ V₁)}
  have hWL : ∀ x ∈ L, (x ∈ W ↔ x ∈ g '' V₂) := fun x hx =>
    ⟨fun hw => hw.1 hx, fun hv => ⟨fun _ => hv, fun hn => absurd hx hn⟩⟩
  have hWn : ∀ x ∉ L, (x ∈ W ↔ x ∈ V₁) := fun x hx =>
    ⟨fun hw => hw.2 hx, fun hv => ⟨fun hl => absurd hl hx, fun _ => hv⟩⟩
  refine ⟨g '' V₂, W, hg.2 V₂, ⟨χ.restrOpen K₁ᶜ hK₁.isOpen_compl, ?_, ?_, ?_, ?_⟩,
    ⟨ψ₁.restrOpen Lᶜ hL.isOpen_compl, ?_, ?_, ?_, ?_⟩⟩
  · exact (χ.restrOpen K₁ᶜ hK₁.isOpen_compl).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hχ).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left)
  · intro y hy
    refine ⟨⟨hball₂ hy, trivial⟩, ?_⟩
    exact hLK _ ⟨ψ₂.symm y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro x ⟨⟨-, hxs : g.symm x ∈ ψ₂.source⟩, hxK : x ∉ K₁⟩
    refine ⟨?_, ?_⟩
    · rw [hV₁ x hxK, hgU x]
      exact (hin₂ _ hxs).1
    · refine Iff.trans ?_ (hin₂ _ hxs).2
      rw [← hmem]
      by_cases hxL : x ∈ L
      · exact hWL x hxL
      · rw [hWn x hxL, hV₁ x hxK, hV₂ x hxL]
  · intro x hx
    have hxL : x ∉ L := fun hxL => hx ⟨⟨trivial, by
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hxL
      show g.symm (g _) ∈ ψ₂.source
      rw [g.symm_apply_apply]
      exact ψ₂.map_target (hball₂ hy)⟩, hLK x hxL⟩
    exact hWn x hxL
  · exact (ψ₁.restrOpen Lᶜ hL.isOpen_compl).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψ₁).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ₁).mono inter_subset_left)
  · intro y hy
    refine ⟨hball₁ hy, ?_⟩
    exact fun hyL => hLK _ hyL ⟨y, hy, rfl⟩
  · rintro x ⟨hxs, hxL : x ∉ L⟩
    rw [hWn x hxL, hV₂ x hxL]
    exact hin₁ x hxs
  · intro x hx
    by_cases hxL : x ∈ L
    · exact hWL x hxL
    · rw [hWn x hxL, hV₂ x hxL]
      exact hout₁ x fun hxs => hx ⟨hxs, hxL⟩

omit [T2Space M] in
/-- A bend of a set is moved to a bend of any set to which that set is moved with compact
support. -/
theorem IsBend.exists_of_isCompactlyMovable {V U' : Set M} (h : IsBend U V)
    (hU : IsCompactlyMovable U U') : ∃ V', IsBend U' V' ∧ IsCompactlyMovable V V' := by
  induction hU with
  | refl => exact ⟨V, h, .refl⟩
  | tail _ hs ih =>
    obtain ⟨V', hV', hm⟩ := ih
    obtain ⟨φ, Y, K, hY, hφ, hK, hYK, rfl⟩ := hs
    exact ⟨φ 1 '' V', hV'.image (hφ.timeDiffeo 1), hm.tail ⟨φ, Y, K, hY, hφ, hK, hYK, rfl⟩⟩

omit [T2Space M] in
/-- A set moved with compact support from a locally flat set is locally flat. -/
theorem IsLocallyFlat.of_isCompactlyMovable {V : Set M} (hU : IsLocallyFlat U)
    (h : IsCompactlyMovable U V) : IsLocallyFlat V := by
  induction h with
  | refl => exact hU
  | tail _ hs ih =>
    obtain ⟨φ, Y, K, -, hφ, -, -, rfl⟩ := hs
    exact ih.image (hφ.timeDiffeo 1)

/-- A step between locally flat sets is a move with compact support or a bend. -/
def FlatStep (U V : {U : Set M // IsLocallyFlat U}) : Prop :=
  IsCompactlyMovable U.1 V.1 ∨ IsBend U.1 V.1

/-- Steps from one locally flat set have a common target. -/
theorem flatStep_diamond (a b c : {U : Set M // IsLocallyFlat U}) (hab : FlatStep a b)
    (hac : FlatStep a c) :
    ∃ d, Relation.ReflGen FlatStep b d ∧ Relation.ReflTransGen FlatStep c d := by
  rcases hab with hab | hab <;> rcases hac with hac | hac
  · exact ⟨c, .single (.inl ((IsCompactlyMovable.symm hab).trans hac)), .refl⟩
  · obtain ⟨W, hW, hcW⟩ := hac.exists_of_isCompactlyMovable hab
    refine ⟨⟨W, b.2.of_isBend hW⟩, .single (.inr hW), .single (.inl hcW)⟩
  · obtain ⟨W, hW, hbW⟩ := hab.exists_of_isCompactlyMovable hac
    exact ⟨⟨W, c.2.of_isBend hW⟩, .single (.inl hbW), .single (.inr hW)⟩
  · obtain ⟨V, W, hcV, hbW, hVW⟩ := hab.exists_common a.2 hac
    refine ⟨⟨W, b.2.of_isBend hbW⟩, .single (.inr hbW), ?_⟩
    exact .trans (.single (.inl hcV : FlatStep c ⟨V, c.2.of_isCompactlyMovable hcV⟩))
      (.single (.inr hVW))

omit [T2Space M] in
/-- A chain of steps is bends followed by one move. -/
theorem exists_bends_of_steps {a b : {U : Set M // IsLocallyFlat U}}
    (h : Relation.ReflTransGen FlatStep a b) :
    ∃ W, Relation.ReflTransGen IsBend a.1 W ∧ IsCompactlyMovable W b.1 := by
  induction h with
  | refl => exact ⟨a.1, .refl, .refl⟩
  | tail _ hs ih =>
    obtain ⟨W, hW, hm⟩ := ih
    rcases hs with hs | hs
    · exact ⟨W, hW, hm.trans hs⟩
    · obtain ⟨W', hW', hm'⟩ := hs.exists_of_isCompactlyMovable (IsCompactlyMovable.symm hm)
      exact ⟨W', hW.tail hW', IsCompactlyMovable.symm hm'⟩

/-- A locally flat set and a set joined to it by moves with compact support and bends, in either
direction, have bends which are moved into one another with compact support. -/
theorem exists_bends_of_eqvGen {U' : Set M} (hU : IsLocallyFlat U)
    (h : Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ IsBend A B) U U') :
    ∃ W W', Relation.ReflTransGen IsBend U W ∧ Relation.ReflTransGen IsBend U' W' ∧
      IsCompactlyMovable W W' := by
  have hequiv := Relation.equivalence_join_reflTransGen (r := FlatStep (M := M)) flatStep_diamond
  have key : ∀ A B : Set M,
      Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ IsBend A B) A B →
      (IsLocallyFlat A ↔ IsLocallyFlat B) ∧ ∀ hA hB,
        Relation.Join (Relation.ReflTransGen FlatStep) (⟨A, hA⟩ : {U : Set M // IsLocallyFlat U})
          ⟨B, hB⟩ := by
    intro A B h
    induction h with
    | rel x y hxy =>
      refine ⟨?_, fun hA hB => ⟨⟨y, hB⟩, .single hxy, .refl⟩⟩
      rcases hxy with hm | hb
      · exact ⟨fun hx => hx.of_isCompactlyMovable hm,
          fun hy => hy.of_isCompactlyMovable (IsCompactlyMovable.symm hm)⟩
      · exact ⟨fun hx => hx.of_isBend hb, fun hy => hy.of_isBend_symm hb⟩
    | refl x => exact ⟨Iff.rfl, fun _ _ => hequiv.refl _⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun hA hB => hequiv.symm (ih.2 hB hA)⟩
    | trans _ y _ _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1,
        fun hA hB => hequiv.trans (ih₁.2 hA (ih₁.1.1 hA)) (ih₂.2 (ih₁.1.1 hA) hB)⟩
  obtain ⟨hiff, hjoin⟩ := key U U' h
  obtain ⟨d, hd, hd'⟩ := hjoin hU (hiff.1 hU)
  obtain ⟨W, hW, hm⟩ := exists_bends_of_steps hd
  obtain ⟨W', hW', hm'⟩ := exists_bends_of_steps hd'
  exact ⟨W, W', hW, hW', hm.trans (IsCompactlyMovable.symm hm')⟩

/-- Any two middle surfaces of a connected closed three-manifold have bends whose lower sides are
moved into one another by flows. -/
theorem exists_bends_isFlowMovable {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (N N' : SplittingNode M) :
    ∃ W W', Relation.ReflTransGen IsBend N.middle.lowSide W ∧
      Relation.ReflTransGen IsBend N'.middle.lowSide W' ∧ IsFlowMovable 3 W W' := by
  have key : ∀ P Q : SplittingNode M, Relation.EqvGen IsBendEdge P Q →
      Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ IsBend A B)
        P.middle.lowSide Q.middle.lowSide := by
    intro P Q h
    induction h with
    | rel x y hxy =>
      rcases hxy with hm | ⟨V, hV, hm⟩
      · exact .rel _ _ (.inl (isCompactlyMovable_of_isFlowMovable hm))
      · exact .trans _ _ _ (.rel _ _ (.inr hV))
          (.rel _ _ (.inl (isCompactlyMovable_of_isFlowMovable hm)))
    | refl x => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  obtain ⟨W, W', hW, hW', hm⟩ :=
    exists_bends_of_eqvGen (isFlatSide_lowSide N).2 (key N N' (eqvGen_isBendEdge N N'))
  exact ⟨W, W', hW, hW', hm.isFlowMovable⟩

end Bridge.Stable

end
