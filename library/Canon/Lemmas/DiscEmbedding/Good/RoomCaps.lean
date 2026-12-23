/-
Caps negligible in one piece of a thin open set.
-/
import Canon.Lemmas.DiscEmbedding.Good.UpperCaps

/-!
# Caps negligible in a piece of a thin open set

Let an open set `O` off the body of a storey hold a thin neighbourhood of an upper part less the
body, and let `U` be a piece of `O`, open and closed in it, which holds the open caps.  Self
finger moves inside the thin neighbourhood leave the open caps in `U` and make them negligible
there; their double point loops die in every set which holds all connected subsets meeting `U` of
an open set in which the old ones die.  The caps of a storey have dual tori in the path component
of their insides in any open set off the body about an upper part.

## Main results

* `DiscEmbedding.IsCapReplacement.trans`: replacing twice is replacing once.
* `DiscEmbedding.IsUpperCut.exists_dualTori_room`: dual tori in the component of the caps.
* `DiscEmbedding.IsStorey.exists_roomCaps`: the negligible caps in the piece.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {X S : Set M} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {κ : Type u} {C : κ → ℂ × ℂ → M}
  {n : ℕ}

/-- **Replacing twice is replacing once.** -/
theorem IsCapReplacement.trans {U₁ U₂ : Set M}
    {D₁ D₂ : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1}
    (r₁ : IsCapReplacement X P S U₁ X D₁)
    (hbody : storeyBody ((fun d => ⟨d.1, D₁ d⟩) '' P) (storeyBody P S ∪ ⋃ d ∈ P, (D₁ d).support) =
      storeyBody P S)
    (r₂ : IsCapReplacement X ((fun d => ⟨d.1, D₁ d⟩) '' P)
      (storeyBody P S ∪ ⋃ d ∈ P, (D₁ d).support) U₂ X D₂) :
    IsCapReplacement X P S U₂ X fun d => D₂ ⟨d.1, D₁ d⟩ where
  disjoint := hbody ▸ r₂.disjoint
  moved d hd := by
    obtain ⟨⟨K₁, h₁⟩, -⟩ := r₁.moved d hd
    obtain ⟨⟨K₂, h₂⟩, hbal⟩ := r₂.moved _ (mem_image_of_mem _ hd)
    exact ⟨⟨_, h₁.trans h₂⟩, hbal⟩
  mem d hd := r₂.mem _ (mem_image_of_mem _ hd)
  separated d hd e he hne i j x y hx hy := by
    refine r₂.separated _ (mem_image_of_mem _ hd) _ (mem_image_of_mem _ he) (fun h => ?_) i j x y
      hx hy
    -- two families made equal would share the centre of a disc
    obtain ⟨a, D⟩ := d
    obtain ⟨b, E⟩ := e
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact r₁.separated _ hd _ he hne i i 0 0 (by simp) (by simp) (by rw [eq_of_heq h])
  base _ _ := Iff.rfl

/-- A circle which dies in `B` dies in a set holding every connected part of `B` through it. -/
theorem nullhomotopic_of_forall_isPreconnected {A B : Set M} {γ : C(Circle, ↥A)}
    {γ' : C(Circle, ↥B)} (he : ∀ z, (γ' z : M) = γ z) (h : γ'.Nullhomotopic)
    (hAB : ∀ E, IsPreconnected E → E ⊆ B → (γ 1 : M) ∈ E → E ⊆ A) : γ.Nullhomotopic := by
  obtain ⟨δ, hδ, hδn⟩ := exists_nullhomotopic_pathComponentIn h
  have hA : pathComponentIn B (γ' 1 : M) ⊆ A :=
    hAB _ (isPathConnected_pathComponentIn (γ' 1).2).isConnected.isPreconnected
      pathComponentIn_subset (he 1 ▸ mem_pathComponentIn_self (γ' 1).2)
  have e : γ = (ContinuousMap.inclusion hA).comp δ :=
    ContinuousMap.ext fun z => Subtype.ext ((he z).symm.trans (hδ z).symm)
  exact e ▸ hδn.comp_right _

variable [FiniteDimensional ℝ EM] [T2Space M] [IsManifold J ∞ M] [LocallyPathConnectedSpace M]

/-- **The dual tori of the caps in a room.**  They lie in the path component of the open caps in
an open set off the body which holds a neighbourhood of an upper part less the body. -/
theorem IsUpperCut.exists_dualTori_room (hS : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) {T : ℕ → Set M}
    (hcut : IsUpperCut J X P S n fun j => T j ∪ ⋃ d ∈ P, d.2.support) (hn : 3 ≤ n)
    {N V : Set M} (k₀ : M) (hN : IsOpen N) (hKN : T (n - 2) ∪ (⋃ d ∈ P, d.2.support) ⊆ N)
    (hNi : N ⊆ J.interior M) (hV : IsOpen V) (hVi : V ⊆ J.interior M)
    (hVG : Disjoint V (storeyBody P S)) (hNV : N \ storeyBody P S ⊆ V)
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ pathComponentIn V k₀) :
    ∀ d ∈ P, ∃ T : DualTori J (pathComponentIn V k₀)ᶜ d.2,
      ∀ e ∈ P, e ≠ d → ∀ i p, T.torus i p ∉ e.2.support := by
  obtain ⟨-, hPfin, -, -⟩ := hS.storeyBody_spec hC
  obtain ⟨-, -, -, -, hnext⟩ := hcut.spec hPfin (j := n - 2) (by omega) (by omega)
  intro d hd
  obtain ⟨R, hR⟩ := ((hnext (by omega)).2 N hN hKN hNi).2 V hV hVi hVG hNV d hd
  obtain ⟨R', hR'⟩ := R.exists_pathComponentIn hVi (p := k₀) fun i => by
    obtain ⟨x, hx, hxe⟩ := R.mem_disc i 0 le_rfl
    beta_reduce at hxe
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
    · exact hxe ▸ hball d hd i x h1
    · exact absurd (hS.rim_mem_storeyBody hC hd h1)
        (disjoint_left.1 hVG (hxe.symm ▸ not_not.1 (R.notMem i (0, 0))))
  exact ⟨R', fun e he hne i p => by rw [hR']; exact hR e he hne i p⟩

/-- **Fingers in a thin set make the caps negligible in a piece of it.** -/
theorem IsStorey.exists_roomCaps [IsManifold J 1 M] (h : IsStorey J X C n P S) (hn : 3 ≤ n)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hdim : Module.finrank ℝ EM = 4)
    (o : Manifold.Orientation J M) (hX : IsClosed X) {T : ℕ → Set M}
    (hcut : IsUpperCut J X P S n fun j => T j ∪ ⋃ d ∈ P, d.2.support) {N O V U U' : Set M}
    (hN : IsOpen N) (hKN : T (n - 2) ∪ (⋃ d ∈ P, d.2.support) ⊆ N) (hNi : N ⊆ J.interior M)
    (hO : IsOpen O) (hNO : N \ storeyBody P S ⊆ O) (hV : IsOpen V) (hOV : O ⊆ V)
    (hVW : V ⊆ (J.interior M \ X) \ storeyBody P S) (hU : IsOpen U)
    (hUO : U ⊆ O) (hrest : IsOpen (O \ U))
    (hconn : ∀ A, IsPreconnected A → A ⊆ V → (A ∩ U).Nonempty → A ⊆ U')
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U)
    (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops V) :
    ∃ D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1,
      (∃ U₀, IsCapReplacement X P S U₀ X D') ∧
      (∀ d ∈ P, (D' d).HasNullDoubleLoops U' ∧
        ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U) ∧
      (⋃ d ∈ P, (D' d).support) ⊆ N ∧
      IsNegligible U (⋃ d ∈ P, (D' d).support) ∧
      IsNegligible ((J.interior M \ X) \ storeyBody P S) (⋃ d ∈ P, (D' d).support) ∧
      IsStorey J X C n ((fun d => ⟨d.1, D' d⟩) '' P)
        (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) ∧
      storeyBody ((fun d => ⟨d.1, D' d⟩) '' P) (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) =
        storeyBody P S := by
  obtain ⟨hGc, -, -, -⟩ := h.storeyBody_spec hC
  obtain ⟨L, hK, hsub, htop⟩ := hcut
  obtain ⟨hsub, hdisj⟩ := hsub (n - 2) (by omega) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hsub hdisj
  set G := storeyBody P S
  have hVG : Disjoint V G := disjoint_left.2 fun p hp => (hVW hp).2
  have hVi : V ⊆ J.interior M := fun p hp => (hVW hp).1.1
  obtain ⟨D', K, -, -, hD', hneg, hrep, hS', hbody⟩ := h.exists_thinCaps hC hdim o
    (hK (n - 2) (by omega) (by omega)) (hK (n - 1) (by omega) (by omega)) hsub hdisj
    (fun d hd => by
      obtain ⟨κ', T', s, D, he, ht, hj⟩ := htop d hd (by omega)
      exact ⟨κ', T', s, D, he, ht, hj (n - 1) (by omega) (by omega)⟩)
    hN hKN hNi hV hVi (disjoint_left.2 fun p hp h' => h'.elim (hVW hp).1.2 (hVW hp).2)
    (hNO.trans hOV) hnull
  -- connected sets in `O` which meet the piece lie in it
  have hpiece : ∀ E, IsPreconnected E → E ⊆ O → (E ∩ U).Nonempty → E ⊆ U := fun E hE hEO hne =>
    hE.subset_left_of_subset_union hU hrest disjoint_sdiff_right
      (fun p hp => (em (p ∈ U)).imp_right fun hnot => ⟨hEO hp, hnot⟩) hne
  have hball' : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U := fun d hd i x hx => by
    obtain ⟨δ, hδ, hrim⟩ := (hD' d hd).1.rim
    set r : ℝ := 1 - min δ 1 / 2 with hrdef
    have hr : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      linarith [min_le_right δ 1, hrdef]
    have hr1 : ‖(r : ℂ)‖ < 1 := by rw [hr]; linarith [lt_min hδ one_pos, hrdef]
    refine hpiece ((fun y : ℂ => (D' d).toFun i (y, 0)) '' ball 0 1) ?_ ?_
      ⟨_, ⟨_, mem_ball_zero_iff.2 hr1, rfl⟩, ?_⟩ ⟨x, mem_ball_zero_iff.2 hx, rfl⟩
    · exact isPreconnected_ball.image _ (((D' d).contMDiffOn i).continuousOn.comp (by fun_prop)
        fun y hy => ⟨ball_subset_ball one_le_two hy, mem_ball_self (D' d).radius_pos⟩)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hyV, hyN⟩ := (hD' d hd).2.2.2 i y (mem_ball_zero_iff.1 hy)
      exact hNO ⟨hyN, disjoint_left.1 hVG hyV⟩
    · beta_reduce
      rw [hrim i _ 0 (by rw [hr]; linarith [min_le_left δ 1, hrdef])]
      exact hball d hd i _ hr1
  refine ⟨D', hrep, fun d hd => ⟨fun pq hpq hself x c hc => ?_, hball' d hd⟩, ?_, ?_, ?_, hS',
    hbody⟩
  · -- a double loop runs in the piece, and a null homotopy of it in `V` stays in `U'`
    obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap c
    obtain rfl : γ 1 = x := by simpa using hγ 0
    rw [← show FundamentalGroup.circleLoop γ = c from Path.ext (funext hγ)]
    refine (FundamentalGroup.circleLoop_homotopic_refl_iff γ).2 ?_
    have hmem : ∀ z, (γ z : M) ∈ U := fun z => by
      obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
      rw [hγ t, hc t]
      obtain ⟨h1, h2⟩ := (D' d).norm_pairs pq hpq
      have hr := (D' d).radius_pos
      exact hball' d hd pq.1.1 _ (mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1
        (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith))
        (by linarith [t.2.2]) t.2.1 (by ring)))
    let γ' : C(Circle, ↥V) := ⟨fun z => ⟨γ z, hOV (hUO (hmem z))⟩, by fun_prop⟩
    refine nullhomotopic_of_forall_isPreconnected (γ' := γ') (fun _ => rfl) ?_
      fun E hE hEV h1 => hconn E hE hEV ⟨_, h1, hmem 1⟩
    rw [← FundamentalGroup.circleLoop_homotopic_refl_iff]
    exact (hD' d hd).2.2.1 pq hpq hself _ _ fun t => (congrArg Subtype.val (hγ t)).trans (hc t)
  · refine iUnion₂_subset fun d hd => ?_
    rintro _ ⟨_, ⟨i, rfl⟩, x, hx, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
    · exact ((hD' d hd).2.2.2 i x h1).2
    · obtain ⟨δ, hδ, hrim⟩ := (hD' d hd).1.rim
      beta_reduce
      rw [hrim i x 0 (by linarith)]
      exact hKN (Or.inr (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩))
  · -- negligible in `O`, so in the piece
    set C' := ⋃ d ∈ P, (D' d).support
    intro γ hγ
    refine nullhomotopic_of_forall_isPreconnected (B := O \ C') (fun _ => rfl)
      ((hneg O hO (hVG.mono_left hOV) hNO).2
        ((ContinuousMap.inclusion (sdiff_subset_sdiff_left hUO)).comp γ)
        (hγ.comp_right (ContinuousMap.inclusion hUO)))
      fun E hE hEO h1 p hp => ⟨hpiece E hE (hEO.trans sdiff_subset) ⟨_, h1, (γ 1).2.1⟩ hp,
        (hEO hp).2⟩
  · exact (hneg _ (((J.isOpen_interior (n := ∞) (by simp)).sdiff hX).sdiff hGc)
      (disjoint_left.2 fun p hp => hp.2) ((hNO.trans hOV).trans hVW)).2

end DiscEmbedding

end
