/-
Thin models of the stages of tubed discs.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.StageMaps
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubedPlanar
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubedSqueeze
import Canon.Lemmas.DiscEmbedding.HandleModel.StagePattern
import Canon.Lemmas.DiscEmbedding.Endgame.HandleShrink

/-!
# Thin models of the stages of tubed discs

A stage of tubed discs whose disc leaves a framed circle along its positive ray has a frame, a
planar map and crosses at its sockets, so embeddings of the handle less the open children into
any neighbourhood of it, read on the framed circle and on the sockets. They are models as thin
as wished; stage by stage they give models of all stages.

## Main results

* `DiscEmbedding.TubedDiscs.hasChildModels_stage`: the models of one stage.
* `DiscEmbedding.TubedDiscs.hasStageMaps`: those of all stages.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open StageEmbedding SaddleBlock
open BingWhitehead (StageKind)

/-- The handle less the open children of a stage is the room of the stage. -/
theorem handleModel_child (n : ℕ) : handleModel (StageHandle.child n) = stageRoom n := by
  have hball : closedBall (0 : ℂ × ℂ) 1 = closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    (closedBall_prod_same (0 : ℂ) (0 : ℂ) 1).symm
  refine Subset.antisymm (fun w hw' => ?_) fun w hw =>
    show w ∈ closedBall 0 1 ∧ w ∉ ⋃ i, _ from ⟨?_, fun h => ?_⟩
  · obtain ⟨hw, hn⟩ := hw'
    rcases StageHandle.handle_subset_pieces n hw with h | h
    · exact h
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
    have h1 := mem_closedBall_zero_iff.1 hz.1
    rcases h1.lt_or_eq with hlt | heq
    · refine (hn ?_).elim
      exact mem_iUnion.2 ⟨i, z, ⟨hball ▸ hz, hlt⟩, rfl⟩
    · obtain ⟨v, hv, he⟩ := StageHandle.exists_stage_eq i heq (mem_closedBall_zero_iff.1 hz.2)
      exact Or.inr (mem_iUnion.2 ⟨i.1, v, hv, he⟩)
  · rcases hw with h | h
    · exact h.1
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 h
    have hm := mem_closedBall_zero_iff.1 (levels_mem StageHandle.mapsTo_stageCore hz)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (StageHandle.norm_parallelDisc_lt j ((norm_fst_le _).trans hm)).le
      ((norm_snd_le (levels StageHandle.stageCore z)).trans hm)
  · obtain ⟨i, z, ⟨hz, hlt⟩, rfl⟩ := mem_iUnion.1 h
    obtain ⟨hz1, hz2⟩ := handle_bound hz
    refine (ne_of_lt (α := ℝ) hlt) ?_
    rcases hw with h' | h'
    · exact StageHandle.norm_fst_eq_one_of_mem_planar i hz1 hz2 h'
    · obtain ⟨j, v, hv, he⟩ := mem_iUnion.1 h'
      exact StageHandle.norm_fst_eq_one_of_mem_stage i hz1 hz2 hv he.symm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  {ι : Type}

/-- **The models of a stage of tubed discs.** -/
theorem TubedDiscs.hasChildModels_stage (T : TubedDiscs J M ι) {k : ι} {C : ℂ × ℂ → M}
    (hcol : T.HasCollar k C) :
    HasChildModels StageKind.bing
      (fun _ ch => ∃ (n : ℕ) (f : Fin n × Bool ≃ {pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool),
        ∀ x, ch (f x) = StageHandle.child n x)
      (fun _ : Unit => C)
      (fun c : {pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool => T.socket c.2 ⟨c.1.1, c.1.2.1⟩)
      (T.stage k) := by
  have : Finite {pq // pq ∈ T.pairs ∧ pq.1.1 = k} :=
    (T.pairs.finite_toSet.subset fun _ h => h.1).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {pq // pq ∈ T.pairs ∧ pq.1.1 = k}
  set q : Fin n → {pq // pq ∈ T.pairs} := fun j => ⟨(e.symm j).1, (e.symm j).2.1⟩
  have hq : ∀ j, (q j).1.1.1 = k := fun j => (e.symm j).2.2
  have hqi : Injective q := fun i j h =>
    e.symm.injective (Subtype.ext (congrArg Subtype.val h :))
  have hall : ∀ pq ∈ T.pairs, pq.1.1 = k → ∃ j, (q j).1 = pq := fun pq h h' =>
    ⟨e ⟨pq, h, h'⟩, by simp [q]⟩
  let f : Fin n × Bool ≃ {pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool :=
    e.symm.prodCongr Bool.involutive_not.toPerm
  obtain ⟨N, κF, hF⟩ := exists_stageFrame hq hqi hall
  obtain ⟨δ, hδ, hcol⟩ := hcol
  have hκF := hF.pos
  refine ⟨min (κF / 2) (min (δ / 3) (1 / 2)), by positivity, fun κ hκ U hU hSU => ?_⟩
  have hκ1 : κ ≤ κF / 2 := hκ.2.trans (min_le_left _ _)
  have hκ2 : κ ≤ δ / 3 := hκ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ3 : κ ≤ 1 / 2 := hκ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the collar at the rim
  have hcircle : ∀ a : ℂ, ‖a‖ = 1 → circlePoint (a.arg / (2 * Real.pi)) = a := fun a ha => by
    rw [circlePoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    simpa [ha] using norm_mul_exp_arg_mul_I a
  have hrim : ∀ (a : ℂ) (ρ : ℝ) (v : ℂ), ‖a‖ = 1 → |ρ| ≤ κ → ‖v‖ ≤ 2 * κ →
      C (⟨a.arg / (2 * Real.pi), v.re⟩, ⟨ρ, v.im⟩) = T.toFun k ((1 - ρ : ℝ) • a, v) := by
    intro a ρ v ha hρ hv
    conv_rhs => rw [← hcircle a ha, Complex.real_smul]
    exact (hcol _ ρ v (by linarith [hκ.1]) (by linarith [hκ.1])).symm
  have hlowrim : ∀ (a : ℂ) (ρ σ : ℝ), ‖a‖ = 1 → |ρ| ≤ κ → ρ ≤ σ →
      T.toFun k ((1 - ρ : ℝ) • a, 0) ∈ ⋃ _ : Unit, lowBox C κ σ := fun a ρ σ ha hρ hρσ =>
    mem_iUnion.2 ⟨(), (⟨a.arg / (2 * Real.pi), 0⟩, ⟨ρ, 0⟩),
      ⟨by simpa using hκ.1.le,
        (norm_le_abs_re_add_abs_im _).trans (by simpa using hρ), hρσ⟩,
      by simpa using hrim a ρ 0 ha hρ (by simp [hκ.1.le])⟩
  choose g hg _ hmap using fun b : Bool =>
    exists_stageMap (μ := cond b 1 (-1)) hF hU hSU (by cases b <;> simp)
  have hr := T.tubeRadius_lt_radius
  refine ⟨min (min (g true) (g false)) (min (κ / 3) (min ((T.radius - T.tubeRadius) / 9) (1 / 9))),
    lt_min (lt_min (hg true) (hg false)) (lt_min (by linarith [hκ.1]) 
      (lt_min (by linarith) (by norm_num))),
    fun η hη σ hσ ν hν => ?_⟩
  have hη0 := hη.1
  obtain ⟨⟨hηa, hηb⟩, hηκ, hηr, hη9⟩ :
      (η ≤ g true ∧ η ≤ g false) ∧ η ≤ κ / 3 ∧ η ≤ (T.radius - T.tubeRadius) / 9 ∧ η ≤ 1 / 9 := by
    simpa only [le_min_iff] using hη.2
  have hσκ : σ ≤ κ := by linarith [hσ.2]
  -- turns, crosses and the planar map
  choose L hLc hLm hLs hL1 hLsq using fun _ : Bool =>
    exists_socketTurn 0 (OpenPartialHomeomorph.continuous_univBall (0 : ℝ) (1 / 4))
      (strictMono_univBall_real (r := 1 / 4) (by norm_num)) hη0
      (by linarith [abs_lt.1 (abs_univBall_quarter_lt η),
        abs_lt.1 (abs_univBall_quarter_lt (-η))])
  have hL : ∀ ε, IsTurn 0 (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) η (L ε) := fun ε =>
    ⟨hLc ε, hLm ε, hLs ε, hL1 ε, hLsq ε⟩
  choose β hβ using fun j => exists_crossBase (hF.crossing j) hη0 (by linarith) hL
  obtain ⟨θ, hθ, hcover⟩ := exists_tubedPlanar hq hqi hall hF hη0 hL hβ hσ.1
    (by linarith [hσ.2]) (by linarith [hσ.2])
  obtain ⟨b, hb⟩ : ∃ b : Bool, ν () = cond b 1 (-1) :=
    ((abs_eq zero_le_one).1 (hν ())).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨Φ, hΦc, hΦi, hΦU, hΦrim, hΦchild, hΦlow, hΦedge, hΦθ, hΦβ, hΦray⟩ :=
    hmap b η hη0 (by cases b <;> assumption) L β θ σ hL hβ hσ.1 (by linarith) hθ
  rw [← hb] at hΦrim hΦchild
  have hball : closedBall (0 : ℂ × ℂ) 1 = closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    (closedBall_prod_same (0 : ℂ) (0 : ℂ) 1).symm
  have hmodel : ∀ i : Unit, handleModel
      (fun c : {c : {pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool // () = i} =>
        StageHandle.child n (f.symm c.1)) = stageRoom n := fun i =>
    (handleModel_congr (e := fun c : {c // () = i} => f.symm c.1)
      (fun x => ⟨⟨f x, rfl⟩, f.symm_apply_apply x⟩) fun _ => rfl).trans (handleModel_child n)
  -- the open model misses the low box
  have hopen : ∀ w ∈ stageRoom n, ‖w.1‖ < 1 → Φ w ∉ ⋃ _ : Unit, lowBox C κ σ := by
    intro w hw hlt h
    obtain ⟨-, ⟨⟨s, a⟩, ⟨ρ, b⟩⟩, ⟨ha, hb, hρ⟩, he⟩ := mem_iUnion.1 h
    dsimp only at ha hb hρ
    have hρ' : |ρ| ≤ κ := (abs_re_le_norm (⟨ρ, b⟩ : ℂ)).trans hb
    have hb' : |b| ≤ κ := (abs_im_le_norm (⟨ρ, b⟩ : ℂ)).trans hb
    have hv : ‖(⟨a, b⟩ : ℂ)‖ ≤ 2 * κ := (norm_le_abs_re_add_abs_im _).trans (by linarith)
    rw [← hcol s ρ ⟨a, b⟩ (by linarith [hκ.1]) (by linarith [hκ.1])] at he
    have hx : ‖((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 1 - ρ := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [le_abs_self ρ])]
    obtain ⟨h1, h2⟩ := hΦedge _ ⟨a, b⟩ (by rw [hx]; simpa using hρ'.trans (by linarith))
      (hv.trans (by linarith)) w hw he.symm
    rw [hx] at h1 h2
    exact hlt.ne (h2 (le_antisymm h1 (by linarith)))
  let S : StageModels ({pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool)
      (fun i : Unit => socketReading ((fun _ : Unit => C) i) η σ (ν i))
      (U \ ⋃ _ : Unit, lowBox C κ σ) :=
    { parent := fun _ => ()
      child := fun c => StageHandle.child n (f.symm c)
      back := fun c => StageHandle.pattern n (f.symm c)
      map := fun _ => Φ
      isLevelled := fun c => StageHandle.isLevelled_child _
      disjoint := fun c d _ h => by
        rw [hball]
        exact StageHandle.disjoint_child fun he => h (f.symm.injective he)
      continuousOn := fun i => (hmodel i).symm ▸ hΦc
      injOn := fun i => (hmodel i).symm ▸ hΦi
      eqOn_edge := fun i z hz => by
        obtain ⟨-, hz2⟩ := handle_bound hz.1
        rw [hΦrim z.1 z.2 hz.2 hz2, one_mul]
        refine (hrim z.1 σ _ hz.2 (by rwa [abs_of_nonneg hσ.1]) ?_).symm.trans ?_
        · refine (norm_le_abs_re_add_abs_im _).trans ?_
          simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hη0,
            stageFibre, hν, one_mul]
          nlinarith [abs_re_le_norm z.2, abs_im_le_norm z.2]
        · simp [socketReading]
      mapsTo := fun i w hw => by
        have hm : w ∈ stageRoom n := hmodel i ▸ hw.1
        exact ⟨hΦU hm, hopen w hm hw.2⟩
      disjoint_map := fun i j h => (h (Subsingleton.elim i j)).elim }
  have hlowImage : ∀ w ∈ stageRoom n, ‖w.1‖ < 1 → ‖w.2‖ ≤ 1 / 2 → Φ w ∈ S.lowImage :=
    fun w hw h1 h2 => mem_iUnion.2 ⟨(), w, ⟨(hmodel ()).symm ▸ hw, h1, h2⟩, rfl⟩
  have hstage : ∀ j (z : (ℝ × ℝ × ℝ) × ℂ), z ∈ StageHandle.stageDomain → ‖z.2‖ ≤ 1 / 2 →
      Φ (StageHandle.stage n j z) ∈ S.lowImage := by
    intro j z hz h
    refine hlowImage _ (Or.inr (mem_iUnion.2 ⟨j, z, hz, rfl⟩)) ?_ ?_
    · exact StageHandle.norm_parallelDisc_lt j ((norm_fst_le _).trans
        (mem_closedBall_zero_iff.1 (levels_mem StageHandle.mapsTo_stageCore hz)))
    · have h' := levelRadius_levels StageHandle.mapsTo_stageCore hz
      rw [show levelRadius z.2 = 1 / 2 from max_eq_left h] at h'
      exact (le_max_right _ _).trans h'.le
  have hsock : ∀ x : Fin n × Bool,
      T.socket (f x).2 ⟨(f x).1.1, (f x).1.2.1⟩ = T.socket (!x.2) (q x.1) := fun _ => rfl
  refine ⟨S, fun _ => -ν (), fun _ => by rw [abs_neg]; exact hν (),
    ⟨n, f, fun x => congrArg (StageHandle.child n) (f.symm_apply_apply x)⟩,
    fun c => ⟨StageHandle.allows_pattern _, fun z hz => ?_⟩, fun c z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := handle_bound hz
    exact StageHandle.norm_child_fst_lt _ h1 h2
  · obtain ⟨x, rfl⟩ := f.surjective c
    show Φ (StageHandle.child n (f.symm (f x)) z) = _
    dsimp only
    rw [f.symm_apply_apply, hsock]
    obtain ⟨-, hz2⟩ := handle_bound hz.1
    have h := hΦchild x.1 x.2 (z.1.arg / (2 * Real.pi)) z.2 hz2
    rw [hcircle z.1 hz.2] at h
    exact h
  · rintro i c y ⟨⟨w, hw, rfl⟩, p, ⟨h1, h2⟩, hp⟩
    obtain ⟨x, rfl⟩ := f.surjective c
    refine ⟨p, ⟨h1, h2, ?_⟩, hp⟩
    refine hΦlow x.1 x.2 p (by linarith) (by linarith) ?_
    dsimp only at hp
    rw [hsock] at hp
    exact ⟨w, hmodel i ▸ hw.1, hp.symm⟩
  · rintro y ⟨hy, hyl⟩
    rcases hcover y hy with ⟨a, ha, rfl⟩ | ⟨j, p, hp, rfl⟩ | ⟨x, hx1, hx2, rfl⟩
    · have hle := mem_closedBall_zero_iff.1 ha.1
      rcases hle.lt_or_eq with hlt | heq
      · rw [← hΦθ a ha]
        refine hlowImage _ (Or.inl ?_) hlt (by norm_num)
        rw [planar_eq]
        exact ⟨ha, by simp⟩
      · exact absurd (hθ.rim a heq ▸ hlowrim a σ σ heq (by rwa [abs_of_nonneg hσ.1]) le_rfl) hyl
    · rw [← hΦβ j p hp]
      exact hstage j (p, 0) ⟨hp, by simp, fun h => absurd h (by norm_num)⟩ (by simp)
    · refine absurd ?_ hyl
      have hx0 : ‖x‖ ≠ 0 := by linarith
      have h := hlowrim ((‖x‖⁻¹ : ℝ) • x) (1 - ‖x‖) σ
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0])
        (by rw [abs_of_nonneg (by linarith)]; linarith) (by linarith)
      rwa [sub_sub_cancel, smul_inv_smul₀ hx0] at h
  · intro c t R hR
    obtain ⟨x, rfl⟩ := f.surjective c
    obtain ⟨z, hz, hz', he⟩ := hΦray x.1 x.2 t R hR
    dsimp only
    rw [hsock, ← he]
    exact hstage x.1 z hz hz'

/-- **Thin models of all stages of tubed discs**, on framed circles which their discs leave along
the positive rays. -/
theorem TubedDiscs.hasStageMaps [Finite ι] (T : TubedDiscs J M ι) {C : ι → ℂ × ℂ → M}
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hcol : ∀ k, T.HasCollar k (C k)) :
    HasStageMaps T C := by
  refine hasStageMaps_of_stages hC (fun k t => ?_) fun k => T.hasChildModels_stage (hcol k)
  obtain ⟨δ, hδ, h⟩ := hcol k
  have he := h t 0 0 (by simpa using hδ) (by simpa using hδ)
  simp only [sub_zero, ofReal_one, one_mul, zero_re, zero_im] at he
  rw [show ((t : ℂ), (0 : ℂ)) = (⟨t, 0⟩, ⟨0, 0⟩) from rfl, ← he]
  refine T.mem_stage_iff.2 (Or.inl ⟨_, ⟨(norm_exp_ofReal_mul_I _).le, fun pq h' _ => ?_⟩, rfl⟩)
  have h1 := norm_sub_norm_le (exp ((2 * Real.pi * t : ℝ) * I)) pq.1.2
  rw [norm_exp_ofReal_mul_I] at h1
  linarith [(T.norm_pairs pq h').1, T.tubeRadius_lt_radius]

end DiscEmbedding
