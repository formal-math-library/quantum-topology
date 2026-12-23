/-
Embeddings of plain cubes into an open set off the axis against configurations in it.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreConfigurations

/-!
# Configurations in an open set off the axis

For an open set of the coordinates that avoids the axis, the embeddings of plain cubes with
values in it are homotopy equivalent to the configurations of distinct points in it, by taking
centres.  For the collar of the axis this compares embeddings of plain cubes in the collar with
those in a marked cube.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_configsIn`: the homotopy equivalence.
-/

open CategoryTheory Topology Set Metric FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension FactorizationHomology.CubeDeformation
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} (a b : MarkedCubes d n) (W : Set (Fin n → ℝ))

/-- Marked embeddings with values over `W`. -/
abbrev EmbeddingsIn : Type := {e : a ⟶ b // ∀ p, (e.1.map p).2.1 ∈ W}

/-- Configurations over `W`. -/
abbrev ConfigsIn : Type := {x : configs a b // ∀ c, (x.1 c).2.1 ∈ W}

variable {a b W}

/-- The centres of an embedding over `W` lie over `W`. -/
def centresIn : C(EmbeddingsIn a b W, ConfigsIn a b W) :=
  ⟨fun e => ⟨centres e.1, fun c => e.2 (c, origin)⟩,
    (continuous_centres.comp continuous_subtype_val).subtype_mk _⟩

/-- The condition that `W` is open and avoids the axis, and that the source is plain. -/
structure IsPlainOpen (a : MarkedCubes d n) (W : Set (Fin n → ℝ)) : Prop where
  /-- No cube of the source is marked. -/
  plain : ∀ c, a.marked c = false
  /-- The set is open. -/
  isOpen : IsOpen W
  /-- The set avoids the axis. -/
  notMem_axis : ∀ x ∈ W, x ∉ axis d n

namespace IsPlainOpen

variable (hW : IsPlainOpen a W)
include hW

/-- The complement of `W` is not empty. -/
theorem compl_nonempty : Wᶜ.Nonempty :=
  ⟨0, fun h => hW.notMem_axis 0 h fun _ _ => rfl⟩

/-- An embedding of the cubes with values over `W` respects the subspace. -/
theorem isMarkedEmbedding {e : Emb1 (Sum.inl a.card : Piece n) (Sum.inl b.card)}
    (he : ∀ p, (e.map p).2.1 ∈ W) : MarkedCubes.IsMarkedEmbedding a b e :=
  ⟨fun p => iff_of_false (fun h => hW.notMem_axis _ (he p) h.2)
      fun h => Bool.false_ne_true ((hW.plain p.1).symm.trans h.1),
    fun p hp => absurd ((hW.plain p.1).symm.trans hp.1) Bool.false_ne_true⟩

/-- The distance to the complement of `W` is positive on `W`. -/
theorem infDist_pos {x : Fin n → ℝ} (hx : x ∈ W) : 0 < infDist x Wᶜ :=
  (hW.isOpen.isClosed_compl.notMem_iff_infDist_pos hW.compl_nonempty).1 fun h => h hx

/-- The distance to the complement of `W` is at most the distance to the axis. -/
theorem infDist_le (x : Fin n → ℝ) : infDist x Wᶜ ≤ ‖rest d n x‖ := by
  have h : x - rest d n x ∈ Wᶜ := fun h =>
    hW.notMem_axis _ h ((mem_axis_iff _).2 (by simp [rest_rest]))
  exact (infDist_le_dist_of_mem h).trans (le_of_eq (by rw [dist_eq_norm, sub_sub_cancel]))

end IsPlainOpen

/-- A point nearer to a point than the complement of `W` lies in `W`. -/
theorem mem_of_dist_lt_infDist {x y : Fin n → ℝ} (h : dist y x < infDist x Wᶜ) : y ∈ W := by
  by_contra hy
  have h' : infDist x Wᶜ ≤ dist x y := infDist_le_dist_of_mem hy
  rw [dist_comm] at h
  linarith

variable (hW : IsPlainOpen a W)

/-- The radius about a point over `W`: the canonical one, at most the distance to the
complement. -/
def radiusIn (x : ConfigsIn a b W) (c : Fin a.card) : ℝ :=
  min (canonicalRadius x.1 c) (infDist (x.1.1 c).2.1 Wᶜ)

include hW in
/-- The radii about points over `W` are admissible. -/
theorem isRadii_radiusIn (x : ConfigsIn a b W) : IsRadii x.1 (radiusIn x) := fun c => by
  obtain ⟨h1, h2, h3, h4⟩ := isRadii_canonicalRadius x.1 c
  have hle : ∀ v, radiusIn x v ≤ canonicalRadius x.1 v := fun v => min_le_left _ _
  refine ⟨lt_min h1 (hW.infDist_pos (x.2 c)), ?_,
    fun c' hc he => (add_le_add (hle c) (hle c')).trans (h3 c' hc he),
    fun hc hb => (hle c).trans (h4 hc hb)⟩
  linarith [hle c]

/-- Balls of radii below the distance to the complement have values over `W`. -/
theorem ball_mem {q : RadiiConfigs a b} (hq : ∀ c, q.1.2 c ≤ infDist (q.1.1.1 c).2.1 Wᶜ)
    (p : a.pts) : ((ball q).1.map p).2.1 ∈ W := by
  obtain ⟨c, y⟩ := p
  refine mem_of_dist_lt_infDist ((?_ : dist _ _ < q.1.2 c).trans_le (hq c))
  change dist ((ballRect q c).apply y).1 _ < _
  rw [ballRect_apply, dist_eq_norm, add_sub_cancel_left]
  exact norm_smul_cube_lt (q.2 c).1 y

/-- The balls about the points over `W`. -/
def ballsIn : C(ConfigsIn a b W, EmbeddingsIn a b W) :=
  ⟨fun x => ⟨ball ⟨(x.1, radiusIn x), isRadii_radiusIn hW x⟩,
      ball_mem fun _ => min_le_right _ _⟩,
    (continuous_ball.comp ((continuous_subtype_val.prodMk (continuous_pi fun c =>
      (((continuous_apply c).comp continuous_canonicalRadius).comp continuous_subtype_val).min
        ((continuous_infDist_pt _).comp ((continuous_snd_configs c).comp
          continuous_subtype_val)))).subtype_mk _)).subtype_mk _⟩

/-- The small radii of an embedding over `W`, at most half the distance to the complement. -/
def smallIn (e : EmbeddingsIn a b W) : Small n a.card b.card :=
  toSmall (fun c => ⟨infDist (centre e.1.1 c) Wᶜ, hW.infDist_pos (e.2 (c, origin))⟩, e.1.1)

/-- The small radii are continuous. -/
theorem continuous_smallIn :
    Continuous fun e : EmbeddingsIn a b W => smallIn hW e :=
  continuous_toSmall.comp ((continuous_pi fun c => ((continuous_infDist_pt _).comp
    ((continuous_centre c).comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
      _).prodMk (continuous_subtype_val.comp continuous_subtype_val))

/-- The reach is at most half the distance to the complement. -/
theorem reach_smallIn_le (e : EmbeddingsIn a b W) (c : Fin a.card) :
    reach (smallIn hW e).1.1 (smallIn hW e).1.2 c ≤ infDist (centre e.1.1 c) Wᶜ / 2 :=
  reach_toSmall_le (fun c => ⟨infDist (centre e.1.1 c) Wᶜ, hW.infDist_pos (e.2 (c, origin))⟩,
    e.1.1) c

/-- The small radii are at most the distance to the complement. -/
theorem smallIn_radius_le (e : EmbeddingsIn a b W) (c : Fin a.card) :
    (smallIn hW e).1.2 c ≤ infDist (centre e.1.1 c) Wᶜ := by
  have h := reach_smallIn_le hW e c
  have h' : (smallIn hW e).1.2 c ≤ reach (smallIn hW e).1.1 (smallIn hW e).1.2 c :=
    le_mul_of_one_le_right ((smallIn hW e).2 c).1.1.le
      (by linarith [bound_nonneg (smallIn hW e).1.1 c])
  linarith [infDist_nonneg (x := centre e.1.1 c) (s := Wᶜ)]

/-- The small radii of an embedding over `W` are admissible at its centres. -/
theorem isRadii_smallIn (e : EmbeddingsIn a b W) :
    IsRadii (centres e.1) (smallIn hW e).1.2 := fun c => by
  obtain ⟨⟨h0, -⟩, h2, h3⟩ := (smallIn hW e).2 c
  have hr : ∀ v, (smallIn hW e).1.2 v ≤ reach (smallIn hW e).1.1 (smallIn hW e).1.2 v := fun v =>
    le_mul_of_one_le_right ((smallIn hW e).2 v).1.1.le
      (by linarith [bound_nonneg (smallIn hW e).1.1 v])
  refine ⟨h0, ?_, fun c' hc he => (add_le_add (hr c) (hr c')).trans (h3 c' hc he), fun _ _ =>
    (smallIn_radius_le hW e c).trans (hW.infDist_le _)⟩
  have h : ‖centre e.1.1 c‖ + reach (smallIn hW e).1.1 (smallIn hW e).1.2 c ≤ 1 := h2
  change ‖centre e.1.1 c‖ + _ ≤ 1
  linarith [hr c]

/-- The shrunk embeddings stay over `W`. -/
def shrunkIn (e : EmbeddingsIn a b W) (τ : I) : EmbeddingsIn a b W :=
  have h : ∀ p, ((shrunk (smallIn hW e) τ).map p).2.1 ∈ W := fun p => by
    obtain ⟨p', hp⟩ := range_shrunk_subset (smallIn hW e) τ ⟨p, rfl⟩
    exact hp ▸ e.2 p'
  ⟨⟨shrunk (smallIn hW e) τ, hW.isMarkedEmbedding h⟩, h⟩

/-- The linearised embeddings stay over `W`. -/
theorem linearised_mem (e : EmbeddingsIn a b W) (p : Stage) (z : a.pts) :
    ((linearised (smallIn hW e) p).map z).2.1 ∈ W := by
  obtain ⟨c, y⟩ := z
  refine mem_of_dist_lt_infDist (x := centre e.1.1 c) ?_
  have h := norm_linPoint_sub_lt (smallIn hW e) p c y
  rw [← dist_eq_norm] at h
  exact h.trans_le ((reach_smallIn_le hW e c).trans (half_le_self infDist_nonneg))

/-- An embedding over `W` linearised at the stage `p`. -/
def linearisedIn (e : EmbeddingsIn a b W) (p : Stage) : EmbeddingsIn a b W :=
  ⟨⟨linearised (smallIn hW e) p, hW.isMarkedEmbedding (linearised_mem hW e p)⟩,
    linearised_mem hW e p⟩

/-- The linearisation at the centres consists of the balls with the small radii. -/
theorem linearisedIn_lastStage (e : EmbeddingsIn a b W) :
    (linearisedIn hW e lastStage).1 =
      ball ⟨(centres e.1, (smallIn hW e).1.2), isRadii_smallIn hW e⟩ := by
  refine Subtype.ext (Emb1.eq_of_isRect_of_map_eq
    (isRect_linearised_of_eq_zero (smallIn hW e) (p := lastStage) rfl) (ballEmb _).2
    (ContinuousMap.ext fun p => ?_))
  obtain ⟨c, y⟩ := p
  refine Prod.ext rfl (Subtype.ext ?_)
  change linPoint (smallIn hW e) lastStage c y.1 = ((ballRect _ c).apply y).1
  rw [ballRect_apply, linPoint, slope_of_eq_zero _ _ (p := lastStage) rfl,
    show matrixAt (smallIn hW e).1.1 c 0 lastStage.1.2 = 1 from matrixAt_zero _ _ _]
  rfl

include hW in
/-- **Embeddings of plain cubes over `W` are configurations over `W` up to homotopy.** -/
theorem exists_homotopyEquiv_configsIn :
    ∃ E : ContinuousMap.HomotopyEquiv (EmbeddingsIn a b W) (ConfigsIn a b W),
      ∀ e, E.toFun e = centresIn e := by
  refine ⟨⟨centresIn, ballsIn hW, ?_, ?_⟩, fun _ => rfl⟩
  · have hs := continuous_smallIn (b := b) hW
    let f₁ : C(EmbeddingsIn a b W, EmbeddingsIn a b W) :=
      ⟨fun e => shrunkIn hW e 1,
        ((continuous_shrunk.comp (hs.prodMk continuous_const)).subtype_mk _).subtype_mk _⟩
    let f₂ : C(EmbeddingsIn a b W, EmbeddingsIn a b W) :=
      ⟨fun e => linearisedIn hW e lastStage,
        ((continuous_linearised.comp (hs.prodMk continuous_const)).subtype_mk _).subtype_mk _⟩
    let A : ContinuousMap.Homotopy (ContinuousMap.id (EmbeddingsIn a b W)) f₁ :=
      { toFun := fun q => shrunkIn hW q.2 q.1
        continuous_toFun := ((continuous_shrunk.comp
          ((hs.comp continuous_snd).prodMk continuous_fst)).subtype_mk _).subtype_mk _
        map_zero_left := fun e => Subtype.ext (Subtype.ext (shrunk_zero (smallIn hW e)))
        map_one_left := fun _ => rfl }
    let B : ContinuousMap.Homotopy f₁ f₂ :=
      { toFun := fun q => linearisedIn hW q.2 (stageAt q.1)
        continuous_toFun := ((continuous_linearised.comp ((hs.comp continuous_snd).prodMk
          (continuous_stageAt.comp continuous_fst))).subtype_mk _).subtype_mk _
        map_zero_left := fun e => Subtype.ext (Subtype.ext (by
          change linearised (smallIn hW e) (stageAt 0) = shrunk (smallIn hW e) 1
          rw [stageAt_zero, shrunk_one]))
        map_one_left := fun e => congrArg (linearisedIn hW e)
          (Subtype.ext (Prod.ext (projIcc_of_le_left zero_le_one (by simp))
            (projIcc_of_le_left zero_le_one (by simp)))) }
    let K : ContinuousMap.Homotopy ((ballsIn hW).comp centresIn) f₂ :=
      { toFun := fun q => ⟨ball ⟨(centres q.2.1, fun c => (1 - (q.1 : ℝ)) *
            radiusIn (centresIn q.2) c + q.1 * (smallIn hW q.2).1.2 c),
          isRadii_convex (isRadii_radiusIn hW (centresIn q.2)) (isRadii_smallIn hW q.2) q.1⟩,
          ball_mem fun c => by
            have hle : radiusIn (centresIn q.2) c ≤ infDist (centre q.2.1.1 c) Wᶜ :=
              min_le_right _ _
            have hle' := smallIn_radius_le hW q.2 c
            have := q.1.2.1
            have := q.1.2.2
            change (1 - (q.1 : ℝ)) * _ + _ ≤ infDist (centre q.2.1.1 c) Wᶜ
            nlinarith⟩
        continuous_toFun := by
          have hr : ∀ c, Continuous fun e : EmbeddingsIn a b W => radiusIn (centresIn e) c :=
            fun c => (((continuous_apply c).comp continuous_canonicalRadius).comp
              (continuous_subtype_val.comp (map_continuous centresIn))).min
                ((continuous_infDist_pt _).comp ((continuous_snd_configs c).comp
                  (continuous_subtype_val.comp (map_continuous centresIn))))
          exact (continuous_ball.comp ((((continuous_centres.comp continuous_subtype_val).comp
            continuous_snd).prodMk (continuous_pi fun c =>
              ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                ((hr c).comp continuous_snd)).add
              ((continuous_subtype_val.comp continuous_fst).mul
                ((continuous_small_radius c).comp (hs.comp continuous_snd))))
            ).subtype_mk _)).subtype_mk _
        map_zero_left := fun e => Subtype.ext (congrArg ball (Subtype.ext (Prod.ext rfl
          (funext fun c => by simp))))
        map_one_left := fun e => Subtype.ext (by
          change ball _ = (linearisedIn hW e lastStage).1
          rw [linearisedIn_lastStage hW e]
          exact congrArg ball (Subtype.ext (Prod.ext rfl (funext fun c => by simp)))) }
    exact ⟨K.trans (A.trans B).symm⟩
  · rw [show centresIn.comp (ballsIn hW) = ContinuousMap.id (ConfigsIn a b W) from
      ContinuousMap.ext fun x => Subtype.ext (centres_ball _)]

end FieldTheoryResults.DefectTriple

end
