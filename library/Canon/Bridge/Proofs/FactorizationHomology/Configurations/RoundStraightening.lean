/-
Tame families of embeddings of planes straightened to configurations of round discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Deformation
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.RoundEmbeddings
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath

/-!
# Straightening embeddings of planes in planes

A compact tame family of embeddings of planes in planes is shrunk about the centres and deformed
there into configurations of round discs; round embeddings stay round. So every embedding is
tamely joined to a configuration, and a tame path between configurations is homotopic to the
image of a path of configurations.

## Main results

* `FactorizationHomology.Bridge.exists_straightening_embedding`
* `FactorizationHomology.Bridge.exists_tame_spreadConfig`
* `FactorizationHomology.Bridge.exists_homotopic_of_isTame`
-/

universe u

open CategoryTheory Set Metric Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {m n : ℕ} {T : Type*} [TopologicalSpace T]

theorem continuous_discRead {H : T → PlanesEmbedding m n} (hH : IsTame H) (i : Fin m) :
    Continuous fun q : T × ℂ => discRead (H q.1) i q.2 :=
  isPlaneEmbedding_squeeze_one.contDiff.continuous.comp (hH.continuous_map i)

theorem continuous_fderiv_discRead {H : T → PlanesEmbedding m n} (hH : IsTame H) (i : Fin m) :
    Continuous fun q : T × ℂ => fderiv ℝ (discRead (H q.1) i) q.2 := by
  have e : ∀ q : T × ℂ, fderiv ℝ (discRead (H q.1) i) q.2 =
      (fderiv ℝ (squeeze 1) (complexMap (H q.1) i q.2)).comp
        (fderiv ℝ (complexMap (H q.1) i) q.2) := fun q =>
    fderiv_comp q.2 (isPlaneEmbedding_squeeze_one.differentiable _)
      ((isPlaneEmbedding_complexMap _ i).differentiable _)
  simp only [e]
  exact ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp
    (hH.continuous_map i)).clm_comp (hH.continuous_fderiv i)

/-- The gaps about the centres of a compact tame family are bounded below. -/
theorem exists_readCentre_gap [CompactSpace T] {H : T → PlanesEmbedding m n} (hH : IsTame H)
    (t₀ : T) : ∃ R : ℝ, 0 < R ∧ (∀ t i, ‖readCentre (H t) i‖ + R ≤ 1) ∧
      ∀ t i j, i ≠ j → (H t₀).index i = (H t₀).index j →
        2 * R ≤ ‖readCentre (H t) i - readCentre (H t) j‖ := by
  classical
  let g : T × (Fin m × Fin m) → ℝ := fun q => min (1 - ‖readCentre (H q.1) q.2.1‖)
    (if q.2.1 ≠ q.2.2 ∧ (H t₀).index q.2.1 = (H t₀).index q.2.2 then
      ‖readCentre (H q.1) q.2.1 - readCentre (H q.1) q.2.2‖ / 2 else 1)
  have hc : ∀ i, Continuous fun t => readCentre (H t) i := fun i =>
    (continuous_discRead hH i).comp (f := fun t => (t, (0 : ℂ))) (by fun_prop)
  have hg : Continuous g := continuous_prod_of_discrete_right.2 fun p => by
    refine ((continuous_const.sub (hc p.1).norm)).min ?_
    dsimp only
    split_ifs
    · exact ((hc p.1).sub (hc p.2)).norm.div_const 2
    · exact continuous_const
  have hpos : ∀ q ∈ (univ : Set (T × (Fin m × Fin m))), (0 : ℝ) < g q := fun q _ => by
    refine lt_min (sub_pos.2 (norm_discRead_lt _ _ _)) ?_
    split_ifs with h
    · refine half_pos (norm_pos_iff.2 (sub_ne_zero.2 (discRead_ne _ h.1 ?_ 0 0)))
      rw [hH.index_eq q.1 t₀, hH.index_eq q.1 t₀ q.2.2]
      exact h.2
    · exact one_pos
  obtain ⟨R, hR, hle⟩ := isCompact_univ.exists_forall_le' hg.continuousOn hpos
  refine ⟨R, hR, fun t i => ?_, fun t i j hij h => ?_⟩
  · linarith [(hle (t, i, i) trivial).trans (min_le_left _ _)]
  · have h' := (hle (t, i, j) trivial).trans (min_le_right _ _)
    rw [if_pos ⟨hij, h⟩] at h'
    linarith

theorem norm_add_deform_ne {c c' d d' : ℂ} {R : ℝ} (h : 2 * R ≤ ‖c - c'‖) (hd : ‖d‖ < R)
    (hd' : ‖d'‖ < R) : c + d ≠ c' + d' := fun e => by
  rw [show c - c' = d' - d by linear_combination e] at h
  linarith [norm_sub_le d' d]

/-- A tame family of embeddings shrunk about the centres by nonzero factors. -/
theorem exists_shrunk_embeddings {T' : Type*} [TopologicalSpace T'] {H : T → PlanesEmbedding m n}
    (hH : IsTame H) (t₀ : T) (ψ : C(T', T)) (φ : C(T', ℝ)) (hφ : ∀ x, φ x ≠ 0) :
    ∃ A : T' → PlanesEmbedding m n, IsTame A ∧ ∀ x, (A x).index = (H t₀).index ∧
      ∀ i v, discRead (A x) i v = discRead (H (ψ x)) i (shrinkMap (φ x) v) := by
  let g : T' → Fin m → ℂ → ℂ := fun x i => discRead (H (ψ x)) i ∘ shrinkMap (φ x)
  have hg : ∀ x i, IsPlaneEmbedding (g x i) := fun x i =>
    (isPlaneEmbedding_discRead (H (ψ x)) i).comp (isPlaneEmbedding_shrinkMap (hφ x))
  have hb : ∀ x i v, ‖g x i v‖ < 1 := fun x i v => norm_discRead_lt (H (ψ x)) i (shrinkMap (φ x) v)
  have ha : ∀ x i j, i ≠ j → (H t₀).index i = (H t₀).index j → ∀ v w, g x i v ≠ g x j w :=
    fun x i j hij h v w => discRead_ne (H (ψ x)) hij
      (by rw [hH.index_eq (ψ x) t₀ i, hH.index_eq (ψ x) t₀ j]; exact h) (shrinkMap (φ x) v)
        (shrinkMap (φ x) w)
  have hp : Continuous fun q : T' × ℂ => (ψ q.1, shrinkMap (φ q.1) q.2) :=
    (ψ.continuous.comp continuous_fst).prodMk (continuous_uncurry_shrinkMap.comp
      (f := fun q : T' × ℂ => (φ q.1, q.2)) (by fun_prop))
  refine ⟨_, isTame_ofDiscRead (H t₀).index g hg hb ha
    (fun i => ((continuous_discRead hH i).comp hp :)) fun i => ?_,
    fun x => ⟨rfl, fun i v => congrFun (discRead_ofDiscRead ..) v⟩⟩
  have e : ∀ q : T' × ℂ, fderiv ℝ (g q.1 i) q.2 =
      (fderiv ℝ (discRead (H (ψ q.1)) i) (shrinkMap (φ q.1) q.2)).comp
        (fderiv ℝ (shrinkMap (φ q.1)) q.2) := fun q =>
    fderiv_comp q.2 ((isPlaneEmbedding_discRead (H (ψ q.1)) i).differentiable _)
      ((isPlaneEmbedding_shrinkMap (hφ q.1)).differentiable _)
  simp only [e]
  exact ((continuous_fderiv_discRead hH i).comp hp).clm_comp
    (continuous_fderiv_shrinkMap.comp (f := fun q : T' × ℂ => (φ q.1, q.2)) (by fun_prop))

/-- A compact tame family, shrunk by one small factor, deformed into round discs. -/
theorem exists_deformed_embeddings [CompactSpace T] {H : T → PlanesEmbedding m n} (hH : IsTame H)
    (t₀ : T) :
    ∃ u ∈ Ioc (0 : ℝ) (1 / 2), ∃ B : T × I → PlanesEmbedding m n, IsTame B ∧
      ∀ x, (B x).index = (H t₀).index ∧ ∀ i v, discRead (B x) i v =
        readCentre (H x.1) i + deformMap (discRead (H x.1) i) u x.2 v := by
  let f : T × Fin m → ℂ → ℂ := fun q => discRead (H q.1) q.2
  have hf : ∀ q, ContDiff ℝ ∞ (f q) := fun q =>
    (isPlaneEmbedding_discRead (H q.1) q.2).contDiff
  have hdet : ∀ q z, 0 < LinearMap.det (fderiv ℝ (f q) z : ℂ →ₗ[ℝ] ℂ) :=
    fun q z => (isPlaneEmbedding_discRead (H q.1) q.2).det_pos z
  have hc : Continuous fun q : (T × Fin m) × ℂ => fderiv ℝ (f q.1) q.2 :=
    ((continuous_prod_of_discrete_left
      (f := fun q : Fin m × (T × ℂ) => fderiv ℝ (f (q.2.1, q.1)) q.2.2)).2
        (continuous_fderiv_discRead hH)).comp
      (f := fun q : (T × Fin m) × ℂ => (q.1.2, (q.1.1, q.2))) (by fun_prop)
  obtain ⟨R, hR, hin, hsep⟩ := exists_readCentre_gap hH t₀
  obtain ⟨u, hu, hsmall, -⟩ := exists_deform_scale hf hdet hc hR
  let g : T × I → Fin m → ℂ → ℂ := fun x i v =>
    readCentre (H x.1) i + deformMap (f (x.1, i)) u x.2 v
  have hg : ∀ x i, IsPlaneEmbedding (g x i) := fun x i =>
    (isPlaneEmbedding_deformMap (hf (x.1, i)) (hdet (x.1, i)) hu le_rfl
      (isPlaneEmbedding_discRead (H x.1) i).injective.injOn x.2).const_add (readCentre (H x.1) i)
  have hb : ∀ x i v, ‖g x i v‖ < 1 := fun x i v => lt_of_le_of_lt (norm_add_le _ _)
    (by linarith [hsmall (x.1, i) x.2 v, hin x.1 i])
  have ha : ∀ x i j, i ≠ j → (H t₀).index i = (H t₀).index j → ∀ v w, g x i v ≠ g x j w :=
    fun x i j hij h v w => norm_add_deform_ne (hsep x.1 i j hij h) (hsmall (x.1, i) x.2 v)
      (hsmall (x.1, j) x.2 w)
  have hp : ∀ i : Fin m, Continuous fun q : (T × I) × ℂ => (((q.1.1, i), q.1.2), q.2) :=
    fun i => by fun_prop
  refine ⟨u, hu, _, isTame_ofDiscRead (H t₀).index g hg hb ha (fun i => ?_) fun i => ?_,
    fun x => ⟨rfl, fun i v => congrFun (discRead_ofDiscRead ..) v⟩⟩
  · exact Continuous.add (((continuous_discRead hH i).comp
      (f := fun q : (T × I) × ℂ => (q.1.1, (0 : ℂ))) (by fun_prop)) :)
        (((continuous_deformMap hdet hc u).comp (hp i)) :)
  · simp only [g, fderiv_const_add]
    exact (((continuous_fderiv_deformMap hf hdet hc u).comp (hp i)) :)

/-- Over a compact tame family: shrinking, then deformation into configurations of round discs.
Embeddings that are round at the beginning are round throughout. -/
theorem exists_straightening_embedding [CompactSpace T] [Nonempty T]
    {H : T → PlanesEmbedding m n} (hH : IsTame H) :
    ∃ A B : T × I → PlanesEmbedding m n, IsTame A ∧ IsTame B ∧ (∀ t, A (t, 0) = H t) ∧
      (∀ t, A (t, 1) = B (t, 0)) ∧ (∀ t, IsRoundEmbedding (B (t, 1))) ∧
      ∀ t, IsRoundEmbedding (H t) →
        ∀ s, IsRoundEmbedding (A (t, s)) ∧ IsRoundEmbedding (B (t, s)) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨u, hu, B, hB, hBx⟩ := exists_deformed_embeddings hH t₀
  obtain ⟨A, hA, hAx⟩ := exists_shrunk_embeddings hH t₀ ⟨Prod.fst, continuous_fst⟩
    (⟨fun x : T × I => 1 - (x.2 : ℝ) + x.2 * u, by fun_prop⟩ : C(T × I, ℝ)) fun x => ne_of_gt <| by
      show 0 < 1 - (x.2 : ℝ) + x.2 * u
      rcases x.2.2.2.eq_or_lt with h | h
      · simp [h, hu.1]
      · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg x.2.2.1 hu.1.le)
  have hAread : ∀ x i v, discRead (A x) i v =
      discRead (H x.1) i (shrinkMap (1 - (x.2 : ℝ) + x.2 * u) v) := fun x i v => (hAx x).2 i v
  refine ⟨A, B, hA, hB, fun t => ?_, fun t => ?_, fun t i => ?_, fun t ht s => ⟨fun i => ?_,
    fun i => ?_⟩⟩
  · refine eq_of_discRead ((hAx _).1.trans (funext fun i => hH.index_eq t₀ t i)) fun i v => ?_
    simp [hAread, shrinkMap_one]
  · refine eq_of_discRead ((hAx _).1.trans (hBx _).1.symm) fun i v => ?_
    rw [hAread, (hBx _).2, deformMap_zero (isPlaneEmbedding_discRead (H t) i).contDiff]
    simp [readCentre]
  · exact ⟨_, _, funext fun v => ((hBx (t, 1)).2 i v).trans (by
      rw [deformMap_one (isPlaneEmbedding_discRead (H t) i).det_pos])⟩
  · obtain ⟨c, a, ha⟩ := ht i
    refine ⟨c, a * ((1 - (s : ℝ) + s * u : ℝ) : ℂ), funext fun v => ?_⟩
    have hw : |1 - (s : ℝ) + s * u| ≤ 1 := abs_le.2
      ⟨by nlinarith [s.2.1, s.2.2, hu.1, mul_nonneg s.2.1 hu.1.le],
        by nlinarith [s.2.1, hu.2]⟩
    simp only [hAread, ha, squeeze_one_shrinkMap hw, Complex.real_smul]
    ring
  · obtain ⟨c, a, ha⟩ := ht i
    refine ⟨c, (u : ℂ) * a, funext fun v => ((hBx (t, s)).2 i v).trans ?_⟩
    simp only [readCentre, ha]
    rw [deformMap_round c a ⟨hu.1.le, hu.2.trans (by norm_num)⟩, squeeze_apply_zero]
    ring

/-- An embedding of planes is tamely joined to a configuration of round discs. -/
theorem exists_tame_spreadConfig (f : PlanesEmbedding m n) :
    ∃ (c : Canon.DiscConfiguration m n) (H : I → PlanesEmbedding m n),
      IsTame H ∧ H 0 = f ∧ H 1 = spreadConfig c := by
  obtain ⟨A, B, hA, hB, hA0, hAB, hB1, -⟩ :=
    exists_straightening_embedding (isTame_const (T := Unit) f)
  refine ⟨(hB1 ()).config, transFamily (fun s => A ((), s)) fun s => B ((), s),
    IsTame.trans (hA.comp_right (by fun_prop)) (hB.comp_right (by fun_prop)) (hAB ()), ?_, ?_⟩
  · rw [transFamily_zero, hA0]
  · rw [transFamily_one, (hB1 ()).spreadConfig_config]

/-- The far end and the two sides of a square are homotopic to its near end. -/
theorem homotopic_sides_of_square {Z : Type*} [TopologicalSpace Z] (G : C(I × I, Z)) {a b c d : Z}
    (p : Path a b) (q : Path c d) (l : Path a c) (m : Path b d) (hp : ∀ t, p t = G (t, 0))
    (hq : ∀ t, q t = G (t, 1)) (hl : ∀ s, l s = G (0, s)) (hm : ∀ s, m s = G (1, s)) :
    p.Homotopic (l.trans (q.trans m.symm)) :=
  calc p.Homotopic (p.trans (Path.refl _)) := Path.Homotopic.symm ⟨Path.Homotopy.transRefl p⟩
    _ |>.Homotopic (p.trans (m.trans m.symm)) :=
        (Path.Homotopic.refl p).hcomp ⟨Path.Homotopy.reflTransSymm m⟩
    _ |>.Homotopic ((p.trans m).trans m.symm) :=
        Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩
    _ |>.Homotopic _ :=
        ((Canon.trans_homotopic_trans_of_square G p q l m hp hq hl hm).hcomp
          (Path.Homotopic.refl _)).trans ⟨Path.Homotopy.transAssoc _ _ _⟩

/-- A tame path between configurations of round discs is homotopic to the image of a path of
configurations. -/
theorem exists_homotopic_of_isTame {Z : Type*} [TopologicalSpace Z]
    (Φ : PlanesEmbedding m n → Z)
    (hΦ : ∀ {S : Type} [TopologicalSpace S] {H : S → PlanesEmbedding m n},
      IsTame H → Continuous fun x => Φ (H x))
    (hι : Continuous fun c : Canon.DiscConfiguration m n => Φ (spreadConfig c))
    {c c' : Canon.DiscConfiguration m n} {H : I → PlanesEmbedding m n} (hH : IsTame H)
    (h₀ : H 0 = spreadConfig c) (h₁ : H 1 = spreadConfig c')
    (p : Path (Φ (spreadConfig c)) (Φ (spreadConfig c'))) (hp : ∀ t, p t = Φ (H t)) :
    ∃ δ : Path c c', p.Homotopic (δ.map hι) := by
  obtain ⟨A, B, hA, hB, hA0, hAB, hB1, hround⟩ := exists_straightening_embedding hH
  have r0 := hround 0 (h₀ ▸ isRoundEmbedding_spreadConfig c)
  have r1 := hround 1 (h₁ ▸ isRoundEmbedding_spreadConfig c')
  have hfst : ∀ (e : I), Continuous fun s : I => (e, s) := fun e => by fun_prop
  have hcA : ∀ (e : I) (h : ∀ s, IsRoundEmbedding (A (e, s))),
      Continuous fun s => (h s).config := fun e h => (hA.comp_right (hfst e)).continuous_config h
  have hcB : ∀ (e : I) (h : ∀ s, IsRoundEmbedding (B (e, s))),
      Continuous fun s => (h s).config := fun e h => (hB.comp_right (hfst e)).continuous_config h
  have hmid : ∀ (e : I) (ha : IsRoundEmbedding (A (e, 1))) (hb : IsRoundEmbedding (B (e, 0))),
      hb.config = ha.config := fun e ha hb =>
    hb.config_eq ((hAB e).symm.trans ha.spreadConfig_config.symm)
  let a₀ : Path c (r0 1).1.config :=
    ⟨⟨_, hcA 0 fun s => (r0 s).1⟩, (r0 0).1.config_eq ((hA0 0).trans h₀), rfl⟩
  let b₀ : Path (r0 1).1.config (hB1 0).config :=
    ⟨⟨_, hcB 0 fun s => (r0 s).2⟩, hmid 0 (r0 1).1 (r0 0).2, rfl⟩
  let a₁ : Path c' (r1 1).1.config :=
    ⟨⟨_, hcA 1 fun s => (r1 s).1⟩, (r1 0).1.config_eq ((hA0 1).trans h₁), rfl⟩
  let b₁ : Path (r1 1).1.config (hB1 1).config :=
    ⟨⟨_, hcB 1 fun s => (r1 s).2⟩, hmid 1 (r1 1).1 (r1 0).2, rfl⟩
  let q : Path (hB1 0).config (hB1 1).config :=
    ⟨⟨_, (hB.comp_right (φ := fun t : I => (t, (1 : I))) (by fun_prop)).continuous_config hB1⟩,
      rfl, rfl⟩
  let M : Path (Φ (spreadConfig (r0 1).1.config)) (Φ (spreadConfig (r1 1).1.config)) :=
    ⟨⟨fun t => Φ (B (t, 0)),
      hΦ (hB.comp_right (φ := fun t : I => (t, (0 : I))) (by fun_prop))⟩,
      congrArg Φ
        ((hAB 0).symm.trans (r0 1).1.spreadConfig_config.symm),
      congrArg Φ
        ((hAB 1).symm.trans (r1 1).1.spreadConfig_config.symm)⟩
  have eA : p.Homotopic ((a₀.map hι).trans (M.trans (a₁.map hι).symm)) :=
    homotopic_sides_of_square ⟨_, hΦ hA⟩ p M _ _
      (fun t => (hp t).trans (congrArg Φ (hA0 t).symm))
      (fun t => congrArg Φ (hAB t).symm)
      (fun s => congrArg Φ (r0 s).1.spreadConfig_config)
      fun s => congrArg Φ (r1 s).1.spreadConfig_config
  have eB : M.Homotopic ((b₀.map hι).trans ((q.map hι).trans (b₁.map hι).symm)) :=
    homotopic_sides_of_square ⟨_, hΦ hB⟩ M (q.map hι) _ _
      (fun t => rfl)
      (fun t => congrArg Φ (hB1 t).spreadConfig_config)
      (fun s => congrArg Φ (r0 s).2.spreadConfig_config)
      fun s => congrArg Φ (r1 s).2.spreadConfig_config
  refine ⟨a₀.trans ((b₀.trans (q.trans b₁.symm)).trans a₁.symm), eA.trans ?_⟩
  rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans, ← Path.map_symm,
    ← Path.map_symm]
  exact (Path.Homotopic.refl _).hcomp (eB.hcomp (Path.Homotopic.refl _))

end FactorizationHomology.Bridge

end
