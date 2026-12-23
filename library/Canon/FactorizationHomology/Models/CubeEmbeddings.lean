import Canon.Lemmas.FactorizationHomology.CubeDeformation.Hom
import Canon.Lemmas.FactorizationHomology.Properties.Lift
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.FactorizationHomology.CubeAtPoint

/-!
# Embeddings of unions of cubes in pieces

Around finitely many points of an open part of a piece there is an embedded union of cubes in this
part.  An embedding of cubes in a manifold has a smooth inverse, so an embedding with smaller image
factors through it, and an embedding of cubes in cubes is joined by a path to a rectilinear one.
So, up to paths, any two unions of cubes around the same points have a common smaller one.

## Main results

* `FactorizationHomology.Emb1.hasSmoothInverse_cubes`: embeddings of cubes have smooth inverses.
* `FactorizationHomology.Emb1.exists_isRect_joined`: the deformation to rectilinear embeddings.
* `FactorizationHomology.Emb1.exists_cubes_range_subset`: cubes around finitely many points.
-/

open CategoryTheory Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- An invertible matrix followed by its inverse. -/
theorem GLn.inv_apply_apply (u : GLn n) (v : Fin n → ℝ) :
    ((u⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      ((u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) = v :=
  DFunLike.congr_fun u.inv_mul v

namespace Emb1

/-- An embedding of cubes in a framed manifold has a smooth inverse: its charts are immersions. -/
theorem hasSmoothInverse_cubes {k : ℕ} {M : FramedManifold n}
    (e : Emb1 (Sum.inl k : Piece n) (Sum.inr M)) : e.HasSmoothInverse := by
  classical
  intro r U f g hU hf hg hr
  choose h hh using hr
  have hhc : Continuous h := by
    refine e.isOpenEmbedding_map.isEmbedding.continuous_iff.2 ?_
    exact (Piece.continuous_of_incl_eq hf.continuousOn hg).congr fun y => (hh y).symm
  choose s F hF hG using (isEmb1_inl_iff.1 e.2).2.2
  let ν : (Fin n → ℝ) → ℝ := fun y => if hy : y ∈ U then ((h ⟨y, hy⟩).1 : ℝ) else 0
  let φ : (Fin n → ℝ) → Fin n → ℝ := fun y =>
    if hy : y ∈ U then ((h ⟨y, hy⟩).2 : Fin n → ℝ) else 0
  have key : ∀ y₀ : U, ContDiffAt ℝ ∞ φ y₀.1 ∧
      (ν =ᶠ[𝓝 y₀.1] fun _ => ((h y₀).1 : ℝ)) ∧
      ∀ v w : Fin n → ℝ, (Piece.incl (Sum.inr M) (g y₀), toInf r n (fderiv ℝ f y₀ v), w) ∈ M.graph →
        fderiv ℝ φ y₀ v = (((e.path (h y₀, 1))⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w := by
    intro y₀
    obtain ⟨y₀, hy₀⟩ := y₀
    set c := (h ⟨y₀, hy₀⟩).1 with hc
    set z₀ := (h ⟨y₀, hy₀⟩).2 with hz₀
    have hpz : h ⟨y₀, hy₀⟩ = (c, z₀) := rfl
    have hν : ∀ᶠ y in 𝓝 y₀, ∃ hy : y ∈ U, (h ⟨y, hy⟩).1 = c := by
      have h1 : ∀ᶠ y : U in 𝓝 ⟨y₀, hy₀⟩, (h y).1 = c :=
        (continuous_fst.comp hhc).continuousAt.eventually
          ((isOpen_discrete {c}).mem_nhds rfl)
      rw [nhds_subtype_eq_comap, eventually_comap] at h1
      filter_upwards [h1, hU.mem_nhds hy₀] with y hy hyU
      exact ⟨hyU, hy ⟨y, hyU⟩ rfl⟩
    let N := max r (s c)
    let G : (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) := fun z => padCLM (s c) N n (F c z)
    have hFat : ∀ z ∈ Cube n, ContDiffAt ℝ ∞ (F c) z := fun z hz =>
      (hF c).contDiffAt ((RectMap.isOpen_cube n).mem_nhds hz)
    have hGat : ContDiffAt ℝ ∞ G z₀.1 := (padCLM _ N n).contDiff.contDiffAt.comp _ (hFat _ z₀.2)
    let D := fderiv ℝ (F c) z₀.1
    have hGd : HasFDerivAt G ((padCLM (s c) N n).comp D) z₀.1 :=
      (padCLM _ N n).hasFDerivAt.comp _ ((hFat _ z₀.2).differentiableAt (by simp)).hasFDerivAt
    have hinj : Function.Injective ((padCLM (s c) N n).comp D) := by
      intro v v' hv
      have h1 : toInf (s c) n (D v) = toInf (s c) n (D v') := by
        rw [← toInf_padCLM (le_max_right r (s c)) (D v), ← toInf_padCLM (le_max_right r (s c)) (D v')]
        exact congrArg (toInf N n) hv
      have h2 := ((hG c z₀).2 v)
      rw [h1] at h2
      have h3 := M.coord_eq_of_mem h2 ((hG c z₀).2 v')
      have h4 := congrArg (((e.path ((c, z₀), 1))⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) h3
      exact (GLn.inv_apply_apply _ v).symm.trans (h4.trans (GLn.inv_apply_apply _ v'))
    obtain ⟨P₀, hP₀⟩ := LinearMap.exists_leftInverse_of_injective
      ((padCLM (s c) N n).comp D).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    let P := LinearMap.toContinuousLinearMap P₀
    let H : (Fin n → ℝ) → Fin n → ℝ := fun z => P (G z)
    have hHat : ContDiffAt ℝ ∞ H z₀.1 := P.contDiff.contDiffAt.comp _ hGat
    have hHd : HasFDerivAt H
        ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) z₀.1 :=
      (P.hasFDerivAt.comp _ hGd).congr_fderiv (ContinuousLinearMap.ext fun v =>
        LinearMap.congr_fun hP₀ v)
    have hfG : ∀ᶠ y in 𝓝 y₀, padCLM r N n (f y) = G (φ y) ∧ φ y ∈ Cube n := by
      filter_upwards [hν] with y ⟨hy, hyc⟩
      have h1 : φ y = ((h ⟨y, hy⟩).2 : Fin n → ℝ) := dif_pos hy
      refine ⟨toInf_injective N n ?_, h1 ▸ (h ⟨y, hy⟩).2.2⟩
      rw [toInf_padCLM (le_max_left _ _), toInf_padCLM (le_max_right _ _), h1, ← hg ⟨y, hy⟩,
        ← hh ⟨y, hy⟩, ← (hG c (h ⟨y, hy⟩).2).1, ← hyc]
      rfl
    have hφc : ContinuousAt φ y₀ := by
      have h1 : ContinuousOn φ U := continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp (continuous_snd.comp hhc)).congr fun y =>
          (dif_pos (c := (y : Fin n → ℝ) ∈ U)
            (t := fun hy => ((h ⟨y, hy⟩).2 : Fin n → ℝ)) (e := fun _ => 0) y.2).symm)
      exact h1.continuousAt (hU.mem_nhds hy₀)
    have hφ₀ : φ y₀ = z₀.1 := dif_pos hy₀
    have hinv : ∀ᶠ y in 𝓝 y₀,
        φ y = hHat.localInverse hHd (by simp) (P (padCLM r N n (f y))) := by
      have hleft := (hHat.hasStrictFDerivAt' hHd (by simp)).eventually_left_inverse
      have ht : Tendsto φ (𝓝 y₀) (𝓝 z₀.1) := hφ₀ ▸ hφc
      filter_upwards [hfG, ht.eventually hleft] with y hy hy'
      rw [hy.1]
      exact hy'.symm
    have hfat : ContDiffAt ℝ ∞ f y₀ := hf.contDiffAt (hU.mem_nhds hy₀)
    have hφat : ContDiffAt ℝ ∞ φ y₀ := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ hinv
      refine ContDiffAt.comp _ ?_ (P.contDiff.contDiffAt.comp _
        ((padCLM r N n).contDiff.contDiffAt.comp _ hfat))
      have h1 : P (padCLM r N n (f y₀)) = H z₀.1 := by
        rw [(hfG.self_of_nhds).1, hφ₀]
      change ContDiffAt ℝ ∞ (hHat.localInverse hHd (by simp)) (P (padCLM r N n (f y₀)))
      rw [h1]
      exact hHat.to_localInverse hHd (by simp)
    refine ⟨hφat, ?_, fun v w hw => ?_⟩
    · filter_upwards [hν] with y ⟨hy, hyc⟩
      change dite _ _ _ = _
      rw [dif_pos hy, hyc]
    · have hd1 : HasFDerivAt (fun y => G (φ y))
          (((padCLM (s c) N n).comp D).comp (fderiv ℝ φ y₀)) y₀ :=
        HasFDerivAt.comp y₀ (show HasFDerivAt G ((padCLM (s c) N n).comp D) (φ y₀) by
          rw [hφ₀]; exact hGd) (hφat.differentiableAt (by simp)).hasFDerivAt
      have hd2 : HasFDerivAt (fun y => G (φ y)) ((padCLM r N n).comp (fderiv ℝ f y₀)) y₀ :=
        ((padCLM r N n).hasFDerivAt.comp y₀ (hfat.differentiableAt (by simp)).hasFDerivAt
          ).congr_of_eventuallyEq (hfG.mono fun y hy => hy.1.symm)
      have hd3 := congrArg (toInf N n) (DFunLike.congr_fun (hd1.unique hd2) v)
      replace hd3 := (toInf_padCLM (le_max_right r (s c)) _).symm.trans
        (hd3.trans (toInf_padCLM (le_max_left r (s c)) _))
      have h2 := (hG c z₀).2 (fderiv ℝ φ y₀ v)
      rw [show toInf (s c) n (fderiv ℝ (F c) z₀.1 (fderiv ℝ φ y₀ v)) = _ from hd3] at h2
      have hgy : Piece.incl (Sum.inr M) (e.map (c, z₀)) = Piece.incl (Sum.inr M) (g ⟨y₀, hy₀⟩) :=
        congrArg _ (hh ⟨y₀, hy₀⟩)
      have h4 : (Piece.incl (Sum.inr M) (g ⟨y₀, hy₀⟩), toInf r n (fderiv ℝ f y₀ v),
          (e.path ((c, z₀), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fderiv ℝ φ y₀ v)) ∈ M.graph := by
        rw [← hgy]
        exact h2
      rw [← M.coord_eq_of_mem h4 hw, hpz]
      exact (GLn.inv_apply_apply _ _).symm
  refine ⟨h, 1, fun y => ((fun _ => ν y), φ y), fun y hy => ?_, fun y => ⟨hh y, ?_, fun v w hw => ?_⟩⟩
  · refine ContDiffAt.contDiffWithinAt (ContDiffAt.prodMk ?_ (key ⟨y, hy⟩).1)
    exact contDiffAt_const.congr_of_eventuallyEq
      ((key ⟨y, hy⟩).2.1.fun_comp fun a : ℝ => (fun _ : Fin 1 => a))
  · obtain ⟨y, hy⟩ := y
    simp only [ν, φ, dif_pos hy]
    rfl
  · obtain ⟨hφ, hν, hd⟩ := key y
    have h1 : HasFDerivAt (fun y => ((fun _ : Fin 1 => ν y), φ y))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod (fderiv ℝ φ y)) y.1 :=
      ((hasFDerivAt_const (fun _ : Fin 1 => ((h y).1 : ℝ)) y.1).congr_of_eventuallyEq
        (hν.fun_comp fun a : ℝ => (fun _ : Fin 1 => a))).prodMk
          (hφ.differentiableAt (by simp)).hasFDerivAt
    refine ⟨h y, (((e.path (h y, 1))⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w, ?_⟩
    rw [h1.fderiv, ← hd v w hw]
    rfl

/-- An embedding of cubes in cubes is joined by a path to a rectilinear one. -/
theorem exists_isRect_joined {k l : ℕ} (φ : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) :
    ∃ ρ : Emb1 (Sum.inl k : Piece n) (Sum.inl l), ρ.IsRect ∧ Joined φ ρ := by
  obtain ⟨g, H, hg, -⟩ := CubeDeformation.exists_deformation_cubes.{0} (n := n)
    (k := fun _ : Fin 1 => k) (l := fun _ : Fin 1 => l)
  let φ' : CubeDeformation.CubeHom.{0} n (fun _ : Fin 1 => k) (fun _ : Fin 1 => l) :=
    FrFam.singleHom φ
  have hidx : ∀ t, FrFam.Hom.index (H (t, φ')) = FrFam.Hom.index φ' := fun t =>
    (((FrFam.isLocallyConstant_hom_index _ _).comp_continuous
      (H.continuous.comp (Continuous.prodMk_left φ'))).apply_eq_of_preconnectedSpace t 0).trans
        (congrArg FrFam.Hom.index (H.apply_zero φ'))
  choose x hx using fun t => FrFam.Hom.exists_slot (H (t, φ')) (i := (0 : Fin 1))
    (j := (0 : Fin 1)) ((congrFun (hidx t) 0).trans rfl)
  have he : ∀ t, H (t, φ') = FrFam.singleHom (x t) := fun t => Subtype.ext (funext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hx t)
  have hcont : Continuous x := (FrFam.isEmbedding_singleHom.{0}).continuous_iff.2
    ((H.continuous.comp (Continuous.prodMk_left φ')).congr he)
  have h0 : x 0 = φ := FrFam.singleHom_injective.{0} ((he 0).symm.trans (H.apply_zero φ'))
  refine ⟨x 1, ?_, ⟨⟨⟨x, hcont⟩, h0, rfl⟩⟩⟩
  have hr := hg φ' (0 : Fin 1)
  rw [← H.apply_one φ', he 1] at hr
  exact hr

end Emb1

namespace Piece

/-- A piece is a Hausdorff space. -/
instance instT2Space (P : Piece n) : T2Space P.pts :=
  (isEmbedding_incl P).t2Space

/-- At each point of a piece there is an embedded cube with its centre there. -/
theorem exists_emb1_cube_map_eq : ∀ (Q : Piece n) (p : Q.pts),
    ∃ e : Emb1 (Sum.inl 1 : Piece n) Q,
      e.map ((0 : Fin 1), (⟨0, fun i => by simp⟩ : Cube n)) = p
  | Sum.inr M, p => M.exists_emb1_cube_map_eq p
  | Sum.inl k, (c, y) => by
    have hy : ‖(y : Fin n → ℝ)‖ < 1 := norm_lt_one_of_mem_cube y
    let ρ : RectMap n := ⟨(fun _ => 1 - ‖(y : Fin n → ℝ)‖, y), fun i => ⟨by linarith, by
      have := norm_le_pi_norm (y : Fin n → ℝ) i
      rw [Real.norm_eq_abs] at this
      change |(y : Fin n → ℝ) i| + (1 - ‖(y : Fin n → ℝ)‖) ≤ 1
      linarith⟩⟩
    refine ⟨(Emb1.inclCube c).comp (Emb1.ofRect ρ), Prod.ext rfl (Subtype.ext (funext fun i => ?_))⟩
    change ρ.scale i * 0 + ρ.shift i = (y : Fin n → ℝ) i
    rw [mul_zero, zero_add]
    rfl

/-- At each point of an open part of a piece there is an embedded cube in this part with its
centre there. -/
theorem exists_emb1_cube_range_subset (Q : Piece n) {O : Set Q.pts} (hO : IsOpen O) {p : Q.pts}
    (hp : p ∈ O) :
    ∃ e : Emb1 (Sum.inl 1 : Piece n) Q, p ∈ Set.range e.map ∧ Set.range e.map ⊆ O := by
  obtain ⟨e, he⟩ := exists_emb1_cube_map_eq Q p
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1
    (hO.preimage (e.map.continuous.comp (Continuous.prodMk_right (0 : Fin 1))))
    (⟨0, fun i => by simp⟩ : Cube n) (show e.map _ ∈ O by rw [he]; exact hp)
  let ρ : RectMap n := RectMap.homothety (min δ 1) 0 (lt_min hδ one_pos) (by simp)
  refine ⟨e.comp (Emb1.ofRect ρ), ⟨((0 : Fin 1), ⟨0, fun i => by simp⟩), ?_⟩, ?_⟩
  · change e.map ((0 : Fin 1), ρ.apply _) = p
    rw [← he]
    exact congrArg (fun y => e.map ((0 : Fin 1), y)) (Subtype.ext (funext fun i => by
      simp [ρ, RectMap.apply_homothety]))
  · rintro _ ⟨⟨c, y⟩, rfl⟩
    obtain rfl : c = 0 := Subsingleton.elim _ _
    refine hb ?_
    change dist (ρ.apply y).1 (0 : Fin n → ℝ) < δ
    rw [dist_zero_right]
    refine (pi_norm_lt_iff hδ).2 fun i => ?_
    rw [Real.norm_eq_abs, RectMap.apply_homothety, add_zero, abs_mul,
      abs_of_pos (lt_min hδ one_pos)]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (lt_min hδ one_pos) (y.2 i)) (min_le_left _ _)

end Piece

/-- Around finitely many points of an open part of a piece there is an embedded union of cubes
in this part. -/
theorem Emb1.exists_cubes_range_subset (Q : Piece n) {O : Set Q.pts} (hO : IsOpen O)
    (S : Finset Q.pts) (hS : (S : Set Q.pts) ⊆ O) :
    ∃ (k : ℕ) (e : Emb1 (Sum.inl k : Piece n) Q),
      (S : Set Q.pts) ⊆ Set.range e.map ∧ Set.range e.map ⊆ O := by
  obtain ⟨U, hU, hd⟩ := S.finite_toSet.t2_separation
  choose e he he' using fun p : {p // p ∈ S} => Q.exists_emb1_cube_range_subset
    (hO.inter (hU p.1).2) (show p.1 ∈ O ∩ U p.1 from ⟨hS p.2, (hU p.1).1⟩)
  let ε : (Σ _ : {p // p ∈ S}, Fin 1) ≃ Fin S.card :=
    (Equiv.sigmaUnique _ fun _ => Fin 1).trans S.equivFin
  have hU' := Emb1.isUnion_inclCubes (n := n) ε
  have hdis : ∀ p q : {p // p ∈ S}, p ≠ q →
      Disjoint (Set.range (e p).map) (Set.range (e q).map) := fun p q hne =>
    (hd p.2 q.2 fun h => hne (Subtype.ext h)).mono (fun _ h => (he' p h).2) fun _ h => (he' q h).2
  refine ⟨_, hU'.glue e hdis, ?_, ?_⟩ <;> rw [hU'.range_glue e hdis]
  · exact fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, he _⟩
  · exact Set.iUnion_subset fun p => (he' p).trans Set.inter_subset_left

end FactorizationHomology
