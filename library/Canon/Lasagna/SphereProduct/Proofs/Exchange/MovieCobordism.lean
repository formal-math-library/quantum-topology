/-
The link cobordism of a movie of equations in a tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.TubeMovie
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Cobordisms cut out by equations

The levels of a movie of equations in a tube make a link cobordism between the links at the times
`0` and `1`, with exactly these points.

## Main results

* `Knot.IsTubeMovie.exists_linkCobordism`: the cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.GlTwo

noncomputable section

namespace Knot

/-- A time at rest near the ends which is the time away from them. -/
theorem exists_restTime {δ : ℝ} (hδ : 0 < δ) : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
    (∃ ε > 0, (∀ t < ε, τ t = τ 0) ∧ ∀ t > 1 - ε, τ t = τ 1) ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
    ∀ t, τ t = t ∨ (t ≤ δ ∧ τ t ≤ δ) ∨ (1 - δ ≤ t ∧ 1 - δ ≤ τ t) := by
  set ε := min (δ / 2) (1 / 8)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have h1 : 2 * ε ≤ δ := by linarith [min_le_left (δ / 2) (1 / 8 : ℝ)]
  have h2 : ε ≤ 1 / 8 := min_le_right _ _
  have h24 : ε < 2 * ε := by linarith
  set s := smoothStep ε (2 * ε)
  have hs : ContDiff ℝ ∞ s := contDiff_smoothStep _ _
  have hs01 : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set τ : ℝ → ℝ := fun t => t * s t + (1 - t) * (1 - s (1 - t))
  have hlow : ∀ t ≤ 1 - 2 * ε, τ t = t * s t := fun t ht => by
    simp [τ, s, smoothStep_of_ge h24 (show 2 * ε ≤ 1 - t by linarith)]
  have hhigh : ∀ t, 2 * ε ≤ t → τ t = 1 - (1 - t) * s (1 - t) := fun t ht => by
    simp [τ, s, smoothStep_of_ge h24 ht]
    ring
  have hzero : ∀ t ≤ ε, τ t = 0 := fun t ht => by
    rw [hlow t (by linarith)]
    simp [s, smoothStep_of_le h24 ht]
  have hone : ∀ t, 1 - ε ≤ t → τ t = 1 := fun t ht => by
    rw [hhigh t (by linarith)]
    simp [s, smoothStep_of_le h24 (show 1 - t ≤ ε by linarith)]
  have h0 : τ 0 = 0 := hzero 0 hε.le
  have h1' : τ 1 = 1 := hone 1 (by linarith)
  have hmem : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t => by
    rcases le_or_gt t 0 with h | h
    · rw [hzero t (by linarith)]
      simp
    rcases le_or_gt 1 t with h' | h'
    · rw [hone t (by linarith)]
      simp
    rcases le_or_gt t (1 / 2) with h'' | h''
    · rw [hlow t (by linarith)]
      exact ⟨mul_nonneg h.le (hs01 t).1, by nlinarith [(hs01 t).2, (hs01 t).1]⟩
    · rw [hhigh t (by linarith)]
      have := hs01 (1 - t)
      exact ⟨by nlinarith [this.2, this.1], by nlinarith [this.1]⟩
  refine ⟨τ, (contDiff_id.mul hs).add ((contDiff_const.sub contDiff_id).mul
    (contDiff_const.sub (hs.comp (contDiff_const.sub contDiff_id)))), h0, h1',
    ⟨ε, hε, fun t ht => (hzero t ht.le).trans h0.symm, fun t ht => (hone t ht.le).trans h1'.symm⟩,
    hmem, fun t => ?_⟩
  rcases le_or_gt t (2 * ε) with h | h
  · refine .inr (.inl ⟨h.trans h1, ?_⟩)
    rcases le_or_gt t 0 with h' | h'
    · rw [hzero t (by linarith)]
      exact hδ.le
    · rw [hlow t (by linarith)]
      nlinarith [(hs01 t).2]
  · rcases le_or_gt t (1 - 2 * ε) with h' | h'
    · left
      rw [hlow t h']
      simp [s, smoothStep_of_ge h24 h.le]
    · refine .inr (.inr ⟨by linarith, ?_⟩)
      rcases le_or_gt t 1 with h'' | h''
      · rw [hhigh t h.le]
        nlinarith [(hs01 (1 - t)).2]
      · rw [hone t (by linarith)]
        linarith

namespace IsTubeMovie

variable {n m m' : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Fin n → ℝ × ℝ × ℂ → ℂ} {X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}

/-- A link along the zeros is a level link of the family. -/
theorem isLevelLink (hF : IsTubeMovie F) (T : Tube L) {t : ℝ}
    (hX : T.IsZeroLink (fun j p => F j (t, p)) X) : (hF.family T).IsLevelLink t ⟨m, X⟩ := by
  refine ⟨hX.1, ?_⟩
  rintro _ _ ⟨j, rfl, rfl⟩ i s ⟨p, hp⟩ a b ha hb
  obtain ⟨v, hv⟩ := (T.bijective_fderiv j p).2 (deriv (X i) s)
  obtain ⟨a, rfl⟩ := (T.bijective_fderiv j p).2 a
  obtain ⟨b, rfl⟩ := (T.bijective_fderiv j p).2 b
  have hf : ∀ u, fderiv ℝ (fun p => F j (t, p)) p u = fderiv ℝ (F j) (t, p) (0, u) := fun u => by
    have h := (((hF.contDiff j).differentiable (by simp) (t, p)).hasFDerivAt).comp p
      ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
    exact DFunLike.congr_fun h.fderiv u
  have hJ := T.jacobian_mul_pos j p
  have hJ0 : T.jacobian j 0 ≠ 0 := right_ne_zero_of_mul hJ.ne'
  dsimp only at hp ha hb ⊢
  rw [← hp, (hF.fderiv_equation T j t 0 p a).2] at ha
  rw [← hp, (hF.fderiv_equation T j t 0 p b).2] at hb
  have ha' := Prod.mk.inj ha
  have hb' := Prod.mk.inj hb
  have h := hX.2 i s j p hp v a (T.jacobian j 0 • b) hv
    (by rw [hf]; exact Complex.ext ha'.1 ((mul_eq_zero.1 ha'.2).resolve_left hJ0))
    (by
      rw [map_smul, hf]
      exact Complex.ext (by simp [hb'.1]) (by simpa using hb'.2))
  have e : discDet v a (T.jacobian j 0 • b) = T.jacobian j 0 * discDet v a b := by
    simp only [discDet, Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [← hv, planeDet_map]
  change 0 < T.jacobian j p * discDet v a b
  rw [e] at h
  have h2 : 0 < T.jacobian j 0 * T.jacobian j 0 := mul_self_pos.2 hJ0
  have h3 : 0 < (T.jacobian j 0 * T.jacobian j 0) * (T.jacobian j p * discDet v a b) := by
    have := mul_pos hJ h
    linarith
  exact (mul_pos_iff_of_pos_left h2).1 h3

/-- **The cobordism of a movie** between links along the zeros at the two ends: at each time it
consists of the zeros. -/
theorem exists_linkCobordism (hF : IsTubeMovie F) (T : Tube L)
    (hX : T.IsZeroLink (fun j p => F j (0, p)) X) (hY : T.IsZeroLink (fun j p => F j (1, p)) Y) :
    ∃ S : LinkCobordism X Y, ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ T.zeroSet fun j p => F j (t, p) := by
  obtain ⟨δ, hδ, hrest⟩ := hF.rest
  obtain ⟨τ, hτ, h0, h1, hε, -, hcase⟩ := exists_restTime hδ
  have hFτ : ∀ j t p, F j (τ t, p) = F j (t, p) := fun j t p => by
    rcases hcase t with h | h | h
    · rw [h]
    · rw [(hrest j p _).1 h.1, (hrest j p _).1 h.2]
    · rw [(hrest j p _).2 h.1, (hrest j p _).2 h.2]
  have ht : (hF.family T).IsTransversal τ := by
    refine ⟨hτ, hε, fun _ => mem_univ _, ?_⟩
    rintro _ _ ⟨j, rfl, rfl⟩ ⟨x, t⟩ ⟨⟨p, hp⟩, j', p', h', e⟩ w
    obtain ⟨rfl, -⟩ := T.injective (show T j' (p'.1, p'.2) = T j (p.1, p.2) from e.trans hp.symm)
    have hz : F j' (t, p') = 0 := (hFτ j' t p').symm.trans h'
    have he : IsTubeMovie.equation T F j' ∘ pathPoint τ =
        IsTubeMovie.equation T F j' ∘ pathPoint id := funext fun y => by
      have : T.onImage j' (F j') (τ y.2, y.1) = T.onImage j' (F j') (y.2, y.1) := by
        simp only [Tube.onImage, hFτ]
      simp [IsTubeMovie.equation, pathPoint, this]
    have hJ : T.jacobian j' 0 ≠ 0 := right_ne_zero_of_mul (T.jacobian_mul_pos j' 0).ne'
    obtain ⟨⟨u, v⟩, huv⟩ := hF.regular j' (t, p') hz ⟨w.1, w.2 / T.jacobian j' 0⟩
    refine ⟨(fderiv ℝ (T j') p' v, u), ?_⟩
    have e' : T j' p' = x := e
    have hq : pathPoint id (x, t) = (t, T j' p') := by rw [e']; rfl
    have hd := (hF.fderiv_equation T j' t u p' v)
    rw [he, fderiv_comp (x, t) (by rw [hq]; exact hd.1.differentiableAt (by simp))
      ((LevelFamily.contDiff_pathPoint contDiff_id).differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, LevelFamily.fderiv_pathPoint contDiff_id, hq]
    simp only [deriv_id, smul_eq_mul, mul_one]
    rw [hd.2, huv]
    exact Prod.ext rfl (mul_div_cancel₀ _ hJ)
  obtain ⟨S, hS, -⟩ := LevelFamily.exists_pathCobordism ht (L := ⟨m, X⟩) (M := ⟨m', Y⟩)
    (by rw [h0]; exact hF.isLevelLink T hX) (by rw [h1]; exact hF.isLevelLink T hY)
  refine ⟨S, fun x t => ?_⟩
  rw [hS]
  show x ∈ T.zeroSet (fun j p => F j (τ t, p)) ↔ _
  simp only [hFτ]

end IsTubeMovie

end Knot

end
