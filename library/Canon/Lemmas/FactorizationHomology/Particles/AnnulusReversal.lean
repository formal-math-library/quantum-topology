/-
Configurations of points in an annulus cannot be turned inside out.
-/
import Canon.Lemmas.FactorizationHomology.Particles.ConfigurationCircles
import Canon.Lemmas.FactorizationHomology.Particles.ConfigurationTurns
import Canon.Lemmas.FactorizationHomology.Particles.ReversalNumbers

/-!
# Configurations of points in an annulus cannot be turned inside out

Suppose that a map from the finite sets of points of the plane without zero to itself exchanges the
inside and the outside of a circle around zero, up to homotopy, and has a homotopy inverse. Then it
carries single points to single points and turns around zero to turns around zero. So two points
that move together around zero go to two points that turn around each other.

* `FactorizationHomology.AnnulusReversal.false_of_homotopic`: the map does not keep the pairs of
  points that do not turn around each other.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Topology

noncomputable section

namespace FactorizationHomology.AnnulusReversal

/-- The small circle turns once around zero. -/
theorem turn_smallLoop : turn smallLoop = 1 := by
  let l : C(stdSimplex ℝ (Fin 2), ℂ) :=
    affineSimplex ![-Complex.log 2, 2 * Real.pi * Complex.I - Complex.log 2]
  have hl (p) : Complex.exp (l p) = smallLoop p := by
    have h : l p = 2 * Real.pi * Complex.I * p 1 - Complex.log 2 := by
      have h := congrArg Complex.ofReal (stdSimplex.add_eq_one p)
      push_cast at h
      simp [l, affineSimplex]
      linear_combination -Complex.log 2 * h
    rw [h, Complex.exp_sub, Complex.exp_log two_ne_zero, smallLoop, ContinuousMap.coe_mk,
      loop_apply]
    ring
  rw [turn_eq hl]
  simp [l, affineSimplex]

/-- A cocycle vanishes on a point that returns without going around the disc. -/
theorem IsCocycle.eq_zero_of_turn_eq_zero {X : TopCat.{0}} {R : X → X → Prop} {z : C(X, ℂ)}
    {G : Type*} [AddCommGroup G] {c : (TopCat.configurations X R) _⦋1⦌ → G} (hc : IsCocycle c)
    (hz : IsEmbedding z) (hR : ∀ x y, R x y ↔ x ≠ y) (hz' : Set.range z = {w | 1 < ‖w‖})
    {S : (TopCat.configurations X R) _⦋1⦌} {f} (hS : tracks z S = {f})
    (hf : f (stdSimplex.vertex 0) = f (stdSimplex.vertex 1)) (hf' : turn f = 0) : c S = 0 := by
  have h₀ (p) : 1 < ‖f p‖ :=
    hz'.subset (mem_range_of_mem_tracks (hS ▸ Set.mem_singleton f) p)
  obtain ⟨ρ, hρ⟩ := exists_exp_eq fun p => norm_pos_iff.1 (one_pos.trans (h₀ p))
  have hρ₀ (p) : 0 < (ρ p).re := by
    have h := h₀ p
    rwa [← hρ, Complex.norm_exp, Real.one_lt_exp_iff] at h
  have hρ₁ : ρ (stdSimplex.vertex 0) = ρ (stdSimplex.vertex 1) := by
    refine Complex.ext (Real.exp_injective ?_) ?_
    · rw [← Complex.norm_exp, ← Complex.norm_exp, hρ, hρ, hf]
    · rw [turn_eq hρ, div_eq_zero_iff, or_iff_left Real.two_pi_pos.ne', sub_eq_zero] at hf'
      exact hf'.symm
  let e : C(ℝ, stdSimplex ℝ (Fin 2)) :=
    ⟨fun t => stdSimplexHomeomorphUnitInterval.symm (Set.projIcc 0 1 zero_le_one t), by fun_prop⟩
  have he (p : stdSimplex ℝ (Fin 2)) : e (p 1) = p :=
    (congrArg _ (Set.projIcc_val _ _)).trans (stdSimplexHomeomorphUnitInterval.symm_apply_apply p)
  let g : Unit → C(ℝ × ℝ, ℂ) := fun _ =>
    ⟨fun x => Complex.exp ((1 - x.1) * ρ (e x.2) + x.1 * ρ (stdSimplex.vertex 0)), by fun_prop⟩
  have hg : IsSheet z (Set.Icc 0 1 ×ˢ Set.Icc 0 1) g := by
    refine ⟨fun i x hx => hz' ▸ ?_, fun i j h => (h (Subsingleton.elim _ _)).elim⟩
    change 1 < ‖Complex.exp _‖
    rw [Complex.norm_exp, Real.one_lt_exp_iff]
    simpa using lerp_pos hx.1 (hρ₀ (e x.2)) (hρ₀ (stdSimplex.vertex 0))
  obtain ⟨K, hK⟩ := exists_tracks_eq hz hR (n := 1) (A := {.const _ (f (stdSimplex.vertex 0))})
    (Set.finite_singleton _) (by
      rintro _ rfl p
      exact hz' ▸ h₀ _) (Set.pairwise_singleton _ _)
  have h₁ : ρ (e 0) = ρ (e 1) := by
    have e₀ := he (stdSimplex.vertex 0)
    have e₁ := he (stdSimplex.vertex 1)
    rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne one_ne_zero] at e₀
    rw [stdSimplex.vertex_coe, Pi.single_eq_same] at e₁
    rw [e₀, e₁, hρ₁]
  rw [hc.eq_of_isSheet hz hR hg (fun i s _ => by simp [g, h₁]) (f := fun _ => f)
    (f' := fun _ => .const _ (f (stdSimplex.vertex 0))) (hS.trans Set.range_const.symm)
    (fun i p => by simp [g, he, hρ]) (hK.trans Set.range_const.symm)
    (fun i p => by simp [g, hρ])]
  exact hc.eq_zero_of_const hz hR (by simp [hK])

/-- Configurations of points of the plane without the origin are not turned inside out by a map that
keeps, up to homotopy, the pairs of points that stay parallel to a given direction. -/
theorem false_of_homotopic {X X₁ X₂ : TopCat.{0}} {z : C(X, ℂ)} {z₁ : C(X₁, ℂ)} {z₂ : C(X₂, ℂ)}
    (hz : IsEmbedding z) (hz' : Set.range z = {w | w ≠ 0})
    (hz₁ : IsEmbedding z₁) (hz₁' : Set.range z₁ = {w | w ≠ 0 ∧ ‖w‖ < 1})
    (hz₂ : IsEmbedding z₂) (hz₂' : Set.range z₂ = {w | 1 < ‖w‖})
    {R : X → X → Prop} {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop}
    (hR : ∀ x y, R x y ↔ x ≠ y) (hR₁ : ∀ x y, R₁ x y ↔ x ≠ y) (hR₂ : ∀ x y, R₂ x y ↔ x ≠ y)
    (φ : TopCat.configurations X R ⟶ TopCat.configurations X R)
    (φ₁ : TopCat.configurations X₁ R₁ ⟶ TopCat.configurations X₂ R₂)
    (φ₂ : TopCat.configurations X₂ R₂ ⟶ TopCat.configurations X₁ R₁)
    (μ : TopCat.configurations X₁ R₁ ⊗ TopCat.configurations X₂ R₂ ⟶ TopCat.configurations X R)
    (hμ : ∀ d S T, tracks z (μ.app d (S, T)) = tracks z₁ S ∪ tracks z₂ T)
    (hφμ : Homotopic (μ ≫ φ) ((φ₁ ⊗ₘ φ₂) ≫ (β_ _ _).hom ≫ μ))
    (hφ₀ : ∀ S : (TopCat.configurations X R) _⦋0⦌, S.1 = ∅ → (φ.app _ S).1 = ∅)
    (χ : TopCat.configurations X R ⟶ TopCat.configurations X R)
    (hφχ : Homotopic (φ ≫ χ) (𝟙 _)) (hχφ : Homotopic (χ ≫ φ) (𝟙 _))
    (χ₁ : TopCat.configurations X₂ R₂ ⟶ TopCat.configurations X₁ R₁)
    (hφχ₁ : Homotopic (φ₁ ≫ χ₁) (𝟙 _))
    {E : SSet.{0}} (δ : E ⟶ TopCat.configurations X R) (ψ : E ⟶ E)
    (hψ : Homotopic (ψ ≫ δ) (δ ≫ φ))
    (hE : ∀ S : E _⦋1⦌, E.δ 0 S = E.δ 1 S → ∀ f g, tracks z (δ.app _ S) = {f, g} → f ≠ g →
      ∃ l : C(stdSimplex ℝ (Fin 2), ℂ), l (stdSimplex.vertex 0) = l (stdSimplex.vertex 1) ∧
        ∀ p, Complex.exp (l p) = (f p - g p) ^ 2)
    (S₀ : E _⦋1⦌) (hS₀ : E.δ 0 S₀ = E.δ 1 S₀) {r : ℝ} (hr : 0 < r) (hr' : r < 2)
    {f₀ f₁ : C(stdSimplex ℝ (Fin 2), ℂ)} (hS₀' : tracks z (δ.app _ S₀) = {f₀, f₁})
    (hf₀ : ∀ p, f₀ p = 2 * Complex.exp (2 * Real.pi * Complex.I * p 1) + r)
    (hf₁ : ∀ p, f₁ p = 2 * Complex.exp (2 * Real.pi * Complex.I * p 1) - r) : False := by
  have hc := isCocycle_pairTurns hz hR
  obtain rfl : f₀ = movedLoop r := ContinuousMap.ext fun p => by simp [hf₀, movedLoop, loop_apply]
  obtain rfl : f₁ = movedLoop (-r) := ContinuousMap.ext fun p => by
    simp [hf₁, movedLoop, loop_apply, sub_eq_add_neg]
  -- two points that move around a circle keep their difference
  have hL : pairTurns z (φ.app _ (δ.app _ S₀)) = 0 := by
    have hcl : E.δ 0 (ψ.app _ S₀) = E.δ 1 (ψ.app _ S₀) := by
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hS₀]
    have hn : (tracks z (δ.app _ (ψ.app _ S₀))).ncard = 2 := by
      rw [ncard_tracks_eq hz hR, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
      refine (hψ.eq (N := fun v => (points z v).ncard) (ncard_points_app_δ hz hR (𝟙 _))
        (E.δ 0 S₀)).trans (ncard_points_eq_two hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ
          hχφ (v := δ.app _ (E.δ 0 S₀)) hr hr' ?_)
      rw [SSet.δ_naturality_apply, points_δ, hS₀', Set.image_pair, hf₀, hf₁]
      simp
    obtain ⟨f, g, hfg, hfg'⟩ := Set.ncard_eq_two.1 hn
    obtain ⟨l, hl, hl'⟩ := hE _ hcl f g hfg' hfg
    refine (hc.eq_of_homotopic hψ hS₀).symm.trans ?_
    change pairTurns z (δ.app _ (ψ.app _ S₀)) = 0
    rw [pairTurns_eq hz hR hfg' hfg, turn_eq (l := l) hl', hl, sub_self, zero_div]
  -- a point that moves around inside the circle
  obtain ⟨T, hT⟩ := exists_tracks_eq hz₁ hR₁ (n := 1) (Set.finite_singleton smallLoop) (by
    rintro _ rfl p
    have h : ‖smallLoop p‖ = 1 / 2 := by
      refine (norm_div _ _).trans ?_
      rw [mem_sphere_zero_iff_norm.1 (loop_mem p)]
      norm_num
    rw [hz₁']
    refine ⟨norm_pos_iff.1 ?_, ?_⟩ <;> rw [h] <;> norm_num) (Set.pairwise_singleton _ _)
  have hT' := (δ_eq_iff hz₁ hT).2 (by simp [smallLoop, loop_apply])
  obtain ⟨p, hp⟩ : ∃ p, tracks z₂ (φ₁.app _ T) = {p} := by
    rw [← Set.ncard_eq_one, ncard_tracks_eq hz₂ hR₂, ← SSet.δ_naturality_apply]
    exact ncard_points_fst hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ (by
      rw [points_δ, hT, Set.image_singleton])
  have hp' : p (stdSimplex.vertex 0) = p (stdSimplex.vertex 1) := (δ_eq_iff hz₂ hp).1 (by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hT'])
  -- together with a fixed point outside the circle
  have key {b : ℂ} {Y : (TopCat.configurations X₂ R₂) _⦋1⦌} (hY : tracks z₂ Y = {.const _ b}) :
      pairTurns z (φ.app _ (μ.app _ (T, Y))) = 2 * turn p := by
    have hY' := (δ_eq_iff hz₂ hY).2 rfl
    obtain ⟨q, hq⟩ : ∃ q, tracks z₁ (φ₂.app _ Y) = {q} := by
      rw [← Set.ncard_eq_one, ncard_tracks_eq hz₁ hR₁, ← SSet.δ_naturality_apply]
      exact ncard_points_snd hz hz' hz₁ hz₁' hz₂ hz₂' hR hR₁ hR₂ hμ hφμ hφ₀ hφχ hχφ (by
        rw [points_δ, hY, Set.image_singleton])
    have hq' : q (stdSimplex.vertex 0) = q (stdSimplex.vertex 1) := (δ_eq_iff hz₁ hq).1 (by
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hY'])
    have hpq (s) : ‖q s‖ < ‖p s‖ :=
      (hz₁'.subset (mem_range_of_mem_tracks (hq ▸ Set.mem_singleton q) s)).2.trans
        (hz₂'.subset (mem_range_of_mem_tracks (hp ▸ Set.mem_singleton p) s))
    refine (hc.eq_of_homotopic hφμ (e := (T, Y)) (Prod.ext hT' hY')).trans ?_
    change pairTurns z (μ.app _ (φ₂.app _ Y, φ₁.app _ T)) = _
    rw [pairTurns_eq hz hR (f := p) (g := q), turn_sub_sq_of_lt hpq hp' hq']
    · rw [hμ, hp, hq, Set.union_comm]
      rfl
    · rintro rfl
      exact (hpq (stdSimplex.vertex 0)).ne rfl
  have hp₀ : turn p = 0 := by
    have hY (b : ℂ) (hb : 1 < ‖b‖) := exists_tracks_eq hz₂ hR₂ (n := 1)
      (Set.finite_singleton (.const _ b)) (by
        rintro _ rfl p
        exact hz₂' ▸ hb) (Set.pairwise_singleton _ _)
    obtain ⟨Y, hY₁⟩ := hY 2 (by simp)
    obtain ⟨Y', hY₂⟩ := hY (-2) (by simp)
    have h := (hc.comp φ).circle_eq_add hz hR hz' hr hr' (S := δ.app _ S₀) (S₁ := μ.app _ (T, Y))
      (S₂ := μ.app _ (T, Y')) hS₀'
      (by rw [hμ, hT, hY₁, Set.union_comm]; rfl) (by rw [hμ, hT, hY₂]; rfl)
    simp only [hL, key hY₁, key hY₂] at h
    linarith
  have hz₁₀ (x) : z₁ x ≠ 0 := (hz₁'.subset ⟨x, rfl⟩).1
  have h₀ := ((isCocycle_turns hz₁ hR₁ hz₁₀).comp χ₁).eq_zero_of_turn_eq_zero hz₂ hR₂ hz₂'
    hp hp' hp₀
  have h₁ := (isCocycle_turns hz₁ hR₁ hz₁₀).eq_of_homotopic hφχ₁ hT'
  exact one_ne_zero (turn_smallLoop.symm.trans ((turns_eq hT).symm.trans (h₁.symm.trans h₀)))

end FactorizationHomology.AnnulusReversal

end
