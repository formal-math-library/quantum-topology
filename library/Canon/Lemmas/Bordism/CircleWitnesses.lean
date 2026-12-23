/-
Diffeomorphisms behind the cells of the circle pseudomonoid, on gluings of bordisms.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.AxialModel
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy
import Canon.Lemmas.PlanarDomain.Diffeo.Symmetric
import Canon.Lemmas.Surface.PlanarHalfTwist

/-!
# The diffeomorphisms of the cells of the circle pseudomonoid

For arbitrary standard models of a pair of pants and of a disc, arbitrary products for the
identity and the structure bordisms, and arbitrary gluings, the associator, the two unitors and
the braiding of the circle exist: there are classes of mapping cylinders of diffeomorphisms
which commute with the reflections, respectively exchange the legs clockwise.  They are made in
the axial models from diffeomorphisms of the plane which shift and resize the holes.

## Main results

* `BordismB.exists_isEquivariant_associator`, `BordismB.exists_isEquivariant_leftUnitor`,
  `BordismB.exists_isEquivariant_rightUnitor`: the classes commuting with the reflections.
* `BordismB.exists_isLegExchange`: the class of the clockwise half twist of the legs.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace BordismB

open PlanarDomain Manifold

/-- The identity bordism of the circle, read through the identity, is an annulus. -/
theorem isCircleSystem_id : IsCircleSystem circle (fun _ => 0) id 1 :=
  IsCircleSystem.circle (map_zero _) one_pos

/-- A reflection of an axial model is fibrewise on a product which the model carries onto rings
about real centres. -/
theorem isFibrewise_of_model {M N : ClosedOrientedManifold 1} {P : BordismB M N}
    {f : M.carrier → N.carrier}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ P.carrier}
    (hP : IsProduct P f c) {cen : M.carrier → ℂ} {dir : M.carrier → Circle} {r : ℝ}
    (hS : IsCircleSystem M cen dir r) {ι : P.carrier → ℂ} (hι : Injective ι) {g : ℝ → ℝ}
    (hval : ∀ (u : Icc (0 : ℝ) 1) x, ι (c (u, x)) = cen x + (g u : ℂ) * dir x)
    {τ : P.carrier → P.carrier} (hτ : ∀ p, ι (τ p) = conj (ι p)) : IsFibrewise τ := by
  obtain ⟨ρ, hρ⟩ := hS.exists_reflection
  obtain ⟨hρc, hρi⟩ := hS.continuous_involutive_reflection hρ
  refine ⟨f, c, ρ, hP, hρc, hρi, hS.dense_reflection_ne hρ, fun u x => hι ?_⟩
  rw [hτ, hval, hval, (hρ x).1, (hρ x).2, map_add, map_mul, hS.conj_cen, Complex.conj_ofReal,
    Circle.coe_inv_eq_conj]

/-- A map which is complex conjugation in a model preserves a piece placed by a real
similarity, and is complex conjugation there. -/
theorem reflection_piece {W X : Type*} {ι : X → ℂ} (hι : Injective ι) {τ : X → X}
    (hτ : ∀ x, ι (τ x) = conj (ι x)) {κ : W → ℂ} {σ : W → W} (hσ : ∀ w, κ (σ w) = conj (κ w))
    {j : W → X} {a : ℂ} (ha : conj a = a) {k : ℝ} (hj : ∀ w, ι (j w) = a + κ w / k) (w : W) :
    τ (j w) = j (σ w) :=
  hι (by rw [hτ, hj, hj, hσ, map_add, ha, map_div₀, Complex.conj_ofReal])

/-- An ambient similarity near the holes carries one axial model to another by a diffeomorphism
with a mapping cylinder. -/
theorem IsAxialModel.exists_isMappingCylinder {M : ClosedOrientedManifold 1}
    {W W' : BordismB M circle} {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ}
    {cen cen' : M.carrier → ℂ} {dir : M.carrier → Circle} {r r' s k : ℝ}
    (h : IsAxialModel W ι cen dir r) (h' : IsAxialModel W' ι' cen' dir r') (hr : 0 < r)
    (hs : r < s) (hk : 0 < k) (hr' : k * r = r') {F : ℂ ≃ₜ ℂ}
    (hF : PlaneDiffeo.IsOrientedDiffeo F) (hfix : ∀ z, 1 / 2 ≤ ‖z‖ → F z = z)
    (hloc : ∀ y z, ‖z - cen y‖ ≤ s → F z = cen' y + k • (z - cen y)) :
    ∃ (a : TwoBordism.Class W W') (ψ : W.carrier → W'.carrier),
      a.IsMappingCylinder ψ ∧ ∀ x, ι' (ψ x) = F (ι x) := by
  have hball : ∀ y, F '' Metric.ball (cen y) r = Metric.ball (cen' y) r' := fun y => by
    ext z
    simp only [mem_image, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hloc y w (hw.le.trans hs.le), add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hk.le, ← hr']
      exact mul_lt_mul_of_pos_left hw hk
    · intro hz
      have hw : ‖k⁻¹ • (z - cen' y)‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le), inv_mul_lt_iff₀ hk, hr']
        exact hz
      refine ⟨cen y + k⁻¹ • (z - cen' y), by rwa [add_sub_cancel_left], ?_⟩
      rw [hloc y _ (by rw [add_sub_cancel_left]; exact hw.le.trans hs.le), add_sub_cancel_left,
        smul_smul, mul_inv_cancel₀ hk.ne', one_smul, add_sub_cancel]
  obtain ⟨ψ, hψ, hψι⟩ := h.isPlanarEmbedding.exists_diffeomorph_of_image h'.isPlanarEmbedding hF (by
    rw [h.range_eq, h'.range_eq, Set.image_sdiff F.injective, image_iUnion,
      PlaneDiffeo.image_closedBall_of_fix (R := 1 / 2) (by norm_num) hfix]
    simp only [hball])
  obtain ⟨ε₁, hε₁, hin⟩ := h.inCollar_eq
  obtain ⟨ε₁', hε₁', hin'⟩ := h'.inCollar_eq
  obtain ⟨ε₂, hε₂, hout⟩ := h.outCollar_eq
  obtain ⟨ε₂', hε₂', hout'⟩ := h'.outCollar_eq
  obtain ⟨δ, hδ, hκ⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → r * kappa t < s := by
    have hc : ContinuousAt (fun t => r * kappa t) 0 :=
      (continuous_const.mul (contDiff_kappa (n := 0)).continuous).continuousAt
    have hlim := hc.eventually_lt continuousAt_const (g := fun _ : ℝ => s)
      (by simpa [kappa_zero] using hs)
    obtain ⟨δ, hδ, hball'⟩ := Metric.eventually_nhds_iff.1 hlim
    exact ⟨δ, hδ, fun t ht => hball' (by simpa [Real.dist_eq] using ht)⟩
  have hcin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar p := by
    refine ⟨min (min ε₁ ε₁') δ, by positivity, fun ⟨t, y⟩ ht => h'.isPlanarEmbedding.1 ?_⟩
    rw [hψι, hin t y (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      hin' t y (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
      hloc y _ (by
        rw [norm_polar_sub _ hr]
        refine (hκ _ ?_).le
        rw [abs_of_nonneg (halfLineCoord_nonneg t)]
        exact ht.trans_le (min_le_right _ _))]
    simp only [polar, add_sub_cancel_left, Complex.real_smul, ← hr']
    push_cast
    ring
  have hcout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar p := by
    refine ⟨min ε₂ ε₂', lt_min hε₂ hε₂', fun ⟨t, w⟩ ht => h'.isPlanarEmbedding.1 ?_⟩
    rw [hψι]
    refine (congrArg F (hout t w (ht.trans_le (min_le_left _ _)))).trans
      ((hfix _ ?_).trans (hout' t w (ht.trans_le (min_le_right _ _))).symm)
    rw [← sub_zero (polar 0 1 (-halfLineCoord t, w)), norm_polar_sub 0 one_pos, one_mul]
    exact (half_lt_kappa _).le
  exact ⟨_, ψ, ⟨ψ, hψ, hcin, hcout, fun _ => rfl, rfl⟩, hψι⟩

/-- If moreover the similarity commutes with conjugation, the class commutes with the two
reflections. -/
theorem IsAxialModel.exists_isEquivariant {M : ClosedOrientedManifold 1}
    {W W' : BordismB M circle} {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ}
    {cen cen' : M.carrier → ℂ} {dir : M.carrier → Circle} {r r' s k : ℝ}
    (h : IsAxialModel W ι cen dir r) (h' : IsAxialModel W' ι' cen' dir r') (hr : 0 < r)
    (hs : r < s) (hk : 0 < k) (hr' : k * r = r') {F : ℂ ≃ₜ ℂ}
    (hF : PlaneDiffeo.IsOrientedDiffeo F) (hfix : ∀ z, 1 / 2 ≤ ‖z‖ → F z = z)
    (hloc : ∀ y z, ‖z - cen y‖ ≤ s → F z = cen' y + k • (z - cen y))
    (hconj : ∀ z, F (conj z) = conj (F z)) :
    ∃ (a : TwoBordism.Class W W') (τ : W.carrier → W.carrier) (τ' : W'.carrier → W'.carrier),
      a.IsEquivariant τ τ' ∧ (∀ x, ι (τ x) = conj (ι x)) ∧ ∀ x, ι' (τ' x) = conj (ι' x) := by
  obtain ⟨a, ψ, ha, hψ⟩ := h.exists_isMappingCylinder h' hr hs hk hr' hF hfix hloc
  obtain ⟨τ, hτ⟩ := h.exists_reflection
  obtain ⟨τ', hτ'⟩ := h'.exists_reflection
  exact ⟨a, τ, τ', ⟨ψ, ha, fun x => h'.isPlanarEmbedding.1 (by
    rw [hψ, hτ, hτ', hψ, hconj])⟩, hτ, hτ'⟩

section Witnesses

variable {V : BordismB (circle.sum circle) circle} {ιV : V.carrier → ℂ}
  {D : BordismB (ClosedOrientedManifold.empty 1) circle} {ιD : D.carrier → ℂ}
  {σ : V.carrier → V.carrier} {δ : D.carrier → D.carrier} {C : BordismB circle circle}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ C.carrier}

/-- **The associator of the circle exists**, for every standard model and every choice of the
gluings and products. -/
theorem exists_isEquivariant_associator (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hC : IsProduct C id c)
    {A : BordismB ((circle.sum circle).sum circle) (circle.sum (circle.sum circle))}
    {ca : (Icc (0 : ℝ) 1 × ((circle.sum circle).sum circle).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ A.carrier}
    (hA : IsProduct A (Equiv.sumAssoc circle.carrier circle.carrier circle.carrier) ca)
    {X : BordismB ((circle.sum circle).sum circle) circle} {i₁ : (V.sum C).carrier → X.carrier}
    {i₂ : V.carrier → X.carrier} (hX : IsGluing (V.sum C) V X i₁ i₂)
    {Y : BordismB (circle.sum (circle.sum circle)) circle} {k₁ : (C.sum V).carrier → Y.carrier}
    {k₂ : V.carrier → Y.carrier} (hY : IsGluing (C.sum V) V Y k₁ k₂)
    {Z : BordismB ((circle.sum circle).sum circle) circle} {l₁ : A.carrier → Z.carrier}
    {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing A Y Z l₁ l₂) :
    ∃ (a : TwoBordism.Class X Z) (τ : X.carrier → X.carrier) (τ' : Z.carrier → Z.carrier),
      a.IsEquivariant τ τ' ∧
      IsPiecewiseMap i₁ i₂ (IsPiecewiseMap Sum.inl Sum.inr (· = σ) IsFibrewise) (· = σ) τ ∧
      IsPiecewiseMap l₁ l₂ IsFibrewise
        (IsPiecewiseMap k₁ k₂ (IsPiecewiseMap Sum.inl Sum.inr IsFibrewise (· = σ)) (· = σ))
        τ' ∧
      ∃ (ι : Z.carrier → ℂ) (cen : ((circle.sum circle).sum circle).carrier → ℂ)
        (dir : ((circle.sum circle).sum circle).carrier → Circle),
        IsAxialModel Z ι cen dir (1 / 144 * (1 / 6)) ∧
          (∀ y, ‖cen y‖ ≤ 13 / 48 ∧ (cen y).re ≤ 13 / 48) ∧
          cen (Sum.inr (1 : Circle)) = ((13 / 48 : ℝ) : ℂ) ∧ dir (Sum.inr (1 : Circle)) = 1 ∧
          ∀ p, ι (τ' p) = conj (ι p) := by
  have hVo : ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
      ιV (V.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2) :=
    fun p _ => hV.outCollar_eq_polar p
  obtain ⟨ιC, gC, hC', hCv, hCo⟩ :=
    hC.exists_isAxialModel isCircleSystem_id surjective_id (ρ₀ := 1 / 12) (by norm_num)
        (by norm_num)
  obtain ⟨ιX, hX', hX₁, hX₂, hX₃⟩ := hX.exists_isAxialModel_legs hV hV.isAxialModel hC' hVo hCo
  obtain ⟨ιY, hY', hY₁, hY₂, hY₃⟩ := hY.exists_isAxialModel_legs hV hC' hV.isAxialModel hCo hVo
  -- the holes of the two gluings
  have hsys : ∀ {a b c : ℝ}, 3 * (1 / 144) ≤ |a - b| → 3 * (1 / 144) ≤ |a - c| →
      3 * (1 / 144) ≤ |b - c| → IsCircleSystem (circle.sum (circle.sum circle))
        (Sum.elim (fun _ => (a : ℂ)) (Sum.elim (fun _ => (b : ℂ)) fun _ => (c : ℂ)))
        (Sum.elim id (Sum.elim id id)) (1 / 144) := fun {a b c} hab hac hbc => by
    have hc : ∀ x : ℝ, IsCircleSystem circle (fun _ => (x : ℂ)) id (1 / 144) :=
      fun x => IsCircleSystem.circle (Complex.conj_ofReal x) (by norm_num)
    refine (hc a).sum ((hc b).sum (hc c) fun _ _ => ?_) ?_
    · rwa [← Complex.ofReal_sub, Complex.norm_real]
    · rintro _ (_ | _)
      · change 3 * (1 / 144) ≤ ‖(a : ℂ) - (b : ℂ)‖
        rwa [← Complex.ofReal_sub, Complex.norm_real]
      · change 3 * (1 / 144) ≤ ‖(a : ℂ) - (c : ℂ)‖
        rwa [← Complex.ofReal_sub, Complex.norm_real]
  have ecenY : (Sum.elim (fun y : circle.carrier => -1 / 4 + (fun _ => (0 : ℂ)) y / 12)
      fun y : (circle.sum circle).carrier =>
        1 / 4 + Sum.elim (fun _ => (-1 / 4 : ℂ)) (fun _ => 1 / 4) y / 12) =
      Sum.elim (fun _ => ((-1 / 4 : ℝ) : ℂ))
        (Sum.elim (fun _ => ((11 / 48 : ℝ) : ℂ)) fun _ => ((13 / 48 : ℝ) : ℂ)) := by
    funext y
    rcases y with y | y | y
    · change (-1 / 4 : ℂ) + 0 / 12 = ((-1 / 4 : ℝ) : ℂ)
      norm_num
    · change (1 / 4 : ℂ) + -1 / 4 / 12 = ((11 / 48 : ℝ) : ℂ)
      norm_num
    · change (1 / 4 : ℂ) + 1 / 4 / 12 = ((13 / 48 : ℝ) : ℂ)
      norm_num
  rw [ecenY, show (1 / 12 / 12 : ℝ) = 1 / 144 by norm_num] at hY'
  have hN := hsys (a := -1 / 4) (b := 11 / 48) (c := 13 / 48) (by norm_num) (by norm_num)
    (by norm_num)
  have hM : IsCircleSystem ((circle.sum circle).sum circle)
      (Sum.elim (fun _ => ((-1 / 4 : ℝ) : ℂ))
        (Sum.elim (fun _ => ((11 / 48 : ℝ) : ℂ)) fun _ => ((13 / 48 : ℝ) : ℂ)) ∘
          Equiv.sumAssoc circle.carrier circle.carrier circle.carrier)
      (Sum.elim id (Sum.elim id id) ∘ Equiv.sumAssoc circle.carrier circle.carrier circle.carrier)
      (1 / 144) := by
    have hc : ∀ x : ℝ, IsCircleSystem circle (fun _ => (x : ℂ)) id (1 / 144) :=
      fun x => IsCircleSystem.circle (Complex.conj_ofReal x) (by norm_num)
    have h := ((hc (-1 / 4)).sum (hc (11 / 48)) fun _ _ => ?_).sum (hc (13 / 48)) ?_
    · refine (congrArg₂ (fun p q => IsCircleSystem ((circle.sum circle).sum circle) p q (1 / 144))
        ?_ ?_).mpr h <;> · funext y; rcases y with (y | y) | y <;> rfl
    · rw [← Complex.ofReal_sub, Complex.norm_real]
      norm_num
    · rintro (_ | _) _ <;>
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← Complex.ofReal_sub, Complex.norm_real]
        norm_num
  obtain ⟨ιZ, gA, hZ', hZr, -, -, -, hZv⟩ := hZ.exists_isAxialModel_prepend hA
    (Equiv.surjective _) hY' hN hM (ρ₀ := 1 / 6) (by norm_num) le_rfl
  -- the map of the plane
  obtain ⟨S, hS, hSa, hSb, hSc, hSo, hSconj⟩ := PlaneDiffeo.exists_isOrientedDiffeo_shift_real
  have hdil : ∀ a : ℝ, ∃ G : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo G ∧
      (∀ z, ‖z - (a : ℂ)‖ ≤ 1 / 96 → G z = a + (1 / 6 : ℝ) • (z - a)) ∧
      (∀ z, 1 / 64 ≤ ‖z - (a : ℂ)‖ → G z = z) ∧ ∀ z, G (conj z) = conj (G z) := fun a => by
    obtain ⟨G, h1, h2, h3, h4, -⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real a
      (c := 1 / 6) (ρ := 1 / 96) (R := 1 / 64) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    exact ⟨G, h1, h2, h3, h4⟩
  obtain ⟨G₁, hG₁, hG₁t, hG₁o, hG₁c⟩ := hdil (-1 / 4)
  obtain ⟨G₂, hG₂, hG₂t, hG₂o, hG₂c⟩ := hdil (11 / 48)
  obtain ⟨G₃, hG₃, hG₃t, hG₃o, hG₃c⟩ := hdil (13 / 48)
  have hfar : ∀ (z : ℂ) (a b : ℝ), ‖z - (b : ℂ)‖ ≤ 1 / 96 → 1 / 64 + 1 / 96 ≤ |b - a| →
      1 / 64 ≤ ‖z - (a : ℂ)‖ := fun z a b hz hab => by
    have h := norm_sub_le_norm_sub_add_norm_sub (b : ℂ) z (a : ℂ)
    rw [norm_sub_rev (b : ℂ) z, ← Complex.ofReal_sub, Complex.norm_real] at h
    rw [Real.norm_eq_abs] at h
    linarith
  have hout : ∀ (z : ℂ) (a : ℝ), 1 / 2 ≤ ‖z‖ → |a| ≤ 13 / 48 → 1 / 64 ≤ ‖z - (a : ℂ)‖ :=
    fun z a hz ha => by
      have h := norm_sub_norm_le z (a : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      linarith
  let F : ℂ ≃ₜ ℂ := S.trans (G₁.trans (G₂.trans G₃))
  have hFfix : ∀ z, 1 / 2 ≤ ‖z‖ → F z = z := fun z hz => by
    change G₃ (G₂ (G₁ (S z))) = z
    rw [hSo z hz, hG₁o z (hout z _ hz (by norm_num)), hG₂o z (hout z _ hz (by norm_num)),
      hG₃o z (hout z _ hz (by norm_num))]
  have hFconj : ∀ z, F (conj z) = conj (F z) := fun z => by
    change G₃ (G₂ (G₁ (S (conj z)))) = conj (G₃ (G₂ (G₁ (S z))))
    rw [hSconj, hG₁c, hG₂c, hG₃c]
  have hsmall : ∀ (z : ℂ) (a : ℝ), ‖z - (a : ℂ)‖ ≤ 1 / 96 →
      ‖(a : ℂ) + (1 / 6 : ℝ) • (z - a) - (a : ℂ)‖ ≤ 1 / 96 := fun z a hz => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg (z - (a : ℂ))]
  have hdir : Sum.elim (Sum.elim id id) id =
      Sum.elim id (Sum.elim id id) ∘
        Equiv.sumAssoc circle.carrier circle.carrier circle.carrier := by
    funext y
    rcases y with (y | y) | y <;> rfl
  have hZd : IsAxialModel Z ιZ _ (Sum.elim (Sum.elim id id) id) _ :=
    (congrArg (fun d => IsAxialModel Z ιZ _ d _) hdir).mpr hZ'
  obtain ⟨a, τ, τ', ha, hτ, hτ'⟩ := hX'.exists_isEquivariant hZd (s := 1 / 96) (k := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hS.trans (hG₁.trans (hG₂.trans hG₃))) hFfix (by
      rintro ((y | y) | y) z hz
      · change ‖z - (-1 / 4 + -1 / 4 / 12)‖ ≤ _ at hz
        change G₃ (G₂ (G₁ (S z))) =
          ((-1 / 4 : ℝ) : ℂ) + (1 / 6 : ℝ) • (z - (-1 / 4 + -1 / 4 / 12))
        rw [show (-1 / 4 + -1 / 4 / 12 : ℂ) = -13 / 48 by norm_num] at hz ⊢
        have e : S z - ((-1 / 4 : ℝ) : ℂ) = z - -13 / 48 := by
          rw [hSa z hz]; push_cast; ring
        have h2 : ‖S z - ((-1 / 4 : ℝ) : ℂ)‖ ≤ 1 / 96 := by rwa [e]
        rw [hG₁t _ h2, hG₂o _ (hfar _ _ _ (hsmall _ _ h2) (by norm_num)),
          hG₃o _ (hfar _ _ _ (hsmall _ _ h2) (by norm_num)), e]
      · change ‖z - (-1 / 4 + 1 / 4 / 12)‖ ≤ _ at hz
        change G₃ (G₂ (G₁ (S z))) =
          ((11 / 48 : ℝ) : ℂ) + (1 / 6 : ℝ) • (z - (-1 / 4 + 1 / 4 / 12))
        rw [show (-1 / 4 + 1 / 4 / 12 : ℂ) = -11 / 48 by norm_num] at hz ⊢
        have e : S z - ((11 / 48 : ℝ) : ℂ) = z - -11 / 48 := by
          rw [hSb z hz]; push_cast; ring
        have h2 : ‖S z - ((11 / 48 : ℝ) : ℂ)‖ ≤ 1 / 96 := by rwa [e]
        rw [hG₁o _ (hfar _ _ _ h2 (by norm_num)), hG₂t _ h2,
          hG₃o _ (hfar _ _ _ (hsmall _ _ h2) (by norm_num)), e]
      · change ‖z - (1 / 4 + 0 / 12)‖ ≤ _ at hz
        change G₃ (G₂ (G₁ (S z))) = ((13 / 48 : ℝ) : ℂ) + (1 / 6 : ℝ) • (z - (1 / 4 + 0 / 12))
        rw [show (1 / 4 + 0 / 12 : ℂ) = 1 / 4 by norm_num] at hz ⊢
        have e : S z - ((13 / 48 : ℝ) : ℂ) = z - 1 / 4 := by
          rw [hSc z hz]; push_cast; ring
        have h2 : ‖S z - ((13 / 48 : ℝ) : ℂ)‖ ≤ 1 / 96 := by rwa [e]
        rw [hG₁o _ (hfar _ _ _ h2 (by norm_num)), hG₂o _ (hfar _ _ _ h2 (by norm_num)), hG₃t _ h2,
          e])
    hFconj
  have hquarter : conj (1 / 4 : ℂ) = 1 / 4 := by simp [Complex.conj_ofNat]
  have hquarter' : conj (-1 / 4 : ℂ) = -1 / 4 := by simp [Complex.conj_ofNat]
  obtain ⟨τC, hτC⟩ := hC'.exists_reflection
  have hfC : IsFibrewise τC :=
    isFibrewise_of_model hC isCircleSystem_id hC'.isPlanarEmbedding.1
      (fun u x => by rw [zero_add]; exact hCv u x) hτC
  obtain ⟨τY, hτY⟩ := hY'.exists_reflection
  obtain ⟨ρ, hρ⟩ := hM.exists_reflection
  let τA : A.carrier → A.carrier := fun w => ca ((ca.symm w).1, ρ (ca.symm w).2)
  have hτA : ∀ w, ιZ (l₁ (τA w)) = conj (ιZ (l₁ w)) := fun w => by
    obtain ⟨⟨u, x⟩, rfl⟩ : ∃ p, ca p = w := ca.surjective w
    simp only [τA, Diffeomorph.symm_apply_apply]
    rw [hZv, hZv, map_add, map_mul, Complex.conj_ofReal]
    refine congrArg₂ (· + ·) ((hρ x).1.trans (hN.conj_cen _).symm) ?_
    refine congrArg (_ * ·) ?_
    rw [← Circle.coe_inv_eq_conj]
    exact congrArg Subtype.val (hρ x).2
  refine ⟨a, τ, τ', ha, ⟨Sum.map σ τC, σ, ⟨σ, τC, rfl, hfC, fun _ => rfl, fun _ => rfl⟩, rfl,
    fun p => ?_, fun q => ?_⟩, ⟨τA, τY, ?_, ⟨Sum.map τC σ, σ,
      ⟨τC, σ, hfC, rfl, fun _ => rfl, fun _ => rfl⟩, rfl, fun p => ?_, fun q => ?_⟩,
    fun p => ?_, fun q => ?_⟩, ιZ, _, _, hZd, ?_, rfl, rfl, hτ'⟩
  · rcases p with p | p
    · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hσ hquarter' (k := 12)
        (j := fun w => i₁ (Sum.inl w))
        (fun w => by rw [hX₁]; norm_num) p
    · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hτC hquarter (k := 12)
        (j := fun w => i₁ (Sum.inr w))
        (fun w => by rw [hX₂]; norm_num) p
  · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hσ (map_zero _) (k := 1)
      (fun w => by rw [hX₃]; simp) q
  · exact ⟨_, ca, ρ, hA, (hM.continuous_involutive_reflection hρ).1,
      (hM.continuous_involutive_reflection hρ).2, hM.dense_reflection_ne hρ,
      fun u x => by simp [τA]⟩
  · rcases p with p | p
    · exact reflection_piece hY'.isPlanarEmbedding.1 hτY hτC hquarter' (k := 12)
        (j := fun w => k₁ (Sum.inl w))
        (fun w => by rw [hY₁]; norm_num) p
    · exact reflection_piece hY'.isPlanarEmbedding.1 hτY hσ hquarter (k := 12)
        (j := fun w => k₁ (Sum.inr w))
        (fun w => by rw [hY₂]; norm_num) p
  · exact reflection_piece hY'.isPlanarEmbedding.1 hτY hσ (map_zero _) (k := 1)
      (fun w => by rw [hY₃]; simp) q
  · exact hZ'.isPlanarEmbedding.1 (by rw [hτ', hτA])
  · exact reflection_piece hZ'.isPlanarEmbedding.1 hτ' hτY (map_zero _) (k := 1)
      (fun w => by rw [hZr]; simp) q
  · rintro ((y | y) | y)
    · change ‖((-1 / 4 : ℝ) : ℂ)‖ ≤ 13 / 48 ∧ ((-1 / 4 : ℝ) : ℂ).re ≤ 13 / 48
      norm_num [Complex.norm_real]
    · change ‖((11 / 48 : ℝ) : ℂ)‖ ≤ 13 / 48 ∧ ((11 / 48 : ℝ) : ℂ).re ≤ 13 / 48
      norm_num [Complex.norm_real]
    · change ‖((13 / 48 : ℝ) : ℂ)‖ ≤ 13 / 48 ∧ ((13 / 48 : ℝ) : ℂ).re ≤ 13 / 48
      norm_num [Complex.norm_real]

/-- A map of the plane which moves the disc of radius `1 / 96` about `a` to `0` and fixes the
points of norm at least `1 / 2`, commuting with conjugation. -/
theorem exists_isOrientedDiffeo_centre {a : ℝ} (ha : |a| ≤ 1 / 4) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ (∀ z, 1 / 2 ≤ ‖z‖ → F z = z) ∧
      (∀ z, ‖z - (a : ℂ)‖ ≤ 1 / 96 → F z = (0 : ℂ) + (1 : ℝ) • (z - a)) ∧
      ∀ z, F (conj z) = conj (F z) := by
  obtain ⟨F, hF, hFt, hFo, hFc⟩ := PlaneDiffeo.exists_isOrientedDiffeo_translate_real a (-a)
    (r := 1 / 96) (R := 1 / 64) (by norm_num) (by norm_num)
  refine ⟨F, hF, fun z hz => hFo z fun t ht => ?_, fun z hz => ?_, hFc⟩
  · have h := norm_sub_norm_le z ((a + t * -a : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, show a + t * -a = (1 - t) * a by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)] at h
    rw [dist_eq_norm, show a + t * -a = (1 - t) * a by ring]
    nlinarith [abs_nonneg a, ht.1]
  · rw [hFt z hz, one_smul, Complex.ofReal_neg]
    ring

/-- **The left unitor of the circle exists.** -/
theorem exists_isEquivariant_leftUnitor (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hD : IsStandardDisc D ιD)
    (hδ : ∀ p, ιD (δ p) = conj (ιD p)) (hC : IsProduct C id c)
    {L : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
    {cl : (Icc (0 : ℝ) 1 × ((ClosedOrientedManifold.empty 1).sum circle).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ L.carrier}
    (hL : IsProduct L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) cl)
    {X : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
    {i₁ : (D.sum C).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (D.sum C) V X i₁ i₂) :
    ∃ (a : TwoBordism.Class X L) (τ : X.carrier → X.carrier) (τ' : L.carrier → L.carrier),
      a.IsEquivariant τ τ' ∧
      IsPiecewiseMap i₁ i₂ (IsPiecewiseMap Sum.inl Sum.inr (· = δ) IsFibrewise) (· = σ) τ ∧
      IsFibrewise τ' ∧
      ∃ (ι : L.carrier → ℂ) (dir : ((ClosedOrientedManifold.empty 1).sum circle).carrier → Circle),
        IsAxialModel L ι (fun _ => 0) dir (1 / 144) ∧ dir (Sum.inr (1 : Circle)) = 1 ∧
          ∀ p, ι (τ' p) = conj (ι p) := by
  obtain ⟨ιC, gC, hC', hCv, hCo⟩ :=
    hC.exists_isAxialModel isCircleSystem_id surjective_id (ρ₀ := 1 / 12) (by norm_num)
        (by norm_num)
  obtain ⟨ιX, hX', hX₁, hX₂, hX₃⟩ := hX.exists_isAxialModel_legs hV
    (hD.isAxialModel (fun y => isEmptyElim y) (fun y => isEmptyElim y) (1 / 12)) hC'
    (fun p _ => hD.outCollar_eq_polar p) hCo
  have hS : IsCircleSystem ((ClosedOrientedManifold.empty 1).sum circle) (fun _ => 0)
      (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) 1 := by
    have h := (IsCircleSystem.empty (r := 1) one_pos (fun y => isEmptyElim y)
      fun y => isEmptyElim y).sum isCircleSystem_id fun y => isEmptyElim y
    refine (congrArg₂ (fun p q => IsCircleSystem ((ClosedOrientedManifold.empty 1).sum circle)
      p q 1) ?_ ?_).mpr h <;>
    · funext y
      rcases y with y | y
      · exact isEmptyElim y
      · rfl
  obtain ⟨ιL, gL, hL', hLv, -⟩ := hL.exists_isAxialModel hS (Equiv.surjective _)
    (ρ₀ := 1 / 144) (by norm_num) (by norm_num)
  obtain ⟨F, hF, hfix, hmove, hconj⟩ := exists_isOrientedDiffeo_centre (a := 1 / 4) (by norm_num)
  have hdir : Sum.elim (fun y => isEmptyElim y) id =
      ⇑(Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) := by
    funext y
    rcases y with y | y
    · exact isEmptyElim y
    · rfl
  have hLd : IsAxialModel L ιL (fun _ => 0) (Sum.elim (fun y => isEmptyElim y) id) (1 / 144) :=
    (congrArg (fun d => IsAxialModel L ιL (fun _ => 0) d (1 / 144)) hdir).mpr hL'
  obtain ⟨a, τ, τ', ha, hτ, hτ'⟩ := hX'.exists_isEquivariant hLd (s := 1 / 96) (k := 1)
    (by norm_num) (by norm_num) one_pos (by norm_num) hF hfix (by
      rintro (y | y) z hz
      · exact isEmptyElim y
      · change ‖z - (1 / 4 + 0 / 12)‖ ≤ _ at hz
        change F z = (0 : ℂ) + (1 : ℝ) • (z - (1 / 4 + 0 / 12))
        rw [show (1 / 4 + 0 / 12 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num] at hz ⊢
        exact hmove z hz) hconj
  obtain ⟨τC, hτC⟩ := hC'.exists_reflection
  have hfC : IsFibrewise τC :=
    isFibrewise_of_model hC isCircleSystem_id hC'.isPlanarEmbedding.1
      (fun u x => by rw [zero_add]; exact hCv u x) hτC
  refine ⟨a, τ, τ', ha, ⟨Sum.map δ τC, σ, ⟨δ, τC, rfl, hfC, fun _ => rfl, fun _ => rfl⟩, rfl,
    fun p => ?_, fun q => ?_⟩, isFibrewise_of_model hL hS hL'.isPlanarEmbedding.1
      (fun u x => by rw [zero_add]; exact hLv u x) hτ', ιL, _, hLd, rfl, hτ'⟩
  · rcases p with p | p
    · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hδ (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => i₁ (Sum.inl w)) (a := -1 / 4) (fun w => by rw [hX₁]; norm_num) p
    · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hτC (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => i₁ (Sum.inr w)) (a := 1 / 4) (fun w => by rw [hX₂]; norm_num) p
  · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hσ (map_zero _) (k := 1)
      (fun w => by rw [hX₃]; simp) q

/-- **The right unitor of the circle exists.** -/
theorem exists_isEquivariant_rightUnitor (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hD : IsStandardDisc D ιD)
    (hδ : ∀ p, ιD (δ p) = conj (ιD p)) (hC : IsProduct C id c)
    {R : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
    {cr : (Icc (0 : ℝ) 1 × (circle.sum (ClosedOrientedManifold.empty 1)).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ R.carrier}
    (hR : IsProduct R (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) cr)
    {X : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
    {i₁ : (C.sum D).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (C.sum D) V X i₁ i₂) :
    ∃ (a : TwoBordism.Class X R) (τ : X.carrier → X.carrier) (τ' : R.carrier → R.carrier),
      a.IsEquivariant τ τ' ∧
      IsPiecewiseMap i₁ i₂ (IsPiecewiseMap Sum.inr Sum.inl (· = δ) IsFibrewise) (· = σ) τ ∧
      IsFibrewise τ' ∧
      ∃ (ι : R.carrier → ℂ) (dir : (circle.sum (ClosedOrientedManifold.empty 1)).carrier → Circle),
        IsAxialModel R ι (fun _ => 0) dir (1 / 144) ∧ dir (Sum.inl (1 : Circle)) = 1 ∧
          ∀ p, ι (τ' p) = conj (ι p) := by
  obtain ⟨ιC, gC, hC', hCv, hCo⟩ :=
    hC.exists_isAxialModel isCircleSystem_id surjective_id (ρ₀ := 1 / 12) (by norm_num)
        (by norm_num)
  obtain ⟨ιX, hX', hX₁, hX₂, hX₃⟩ := hX.exists_isAxialModel_legs hV hC'
    (hD.isAxialModel (fun y => isEmptyElim y) (fun y => isEmptyElim y) (1 / 12))
    hCo (fun p _ => hD.outCollar_eq_polar p)
  have hS : IsCircleSystem (circle.sum (ClosedOrientedManifold.empty 1)) (fun _ => 0)
      (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) 1 := by
    have h := isCircleSystem_id.sum (IsCircleSystem.empty (r := 1) one_pos
      (fun y => isEmptyElim y) fun y => isEmptyElim y) fun _ y => isEmptyElim y
    refine (congrArg₂ (fun p q => IsCircleSystem (circle.sum (ClosedOrientedManifold.empty 1))
      p q 1) ?_ ?_).mpr h <;>
    · funext y
      rcases y with y | y
      · rfl
      · exact isEmptyElim y
  obtain ⟨ιR, gR, hR', hRv, -⟩ := hR.exists_isAxialModel hS (Equiv.surjective _)
    (ρ₀ := 1 / 144) (by norm_num) (by norm_num)
  obtain ⟨F, hF, hfix, hmove, hconj⟩ :=
    exists_isOrientedDiffeo_centre (a := -1 / 4) (by norm_num)
  have hdir : Sum.elim id (fun y => isEmptyElim y) =
      ⇑(Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) := by
    funext y
    rcases y with y | y
    · rfl
    · exact isEmptyElim y
  have hRd : IsAxialModel R ιR (fun _ => 0) (Sum.elim id fun y => isEmptyElim y) (1 / 144) :=
    (congrArg (fun d => IsAxialModel R ιR (fun _ => 0) d (1 / 144)) hdir).mpr hR'
  obtain ⟨a, τ, τ', ha, hτ, hτ'⟩ := hX'.exists_isEquivariant hRd (s := 1 / 96) (k := 1)
    (by norm_num) (by norm_num) one_pos (by norm_num) hF hfix (by
      rintro (y | y) z hz
      · change ‖z - (-1 / 4 + 0 / 12)‖ ≤ _ at hz
        change F z = (0 : ℂ) + (1 : ℝ) • (z - (-1 / 4 + 0 / 12))
        rw [show (-1 / 4 + 0 / 12 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by norm_num] at hz ⊢
        exact hmove z hz
      · exact isEmptyElim y) hconj
  obtain ⟨τC, hτC⟩ := hC'.exists_reflection
  have hfC : IsFibrewise τC :=
    isFibrewise_of_model hC isCircleSystem_id hC'.isPlanarEmbedding.1
      (fun u x => by rw [zero_add]; exact hCv u x) hτC
  refine ⟨a, τ, τ', ha, ⟨Sum.map τC δ, σ, ⟨δ, τC, rfl, hfC, fun _ => rfl, fun _ => rfl⟩, rfl,
    fun p => ?_, fun q => ?_⟩, isFibrewise_of_model hR hS hR'.isPlanarEmbedding.1
      (fun u x => by rw [zero_add]; exact hRv u x) hτ', ιR, _, hRd, rfl, hτ'⟩
  · rcases p with p | p
    · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hτC (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => i₁ (Sum.inl w)) (a := -1 / 4) (fun w => by rw [hX₁]; norm_num) p
    · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hδ (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => i₁ (Sum.inr w)) (a := 1 / 4) (fun w => by rw [hX₂]; norm_num) p
  · exact reflection_piece hX'.isPlanarEmbedding.1 hτ hσ (map_zero _) (k := 1)
      (fun w => by rw [hX₃]; simp) q

/-- The end of the isotopy of a planar half twist is an orientation-preserving diffeomorphism. -/
theorem IsPlanarHalfTwist.exists_isOrientedDiffeo {ε : ℝ} {b : ℂ → ℂ}
    (h : IsPlanarHalfTwist ε b) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ ∀ z, F z = b z := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, -, -⟩ := h
  obtain ⟨F, hF, hFΦ⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy hΦ hΨ hinv h0
  exact ⟨F, hF, fun z => (hFΦ z).trans (h1 z)⟩

/-- A planar half twist carries the closed disc of radius `1 / 8` about each of the centres onto
the other disc by a translation. -/
theorem IsPlanarHalfTwist.apply_discs {b : ℂ → ℂ} (h : IsPlanarHalfTwist (-1) b) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 8) : b (-1 / 4 + z) = 1 / 4 + z ∧ b (1 / 4 + z) = -1 / 4 + z := by
  obtain ⟨Φ, Ψ, -, -, -, -, h1, -, hd⟩ := h
  have e : Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = -1 := by
    simp [Complex.exp_neg]
  refine ⟨?_, ?_⟩
  · rw [← h1, (hd 1 z hz).1, e]
    ring
  · rw [← h1, (hd 1 z hz).2, e]

/-- A planar half twist fixes the points of norm at least `1 / 2`. -/
theorem IsPlanarHalfTwist.apply_outside {ε : ℝ} {b : ℂ → ℂ} (h : IsPlanarHalfTwist ε b) (z : ℂ)
    (hz : 1 / 2 ≤ ‖z‖) : b z = z := by
  obtain ⟨Φ, Ψ, -, -, -, -, h1, hfix, -⟩ := h
  rw [← h1, hfix 1 z hz]

/-- **The braiding of the circle exists**: there is a class of the mapping cylinder of a
clockwise exchange of the legs. -/
theorem exists_isLegExchange (hV : IsStandardPants V ιV)
    {B : BordismB (circle.sum circle) (circle.sum circle)}
    {cb : (Icc (0 : ℝ) 1 × (circle.sum circle).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ B.carrier}
    (hB : IsProduct B (Equiv.sumComm circle.carrier circle.carrier) cb)
    {X : BordismB (circle.sum circle) circle} {j₁ : B.carrier → X.carrier}
    {j₂ : V.carrier → X.carrier} (hX : IsGluing B V X j₁ j₂) :
    ∃ (a : TwoBordism.Class V X) (ψ : V.carrier → X.carrier), a.IsMappingCylinder ψ ∧
      IsLegExchange ιV V.inCollar (Equiv.sumComm circle.carrier circle.carrier)
        (fun p => j₁ (cb p)) j₂ ψ := by
  have hsys : ∀ a b : ℝ, 3 * (1 / 12) ≤ |a - b| → IsCircleSystem (circle.sum circle)
      (Sum.elim (fun _ => (a : ℂ)) fun _ => (b : ℂ)) (Sum.elim id id) (1 / 12) := fun a b hab =>
    (IsCircleSystem.circle (Complex.conj_ofReal a) (by norm_num)).sum
      (IsCircleSystem.circle (Complex.conj_ofReal b) (by norm_num)) fun _ _ => by
        rwa [← Complex.ofReal_sub, Complex.norm_real]
  have hN : IsCircleSystem (circle.sum circle) (Sum.elim (fun _ => -1 / 4) fun _ => 1 / 4)
      (Sum.elim id id) (1 / 12) := by
    simpa using hsys (-1 / 4) (1 / 4) (by norm_num)
  have hM : IsCircleSystem (circle.sum circle)
      (Sum.elim (fun _ => -1 / 4) (fun _ => 1 / 4) ∘
        Equiv.sumComm circle.carrier circle.carrier)
      (Sum.elim id id ∘ Equiv.sumComm circle.carrier circle.carrier) (1 / 12) := by
    refine (congrArg₂ (fun p q => IsCircleSystem (circle.sum circle) p q (1 / 12)) ?_ ?_).mpr
      (hsys (1 / 4) (-1 / 4) (by norm_num)) <;>
    · funext y
      rcases y with y | y
      · first | rfl | (change (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ); norm_num)
      · first | rfl | (change (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ); norm_num)
  obtain ⟨ιX, g, hX', hXr, hg, hg0, hg1, hXv⟩ := hX.exists_isAxialModel_prepend hB
    (Equiv.surjective _) hV.isAxialModel hN hM (ρ₀ := 1 / 6) (by norm_num) le_rfl
  -- the map of the plane: a half twist, then the two new legs are made thinner
  have hh : IsPlanarHalfTwist (-1) fun z => Surface.PlanarHalfTwist.isotopy (-1) (1, z) :=
    ⟨Surface.PlanarHalfTwist.isotopy (-1), Surface.PlanarHalfTwist.inverse (-1),
      Surface.PlanarHalfTwist.contDiff_isotopy _, Surface.PlanarHalfTwist.contDiff_inverse _,
      fun s z => ⟨Surface.PlanarHalfTwist.inverse_isotopy _ s z,
        Surface.PlanarHalfTwist.isotopy_inverse _ s z⟩,
      Surface.PlanarHalfTwist.isotopy_zero _, fun _ => rfl,
      fun s _ hz => Surface.PlanarHalfTwist.isotopy_of_le _ s hz,
      fun s _ hz => ⟨Surface.PlanarHalfTwist.isotopy_left _ s hz,
        Surface.PlanarHalfTwist.isotopy_right _ s hz⟩⟩
  obtain ⟨H, hH, hHh⟩ := hh.exists_isOrientedDiffeo
  obtain ⟨S₁, hS₁, hS₁t, hS₁o, -, hS₁r⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real
    (-1 / 4) (c := 1 / 6) (ρ := 5 / 48) (R := 11 / 96) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨S₂, hS₂, hS₂t, hS₂o, -, hS₂r⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real
    (1 / 4) (c := 1 / 6) (ρ := 5 / 48) (R := 11 / 96) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  push_cast at hS₁t hS₁o hS₁r hS₂t hS₂o hS₂r
  have hsum : ∀ z : ℂ, 1 / 2 ≤ ‖z - -1 / 4‖ + ‖z - 1 / 4‖ := fun z => by
    have h := norm_sub_le (z - -1 / 4) (z - 1 / 4)
    rw [show z - -1 / 4 - (z - 1 / 4) = (1 / 2 : ℂ) by ring,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
    exact h
  let F : ℂ ≃ₜ ℂ := H.trans (S₁.trans S₂)
  have hout : ∀ w : ℂ, 11 / 96 ≤ ‖w - -1 / 4‖ → 11 / 96 ≤ ‖w - 1 / 4‖ → S₂ (S₁ w) = w :=
    fun w h1 h2 => by rw [hS₁o w h1, hS₂o w h2]
  have hfix : ∀ z, 1 / 2 ≤ ‖z‖ → F z = z := fun z hz => by
    change S₂ (S₁ (H z)) = z
    rw [hHh, hh.apply_outside z hz]
    have h1 := norm_sub_norm_le z (-1 / 4 : ℂ)
    have h2 := norm_sub_norm_le z (1 / 4 : ℂ)
    rw [show ‖(-1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at h1
    rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at h2
    exact hout z (by linarith) (by linarith)
  -- the image of a point near one centre keeps its ray and stays near the other centre
  have hnear : ∀ (S : ℂ ≃ₜ ℂ) (b : ℂ), (∀ w, 11 / 96 ≤ ‖w - b‖ → S w = w) →
      ∀ w, ‖w - b‖ < 1 / 8 → ‖S w - b‖ < 1 / 8 := fun S b hSo w hw => by
    by_contra hlt
    have h := S.injective (hSo (S w) (by linarith [not_lt.1 hlt]))
    rw [h] at hlt
    exact hlt hw
  have hmove : ∀ v : ℂ, ‖v‖ ≤ 1 / 8 →
      F (-1 / 4 + v) = S₂ (1 / 4 + v) ∧ F (1 / 4 + v) = S₁ (-1 / 4 + v) := fun v hv => by
    obtain ⟨e1, e2⟩ := hh.apply_discs v hv
    refine ⟨?_, ?_⟩
    · change S₂ (S₁ (H (-1 / 4 + v))) = _
      rw [hHh, e1, hS₁o (1 / 4 + v) (by
        have := hsum (1 / 4 + v)
        rw [add_sub_cancel_left] at this
        linarith)]
    · change S₂ (S₁ (H (1 / 4 + v))) = _
      rw [hHh, e2]
      refine hS₂o _ ?_
      have h3 : ‖S₁ (-1 / 4 + v) - -1 / 4‖ ≤ 1 / 8 := by
        rcases lt_or_ge ‖v‖ (11 / 96) with h | h
        · exact (hnear S₁ _ hS₁o _ (by rw [add_sub_cancel_left]; linarith)).le
        · rw [hS₁o _ (by rwa [add_sub_cancel_left]), add_sub_cancel_left]
          exact hv
      have := hsum (S₁ (-1 / 4 + v))
      linarith
  have hXd : IsAxialModel X ιX
      (Sum.elim (fun _ => -1 / 4) (fun _ => 1 / 4) ∘ Equiv.sumComm circle.carrier circle.carrier)
      (Sum.elim id id) (1 / 12 * (1 / 6)) := by
    refine (congrArg (fun d => IsAxialModel X ιX _ d _) ?_).mpr hX'
    funext y
    rcases y with y | y <;> rfl
  obtain ⟨a, ψ, ha, hψ⟩ := hV.isAxialModel.exists_isMappingCylinder hXd (s := 5 / 48)
    (k := 1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hH.trans (hS₁.trans hS₂)) hfix (by
      rintro (y | y) z hz
      · change ‖z - -1 / 4‖ ≤ _ at hz
        change F z = (1 / 4 : ℂ) + (1 / 6 : ℝ) • (z - -1 / 4)
        conv_lhs => rw [← add_sub_cancel (-1 / 4 : ℂ) z]
        rw [(hmove _ (by linarith)).1, hS₂t _ (by rwa [add_sub_cancel_left]), add_sub_cancel_left]
      · change ‖z - 1 / 4‖ ≤ _ at hz
        change F z = (-1 / 4 : ℂ) + (1 / 6 : ℝ) • (z - 1 / 4)
        conv_lhs => rw [← add_sub_cancel (1 / 4 : ℂ) z]
        rw [(hmove _ (by linarith)).2, hS₁t _ (by rwa [add_sub_cancel_left]), add_sub_cancel_left])
  refine ⟨a, ψ, ha, fun z => Surface.PlanarHalfTwist.isotopy (-1) (1, z), hh, fun p q h1 h2 hq =>
    hX'.isPlanarEmbedding.1 ?_, fun t x => ?_⟩
  · -- off the legs the map is the half twist
    rw [hψ, hXr, hq]
    change S₂ (S₁ (H (ιV p))) = _
    rw [hHh]
    have key : ∀ d : ℂ, ‖d‖ ≤ 1 / 8 → ∀ (c c' : ℂ),
        Surface.PlanarHalfTwist.isotopy (-1) (1, c + d) = c' + d →
          Surface.PlanarHalfTwist.isotopy (-1) (1, ιV p) = c' + d → ιV p = c + d :=
      fun d _ c c' e e' => H.injective (by rw [hHh, hHh, e, e'])
    refine hout _ ?_ ?_
    · by_contra hlt
      have hd := (not_le.1 hlt).le.trans (show (11 / 96 : ℝ) ≤ 1 / 8 by norm_num)
      have e := key _ hd _ _ (hh.apply_discs _ hd).2 (by ring)
      have := congrArg (fun z : ℂ => ‖z - 1 / 4‖) e
      simp only [add_sub_cancel_left] at this
      linarith [not_le.1 hlt]
    · by_contra hlt
      have hd := (not_le.1 hlt).le.trans (show (11 / 96 : ℝ) ≤ 1 / 8 by norm_num)
      have e := key _ hd _ _ (hh.apply_discs _ hd).1 (by ring)
      have := congrArg (fun z : ℂ => ‖z + 1 / 4‖) e
      rw [show ∀ v : ℂ, -1 / 4 + v + 1 / 4 = v from fun v => by ring] at this
      linarith [not_le.1 hlt]
  · -- the collar lines
    obtain ⟨w, e⟩ : ∃ w : Circle, Sum.elim id id x = w := ⟨_, rfl⟩
    obtain ⟨b, b', S, hcl, hb, hSo, hSr, hFS, hfx⟩ : ∃ (b b' : ℂ) (S : ℂ ≃ₜ ℂ),
        ιV (V.inCollar (t, x)) = b + ((1 / 12 * kappa (halfLineCoord t) : ℝ) : ℂ) * w ∧
        (Sum.elim (fun _ => -1 / 4) (fun _ => 1 / 4) ∘
          Equiv.sumComm circle.carrier circle.carrier) x = b' ∧
        (∀ v, 11 / 96 ≤ ‖v - b'‖ → S v = v) ∧
        (∀ v, ∃ μ : ℝ, 0 < μ ∧ S v - b' = μ • (v - b')) ∧
        (∀ v, ‖v‖ ≤ 1 / 8 → F (b + v) = S (b' + v)) ∧
        ∀ s, ιV (V.inCollar (s, Equiv.sumComm circle.carrier circle.carrier x)) =
          b' + ((1 / 12 * kappa (halfLineCoord s) : ℝ) : ℂ) * w := by
      rcases x with x | x <;> (subst e)
      · exact ⟨-1 / 4, 1 / 4, S₂, hV.inCollar_inl_eq_polar (t, x), rfl, hS₂o, hS₂r,
          fun v hv => (hmove v hv).1, fun s => hV.inCollar_inr_eq_polar (s, x)⟩
      · exact ⟨1 / 4, -1 / 4, S₁, hV.inCollar_inr_eq_polar (t, x), rfl, hS₁o, hS₁r,
          fun v hv => (hmove v hv).2, fun s => hV.inCollar_inl_eq_polar (s, x)⟩
    set ρ := 1 / 12 * kappa (halfLineCoord t) with hρ
    have hρ0 : 0 < ρ := by have := kappa_pos (halfLineCoord t); positivity
    have hρ8 : ρ < 1 / 8 := by rw [hρ]; linarith [kappa_lt (halfLineCoord t)]
    have hn : ∀ a : ℝ, 0 ≤ a → ‖(a : ℂ) * (w : ℂ)‖ = a := fun a ha' => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ha']
    obtain ⟨μ, hμ, hμe⟩ := hSr (b' + (ρ : ℂ) * w)
    have hval : ιX (ψ (V.inCollar (t, x))) = b' + ((μ * ρ : ℝ) : ℂ) * w := by
      rw [hψ, hcl]
      change F (b + (ρ : ℂ) * w) = _
      rw [hFS _ (by rw [hn _ hρ0.le]; exact hρ8.le), ← sub_eq_iff_eq_add', hμe,
        add_sub_cancel_left, Complex.real_smul]
      push_cast
      ring
    have hlt : μ * ρ < 1 / 8 := by
      have h := hnear S b' hSo (b' + (ρ : ℂ) * w)
          (by rw [add_sub_cancel_left, hn _ hρ0.le]; exact hρ8)
      rw [hμe, norm_smul, add_sub_cancel_left, hn _ hρ0.le, Real.norm_of_nonneg hμ.le] at h
      exact h
    have hge : 1 / 72 ≤ μ * ρ := by
      have h := hXd.le_norm_sub (ψ (V.inCollar (t, x))) x
      rw [hval] at h
      have h' := h.trans_eq (congrArg (fun c => ‖b' + ((μ * ρ : ℝ) : ℂ) * (w : ℂ) - c‖) hb)
      simp only [add_sub_cancel_left] at h'
      rw [hn _ (by positivity)] at h'
      linarith
    by_cases hr : μ * ρ ≤ 1 / 12
    · left
      obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
        (show μ * ρ ∈ Icc (g 0) (g 1) by rw [hg0, hg1]; constructor <;> linarith)
      refine ⟨⟨v, hv⟩, hX'.isPlanarEmbedding.1 ?_⟩
      rw [hval, hXv, hgv]
      refine congrArg₂ (fun p q => p + ((μ * ρ : ℝ) : ℂ) * ((q : Circle) : ℂ)) hb.symm ?_
      rw [← e]
      rcases x with x | x <;> rfl
    · right
      have hu : 1 ≤ 12 * (μ * ρ) ∧ 12 * (μ * ρ) < 3 / 2 := by constructor <;> linarith
      refine ⟨halfLineMk (kappaInv (12 * (μ * ρ))), hX'.isPlanarEmbedding.1 ?_⟩
      rw [hval, hXr, hfx, halfLineCoord_mk_of_nonneg (kappaInv_nonneg hu.1 hu.2),
        kappa_kappaInv (by linarith) hu.2]
      push_cast
      ring

end Witnesses

end BordismB
