/-
Planar models of bordisms into the circle whose holes are round and centred on the real axis.
-/
import Canon.Bordism.Bicategory
import Canon.Lemmas.Bordism.CircleSystem
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.PantsGluing
import Canon.Lemmas.Bordism.PantsPlacement
import Canon.Lemmas.PlanarDomain.AnnulusProfile

/-!
# Axial models of bordisms into the circle

An axial model of a bordism `W` from `M` to the circle is a planar embedding whose image is the
closed unit disc without round discs of one radius centred on the real axis, the collars being
polar near the two ends.  Such an image is stable under complex conjugation, so `W` has a
reflection.  The disc, the pair of pants and the products onto the circle have axial models, and
these are inherited by the gluings of the circle pseudomonoid: bordisms glued into the legs of a
pair of pants, and products glued in front of a bordism with an axial model.

## Main definitions and results

* `BordismB.IsAxialModel W ι cen dir r`: the axial models.
* `BordismB.IsAxialModel.exists_reflection`: the reflection.
* `BordismB.IsStandardPants.isAxialModel`, `BordismB.IsStandardDisc.isAxialModel`,
  `BordismB.IsProduct.exists_isAxialModel`: the basic models.
* `BordismB.IsGluing.exists_isAxialModel_legs`, `BordismB.IsGluing.exists_isAxialModel_prepend`:
  the models of gluings.
* `BordismB.IsPlanarEmbedding.exists_diffeomorph_of_image`: an ambient diffeomorphism which
  carries one planar image to another comes from a diffeomorphism of the bordisms.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace BordismB

open PlanarDomain Manifold

/-- A planar embedding of `W` whose image is the closed unit disc without the open discs of
radius `r` about the real points `cen y`, the collars being polar near the two ends, with
direction `dir y` at the point `y` of the incoming end. -/
structure IsAxialModel {M : ClosedOrientedManifold 1} (W : BordismB M circle) (ι : W.carrier → ℂ)
    (cen : M.carrier → ℂ) (dir : M.carrier → Circle) (r : ℝ) : Prop where
  /-- The model is a planar embedding. -/
  isPlanarEmbedding : W.IsPlanarEmbedding ι
  /-- The image is the unit disc without the holes. -/
  range_eq : range ι = Metric.closedBall 0 1 \ ⋃ y, Metric.ball (cen y) r
  /-- The holes lie inside the disc. -/
  inside : ∀ y, ‖cen y‖ + r < 1
  /-- The centres are real. -/
  conj_cen : ∀ y, conj (cen y) = cen y
  /-- The incoming collar is polar near the boundary. -/
  inCollar_eq : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : EuclideanHalfSpace 1) (y : M.carrier), s.1 0 < ε →
    ι (W.inCollar (s, y)) = polar (cen y) r (halfLineCoord s, dir y)
  /-- The outgoing collar is polar near the boundary. -/
  outCollar_eq : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : EuclideanHalfSpace 1) (w : Circle), s.1 0 < ε →
    ι (W.outCollar (s, w)) = polar 0 1 (-halfLineCoord s, w)

section General

variable {M : ClosedOrientedManifold 1} {W : BordismB M circle} {ι : W.carrier → ℂ}
  {cen : M.carrier → ℂ} {dir : M.carrier → Circle} {r : ℝ}

/-- A point of an axial model is outside every hole. -/
theorem IsAxialModel.le_norm_sub (h : IsAxialModel W ι cen dir r) (w : W.carrier) (y : M.carrier) :
    r ≤ ‖ι w - cen y‖ := by
  have hw : ι w ∈ range ι := mem_range_self w
  rw [h.range_eq] at hw
  by_contra hlt
  exact hw.2 (mem_iUnion.2 ⟨y, by rw [Metric.mem_ball, dist_eq_norm]; linarith [not_le.1 hlt]⟩)

/-- The incoming boundary of an axial model is the union of the circles of its holes. -/
theorem IsAxialModel.inCollar_zero (h : IsAxialModel W ι cen dir r) (y : M.carrier) :
    ι (W.inCollar (halfLineMk 0, y)) = cen y + (r : ℂ) * dir y := by
  obtain ⟨ε, hε, he⟩ := h.inCollar_eq
  have h0 : halfLineCoord (halfLineMk 0) = 0 := by simp
  rw [he _ y (by rw [show (halfLineMk 0).1 0 = halfLineCoord (halfLineMk 0) from rfl, h0]; exact
      hε),
    h0, polar_zero_right]

/-- An axial model is stable under conjugation, so the bordism has a reflection. -/
theorem IsAxialModel.exists_reflection (h : IsAxialModel W ι cen dir r) :
    ∃ τ : W.carrier → W.carrier, ∀ w, ι (τ w) = conj (ι w) := by
  have key : ∀ w, conj (ι w) ∈ range ι := fun w => by
    have hw : ι w ∈ range ι := mem_range_self w
    rw [h.range_eq] at hw ⊢
    refine ⟨by simpa using hw.1, fun hm => hw.2 ?_⟩
    obtain ⟨y, hy⟩ := mem_iUnion.1 hm
    refine mem_iUnion.2 ⟨y, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [← h.conj_cen y, ← map_sub, Complex.norm_conj] at hy
    exact hy
  choose τ hτ using key
  exact ⟨τ, hτ⟩

/-- An orientation-preserving diffeomorphism of the plane which carries the image of one planar
embedding onto that of another comes from an orientation-preserving diffeomorphism of the
bordisms. -/
theorem IsPlanarEmbedding.exists_diffeomorph_of_image {N : ClosedOrientedManifold 1}
    {V V' : BordismB M N} {κ : V.carrier → ℂ} {κ' : V'.carrier → ℂ} (h : V.IsPlanarEmbedding κ)
    (h' : V'.IsPlanarEmbedding κ') {F : ℂ ≃ₜ ℂ} (hF : PlaneDiffeo.IsOrientedDiffeo F)
    (himage : F '' range κ = range κ') :
    ∃ ψ : V.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ V'.carrier,
      V.orientation.Preserves V'.orientation ψ ∧ ∀ x, κ' (ψ x) = F (κ x) :=
  (h.comp_isOrientedDiffeo hF).exists_diffeomorph h' ((range_comp F κ).trans himage)

end General

/-- A standard model of the pair of pants is axial. -/
theorem IsStandardPants.isAxialModel {V : BordismB (circle.sum circle) circle} {κ : V.carrier → ℂ}
    (h : IsStandardPants V κ) :
    IsAxialModel V κ (Sum.elim (fun _ => -1 / 4) fun _ => 1 / 4) (Sum.elim id id) (1 / 12) where
  isPlanarEmbedding := h.1
  range_eq := by
    rw [h.2.1, pantsRegion_eq_diff]
    congr 1
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hz | hz)
      · exact ⟨Sum.inl (1 : Circle), hz⟩
      · exact ⟨Sum.inr (1 : Circle), hz⟩
    · rintro ⟨y | y, hz⟩
      · exact Or.inl hz
      · exact Or.inr hz
  inside y := by rcases y with y | y <;> norm_num
  conj_cen y := by rcases y with y | y <;> simp [map_div₀, Complex.conj_ofNat]
  inCollar_eq := ⟨1, one_pos, fun s y _ => by
    rcases y with y | y
    · exact h.inCollar_inl_eq_polar (s, y)
    · exact h.inCollar_inr_eq_polar (s, y)⟩
  outCollar_eq := ⟨1, one_pos, fun s w _ => h.outCollar_eq_polar (s, w)⟩

/-- A standard model of the disc is axial, with no hole. -/
theorem IsStandardDisc.isAxialModel {D : BordismB (ClosedOrientedManifold.empty 1) circle}
    {κ : D.carrier → ℂ} (h : IsStandardDisc D κ)
    (cen : (ClosedOrientedManifold.empty 1).carrier → ℂ)
    (dir : (ClosedOrientedManifold.empty 1).carrier → Circle) (r : ℝ) :
    IsAxialModel D κ cen dir r where
  isPlanarEmbedding := h.1
  range_eq := by rw [h.2.1, iUnion_of_empty, Set.sdiff_empty]
  inside y := isEmptyElim y
  conj_cen y := isEmptyElim y
  inCollar_eq := ⟨1, one_pos, fun _ y _ => isEmptyElim y⟩
  outCollar_eq := ⟨1, one_pos, fun s w _ => h.outCollar_eq_polar (s, w)⟩

/-- A product read through a circle system: the point `(u, x)` goes to `cen x + g(u) dir x`, the
two collars being polar up to height `1 / 2`. -/
theorem IsProduct.exists_planarModel {M N : ClosedOrientedManifold 1} {P : BordismB M N}
    {f : M.carrier → N.carrier}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ P.carrier}
    (hP : IsProduct P f c) {cen : M.carrier → ℂ} {dir : M.carrier → Circle} {r ρ₀ : ℝ}
    (hS : IsCircleSystem M cen dir r) (h0 : 0 < ρ₀) (h1 : ρ₀ ≤ 1 / 6) :
    ∃ (ι : P.carrier → ℂ) (g : ℝ → ℝ), P.IsPlanarEmbedding ι ∧ Continuous g ∧ StrictMono g ∧
      g 0 = r * ρ₀ ∧ g 1 = r ∧
      (∀ (u : Icc (0 : ℝ) 1) x, ι (c (u, x)) = cen x + (g u : ℂ) * dir x) ∧
      range ι = {z | ∃ y, r * ρ₀ ≤ ‖z - cen y‖ ∧ ‖z - cen y‖ ≤ r} ∧
      (∀ s x, halfLineCoord s ≤ 1 / 2 →
        ι (P.inCollar (s, x)) = polar (cen x) (r * ρ₀) (halfLineCoord s, dir x)) ∧
      ∀ s x, halfLineCoord s ≤ 1 / 2 →
        ι (P.outCollar (s, f x)) = polar (cen x) r (-halfLineCoord s, dir x) := by
  obtain ⟨ρ, hρ, hd, hin, hout⟩ := exists_annulusProfile h0 h1
  have hρ0 : ρ 0 = ρ₀ := by
    rw [hin 0 (by norm_num)]
    simp [collarProfileInv, kappa_zero]
  have hρ1 : ρ 1 = 1 := by
    rw [hout 1 (by norm_num)]
    simp [collarProfileInv, kappa_zero]
  have hpos : 0 < ρ 0 := hρ0 ▸ h0
  let e : P.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (cylinder M).carrier :=
    c.symm.trans (cylinderDiffeomorph M).symm
  have he : P.orientation.Preserves (cylinder M).orientation e :=
    (Manifold.Orientation.Preserves.diffeomorph_symm hP.1).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm M)
  have hval : ∀ (u : Icc (0 : ℝ) 1) x, annuliMap M cen dir r ρ (e (c (u, x))) =
      cen x + r • annulusMap ρ (u, dir x) := fun u x => by
    simp [e, annuliMap]
  have hm := hS.isPlanarEmbedding ρ hρ hd hpos hρ1
  have hιe : P.IsPlanarEmbedding (annuliMap M cen dir r ρ ∘ e) :=
    isPlanarEmbedding_iff.2 ⟨hm.isSmoothDomain.comp_diffeomorph e, fun x =>
      Manifold.Orientation.PreservesAt.comp (hm.preserves (e x)) (he x)
        (hm.2.1.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)⟩
  refine ⟨annuliMap M cen dir r ρ ∘ e, fun u => r * ρ u, hιe,
    continuous_const.mul hρ.continuous,
    (strictMono_of_deriv_pos hd).const_mul hS.pos, by simp [hρ0], by simp [hρ1],
    fun u x => ?_, ?_, fun s x hs => ?_, fun s x hs => ?_⟩
  · rw [comp_apply, hval, annulusMap, Complex.real_smul]
    push_cast
    ring
  · rw [show range (annuliMap M cen dir r ρ ∘ e) = range (annuliMap M cen dir r ρ) from
      e.surjective.range_comp _, hS.range_annuliMap hρ hd hpos hρ1, hρ0]
  · rw [comp_apply, hP.2.1 s x (cylinderInCollar Circle (s, dir x)).1
      (cylinderInCollar_fst (s, dir x)), hval]
    have h2 := annulusMap_cylinderInCollar hin (s, dir x) hs
    rw [show cylinderInCollar Circle (s, dir x) =
      ((cylinderInCollar Circle (s, dir x)).1, dir x) from rfl] at h2
    rw [h2, add_smul_polar]
  · rw [comp_apply, hP.2.2 s x (cylinderOutCollar Circle (s, dir x)).1
      (cylinderOutCollar_fst (s, dir x)), hval]
    have h2 := annulusMap_cylinderOutCollar hout (s, dir x) hs
    rw [show cylinderOutCollar Circle (s, dir x) =
      ((cylinderOutCollar Circle (s, dir x)).1, dir x) from rfl] at h2
    rw [h2, add_smul_polar, mul_one]

/-- **A product onto the circle has an axial model**: an annulus of inner radius `ρ₀`, with the
outgoing collar polar up to height `1 / 2`. -/
theorem IsProduct.exists_isAxialModel {M : ClosedOrientedManifold 1} {P : BordismB M circle}
    {f : M.carrier → Circle}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ P.carrier}
    (hP : IsProduct P f c) (hS : IsCircleSystem M (fun _ => 0) f 1) (hf : Surjective f) {ρ₀ : ℝ}
    (h0 : 0 < ρ₀) (h1 : ρ₀ ≤ 1 / 6) :
    ∃ (ι : P.carrier → ℂ) (g : ℝ → ℝ), IsAxialModel P ι (fun _ => 0) f ρ₀ ∧
      (∀ (u : Icc (0 : ℝ) 1) x, ι (c (u, x)) = (g u : ℂ) * f x) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
        ι (P.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2) := by
  obtain ⟨ι, g, hι, -, -, -, -, hval, hr, hin, hout⟩ := hP.exists_planarModel hS h0 h1
  have ho : ∀ (s : EuclideanHalfSpace 1) (w : Circle), halfLineCoord s ≤ 1 / 2 →
      ι (P.outCollar (s, w)) = polar 0 1 (-halfLineCoord s, w) := fun s w hs => by
    obtain ⟨x, rfl⟩ := hf w
    exact hout s x hs
  obtain ⟨x₀, -⟩ := hf 1
  refine ⟨ι, g, ⟨hι, ?_, fun _ => ?_, fun _ => map_zero _, ⟨1 / 2, by norm_num, fun s x hs => ?_⟩,
    ⟨1 / 2, by norm_num, fun s w hs => ho s w hs.le⟩⟩, fun u x => ?_, fun p hp => ho p.1 p.2 hp⟩
  · rw [hr]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, Metric.mem_ball,
      Metric.mem_closedBall, dist_zero_right, sub_zero, one_mul, not_exists, not_lt]
    exact ⟨fun ⟨_, a, b⟩ => ⟨b, fun _ => a⟩, fun ⟨a, b⟩ => ⟨x₀, b x₀, a⟩⟩
  · simp only [norm_zero, zero_add]
    linarith
  · simpa using hin s x hs.le
  · simpa using hval u x

/-- **Bordisms glued into the legs of a pair of pants have an axial model**, which is the model of
the pair of pants on it and scaled placements of the two models on the legs. -/
theorem IsGluing.exists_isAxialModel_legs {M₁ M₂ : ClosedOrientedManifold 1}
    {W₁ : BordismB M₁ circle} {W₂ : BordismB M₂ circle} {V : BordismB (circle.sum circle) circle}
    {X : BordismB (M₁.sum M₂) circle} {j₁ : (W₁.sum W₂).carrier → X.carrier}
    {j₂ : V.carrier → X.carrier} {ιp : V.carrier → ℂ} {ι₁ : W₁.carrier → ℂ}
    {ι₂ : W₂.carrier → ℂ} {cen₁ : M₁.carrier → ℂ} {cen₂ : M₂.carrier → ℂ}
    {dir₁ : M₁.carrier → Circle} {dir₂ : M₂.carrier → Circle} {r : ℝ}
    (hp : IsStandardPants V ιp) (h : IsGluing (W₁.sum W₂) V X j₁ j₂)
    (h₁ : IsAxialModel W₁ ι₁ cen₁ dir₁ r) (h₂ : IsAxialModel W₂ ι₂ cen₂ dir₂ r)
    (ho₁ : ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
      ι₁ (W₁.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2))
    (ho₂ : ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
      ι₂ (W₂.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2)) :
    ∃ ι : X.carrier → ℂ,
      IsAxialModel X ι (Sum.elim (fun y => -1 / 4 + cen₁ y / 12) fun y => 1 / 4 + cen₂ y / 12)
        (Sum.elim dir₁ dir₂) (r / 12) ∧
      (∀ w, ι (j₁ (Sum.inl w)) = -1 / 4 + ι₁ w / 12) ∧
      (∀ w, ι (j₁ (Sum.inr w)) = 1 / 4 + ι₂ w / 12) ∧ ∀ v, ι (j₂ v) = ιp v := by
  have hU : ∀ {M' : ClosedOrientedManifold 1} {cen : M'.carrier → ℂ},
      (∀ y, ‖cen y‖ + r < 1) → (⋃ y, Metric.ball (cen y) r) ⊆ Metric.ball 0 1 := by
    intro M' cen hc
    refine iUnion_subset fun y z hz => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' z (cen y), hc y]
  obtain ⟨ι, hι, hr, ⟨ε₁, hε₁, hin₁⟩, ⟨ε₂, hε₂, hin₂⟩, ⟨δ, hδ, hout⟩, e₁, e₂, e₃⟩ :=
    IsGluing.exists_isPlanarEmbedding_legs hp h h₁.isPlanarEmbedding h₂.isPlanarEmbedding
      (hU h₁.inside) (hU h₂.inside) h₁.range_eq h₂.range_eq ho₁ ho₂
  obtain ⟨η₁, hη₁, hl₁⟩ := h₁.inCollar_eq
  obtain ⟨η₂, hη₂, hl₂⟩ := h₂.inCollar_eq
  have hsc : ∀ (b a : ℂ) (t : ℝ) (w : Circle),
      b + polar a r (t, w) / 12 = polar (b + a / 12) (r / 12) (t, w) := fun b a t w => by
    simp only [polar]
    push_cast
    ring
  have hnorm : ∀ (b a : ℂ), ‖b‖ = 1 / 4 → ‖a‖ + r < 1 → ‖b + a / 12‖ + r / 12 < 1 :=
    fun b a hb ha => by
      have := norm_add_le b (a / 12)
      rw [norm_div, Complex.norm_ofNat, hb] at this
      linarith
  refine ⟨ι, ⟨hι, ?_, ?_, ?_, ⟨min (min ε₁ η₁) (min ε₂ η₂), by positivity, ?_⟩,
    ⟨δ, hδ, fun s w hs => hout (s, w) hs⟩⟩, e₁, e₂, e₃⟩
  · rw [hr, image_iUnion, image_iUnion]
    congr 1
    ext z
    simp only [mem_union, mem_iUnion, image_add_div_twelve_ball]
    exact ⟨fun h => h.elim (fun ⟨y, hy⟩ => ⟨Sum.inl y, hy⟩) fun ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩,
      fun ⟨y, hy⟩ => match y with
        | .inl y => Or.inl ⟨y, hy⟩
        | .inr y => Or.inr ⟨y, hy⟩⟩
  · rintro (y | y)
    · exact hnorm _ _ (by norm_num) (h₁.inside y)
    · exact hnorm _ _ (by norm_num) (h₂.inside y)
  · rintro (y | y)
    · simp [map_div₀, Complex.conj_ofNat, h₁.conj_cen]
    · simp [map_div₀, Complex.conj_ofNat, h₂.conj_cen]
  · rintro s (y | y) hs
    · rw [hin₁ s y (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
        hl₁ s y (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hsc]
      rfl
    · rw [hin₂ s y (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
        hl₂ s y (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))), hsc]
      rfl

/-- **A product glued in front of a bordism with an axial model has an axial model**: rings are
glued into the holes, and the model is unchanged on the bordism. -/
theorem IsGluing.exists_isAxialModel_prepend {M N : ClosedOrientedManifold 1} {P : BordismB M N}
    {Y : BordismB N circle} {Z : BordismB M circle} {j₁ : P.carrier → Z.carrier}
    {j₂ : Y.carrier → Z.carrier} {f : M.carrier → N.carrier}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ P.carrier}
    {κ : Y.carrier → ℂ} {cen : N.carrier → ℂ} {dir : N.carrier → Circle} {r ρ₀ : ℝ}
    (h : IsGluing P Y Z j₁ j₂) (hP : IsProduct P f c) (hf : Surjective f)
    (hY : IsAxialModel Y κ cen dir r) (hN : IsCircleSystem N cen dir r)
    (hM : IsCircleSystem M (cen ∘ f) (dir ∘ f) r) (h0 : 0 < ρ₀) (h1 : ρ₀ ≤ 1 / 6) :
    ∃ (ι : Z.carrier → ℂ) (g : ℝ → ℝ),
      IsAxialModel Z ι (cen ∘ f) (dir ∘ f) (r * ρ₀) ∧ (∀ q, ι (j₂ q) = κ q) ∧ Continuous g ∧
      g 0 = r * ρ₀ ∧ g 1 = r ∧
      ∀ (u : Icc (0 : ℝ) 1) x, ι (j₁ (c (u, x))) = cen (f x) + (g u : ℂ) * dir (f x) := by
  obtain ⟨κ₁, g, hκ₁, hg, hgm, hg0, hg1, hval, hr₁, hin₁, hout₁⟩ :=
    hP.exists_planarModel hM h0 h1
  obtain ⟨η, hη, hYin⟩ := hY.inCollar_eq
  have hrρ : r * ρ₀ ≤ r := by nlinarith [hN.pos]
  have hcoord0 : halfLineCoord (halfLineMk 0) = 0 := by simp
  have hone : ∀ x, P.outCollar (halfLineMk 0, f x) = c (⟨1, by simp⟩, x) := fun x =>
    hP.2.2 _ x ⟨1, by simp⟩ (by simp [show (halfLineMk 0).1 0 = (0 : ℝ) from hcoord0])
  have hedge : ∀ x, κ₁ (P.outCollar (halfLineMk 0, f x)) = κ (Y.inCollar (halfLineMk 0, f x)) :=
    fun x => by
      rw [hout₁ _ x (by rw [hcoord0]; norm_num), hY.inCollar_zero, hcoord0, neg_zero,
        polar_zero_right]
      rfl
  have hmeet : ∀ w₁ w₂, κ₁ w₁ = κ w₂ ↔ ∃ y : N.carrier,
      w₁ = P.outCollar (halfLineMk 0, y) ∧ w₂ = Y.inCollar (halfLineMk 0, y) := by
    intro w₁ w₂
    constructor
    · intro e
      obtain ⟨⟨u, x⟩, rfl⟩ : ∃ p, c p = w₁ := c.surjective w₁
      have h2 := hY.le_norm_sub w₂ (f x)
      rw [← e, hval, comp_apply, add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe,
        mul_one, Real.norm_of_nonneg (le_trans (by nlinarith [hN.pos]) (hg0 ▸ hgm.monotone u.2.1))]
        at h2
      have hu : u = ⟨1, by simp⟩ :=
        Subtype.ext (le_antisymm u.2.2 (hgm.le_iff_le.1 (hg1.le.trans h2)))
      subst hu
      refine ⟨f x, (hone x).symm, hY.isPlanarEmbedding.1 ?_⟩
      rw [← hedge x, hone x, e]
    · rintro ⟨y, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := hf y
      exact hedge x
  have hb : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (bicollar P Y κ₁ κ) (0, y) := by
    intro y
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hN.isLocalDiffeomorphAt y) ?_
    have hnhds : Ioo (-(1 / 2) : ℝ) η ×ˢ (univ : Set N.carrier) ∈ 𝓝 ((0 : ℝ), y) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by norm_num, hη⟩, trivial⟩
    filter_upwards [hnhds] with q hq
    obtain ⟨t, y'⟩ := q
    obtain ⟨⟨ht, ht'⟩, -⟩ := hq
    unfold bicollar
    split_ifs with h'
    · obtain ⟨x, rfl⟩ := hf y'
      have hc : halfLineCoord (halfLineMk (-t)) = -t :=
        halfLineCoord_mk_of_nonneg (by linarith [show t ≤ 0 from h'])
      rw [hout₁ _ x (by rw [hc]; linarith), hc, neg_neg]
      rfl
    · have hc : halfLineCoord (halfLineMk t) = t :=
        halfLineCoord_mk_of_nonneg (le_of_not_ge h')
      rw [hYin _ _ (lt_of_eq_of_lt hc ht'), hc]
  obtain ⟨ι, hι, hl, hr, hrange, ⟨ε₁, hε₁, hi⟩, ⟨ε₂, hε₂, ho⟩⟩ :=
    h.exists_isPlanarEmbedding hκ₁ hY.isPlanarEmbedding hmeet hb
  obtain ⟨η', hη', hYout⟩ := hY.outCollar_eq
  refine ⟨ι, g, ⟨hι, ?_, fun x => ?_, fun x => hY.conj_cen _,
    ⟨min ε₁ (1 / 2), by positivity, fun s x hs => ?_⟩,
    ⟨min ε₂ η', lt_min hε₂ hη', fun s w hs => ?_⟩⟩, hr, hg, hg0, hg1,
    fun u x => (hl _).trans (hval u x)⟩
  · rw [hrange, hr₁, hY.range_eq]
    ext z
    simp only [mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, Metric.mem_ball,
      Metric.mem_closedBall, dist_eq_norm, sub_zero, not_exists, not_lt, comp_apply]
    constructor
    · rintro (⟨x, ha, hb'⟩ | ⟨ha, hb'⟩)
      · refine ⟨?_, fun x' => ?_⟩
        · linarith [norm_le_norm_add_norm_sub' z (cen (f x)), hY.inside (f x)]
        · by_cases e : cen (f x') = cen (f x)
          · rwa [e]
          · have hsep := hN.separated (f x') (f x) e
            have := norm_sub_le (z - cen (f x)) (z - cen (f x'))
            rw [sub_sub_sub_cancel_left] at this
            linarith [hN.pos]
      · exact ⟨ha, fun x' => hrρ.trans (hb' _)⟩
    · rintro ⟨ha, hb'⟩
      by_cases hall : ∀ y, r ≤ ‖z - cen y‖
      · exact Or.inr ⟨ha, hall⟩
      · obtain ⟨y, hy⟩ := not_forall.1 hall
        obtain ⟨x, rfl⟩ := hf y
        exact Or.inl ⟨x, hb' x, (not_le.1 hy).le⟩
  · rw [comp_apply]
    linarith [hY.inside (f x)]
  · rw [hi (s, x) (hs.trans_le (min_le_left _ _)),
      hin₁ s x (le_of_lt (hs.trans_le (min_le_right _ _)))]
  · rw [ho (s, w) (hs.trans_le (min_le_left _ _)), hYout s w (hs.trans_le (min_le_right _ _))]

end BordismB
