/-
Parametrisations of gluing cobordisms by the cylinder.
-/
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs

/-!
# Parametrisations of gluing cobordisms

A gluing cobordism is described by a map of the cylinder onto it.  Such a map stays one when it
is preceded by a diffeomorphism of the cylinder that fixes the bottom and the rims, respects the
identification on top, carries the vertical lines over the marked points to themselves with their
framings and carries the coupons to coupons.

## Main definitions

* `DefectTQFT.FRS.cylinderLift q`: a map of the cylinder as one of `ℝ × S`.
* `DefectTQFT.FRS.IsGluingParam P glue N q δ`: the map `q` describes `N`.

## Main results

* `DefectTQFT.FRS.coreFigure_comp`: ribbons over a point after a change of parameters.
* `DefectTQFT.FRS.IsGluingParam.comp`: the change of parametrisation.
-/

open CategoryTheory BordismB DGGPR RibbonGraphB Set Topology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u}

section Core

variable {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- **Ribbons over a point after a change of parameters.**  If near `(v, p)` the map `Φ` carries
the line over `p` to itself by the increasing function `f` and the framing of `p` to a positive
multiple modulo the line, the ribbons of `Ψ ∘ Φ` there are those of `Ψ` at `f v`. -/
theorem coreFigure_comp {Ψ : ℝ × F.carrier → X} {Φ : ℝ × F.carrier → ℝ × F.carrier}
    {p : MarkedPoint C F} {v d b : ℝ} {f : ℝ → ℝ}
    (hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) Φ (v, p.pt))
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (Φ (v, p.pt)))
    (hline : ∀ᶠ t in 𝓝 v, Φ (t, p.pt) = (f t, p.pt)) (hf : HasDerivAt f d v) (hd : 0 < d)
    (hb : 0 < b) (hvec : (mfderiv (𝓡 2) (𝓡 2) (fun y => (Φ (v, y)).2) p.pt p.vec :
      EuclideanSpace ℝ (Fin 2)) = b • (p.vec : EuclideanSpace ℝ (Fin 2))) :
    coreFigure (Ψ ∘ Φ) p v = coreFigure Ψ p (f v) := by
  have h0 : Φ (v, p.pt) = (f v, p.pt) := hline.self_of_nhds
  rw [h0] at hΨ
  have hline' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) (f v) :=
    hΨ.comp (f v) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  set D : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) (f v) 1 with hD
  set S : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (f v, y)) p.pt p.vec with hS
  set D' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => (Ψ ∘ Φ) (t, p.pt)) v 1 with hD'
  set S' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => (Ψ ∘ Φ) (v, y)) p.pt p.vec with hS'
  have htan : D' = d • D := by
    have e : (fun t => (Ψ ∘ Φ) (t, p.pt)) =ᶠ[𝓝 v] (fun t => Ψ (t, p.pt)) ∘ f :=
      hline.mono fun t ht => by simp [ht]
    rw [hD', e.mfderiv_eq, mfderiv_comp v hline' hf.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
    set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) (f v)
    show A (ContinuousLinearMap.toSpanSingleton ℝ d 1) = d • A 1
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨κ, hnor⟩ : ∃ κ : ℝ, S' = κ • D + b • S := by
    have hin : MDifferentiableAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun y => Φ (v, y)) p.pt :=
      hΦ.comp p.pt (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have h1 := congrArg
      (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M p.vec)
      (mfderiv_comp (g := Ψ) p.pt (show MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ
        (Φ (v, p.pt)) by rw [h0]; exact hΨ) hin)
    have e : (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (Φ (v, p.pt)) :
        ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (f v, p.pt) := by rw [h0]
    set w : ℝ × EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun y => Φ (v, y)) p.pt p.vec
    refine ⟨w.1, ?_⟩
    have h2 : w.2 = b • (p.vec : EuclideanSpace ℝ (Fin 2)) := by
      rw [← hvec]
      exact (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => M p.vec)
        ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) _).comp p.pt hin.hasMFDerivAt).mfderiv).symm
    refine h1.trans ((congrArg (fun M => M w) e).trans
      ((mfderiv_prod_eq_add_apply (p := (f v, p.pt)) (v := w) hΨ).trans ?_))
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [hD]
      set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) (f v)
      show A w.1 = w.1 • A 1
      rw [← map_smul, smul_eq_mul, mul_one]
    · rw [hS]
      set B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (f v, y)) p.pt
      show B w.2 = b • B p.vec
      exact (congrArg B h2).trans (B.map_smul b p.vec)
  have hpt : (Ψ ∘ Φ) (v, p.pt) = Ψ (f v, p.pt) := by rw [Function.comp_apply, h0]
  ext z
  constructor
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨α * d, mul_pos hα hd, β * b, mul_pos hβ hb, β * κ + c * d, figurePoint_ext hpt ?_ ?_ _⟩
    · show (α * outward p.positive) • D' = (α * d * outward p.positive) • D
      rw [htan, smul_smul]
      exact congrArg (· • D) (by ring)
    · show β • S' + c • D' = (β * b) • S + (β * κ + c * d) • D
      rw [htan, hnor, smul_add, smul_smul, smul_smul, smul_smul, add_smul]
      abel
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨α / d, div_pos hα hd, β / b, div_pos hβ hb, (c - β / b * κ) / d,
      figurePoint_ext hpt.symm ?_ ?_ _⟩
    · show (α * outward p.positive) • D = (α / d * outward p.positive) • D'
      rw [htan, smul_smul]
      exact congrArg (· • D) (by field_simp)
    · show β • S + c • D = (β / b) • S' + ((c - β / b * κ) / d) • D'
      rw [htan, hnor, smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hd.ne',
        div_mul_cancel₀ _ hb.ne', sub_smul]
      abel

/-- Ribbons over a point depend on the germ only. -/
theorem coreFigure_congr {Ψ Ψ' : ℝ × F.carrier → X} {p : MarkedPoint C F} {v : ℝ}
    (e : Ψ =ᶠ[𝓝 (v, p.pt)] Ψ') : coreFigure Ψ p v = coreFigure Ψ' p v := by
  have e1 : (fun t => Ψ (t, p.pt)) =ᶠ[𝓝 v] fun t => Ψ' (t, p.pt) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually e
  have e2 : (fun y => Ψ (v, y)) =ᶠ[𝓝 p.pt] fun y => Ψ' (v, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually e
  refine Set.ext fun z => exists_congr fun α => and_congr_right fun _ => exists_congr fun β =>
    and_congr_right fun _ => exists_congr fun c => ?_
  rw [e1.mfderiv_eq, e2.mfderiv_eq]
  exact iff_of_eq (congrArg (z = ·) (figurePoint_ext e.self_of_nhds rfl rfl p.colour))

end Core

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S T : DecoratedSurface C}

/-- A map of the cylinder read on `ℝ × S`. -/
def cylinderLift {X : Type} (q : Icc (0 : ℝ) 1 × S.surface.carrier → X) (z : ℝ × S.surface.carrier) :
    X :=
  q (projIcc (0 : ℝ) 1 zero_le_one z.1, z.2)

/-- The heights of the vertical ribbon over `p`. -/
def ArcPairs.heights (P : ArcPairs S) (p : S.surface.carrier) : Set ℝ :=
  {v ∈ Ioo (0 : ℝ) 1 | 3 / 4 < v → p ∉ P.centres}

/-- The map `q` describes `N` as the gluing cobordism with coupons of width `δ`. -/
structure IsGluingParam (P : ArcPairs S) (glue : S.surface.carrier → T.surface.carrier)
    (N : DecoratedCobordism S T) (q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier)
    (δ : ℝ) : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  eq_iff : ∀ a b, q a = q b ↔
    a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ P.Identified a.2 b.2)
  inEnd : ∀ s, q (⟨0, left_mem_Icc.2 zero_le_one⟩, s) = N.toBordismB.inEnd s
  outEnd : ∀ s ∉ P.openCaps,
    q (⟨1, right_mem_Icc.2 zero_le_one⟩, s) = N.toBordismB.outEnd (glue s)
  surj_glue : ∀ t, ∃ s ∉ P.openCaps, glue s = t
  smooth : ∀ a ∉ P.seam,
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q a ∧
      ((Manifold.Orientation.icc 0 1).prod S.surface.orientation).PreservesAt
        N.toBordismB.orientation q a
  figure_fst : N.graph.figure.1 =
    {z ∈ (verticalFigure S fun t x => q (projIcc (0 : ℝ) 1 zero_le_one t, x)).1 |
      ∀ a, z.1 = q a → a ∈ P.ribbonRange}
  width : δ ∈ Ioo (0 : ℝ) 1
  figure_snd : N.graph.figure.2 =
    {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧ IsSameCoupon (P.couponSquare q δ i) w.1}

variable {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T}

/-- A gluing cobordism has a parametrisation and weight zero. -/
theorem IsFoldedCobordism.exists_param (h : IsFoldedCobordism P glue N) :
    N.weight = 0 ∧ ∃ q δ, IsGluingParam P glue N q δ := by
  obtain ⟨h0, q, h1, h2, h3, h4, h5, h6, h7, h8, δ, h9, h10⟩ := h
  exact ⟨h0, q, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

namespace IsGluingParam

variable {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier} {δ : ℝ}

/-- Below the top no two points are identified. -/
theorem eq_of_lt_one (h : IsGluingParam P glue N q δ) {a b : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : (a.1 : ℝ) < 1) (hab : q a = q b) : a = b :=
  ((h.eq_iff a b).1 hab).resolve_right fun h' => ha.ne h'.1

/-- The lift is differentiable at the interior heights. -/
theorem mdifferentiableAt_lift (h : IsGluingParam P glue N q δ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (y : S.surface.carrier) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (cylinderLift q) (v, y) := by
  have hseam : ((projIcc (0 : ℝ) 1 zero_le_one v, y) : Icc (0 : ℝ) 1 × S.surface.carrier) ∉ P.seam :=
    fun h' => hv.2.ne (by
      have h1 : ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = 1 := h'.1
      rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)] at h1)
  exact ((h.smooth _ hseam).1.comp (v, y)
    (CGP.contMDiffAt_projIcc_prodMk hv y)).mdifferentiableAt (by simp)

/-- The ribbons, point by point. -/
theorem figure_fst_eq (h : IsGluingParam P glue N q δ) :
    N.graph.figure.1 = ⋃ p ∈ S.marks, ⋃ v ∈ P.heights p.pt, coreFigure (cylinderLift q) p v := by
  rw [h.figure_fst]
  refine Set.ext fun z => ?_
  simp only [verticalFigure_fst, mem_ribbonsOver_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
  have hval : ∀ v ∈ Ioo (0 : ℝ) 1,
      ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = v := fun v hv => by
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)]
  constructor
  · rintro ⟨⟨p, hp, v, hv, hz⟩, hr⟩
    refine ⟨p, hp, v, ⟨hv, fun h34 => ?_⟩, hz⟩
    have := hr (projIcc (0 : ℝ) 1 zero_le_one v, p.pt) (fst_of_mem_coreFigure hz)
    exact this (by rwa [hval v hv])
  · rintro ⟨p, hp, v, hv, hz⟩
    refine ⟨⟨p, hp, v, hv.1, hz⟩, fun a ha h34 => ?_⟩
    have e := h.eq_of_lt_one (a := (projIcc (0 : ℝ) 1 zero_le_one v, p.pt)) (b := a)
      (by rw [hval v hv.1]; exact hv.1.2) ((fst_of_mem_coreFigure hz).symm.trans ha)
    subst e
    exact hv.2 (by rwa [hval v hv.1] at h34)

/-- **A change of parametrisation.** -/
theorem comp (h : IsGluingParam P glue N q δ)
    (Ψ : (Icc (0 : ℝ) 1 × S.surface.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S.surface.carrier))
    (Φ : ℝ × S.surface.carrier → ℝ × S.surface.carrier)
    (hΦ : ∀ a, ((Ψ a).1 : ℝ) = (Φ (a.1, a.2)).1 ∧ (Ψ a).2 = (Φ (a.1, a.2)).2)
    (hΦd : ∀ z, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) Φ z)
    (hor : ((Manifold.Orientation.icc 0 1).prod S.surface.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod S.surface.orientation) Ψ)
    (hbot : ∀ a, (a.1 : ℝ) = 0 → Ψ a = a) (htop : ∀ a, ((Ψ a).1 : ℝ) = 1 ↔ (a.1 : ℝ) = 1)
    (hcaps : ∀ s ∉ P.openCaps, Ψ (⟨1, right_mem_Icc.2 zero_le_one⟩, s) =
      (⟨1, right_mem_Icc.2 zero_le_one⟩, s))
    (hident : ∀ s s', P.Identified (Ψ (⟨1, right_mem_Icc.2 zero_le_one⟩, s)).2
      (Ψ (⟨1, right_mem_Icc.2 zero_le_one⟩, s')).2 ↔ P.Identified s s')
    (hline : ∀ p ∈ S.marks, ∃ f : ℝ → ℝ, BijOn f (P.heights p.pt) (P.heights p.pt) ∧
      ∀ v ∈ P.heights p.pt, (∀ᶠ t in 𝓝 v, Φ (t, p.pt) = (f t, p.pt)) ∧
        (∃ d > (0 : ℝ), HasDerivAt f d v) ∧
        ∃ b > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) (fun y => (Φ (v, y)).2) p.pt p.vec :
          EuclideanSpace ℝ (Fin 2)) = b • (p.vec : EuclideanSpace ℝ (Fin 2)))
    {δ' : ℝ} (hδ' : δ' ∈ Ioo (0 : ℝ) 1)
    (hcoupon : ∀ i, IsSameCoupon (P.couponSquare q δ i) (P.couponSquare (q ∘ Ψ) δ' i)) :
    IsGluingParam P glue N (q ∘ Ψ) δ' := by
  have hone : ∀ {a : Icc (0 : ℝ) 1 × S.surface.carrier}, (a.1 : ℝ) = 1 →
      a = (⟨1, right_mem_Icc.2 zero_le_one⟩, a.2) := fun ha => Prod.ext (Subtype.ext ha) rfl
  have hseam : ∀ a, Ψ a ∈ P.seam → a ∈ P.seam := by
    rintro a ⟨ha1, ha2⟩
    have hrim : (Ψ a).2 ∉ P.openCaps := by
      intro hO
      obtain ⟨i, b, p, ⟨hp, hp0⟩, hpe⟩ : ∃ i b p, (p ∈ hemisphere b ∧ p.2.2 ≠ 0) ∧
          P.cap i b p = (Ψ a).2 := by
        simpa [ArcPairs.openCaps, and_assoc] using hO
      obtain ⟨j, c, p', ⟨hp', hp'0⟩, hpe'⟩ : ∃ j c p', (p' ∈ hemisphere c ∧ p'.2.2 = 0) ∧
          P.cap j c p' = (Ψ a).2 := by
        simpa [ArcPairs.rims, and_assoc] using ha2
      obtain ⟨-, -, rfl⟩ := P.cap_injective i j b c p p' hp hp' (hpe.trans hpe'.symm)
      exact hp0 hp'0
    have : a = Ψ a := Ψ.injective ((hone ha1).trans
      (((congrArg Ψ (hone ha1)).trans (hcaps _ hrim)).symm))
    rw [this]
    exact ⟨ha1, ha2⟩
  refine ⟨h.continuous.comp Ψ.continuous, h.surjective.comp Ψ.surjective, fun a b => ?_,
    fun s => ?_, fun s hs => ?_, h.surj_glue, fun a ha => ?_, ?_, hδ', ?_⟩
  · refine (h.eq_iff (Ψ a) (Ψ b)).trans (or_congr Ψ.injective.eq_iff ?_)
    rw [htop, htop]
    refine and_congr_right fun ha => and_congr_right fun hb => ?_
    conv_lhs => rw [hone ha, hone hb]
    exact hident _ _
  · rw [Function.comp_apply, hbot _ rfl, h.inEnd]
  · rw [Function.comp_apply, hcaps s hs, h.outEnd s hs]
  · have ha' : Ψ a ∉ P.seam := fun h' => ha (hseam a h')
    exact ⟨(h.smooth _ ha').1.comp a (Ψ.contMDiff a),
      (h.smooth _ ha').2.comp (hor a)
        ((h.smooth _ ha').1.mdifferentiableAt (by simp)) (Ψ.mdifferentiable (by simp) a)⟩
  · have hlift : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ y,
        cylinderLift (q ∘ Ψ) =ᶠ[𝓝 (v, y)] cylinderLift q ∘ Φ := by
      intro v hv y
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := ((v, y) : ℝ × _))
        (Icc_mem_nhds hv.1 hv.2)] with z hz
      have hz' : z.1 ∈ Icc (0 : ℝ) 1 := hz
      obtain ⟨e1, e2⟩ := hΦ (projIcc (0 : ℝ) 1 zero_le_one z.1, z.2)
      rw [show ((projIcc (0 : ℝ) 1 zero_le_one z.1 : Icc (0 : ℝ) 1) : ℝ) = z.1 by
        rw [projIcc_of_mem zero_le_one hz']] at e1 e2
      simp only [cylinderLift, Function.comp_apply]
      rw [← e1, ← e2, projIcc_val]
    refine Set.ext fun z => ?_
    rw [h.figure_fst_eq]
    simp only [verticalFigure_fst, mem_ribbonsOver_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    have hval : ∀ v ∈ Ioo (0 : ℝ) 1,
        ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = v := fun v hv => by
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)]
    have hcore : ∀ p ∈ S.marks, ∀ f : ℝ → ℝ, ∀ v ∈ P.heights p.pt,
        (∀ᶠ t in 𝓝 v, Φ (t, p.pt) = (f t, p.pt)) → f v ∈ Ioo (0 : ℝ) 1 →
        (∃ d > (0 : ℝ), HasDerivAt f d v) →
        (∃ b > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) (fun y => (Φ (v, y)).2) p.pt p.vec :
          EuclideanSpace ℝ (Fin 2)) = b • (p.vec : EuclideanSpace ℝ (Fin 2))) →
        coreFigure (cylinderLift (q ∘ Ψ)) p v = coreFigure (cylinderLift q) p (f v) := by
      intro p hp f v hv hl hfv ⟨d, hd, hfd⟩ ⟨b, hb, hbd⟩
      have e := hlift v hv.1 p.pt
      have hΨ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (cylinderLift q)
          (Φ (v, p.pt)) := by
        rw [hl.self_of_nhds]
        exact h.mdifferentiableAt_lift hfv p.pt
      rw [← coreFigure_comp (hΦd _) hΨ' hl hfd hd hb hbd]
      exact coreFigure_congr e
    constructor
    · rintro ⟨p, hp, v, hv, hz⟩
      obtain ⟨f, hbij, hf⟩ := hline p hp
      obtain ⟨u, hu, rfl⟩ := hbij.surjOn hv
      rw [← hcore p hp f u hu (hf u hu).1 hv.1 (hf u hu).2.1 (hf u hu).2.2] at hz
      refine ⟨⟨p, hp, u, hu.1, hz⟩, fun a ha h34 => ?_⟩
      have e := h.eq_of_lt_one (a := Ψ (projIcc (0 : ℝ) 1 zero_le_one u, p.pt)) (b := Ψ a)
        (lt_of_le_of_ne (Ψ _).1.2.2 fun h' => hu.1.2.ne (by
          have h1 := (htop _).1 h'
          rwa [hval u hu.1] at h1))
        ((fst_of_mem_coreFigure hz).symm.trans ha)
      obtain rfl := Ψ.injective e
      exact hu.2 (by rwa [hval u hu.1] at h34)
    · rintro ⟨⟨p, hp, v, hv, hz⟩, hr⟩
      have hv' : v ∈ P.heights p.pt := ⟨hv, fun h34 => by
        have := hr (projIcc (0 : ℝ) 1 zero_le_one v, p.pt) (fst_of_mem_coreFigure hz)
        exact this (by rwa [hval v hv])⟩
      obtain ⟨f, hbij, hf⟩ := hline p hp
      refine ⟨p, hp, f v, hbij.mapsTo hv', ?_⟩
      rwa [← hcore p hp f v hv' (hf v hv').1 (hbij.mapsTo hv').1 (hf v hv').2.1 (hf v hv').2.2]
  · rw [h.figure_snd]
    refine Set.ext fun w => exists_congr fun i => and_congr_right fun _ => ?_
    exact ⟨fun h' => (hcoupon i).symm.trans h', fun h' => (hcoupon i).trans h'⟩

end IsGluingParam

end DefectTQFT.FRS
