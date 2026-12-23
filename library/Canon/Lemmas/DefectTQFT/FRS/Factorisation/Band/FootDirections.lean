/-
Velocities, directions and colours at the feet of a cut interval.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Sides
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleArcs

/-!
# Directions at the feet of an interval

A curve of the boundary which starts forwards runs forwards, and a patch along which the collars
follow each other keeps it so.  A curve of the cut sheet along an arc is taken by the patch to one
along the ray of a foot, and the colour of the boundary is constant along it.

## Main results

* `DefectTQFT.FRS.exists_velocity_foot`: the velocity at a foot.
* `DefectTQFT.FRS.Piece.out_eq_of_forward`: the direction at a slot.
* `DefectTQFT.FRS.StripPieces.eq_point_or_ray`: the boundary between the feet.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f ε M N U U' ψ ψ'} {cY : BoundaryCollar Y.sheet.carrier}
  {c : BoundaryCollar X.carrier} {G : Set X.carrier} {b φ₁ : ℝ} {e : ℝ → ℝ}

/-- An affine change of time multiplies a velocity by its slope. -/
theorem mfderivWithin_comp_affine {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] {g : ℝ → Z} {m n : ℝ}
    (hmap : MapsTo (fun s => m * s + n) (Icc 0 1) (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) (m * s + n)) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (g ∘ fun s => m * s + n) (Icc 0 1) s 1 :
        EuclideanSpace ℝ (Fin 2)) =
      m • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) (m * s + n) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) :=
  Net.mfderivWithin_comp_apply_one (μ := g) (ψ := fun s => m * s + n) hg
    ((((hasDerivAt_id s).const_mul m).add_const n).congr_deriv (mul_one m)).hasDerivWithinAt
    (mem_of_superset self_mem_nhdsWithin hmap) (uniqueDiffOn_Icc zero_lt_one s hs)

/-- A curve of the boundary which starts forwards runs forwards. -/
theorem BoundaryCollar.isForward_iff_pos {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] [IsManifold (𝓡∂ 2) ∞ Z] [T2Space Z]
    (c : BoundaryCollar Z) (o : Manifold.Orientation (𝓡∂ 2) Z) {g : ℝ → Z}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) s 1 ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ (𝓡∂ 2).boundary Z)
    (h0 : ∃ t > (0 : ℝ), c.IsForward o (c.push (g 0)) (t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (c.push ∘ g) (Icc 0 1) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    c.IsForward o (c.push (g s)) (t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ g) (Icc 0 1) s
      (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) ↔ 0 < t := by
  obtain ⟨t₀, ht₀, hfor⟩ := h0
  obtain ⟨J, hJ, F, -, hF⟩ := c.exists_direction o hg hreg hb hs
  obtain ⟨hne, hiff⟩ := hF s (mem_of_mem_nhdsWithin hs hJ)
  suffices hpos : 0 < F s from (hiff t).trans (mul_pos_iff_of_pos_right hpos)
  refine hne.lt_or_gt.resolve_left fun hlt => ?_
  have hback := (hiff (-1)).2 (by linarith)
  rcases hs.1.eq_or_lt with rfl | hs0
  · have := (hiff t₀).1 hfor
    nlinarith
  have hmap : MapsTo (fun x => s * x + 0) (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2, hs.2]⟩
  have hd : ∀ h : ℝ → Z, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ h (Icc 0 1) → ∀ x ∈ Icc (0 : ℝ) 1, _ :=
    fun h hh x hx => mfderivWithin_comp_affine hmap hx
      ((hh _ (hmap hx)).mdifferentiableWithinAt (by simp))
  have hps := c.contMDiff_push.comp_contMDiffOn hg
  refine c.not_forward_ends o (γ := g ∘ fun x => s * x + 0)
    (hg.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffOn hmap)
    (fun x hx hz => smul_ne_zero hs0.ne' (hreg _ (hmap hx)) ((hd g hg x hx).symm.trans hz))
    (fun x hx => hb _ (hmap hx)) (t := t₀ / s) (t' := -1 / s)
    (mul_neg_of_pos_of_neg (div_pos ht₀ hs0) (div_neg_of_neg_of_pos (by norm_num) hs0)) ?_ ?_
  · show c.IsForward o (c.push (g (s * 0 + 0))) ((t₀ / s) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      ((c.push ∘ g) ∘ fun x => s * x + 0) (Icc 0 1) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    erw [hd _ hps 0 (left_mem_Icc.2 zero_le_one), mul_zero, add_zero, smul_smul,
      div_mul_cancel₀ _ hs0.ne']
    exact hfor
  · show c.IsForward o (c.push (g (s * 1 + 0))) ((-1 / s) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      ((c.push ∘ g) ∘ fun x => s * x + 0) (Icc 0 1) 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    erw [hd _ hps 1 (right_mem_Icc.2 zero_le_one), mul_one, add_zero, smul_smul,
      div_mul_cancel₀ _ hs0.ne']
    exact hback

/-- Two curves with proportional velocities at a common point keep them proportional when they
are pushed. -/
theorem BoundaryCollar.smul_velocity_push {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] [T2Space Z] (c : BoundaryCollar Z) {g γ : ℝ → Z}
    {I J : Set ℝ} {s x : ℝ}
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g I s)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ J x)
    (hI : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) I s) (hJ : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J x)
    (hpt : g s = γ x) {α β : ℝ}
    (h : α • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g I s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      β • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ J x (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) :
    α • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ g) I s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      β • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ) J x (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
  have hd : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) c.push y := fun y =>
    c.contMDiff_push.mdifferentiableAt (by simp)
  rw [((hd _).hasMFDerivAt.comp_hasMFDerivWithinAt _ hg.hasMFDerivWithinAt).mfderivWithin hI,
    ((hd _).hasMFDerivAt.comp_hasMFDerivWithinAt _ hγ.hasMFDerivWithinAt).mfderivWithin hJ, hpt]
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) c.push (γ x)
  show α • D (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g I s (1 : ℝ)) =
    β • D (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ J x (1 : ℝ))
  exact (map_smul D α _).symm.trans ((congrArg D h).trans (map_smul D β _))

omit [RightRigidCategory C] in
/-- Over a patch along which one collar follows another forward velocities go to forward ones. -/
theorem SheetPatch.isForward {Y' : WorldSheet k A} {c' : BoundaryCollar Y'.carrier}
    (P : SheetPatch Y' X) (hF : P.Follows c' c) {y : Y'.carrier} (hy : y ∈ P.toPart.source)
    {w : EuclideanSpace ℝ (Fin 2)} (h : c'.IsForward Y'.orientation y w) :
    c.IsForward X.orientation (P.toPart y) (P.deriv y w) := by
  intro v hv
  obtain ⟨v', hv'⟩ := (P.bijective_deriv hy).2 v
  subst hv'
  refine P.isPositivePair hy (h v' (lt_of_eq_of_lt ?_ hv))
  have h1 := ((c.contMDiff_depth.mdifferentiableAt (x := P.toPart y) (by simp)).hasMFDerivAt.comp y
    (P.hasMFDerivAt hy)).congr_of_eventuallyEq (eventually_of_mem
      (P.toPart.open_source.mem_nhds hy) fun x hx => (hF.depth_eq x hx).symm)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v') h1.mfderiv

omit [RightRigidCategory C] in
/-- Where a curve of the cut sheet runs along an arc to the foot at its end of the interval, the
patch takes its velocity there to that of the ray of the foot. -/
theorem exists_velocity_foot (hf : IsIntervalCollar X f ε M N) {r : ℝ → ℝ} (hr : IsLineRadius r)
    {a : ℝ} (hc : IsChordCollar f c r a φ₁) (P : SheetPatch Y.sheet X)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) (hφ : φ₁ ∈ Ioo 0 ε) {c₀ : ℝ}
    (hc0 : c₀ ∈ Ioo 0 ε) (hloφ : -Real.arcsin c₀ ≤ -φ₁) (hb : b ∈ Ioc 0 (φ₁ / 100))
    (he : IsEdgeHeight e)
    (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
      f z ∈ edgeArc f c b e))
    (S : StripPieces f c b φ₁ e G) {g : ℝ → Y.sheet.carrier}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) s)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) s 1 ≠ 0)
    {u right e₀ : Bool} {h : ℝ → ℝ} {hi : ℝ} (hhi : 0 ≤ hi)
    (hcont : ContinuousOn h (Icc (-Real.arcsin c₀) hi))
    (hinj : InjOn h (Icc (-Real.arcsin c₀) hi))
    (hmono : (e₀ = false → StrictAntiOn h (Icc (-Real.arcsin c₀) hi)) ∧
      (e₀ = true → StrictMonoOn h (Icc (-Real.arcsin c₀) hi)))
    (hspec : ∀ ψ ∈ Icc (-Real.arcsin c₀) hi, h ψ ∈ Icc (0 : ℝ) 1 ∧
      g (h ψ) = Y.poleArc u right ψ)
    (hmem : g (h (-seamAngle b)) ∈ P.toPart.source) :
    ∃ t > (0 : ℝ), -outward e₀ • P.deriv (g (h (-seamAngle b)))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) (h (-seamAngle b)) (1 : ℝ)) =
    t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((S.disc (some right)).rayCurve (S.angle _)
      (S.foot right u)) (Icc 0 (S.disc (some right)).radius)
      ((S.piece (some right)).a (S.foot right u)) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  set lo := -Real.arcsin c₀ with hlo
  set β := seamAngle b with hβdef
  have hβ : 0 < β := seamAngle_pos hb.1
  have hβφ : β < φ₁ := StripPieces.seamAngle_lt hb
  -- the curve there, by the time
  set lo₁ := -φ₁ with hlo₁
  have hle2 : lo₁ ≤ -β / 2 := by linarith
  have hsub : Icc lo₁ (-β / 2) ⊆ Icc lo (hi) :=
    Icc_subset_Icc hloφ (by linarith)
  have himg := image_Icc_eq_uIcc hle2 (hcont.mono hsub) (hinj.mono hsub)
  set inv := Function.invFunOn h (Icc lo₁ (-β / 2)) with hinv
  have hmem2 : -β ∈ Icc lo₁ (-β / 2) := ⟨(neg_lt_neg hβφ).le, by linarith⟩
  have hleft : inv (h (-β)) = -β := (hinj.mono hsub).leftInvOn_invFunOn hmem2
  set K₀ := min (h lo₁) (h (-β / 2)) with hK₀
  set K₁ := max (h lo₁) (h (-β / 2)) with hK₁
  have hKeq : uIcc (h lo₁) (h (-β / 2)) = Icc K₀ K₁ := rfl
  rw [hKeq] at himg
  have hK01 : K₀ < K₁ := min_lt_max.2 fun h' => by
    have := (hinj.mono hsub) (left_mem_Icc.2 hle2) (right_mem_Icc.2 hle2) h'
    linarith
  have hinv_spec : ∀ x ∈ Icc K₀ K₁, inv x ∈ Icc lo₁ (-β / 2) ∧ h (inv x) = x := fun x hx => by
    rw [← himg] at hx
    exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hKmem : h (-β) ∈ Icc K₀ K₁ := himg ▸ mem_image_of_mem h hmem2
  have hKI : Icc K₀ K₁ ⊆ Icc 0 1 := fun x hx => by
    obtain ⟨hix, hx'⟩ := hinv_spec x hx
    exact hx' ▸ (hspec _ (hsub hix)).1
  have hgx : ∀ x ∈ Icc K₀ K₁, |side u * inv x| < ε ∧
      P.toPart (g x) = f (endPolar right 1 (side u * inv x)) := fun x hx => by
    obtain ⟨hix, he'⟩ := hinv_spec x hx
    obtain ⟨hoff, hrest⟩ := Y.rest_endArc hc0 hf u right (ψ := inv x)
      ⟨hloφ.trans hix.1, hix.2.trans_lt (by linarith)⟩
    refine ⟨?_, ?_⟩
    · rw [StripPieces.abs_side_mul, abs_of_nonpos (hix.2.trans (by linarith))]
      linarith [hix.1, hφ.2]
    · rw [← (hspec _ (hsub hix)).2, he'] at hrest
      rw [← hrest, hP _ hoff]
  have hinv_mono : (e₀ = false → StrictAntiOn inv (Icc K₀ K₁)) ∧
      (e₀ = true → StrictMonoOn inv (Icc K₀ K₁)) := by
    refine ⟨fun hfalse x hx y hy hxy => ?_, fun htrue x hx y hy hxy => ?_⟩ <;>
      obtain ⟨hix, hx'⟩ := hinv_spec x hx <;> obtain ⟨hiy, hy'⟩ := hinv_spec y hy
    · by_contra hle
      rw [not_lt] at hle
      have hanti := (hmono.1 hfalse).antitoneOn (hsub hix) (hsub hiy) hle
      change h (inv y) ≤ h (inv x) at hanti
      linarith
    · by_contra hle
      rw [not_lt] at hle
      have hm' := (hmono.2 htrue).monotoneOn (hsub hiy) (hsub hix) hle
      change h (inv y) ≤ h (inv x) at hm'
      linarith
  have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.toPart ∘ g) (Icc 0 1) (h (-β)) :=
    ((P.hasMFDerivAt hmem).comp_hasMFDerivWithinAt _
      (hg _ (hKI hKmem)).hasMFDerivWithinAt).mdifferentiableWithinAt
  have hgv : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.toPart ∘ g) (Icc 0 1) (h (-β)) 1 :
      EuclideanSpace ℝ (Fin 2)) = P.deriv (g (h (-β)))
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (g) (Icc 0 1) (h (-β)) (1 : ℝ)) :=
    P.mfderivWithin_comp (hg _ (hKI hKmem))
      (uniqueDiffOn_Icc zero_lt_one _ (hKI hKmem)).uniqueMDiffWithinAt hmem
  obtain ⟨d, hd, hdp, hdn⟩ := hf.exists_velocity_endArc (g := P.toPart ∘ g) hK01 hKmem
    hKI hgd (fun h0 => hreg _ (hKI hKmem)
      ((P.bijective_deriv hmem).1 ((hgv.symm.trans h0).trans (map_zero _).symm))) hgx
  -- the ray
  obtain ⟨ψr, -, hψanti, -, hψa, hψspec⟩ := S.exists_footRay hc hf hr hφ hb he hG right u
  set W := S.disc (some right)
  set j := S.foot right u
  have hstar := S.star (some right)
  have haR : (S.piece (some right)).a j ∈ Icc 0 W.radius :=
    Ioo_subset_Icc_self ((S.piece (some right)).a_mem j)
  have hrd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (W.rayCurve (S.angle _) j)
      (Icc 0 W.radius) ((S.piece (some right)).a j) :=
    ((W.contMDiffOn_coord_symm_comp (Net.contDiffOn_polar (hstar.smooth j) _)
      (hstar.mapsTo_polar j)) _ haR).mdifferentiableWithinAt (n := ∞) (by simp)
  obtain ⟨d', hd', hdp', hdn'⟩ := hf.exists_velocity_endArc
    (g := W.rayCurve (S.angle _) j) (φ := fun ρ => side u * ψr ρ) W.radius_pos haR subset_rfl hrd
    ((hstar.arcChart j).regular _ haR) fun ρ hρ => ⟨by
      rw [StripPieces.abs_side_mul, abs_of_nonpos (hψspec ρ hρ).1.2]
      linarith [(hψspec ρ hρ).1.1, hφ.2], (hψspec ρ hρ).2⟩
  have hTn' : ∀ (V : EuclideanSpace ℝ (Fin 2)) (c' x : ℝ),
      V = c' • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun φ => f (endPolar right 1 φ)) x (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) → x = side u * -β →
      V = c' • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun φ => f (endPolar right 1 φ)) (side u * -β) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
    rintro V c' x h rfl
    exact h
  replace hd := hTn' _ _ _ hd (congrArg (side u * ·) hleft)
  replace hd' := hTn' _ _ _ hd' (congrArg (side u * ·) hψa)
  have hfin : ∀ (c₁ c₂ : ℝ) (V₁ V₂ Tn : EuclideanSpace ℝ (Fin 2)), V₁ = d • Tn → V₂ = d' • Tn →
      c₁ * d = c₂ * d' → c₁ • V₁ = c₂ • V₂ := by
    rintro c₁ c₂ _ _ Tn rfl rfl h
    rw [smul_smul, smul_smul, h]
  have hpos : 0 < -outward e₀ * d / d' := by
    cases u with
    | true =>
      have h1 : side true = 1 := rfl
      have hd'0 := hdn' fun x hx y hy hxy => by simpa [h1] using hψanti hx hy hxy
      cases hb' : e₀ with
      | false =>
        have hd0 := hdn fun x hx y hy hxy => by simpa [h1] using hinv_mono.1 hb' hx hy hxy
        exact div_pos_of_neg_of_neg (by simpa [outward] using hd0) hd'0
      | true =>
        have hd0 := hdp fun x hx y hy hxy => by simpa [h1] using hinv_mono.2 hb' hx hy hxy
        exact div_pos_of_neg_of_neg (by simpa [outward] using hd0) hd'0
    | false =>
      have h1 : side false = -1 := rfl
      have hd'0 := hdp' fun x hx y hy hxy => by simpa [h1] using hψanti hx hy hxy
      cases hb' : e₀ with
      | false =>
        have hd0 := hdp fun x hx y hy hxy => by simpa [h1] using hinv_mono.1 hb' hx hy hxy
        exact div_pos (by simpa [outward] using hd0) hd'0
      | true =>
        have hd0 := hdn fun x hx y hy hxy => by simpa [h1] using hinv_mono.2 hb' hx hy hxy
        exact div_pos (by simpa [outward] using hd0) hd'0
  have hd'ne : d' ≠ 0 := fun h0 => by rw [h0, div_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨-outward e₀ * d / d', hpos, ?_⟩
  exact hfin _ _ _ _ _ (hgv.symm.trans hd) hd' (div_mul_cancel₀ _ hd'ne).symm

omit [RightRigidCategory C] in
/-- A segment on the boundary starts forwards. -/
theorem Layout.isForward_zero {Y' : WorldSheet k A} {c' : BoundaryCollar Y'.carrier}
    (L : Layout c') (σ : L.Seg) (hb : L.curve σ 0 ∈ (𝓡∂ 2).boundary Y'.carrier) :
    ∃ t > (0 : ℝ), c'.IsForward Y'.orientation (c'.push (L.curve σ 0))
      (t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c'.push ∘ L.curve σ) (Icc 0 1) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨t, ht, hv⟩ := exists_velocity_slot L.piece L.star L.cuts σ false
  refine ⟨t⁻¹, inv_pos.2 ht, ?_⟩
  have hp : (L.piece (L.ray (σ, false)).1).pt (L.ray (σ, false)).2 = c'.push (L.curve σ 0) := by
    rw [(L.piece _).pt_eq, ← L.cuts.point σ false]
    rfl
  have hfw := (L.piece (L.ray (σ, false)).1).out_boundary (L.ray (σ, false)).2
    (L.cuts.point σ false ▸ hb)
  rw [L.directed] at hfw
  have hflip : ∀ V W : EuclideanSpace ℝ (Fin 2), -outward false • V = t • W →
      t⁻¹ • V = (if (!false) then (1 : ℝ) else -1) • W := fun V W h => by
    rw [show -outward false = 1 by simp [outward], one_smul] at h
    rw [h, inv_smul_smul₀ ht.ne', Bool.not_false, if_pos rfl, one_smul]
  have hv' : t⁻¹ • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c'.push ∘ L.curve σ) (Icc 0 1) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = (if (!false) then (1 : ℝ) else -1) •
        (L.piece (L.ray (σ, false)).1).vec (L.ray (σ, false)).2 := hflip _ _ hv
  rw [hv']
  revert hfw
  generalize (L.piece (L.ray (σ, false)).1).pt (L.ray (σ, false)).2 = y at hp ⊢
  subst hp
  exact id

omit [RightRigidCategory C] in
/-- An increasing affine restriction of a forward curve of the boundary is carried to a forward
curve by a patch along which the collars follow each other. -/
theorem SheetPatch.isForward_comp_affine {Y' : WorldSheet k A} {c' : BoundaryCollar Y'.carrier}
    (P : SheetPatch Y' X) (hF : P.Follows c' c) {g : ℝ → Y'.carrier}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) s 1 ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ (𝓡∂ 2).boundary Y'.carrier)
    (h0 : ∃ t > (0 : ℝ), c'.IsForward Y'.orientation (c'.push (g 0)) (t •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c'.push ∘ g) (Icc 0 1) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))))
    {m n : ℝ} (hm : 0 < m) (hmap : MapsTo (fun s => m * s + n) (Icc 0 1) (Icc 0 1))
    (hsrc : ∀ s ∈ Icc (0 : ℝ) 1, g (m * s + n) ∈ P.toPart.source) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    c.IsForward X.orientation (c.push (P.toPart (g (m * s + n))))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ fun s => P.toPart (g (m * s + n))) (Icc 0 1) s
        (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  have hY := (c'.isForward_iff_pos Y'.orientation hg hreg hb h0 (hmap hs) m).2 hm
  have hmT := hsrc s hs
  have hmP := (hF.push_mem_iff _).2 hmT
  have hX := P.isForward hF hmP hY
  rw [← hF.push_eq _ hmT] at hX
  refine (congrArg (fun w => c.IsForward X.orientation _ w) ?_).mpr hX
  have hmaps : MapsTo (g ∘ fun s => m * s + n) (Icc 0 1) P.toPart.source := hsrc
  rw [mfderivWithin_congr (f₁ := c.push ∘ fun s => P.toPart (g (m * s + n)))
    (f := (P.toPart ∘ (c'.push ∘ g)) ∘ fun s => m * s + n)
    (fun s hs => hF.push_eq _ (hmaps hs)) (hF.push_eq _ (hmaps hs))]
  have hpd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (c'.push ∘ g) (Icc 0 1) (m * s + n) :=
    ((c'.contMDiff_push.comp_contMDiffOn hg) _ (hmap hs)).mdifferentiableWithinAt (by simp)
  erw [mfderivWithin_comp_affine hmap hs
    ((P.hasMFDerivAt hmP).comp_hasMFDerivWithinAt (f := c'.push ∘ g) (m * s + n)
      hpd.hasMFDerivWithinAt).mdifferentiableWithinAt,
    P.mfderivWithin_comp hpd (uniqueDiffOn_Icc zero_lt_one _ (hmap hs)).uniqueMDiffWithinAt hmP]
  exact (map_smul _ _ _).symm

omit [RightRigidCategory C] in
/-- A piece sends out the slot at which a forward curve of the boundary starts and receives the
one at which it ends. -/
theorem Piece.out_eq_of_forward {U : Set X.carrier} {B : Set X.Bulk} {q : X.carrier}
    {W : Net.Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ} (F : Piece c G U B q W θ)
    (hstar : Net.IsStar G W θ) {g : ℝ → X.carrier}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) s 1 ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ (𝓡∂ 2).boundary X.carrier)
    (h0 : c.IsForward X.orientation (c.push (g 0))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ g) (Icc 0 1) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)))
    {e' : Bool} {j : Fin n} (hpt : g (level e') = W.rayCurve θ j (F.a j)) {t : ℝ} (ht : 0 < t)
    (hv : -outward e' • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) (level e') 1 :
      EuclideanSpace ℝ (Fin 2)) = t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (W.rayCurve θ j)
        (Icc 0 W.radius) (F.a j) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) :
    F.out j = !e' := by
  have hlev := Layout.level_mem e'
  have haR : F.a j ∈ Icc 0 W.radius := Ioo_subset_Icc_self (F.a_mem j)
  obtain ⟨t', ht', hvec⟩ := F.vec_eq j
  have hv' := c.smul_velocity_push (g := g) (γ := W.rayCurve θ j)
    ((hg _ hlev).mdifferentiableWithinAt (by simp))
    (((W.contMDiffOn_coord_symm_comp (Net.contDiffOn_polar (hstar.smooth j) _)
      (hstar.mapsTo_polar j)) _ haR).mdifferentiableWithinAt (n := ∞) (by simp))
    (uniqueDiffOn_Icc zero_lt_one _ hlev).uniqueMDiffWithinAt
    (uniqueDiffOn_Icc W.radius_pos _ haR).uniqueMDiffWithinAt hpt hv
  have hflip : ∀ (a : ℝ) (V V' Q : EuclideanSpace ℝ (Fin 2)), -outward e' • V = t • V' →
      V' = t' • Q → (a * (-outward e' / (t * t'))) • V = a • Q := fun a V V' Q h1 h2 => by
    rw [h2, smul_smul] at h1
    rw [mul_smul, div_eq_inv_mul, mul_smul, h1, inv_smul_smul₀ (mul_pos ht ht').ne']
  have hp : F.pt j = c.push (g (level e')) := by rw [F.pt_eq, hpt]
  have hfw := F.out_boundary j (hpt ▸ hb _ hlev)
  have hpos := (c.isForward_iff_pos X.orientation hg hreg hb
    ⟨1, one_pos, by rw [one_smul]; exact h0⟩ hlev
    ((if F.out j then (1 : ℝ) else -1) * (-outward e' / (t * t')))).1 (by
      refine (congrArg (fun w => c.IsForward X.orientation _ w)
        (hflip _ _ _ _ hv' hvec)).mpr ?_
      revert hfw
      generalize F.pt j = y at hp ⊢
      subst hp
      exact id)
  have hbool : ∀ o e₁ : Bool, 0 < (if o then (1 : ℝ) else -1) * -outward e₁ → o = !e₁ := by
    intro o e₁ h
    cases o <;> cases e₁ <;> simp [outward] at h ⊢ <;> linarith
  rw [← mul_div_assoc, div_pos_iff_of_pos_right (mul_pos ht ht')] at hpos
  exact hbool _ _ hpos

omit [RightRigidCategory C] in
/-- Along a curve of the boundary without insertions a patch carries the label at its start. -/
theorem SheetPatch.segmentLabel_eq_start {Y' : WorldSheet k A} (P : SheetPatch Y' X)
    {g : ℝ → Y'.carrier}
    (hg : ContinuousOn g (Icc 0 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ (𝓡∂ 2).boundary Y'.carrier \ range Y'.bdryPt)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsrc : g s ∈ P.toPart.source)
    {y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)} (hy : P.toPart (g s) = y.1) :
    X.segmentLabel y = Y'.segmentLabel ⟨g 0, hb 0 (left_mem_Icc.2 zero_le_one)⟩ := by
  set h : ℝ → ↥((𝓡∂ 2).boundary Y'.carrier \ range Y'.bdryPt) := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then ⟨g t, hb t ht⟩ else ⟨g 0, hb 0 (by simp)⟩ with hh
  have hI : ∀ t, ∀ ht : t ∈ Icc (0 : ℝ) 1, h t = ⟨g t, hb t ht⟩ := fun t ht => dif_pos ht
  have hconst : Y'.segmentLabel (h s) = Y'.segmentLabel (h 0) :=
    Y'.isLocallyConstant_segmentLabel.apply_eq_of_isPreconnected
      (isPreconnected_Icc.image h (Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
        hg.congr fun t ht => congrArg Subtype.val (hI t ht)))
      (mem_image_of_mem _ hs) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  rw [hI s hs, hI 0 (left_mem_Icc.2 zero_le_one)] at hconst
  exact (P.segment ⟨_, hb s hs⟩ y hsrc hy).trans hconst

omit [RightRigidCategory C] in
/-- Between the feet a point of the boundary at an end is the end or on one of its rays. -/
theorem StripPieces.eq_point_or_ray (hf : IsIntervalCollar X f ε M N) {r : ℝ → ℝ}
    (hr : IsLineRadius r) {a : ℝ} (hc : IsChordCollar f c r a φ₁) (hφ : φ₁ ∈ Ioo 0 ε)
    (hb : b ∈ Ioc 0 (φ₁ / 100)) (S : StripPieces f c b φ₁ e G) {right : Bool} {φ : ℝ}
    (hφβ : |φ| < seamAngle b) :
    (∃ right', f (endPolar right 1 φ) = S.point (some right')) ∨
      ∃ right' j, ∃ ρ ∈ Ioo 0 ((S.piece (some right')).a j),
        f (endPolar right 1 φ) = (S.disc (some right')).rayCurve (S.angle _) j ρ := by
  set β := seamAngle b with hβdef
  have hβφ : β < φ₁ := StripPieces.seamAngle_lt hb
  have hx := hf.endArc_mem_boundary right (φ := φ) ((hφβ.trans hβφ).trans hφ.2)
  have hint : ∀ {y}, y ∈ (𝓡∂ 2).interior X.carrier → y ≠ f (endPolar right 1 φ) := fun hy he' => by
    rw [← ModelWithCorners.compl_interior] at hx
    exact hx (he' ▸ hy)
  have hmem : c.push (f (endPolar right 1 φ)) ∈ (fun p => f (stripPoint b p)) ''
      ((fun u => (u, e u)) '' Icc 10 30 ∪ ({10, 30} : Set ℝ) ×ˢ Ioo 19 21) := by
    rw [hc.push_endArc hf hr hφ right (abs_le.1 (hφβ.le.trans hβφ.le))]
    have hb0 := hb.1
    have htan : |Real.tan φ| < b / 16 := by
      have hβ2 := Real.arctan_lt_pi_div_two (b / 16)
      rw [← Real.tan_arctan (b / 16), abs_lt, ← Real.tan_neg]
      obtain ⟨h1, h2⟩ := abs_lt.1 hφβ
      have hlo' : -(π / 2) < φ := by linarith [hφ.2, hf.width.2, Real.two_le_pi]
      exact ⟨Real.tan_lt_tan_of_lt_of_lt_pi_div_two (neg_lt_neg hβ2)
        (h2.trans hβ2) h1, Real.tan_lt_tan_of_lt_of_lt_pi_div_two hlo' hβ2 h2⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 htan
    refine ⟨(if right then 30 else 10, 20 - 16 * Real.tan φ / b), .inr ⟨?_, ?_, ?_⟩, ?_⟩
    · cases right <;> simp
    · have := (div_lt_one hb0).2 (show 16 * Real.tan φ < b by linarith)
      linarith
    · have := (lt_div_iff₀ hb0).2 (show -1 * b < 16 * Real.tan φ by linarith)
      linarith
    · refine congrArg f (Prod.ext ?_ ?_)
      · cases right <;> simp [stripPoint, side] <;> norm_num
      · show b * (20 - _) / 40 = _
        field_simp
        ring
  rcases S.covered _ hmem with
    ⟨_ | right', hi⟩ | ⟨_ | right', j, ρ, hρ, hi⟩ | ⟨right', s, hs, hi⟩
  · exact absurd hi.symm (hint (S.middle_interior (S.centre none ▸
      (S.disc none).openPart_subset_carrier (S.disc none).centrePt_mem_openPart)))
  · exact .inl ⟨right', hi⟩
  · exact absurd hi.symm (hint (S.middle_interior ((S.star none).rayCurve_mem
      ⟨hρ.1.le, hρ.2.le.trans ((S.piece none).a_mem j).2.le⟩).2))
  · exact .inr ⟨right', j, ρ, hρ, hi⟩
  · exact absurd hi (hint (S.seg_mem right' s hs).2)

end DefectTQFT.FRS

end
