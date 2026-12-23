/-
Product cylinders are units for the gluing of bordisms with p₁-structure.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.P1.CollarSlide

/-!
# Unit laws for bordisms with `p₁`-structure

A bordism `W` with `p₁`-structure is a gluing of the product cylinder over its source and itself,
and of itself and the product cylinder over its target.  The glued structure is `W`'s structure
slid along a collar (`Manifold.collarSlide`), so it is homotopic to `W`'s structure relative to the
boundary.

## Main results

* `BordismB.P1Cobordism.isGluing_cylinder_self`, `BordismB.P1Cobordism.isGluing_self_cylinder`: the
  unit laws.
* `BordismB.exists_homotopic_collarTwist`: the glued structure.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace IsCylinderReparam

variable {γ : ℝ → ℝ} (h : IsCylinderReparam γ)
include h

/-- The derivative of a cylinder reparametrisation at the lower end. -/
theorem deriv_zero : deriv γ 0 = 1 := by
  have he : γ =ᶠ[nhds 0] collarProfileInv := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16)] with u hu
    exact h.eq_left u (by simpa using (Metric.mem_ball.1 hu).le)
  rw [he.deriv_eq, (hasDerivAt_collarProfileInv (by norm_num)).deriv]
  norm_num

omit h in
/-- The derivative of the mirror image of a function. -/
theorem deriv_mirror (γ : ℝ → ℝ) (t : ℝ) :
    deriv (fun u => 1 - γ (1 - u)) t = deriv γ (1 - t) := by
  rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]

/-- The mirror image of a cylinder reparametrisation. -/
theorem mirror : IsCylinderReparam fun u => 1 - γ (1 - u) where
  contDiff := contDiff_const.sub (h.contDiff.comp (contDiff_const.sub contDiff_id))
  deriv_pos t := (h.deriv_pos _).trans_eq (deriv_mirror γ t).symm
  eq_left u hu := by
    rw [h.eq_right _ (by simpa using hu)]
    ring_nf
  eq_right u hu := by rw [h.eq_left _ hu]
  surjective s := by
    obtain ⟨t, ht⟩ := h.surjective (1 - s)
    exact ⟨1 - t, by simp [ht]⟩

/-- The derivative of a cylinder reparametrisation at the upper end. -/
theorem deriv_one_eq_one : deriv γ 1 = 1 := by
  simpa [deriv_mirror] using h.mirror.deriv_zero

end IsCylinderReparam

/-- The heights and factors of the slide that undoes a cylinder reparametrisation below height `1`
and a collar shift above. -/
theorem exists_slide {γ σ : ℝ → ℝ} (hγ : IsCylinderReparam γ) (hσ : IsCollarShift σ) :
    ∃ κ μ : ℝ → ℝ, Continuous κ ∧ Continuous μ ∧ (∀ t, 0 < μ t) ∧ κ 0 = 0 ∧ μ 0 = 1 ∧
      (∀ t, 4 ≤ t → κ t = t) ∧ (∀ t, 4 ≤ t → μ t = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, κ (γ t) = 0 ∧ μ (γ t) * deriv γ t = 1) ∧
      ∀ t, 0 ≤ t → κ (σ t) = t ∧ μ (σ t) * deriv σ t = 1 := by
  have hc : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ t, 0 < deriv f t) → Surjective f →
      Continuous (invFun f) := fun hf hd hs => by
    have h := (MonotoneInterpolation.contDiffOn_invFun hf hd).continuousOn
    rwa [hs.range_eq, continuousOn_univ] at h
  have hσc := hc hσ.contDiff hσ.deriv_pos hσ.surjective
  have hγc := hc hγ.contDiff hγ.deriv_pos hγ.surjective
  have hσ0 : deriv σ 0 = 1 := by
    have he : σ =ᶠ[nhds 0] fun t => t + 1 := by
      filter_upwards [Iio_mem_nhds (zero_lt_one (α := ℝ))] with t ht
      exact hσ.eq_add_one t (le_of_lt ht)
    rw [he.deriv_eq]
    simp
  have hσ4 : ∀ t, 4 ≤ t → invFun σ t = t ∧ deriv σ t = 1 := fun t ht => by
    have he : σ =ᶠ[nhds t] fun t => t := by
      filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < t by linarith)] with u hu
      exact hσ.eq_self u (le_of_lt hu)
    refine ⟨?_, by rw [he.deriv_eq]; simp⟩
    conv_lhs => rw [← hσ.eq_self t (by linarith)]
    exact hσ.invFun_apply t
  have h1 : invFun σ 1 = 0 := by rw [← hσ.apply_zero, hσ.invFun_apply]
  have h2 : invFun γ 1 = 1 := by
    conv_lhs => rw [← hγ.apply_one]
    exact hγ.invFun_apply 1
  have h3 : invFun γ 0 = 0 := by
    conv_lhs => rw [← hγ.apply_zero]
    exact hγ.invFun_apply 0
  have hσ' : Continuous (deriv σ) := hσ.contDiff.continuous_deriv (by simp)
  have hγ' : Continuous (deriv γ) := hγ.contDiff.continuous_deriv (by simp)
  let κ : ℝ → ℝ := fun t => if t ≤ 1 then 0 else invFun σ t
  let μ : ℝ → ℝ := fun t => if t ≤ 1 then (deriv γ (invFun γ t))⁻¹ else (deriv σ (invFun σ t))⁻¹
  have hlo : ∀ t, t ≤ 1 → κ t = 0 ∧ μ t = (deriv γ (invFun γ t))⁻¹ := fun t ht =>
    ⟨if_pos ht, if_pos ht⟩
  have hhi : ∀ t, 1 < t → κ t = invFun σ t ∧ μ t = (deriv σ (invFun σ t))⁻¹ := fun t ht =>
    ⟨if_neg (not_le.2 ht), if_neg (not_le.2 ht)⟩
  refine ⟨κ, μ, ?_, ?_, fun t => ?_, (hlo 0 zero_le_one).1, ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · refine continuous_const.if_le hσc continuous_id continuous_const fun t (ht : t = 1) => ?_
    rw [ht, h1]
  · refine ((hγ'.comp hγc).inv₀ fun t => (hγ.deriv_pos _).ne').if_le
      ((hσ'.comp hσc).inv₀ fun t => (hσ.deriv_pos _).ne') continuous_id continuous_const
      fun t (ht : t = 1) => ?_
    show (deriv γ (invFun γ t))⁻¹ = (deriv σ (invFun σ t))⁻¹
    rw [ht, h1, h2, hσ0, hγ.deriv_one_eq_one]
  · rcases le_or_gt t 1 with h | h
    · exact (hlo t h).2 ▸ inv_pos.2 (hγ.deriv_pos _)
    · exact (hhi t h).2 ▸ inv_pos.2 (hσ.deriv_pos _)
  · rw [(hlo 0 zero_le_one).2, h3, hγ.deriv_zero, inv_one]
  · exact (hhi t (by linarith)).1.trans (hσ4 t ht).1
  · rw [(hhi t (by linarith)).2, (hσ4 t ht).1, (hσ4 t ht).2, inv_one]
  · obtain ⟨ha, hb⟩ := hlo _ (hγ.le_one ht.2)
    rw [hb, hγ.invFun_apply]
    exact ⟨ha, inv_mul_cancel₀ (hγ.deriv_pos t).ne'⟩
  · rcases ht.eq_or_lt with rfl | h
    · rw [hσ.apply_zero, (hlo 1 le_rfl).2, h2, hγ.deriv_one_eq_one, hσ0]
      exact ⟨(hlo 1 le_rfl).1, by norm_num⟩
    · rw [(hhi _ (hσ.one_lt h)).1, (hhi _ (hσ.one_lt h)).2, hσ.invFun_apply]
      exact ⟨rfl, inv_mul_cancel₀ (hσ.deriv_pos t).ne'⟩

/-- The structure that a collar shift and a cylinder below height `1` glue to: slid along the
collar, a `p₁`-structure `θ` pulls back along the shift to itself, and along the cylinder to the
constant structure with the value of `θ` at the end. -/
theorem exists_homotopic_collarTwist {m : ℕ} {M N Y : ClosedOrientedManifold m} (W : BordismB M N)
    {c : EuclideanHalfSpace 1 × Y.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    (ho : (halfLine.prod Y.orientation).Preserves W.orientation c ∨
      (halfLine.prod Y.orientation).Reverses W.orientation c)
    (hb : ∀ p, c p ∈ (𝓡∂ (m + 1)).boundary W.carrier → halfLineCoord p.1 = 0) {k : ℕ}
    (θ : P1Lift W.orientation k) {γ σ : ℝ → ℝ} (hγ : IsCylinderReparam γ)
    (hσ : IsCollarShift σ) :
    ∃ φ : P1Lift W.orientation k, θ.Homotopic φ ∧
      (∀ (x : W.carrier) (u : (Fin k → ℝ) × TangentSpace (𝓡∂ (m + 1)) x),
        φ.toFun (collarTwist c σ x)
          (u.1, mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (collarTwist c σ) x u.2) = θ.toFun x u) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ (y : Y.carrier) (a : Fin k → ℝ) (r : ℝ) (w : TangentSpace (𝓡 m) y),
        φ.toFun (c (halfLineMk (γ t), y)) (a, mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c
            (halfLineMk (γ t), y) (EuclideanSpace.single (0 : Fin 1) (deriv γ t * r), w)) =
          θ.toFun (c (halfLineMk 0, y)) (a, mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c
            (halfLineMk 0, y) (EuclideanSpace.single (0 : Fin 1) r, w)) := by
  obtain ⟨κ, μ, hκ, hμ, hμ_pos, hκ₀, hμ₀, hκR, hμR, hγκ, hσκ⟩ := exists_slide hγ hσ
  obtain ⟨φ, hφ, h⟩ := P1Lift.exists_homotopic_collarSlide hc hinj ho hb θ hκ hμ
    (fun t _ => hμ_pos t) hκ₀ hμ₀ hκR hμR
  let Θ : (Fin k → ℝ) → TangentBundle (𝓡∂ (m + 1)) W.carrier → Fin 3 → ℂ := fun a v =>
    θ.toFun v.proj (a, v.2)
  refine ⟨φ, hφ, fun x u => ?_, fun t ht y a r w => ?_⟩
  · refine (h u.1 (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (collarTwist c σ) ⟨x, u.2⟩)).trans
      (congrArg (Θ u.1) (a₂ := ⟨x, u.2⟩) ?_)
    by_cases hx : x ∈ range c
    · obtain ⟨v, hv⟩ := exists_tangentMap_eq hc (by simp)
        (v := (⟨x, u.2⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier)) hx
      have ht := halfLineCoord_nonneg v.proj.1
      rw [← hv, tangentMap_collarTwist hc hinj hσ.contDiff (fun _ => hσ.nonneg) hσ.eq_self,
        collarSlide_cylinderSlide hc hinj _ _ (hσ.nonneg ht), (hσκ _ ht).1, (hσκ _ ht).2,
        cylinderSlide_self]
    · have hcl := isClosed_image_halfLineCoord_le (c := c) hc.contMDiff.continuous 3
      have he : collarTwist c σ =ᶠ[nhds x] id := by
        filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩] with w hw
        exact collarTwist_of_notMem_image hinj hσ.eq_self hw
      have ht : tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (collarTwist c σ) ⟨x, u.2⟩ = ⟨x, u.2⟩ :=
        Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq (by
          show mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (collarTwist c σ) x u.2 = u.2
          rw [he.mfderiv_eq, mfderiv_id]
          rfl))
      rw [ht, collarSlide_of_notMem _ _ hx]
  · let v : TangentBundle ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × Y.carrier) :=
      ⟨(halfLineMk 0, y), (EuclideanSpace.single (0 : Fin 1) r, w)⟩
    have hv : cylinderSlide (γ t) (deriv γ t) v = ⟨(halfLineMk (γ t), y),
        (EuclideanSpace.single (0 : Fin 1) (deriv γ t * r), w)⟩ :=
      congrArg (Bundle.TotalSpace.mk _) (Prod.ext (PiLp.ext fun i => by simp [v]) rfl)
    have h0 : cylinderSlide 0 1 v = v := by
      have h : halfLineCoord v.proj.1 = 0 := halfLineCoord_mk_of_nonneg le_rfl
      exact h ▸ cylinderSlide_self v
    have hs := collarSlide_cylinderSlide hc hinj κ μ (hγ.nonneg ht.1) (deriv γ t) v
    rw [(hγκ _ ht).1, (hγκ _ ht).2, h0, hv] at hs
    exact (h a _).trans (congrArg (Θ a) hs)

section Boundary

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- **Right unit law, with the maps.**  The bordism `W` is squeezed along its out-collar by a collar
shift, and the cylinder goes into the rest by a cylinder reparametrisation. -/
theorem isGluing_cylinder_right (C : BordismB N N)
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier))
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar N.carrier p) {σ β : ℝ → ℝ}
    (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β) :
    IsGluing W C W (collarTwist W.outCollar σ) (cylinderToOutCollar W C e β) := by
  have hseam : ∀ w : C.carrier, w ∉ C.inCollar '' {p | p.1.1 0 = 0} → 0 < ((e w).1 : ℝ) :=
    fun w hw => (e w).1.2.1.lt_of_ne fun h =>
      hw ((mem_inCollar_image_iff_of_cylinder C e hin w).2 h.symm)
  exact IsGluing.mk
    (continuous_collarTwist_outCollar W hσ) (continuous_cylinderToOutCollar W C e hβ)
    (injective_collarTwist_outCollar W hσ) (injective_cylinderToOutCollar W C e hβ)
    (range_union_cylinder_right W C e hσ hβ)
    (collarTwist_eq_cylinderToOutCollar_iff W C e hσ hβ hin)
    (fun _ => isLocalDiffeomorphAt_collarTwist_outCollar W hσ)
    (fun _ => preservesAt_collarTwist_outCollar W hσ)
    (fun w hw => isLocalDiffeomorphAt_cylinderToOutCollar W C e hβ (hseam w hw))
    (fun w hw => preservesAt_cylinderToOutCollar W C e hβ hout (hseam w hw))
    (isLocalDiffeomorphAt_bicollar_cylinder_right W C e hσ hβ hin)
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) σ⟩
    ⟨1 / 14, by norm_num, fun p hp => cylinderToOutCollar_outCollar W C e hβ hout p (le_of_lt hp)⟩

/-- The boundary points in the collar of the incoming end are at height `0`. -/
theorem halfLineCoord_eq_zero_of_inCollar (p : EuclideanHalfSpace 1 × M.carrier)
    (hp : W.inCollar p ∈ (𝓡∂ (m + 1)).boundary W.carrier) : halfLineCoord p.1 = 0 := by
  rw [W.boundary_eq] at hp
  obtain ⟨q, hq, h⟩ | ⟨q, -, h⟩ := hp
  · rwa [← W.injective_inCollar h]
  · exact absurd ⟨q, h⟩ (disjoint_left.1 W.disjoint_range ⟨p, rfl⟩)

/-- The boundary points in the collar of the outgoing end are at height `0`. -/
theorem halfLineCoord_eq_zero_of_outCollar (p : EuclideanHalfSpace 1 × N.carrier)
    (hp : W.outCollar p ∈ (𝓡∂ (m + 1)).boundary W.carrier) : halfLineCoord p.1 = 0 := by
  rw [W.boundary_eq] at hp
  obtain ⟨q, -, h⟩ | ⟨q, hq, h⟩ := hp
  · exact absurd ⟨p, rfl⟩ (disjoint_left.1 W.disjoint_range ⟨q, h⟩)
  · rwa [← W.injective_outCollar h]

end Boundary

namespace P1Cobordism

variable {M N : P1Surface}

/-- The tangent vectors of a cylinder that is mapped to a collar. -/
theorem tangentMap_cylinder_collar (M : ClosedOrientedManifold 2) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] {c : EuclideanHalfSpace 1 × M.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) (v : TangentBundle (𝓡∂ 3) (BordismB.cylinder M).carrier) :
    tangentMap (𝓡∂ 3) (𝓡∂ 3) (fun w => c (halfLineMk (f (P1Cylinder.height M w)),
        P1Cylinder.proj M w)) v =
      tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c ⟨(halfLineMk (f (P1Cylinder.height M v.proj)),
        P1Cylinder.proj M v.proj), (EuclideanSpace.single (0 : Fin 1)
          (deriv f (P1Cylinder.height M v.proj) *
            mvfderiv (𝓡∂ 3) (P1Cylinder.height M) v.proj v.2),
          mfderiv (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj M) v.proj v.2)⟩ := by
  have hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ fun w => f (P1Cylinder.height M w) :=
    hf.contMDiff.comp (P1Cylinder.contMDiff_height M)
  have hτ₀ : ∀ w, 0 ≤ f (P1Cylinder.height M w) := fun w => hf₀ _ (cylinderDiffeomorph M w).1.2
  have hπ := P1Cylinder.contMDiff_proj M
  have hd : mvfderiv (𝓡∂ 3) (fun w => f (P1Cylinder.height M w)) v.proj v.2 =
      deriv f (P1Cylinder.height M v.proj) *
        mvfderiv (𝓡∂ 3) (P1Cylinder.height M) v.proj v.2 := by
    have hd := (hf.differentiable (by simp) (P1Cylinder.height M v.proj)).hasDerivAt
    have h := (hd.hasFDerivAt.hasMFDerivAt.comp v.proj
      ((P1Cylinder.contMDiff_height M).mdifferentiable (by simp) v.proj).hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun h v.2).trans
      (mul_comm (mvfderiv (𝓡∂ 3) (P1Cylinder.height M) v.proj v.2) _)
  refine (tangentMap_comp_at v (hc.mdifferentiable (by simp) _)
    (((contMDiff_halfLineMk_comp hτ hτ₀).prodMk hπ).mdifferentiable (by simp) _)).trans ?_
  rw [tangentMap_halfLineMk hτ hτ₀ hπ, hd]

/-- The left unit law, with the maps: the cylinder goes into the in-collar of `W` by a cylinder
reparametrisation, and `W` is squeezed along it by a collar shift. -/
theorem isGluing_cylinder_self (W : P1Cobordism M N) {β σ : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (hσ : IsCollarShift σ) :
    (cylinder M).IsGluing W W (fun w => W.bordism.inCollar
      (halfLineMk (β (P1Cylinder.height M.manifold w)), P1Cylinder.proj M.manifold w))
      (collarTwist W.bordism.inCollar σ) := by
  have hσi : ContDiff ℝ ∞ (invFun σ) := by
    have h := MonotoneInterpolation.contDiffOn_invFun hσ.contDiff hσ.deriv_pos
    rwa [hσ.surjective.range_eq, contDiffOn_univ] at h
  let Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    ⟨⟨σ, invFun σ, hσ.invFun_apply, hσ.apply_invFun⟩, hσ.contDiff.contMDiff, hσi.contMDiff⟩
  have hG := isGluing_cylinder_left W.bordism (BordismB.cylinder M.manifold)
    (cylinderDiffeomorph M.manifold) (cylinderDiffeomorph_inCollar M.manifold)
    (cylinderDiffeomorph_outCollar M.manifold) hβ Φ hσ.strictMono hσ.eq_add_one hσ.eq_self
  obtain ⟨φ, hφ, h₂, h₁⟩ := exists_homotopic_collarTwist W.bordism
    W.bordism.isLocalDiffeomorph_inCollar W.bordism.injective_inCollar
    (Or.inl W.bordism.preserves_inCollar) W.bordism.halfLineCoord_eq_zero_of_inCollar
    W.p1Structure hβ hσ
  refine ⟨hG, φ, hφ, fun w u => ?_, h₂⟩
  let y := P1Cylinder.proj M.manifold w
  have hw : P1Cylinder.height M.manifold w ∈ Icc (0 : ℝ) 1 :=
    (cylinderDiffeomorph M.manifold w).1.2
  have hv := tangentMap_cylinder_collar M.manifold W.bordism.isLocalDiffeomorph_inCollar
    hβ.contDiff (fun t ht => hβ.nonneg ht.1) ⟨w, u.2⟩
  refine (congrArg (fun v : TangentBundle (𝓡∂ 3) W.bordism.carrier =>
    φ.toFun v.proj (u.1, v.2)) hv).trans ((h₁ _ hw y u.1 _ _).trans ?_)
  refine Eq.trans ?_ (W.restrict_inCollar y (P1Cylinder.splitMap M.manifold w u))
  refine congrArg _ (Prod.ext (Subsingleton.elim _ _) ?_)
  rw [stableEndMap, one_mul]
  rfl

/-- The left unit law, on representatives. -/
theorem exists_isGluing_cylinder_self (W : P1Cobordism M N) :
    ∃ (j₁ : (cylinder M).bordism.carrier → W.bordism.carrier)
      (j₂ : W.bordism.carrier → W.bordism.carrier), (cylinder M).IsGluing W W j₁ j₂ := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  exact ⟨_, _, W.isGluing_cylinder_self hβ hσ⟩

/-- The right unit law, with the maps: `W` is squeezed along its out-collar by a collar shift, and
the cylinder goes into the rest by a cylinder reparametrisation. -/
theorem isGluing_self_cylinder (W : P1Cobordism M N) {β σ : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (hσ : IsCollarShift σ) :
    W.IsGluing (cylinder N) W (collarTwist W.bordism.outCollar σ) fun w => W.bordism.outCollar
      (halfLineMk (1 - β (P1Cylinder.height N.manifold w)), P1Cylinder.proj N.manifold w) := by
  have hG := isGluing_cylinder_right W.bordism (BordismB.cylinder N.manifold)
    (cylinderDiffeomorph N.manifold) (cylinderDiffeomorph_inCollar N.manifold)
    (cylinderDiffeomorph_outCollar N.manifold) hσ hβ
  obtain ⟨φ, hφ, h₂, h₁⟩ := exists_homotopic_collarTwist W.bordism
    W.bordism.isLocalDiffeomorph_outCollar W.bordism.injective_outCollar
    (Or.inr W.bordism.reverses_outCollar) W.bordism.halfLineCoord_eq_zero_of_outCollar
    W.p1Structure hβ.mirror hσ
  refine ⟨hG, φ, hφ, h₂, fun w u => ?_⟩
  let y := P1Cylinder.proj N.manifold w
  let t : ℝ := P1Cylinder.height N.manifold w
  let d : ℝ := mvfderiv (𝓡∂ 3) (P1Cylinder.height N.manifold) w u.2
  have ht : t ∈ Icc (0 : ℝ) 1 := (cylinderDiffeomorph N.manifold w).1.2
  have hv := tangentMap_cylinder_collar N.manifold W.bordism.isLocalDiffeomorph_outCollar
    (contDiff_const.sub hβ.contDiff) (fun t ht => sub_nonneg.2 (hβ.le_one ht.2)) ⟨w, u.2⟩
  refine (congrArg (fun v : TangentBundle (𝓡∂ 3) W.bordism.carrier =>
    φ.toFun v.proj (u.1, v.2)) hv).trans (Eq.trans ?_ ((h₁ (1 - t) ⟨by linarith [ht.2],
      by linarith [ht.1]⟩ y u.1 (-1 * d) (mfderiv (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj N.manifold) w
        u.2)).trans ?_))
  · refine congrArg (fun q : ℝ × ℝ => φ.toFun (W.bordism.outCollar (halfLineMk q.1, y))
      (u.1, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.bordism.outCollar (halfLineMk q.1, y)
        (EuclideanSpace.single (0 : Fin 1) q.2,
          mfderiv (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj N.manifold) w u.2)))
      (a₁ := (1 - β t, deriv (fun t => 1 - β t) t * d))
      (a₂ := (1 - β (1 - (1 - t)), deriv (fun t => 1 - β (1 - t)) (1 - t) * (-1 * d))) ?_
    simp [IsCylinderReparam.deriv_mirror]
  · refine Eq.trans ?_ (W.restrict_outCollar y (P1Cylinder.splitMap N.manifold w u))
    exact congrArg _ (Prod.ext (Subsingleton.elim _ _) rfl)

/-- The right unit law, on representatives. -/
theorem exists_isGluing_self_cylinder (W : P1Cobordism M N) :
    ∃ (j₁ : W.bordism.carrier → W.bordism.carrier)
      (j₂ : (cylinder N).bordism.carrier → W.bordism.carrier), W.IsGluing (cylinder N) W j₁ j₂ := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  exact ⟨_, _, W.isGluing_self_cylinder hβ hσ⟩

end P1Cobordism

end BordismB
