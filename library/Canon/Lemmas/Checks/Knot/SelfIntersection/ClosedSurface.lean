/-
The Euler number of a spanning surface as the self-intersection number of a closed surface.
-/
import Canon.Lemmas.Checks.Knot.SelfIntersection.Secants

/-!
# Self-intersection numbers of closed surfaces in the 4-ball

A pushed-in spanning surface of a link and a Seifert surface of the link in the sphere make up a
closed surface in the 4-ball.  Its algebraic self-intersection number, the sum of the signs of its
intersections with a push-off in general position, is the Euler number of the spanning surface.

## Main results

* `Checks.SelfIntersection.isEulerNumber_iff_selfIntersectionNumber`
-/

open Filter Knot Set
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

noncomputable section

namespace Checks.SelfIntersection

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F S : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The sign of the intersection of a surface with its push-off at a fixed point of the push is the
local index of the field. -/
theorem isLocalIndex_add_smul_iff {A : Set (EuclideanSpace ℝ (Fin 4))}
    {w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hw : ContDiff ℝ ∞ w) {ε : ℝ}
    (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 4)} {k : ℤ} :
    Link.IsEulerNumber.IsLocalIndex A (fun q => q + ε • w q) p k ↔
      Link.IsEulerNumber.IsLocalIndex A w p k := by
  refine exists_congr fun φ => and_congr_right fun hφ => and_congr_right fun hφ0 =>
    and_congr_right fun _ => ?_
  have hφd := (hφ.differentiableAt one_ne_zero).hasFDerivAt
  have hwφ : HasFDerivAt (w ∘ φ) (fderiv ℝ (w ∘ φ) 0) 0 :=
    ((hw.differentiable (by simp) _).comp 0 hφd.differentiableAt).hasFDerivAt
  have hsum : fderiv ℝ ((fun q => q + ε • w q) ∘ φ) 0 = fderiv ℝ φ 0 + ε • fderiv ℝ (w ∘ φ) 0 :=
    (hφd.add (hwφ.const_smul ε)).fderiv
  have hdet : ∀ a b c d : EuclideanSpace ℝ (Fin 4),
      (Matrix.of ![a.ofLp, b.ofLp, (a + ε • c).ofLp, (b + ε • d).ofLp]).det =
        ε ^ 2 * (Matrix.of ![a.ofLp, b.ofLp, c.ofLp, d.ofLp]).det := fun a b c d => by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have h2 := pow_pos hε 2
  have hneg : ∀ D : ℝ, ε ^ 2 * D < 0 ↔ D < 0 := fun D => by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left h2, neg_pos]
  simp only [hsum, add_apply, smul_apply, hdet, mul_pos_iff_of_pos_left h2, hneg]

/-- Another closed set does not change the local indices off it. -/
theorem isLocalIndex_of_union {A B : Set (EuclideanSpace ℝ (Fin 4))} (hB : IsClosed B)
    {w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p : EuclideanSpace ℝ (Fin 4)} {k : ℤ}
    (hp : p ∉ B) (h : Link.IsEulerNumber.IsLocalIndex (A ∪ B) w p k) :
    Link.IsEulerNumber.IsLocalIndex A w p k := by
  obtain ⟨φ, hφ, hφ0, hφA, hD⟩ := h
  refine ⟨φ, hφ, hφ0, ?_, hD⟩
  filter_upwards [hφA, hφ.continuousAt.eventually_mem (hB.isOpen_compl.mem_nhds (hφ0 ▸ hp))]
    with q h1 h2
  exact h1.resolve_right h2

/-- At the corner the form vanishes on all sums of tangent vectors of the closed surface. -/
theorem cornerForm_eq_zero_of_mem_span (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hlt : ∀ y ∈ F, f y < 1)
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν) {j : Fin n} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tangentConeAt ℝ F (L j t))
    (hvT : ∀ c : ℝ, v ≠ c • deriv (L j) t) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Submodule.span ℝ (tangentConeAt ℝ
      (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S) (pushPoint f (L j t)))) :
    cornerForm f (L j t) v (ν (L j t)) y = 0 := by
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  have hxS := (isSpanningSurface_of_isOrientedSurface hS).apply_mem j t
  have hle : Submodule.span ℝ (tangentConeAt ℝ
      (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S) (pushPoint f (L j t))) ≤
        LinearMap.ker (cornerForm f (L j t) v (ν (L j t))).toLinearMap := by
    refine Submodule.span_le.2 fun z hz => ?_
    rcases tangentConeAt_union_subset hz with h | h
    · obtain ⟨u, hu, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff hf hlt (hF.apply_mem j t)).1 h
      exact cornerForm_fderiv_pushPoint hF hf hf0 (hS.unit_normal_link j t).2 hv hvT hu
    · rw [pushPoint, hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩)] at h
      obtain ⟨u, hu, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff (f := fun _ => 0) h0
        (fun _ _ => one_pos) hxS).1 h
      show cornerForm f (L j t) v (ν (L j t)) _ = 0
      rw [fderiv_pushPoint h0, sub_zero, one_smul, fderiv_fun_const, Pi.zero_apply, zero_apply,
        zero_smul, sub_zero, cornerForm_fderiv_stereoInv,
        (mem_tangentConeAt_iff_inner_normal hS hxS u).1 hu, mul_zero, mul_zero]
  exact hle hy

/-- **A field along the closed surface.**  A section of the normal bundle of the pushed surface that
extends the framing of the link is continued along the surface in the sphere as a field that is
nowhere tangent to it. -/
theorem exists_field_of_section (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hf01 : ∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1)
    (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν)
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hs : ContDiff ℝ ∞ s)
    (hperp : ∀ p ∈ pushPoint f '' F, ∀ w ∈ tangentConeAt ℝ (pushPoint f '' F) p, ⟪s p, w⟫_ℝ = 0)
    (hν : ∀ i t, s (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)) -
        fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L i t) (ν (L i t)) ∈
      Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F)
        (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)))) :
    ∃ w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ w ∧
      (∀ p ∈ pushPoint f '' F, w p = s p) ∧
      ∀ p ∈ pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S,
        w p ∈ Submodule.span ℝ (tangentConeAt ℝ
          (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S) p) → p ∈ pushPoint f '' F ∧ s p = 0 := by
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  have hSs := isSpanningSurface_of_isOrientedSurface hS
  have hF' : IsClosed (pushPoint f '' F) :=
    (hF.1.image (contDiff_pushPoint hf).continuous).isClosed
  have hS' : IsClosed (pushPoint (fun _ => 0) '' S) :=
    (hSs.1.image (contDiff_pushPoint h0).continuous).isClosed
  have hpush0 : ∀ x, pushPoint (fun _ => 0) x = (stereoInv x : EuclideanSpace ℝ (Fin 4)) :=
    fun x => by rw [pushPoint, sub_zero, one_smul]
  have hpush : ∀ j t, pushPoint f (L j t) = (stereoInv (L j t) : EuclideanSpace ℝ (Fin 4)) :=
    fun j t => by rw [pushPoint, hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩), sub_zero, one_smul]
  have hinter : ∀ p ∈ pushPoint f '' F, p ∈ pushPoint (fun _ => 0) '' S →
      ∃ j t, p = pushPoint f (L j t) := by
    rintro p hp ⟨x, -, rfl⟩
    exact exists_eq_link_of_norm_eq_one hf01 hlt hp (by rw [norm_pushPoint one_pos, sub_zero])
  -- the normal field of the surface in the sphere
  obtain ⟨M, hM, hMlift⟩ := exists_lift_section hSs.1 h0 (fun _ _ => one_pos) isOpen_univ
    (subset_univ S) (U := fun x => stereoLam x ^ 2 • ν x)
    ((contDiff_stereoLam.pow 2).smul hS.2.1).contDiffOn (b := fun _ => 0) contDiffOn_const
  have hMS : ∀ x ∈ S, M (stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x (ν x) := fun x hx => by
    have h := (hMlift x hx).2.2
    rwa [hpush0, zero_smul, zero_smul, zero_add, add_zero, sub_zero, one_mul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (stereoLam_pos x).ne'), one_smul] at h
  obtain ⟨v, hv, hin⟩ := hF.exists_inwardField
  have hvT : ∀ j t, v j t ∈ tangentConeAt ℝ F (L j t) := fun j t =>
    tangentConeAt_mono_field (hin j t).1
  have hfv : ∀ j t, 0 < fderiv ℝ f (L j t) (v j t) := fun j t => hfd j t _ (hin j t).1 (hin j t).2
  have hcs : ∀ j t, _ := fun j t => cornerForm_framingSection hF hf hf0 hlt
    (hS.unit_normal_link j t) (hν j t) (hvT j t) (hin j t).2
  -- where the section and the normal field are not opposite
  set O : Set (EuclideanSpace ℝ (Fin 4)) := {y | ⟪s y, y⟫_ℝ ≠ 0} ∪ {y | 0 < ⟪s y, M y⟫_ℝ} with hO
  have hOo : IsOpen O := (isOpen_ne_fun (hs.continuous.inner continuous_id) continuous_const).union
    (isOpen_lt continuous_const (hs.continuous.inner hM.continuous))
  have hLO : ∀ j t, pushPoint f (L j t) ∈ O := by
    intro j t
    by_contra h
    rw [hO, mem_union, not_or] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := hcs j t
    rw [cornerForm_apply] at h3
    rw [mem_ofPred, not_not] at h1
    rw [mem_ofPred, not_lt] at h2
    rw [hpush, hMS _ (hSs.apply_mem j t), real_inner_comm] at h2
    rw [hpush, real_inner_comm] at h1
    rw [hpush, h1, mul_zero, add_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 (hfv j t).le
    rw [h3, mul_zero] at h4
    exact absurd (mul_pos (hfv j t) (pow_pos (stereoLam_pos _) 2)) (not_lt.2 h4)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (n := ⊤) (hS'.inter hOo.isClosed_compl) hF'
    (disjoint_left.2 fun y hy hyF => by
      obtain ⟨j, t, rfl⟩ := hinter y hyF hy.1
      exact hy.2 (hLO j t))
  set w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y =>
    χ y • s y + (1 - χ y) • M y with hw
  have hwF : ∀ p ∈ pushPoint f '' F, w p = s p := fun p hp => by
    simp only [hw, hχ1 hp, Pi.one_apply, one_smul, sub_self, zero_smul, add_zero]
  have hχs := contMDiff_iff_contDiff.1 χ.contMDiff
  refine ⟨w, (hχs.smul hs).add ((contDiff_const.sub hχs).smul hM), hwF, fun p hp hwp => ?_⟩
  -- the tangent vectors at a point of one surface off the other
  have hspan : ∀ {A B : Set (EuclideanSpace ℝ (Fin 4))} {y : EuclideanSpace ℝ (Fin 4)},
      IsClosed B → p ∉ B → y ∈ Submodule.span ℝ (tangentConeAt ℝ (A ∪ B) p) →
        y ∈ Submodule.span ℝ (tangentConeAt ℝ A p) := fun hB hpB hy =>
    Submodule.span_mono (fun z hz => (tangentConeAt_union_subset hz).resolve_right fun h =>
      hpB (hB.closure_eq ▸ mem_closure_of_nonempty_tangentConeAt ⟨z, h⟩)) hy
  have horth : ∀ {A : Set (EuclideanSpace ℝ (Fin 4))} {a y : EuclideanSpace ℝ (Fin 4)},
      (∀ z ∈ tangentConeAt ℝ A p, ⟪a, z⟫_ℝ = 0) →
      y ∈ Submodule.span ℝ (tangentConeAt ℝ A p) → ⟪a, y⟫_ℝ = 0 := fun {A a y} h hy => by
    have h1 : Submodule.span ℝ (tangentConeAt ℝ A p) ≤ LinearMap.ker (innerₛₗ ℝ a) :=
      Submodule.span_le.2 h
    exact h1 hy
  by_cases hpF : p ∈ pushPoint f '' F
  · refine ⟨hpF, ?_⟩
    rw [hwF p hpF] at hwp
    by_cases hpS : p ∈ pushPoint (fun _ => 0) '' S
    · obtain ⟨j, t, rfl⟩ := hinter p hpF hpS
      have h1 := cornerForm_eq_zero_of_mem_span hF hf hf0 hlt hS (hvT j t) (hin j t).2 hwp
      rw [hcs] at h1
      exact absurd h1 (mul_pos (hfv j t) (pow_pos (stereoLam_pos _) 2)).ne'
    · exact inner_self_eq_zero.1 (horth (hperp p hpF) (hspan hS' hpS hwp))
  · obtain ⟨x, hx, rfl⟩ := hp.resolve_left hpF
    rw [union_comm] at hwp
    have hwS := hspan hF' hpF hwp
    have hJ : ∀ u, ⟪fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u,
        (stereoInv x : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 := fun u =>
      (real_inner_comm _ _).trans (inner_stereoInv_fderiv x u)
    have htan : ∀ z ∈ tangentConeAt ℝ (pushPoint (fun _ => 0) '' S) (pushPoint (fun _ => 0) x),
        ∃ u, ⟪ν x, u⟫_ℝ = 0 ∧
          fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u = z := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff (f := fun _ => 0) h0
        (fun _ _ => one_pos) hx).1 hz
      refine ⟨u, (mem_tangentConeAt_iff_inner_normal hS hx u).1 hu, ?_⟩
      rw [fderiv_pushPoint h0]
      simp
    have h1 : ⟪(stereoInv x : EuclideanSpace ℝ (Fin 4)), w (stereoInv x)⟫_ℝ = 0 := by
      rw [← hpush0]
      refine horth (fun z hz => ?_) hwS
      obtain ⟨u, -, rfl⟩ := htan z hz
      rw [hpush0, inner_stereoInv_fderiv]
    have h2 : ⟪M (stereoInv x), w (stereoInv x)⟫_ℝ = 0 := by
      rw [← hpush0]
      refine horth (fun z hz => ?_) hwS
      obtain ⟨u, hu, rfl⟩ := htan z hz
      rw [hpush0, hMS x hx, inner_fderiv_stereoInv_eq_stereoLam, hu, mul_zero]
    have hMM : 0 < ⟪M (stereoInv x), M (stereoInv x)⟫_ℝ := by
      rw [hMS x hx, inner_fderiv_stereoInv_eq_stereoLam, real_inner_self_eq_norm_sq,
        hS.2.2.1 x hx, one_pow, mul_one]
      exact pow_pos (stereoLam_pos x) 2
    obtain ⟨hχa, hχb⟩ := hχ (stereoInv x : EuclideanSpace ℝ (Fin 4))
    simp only [hw, inner_add_right, inner_smul_right] at h1 h2
    rw [hMS x hx, inner_stereoInv_fderiv, mul_zero, add_zero, mul_eq_zero] at h1
    have hne : χ (stereoInv x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
      rw [h, zero_mul, zero_add, sub_zero, one_mul] at h2
      exact hMM.ne' h2
    have hxO : (stereoInv x : EuclideanSpace ℝ (Fin 4)) ∈ O := by_contra fun h =>
      hne (hχ0 ⟨⟨x, hx, hpush0 x⟩, h⟩)
    have h3 : 0 < ⟪s (stereoInv x), M (stereoInv x)⟫_ℝ := hxO.resolve_left fun h =>
      h ((real_inner_comm _ _).trans (h1.resolve_left hne))
    rw [real_inner_comm] at h2
    have h4 := mul_pos (hχa.lt_of_ne' hne) h3
    have h5 := mul_nonneg (sub_nonneg.2 hχb) hMM.le
    exact absurd h2 (add_pos_of_pos_of_nonneg h4 h5).ne'

/-- **The Euler number as a self-intersection number.**  The Euler number of a spanning surface `F`
of a link equals the self-intersection number, counted algebraically, of the closed surface `C`
inside the 4-ball that the pushed-in surface `F'` makes up with a Seifert surface `S` of the link:
the sum of the signs of the intersections of `C` with its push-off along a field `w` in general
position, which is tangent to `C` only in finitely many points and vanishes there.  Short push-offs meet `C` in these points alone
and transversely. -/
theorem isEulerNumber_iff_selfIntersectionNumber (hF : L.IsSpanningSurface F)
    {F' : Set (EuclideanSpace ℝ (Fin 4))} (hF' : L.IsPushedIn F F')
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν) {C : Set (EuclideanSpace ℝ (Fin 4))}
    (hC : C = F' ∪ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' S) (e : ℤ) :
    L.IsEulerNumber F' e ↔
      ∃ (w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (Z : Finset (EuclideanSpace ℝ (Fin 4))) (k : EuclideanSpace ℝ (Fin 4) → ℤ),
        ContDiff ℝ ∞ w ∧ (∀ p ∈ C, w p ∈ Submodule.span ℝ (tangentConeAt ℝ C p) → p ∈ Z) ∧
          (∀ p ∈ Z, w p = 0) ∧
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), C ∩ (fun q => q + ε • w q) '' C = Z ∧
            ∀ p ∈ Z, Link.IsEulerNumber.IsLocalIndex C (fun q => q + ε • w q) p (k p)) ∧
          e = ∑ p ∈ Z, k p := by
  classical
  obtain ⟨f, hf, hf0, hf01, hfd, rfl⟩ := id hF'
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  have hlt : ∀ y ∈ F, f y < 1 := fun y hy => by
    by_cases hyL : y ∈ L.carrier
    · rw [hf0 y hyL]
      exact one_pos
    · exact (hf01 y ⟨hy, hyL⟩).2
  have hSs := isSpanningSurface_of_isOrientedSurface hS
  have hpush0 : pushPoint (fun _ => 0) = fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4)) :=
    funext fun x => by rw [pushPoint, sub_zero, one_smul]
  replace hC : C = pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S := by rw [hC, hpush0]; rfl
  change L.IsEulerNumber (pushPoint f '' F) e ↔ _
  have hFc : IsClosed (pushPoint f '' F) :=
    (hF.1.image (contDiff_pushPoint hf).continuous).isClosed
  have hSc : IsClosed (pushPoint (fun _ => 0) '' S) :=
    (hSs.1.image (contDiff_pushPoint h0).continuous).isClosed
  obtain ⟨s, Z₀, k₀, hs, hperp, hν, hZ₀, hk₀⟩ := exists_framingSection hF hf hf0 hf01 hlt hfd hS
  have he₀ : L.IsEulerNumber (pushPoint f '' F) (∑ p ∈ Z₀, k₀ p) :=
    ⟨⟨F, hF, hF'⟩, S, ν, s, hS, hs, hperp, hν, Z₀, k₀, hZ₀, hk₀, rfl⟩
  constructor
  · intro he
    obtain ⟨m, hm, -⟩ := hF.exists_transferLinkingNumber
    have h1 := hF.two_mul_eulerNumber_eq hf hf0 hlt hfd hm he
    have h2 := hF.two_mul_eulerNumber_eq hf hf0 hlt hfd hm he₀
    obtain ⟨w, hw, hwF, hwC⟩ := exists_field_of_section hF hf hf0 hf01 hlt hfd hS hs hperp hν
    have hmem : ∀ p, p ∈ Z₀ ↔ p ∈ pushPoint f '' F ∧ s p = 0 := fun p => by
      rw [← Finset.mem_coe, hZ₀]
      rfl
    have hT : ∀ p ∈ C, w p ∈ Submodule.span ℝ (tangentConeAt ℝ C p) → p ∈ (Z₀ : Set _) := by
      subst hC
      exact fun p hp h => (hmem p).2 (hwC p hp h)
    have hidx : ∀ p ∈ (Z₀ : Set (EuclideanSpace ℝ (Fin 4))), w p = 0 ∧
        Link.IsEulerNumber.IsLocalIndex C w p (k₀ p) := by
      intro p hp
      obtain ⟨hpF, hp0⟩ := (hmem p).1 hp
      obtain ⟨φ, hφ, hφ0, hφF, hD⟩ := hk₀ p hp
      have h3 : w ∘ φ =ᶠ[𝓝 0] s ∘ φ := hφF.mono fun q hq => hwF _ hq
      refine ⟨(hwF p hpF).trans hp0, φ, hφ, hφ0,
        hφF.mono fun q hq => hC ▸ mem_union_left _ hq, ?_⟩
      simpa only [h3.fderiv_eq] using hD
    refine ⟨w, Z₀, k₀, hw, hT, fun p hp => (hidx p hp).1, ?_, by linarith⟩
    filter_upwards [eventually_inter_pushOff_eq hF hf hf0 hf01 hlt hfd hS hC hw hT hidx,
      self_mem_nhdsWithin] with ε h3 hε
    exact ⟨h3, fun p hp => (isLocalIndex_add_smul_iff hw hε).2 (hidx p hp).2⟩
  · rintro ⟨w, Z, k, hw, hT, hw0, hev, rfl⟩
    obtain ⟨ε, ⟨-, hidx⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    replace hidx : ∀ p ∈ Z, Link.IsEulerNumber.IsLocalIndex C w p (k p) := fun p hp =>
      (isLocalIndex_add_smul_iff hw hε).1 (hidx p hp)
    subst hC
    have hoff : ∀ p ∈ Z, ∀ j t, p ≠ pushPoint f (L j t) := fun p hp =>
      ne_link_of_isLocalIndex hF hf hf0 hlt hfd hS (hidx p hp)
    have hnot : ∀ p ∈ Z, p ∈ pushPoint f '' F → p ∉ pushPoint (fun _ => 0) '' S := by
      rintro p hp h1 ⟨x, -, rfl⟩
      obtain ⟨j, t, h2⟩ := exists_eq_link_of_norm_eq_one hf01 hlt h1
        (by rw [norm_pushPoint one_pos, sub_zero])
      exact hoff _ hp j t h2
    have hZC : ∀ p ∈ Z, p ∈ pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S := fun p hp => by
      obtain ⟨φ, -, hφ0, hφC, -⟩ := hidx p hp
      exact hφ0 ▸ hφC.self_of_nhds
    have hcone : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, fderiv ℝ (pushPoint f) x u ∈
        tangentConeAt ℝ (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S) (pushPoint f x) :=
      fun x hx u hu => tangentConeAt_mono subset_union_left
        ((mem_tangentConeAt_image_pushPoint_iff hf hlt hx).2 ⟨u, hu, rfl⟩)
    have hcone0 : ∀ x ∈ S, ∀ u ∈ tangentConeAt ℝ S x, fderiv ℝ (pushPoint fun _ => 0) x u ∈
        tangentConeAt ℝ (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S)
          (pushPoint (fun _ => 0) x) :=
      fun x hx u hu => tangentConeAt_mono subset_union_right
        ((mem_tangentConeAt_image_pushPoint_iff (f := fun _ => 0) h0 (fun _ _ => one_pos) hx).2
          ⟨u, hu, rfl⟩)
    have hL : ∀ j t, ∀ u ∈ tangentConeAt ℝ F (L j t), ∀ u', ⟪ν (L j t), u'⟫_ℝ = 0 →
        w (pushPoint f (L j t)) ≠ fderiv ℝ (pushPoint f) (L j t) u +
          fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L j t) u' := by
      intro j t u hu u' hu' h
      have hx := hF.apply_mem j t
      have hxS := hSs.apply_mem j t
      have h1 := hcone0 _ hxS u' ((mem_tangentConeAt_iff_inner_normal hS hxS u').2 hu')
      have h2 : pushPoint (fun _ => 0) (L j t) = pushPoint f (L j t) := by
        rw [pushPoint, pushPoint, hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩)]
      have h3 : fderiv ℝ (pushPoint fun _ => 0) (L j t) =
          fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L j t) := by rw [hpush0]
      rw [h2, h3] at h1
      refine hoff _ (hT _ (mem_union_left _ (mem_image_of_mem _ hx)) ?_) j t rfl
      rw [h]
      exact add_mem (Submodule.subset_span (hcone _ hx u hu)) (Submodule.subset_span h1)
    have hsumF := sum_index_eq hF hf hf0 hlt hfd hS hs hperp hν hZ₀ hk₀ hw
      (Z := Z.filter (· ∈ pushPoint f '' F)) (k := k)
      (fun x hx u hu h => Finset.mem_filter.2 ⟨hT _ (mem_union_left _ (mem_image_of_mem _ hx))
        (h ▸ Submodule.subset_span (hcone x hx u hu)), mem_image_of_mem _ hx⟩)
      (fun p hp => by
        obtain ⟨hpZ, hpF⟩ := Finset.mem_filter.1 hp
        exact ⟨hpF, hw0 p hpZ, isLocalIndex_of_union hSc (hnot p hpZ hpF) (hidx p hpZ)⟩) hL
    have hsumS := sum_index_eq_zero hF hf hf0 hfd hS hw
      (Z := Z.filter (¬ · ∈ pushPoint f '' F)) (k := k)
      (fun x hx u hu h => by
        have hxZ := hT _ (mem_union_right _ (mem_image_of_mem _ hx))
          (h ▸ Submodule.subset_span (hcone0 x hx u hu))
        exact Finset.mem_filter.2 ⟨hxZ, fun h1 => hnot _ hxZ h1 (mem_image_of_mem _ hx)⟩)
      (fun p hp => by
        obtain ⟨hpZ, hpF⟩ := Finset.mem_filter.1 hp
        have h1 := hidx p hpZ
        rw [union_comm] at h1
        exact ⟨(hZC p hpZ).resolve_left hpF, hw0 p hpZ, isLocalIndex_of_union hFc hpF h1⟩) hL
    rw [← Finset.sum_filter_add_sum_filter_not Z (· ∈ pushPoint f '' F) k, hsumF, hsumS, add_zero]
    exact he₀

end Checks.SelfIntersection
