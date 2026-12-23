/-
Lemmas only: a surface passes a sheet of a chain at a hole.
-/
import Canon.Lemmas.BareCurves.BoundaryHits
import Canon.Lemmas.BareCurves.ChainBoundary
import Canon.Lemmas.BareCurves.Node.HoleDisc
import Canon.Lemmas.BareCurves.SkewHits
import Canon.Lemmas.Manifold.AngularForm.Algebra

/-!
# A curve that passes the threefold

At an elliptic node an interior point of a curve passes the threefold, from which each chain leaves
with two sheets.  When the curve passes one of them, one hit appears or disappears.

## Main results

* `BareCurves.Hole.exists_mfderiv_disc_eq`: the tangent vectors of the curve at the node.
* `BareCurves.ChainSystem.exists_eventually_hasZeroNumber`: the hits with one sheet.
-/

open Filter Manifold Metric Module Set SignedZeros SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane as the complex numbers. -/
private abbrev L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The coordinates of three-space. -/
private abbrev b : Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

section Sign

variable {P : R3 × R3 →L[ℝ] Room} (hP : (halves.comp P).det < 0) {α β v : R3} {T : Room →L[ℝ] Room}
  (hT : ∀ x, T x = P (x.1 0 • α - x.1 1 • β - !₂[x.2 1, x.2 2, x.2 3],
    x.1 0 • β + x.1 1 • α + x.2 0 • v))

include hP hT

/-- The sign of the derivative in the point and in the place on the sheet. -/
private theorem sign_det_eq : SignType.sign T.det = SignType.sign (b.det ![α, β, v]) := by
  let e : Room ≃ₗ[ℝ] R3 × R3 :=
    { halves.toLinearMap with
      invFun := fun p => (!₂[p.1 0, p.1 1], !₂[p.1 2, p.2 0, p.2 1, p.2 2])
      left_inv := fun x => by
        refine Prod.ext ?_ ?_ <;> ext l <;> fin_cases l <;> rfl
      right_inv := fun x => by
        refine Prod.ext ?_ ?_ <;> ext l <;> fin_cases l <;> rfl }
  let M : R3 →ₗ[ℝ] R3 := b.constr ℝ ![β, α, v]
  let R : R3 →ₗ[ℝ] R3 := b.constr ℝ ![α, -β, 0]
  have hM (x : R3) : M x = x 0 • β + x 1 • α + x 2 • v := by
    simp [M, b, Basis.constr_apply_fintype, Fin.sum_univ_three]
  have hR (x : R3) : R x = x 0 • α - x 1 • β := by
    simp [R, b, Basis.constr_apply_fintype, Fin.sum_univ_three, sub_eq_add_neg]
  let L : R3 × R3 →ₗ[ℝ] R3 × R3 := (R ∘ₗ .fst ℝ R3 R3 - .snd ℝ R3 R3).prod (M ∘ₗ .fst ℝ R3 R3)
  have h1 : e.toLinearMap ∘ₗ T.toLinearMap ∘ₗ e.symm.toLinearMap =
      (halves.comp P).toLinearMap ∘ₗ L := by
    refine LinearMap.ext fun p => congrArg halves ((hT (e.symm p)).trans
      (congrArg P (Prod.ext ?_ ?_)))
    · show p.1 0 • α - p.1 1 • β - !₂[p.2 0, p.2 1, p.2 2] = R p.1 - p.2
      rw [hR]
      congr 1
      ext l
      fin_cases l <;> rfl
    · exact (hM p.1).symm
  have h2 : LinearMap.det L = LinearMap.det M := by
    have h3 := AngularForm.det_prodBlock (0 : R3 →ₗ[ℝ] R3) (R - .id) .id
    have h4 := AngularForm.det_prodBlock (-.id : R3 →ₗ[ℝ] R3) M 0
    rw [LinearMap.comp_zero, sub_zero, LinearMap.det_id] at h3
    rw [LinearMap.comp_neg, LinearMap.comp_id, sub_neg_eq_add, zero_add] at h4
    rw [← h4, ← mul_one (LinearMap.det L), ← h3, ← LinearMap.det_comp]
    congr 1
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · simp [L]
      abel
    · simp [L]
  have h3 : LinearMap.det M = -b.det ![α, β, v] := by
    have h4 := b.det_comp M b
    have h5 : ⇑M ∘ ⇑b = ![β, α, v] := by
      ext1 l
      exact (b.constr_basis ℝ _ l)
    rw [b.det_self, mul_one, h5] at h4
    rw [← h4]
    simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
    ring
  have h4 : T.det = (halves.comp P).det * -b.det ![α, β, v] := by
    have h5 := LinearMap.det_conj T.toLinearMap e
    rw [h1, LinearMap.det_comp, h2, h3] at h5
    exact h5.symm
  rw [h4, sign_mul, sign_neg hP, Left.sign_neg]
  simp [b]

/-- The side of the edge of the sheet on which the hit lies. -/
private theorem mul_det_eq {z : Room} {ξ ζ : R3} (hz : T z = P (ξ, ζ)) :
    z.2 0 * b.det ![α, β, v] = b.det ![α, β, ζ] := by
  have h1 := LinearMap.det_eq_zero_iff_ker_ne_bot.not.1 hP.ne
  rw [not_not] at h1
  have h2 : Function.Injective P := (injective_iff_map_eq_zero _).2 fun x hx =>
    LinearMap.ker_eq_bot'.1 h1 x ((congrArg halves hx).trans (map_zero _))
  have h3 := congrArg Prod.snd (h2 (hz.symm.trans (hT z)))
  subst h3
  simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
  ring

end Sign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {t₀ : ℝ}

section Tangents

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] {J₀ : ℝ → EndoField E X} {i : M → X}
  {u : BareMap (range i)}

/-- The tangent vectors of a curve at a hole in the coordinates of the disc. -/
theorem Hole.exists_mfderiv_disc_eq (B : Hole J₀ i t₀ u) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    {m : M} (hm : i m = u.toFun (B.disc 0)) {α β : R3}
    (hαβ : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
      (show E from J₀ t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β))) :
    ∃ α' β' : R3, (∀ z : ℂ, (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc 0 z)) =
          (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (z.re • α' - z.im • β')) +
          (show E from J₀ t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m (z.re • β' + z.im • α')))) ∧
      ∃ s > 0, ∀ v, b.det ![α', β', v] = s * b.det ![α, β, v] := by
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  have hmU : (0, i m) ∈ B.region := by
    have h1 := (B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0 h0
      (by simp)).1
    rwa [B.path_zero, ← hm] at h1
  let D : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) (i m)
  have hD : Function.Injective D := B.isFlatChart.injective_mfderiv _ hmU
  let Q : E →L[ℝ] E := J₀ t₀ (i m)
  have hQ (v : E) : D (Q v) = Complex.I • D v := by
    have h5 := B.isFlatChart.mfderiv_structure _ hmU v
    simp only [B.time_zero] at h5
    exact h5
  have hQQ (v : E) : Q (Q v) = -v := hD (by
    rw [hQ, hQ, smul_smul, Complex.I_mul_I, map_neg, neg_one_smul])
  let T : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  let δ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc 0
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
  have hS (z : ℂ) : D (D' (δ z)) = ![z, -Complex.I * z, 0] := by
    have h5 := B.mfderiv_chart_disc hu h0 z
    rw [← hm] at h5
    exact h5
  have hI (z : ℂ) : D' (δ (Complex.I * z)) = Q (D' (δ z)) := hD (by
    rw [hQ, hS, hS]
    ext k
    fin_cases k <;> simp)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, δ ζ = EuclideanSpace.single 1 1 :=
    ((B.isLocalDiffeomorphAt_disc hu h0).mfderivToContinuousLinearEquiv (by simp)).surjective _
  have hζ0 : ζ ≠ 0 := fun h => by
    rw [h, map_zero] at hζ
    simpa using congrArg (· 1) hζ
  let c := ζ⁻¹
  have h1 : D' (δ 1) = T (c.re • α - c.im • β) + Q (T (c.re • β + c.im • α)) := by
    have h2 : (1 : ℂ) = c.re • ζ + c.im • (Complex.I * ζ) := by
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
        inv_mul_cancel₀ hζ0]
    have h3 : D' (δ ζ) = T α + Q (T β) := hζ ▸ hαβ
    rw [h2, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hI, h3]
    simp only [map_add, map_sub, map_smul, hQQ, smul_add, smul_neg]
    abel
  refine ⟨c.re • α - c.im • β, c.re • β + c.im • α, fun z => ?_, Complex.normSq c,
    Complex.normSq_pos.2 (inv_ne_zero hζ0), fun v => ?_⟩
  · have h2 : z = z.re • 1 + z.im • (Complex.I * 1) := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.re_add_im]
    have h3 : D' (δ z) = z.re • D' (δ 1) + z.im • Q (D' (δ 1)) := by
      rw [← hI, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← h2]
    refine h3.trans ?_
    rw [h1]
    generalize c.re • α - c.im • β = a
    generalize c.re • β + c.im • α = b
    show _ = T (z.re • a - z.im • b) + Q (T (z.re • b + z.im • a))
    simp only [map_add, map_sub, map_smul, hQQ, smul_add, smul_neg]
    abel
  · simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, Complex.normSq_apply]
    ring

end Tangents

/-- The derivative of a motion in coordinates of the surface and of the target. -/
theorem exists_hasFDerivAt_motion {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {w : ℝ → S → X}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ fun q : ℝ × S => w q.1 q.2)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : X → V} {x : X} {r' : E →L[ℝ] V}
    (hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) r x r')
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {α : G → S} {a : G}
    {α' : G →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hα : HasMFDerivAt 𝓘(ℝ, G) (𝓡∂ 2) α a α') {p : S} (hp : α a = p) {t : ℝ} (hx : w t p = x) :
    ∃ f' : ℝ × G →L[ℝ] V, HasFDerivAt (fun q : ℝ × G => r (w q.1 (α q.2))) f' (t, a) ∧
      ∀ q, f' q = r' (q.1 • velocity E (fun t => w t p) t +
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (w t) p (α' q.2))) := by
  subst hp hx
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × G) (𝓡∂ 2) (fun q : ℝ × G => α q.2) (t, a)
      (α'.comp (.snd ℝ ℝ G)) :=
    HasMFDerivAt.comp (g := α) (t, a) hα hasFDerivAt_snd.hasMFDerivAt
  have h2 := (HasMFDerivAt.comp (g := r) (t, a) hr (HasMFDerivAt.comp (t, a)
    (hw.mdifferentiable (by simp) (t, α a)).hasMFDerivAt (HasMFDerivAt.prodMk
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := G) (p := (t, a))).hasMFDerivAt h1)))
  exact ⟨_, h2.hasFDerivAt, fun q => congrArg r' (mfderiv_motion hw t (α a) (q.1, α' q.2))⟩

variable {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
  (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i) {u : BareMap (range i)}
  {w : ℝ → u.carrier → X}

/-- The disc of a hole is an oriented parametrisation. -/
theorem Hole.isOrientedParameter_disc (B : Hole J i t₀ u)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :
    IsOrientedParameter (BorderedRiemannSurface.orientation u.carrier) (ball 0 B.radius)
      fun a => B.disc (L a) := by
  have hL : MapsTo L (ball 0 B.radius) (ball 0 B.radius) := fun a ha => mem_ball_zero_iff.2
    ((Complex.orthonormalBasisOneI.repr.symm.norm_map a).trans_lt (mem_ball_zero_iff.1 ha))
  exact ⟨isOpen_ball, B.contMDiffOn_disc.comp L.contDiff.contMDiff.contMDiffOn hL,
    fun a ha b hb hab => L.injective (congrArg Subtype.val (B.isOpenEmbedding_disc.injective
      (a₁ := ⟨L a, hL ha⟩) (a₂ := ⟨L b, hL hb⟩) hab)), fun a ha => B.preservesAt_disc hu ha⟩

include hi

/-- **The hits with one sheet of a chain** near an elliptic node: the surface meets the sheet on one
side of the time of the node. -/
theorem ChainSystem.exists_eventually_hasZeroNumber (B : Hole J i t₀ u) (hw : IsEdgeMotion J t₀ u w)
    {η : R3} (hη : η ∈ ball 0 1) {k : ι} (e : C.piece k ⊕ C.piece k) {μ : C.piece k}
    (he : Sum.elim id id e = μ) (hm : i ⟨μ, C.piece_le k μ.2⟩ = u.toFun (B.disc 0)) {α β : R3}
    (hS : ∀ z : ℂ, (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc 0 z)) =
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨μ, C.piece_le k μ.2⟩ (z.re • α - z.im • β)) +
          (show E from J t₀ (i ⟨μ, C.piece_le k μ.2⟩)
            (mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨μ, C.piece_le k μ.2⟩ (z.re • β + z.im • α))))
    {ξ ζ : R3} (hv : velocity E (fun t => w t (B.disc 0)) t₀ =
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨μ, C.piece_le k μ.2⟩ ξ) +
        (show E from J t₀ (i ⟨μ, C.piece_le k μ.2⟩)
          (mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨μ, C.piece_le k μ.2⟩ ζ))) {v : R3}
    (hve : v = Sum.elim (fun m : C.piece k => C.direction (t₀, η) m)
      (fun m : C.piece k => -C.direction (t₀, η) m) e)
    (h1 : b.det ![α, β, v] ≠ 0) (h2 : b.det ![α, β, ζ] ≠ 0)
    {O : Set (u.carrier × C.carrier k)} (hO : O ∈ 𝓝 (B.disc 0, C.edge k t₀ e)) :
    ∃ V ⊆ O, IsOpen V ∧ (B.disc 0, C.edge k t₀ e) ∈ V ∧ ∀ᶠ t in 𝓝[≠] t₀, ∀ κ κ',
      IsInsideAtlas (BorderedRiemannSurface.orientation u.carrier) κ →
        IsInsideAtlas (C.orientation k) κ' →
          HasZeroNumber (fun r => (κ r.1).prod (κ' r.2))
            {r | ((r.1 : u.carrier), (r.2 : C.carrier k)) ∈ V}
            (fun r => C.room (w t r.1) - C.toFun k (t, η) r.2)
            (if 0 < (t - t₀) * (b.det ![α, β, ζ] * b.det ![α, β, v]) then
              (SignType.sign (b.det ![α, β, v]) : ℤ) else 0) := by
  subst he
  set μ : C.piece k := Sum.elim id id e with hμ
  set m : thickening F := ⟨μ, C.piece_le k μ.2⟩
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun :=
    hw.2.1 ▸ hw.1.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  obtain ⟨A, c, g', ξ', hc, hA, ⟨κ, hκ, hκ'⟩, hg', hg1⟩ := C.exists_hasMFDerivAt hη t₀ e
  rw [← hve] at hg1
  let R : E →L[ℝ] Room := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) C.room (i m)
  let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  let Q : E →L[ℝ] E := J t₀ (i m)
  let P : R3 × R3 →L[ℝ] Room :=
    (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k) μ).coprod
      (normalMap C.room (J t₀) i m)
  have hP : (halves.comp P).det < 0 := (C.isCore t₀ k).det_neg μ
  have hPR (x y : R3) : R (D x + Q (D y)) = P (x, y) := (map_add R _ _).trans
    (congrArg (· + R (Q (D y))) (DFunLike.congr_fun (C.mfderiv_core hi μ) x).symm)
  let δ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc 0
  have hδ : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc (L 0) δ :=
    (congrArg (fun a => HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc a δ) (map_zero L)).mpr
      ((B.isLocalDiffeomorphAt_disc hu h0).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨f', hf', hf1⟩ := exists_hasFDerivAt_motion hw.1 (r := C.room) (r' := R)
    (α := fun a => B.disc (L a)) (α' := δ.comp (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) (a := 0)
    (p := B.disc 0) (t := t₀) (x := i m)
    (C.contMDiff_room.mdifferentiable (by simp) _).hasMFDerivAt
    (hδ.comp 0 L.hasFDerivAt.hasMFDerivAt) (congrArg B.disc (map_zero L))
    ((congrFun hw.2.1 _).trans hm.symm)
  have hf2 (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      f' (a, x) = P (a • ξ + (x 0 • α - x 1 • β), a • ζ + (x 0 • β + x 1 • α)) := by
    have h3 : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (w t₀) (B.disc 0) (δ (L x))) =
        D (x 0 • α - x 1 • β) + Q (D (x 0 • β + x 1 • α)) := by
      have h4 := hS (L x)
      rw [show (L x).re = x 0 by simp [L], show (L x).im = x 1 by simp [L]] at h4
      exact (congrArg (fun f => (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f (B.disc 0)) (δ (L x))) hw.2.1).trans h4
    refine (hf1 (a, x)).trans ((congrArg R (congrArg₂ (a • · + ·) hv h3)).trans ?_)
    rw [← hPR]
    refine congrArg R ?_
    generalize x 0 • α - x 1 • β = α₁
    generalize x 0 • β + x 1 • α = β₁
    show a • (D ξ + Q (D ζ)) + (D α₁ + Q (D β₁)) = _
    simp only [map_add, map_smul, smul_add]
    abel
  let T : Room →L[ℝ] Room := f'.comp (.prod 0 (.fst ℝ _ _)) -
    g'.comp (.prod 0 ((A : R4 →L[ℝ] R4).comp (.snd ℝ _ _)))
  have hT (x : Room) : T x = P (x.1 0 • α - x.1 1 • β - !₂[x.2 1, x.2 2, x.2 3],
      x.1 0 • β + x.1 1 • α + x.2 0 • v) := by
    refine (congrArg₂ (· - ·) (hf2 0 x.1) (hg1 0 x.2)).trans ((map_sub P _ _).symm.trans ?_)
    simp [neg_smul, sub_neg_eq_add]
  have hTdet := sign_det_eq hP hT
  have hT0 : T.det ≠ 0 := fun h => h1 (by simpa [h] using hTdet.symm)
  obtain ⟨z, hz⟩ := (T.toContinuousLinearEquivOfDetNeZero hT0).surjective (g' (1, 0) - f' (1, 0))
  have hz' : T z = P (ξ' - ξ, -ζ) := by
    have h3 := hg1 1 0
    rw [map_zero] at h3
    refine hz.trans ((congrArg₂ (· - ·) h3 (hf2 1 0)).trans ((map_sub P _ _).symm.trans ?_))
    have h4 : (!₂[0, 0, 0] : R3) = 0 := by
      ext l
      fin_cases l <;> rfl
    simp [h4]
  have h3 := mul_det_eq hP hT hz'
  have h4 : b.det ![α, β, -ζ] = -b.det ![α, β, ζ] := by
    simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
    ring
  have h5 : z.2 0 ≠ 0 := fun h => h2 (by simpa [h, h4] using h3)
  obtain ⟨V, hVO, hV, hV0, hVn⟩ := BareCurves.exists_eventually_hasZeroNumber
    (C.contMDiff_room.continuous.comp hw.1.continuous) (C.contMDiff_toFun k hη).continuous
    (t₀ := t₀) ((C.isWall k t₀ η hη).isBoundary.2.2.1 ▸ mem_range_self e) B.radius_pos
    (B.isOrientedParameter_disc hu) ((congrArg C.room ((congrFun hw.2.1 _).trans ((congrArg
      (fun a => u.toFun (B.disc a)) (map_zero L)).trans hm.symm))).trans
        ((C.isWall k t₀ η hη).apply_edge e).symm) hf' hg' hc hA hT0 (fun x => rfl) hz
    ((hκ' _).trans_ne (mul_ne_zero hκ.ne h5))
    ((congrArg (fun a => O ∈ 𝓝 (B.disc a, C.edge k t₀ e)) (map_zero L)).mpr hO)
  refine ⟨V, hVO, hV, (congrArg (fun a => (B.disc a, C.edge k t₀ e) ∈ V) (map_zero L)).mp hV0,
    hVn.mono fun t ht κ₁ κ₂ h6 h7 => ?_⟩
  refine (congrArg (HasZeroNumber _ _ _) ?_).mp (ht κ₁ κ₂ h6 h7)
  rw [hTdet, hκ']
  refine if_congr (Iff.symm ?_) rfl rfl
  have h8 : b.det ![α, β, ζ] * b.det ![α, β, v] = κ * z.2 0 * (b.det ![α, β, v] ^ 2 / -κ) := by
    have h9 := hκ.ne
    rw [← neg_neg (b.det ![α, β, ζ]), ← h4, ← h3]
    field_simp
  rw [h8, ← mul_assoc, mul_pos_iff_of_pos_right (div_pos (by positivity) (neg_pos.2 hκ))]

end BareCurves
