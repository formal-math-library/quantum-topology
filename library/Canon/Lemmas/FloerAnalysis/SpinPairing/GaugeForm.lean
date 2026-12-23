/-
The connection form of a unit normal field of a map to the sphere, in the calculus of a frame:
its exterior derivative is the pull-back of the area form.
-/
import Canon.Lemmas.SeibergWitten.AreaPrimitive

/-!
# The connection form of a moving unit normal

Let `n` be a map from a manifold with a frame `e` to the unit sphere of `ℝ³` and `b` a map to
the unit sphere with `b ⊥ n`.  Then `b, n × b` is an orthonormal frame of the pull-back of the
tangent bundle of the sphere, and its connection form has the components
`A l = e l (n × b) · b` (`HeegaardFloer.normalConnection`).  The exterior derivative of this
one-form is the pull-back of the area form of the sphere by `n`
(`HeegaardFloer.frameCurl_normalConnection`), and turning `b` by an angle `t` in the plane
orthogonal to `n` changes it to `A - dt`
(`HeegaardFloer.normalConnection_rotate`).
-/

open scoped Manifold ContDiff Topology
open Set Matrix Manifold SeibergWitten

noncomputable section

namespace HeegaardFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The components `e l (n × b) · b` in the frame `e` of the connection form of the orthonormal
frame `b, n × b` of the planes orthogonal to `n`. -/
def normalConnection (e : Fin 3 → (x : M) → TangentSpace I x) (n b : M → Fin 3 → ℝ) (l : Fin 3)
    (y : M) : ℝ :=
  frameDeriv e l (fun z => n z ⨯₃ b z) y ⬝ᵥ b y

/-- The connection form near a point depends only on the two maps near the point. -/
theorem normalConnection_congr {e : Fin 3 → (x : M) → TangentSpace I x}
    {n₁ n₂ b₁ b₂ : M → Fin 3 → ℝ} {x : M} (hn : n₁ =ᶠ[𝓝 x] n₂) (hb : b₁ =ᶠ[𝓝 x] b₂)
    (l : Fin 3) : normalConnection e n₁ b₁ l =ᶠ[𝓝 x] normalConnection e n₂ b₂ l := by
  filter_upwards [hn.eventually_nhds, hb.eventually_nhds] with y hy hy'
  have h1 : (fun z => n₁ z ⨯₃ b₁ z) =ᶠ[𝓝 y] fun z => n₂ z ⨯₃ b₂ z := by
    filter_upwards [hy, hy'] with z hz hz'
    rw [hz, hz']
  unfold normalConnection frameDeriv
  rw [h1.mfderiv_eq, hy'.self_of_nhds]
  rfl

/-- The algebra behind the curvature of the connection form: for a vector `n` and a unit vector
`b` orthogonal to it, `(b · X) ((n × b) · Y) - (b · Y) ((n × b) · X)` is `n · (X × Y)`. -/
theorem mul_sub_mul_eq_dotProduct_cross (n b X Y : Fin 3 → ℝ) (hb : b ⬝ᵥ b = 1)
    (hnb : n ⬝ᵥ b = 0) :
    (b ⬝ᵥ X) * ((n ⨯₃ b) ⬝ᵥ Y) - (b ⬝ᵥ Y) * ((n ⨯₃ b) ⬝ᵥ X) = n ⬝ᵥ (X ⨯₃ Y) := by
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    (n ⬝ᵥ (X ⨯₃ Y)) * hb - (b ⬝ᵥ (X ⨯₃ Y)) * hnb

/-- The components of a vector in the orthonormal frame `b, n × b, n`: a dot product of two
vectors is the sum of the products of their components. -/
theorem dotProduct_eq_sum_components (n b X Y : Fin 3 → ℝ) (hb : b ⬝ᵥ b = 1) (hn : n ⬝ᵥ n = 1)
    (hnb : n ⬝ᵥ b = 0) :
    X ⬝ᵥ Y = (X ⬝ᵥ b) * (Y ⬝ᵥ b) + (X ⬝ᵥ (n ⨯₃ b)) * (Y ⬝ᵥ (n ⨯₃ b))
      + (X ⬝ᵥ n) * (Y ⬝ᵥ n) := by
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    ((X ⬝ᵥ n) * (Y ⬝ᵥ n) - (n ⬝ᵥ n) * (X ⬝ᵥ Y)) * hb
      + ((X ⬝ᵥ b) * (Y ⬝ᵥ b) - X ⬝ᵥ Y) * hn
      + ((n ⬝ᵥ b) * (X ⬝ᵥ Y) - (X ⬝ᵥ b) * (Y ⬝ᵥ n) - (X ⬝ᵥ n) * (Y ⬝ᵥ b)) * hnb

variable [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The connection form of two maps smooth on the whole manifold is smooth. -/
theorem contMDiff_normalConnection [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    {n b : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (l : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (normalConnection e n b l) :=
  contMDiff_dotProduct (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l)
    (contMDiff_cross hn hb)) hb

omit [IsManifold I ∞ M] in
/-- The derivatives of a pair of orthonormal maps along the frame, in components: `n` and `b`
move orthogonally to themselves, and `n · e l b = - (e l n · b)`. -/
theorem frameDeriv_orthonormal {n b : M → Fin 3 → ℝ} {x : M}
    (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x)
    (hb : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) b x)
    (hn1 : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (hb1 : ∀ᶠ y in 𝓝 x, b y ⬝ᵥ b y = 1)
    (hnb : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ b y = 0) (l : Fin 3) :
    n x ⬝ᵥ frameDeriv e l n x = 0 ∧ b x ⬝ᵥ frameDeriv e l b x = 0 ∧
      n x ⬝ᵥ frameDeriv e l b x = -(frameDeriv e l n x ⬝ᵥ b x) := by
  have aux : ∀ {f g : M → Fin 3 → ℝ} {r : ℝ}, MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) f x →
      MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) g x → (∀ᶠ y in 𝓝 x, f y ⬝ᵥ g y = r) →
      f x ⬝ᵥ frameDeriv e l g x + frameDeriv e l f x ⬝ᵥ g x = 0 := by
    intro f g r hf hg hfg
    rw [← frameDeriv_fun_dotProduct e l hf hg]
    have h2 : (fun y => f y ⬝ᵥ g y) =ᶠ[𝓝 x] fun _ => r := hfg
    unfold frameDeriv
    rw [h2.mfderiv_eq, mfderiv_const]
    rfl
  have h1 := aux hn hn hn1
  have h2 := aux hb hb hb1
  have h3 := aux hn hb hnb
  rw [dotProduct_comm (frameDeriv e l n x) (n x)] at h1
  rw [dotProduct_comm (frameDeriv e l b x) (b x)] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The curvature of the connection form of a moving normal frame.**  Let `n`, `b` be smooth
maps to `ℝ³` which are orthonormal near `x`.  Then at `x` the exterior derivative of the
connection form `e l (n × b) · b` is the pull-back by `n` of the area form of the sphere. -/
theorem frameCurl_normalConnection [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) {n b : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {x : M}
    (hn1 : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (hb1 : ∀ᶠ y in 𝓝 x, b y ⬝ᵥ b y = 1)
    (hnb : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ b y = 0) (k : Fin 3) :
    Manifold.frameCurl he (normalConnection e n b) k x = areaComponent e n (k + 1) (k + 2) x := by
  have md : ∀ {f : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
      MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) f x := fun h => (h x).mdifferentiableAt (by simp)
  set c : M → Fin 3 → ℝ := fun z => n z ⨯₃ b z with hcdef
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c := contMDiff_cross hn hb
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  have hdc : ∀ l, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (frameDeriv e l c) :=
    fun l => contMDiff_frameDeriv (hE l) hc
  have hA : ∀ l m, frameDeriv e l (normalConnection e n b m) x =
      frameDeriv e m c x ⬝ᵥ frameDeriv e l b x
        + frameDeriv e l (frameDeriv e m c) x ⬝ᵥ b x :=
    fun l m => frameDeriv_fun_dotProduct e l (md (hdc m)) (md hb)
  -- the derivatives of the frame
  have hcn : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ c y = 0 :=
    Filter.Eventually.of_forall fun y => dot_self_cross (n y) (b y)
  have hc1 : ∀ᶠ y in 𝓝 x, c y ⬝ᵥ c y = 1 := by
    filter_upwards [hn1, hb1, hnb] with y hy1 hy2 hy3
    simp only [hcdef, cross_dot_cross, hy1, hy2, hy3, dotProduct_comm (b y) (n y)]
    ring
  have hcb : b x ⬝ᵥ c x = 0 := by
    simp only [hcdef]
    exact dot_cross_self (n x) (b x)
  have hon := fun l => frameDeriv_orthonormal (e := e) (md hn) (md hb) hn1 hb1 hnb l
  have honc := fun l => frameDeriv_orthonormal (e := e) (md hn) (md hc) hn1 hc1 hcn l
  -- the product of the two derivatives
  have hprod : ∀ l m, frameDeriv e m c x ⬝ᵥ frameDeriv e l b x =
      (frameDeriv e m c x ⬝ᵥ c x) * (frameDeriv e l b x ⬝ᵥ c x)
        + (c x ⬝ᵥ frameDeriv e m n x) * (b x ⬝ᵥ frameDeriv e l n x) := by
    intro l m
    rw [dotProduct_eq_sum_components (n x) (b x) (frameDeriv e m c x) (frameDeriv e l b x)
      hb1.self_of_nhds hn1.self_of_nhds hnb.self_of_nhds]
    have h1 : frameDeriv e l b x ⬝ᵥ b x = 0 := by
      rw [dotProduct_comm]
      exact (hon l).2.1
    have h2 : frameDeriv e m c x ⬝ᵥ n x = -(frameDeriv e m n x ⬝ᵥ c x) := by
      rw [dotProduct_comm]
      exact (honc m).2.2
    have h3 : frameDeriv e l b x ⬝ᵥ n x = -(frameDeriv e l n x ⬝ᵥ b x) := by
      rw [dotProduct_comm]
      exact (hon l).2.2
    change (frameDeriv e m c x ⬝ᵥ b x) * (frameDeriv e l b x ⬝ᵥ b x)
      + (frameDeriv e m c x ⬝ᵥ c x) * (frameDeriv e l b x ⬝ᵥ c x)
      + (frameDeriv e m c x ⬝ᵥ n x) * (frameDeriv e l b x ⬝ᵥ n x) = _
    rw [h1, h2, h3, dotProduct_comm (c x), dotProduct_comm (b x)]
    ring
  have hcc : ∀ m, frameDeriv e m c x ⬝ᵥ c x = 0 := fun m => by
    rw [dotProduct_comm]
    exact (honc m).2.1
  -- the commutation rule
  have hcomm : frameDeriv e (k + 1) (frameDeriv e (k + 2) c) x ⬝ᵥ b x
      - frameDeriv e (k + 2) (frameDeriv e (k + 1) c) x ⬝ᵥ b x =
      ∑ l, structureFunction he (k + 1) (k + 2) l x * normalConnection e n b l x := by
    rw [← sub_dotProduct, frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hc x, sum_dotProduct]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_dotProduct, smul_eq_mul]; rfl
  unfold Manifold.frameCurl areaComponent
  rw [hA, hA, ← hcomm, hprod, hprod, hcc, hcc]
  simp only [hcdef]
  rw [← mul_sub_mul_eq_dotProduct_cross (n x) (b x) (frameDeriv e (k + 1) n x)
    (frameDeriv e (k + 2) n x) hb1.self_of_nhds hnb.self_of_nhds]
  ring

/-- **The curvature of the connection form**, for maps smooth near the point only, on a
σ-compact manifold. -/
theorem frameCurl_normalConnection_of_eventually [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {n b : M → Fin 3 → ℝ} {x : M}
    (hn : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ n y)
    (hb : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ b y)
    (hn1 : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (hb1 : ∀ᶠ y in 𝓝 x, b y ⬝ᵥ b y = 1)
    (hnb : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ b y = 0) (k : Fin 3) :
    (∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (normalConnection e n b l) x) ∧
      Manifold.frameCurl he (normalConnection e n b) k x =
        areaComponent e n (k + 1) (k + 2) x := by
  obtain ⟨G, hG, hGn⟩ := Manifold.exists_contMDiff_eventuallyEq hn
  obtain ⟨G', hG', hGb⟩ := Manifold.exists_contMDiff_eventuallyEq hb
  have hGn1 : ∀ᶠ y in 𝓝 x, G y ⬝ᵥ G y = 1 := by
    filter_upwards [hGn, hn1] with y hy hy1
    rwa [hy]
  have hGb1 : ∀ᶠ y in 𝓝 x, G' y ⬝ᵥ G' y = 1 := by
    filter_upwards [hGb, hb1] with y hy hy1
    rwa [hy]
  have hGnb : ∀ᶠ y in 𝓝 x, G y ⬝ᵥ G' y = 0 := by
    filter_upwards [hGn, hGb, hnb] with y hy hy' hy1
    rwa [hy, hy']
  refine ⟨fun l => ((contMDiff_normalConnection he hG hG' l) x).congr_of_eventuallyEq
    (normalConnection_congr hGn hGb l).symm, ?_⟩
  rw [← (areaComponent_congr hGn (k + 1) (k + 2)).self_of_nhds,
    ← Manifold.frameCurl_congr he (fun l => normalConnection_congr hGn hGb l) k]
  exact frameCurl_normalConnection he hG hG' hGn1 hGb1 hGnb k

omit [IsManifold I ∞ M] in
/-- **Turning the normal frame.**  Turning `b` in the plane orthogonal to `n` by a
differentiable angle `t` subtracts the differential of `t` from the connection form. -/
theorem normalConnection_rotate {n b : M → Fin 3 → ℝ} {t : M → ℝ} {x : M}
    (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x)
    (hb : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) b x) (ht : MDifferentiableAt I 𝓘(ℝ) t x)
    (hn1 : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (hb1 : ∀ᶠ y in 𝓝 x, b y ⬝ᵥ b y = 1)
    (hnb : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ b y = 0) (l : Fin 3) :
    normalConnection e n (fun y => Real.cos (t y) • b y + Real.sin (t y) • (n y ⨯₃ b y)) l x =
      normalConnection e n b l x - frameDeriv e l t x := by
  set c : M → Fin 3 → ℝ := fun z => n z ⨯₃ b z with hcdef
  have hc : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) c x :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr
      ((crossProduct (R := ℝ)).toContinuousBilinearMap.isBoundedBilinearMap.hasFDerivAt
        (n x, b x))).mdifferentiableAt.comp x (hn.prodMk_space hb)
  have hcos : MDifferentiableAt I 𝓘(ℝ) (fun y => Real.cos (t y)) x :=
    (Real.differentiable_cos (t x)).mdifferentiableAt.comp x ht
  have hsin : MDifferentiableAt I 𝓘(ℝ) (fun y => Real.sin (t y)) x :=
    (Real.differentiable_sin (t x)).mdifferentiableAt.comp x ht
  have hn1x := hn1.self_of_nhds
  have hb1x := hb1.self_of_nhds
  have hnbx := hnb.self_of_nhds
  -- the turned cross product
  have hcross : ∀ᶠ y in 𝓝 x,
      n y ⨯₃ (Real.cos (t y) • b y + Real.sin (t y) • (n y ⨯₃ b y)) =
        Real.cos (t y) • c y + (-Real.sin (t y)) • b y := by
    filter_upwards [hn1, hnb] with y hy1 hy3
    simp only [hcdef, map_add, map_smul, cross_cross_eq_smul_sub_smul', hy1, hy3]
    rw [neg_smul, zero_smul, zero_sub, one_smul, smul_neg]
  have hd : ∀ (f : M → ℝ) (g : M → Fin 3 → ℝ), MDifferentiableAt I 𝓘(ℝ) f x →
      MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) g x →
      frameDeriv e l (fun y => f y • g y) x =
        f x • frameDeriv e l g x + frameDeriv e l f x • g x := fun f g hf hg =>
    (frameDeriv_fun_bilin e l (ContinuousLinearMap.lsmul ℝ ℝ) hf hg).trans
      (add_comm _ _)
  have hdcos : frameDeriv e l (fun y => Real.cos (t y)) x =
      -Real.sin (t x) * frameDeriv e l t x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x))
      ((hasMFDerivAt_iff_hasFDerivAt.mpr (Real.hasDerivAt_cos (t x)).hasFDerivAt).comp x
        ht.hasMFDerivAt).mfderiv |>.trans (by
          change (frameDeriv e l t x) • (-Real.sin (t x)) = _
          rw [smul_eq_mul, mul_comm])
  have hdsin : frameDeriv e l (fun y => Real.sin (t y)) x =
      Real.cos (t x) * frameDeriv e l t x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x))
      ((hasMFDerivAt_iff_hasFDerivAt.mpr (Real.hasDerivAt_sin (t x)).hasFDerivAt).comp x
        ht.hasMFDerivAt).mfderiv |>.trans (by
          change (frameDeriv e l t x) • (Real.cos (t x)) = _
          rw [smul_eq_mul, mul_comm])
  have hderiv : frameDeriv e l
      (fun z => n z ⨯₃ (Real.cos (t z) • b z + Real.sin (t z) • (n z ⨯₃ b z))) x =
      Real.cos (t x) • frameDeriv e l c x + (-Real.sin (t x) * frameDeriv e l t x) • c x
        + ((-Real.sin (t x)) • frameDeriv e l b x
          + (-(Real.cos (t x) * frameDeriv e l t x)) • b x) := by
    have hev : (fun z => n z ⨯₃ (Real.cos (t z) • b z + Real.sin (t z) • (n z ⨯₃ b z))) =ᶠ[𝓝 x]
        fun z => Real.cos (t z) • c z + (-Real.sin (t z)) • b z := hcross
    have h1 : frameDeriv e l
        (fun z => n z ⨯₃ (Real.cos (t z) • b z + Real.sin (t z) • (n z ⨯₃ b z))) x =
        frameDeriv e l (fun z => Real.cos (t z) • c z + (-Real.sin (t z)) • b z) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] (Fin 3 → ℝ) => L (e l x)) hev.mfderiv_eq
    rw [h1, frameDeriv_fun_add e l (f := fun z => Real.cos (t z) • c z)
        (g := fun z => (-Real.sin (t z)) • b z) (hcos.smul hc) (hsin.neg.smul hb), hd _ _ hcos hc,
      hd (fun z => -Real.sin (t z)) b hsin.neg hb, hdcos]
    congr 2
    have h2 : frameDeriv e l (fun y => -Real.sin (t y)) x =
        -frameDeriv e l (fun y => Real.sin (t y)) x := by
      unfold frameDeriv
      rw [show (fun y => -Real.sin (t y)) = -(fun y => Real.sin (t y)) from rfl, mfderiv_neg]
      rfl
    rw [h2, hdsin]
  -- the components of the derivatives
  have hcb : b x ⬝ᵥ c x = 0 := dot_cross_self (n x) (b x)
  have hcc : c x ⬝ᵥ c x = 1 := by
    simp only [hcdef, cross_dot_cross, hn1x, hb1x, hnbx, dotProduct_comm (b x) (n x)]
    ring
  have hcc' : c x ⬝ᵥ frameDeriv e l c x = 0 := by
    have hev : (fun y => c y ⬝ᵥ c y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hn1, hb1, hnb] with y hy1 hy2 hy3
      simp only [hcdef, cross_dot_cross, hy1, hy2, hy3, dotProduct_comm (b y) (n y)]
      ring
    have h1 : frameDeriv e l (fun y => c y ⬝ᵥ c y) x = 0 := by
      unfold frameDeriv
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
    rw [frameDeriv_fun_dotProduct e l hc hc, dotProduct_comm (frameDeriv e l c x)] at h1
    linarith
  have hbb : b x ⬝ᵥ frameDeriv e l b x = 0 := (frameDeriv_orthonormal hn hb hn1 hb1 hnb l).2.1
  have hbc : c x ⬝ᵥ frameDeriv e l b x = -(frameDeriv e l c x ⬝ᵥ b x) := by
    have hev : (fun y => c y ⬝ᵥ b y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.Eventually.of_forall fun y => by
        change c y ⬝ᵥ b y = 0
        rw [dotProduct_comm]
        exact dot_cross_self (n y) (b y)
    have h1 : frameDeriv e l (fun y => c y ⬝ᵥ b y) x = 0 := by
      unfold frameDeriv
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
    rw [frameDeriv_fun_dotProduct e l hc hb] at h1
    linarith
  have hsc := Real.sin_sq_add_cos_sq (t x)
  unfold normalConnection
  rw [hderiv]
  simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show n x ⨯₃ b x = c x from rfl]
  change _ = frameDeriv e l c x ⬝ᵥ b x - frameDeriv e l t x
  rw [dotProduct_comm (frameDeriv e l c x) (c x), hcc', hcb, dotProduct_comm (c x) (b x), hcb,
    dotProduct_comm (frameDeriv e l b x) (b x), hbb, dotProduct_comm (frameDeriv e l b x) (c x),
    hbc, hb1x, hcc]
  linear_combination (frameDeriv e l c x ⬝ᵥ b x - frameDeriv e l t x) * hsc

end HeegaardFloer
