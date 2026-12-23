/-
The cotangent lines at a marked point are a holomorphic line bundle.
-/
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Cotangent
import Canon.Lemmas.ComplementaryLemmas.LocalFrames

/-!
# The line bundle of the cotangent lines at a marked point

In a holomorphic family of pointed Riemann surfaces the cotangent lines at the `i`-th marked point
are the fibres of a holomorphic line bundle over the parameters, and isomorphisms of the surfaces
that depend holomorphically on the parameters give a holomorphic map of these bundles.

* `cotangentFrames`: the local frames given by the coordinates of fibred charts.
* `cotangentTransport`: the isomorphism of cotangent lines given by an isomorphism of surfaces.
* `mdifferentiable_cotangentTransport`: these isomorphisms are holomorphic in families.
-/

open Set Topology Filter Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.ConfigurationFamily

open CFT SubmersionFibre

variable {g n k : ℕ}

/-- A nonzero linear form on the complex numbers is a frame of the line of these forms. -/
def lineFrame {e : ℂ →L[ℂ] ℂ} (he : e ≠ 0) : (ℂ →L[ℂ] ℂ) ≃L[ℂ] (Fin 1 → ℂ) :=
  have h : e 1 ≠ 0 := fun h => he (ContinuousLinearMap.ext_ring h)
  { toFun := fun l _ => l 1 / e 1
    invFun := fun v => v 0 • e
    map_add' := fun l l' => funext fun _ => add_div _ _ _
    map_smul' := fun c l => funext fun _ => mul_div_assoc _ _ _
    left_inv := fun l => ContinuousLinearMap.ext_ring (div_mul_cancel₀ _ h)
    right_inv := fun v => funext fun i => by
      rw [Subsingleton.elim i 0]
      exact mul_div_cancel_right₀ _ h
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The vector with a given coordinate in a frame of a line. -/
theorem lineFrame_symm {e : ℂ →L[ℂ] ℂ} (he : e ≠ 0) (v : Fin 1 → ℂ) :
    (lineFrame he).symm v = v 0 • e :=
  rfl

/-- The coordinate in a frame of a line. -/
theorem lineFrame_smul {e : ℂ →L[ℂ] ℂ} (he : e ≠ 0) (c : ℂ) : lineFrame he (c • e) = fun _ => c :=
  (lineFrame he).symm.injective (by rw [(lineFrame he).symm_apply_apply, lineFrame_symm])

variable (f : ConfigurationFamily g n k) (i : Fin n)

/-- A fibred chart round a marked point of the surface over a parameter. -/
def markChart (b : f.base) : OpenPartialHomeomorph f.total (ℂ × (Fin k → ℂ)) :=
  (exists_isFibredChart f (f.point i b)).choose

/-- The chart round a marked point is fibred. -/
theorem isFibredChart_markChart (b : f.base) :
    IsFibredChart (ℂ × (Fin k → ℂ)) (param f) (markChart f i b) :=
  (exists_isFibredChart f (f.point i b)).choose_spec.1

/-- The parameters near a given one for which the marked point is in the chart. -/
def markDomain (b : f.base) : Set f.base :=
  f.point i ⁻¹' (markChart f i b).source

variable {f i} in
/-- The first entry of a fibred chart is holomorphic. -/
theorem mdifferentiableAt_entry {Φ : OpenPartialHomeomorph f.total (ℂ × (Fin k → ℂ))}
    (hΦ : IsFibredChart (ℂ × (Fin k → ℂ)) (param f) Φ) {x : f.total} (hx : x ∈ Φ.source) :
    MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) (fun x => (Φ x).1) x :=
  MDifferentiableAt.comp x (g := Prod.fst)
    (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst)
    ((hΦ.mdifferentiableOn _ hx).mdifferentiableAt (Φ.open_source.mem_nhds hx))

/-- The coordinates of fibred charts are **holomorphic local frames of the cotangent lines** at a
marked point. -/
def cotangentFrames : LocalFrames 𝓘(ℂ, Fin k → ℂ) ω (Fin 1 → ℂ)
    fun b : f.base => cotangentLine (fibre f b) i where
  dom := markDomain f i
  isOpen_dom b := (markChart f i b).open_source.preimage (f.mdifferentiable_point i).continuous
  mem_dom b := (exists_isFibredChart f (f.point i b)).choose_spec.2
  frame b b' h := lineFrame (coframe_ne_zero (isFibredChart_markChart f i b) h)
  exists_change b₀ b₁ := by
    have h₀ := isFibredChart_markChart f i b₀
    have h₁ := isFibredChart_markChart f i b₁
    let t : f.base → ℂ := fun b => deriv (fun w => (markChart f i b₀
      ((markChart f i b₁).symm (w, (b : Fin k → ℂ)))).1) (markChart f i b₁ (f.point i b)).1
    have hopen : IsOpen (markDomain f i b₀ ∩ markDomain f i b₁) :=
      ((markChart f i b₀).open_source.preimage (f.mdifferentiable_point i).continuous).inter
        ((markChart f i b₁).open_source.preimage (f.mdifferentiable_point i).continuous)
    refine ⟨fun b => t b • ContinuousLinearMap.id ℂ (Fin 1 → ℂ),
      StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn hopen fun b hb => ?_,
      fun b hb₀ hb₁ v => ?_⟩
    · have h := (eventually_mdifferentiableAt_deriv h₁ hb.2 (φ := fun x => (markChart f i b₀ x).1)
        (eventually_of_mem ((markChart f i b₀).open_source.mem_nhds hb.1) fun x hx =>
          mdifferentiableAt_entry h₀ hx)).self_of_nhds
      exact (h.smul mdifferentiableAt_const).mdifferentiableWithinAt
    · have h : coframe i h₀ b = t b • coframe i h₁ b :=
        differential_eq h₁ hb₁ (φ := fun x => (markChart f i b₀ x).1)
          (mdifferentiableAt_entry h₀ hb₀)
      have h2 : v 0 • coframe i h₀ b = (v 0 * t b) • coframe i h₁ b := by rw [h, smul_smul]
      refine Eq.trans ?_ (congrArg (lineFrame (coframe_ne_zero h₁ hb₁)) h2).symm
      refine Eq.trans ?_ (lineFrame_smul (coframe_ne_zero h₁ hb₁) (v 0 * t b)).symm
      exact funext fun j => by rw [Subsingleton.elim j 0]; exact mul_comm _ _

section Derivative

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The derivative of a map of Riemann surfaces at a point, as a complex number. -/
def mderiv (φ : X → Y) (x : X) : ℂ :=
  (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x : ℂ → ℂ) (1 : ℂ)

/-- The derivative of the identity is one. -/
theorem mderiv_id (x : X) : mderiv id x = 1 := by
  rw [mderiv, mfderiv_id]
  rfl

/-- The derivative acts on tangent vectors by multiplication. -/
theorem mfderiv_apply (φ : X → Y) (x : X) (v : ℂ) :
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x : ℂ → ℂ) v = mderiv φ x * v := by
  let d : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x
  have h := d.map_smul v 1
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
  exact h

/-- The chain rule. -/
theorem mderiv_comp {ψ : Y → Z} {φ : X → Y} {x : X} (hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ (φ x))
    (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x) : mderiv (ψ ∘ φ) x = mderiv ψ (φ x) * mderiv φ x := by
  rw [← mfderiv_apply, mderiv, mfderiv_comp x hψ hφ]
  rfl

end Derivative

section Transport

variable {S T R : PointedRiemannSurface g n}

/-- The derivative of an isomorphism of Riemann surfaces does not vanish. -/
theorem mderiv_ne_zero (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier)
    (x : S.surface.carrier) : mderiv e.toEquiv x ≠ 0 := by
  have h := mderiv_comp (ψ := e.toEquiv.symm) (e.mdifferentiable_invFun _)
    (e.mdifferentiable_toFun x)
  have h1 : (e.toEquiv.symm : T.surface.carrier → S.surface.carrier) ∘ e.toFun = id :=
    e.toEquiv.symm_comp_self
  rw [h1, mderiv_id] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

/-- The derivatives of isomorphisms of surfaces at a marked point are multiplicative. -/
theorem mderiv_trans (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier)
    (e' : RiemannSurface.Biholomorph T.surface.carrier R.surface.carrier)
    (e'' : RiemannSurface.Biholomorph S.surface.carrier R.surface.carrier) {i : Fin n}
    (he : e.toEquiv (S.mark i) = T.mark i) (h : e''.toEquiv = e.toEquiv.trans e'.toEquiv) :
    mderiv e''.toEquiv (S.mark i) =
      mderiv e'.toEquiv (T.mark i) * mderiv e.toEquiv (S.mark i) := by
  rw [h, ← he]
  exact mderiv_comp (e'.mdifferentiable_toFun _) (e.mdifferentiable_toFun _)

/-- The pull-back of cotangent vectors is multiplication by the derivative. -/
theorem cotangentPullback_apply
    (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier) {i : Fin n}
    (l : cotangentLine T i) (v : ℂ) : (cotangentPullback e i l : ℂ → ℂ) v =
      mderiv e.toEquiv (S.mark i) * (l : ℂ → ℂ) v := by
  let l' : ℂ →L[ℂ] ℂ := l
  have h := l'.map_smul (mderiv e.toEquiv (S.mark i)) v
  rw [smul_eq_mul, smul_eq_mul, ← mfderiv_apply] at h
  exact h

/-- The pull-back of cotangent vectors along an isomorphism is bijective. -/
theorem bijective_cotangentPullback
    (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier) (i : Fin n) :
    Function.Bijective (cotangentPullback e i) := by
  have h : Function.Bijective fun l : ℂ →L[ℂ] ℂ => mderiv e.toEquiv (S.mark i) • l :=
    (LinearEquiv.smulOfNeZero ℂ (ℂ →L[ℂ] ℂ) _ (mderiv_ne_zero e (S.mark i))).bijective
  have h1 : (fun l : ℂ →L[ℂ] ℂ => mderiv e.toEquiv (S.mark i) • l) = cotangentPullback e i :=
    funext fun l => ContinuousLinearMap.ext fun v => (cotangentPullback_apply e l v).symm
  exact h1 ▸ h

/-- The **isomorphism of the cotangent lines** given by an isomorphism of surfaces: the inverse of
the pull-back. -/
def cotangentTransport (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier)
    (i : Fin n) : cotangentLine S i ≃ₗ[ℂ] cotangentLine T i :=
  (LinearEquiv.ofBijective _ (bijective_cotangentPullback e i)).symm

/-- The isomorphism of the cotangent lines is inverse to the pull-back. -/
theorem cotangentTransport_eq_iff
    (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier) {i : Fin n}
    {l : cotangentLine S i} {l' : cotangentLine T i} :
    cotangentTransport e i l = l' ↔ l = cotangentPullback e i l' :=
  (LinearEquiv.ofBijective _ (bijective_cotangentPullback e i)).symm_apply_eq

/-- The identity of a surface acts trivially on the cotangent lines. -/
theorem cotangentTransport_refl
    (e : RiemannSurface.Biholomorph S.surface.carrier S.surface.carrier) (i : Fin n)
    (he : e.toEquiv = Equiv.refl _) : cotangentTransport e i = LinearEquiv.refl ℂ _ := by
  refine LinearEquiv.ext fun l => (cotangentTransport_eq_iff e).2
    (ContinuousLinearMap.ext fun v => ?_)
  refine ((cotangentPullback_apply e l v).trans ?_).symm
  have h : mderiv e.toEquiv (S.mark i) = 1 := by
    rw [he, Equiv.coe_refl, mderiv_id]
  rw [h, one_mul]

/-- The composition of isomorphisms of surfaces acts on the cotangent lines by the composition. -/
theorem cotangentTransport_trans
    (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier)
    (e' : RiemannSurface.Biholomorph T.surface.carrier R.surface.carrier)
    (e'' : RiemannSurface.Biholomorph S.surface.carrier R.surface.carrier) {i : Fin n}
    (he : e.toEquiv (S.mark i) = T.mark i) (h : e''.toEquiv = e.toEquiv.trans e'.toEquiv) :
    cotangentTransport e'' i = (cotangentTransport e i).trans (cotangentTransport e' i) := by
  refine LinearEquiv.ext fun l => (cotangentTransport_eq_iff e'').2
    (ContinuousLinearMap.ext fun v => ?_)
  have h1 := (cotangentTransport_eq_iff e (l := l)).1 rfl
  have h2 := (cotangentTransport_eq_iff e' (l := cotangentTransport e i l)).1 rfl
  refine Eq.trans ?_ (cotangentPullback_apply e'' _ v).symm
  rw [mderiv_trans e e' e'' he h, mul_comm (mderiv e'.toEquiv (T.mark i)), mul_assoc]
  refine (DFunLike.congr_fun h1 v).trans ((cotangentPullback_apply e _ v).trans ?_)
  exact congrArg _ ((DFunLike.congr_fun h2 v).trans (cotangentPullback_apply e' _ v))

end Transport

variable {f} {l : ℕ} {f' : ConfigurationFamily g n l} {u : f.base → f'.base}

/-- **The cotangent lines at a marked point form a bundle on the moduli space**: isomorphisms of the
surfaces of two families that come from a holomorphic map of the families act by a holomorphic map
of the line bundles. -/
theorem mdifferentiable_cotangentTransport
    (e : ∀ b, RiemannSurface.Biholomorph (fibre f b).surface.carrier
      (fibre f' (u b)).surface.carrier)
    (he : ∀ b, (e b).toEquiv ((fibre f b).mark i) = (fibre f' (u b)).mark i)
    (hu : MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin l → ℂ) u)
    (hF : MDifferentiable 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, ℂ × (Fin l → ℂ))
      fun x : f.total => incl f' _ ((e (f.proj x)).toEquiv ⟨x, rfl⟩)) :
    letI := (cotangentFrames f i).prebundle.totalSpaceTopology
    letI := (cotangentFrames f i).prebundle.toFiberBundle
    letI := (cotangentFrames f' i).prebundle.totalSpaceTopology
    letI := (cotangentFrames f' i).prebundle.toFiberBundle
    MDifferentiable (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) (𝓘(ℂ, Fin l → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ))
      fun v : TotalSpace (Fin 1 → ℂ) fun b : f.base => cotangentLine (fibre f b) i =>
        (⟨u v.proj, cotangentTransport (e v.proj) i v.snd⟩ :
          TotalSpace (Fin 1 → ℂ) fun b : f'.base => cotangentLine (fibre f' b) i) := by
  set F : f.total → f'.total := fun x => incl f' _ ((e (f.proj x)).toEquiv ⟨x, rfl⟩)
  have heF : ∀ b x, incl f' (u b) ((e b).toEquiv x) = F (incl f b x) := by
    rintro _ ⟨x, rfl⟩
    rfl
  have hpt : ∀ b, F (f.point i b) = f'.point i (u b) := fun b => by
    have h1 := heF b ((fibre f b).mark i)
    rw [he, incl_mark, incl_mark] at h1
    exact h1.symm
  refine (cotangentFrames f i).mdifferentiable_map (cotangentFrames f' i) hu
    (fun b => cotangentTransport (e b) i) fun b₀ => ?_
  have hΦ := isFibredChart_markChart f i b₀
  have hΦ' := isFibredChart_markChart f' i (u b₀)
  have hb₀ : f.point i b₀ ∈ (markChart f i b₀).source := (cotangentFrames f i).mem_dom b₀
  have hb₀' : f'.point i (u b₀) ∈ (markChart f' i (u b₀)).source :=
    (cotangentFrames f' i).mem_dom (u b₀)
  -- the first entry of the chart of the second family, on the first family
  let φ : f.total → ℂ := (fun y => (markChart f' i (u b₀) y).1) ∘ F
  have hφ : ∀ᶠ x in 𝓝 (f.point i b₀), MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) φ x := by
    have h1 : ∀ᶠ x in 𝓝 (f.point i b₀), F x ∈ (markChart f' i (u b₀)).source :=
      (hF _).continuousAt.eventually (by
        rw [hpt]
        exact (markChart f' i (u b₀)).open_source.mem_nhds hb₀')
    exact h1.mono fun x hx => (mdifferentiableAt_entry hΦ' hx).comp x (hF x)
  let t : f.base → ℂ := fun b => deriv (fun w => φ ((markChart f i b₀).symm
    (w, (b : Fin k → ℂ)))) (markChart f i b₀ (f.point i b)).1
  -- the transport of the frame
  have ht : ∀ᶠ b in 𝓝 b₀, ∀ h : u b ∈ markDomain f' i (u b₀),
      t b ≠ 0 ∧ cotangentTransport (e b) i (coframe i hΦ b) = (t b)⁻¹ • coframe i hΦ' (u b) := by
    filter_upwards [eventually_point_mem (i := i) ((markChart f i b₀).open_source.mem_nhds hb₀),
      eventually_point_mem (i := i) hφ] with b h1 h2 h
    have h3 : cotangentPullback (e b) i (coframe i hΦ' (u b)) = t b • coframe i hΦ b :=
      (cotangentPullback_differential (e b) (he b) (heF b) (mdifferentiableAt_entry hΦ' h)).trans
        (differential_eq hΦ h1 h2)
    have h4 : t b ≠ 0 := by
      intro h5
      have h6 : t b • coframe i hΦ b = 0 := ContinuousLinearMap.ext fun v =>
        mul_eq_zero_of_left h5 _
      exact coframe_ne_zero hΦ' h
        ((bijective_cotangentPullback (e b) i).injective ((h3.trans h6).trans (map_zero _).symm))
    refine ⟨h4, (cotangentTransport_eq_iff (e b)).2 ?_⟩
    rw [map_smul, h3, smul_smul, inv_mul_cancel₀ h4, one_smul]
  refine ⟨fun b => (t b)⁻¹ • ContinuousLinearMap.id ℂ (Fin 1 → ℂ), ?_, ?_⟩
  · have h1 := (eventually_mdifferentiableAt_deriv hΦ hb₀ hφ).self_of_nhds
    have h2 : MDifferentiableAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) (fun b => (t b)⁻¹) b₀ :=
      MDifferentiableAt.comp b₀ (g := fun z : ℂ => z⁻¹) (mdifferentiableAt_iff_differentiableAt.2
        (differentiableAt_inv (ht.self_of_nhds ((cotangentFrames f' i).mem_dom (u b₀))).1)) h1
    exact h2.smul mdifferentiableAt_const
  · filter_upwards [ht] with b h1 h h' v
    obtain ⟨-, h3⟩ := h1 h'
    -- the coordinate of the vector in the frame
    set c : Fin 1 → ℂ := (cotangentFrames f i).frame b₀ b h v
    have h4 : v = c 0 • coframe i hΦ b :=
      ((cotangentFrames f i).frame b₀ b h).symm_apply_apply v |>.symm
    have h5 : cotangentTransport (e b) i v = (c 0 * (t b)⁻¹) • coframe i hΦ' (u b) := by
      rw [h4, map_smul, h3, smul_smul]
    refine (congrArg (lineFrame (coframe_ne_zero hΦ' h')) h5).trans
      ((lineFrame_smul (coframe_ne_zero hΦ' h') (c 0 * (t b)⁻¹)).trans ?_)
    exact funext fun j => by rw [Subsingleton.elim j 0]; exact mul_comm _ _

end ComplementaryLemmas.ConfigurationFamily
