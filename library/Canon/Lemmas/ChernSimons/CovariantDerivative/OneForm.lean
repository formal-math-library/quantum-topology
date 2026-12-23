/-
The one-form of a unitary covariant derivative.
-/
import Canon.Lemmas.ChernSimons.CovariantDerivative.Parallel
import Canon.Lemmas.ChernSimons.CovariantDerivative.PathQuotient
import Canon.Lemmas.ChernSimons.FrameTransport

/-!
# The one-form of a unitary covariant derivative

Parallel transport along straight lines gives a smooth unit section of a Hermitian line bundle with
a unitary covariant derivative over the connections of a surface bundle.  The derivative of such a
section is a one-form on the space of connections times the section.

## Main definitions

* `ChernSimons.SurfaceBundle.UnitaryDerivative.formIn`: the one-form along a family of connections.

## Main results

* `ChernSimons.SurfaceBundle.UnitaryDerivative.exists_unit_section`: the section.
* `ChernSimons.SurfaceBundle.UnitaryDerivative.exists_formIn_eq`: the one-form on the space of
  connections.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle.UnitaryDerivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {L : P.Connection → Type} [∀ A, AddCommGroup (L A)]
  [∀ A, Module ℂ (L A)] {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}
  (D : UnitaryDerivative P L unit smooth)

include D in
/-- **A smooth unit section over the space of connections.** -/
theorem exists_unit_section (hL : P.IsSmoothHermitianLineBundle L unit smooth) :
    ∃ e : ∀ A, L A, (∀ A, e A ∈ unit A) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (γ : V → P.Connection), P.IsSmoothFamily γ → smooth V γ fun v => e (γ v) := by
  obtain h | ⟨⟨A₀⟩⟩ := isEmpty_or_nonempty P.Connection
  · exact ⟨fun A => h.elim A, fun A => h.elim A, fun V _ _ _ γ => h.elim (γ 0)⟩
  choose e₀ he₀ using fun A => show (unit A).Nonempty by
    obtain ⟨u, -, h⟩ := (hL.1 A).2
    exact h ▸ range_nonempty _
  choose ε hε hεu using fun A => hL.exists_equiv (he₀ A)
  have hw : ∀ A (w : L A), ε A w • e₀ A = w := fun A w => (ε A).injective (by simp [hε])
  have hn : ∀ A (w : L A), w ∈ unit A → ‖ε A w‖ = 1 := fun A w h =>
    mem_sphere_zero_iff_norm.1 ((hεu A).subset h)
  have hray : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {γ : V → P.Connection}, P.IsSmoothFamily γ →
      P.IsSmoothFamily fun z : V × ℝ => rayPoint A₀ (γ z.1) z.2 :=
    fun hγ => isSmoothFamily_rayPoint (isSmoothFamily_const _ A₀) (hγ.comp contDiff_fst)
      contDiff_snd
  have hpath : ∀ A, P.IsSmoothFamily (rayPoint A₀ A) := fun A =>
    isSmoothFamily_rayPoint (isSmoothFamily_const _ A₀) (isSmoothFamily_const _ A) contDiff_id
  choose p hp hpu using fun A => D.exists_isParallel hL (hpath A)
  have hg : ∀ A, ‖ε _ (p A 1) / ε _ (p A 0)‖ = 1 := fun A => by
    rw [norm_div, hn _ _ (hpu A 1), hn _ _ (hpu A 0), div_one]
  refine ⟨fun A => (ε _ (p A 1) / ε _ (p A 0)) • e₀ A, fun A =>
    hL.smul_mem_unit (he₀ A) ⟨_, mem_sphere_zero_iff_norm.2 (hg A)⟩, fun V _ _ _ γ hγ => ?_⟩
  obtain ⟨q, hq, hqu, hqd⟩ := D.exists_section_deriv_eq_zero hL (hray hγ)
  have hrv : ∀ v : V, ContDiff ℝ ∞ fun t : ℝ => (v, t) := fun v => contDiff_const.prodMk contDiff_id
  -- the ratio of the ends does not depend on the parallel section
  have hquot : ∀ v, ε _ (p (γ v) 1) / ε _ (p (γ v) 0) = ε _ (q (v, 1)) / ε _ (q (v, 0)) := by
    intro v
    have hd : ∀ t : ℝ, fderiv ℝ (fun t : ℝ => (v, t)) t 1 = (0, 1) := fun t =>
      ((hasDerivAt_const t v).prodMk (hasDerivAt_id t)).deriv
    obtain ⟨z, hz⟩ := (hp (γ v)).exists_smul_eq hL (hpath (γ v)) (hpu (γ v))
      (σ := fun t => q (v, t)) ⟨hL.smooth_comp (hray hγ) hq (hrv v), fun t =>
        (D.deriv_comp (hray hγ) hq (hrv v) t 1).trans ((congrArg _ (hd t)).trans (hqd _))⟩
    have hz0 : z ≠ 0 := fun h0 => hL.ne_zero_of_mem_unit (hqu (v, 0)) <|
      (hz 0).trans ((congrArg (· • p (γ v) 0) h0).trans (zero_smul ℂ _))
    rw [show ε _ (q (v, 1)) = z * ε _ (p (γ v) 1) from (congrArg _ (hz 1)).trans (map_smul _ _ _),
      show ε _ (q (v, 0)) = z * ε _ (p (γ v) 0) from (congrArg _ (hz 0)).trans (map_smul _ _ _),
      mul_div_mul_left _ _ hz0]
  -- the ends of the parallel sections are smooth
  have hend : ∀ (t : ℝ) (γ' : V → P.Connection),
      (fun v => rayPoint A₀ (γ v) t) = γ' →
        smooth V γ' fun v => ε _ (q (v, t)) • e₀ (γ' v) := by
    rintro t _ rfl
    simpa only [hw, id_eq] using
      hL.smooth_comp (hray hγ) hq (contDiff_id.prodMk contDiff_const)
  have h1 := hend 1 γ (funext fun v => rayPoint_one A₀ (γ v))
  have h0 := hend 0 (fun _ => A₀) (funext fun v => rayPoint_zero A₀ (γ v))
  have hc : P.IsSmoothFamily fun _ : V => A₀ := isSmoothFamily_const _ A₀
  have hc₀ : smooth V (fun _ => A₀) fun _ => e₀ A₀ := by
    have hc' : P.IsSmoothFamily fun _ : ℝ => A₀ := isSmoothFamily_const _ A₀
    obtain ⟨σ, hσ, hσu⟩ := hL.exists_section hc'
    have h2 := hL.smooth_comp hc' hσ (r := fun _ : V => (0 : ℝ)) contDiff_const
    have h3 := (hL.smooth_smul_iff hc h2 (fun _ => hσu 0) (f := fun _ => (ε A₀ (σ 0))⁻¹)).2
      contDiff_const
    have h4 : (ε A₀ (σ 0))⁻¹ • σ 0 = e₀ A₀ := by
      rw [inv_smul_eq_iff₀ (fun h => by simpa [h] using hn _ _ (hσu 0)), hw]
    simpa only [h4] using h3
  have h0' : ContDiff ℝ ∞ fun v => ε _ (q (v, 0)) :=
    (hL.smooth_smul_iff hc hc₀ fun _ => he₀ A₀).1 h0
  have h5 := (hL.smooth_smul_iff hγ h1 (fun v => hL.smul_mem_unit (he₀ (γ v))
    ⟨_, mem_sphere_zero_iff_norm.2 (hn _ _ (hqu (v, 1)))⟩)).2
      (h0'.inv fun v h => by simpa [h] using hn _ _ (hqu (v, 0)))
  simpa only [hquot, smul_smul, div_eq_inv_mul, Pi.inv_apply] using h5

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ε : ∀ A, L A ≃ₗ[ℂ] ℂ}

/-- The derivative of the unit section of a trivialisation, as a real one-form. -/
def formIn (ε : ∀ A, L A ≃ₗ[ℂ] ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (γ : V → P.Connection) (v : V) : V →ₗ[ℝ] ℝ :=
  Complex.imLm ∘ₗ (ε (γ v)).toLinearMap.restrictScalars ℝ ∘ₗ
    D.deriv V γ (fun v => (ε (γ v)).symm 1) v

variable {D} (hu : ∀ A, (ε A).symm 1 ∈ unit A)
  (hs : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), P.IsSmoothFamily γ → smooth V γ fun v => (ε (γ v)).symm 1)

include hs

include hu in
/-- The derivative of the unit section of a trivialisation. -/
theorem deriv_eq_formIn {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) (v u : V) :
    D.deriv V γ (fun v => (ε (γ v)).symm 1) v u =
      ((D.formIn ε V γ v u : ℂ) * Complex.I) • (ε (γ v)).symm 1 := by
  obtain ⟨c, hc⟩ := D.deriv_unit hγ (hs V γ hγ) (fun v => hu _) v u
  have h : D.formIn ε V γ v u = c := by simp [formIn, hc]
  rw [h, hc]

/-- The one-form is natural in the parameters. -/
theorem formIn_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {r : W → V} (hr : ContDiff ℝ ∞ r) (w x : W) :
    D.formIn ε W (fun w => γ (r w)) w x = D.formIn ε V γ (r w) (fderiv ℝ r w x) :=
  congrArg (fun z => (ε (γ (r w)) z).im) (D.deriv_comp hγ (hs V γ hγ) hr w x)

/-- The one-form along a path of parameters. -/
theorem formIn_path {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {r : ℝ → V}
    (hr : ContDiff ℝ ∞ r) {r' : V} {t : ℝ} (h : HasDerivAt r r' t) :
    D.formIn ε ℝ (fun t => γ (r t)) t 1 = D.formIn ε V γ (r t) r' := by
  rw [formIn_comp hs hγ hr, fderiv_apply_one_eq_deriv, h.deriv]

/-- The one-form vanishes on constant families. -/
theorem formIn_const (A : P.Connection) (v u : V) : D.formIn ε V (fun _ => A) v u = 0 := by
  have h := formIn_comp hs (D := D) (isSmoothFamily_const V A) (r := fun _ : V => (0 : V))
    contDiff_const v u
  simpa using h

/-- **The one-form only depends on the variation** of the family in a direction. -/
theorem formIn_eq [FiniteDimensional ℝ E] {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    {v u : V} {a : P.Variation} (ha : P.HasVariation γ v u a) :
    D.formIn ε V γ v u = D.formIn ε ℝ (fun t => translate (γ v) (t • a)) 0 1 := by
  have hr₁ : ContDiff ℝ ∞ fun t : ℝ => v + t • u :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  let c : ℝ → P.Connection := fun t => γ (v + t • u)
  have hc0 : c 0 = γ v := by simp [c]
  obtain ⟨r, hr, rfl, hrc⟩ := IsSmoothFamily.exists_quotient (c := c) (hγ.comp hr₁) (a := a)
    fun q w => by simpa [c] using ha q w
  have hΓ : P.IsSmoothFamily fun z : ℝ × ℝ => translate (c 0) (z.1 • r z.2) :=
    ((hr.comp contDiff_snd).smul contDiff_fst).isSmoothFamily_translate (c 0)
  have h0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hi := hasDerivAt_id' (0 : ℝ)
  -- the path, the diagonal and the two sides of the family `c 0 + s r(t)`
  have h1 := formIn_path hs (D := D) hγ hr₁ (by simpa using (hi.smul_const u).const_add v)
  have h2 := formIn_path hs (D := D) hΓ (contDiff_fun_id.prodMk contDiff_fun_id) (hi.prodMk hi)
  have h3 := formIn_path hs (D := D) hΓ (contDiff_fun_id.prodMk contDiff_const) (hi.prodMk h0)
  have h4 := formIn_path hs (D := D) hΓ (contDiff_const.prodMk contDiff_fun_id) (h0.prodMk hi)
  simp only [hrc, zero_smul, translate_zero, formIn_const hs, add_zero] at h1 h2 h3 h4
  have h : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by simp
  rw [← h1, ← hc0, h3]
  exact h2.trans (by rw [h, map_add, ← h4, add_zero])

/-- **The one-form on the space of connections** whose pullbacks are the derivatives of the unit
section of a trivialisation. -/
theorem exists_formIn_eq [FiniteDimensional ℝ E] : ∃ θ : P.Connection → P.Variation →ₗ[ℝ] ℝ,
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), P.IsSmoothFamily γ → ∀ v u a, P.HasVariation γ v u a →
        D.formIn ε V γ v u = θ (γ v) a := by
  have hray : ∀ (A : P.Connection) (a : P.Variation),
      P.IsSmoothFamily fun t : ℝ => translate A (t • a) := fun A a => by
    simpa [affineSquare, translate, Function.comp_def] using
      (affineSquare_spec A a 0).1.comp (contDiff_fun_id.prodMk (contDiff_const (c := (0 : ℝ))))
  refine ⟨fun A =>
    { toFun := fun a => D.formIn ε ℝ (fun t => translate A (t • a)) 0 1
      map_add' := fun a b => ?_
      map_smul' := fun c a => ?_ }, fun V _ _ _ γ hγ v u a ha => formIn_eq hs hγ ha⟩
  · obtain ⟨hγ, hd⟩ := affineSquare_spec A a b
    have h0 : affineSquare A a b (0, 0) = A := Subtype.ext (by simp [affineSquare])
    obtain ⟨d, hd', -⟩ := exists_hasVariation hγ
    have h : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by simp
    have hab := hd' (0, 0) (1, 1)
    rw [h, map_add, (hd' _ _).unique (hd _).1, (hd' _ _).unique (hd _).2] at hab
    have e := formIn_eq hs (D := D) hγ hab
    rw [map_add, formIn_eq hs hγ (hd _).1, formIn_eq hs hγ (hd _).2, h0] at e
    exact e.symm
  · have h := formIn_path hs (D := D) (hray A a) (contDiff_fun_id.mul contDiff_const)
      ((hasDerivAt_id' (0 : ℝ)).mul_const c)
    simp only [zero_mul, one_mul, mul_smul] at h
    rw [h, ← map_smul, smul_eq_mul, mul_one, RingHom.id_apply]

end ChernSimons.SurfaceBundle.UnitaryDerivative

end
