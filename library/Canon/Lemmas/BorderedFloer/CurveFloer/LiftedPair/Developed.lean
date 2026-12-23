/-
The lifted lines of a lifted pair and the lifts of bigons.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Cosets
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.DiscCharts
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneChord
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lifted pairs in the disc

A lifted pair gives two lines in the disc of the Klein model, each shifted by its period.  The
crossings with label `g` are the parameters at which the first line meets the translate by `g` of
the second, and a bigon is an orientation preserving immersion of the lens in the disc with its
sides on these two lines.

## Main definitions

* `BorderedFloer.CurveFloer.LiftedPair.lift₁`, `BorderedFloer.CurveFloer.LiftedPair.lift₂`: the
  lines.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.mem_liftCrossings_iff`: crossings with a given label.
* `BorderedFloer.CurveFloer.LiftedPair.exists_lensLift_of_isBigon`,
  `BorderedFloer.CurveFloer.LiftedPair.isBigon_of_lensLift`: bigons in the disc.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BorderedFloer.CurveFloer

open PuncturedTorus CurvePosition

/-! ### Lifts along sheets -/

/-- A lift along a sheet is smooth where the map is. -/
theorem contDiffAt_dev_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ × ℝ} {v : E → FreeGroup (Fin 2)} (h : IsSheet f v) (hc : Continuous f)
    (ha : ∀ a, Off (f a)) {a : E} (hs : ContDiffAt ℝ ∞ f a) :
    ContDiffAt ℝ ∞ (fun b => dev (v b) (f b)) a := by
  obtain ⟨hd, -⟩ := exists_hasFDerivAt_devAt (v a) (mem_chartAt_domain (ha a))
  exact (hd.comp a hs).congr_of_eventuallyEq
    ((eventually_dev_eq_devAt h hc ha a).mono fun b hb => hb.2.2)

/-- A lift along a sheet lies over the map up to one translation. -/
theorem exists_proj_dev_comp {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → ℝ × ℝ} {v : A → FreeGroup (Fin 2)} (h : IsSheet f v) (hc : Continuous f)
    (ha : ∀ a, Off (f a)) :
    ∃ c : ℤ × ℤ, ∀ a, proj (dev (v a) (f a)) = f a + latticePoint c := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨0, fun a => (hA.false a).elim⟩
  have hconst : IsLocallyConstant fun a => ab (v a) - squareOf (f a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    filter_upwards [eventually_dev_eq_devAt h hc ha a] with b hb
    obtain ⟨hb1, hb2, -⟩ := hb
    have h2 := ab_transition_sub_squareOf (mem_chartAt_domain (ha a))
    have h3 := ab_transition_sub_squareOf hb1
    rw [transition_self, ab_one, zero_sub, neg_inj] at h2
    rw [← transition_inv, ab_inv] at h3
    have h4 := congrArg ab hb2
    rw [ab_mul] at h4
    rw [h2, ← h4]
    linear_combination (norm := abel) h3
  exact ⟨ab (v a₀) - squareOf (f a₀), fun a => by
    rw [proj_dev _ (ha a), hconst.apply_eq_of_preconnectedSpace a a₀]⟩

/-- A smooth map that avoids the lattice on the lens agrees near it with one avoiding it
everywhere. -/
theorem exists_off_extension {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hoff : ∀ z ∈ lens, Off (f z)) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ G ∧ (∀ z, Off (G z)) ∧
      ∀ z ∈ lens, G =ᶠ[𝓝 z] f := by
  have hO : IsOpen {z | Off (f z)} := by
    have h1 : IsClosed (range latticePoint) :=
      (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real).isClosed_range
    convert! h1.isOpen_compl.preimage hf.continuous using 1
    ext z
    simp [Off, eq_comm]
  have h0 : (0 : ℝ × ℝ) ∈ lens := by norm_num [lens, lensHeight]
  obtain ⟨ε, hε, hsub⟩ := isCompact_lens.exists_thickening_subset_open hO hoff
  have hU : IsOpen (Metric.thickening ε lens) := Metric.isOpen_thickening
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, ℝ × ℝ) isCompact_lens.isClosed (t := Metric.thickening ε lens)
    (hU.interior_eq.symm ▸ Metric.self_subset_thickening hε lens)
  have hr : ∀ z, χ z • z ∈ Metric.thickening ε lens := fun z => by
    by_cases hz : z ∈ Metric.thickening ε lens
    · exact (convex_lens.thickening ε).smul_mem_of_zero_mem
        (Metric.self_subset_thickening hε lens h0) hz (hχI z)
    · simp only [hχ0 z hz, zero_smul]
      exact Metric.self_subset_thickening hε lens h0
  refine ⟨fun z => f (χ z • z),
    hf.comp ((contMDiff_iff_contDiff.1 χ.contMDiff).smul contDiff_id), fun z => hsub (hr z),
    fun z hz => ?_⟩
  filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with y hy
  rw [hy, one_smul]

namespace LiftedPair

variable {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ')

/-- The lift of the first curve. -/
def lift₁ (t : ℝ) : ℝ × ℝ :=
  dev (L.sheet₁ t) (γ t)

/-- The lift of the second curve. -/
def lift₂ (t : ℝ) : ℝ × ℝ :=
  dev (L.sheet₂ t) (γ' t)

/-- The first lift lies in the disc and is shifted by the first period. -/
theorem isEquivariantCurve_lift₁ : IsEquivariantCurve L.period₁ L.lift₁ := by
  refine ⟨continuous_dev_comp L.isSheet₁ L.closed₁.1 L.closed₁.2.2,
    fun t => dev_mem_disc _ (L.closed₁.2.2 t), fun t => ?_⟩
  obtain ⟨p, hp⟩ := L.closed₁.2.1
  rw [lift₁, lift₁, L.isSheet₁.apply_add_one L.closed₁, hp]
  exact dev_mul_add _ _ (L.closed₁.2.2 t) p

/-- The second lift lies in the disc and is shifted by the second period. -/
theorem isEquivariantCurve_lift₂ : IsEquivariantCurve L.period₂ L.lift₂ :=
  LiftedPair.isEquivariantCurve_lift₁ ⟨L.closed₂, L.closed₁, _, _, L.isSheet₂, L.isSheet₁⟩

/-- The first lift lies over the first curve. -/
theorem exists_proj_lift₁ : ∃ c : ℤ × ℤ, ∀ t, proj (L.lift₁ t) = γ t + latticePoint c :=
  exists_proj_dev_comp L.isSheet₁ L.closed₁.1 L.closed₁.2.2

/-- The second lift lies over the second curve. -/
theorem exists_proj_lift₂ : ∃ c : ℤ × ℤ, ∀ t, proj (L.lift₂ t) = γ' t + latticePoint c :=
  exists_proj_dev_comp L.isSheet₂ L.closed₂.1 L.closed₂.2.2

/-- The first lift is smooth with the curve. -/
theorem contDiff_lift₁ (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ L.lift₁ :=
  contDiff_iff_contDiffAt.2 fun _ =>
    contDiffAt_dev_comp L.isSheet₁ L.closed₁.1 L.closed₁.2.2 h.contDiffAt

/-- The second lift is smooth with the curve. -/
theorem contDiff_lift₂ (h : ContDiff ℝ ∞ γ') : ContDiff ℝ ∞ L.lift₂ :=
  LiftedPair.contDiff_lift₁ ⟨L.closed₂, L.closed₁, _, _, L.isSheet₂, L.isSheet₁⟩ h

/-- The projection carries the velocity of the first lift to that of the curve. -/
theorem deriv_lift₁ (h : ContDiff ℝ ∞ γ) (t : ℝ) :
    fderiv ℝ proj (L.lift₁ t) (deriv L.lift₁ t) = deriv γ t := by
  obtain ⟨c, hc⟩ := L.exists_proj_lift₁
  have h1 := ((exists_hasFDerivAt_proj (L.isEquivariantCurve_lift₁.2.1 t)).1.differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t ((L.contDiff_lift₁ h).differentiable (by simp) t).hasDerivAt
  rw [← h1.deriv, show proj ∘ L.lift₁ = fun t => γ t + latticePoint c from funext hc,
    deriv_add_const]

/-- The first lift of an immersed curve is immersed. -/
theorem deriv_lift₁_ne (h : ContDiff ℝ ∞ γ) {t : ℝ} (hd : deriv γ t ≠ 0) :
    deriv L.lift₁ t ≠ 0 := fun e => hd (by rw [← L.deriv_lift₁ h t, e, map_zero])

/-- The second lift of an immersed curve is immersed. -/
theorem deriv_lift₂_ne (h : ContDiff ℝ ∞ γ') {t : ℝ} (hd : deriv γ' t ≠ 0) :
    deriv L.lift₂ t ≠ 0 :=
  LiftedPair.deriv_lift₁_ne ⟨L.closed₂, L.closed₁, _, _, L.isSheet₂, L.isSheet₁⟩ h hd

/-- The crossings with label `g` are the meetings of the first line with the translate by `g` of
the second. -/
theorem mem_liftCrossings_iff {g : FreeGroup (Fin 2)} {x : ℝ × ℝ} :
    x ∈ L.liftCrossings g ↔ L.lift₁ x.1 = act g (L.lift₂ x.2) := by
  constructor
  · rintro ⟨⟨p, hp⟩, hg⟩
    rw [lift₁, lift₂, ← dev_mul_add g _ (L.closed₂.2.2 x.2) p, ← hp]
    congr 1
    rw [← hg, label, inv_mul_cancel_right]
  · intro e
    rw [lift₁, lift₂, ← dev_mul_add g _ (L.closed₂.2.2 x.2) 0,
      latticePoint_zero, add_zero] at e
    obtain ⟨e₁, e₂⟩ := dev_injective (L.closed₁.2.2 x.1) (L.closed₂.2.2 x.2) e
    exact ⟨⟨_, e₂⟩, by rw [label, e₁, mul_inv_cancel_right]⟩

/-- The two lines cross transversely if the curves do. -/
theorem cross_deriv_lift_ne (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ') (ht : IsTransverse γ γ')
    {g : FreeGroup (Fin 2)} {x : ℝ × ℝ} (hx : x ∈ L.liftCrossings g) :
    cross (deriv L.lift₁ x.1) (deriv (fun s => act g (L.lift₂ s)) x.2) ≠ 0 := by
  obtain ⟨p, hp⟩ := hx.1
  have e : L.lift₁ x.1 = act g (L.lift₂ x.2) := L.mem_liftCrossings_iff.1 hx
  obtain ⟨c, hc⟩ := L.exists_proj_lift₂
  have hd := L.isEquivariantCurve_lift₂.2.1 x.2
  have h1 : HasDerivAt (fun s => act g (L.lift₂ s))
      (deriv (fun s => act g (L.lift₂ s)) x.2) x.2 :=
    (((exists_hasFDerivAt_act g hd).1.comp x.2 (L.contDiff_lift₂ h').contDiffAt).differentiableAt
      (by simp)).hasDerivAt
  have hz : act g (L.lift₂ x.2) ∈ disc := act_mem_disc g hd
  have h2 := ((exists_hasFDerivAt_proj hz).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    x.2 h1
  have e2 : (proj ∘ fun s => act g (L.lift₂ s)) =
      fun s => γ' s + (latticePoint c + latticePoint (ab g)) := funext fun s => by
    rw [Function.comp_apply, proj_act g (L.isEquivariantCurve_lift₂.2.1 s), hc, add_assoc]
  rw [e2] at h2
  intro h0
  apply ht x.1 x.2 p hp
  rw [← L.deriv_lift₁ h x.1, ← deriv_add_const (f := γ') (latticePoint c + latticePoint (ab g)),
    h2.deriv, e, cross_map, h0, mul_zero]

/-- A bigon lifts to the disc, its sides on the first line and on the translate of the second by
the label of its ends. -/
theorem exists_lensLift_of_isBigon {s s' t t' : ℝ} (hb : IsBigon γ γ' s s' t t') :
    ∃ (F : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ), ContDiff ℝ ∞ F ∧ (∀ z, F z ∈ disc) ∧
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ φ (-1) = s ∧ φ 1 = s' ∧ ψ (-1) = t ∧ ψ 1 = t' ∧
      (∀ z ∈ lens, 0 < cross (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, F (u, -lensHeight u) = L.lift₁ (φ u) ∧
        F (u, lensHeight u) = act (L.label (s, t)) (L.lift₂ (ψ u)) := by
  obtain ⟨f, φ, ψ, p, hf, hφ, hψ, hφ₀, hφ₁, hψ₀, hψ₁, himm, hside⟩ := hb
  obtain ⟨G, hG, hGoff, hGf⟩ := exists_off_extension hf fun z hz => (himm z hz).2
  obtain ⟨v, hv⟩ := exists_isSheet hG.continuous hGoff
  set F₀ : ℝ × ℝ → ℝ × ℝ := fun z => dev (v z) (G z)
  have hF₀ : ContDiff ℝ ∞ F₀ := contDiff_iff_contDiffAt.2 fun z =>
    contDiffAt_dev_comp hv hG.continuous hGoff hG.contDiffAt
  have hmem : ∀ u ∈ Icc (-1 : ℝ) 1, (u, -lensHeight u) ∈ lens ∧ (u, lensHeight u) ∈ lens :=
    fun u hu => ⟨lowerPoint_mem_lens hu, upperPoint_mem_lens hu⟩
  set cl : ℝ → ℝ := fun u => (Set.projIcc (-1 : ℝ) 1 (by norm_num) u : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclI : ∀ u, cl u ∈ Icc (-1 : ℝ) 1 := fun u => (Set.projIcc _ _ _ u).2
  have hfix : ∀ u ∈ Icc (-1 : ℝ) 1, cl u = u := fun u hu => by
    simp [cl, Set.projIcc_of_mem _ hu]
  have hh : Continuous lensHeight := by
    unfold lensHeight
    fun_prop
  have hlow : IsSheet (fun u => γ (φ (cl u))) fun u => v (cl u, -lensHeight (cl u)) := by
    rw [show (fun u => γ (φ (cl u))) = fun u => G (cl u, -lensHeight (cl u)) from funext fun u => by
      rw [(hGf _ (hmem _ (hclI u)).1).eq_of_nhds, (hside _ (hclI u)).1]]
    exact hv.comp (hcl.prodMk (hh.comp hcl).neg)
  have hupp : IsSheet (fun u => γ' (ψ (cl u)) + latticePoint p)
      fun u => v (cl u, lensHeight (cl u)) := by
    rw [show (fun u => γ' (ψ (cl u)) + latticePoint p) = fun u => G (cl u, lensHeight (cl u)) from
      funext fun u => by rw [(hGf _ (hmem _ (hclI u)).2).eq_of_nhds, (hside _ (hclI u)).2]]
    exact hv.comp (hcl.prodMk (hh.comp hcl))
  set a := v (-1, 0) * (L.sheet₁ s)⁻¹
  have ea : ∀ u ∈ Icc (-1 : ℝ) 1, v (u, -lensHeight u) = a * L.sheet₁ (φ u) := fun u hu => by
    have h := (L.isSheet₁.comp (hφ.continuous.comp hcl)).mul_inv_eq hlow (q := 0)
      (fun w => by simp) (fun w => L.closed₁.2.2 _) u (-1)
    simp only [Function.comp_apply] at h
    rw [hfix (-1) (by simp), hfix u hu, hφ₀, show lensHeight (-1) = 0 by simp [lensHeight],
      neg_zero] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  have eb : ∀ u ∈ Icc (-1 : ℝ) 1, v (u, lensHeight u) =
      a * L.label (s, t) * L.sheet₂ (ψ u) := fun u hu => by
    have h := (isSheet_add_latticePoint (L.isSheet₂.comp (hψ.continuous.comp hcl)) p).mul_inv_eq
      hupp (q := 0) (fun w => by simp) (fun w q hq => L.closed₂.2.2 (ψ (cl w)) (q - p) (by
        rw [sub_eq_add_neg, PuncturedTorus.latticePoint_add, PuncturedTorus.latticePoint_neg, ← hq]
        abel)) u (-1)
    simp only [Function.comp_apply] at h
    rw [hfix (-1) (by simp), hfix u hu, hψ₀, show lensHeight (-1) = 0 by simp [lensHeight]] at h
    have h' := mul_inv_eq_iff_eq_mul.1 h
    rw [h']
    simp only [a, label]
    group
  refine ⟨fun z => act a⁻¹ (F₀ z), φ, ψ, contDiff_iff_contDiffAt.2 fun z =>
      ContDiffAt.comp (g := act a⁻¹) (f := F₀) z
        (exists_hasFDerivAt_act a⁻¹ (dev_mem_disc _ (hGoff z))).1 hF₀.contDiffAt,
    fun z => act_mem_disc _ (dev_mem_disc _ (hGoff z)), hφ, hψ, hφ₀, hφ₁, hψ₀, hψ₁,
    fun z hz => ?_, fun u hu => ⟨?_, ?_⟩⟩
  · have hd : F₀ z ∈ disc := dev_mem_disc _ (hGoff z)
    obtain ⟨hsm, A, hA, hApos⟩ := exists_hasFDerivAt_act a⁻¹ hd
    rw [show (fun z => act a⁻¹ (F₀ z)) = act a⁻¹ ∘ F₀ from rfl,
      cross_fderiv_comp hA.differentiableAt (hF₀.differentiable (by simp) z), hA.fderiv]
    refine mul_pos hApos ?_
    obtain ⟨c, hc⟩ := exists_proj_dev_comp hv hG.continuous hGoff
    obtain ⟨hp, B, hB, hBpos⟩ := exists_hasFDerivAt_proj hd
    have h1 := (himm z hz).1
    rw [← (hGf z hz).fderiv_eq, ← fderiv_add_const (f := G) (latticePoint c),
      show (fun y => G y + latticePoint c) = proj ∘ F₀ from funext fun y => (hc y).symm,
      cross_fderiv_comp hB.differentiableAt (hF₀.differentiable (by simp) z), hB.fderiv] at h1
    exact pos_of_mul_pos_right h1 hBpos.le
  · have hG1 : G (u, -lensHeight u) = γ (φ u) :=
      (hGf _ (hmem u hu).1).eq_of_nhds.trans (hside u hu).1
    simp only [F₀, hG1, ea u hu]
    have := dev_mul_add a (L.sheet₁ (φ u)) (L.closed₁.2.2 (φ u)) 0
    rw [latticePoint_zero, add_zero] at this
    rw [this, ← act_mul _ _ (dev_mem_disc _ (L.closed₁.2.2 _)), inv_mul_cancel, act_one]
    rfl
  · have hG1 : G (u, lensHeight u) = γ' (ψ u) + latticePoint p :=
      (hGf _ (hmem u hu).2).eq_of_nhds.trans (hside u hu).2
    simp only [F₀, hG1, eb u hu]
    rw [dev_mul_add _ _ (L.closed₂.2.2 (ψ u)) p,
      ← act_mul _ _ (dev_mem_disc _ (L.closed₂.2.2 _)), inv_mul_cancel_left]
    rfl

/-- An immersed lens in the disc with sides on the first line and a translate of the second is a
bigon. -/
theorem isBigon_of_lensLift {g : FreeGroup (Fin 2)} {F : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFd : ∀ z, F z ∈ disc) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (himm : ∀ z ∈ lens, 0 < cross (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)))
    (hside : ∀ u ∈ Icc (-1 : ℝ) 1, F (u, -lensHeight u) = L.lift₁ (φ u) ∧
      F (u, lensHeight u) = act g (L.lift₂ (ψ u))) :
    IsBigon γ γ' (φ (-1)) (φ 1) (ψ (-1)) (ψ 1) := by
  obtain ⟨c₁, h₁⟩ := L.exists_proj_lift₁
  obtain ⟨c₂, h₂⟩ := L.exists_proj_lift₂
  refine ⟨fun z => proj (F z) + latticePoint (-c₁), φ, ψ, c₂ + ab g - c₁, ?_, hφ, hψ, rfl, rfl,
    rfl, rfl, fun z hz => ⟨?_, fun q hq => ?_⟩, fun u hu => ⟨?_, ?_⟩⟩
  · exact (contDiff_iff_contDiffAt.2 fun z =>
      (exists_hasFDerivAt_proj (hFd z)).1.comp z hF.contDiffAt).add contDiff_const
  · obtain ⟨-, B, hB, hBpos⟩ := exists_hasFDerivAt_proj (hFd z)
    rw [fderiv_add_const, show (fun z => proj (F z)) = proj ∘ F from rfl,
      cross_fderiv_comp hB.differentiableAt (hF.differentiable (by simp) z), hB.fderiv]
    exact mul_pos hBpos (himm z hz)
  · refine off_proj (hFd z) (q + c₁) ?_
    simp only [PuncturedTorus.latticePoint_neg] at hq
    rw [PuncturedTorus.latticePoint_add, ← hq]
    abel
  · simp only [(hside u hu).1, h₁, PuncturedTorus.latticePoint_neg]
    abel
  · simp only [(hside u hu).2, proj_act g (L.isEquivariantCurve_lift₂.2.1 (ψ u)), h₂]
    rw [sub_eq_add_neg, PuncturedTorus.latticePoint_add, PuncturedTorus.latticePoint_add]
    abel

end LiftedPair

end BorderedFloer.CurveFloer
