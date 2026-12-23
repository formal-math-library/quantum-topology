import Canon.CobordismLow.Structured.Proofs.Generic.Incidence

/-!
# Incidences of pieces of any dimension moved through a feature

A piece is an open set of a coordinate space of some dimension, mapped to the times and, by a
feature, to a normed space in which perturbations of the times take arbitrary values and
derivatives at finitely many points.  A system of equations that is affine in these jets at
several points of distinct features, with more equations than unknowns, has no solution for
almost all apices of cones of perturbations.  So the critical points of the times on lines have
values with empty interior and the fibres have finitely many degenerate features.

## Main results

* `CobordismSingularities.Generic.dimH_jetSystem_lt`: overdetermined systems in the jets.
-/

open Set Module
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Generic

variable {K : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ev : (Fin K → ℝ) →ₗ[ℝ] E → F}

variable (ev) in
/-- The value and the derivative of a perturbation at a point. -/
def jet (b : Fin K → ℝ) (e : E) : F × (E →L[ℝ] F) := (ev b e, fderiv ℝ (ev b) e)

section

variable (hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × E => ev z.1 z.2)
include hev

/-- Each perturbation is differentiable. -/
theorem differentiableAt_perturbation (b : Fin K → ℝ) (e : E) : DifferentiableAt ℝ (ev b) e :=
  ((hev.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt

/-- The jet at a point is linear in the perturbation. -/
theorem jet_combination (θ θ' : ℝ) (b b' : Fin K → ℝ) (e : E) :
    jet ev (θ • b + θ' • b') e = θ • jet ev b e + θ' • jet ev b' e := by
  refine Prod.ext ?_ ?_
  · simp [jet, map_add, map_smul]
  · simp only [jet, map_add, map_smul, Prod.smul_snd, Prod.snd_add]
    rw [fderiv_add ((differentiableAt_perturbation hev b e).const_smul θ)
      ((differentiableAt_perturbation hev b' e).const_smul θ'),
      fderiv_const_smul (differentiableAt_perturbation hev b e),
      fderiv_const_smul (differentiableAt_perturbation hev b' e)]

/-- The jet is continuously differentiable in the perturbation and the point. -/
theorem contDiffAt_jet {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Z → Fin K → ℝ}
    {e : Z → E} {z : Z} (hb : ContDiffAt ℝ 1 b z) (he : ContDiffAt ℝ 1 e z) :
    ContDiffAt ℝ 1 (fun z => jet ev (b z) (e z)) z := by
  have h : ContDiff ℝ 1 fun q : (Fin K → ℝ) × E => fderiv ℝ (ev q.1) q.2 :=
    ContDiff.fderiv (f := fun q : (Fin K → ℝ) × E => ev q.1) (n := 1) (m := ∞)
      (hev.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (WithTop.coe_le_coe.2 le_top)
  exact ((hev.of_le (by simp)).contDiffAt.comp z (hb.prodMk he)).prodMk
    (h.contDiffAt.comp z (hb.prodMk he))

end

/-- The equations at one point of an incidence: unknowns in `Z` besides the shared ones in `Y`, a
feature of the point, and an affine map of the jet of the perturbation at the feature. -/
structure PointEquations (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Y Z W : Type) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] where
  /-- Where the unknowns may lie. -/
  domain : Set Z
  /-- The feature of the point. -/
  feature : Z → E
  /-- The part without the perturbation. -/
  base : Y × Z → W
  /-- The linear part in the jet. -/
  response : Z → (F × (E →L[ℝ] F)) →ₗ[ℝ] W
  contDiffAt_feature : ∀ z ∈ domain, ContDiffAt ℝ 1 feature z
  contDiffAt_base : ∀ y, ∀ z ∈ domain, ContDiffAt ℝ 1 base (y, z)
  contDiffAt_response : ∀ z ∈ domain, ∀ j,
    ContDiffAt ℝ 1 (fun q : Z × (F × (E →L[ℝ] F)) => response q.1 q.2) (z, j)
  surjective_response : ∀ z ∈ domain, Function.Surjective (response z)

variable {L : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {J : Type} [Fintype J]

section

variable {Z W : Fin L → Type} [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]

variable (ev) in
/-- The system of the equations at the points, in the perturbation at a point of a cone. -/
def jetSystem (S : ∀ a, PointEquations E F Y (Z a) (W a)) (g : (J → ℝ) → Fin K → ℝ)
    (q : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z a)) (a : Fin L) : W a :=
  (S a).base (q.2.1, q.2.2.2 a) + (S a).response (q.2.2.2 a)
    (jet ev (q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1) ((S a).feature (q.2.2.2 a)))

end

/-- **Apices with a solution of an overdetermined system in the jets form a small set.** -/
theorem dimH_jetSystem_lt
    (hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × E => ev z.1 z.2)
    (hjets : ∀ x : Fin L → E, Function.Injective x → ∀ (v : Fin L → F) (T : Fin L → E →L[ℝ] F),
      ∃ p, ∀ a, ev p (x a) = v a ∧ HasFDerivAt (ev p) (T a) (x a))
    (hK : 0 < K) {g : (J → ℝ) → Fin K → ℝ} (hg : ContDiff ℝ 1 g) {ι : Type} [Countable ι]
    {Z W : ι → Fin L → Type} [∀ s a, NormedAddCommGroup (Z s a)] [∀ s a, NormedSpace ℝ (Z s a)]
    [∀ s a, FiniteDimensional ℝ (Z s a)] [∀ s a, NormedAddCommGroup (W s a)]
    [∀ s a, NormedSpace ℝ (W s a)] [∀ s a, FiniteDimensional ℝ (W s a)]
    (S : ∀ s a, PointEquations E F Y (Z s a) (W s a))
    (hdim : ∀ s, finrank ℝ Y + (Fintype.card J + 1) + ∑ a, finrank ℝ (Z s a) <
      ∑ a, finrank ℝ (W s a)) :
    dimH {p : Fin K → ℝ | ∃ (s : ι) (y : Y) (w : J → ℝ) (θ : ℝ) (z : ∀ a, Z s a),
      θ ≠ 0 ∧ (∀ a, z a ∈ (S s a).domain) ∧ Function.Injective (fun a => (S s a).feature (z a)) ∧
      ∀ a, (S s a).base (y, z a) + (S s a).response (z a)
        (jet ev (θ • p + (1 - θ) • g w) ((S s a).feature (z a))) = 0} < K := by
  refine CobordismLow.Incidence.dimH_exceptional_lt hK (fun s => jetSystem ev (S s) g)
    (fun s => {q | q.2.2.1.2 ≠ 0 ∧ (∀ a, q.2.2.2 a ∈ (S s a).domain) ∧
      Function.Injective fun a => (S s a).feature (q.2.2.2 a)}) (fun s => ?_) ?_ ?_
  · simpa [Module.finrank_prod, Module.finrank_pi_fintype, add_assoc] using hdim s
  · rintro s ⟨p, y, ⟨w, θ⟩, z⟩ ⟨hθ, hz, hinj⟩ -
    let q₀ : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z s a) := (p, y, (w, θ), z)
    have hΦ : ContDiffAt ℝ 1 (jetSystem ev (S s) g) q₀ := contDiffAt_pi.2 fun a => by
      have hza : ContDiffAt ℝ 1
          (fun q : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z s a) => q.2.2.2 a) q₀ :=
        contDiffAt_pi.1 (by fun_prop : ContDiffAt ℝ 1
          (fun q : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z s a) => q.2.2.2) q₀) a
      have hb : ContDiffAt ℝ 1
          (fun q : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z s a) =>
            q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1) q₀ :=
        ContDiff.contDiffAt (by fun_prop)
      have hy : ContDiffAt ℝ 1
          (fun q : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z s a) => q.2.1) q₀ := by
        fun_prop
      have hbase : ContDiffAt ℝ 1
          (fun q : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z s a) =>
            (S s a).base (q.2.1, q.2.2.2 a)) q₀ :=
        ((S s a).contDiffAt_base y (z a) (hz a)).comp q₀ (hy.prodMk hza)
      have hresp : ContDiffAt ℝ 1
          (fun q : (Fin K → ℝ) × Y × ((J → ℝ) × ℝ) × ((a : Fin L) → Z s a) =>
            (S s a).response (q.2.2.2 a)
              (jet ev (q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1)
                ((S s a).feature (q.2.2.2 a)))) q₀ := by
        have hfeat := ((S s a).contDiffAt_feature (z a) (hz a)).comp q₀ hza
        exact ContDiffAt.comp
          (g := fun r : Z s a × (F × (E →L[ℝ] F)) => (S s a).response r.1 r.2) q₀
          ((S s a).contDiffAt_response (z a) (hz a) _) (hza.prodMk (contDiffAt_jet hev hb hfeat))
      exact hbase.add hresp
    -- the linear dependence on the apex
    let D : (Fin K → ℝ) →ₗ[ℝ] ((a : Fin L) → W s a) :=
      { toFun := fun δ a => θ • (S s a).response (z a) (jet ev δ ((S s a).feature (z a)))
        map_add' := fun δ δ' => funext fun a => by
          have h := jet_combination hev 1 1 δ δ' ((S s a).feature (z a))
          simp only [one_smul] at h
          simp [h, smul_add]
        map_smul' := fun c δ => funext fun a => by
          have h := jet_combination hev c 0 δ 0 ((S s a).feature (z a))
          simp only [zero_smul, add_zero] at h
          simp [h, smul_comm θ c] }
    refine ⟨hΦ, CobordismLow.Incidence.surjective_fderiv_inl (hΦ.differentiableAt one_ne_zero) D
      (fun δ => funext fun a => ?_) fun t => ?_⟩
    · simp only [jetSystem, D, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rw [jet_combination hev, jet_combination hev θ (1 - θ) 0]
      have h0 := jet_combination hev (0 : ℝ) 0 0 0 ((S s a).feature (z a))
      simp only [zero_smul, add_zero] at h0
      simp [h0]
      abel
    · choose j hj using fun a => (S s a).surjective_response (z a) (hz a) (θ⁻¹ • t a)
      obtain ⟨δ, hδ⟩ := hjets _ hinj (fun a => (j a).1) fun a => (j a).2
      refine ⟨δ, funext fun a => ?_⟩
      have hja : jet ev δ ((S s a).feature (z a)) = j a :=
        Prod.ext (hδ a).1 (hδ a).2.fderiv
      simp [D, hja, hj a, smul_smul, mul_inv_cancel₀ hθ]
  · rintro p ⟨s, y, w, θ, z, hθ, hz, hinj, h⟩
    exact ⟨s, (y, (w, θ), z), ⟨hθ, hz, hinj⟩, funext h⟩

end CobordismSingularities.Generic
