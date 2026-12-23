/-
The exterior part of the gluing as the image of a field of the exterior under a surgery map.
-/
import Canon.Lemmas.EulerStructure.TubeGluing
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Knot.TubePreserves

/-!
# The exterior part is a push-forward

Along a directed tube the map of the surgery carries radial vectors to radial vectors.  So a field
of the exterior which turns from the inward radial vector to the pull-back of the field `v`
between the radii `3 / 2` and `7 / 4` is carried to `Knot.Tube.outerField` of `v`.

## Main results

* `Knot.Tube.mfderiv_directed_radial`
* `Knot.Tube.outerField_eq_mfderiv`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold3.IsChargeStructure

noncomputable section

namespace Knot.Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y} {K : Link (𝓡 3) Y n} {T' : Tube K}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The velocity of a ray of a disc. -/
theorem mfderiv_ray {f : ℝ × ℂ → Y} {t r : ℝ} {E : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (t, (r : ℂ) * E)) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun ρ : ℝ => f (t, (ρ : ℂ) * E)) r 1 :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (t, (r : ℂ) * E) (0, E) := by
  have hg : HasDerivAt (fun ρ : ℝ => ((t, (ρ : ℂ) * E) : ℝ × ℂ)) (0, E) r := by
    simpa using (hasDerivAt_const r t).prodMk ((hasDerivAt_id r).ofReal_comp.mul_const E)
  have h := congrArg (fun D => D (1 : ℝ))
    (mfderiv_comp r (g := f) (f := fun ρ : ℝ => ((t, (ρ : ℂ) * E) : ℝ × ℂ)) hf
      hg.differentiableAt.mdifferentiableAt)
  refine h.trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f _
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun ρ : ℝ => ((t, (ρ : ℂ) * E) : ℝ × ℂ)) r 1) = _
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (t, (r : ℂ) * E)) ?_
  simp [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  exact one_smul ℝ ((0 : ℝ), E)

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem mfderiv_prod_eq_model {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (f : ℝ × ℂ → X) (x v : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f x v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x v := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A point off the core of a tube is carried to the directed tube at the same radius, and the
radial vectors correspond. -/
theorem mfderiv_directed_radial (hd : IsDirectedTube T φ T')
    (hφ : ∀ y ∈ L.complement, MDifferentiableAt (𝓡 3) (𝓡 3) φ y) (i : Fin n) (p : ℝ × ℂ)
    (hp : p.2 ≠ 0) :
    ∃ q : ℝ × ℂ, ‖q.2‖ = ‖p.2‖ ∧ φ (T i p) = T' i q ∧
      ∀ b : ℝ, (mfderiv (𝓡 3) (𝓡 3) φ (T i p)
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (0, (b : ℂ) * p.2)) :
            EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' i) q (0, (b : ℂ) * q.2) := by
  obtain ⟨s, hs⟩ := hd
  obtain ⟨t, z⟩ := p
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hp
  set a := Complex.arg z
  set E := Complex.exp ((a : ℂ) * Complex.I) with hE
  have hz : z = (r : ℂ) * E := (Complex.norm_mul_exp_arg_mul_I z).symm
  set θ := -t - (s i : ℝ) * a with hθ
  set E' := Complex.exp ((θ : ℂ) * Complex.I) with hE'
  have hray : ∀ ρ : ℝ, 0 < ρ → φ (T i (t, (ρ : ℂ) * E)) = T' i (a, (ρ : ℂ) * E') := by
    intro ρ hρ
    have e : ∀ b : ℝ, Complex.exp ((Real.log ρ : ℂ) + (b : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp ((b : ℂ) * Complex.I) := fun b => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    have h := hs i a (Real.log ρ) θ
    rw [e, e, show -θ - (s i : ℝ) * a = t by rw [hθ]; ring] at h
    exact h.symm
  refine ⟨(a, (r : ℂ) * E'), ?_, by rw [hz]; exact hray r hr0, fun b => ?_⟩
  · show ‖(r : ℂ) * E'‖ = r
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hmem : T i (t, (r : ℂ) * E) ∈ L.complement := T.mem_complement i t (hz ▸ hp)
  have hTd := (T.contMDiff_self i).mdifferentiableAt (x := (t, (r : ℂ) * E)) (by simp)
  have hT'd := (T'.contMDiff_self i).mdifferentiableAt (x := (a, (r : ℂ) * E')) (by simp)
  have hev : (fun ρ : ℝ => φ (T i (t, (ρ : ℂ) * E))) =ᶠ[𝓝 r]
      fun ρ : ℝ => T' i (a, (ρ : ℂ) * E') :=
    (eventually_gt_nhds hr0).mono hray
  have key : (mfderiv (𝓡 3) (𝓡 3) φ (T i (t, (r : ℂ) * E))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, (r : ℂ) * E) (0, E)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (a, (r : ℂ) * E') (0, E') := by
    have h1 := mfderiv_ray (f := φ ∘ T i) ((hφ _ hmem).comp _ hTd)
    have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun ρ : ℝ => (φ ∘ T i) (t, (ρ : ℂ) * E)) r 1 :
        EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun ρ : ℝ => T' i (a, (ρ : ℂ) * E')) r 1 := by
      exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1)
        (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
    have h3 := congrArg (fun D => D ((0, E) : ℝ × ℂ))
      (mfderiv_comp (I := 𝓘(ℝ, ℝ × ℂ)) (t, (r : ℂ) * E) (hφ _ hmem) hTd)
    exact h3.symm.trans (h1.symm.trans (h2.trans (mfderiv_ray hT'd)))
  have e : ∀ G : ℂ, ((0 : ℝ), (b : ℂ) * ((r : ℂ) * G)) = (b * r) • ((0 : ℝ), G) := fun G =>
    Prod.ext (by simp) (by
      show (b : ℂ) * ((r : ℂ) * G) = (b * r) • G
      rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc])
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) φ (T i (t, (r : ℂ) * E))
  let P : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, (r : ℂ) * E)
  let Q : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (a, (r : ℂ) * E')
  rw [hz]
  refine (congrArg D (mfderiv_prod_eq_model (T i) (t, (r : ℂ) * E) _)).trans
    (Eq.trans ?_ (mfderiv_prod_eq_model (T' i) (a, (r : ℂ) * E') _).symm)
  show D (P (0, (b : ℂ) * ((r : ℂ) * E))) = Q (0, (b : ℂ) * ((r : ℂ) * E'))
  rw [e E, e E', map_smul, map_smul, map_smul, show D (P (0, E)) = Q (0, E') from key]

variable {A B : Fin n → ℝ} {v : ∀ x : Y, TangentSpace (𝓡 3) x}
  {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The exterior part of the gluing is the image of the exterior field, for a map which carries the
tubes off their cores to the tubes of the new solid tori and radial vectors to radial vectors. -/
theorem outerField_eq_mfderiv_of_radial
    (hinj : InjOn φ (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (hrad : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ∃ q : ℝ × ℂ, ‖q.2‖ = ‖p.2‖ ∧ φ (T i p) = T' i q ∧
      ∀ b : ℝ, (mfderiv (𝓡 3) (𝓡 3) φ (T i p)
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (0, (b : ℂ) * p.2)) :
            EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' i) q (0, (b : ℂ) * q.2))
    (hsurj : ∀ i (q : ℝ × ℂ), q.2 ≠ 0 → ∃ p : ℝ × ℂ, ‖p.2‖ = ‖q.2‖ ∧ φ (T i p) = T' i q)
    (hcore : ∀ i t, T' i (t, 0) ∉
      φ '' (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → v (T' i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' i) p (-A i, (B i : ℂ) * Complex.I * p.2))
    (hu : ∀ y ∈ T.exterior, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → T i p ≠ y) →
      (mfderiv (𝓡 3) (𝓡 3) φ y (u y) : EuclideanSpace ℝ (Fin 3)) = v (φ y))
    (hu' : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
      (mfderiv (𝓡 3) (𝓡 3) φ (T i p) (u (T i p)) : EuclideanSpace ℝ (Fin 3)) =
        turnCut ‖p.2‖ • (show EuclideanSpace ℝ (Fin 3) from v (φ (T i p))) +
          (1 - turnCut ‖p.2‖) • (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) φ (T i p)
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p
              (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2))))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ T.exterior) :
    (T'.outerField A B v (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (u y) := by
  have hyc : y ∈ L.complement := T.exterior_subset_coe_complement hy
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ T i p = y
  · obtain ⟨i, p, hp2, rfl⟩ := h
    have hp1 : 1 ≤ ‖p.2‖ := by
      by_contra hlt
      exact hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 hlt)⟩, rfl⟩)
    obtain ⟨q, hq, e, hrad⟩ := hrad i p (norm_pos_iff.1 (lt_of_lt_of_le one_pos hp1))
    rw [hu' i p hp1 hp2, hrad, e, hvT i q (hq ▸ hp2), outerField,
      T'.profileField_apply i q (hq ▸ hp2), ← hq]
    have e1 : profileVec (turnedProfile A B outerProfile i) q =
        turnCut ‖q.2‖ • ((-A i, (B i : ℂ) * Complex.I * q.2) : ℝ × ℂ) +
          (1 - turnCut ‖q.2‖) • ((0 : ℝ), ((-1 / ‖q.2‖ : ℝ) : ℂ) * q.2) := by
      refine Prod.ext ?_ ?_
      · simp [profileVec, turnedProfile, outerProfile]
      · simp [profileVec, turnedProfile, outerProfile, max_eq_left (hq.symm ▸ hp1 : 1 ≤ ‖q.2‖),
          Complex.real_smul]
        ring
    rw [e1]
    let Q : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' i) q
    show Q _ = turnCut ‖q.2‖ • Q _ + (1 - turnCut ‖q.2‖) • Q _
    rw [map_add, map_smul, map_smul]
  · simp only [not_exists, not_and] at h
    rw [hu y hy h, outerField]
    refine T'.profileField_of_forall_ne fun i q hq e => ?_
    by_cases hw : q.2 = 0
    · exact hcore i q.1 ⟨y, hyc, by rw [← e, show q = (q.1, 0) from Prod.ext rfl hw]⟩
    obtain ⟨p, hp, hpq⟩ := hsurj i q hw
    have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (hp.symm ▸ norm_pos_iff.2 hw)
    exact h i p (hp.symm ▸ hq) (hinj (T.mem_complement i p.1 hp0) hyc (hpq.trans e))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- **The exterior part of the gluing is the image of the exterior field.** -/
theorem outerField_eq_mfderiv (hd : IsDirectedTube T φ T')
    (hinj : InjOn φ (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (hφ : ∀ y ∈ L.complement, MDifferentiableAt (𝓡 3) (𝓡 3) φ y)
    (hcore : ∀ i t, T' i (t, 0) ∉
      φ '' (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → v (T' i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' i) p (-A i, (B i : ℂ) * Complex.I * p.2))
    (hu : ∀ y ∈ T.exterior, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → T i p ≠ y) →
      (mfderiv (𝓡 3) (𝓡 3) φ y (u y) : EuclideanSpace ℝ (Fin 3)) = v (φ y))
    (hu' : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
      (mfderiv (𝓡 3) (𝓡 3) φ (T i p) (u (T i p)) : EuclideanSpace ℝ (Fin 3)) =
        turnCut ‖p.2‖ • (show EuclideanSpace ℝ (Fin 3) from v (φ (T i p))) +
          (1 - turnCut ‖p.2‖) • (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) φ (T i p)
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p
              (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2))))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ T.exterior) :
    (T'.outerField A B v (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (u y) := by
  refine outerField_eq_mfderiv_of_radial hinj (mfderiv_directed_radial hd hφ) (fun i q hw => ?_)
    hcore hvT hu hu' hy
  obtain ⟨s, hs⟩ := hd
  have hE := hs i q.1 (Real.log ‖q.2‖) (Complex.arg q.2)
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
    Complex.norm_mul_exp_arg_mul_I] at hE
  refine ⟨_, ?_, hE.symm⟩
  simp [Complex.norm_exp, Real.exp_log (norm_pos_iff.2 hw)]

end Knot.Tube

end
