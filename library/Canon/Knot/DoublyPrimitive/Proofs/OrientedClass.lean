/-
The oriented lens space of a surgery that is homeomorphic to a lens space.
-/
import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.ProjectionConj
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Canon.Manifold3.OrientedLensSpace
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# The oriented lens space of a surgery

If an oriented surgery `(M, oM)` on a knot of the sphere is homeomorphic to `L(p, a)`, then
`(M, oM)` is the oriented lens space `L(p, q)` for `q = ± a`, by a projection in which a loop
keeps the exponent that the homeomorphism gives it: homeomorphisms of closed three-manifolds are
homotopic to diffeomorphisms, and conjugation of the second coordinate changes `q` to `-q` and
keeps exponents.

## Main results

* `FloerLinks.Greene.exists_projection_of_homeomorph`: the projection, with the exponent.
* `FloerLinks.Greene.exists_homeomorphPreserves_of_isOrientedLensSpace`: two oriented lens
  spaces of congruent parameters are orientation-preservingly homeomorphic.
* `FloerLinks.Greene.exists_homeomorphPreserves_of_exponent`: a loop whose exponent `k` obeys
  `q k² ≡ -1` in every oriented projection tells which oriented lens space the surgery is.
-/

open Metric Set Topology
open scoped Manifold ContDiff Real

noncomputable section

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

namespace FloerLinks.Greene

open Manifold3 Manifold3.ComplexSphere

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
  finrank_real_complexPlane_eq_three_add_one

variable {X : Type*} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} {p : ℕ} {q : ℤ} {γ : ℝ → X}

/-- A loop keeps its exponent under a map of the target. -/
theorem HasExponent.map {Y : Type*} (g : X → Y) {k : ℤ} (h : HasExponent f p q γ k) :
    HasExponent (g ∘ f) p q (g ∘ γ) k := by
  obtain ⟨Γ, hΓ, he⟩ := h
  exact ⟨Γ, fun t ht => congrArg g (hΓ t ht), he⟩

/-- Conjugation of the second coordinate keeps the exponent and negates the second parameter. -/
theorem HasExponent.comp_conjSnd {k : ℤ} (h : HasExponent f p q γ k) :
    HasExponent (f ∘ conjSnd) p (-q) γ k := by
  obtain ⟨Γ, hΓ, he⟩ := h
  refine ⟨(⟨conjSnd, conjSnd.continuous⟩ : C(_, _)).comp Γ, fun t ht => by
    simpa using hΓ t ht, ?_⟩
  show conjSnd (Γ (2 * π)) = rot _ _ (conjSnd (Γ 0))
  rw [he]
  refine ComplexSphere.ext (by simp) ?_
  rw [rot_one, conjSnd_one, conjSnd_one, rot_one, map_mul, ← Circle.coe_inv_eq_conj, ← zpow_neg,
    neg_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **A surgery on a knot that is homeomorphic to `L(p, a)` is the oriented lens space
`L(p, ± a)`**, and a loop keeps its exponent. -/
theorem exists_projection_of_homeomorph
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {u v : Fin 1 → ℤ}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T u v oM) {p : ℕ} {a : ℤ}
    (hp : 0 < p) (ha : IsCoprime (p : ℤ) a) (e : M ≃ₜ LensSpace p a) {γ : ℝ → M}
    (hγ : Continuous γ) (hper : γ (2 * π) = γ 0) {k : ℤ}
    (hk : HasExponent (LensSpace.mk p a) p a (fun t => e (γ t)) k) :
    ∃ (q : ℤ) (π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M), (q = a ∨ q = -a) ∧
      IsLensSpaceProjection (𝓡 3) p q (π' ∘ complexCoordinates) ∧
        (Manifold.sphereOrientation 3).Preserves oM π' ∧
          HasExponent (π' ∘ complexCoordinates) p q γ k := by
  obtain ⟨cs, hcsM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp a ha
  let _ := cs
  have := hcsM
  have hmk : IsLensSpaceProjection (𝓡 3) p a (LensSpace.mk p a) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  have : T2Space (LensSpace p a) := hmk.t2Space hp
  obtain ⟨oL, hoL⟩ := hmk.exists_orientation
  obtain ⟨M₀, hc, α, hα⟩ := Knot.exists_closedOrientedManifold_copy_of_surgery hM
  obtain ⟨Φ, -, hΦ⟩ := SmoothUniqueness.exists_diffeomorph_eqOn_homotopic
    (α.toHomeomorph.trans e) isClosed_empty (empty_subset _)
  set ψ := α.symm.trans Φ
  -- the exponent, read through the diffeomorphism
  have hkψ : HasExponent (LensSpace.mk p a) p a (fun t => ψ (γ t)) k := by
    have hfib := hmk.eq_iff_exists_zpow
    obtain ⟨l, hl⟩ := exists_hasExponent hmk.isQuotientMap hp ha hfib
      (γ := fun t => ψ (γ t)) (ψ.continuous.comp hγ) (congrArg ψ hper)
    refine hl.congr ?_
    obtain ⟨F⟩ := hΦ
    refine HasExponent.modEq_of_homotopy hmk.isQuotientMap hp ha hfib
      (fun x => F (x.1, α.symm (γ x.2))) (F.continuous.comp
        (continuous_fst.prodMk (α.symm.continuous.comp (hγ.comp continuous_snd))))
      (fun s => by simp only [hper]) ?_ ?_
    · have e0 : (fun t => F (0, α.symm (γ t))) = fun t => ψ (γ t) := funext fun t =>
        F.apply_zero _
      rwa [e0]
    · have e1 : (fun t => F (1, α.symm (γ t))) = fun t => e (γ t) := funext fun t =>
        (F.apply_one _).trans (congrArg e (α.apply_symm_apply (γ t)))
      rwa [e1]
  -- both orientations of the lens space are oriented lens spaces
  have hMd : ∀ {o' : Manifold.Orientation (𝓡 3) (LensSpace p a)},
      M₀.orientation.Preserves o' Φ → oM.Preserves o' ψ := fun h =>
    hα.diffeomorph_symm.diffeomorph_trans h
  have hcc : complexCoordinates = ⇑coordSphere := funext fun _ => Subtype.ext rfl
  have hππ : (LensSpace.mk p a ∘ coordSphere.symm) ∘ coordSphere = LensSpace.mk p a :=
    funext fun x => congrArg (LensSpace.mk p a) (coordSphere.toEquiv.symm_apply_apply x)
  have hfinish : ∀ {q : ℤ} {o' : Manifold.Orientation (𝓡 3) (LensSpace p a)}
      {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → LensSpace p a},
      M₀.orientation.Preserves o' Φ → IsLensSpaceProjection (𝓡 3) p q (g ∘ coordSphere) →
      (Manifold.sphereOrientation 3).Preserves o' g →
      HasExponent (g ∘ coordSphere) p q (fun t => ψ (γ t)) k →
      ∃ π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        IsLensSpaceProjection (𝓡 3) p q (π' ∘ complexCoordinates) ∧
          (Manifold.sphereOrientation 3).Preserves oM π' ∧
            HasExponent (π' ∘ complexCoordinates) p q γ k := by
    intro q o' g hΦo hπ hπo hπk
    refine ⟨ψ.symm ∘ g, by simpa [hcc, Function.comp_assoc] using hπ.comp_diffeomorph ψ.symm,
      fun x => ((hMd hΦo).diffeomorph_symm (g x)).comp (hπo x)
        ((ψ.symm.contMDiff _).mdifferentiableAt (by simp))
        (((isLocalDiffeomorph_of_comp_coordSphere hπ).contMDiff x).mdifferentiableAt (by simp)),
      ?_⟩
    have := hπk.map ψ.symm
    simpa [hcc, Function.comp_def] using this
  rcases M₀.orientation.preserves_or_neg_of_diffeomorph oL Φ with hs | hs
  · obtain ⟨π', h⟩ := hfinish hs (by rwa [hππ]) hoL (by rwa [hππ])
    exact ⟨a, π', .inl rfl, h⟩
  · let π₁ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → LensSpace p a :=
      (LensSpace.mk p a ∘ coordSphere.symm) ∘ Manifold.sphereEquiv mirror
    have e₁ : π₁ ∘ coordSphere = LensSpace.mk p a ∘ conjSnd := funext fun x => by
      simp [π₁, sphereEquiv_mirror_coordSphere]
    have h₁ : (Manifold.sphereOrientation 3).Preserves (-oL) π₁ := fun x =>
      (hoL (Manifold.sphereEquiv mirror x)).neg_neg.comp (reverses_mirror x)
        (((isLocalDiffeomorph_of_comp_coordSphere (by rwa [hππ])).contMDiff _).mdifferentiableAt
          (by simp))
        ((Manifold.contMDiff_sphereEquiv mirror x).mdifferentiableAt (by simp))
    obtain ⟨π', h⟩ := hfinish (q := -a) hs (by rw [e₁]; exact hmk.comp_conjSnd Int.ModEq.rfl)
      h₁ (by rw [e₁]; exact hkψ.comp_conjSnd)
    exact ⟨-a, π', .inr rfl, h⟩

/-- Oriented lens spaces of congruent parameters are orientation-preservingly homeomorphic. -/
theorem exists_homeomorphPreserves_of_isOrientedLensSpace {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    {oL : Manifold.Orientation (𝓡 3) L} {p : ℕ} {q q' : ℤ} (hM : IsOrientedLensSpace p q oM)
    (hL : IsOrientedLensSpace p q' oL) (hq : q ≡ q' [ZMOD p]) :
    ∃ h : M ≃ₜ L, oM.HomeomorphPreserves oL h := by
  obtain ⟨hp, π₁, hπ₁, ho₁⟩ := hM
  obtain ⟨-, π₂, hπ₂, ho₂⟩ := hL
  have := hπ₁.t2Space hp
  have := hπ₁.connectedSpace
  obtain ⟨Φ, hΦ⟩ := (hπ₁.of_modEq hq).exists_diffeomorph hπ₂
  have hcc : complexCoordinates = ⇑coordSphere := funext fun _ => Subtype.ext rfl
  rw [hcc] at hπ₁ hΦ
  have hΦ' : Φ ∘ π₁ = π₂ := funext fun x => by
    simpa using hΦ (coordSphere.symm x)
  refine ⟨Φ.toHomeomorph,
    (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves Φ).1 ?_⟩
  refine (oM.preserves_or_neg_of_diffeomorph oL Φ).resolve_right fun h => ?_
  let x := coordSphere samplePoint
  have h' := (h (π₁ x)).comp (ho₁ x) ((Φ.contMDiff _).mdifferentiableAt (by simp))
    (((isLocalDiffeomorph_of_comp_coordSphere hπ₁).contMDiff x).mdifferentiableAt (by simp))
  rw [hΦ'] at h'
  exact Manifold.Orientation.PreservesAt.not_neg (ho₂ x) h'

/-- If a loop of a surgery homeomorphic to `L(p, a)` has the exponent `k` there, and every
orientation-preserving projection onto some `L(p, q')` in which it has this exponent has
`q' k² ≡ -1`, then the surgery is the oriented `L(p, q)` for every `q` with `q k² ≡ -1`. -/
theorem exists_homeomorphPreserves_of_exponent
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {u v : Fin 1 → ℤ}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T u v oM) {p : ℕ} {a : ℤ}
    (ha : IsCoprime (p : ℤ) a) (e : M ≃ₜ LensSpace p a) {γ : ℝ → M}
    (hγ : Continuous γ) (hper : γ (2 * π) = γ 0) {k : ℤ}
    (hk : HasExponent (LensSpace.mk p a) p a (fun t => e (γ t)) k)
    (hA : ∀ (q' : ℤ) (π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      IsLensSpaceProjection (𝓡 3) p q' (π' ∘ complexCoordinates) →
      (Manifold.sphereOrientation 3).Preserves oM π' →
      HasExponent (π' ∘ complexCoordinates) p q' γ k → (p : ℤ) ∣ q' * k ^ 2 + 1)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} {q : ℤ}
    (hL : IsOrientedLensSpace p q oL) (hqk : (p : ℤ) ∣ q * k ^ 2 + 1) :
    ∃ h : M ≃ₜ L, oM.HomeomorphPreserves oL h := by
  obtain ⟨q', π', -, hπ, ho, hk'⟩ := exists_projection_of_homeomorph hM hL.1 ha e hγ hper hk
  refine exists_homeomorphPreserves_of_isOrientedLensSpace ⟨hL.1, π', hπ, ho⟩ hL ?_
  obtain ⟨c, hc⟩ := hA q' π' hπ ho hk'
  obtain ⟨d, hd⟩ := hqk
  exact Int.modEq_iff_dvd.2 ⟨q * c - q' * d, by linear_combination q * hc - q' * hd⟩

end FloerLinks.Greene

end
