/-
The decorated dual of the boundary of a simplex with reversed orientations.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Induction
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.DualSphere
import Canon.Lemmas.Manifold.Orientation.SphereProdBall

/-!
# Mirror images of dual spheres

If the orientations of all strata in the dual of the boundary of a simplex are reversed, the result
is isomorphic to the dual of the boundary of the mirror image of the simplex.

## Main results

* `OrientedStratified.rev_dualSphere_equivalent`
* `OrientedStratified.SphereClass.IsDual.of_isReverse`: the classes of these duals.
-/

open Set Filter Topology SignedModel MaximalAtlas Module Manifold
open scoped ContDiff InnerProductSpace

noncomputable section

universe u v w

namespace OrientedStratified

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {L : Fin (n + 1) → Type v}

theorem Stratification.equivalent_decorate {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Stratification C n X} {T : Stratification C n Y} (a : ∀ i, L i) (h : X ≃ₜ Y)
    (hh : ∀ x, S.IsOrientedIsoAt T h x) : (S.decorate a).Equivalent (T.decorate a) :=
  ⟨h, fun x => ⟨hh x, by
    have h1 : (⟨T.dimAt (h x), T.dimAt_lt _⟩ : Fin (n + 1)) = ⟨S.dimAt x, S.dimAt_lt x⟩ :=
      Fin.ext (hh x).2.dimAt_eq
    exact congrArg (fun i => (⟨i, a i⟩ : Σ i, L i)) h1⟩⟩

/-- A linear isometry as a diffeomorphism of the sphere. -/
def sphereDiffeomorph (R : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1)) :
    UnitSphere n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ UnitSphere n :=
  have : Fact (finrank ℝ (Euc (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  { toEquiv := sphereEquiv R
    contMDiff_toFun := (contMDiff_sphereEquiv (n := n) R).of_le le_top
    contMDiff_invFun := (contMDiff_sphereEquiv (n := n) R.symm).of_le le_top }

variable {s : ℤˣ} {p : Fin (n + 2) → Euc (n + 1)}

/-- A reflection of the simplex reverses the orientations of the dual of its boundary. -/
theorem rev_dualSphere_equivalent (a : ∀ i, L i) (hp : AffineIndependent ℝ p)
    {R : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1)}
    (hR : LinearMap.det (R.toLinearEquiv : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) < 0)
    (hRp : AffineIndependent ℝ (R ∘ p)) :
    (dualSphere s a hp).rev.Equivalent (dualSphere s a hRp) := by
  let r := (sphereDiffeomorph R).toHomeomorph
  refine Stratification.equivalent_decorate (S := Stratification.rev _) a r fun x => ?_
  have hi (x : UnitSphere n) (v) :
      ⟪(R ∘ p) v, (r x : Euc (n + 1))⟫_ℝ = ⟪p v, (x : Euc (n + 1))⟫_ℝ :=
    R.inner_map_map _ _
  have h1 : (sphereOrientation n).PreservesAt (-sphereOrientation n) r x :=
    (reverses_sphereEquiv_iff n R).2 hR x
  have ho : (-endOrientation (sphereOrientation n)).PreservesAt
      (endOrientation (sphereOrientation n)) r x := by
    unfold endOrientation
    split_ifs
    · simpa only [Manifold.Orientation.neg_neg] using h1.neg_neg
    · simpa only [Manifold.Orientation.neg_neg] using h1
  have hf : (roundSphere n).rev.IsIsoAt (roundSphere n) r x := by
    unfold roundSphere
    rw [rev_ofOrientation]
    exact isIsoAt_ofOrientation ((sphereDiffeomorph R).isLocalDiffeomorph x) ho
  exact (isOrientedIsoAt_rev_ofLargest (isTransverseAt_inner_sphere hp) x).comp
    (isOrientedIsoAt_ofLargest _ (isTransverseAt_inner_sphere hRp) hf (e := id)
      (strictMono_id.strictMonoOn _)
      ((congrArg largest (funext (hi x))).trans Finset.image_id.symm) (μ := 1)
      (.of_forall fun y => ⟨continuousAt_const, one_pos, fun v _ w _ =>
        (congrArg₂ (· - ·) (hi y v) (hi y w)).trans (one_mul _).symm⟩))

/-- If a class of spheres contains the dual of the boundary of a simplex, then the reversed class
contains that of its mirror image. -/
theorem SphereClass.IsDual.of_isReverse {N : Set (Decorated fullSpace L (Euc n))}
    {c c' : SphereClass N} {a : ∀ i, L i} {ε : ℤˣ} (hc : c.IsDual s a ε) (h : c.IsReverse c') :
    c'.IsDual s a (-ε) := by
  obtain ⟨p, hp, hm, rfl, hε⟩ := hc
  obtain ⟨S, T, hS, rfl, hST⟩ := h
  obtain ⟨R, hR⟩ : ∃ R : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1),
      LinearMap.det (R.toLinearEquiv : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) = -1 :=
    ⟨_, det_reflection_orthogonal_span_singleton (EuclideanSpace.single 0 1) (by simp)⟩
  have hRp : AffineIndependent ℝ (R ∘ p) :=
    hp.map' R.toLinearEquiv.toLinearMap.toAffineMap R.injective
  have h1 : T.1.Equivalent (dualSphere s a hRp) :=
    hST.symm.trans ((SphereClass.mk_eq_mk_iff.1 hS).rev.trans
      (rev_dualSphere_equivalent a hp (hR ▸ by norm_num) hRp))
  have h2 : dualSphere s a hRp ∈ modelledSpheres N := by
    have h := isTransverseAt_inner_sphere hRp
    refine ⟨isFrontierFinite_ofLargest h, isSphereOriented_ofLargest h, isTopOriented_ofLargest h,
      fun x => ?_⟩
    obtain ⟨k, hk⟩ := h1
    obtain ⟨T', hT', f, hf, ⟨z, hz⟩, hi⟩ := T.2.2.2.2 (k.symm x)
    exact ⟨T', hT', k ∘ f, k.isOpenEmbedding.comp hf, ⟨z, by simp [hz]⟩, fun y =>
      ⟨(hi y).1.comp (hk (f y)).1, (hk (f y)).2.trans (hi y).2⟩⟩
  refine ⟨_, hRp, h2, SphereClass.mk_eq_mk_iff.2 h1.symm, ?_⟩
  have h3 : PL.simplexFrame (R ∘ p) =
      (R.toLinearEquiv : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) ∘ PL.simplexFrame p :=
    funext fun i => (map_sub R (p i.succ) (p 0)).symm
  rw [h3, Basis.det_comp, hR]
  simpa [sign] using hε

end OrientedStratified

end
