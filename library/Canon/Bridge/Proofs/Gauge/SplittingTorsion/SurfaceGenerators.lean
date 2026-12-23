/-
Standard generators of a surface group are unique up to automorphisms keeping the relator.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.ChartAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.CrossingSense
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.PuncturedMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.RelatorAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique

/-!
# Two systems of standard generators of a surface

A homeomorphism carries one system to the other (Dehn, Nielsen, Baer).  Made to fix a puncture,
it takes the small loop about it to itself or to its reverse, so the systems differ, along a
path, by an automorphism of the free group that takes the relator to itself or to its inverse.

* `Gauge.SplittingTorsion.exists_automorphism_of_generators`.
-/

open Set Filter Topology Metric Module Canon Canon.CassonHeegaard
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace Gauge.SplittingTorsion

/-- **Two systems of standard generators** of a closed orientable surface of genus at least two
differ, along a path, by an automorphism of the free group that takes the relator to itself or to
its inverse. -/
theorem exists_automorphism_of_generators {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : IsClosedTopologicalManifold 2 S) (hSo : IsOrientableManifold 2 S) {g : ℕ} (hg : 2 ≤ g)
    {x x₁ : S} {a b : Fin g → FundamentalGroup S x} {a₁ b₁ : Fin g → FundamentalGroup S x₁}
    (hab : CharacterVariety.IsStandardSurfaceGenerators a b)
    (hab₁ : CharacterVariety.IsStandardSurfaceGenerators a₁ b₁) :
    ∃ (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)) (p : Path x x₁),
      (s (SurfaceWord.orientableWord g) = SurfaceWord.orientableWord g ∨
        s (SurfaceWord.orientableWord g) = (SurfaceWord.orientableWord g)⁻¹) ∧
      ∀ j, ![a₁ j.1, b₁ j.1] j.2 = fundamentalGroupMulEquivOfPath p
        (FreeGroup.lift (fun i => ![a i.1, b i.1] i.2) (s (FreeGroup.of j))) := by
  obtain ⟨y, e, x', x'', θ, c, w, ℓ, he, he0, hℓ, hR, hθ⟩ := exists_puncturedMarking hS hSo hg hab
  have := hab.nontrivial (by omega)
  obtain ⟨ψ, hψ⟩ := hab.exists_mulEquiv hab₁
  obtain ⟨h, q, hq⟩ := exists_homeomorph_inducing hS hS hSo hSo ψ
  obtain ⟨H, f, -, h0, h1, hfy⟩ := exists_isotopy_apply_eq hS (h y) y
  have hFy : (h.trans f) y = y := hfy
  have hsrc : e 0 ∈ ((h.trans f).toOpenPartialHomeomorph.trans
      (he.toOpenPartialHomeomorph e).symm).source := by
    refine ⟨mem_univ _, ?_⟩
    show (h.trans f) (e 0) ∈ (he.toOpenPartialHomeomorph e).target
    rw [he0, hFy, ← he0, he.toOpenPartialHomeomorph_target]
    exact mem_range_self 0
  set G := (he.toOpenPartialHomeomorph e).trans
    ((h.trans f).toOpenPartialHomeomorph.trans (he.toOpenPartialHomeomorph e).symm) with hG
  have hGs : (0 : EuclideanPlane) ∈ G.source := ⟨mem_univ _, hsrc⟩
  have hGe : ∀ v, G v = (he.toOpenPartialHomeomorph e).symm ((h.trans f) (e v)) := fun v => rfl
  -- the chart in which the homeomorphism has degree one, and its loop about the puncture
  obtain ⟨e₁, he₁, he₁0, ℓ₁, hℓ₁, hor, hloop⟩ : ∃ (e₁ : EuclideanPlane → S)
      (he₁ : IsOpenEmbedding e₁), e₁ 0 = y ∧ ∃ ℓ₁ : Path x'' x'',
      (∀ t : I, (ℓ₁ t : S) = e₁ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) ∧
      IsOrientationPreservingAt
        (fun v => (he₁.toOpenPartialHomeomorph e₁).symm ((h.trans f) (e v))) 0 ∧
      (ℓ₁ = ℓ ∨ ℓ₁ = ℓ.symm) := by
    rcases isOrientationPreservingAt_or_reflection hGs with hp | hp
    · exact ⟨e, he, he0, ℓ, hℓ, hp, .inl rfl⟩
    let κ : EuclideanPlane ≃ₜ EuclideanPlane :=
      (coordReflection 2).toHomeomorph.trans (Homeomorph.neg _)
    have hκ : ∀ v : EuclideanPlane, κ v = !₂[v 0, -v 1] := fun v => by
      ext i
      fin_cases i <;> simp [κ, coordReflection_apply]
    have he₁ : IsOpenEmbedding (e ∘ κ) := he.comp κ.isOpenEmbedding
    refine ⟨e ∘ κ, he₁, ?_, ℓ.symm, fun t => ?_, ?_, .inr rfl⟩
    · rw [Function.comp_apply, hκ, ← he0]
      congr 1
      ext i
      fin_cases i <;> simp
    · simp only [Path.symm_apply, Function.comp_apply]
      rw [hℓ, hκ]
      congr 1
      ext i
      fin_cases i <;> simp [unitInterval.coe_symm_eq, mul_sub, Real.cos_two_pi_sub,
        Real.sin_two_pi_sub]
    · have hk := isOrientationPreservingAt_neg_comp hp
      refine isOrientationPreservingAt_iff.2 (HasLocalClass.congr (isOrientationPreservingAt_iff.1 hk) ?_)
      have hnear : ∀ᶠ v in 𝓝 (0 : EuclideanPlane), (h.trans f) (e v) ∈ range e := by
        refine ((h.trans f).continuous.comp he.continuous).continuousAt.preimage_mem_nhds
          (he.isOpen_range.mem_nhds ?_)
        simp only [Function.comp_apply, he0, hFy]
        exact ⟨0, he0⟩
      filter_upwards [hnear] with v ⟨u, hu⟩
      show -(coordReflection 2 (G v)) =
        (he₁.toOpenPartialHomeomorph (e ∘ κ)).symm ((h.trans f) (e v))
      have hu₁ : (h.trans f) (e v) = (e ∘ κ) (κ.symm u) := by
        rw [Function.comp_apply, κ.apply_symm_apply, hu]
      rw [hGe, ← hu, show (he.toOpenPartialHomeomorph e).symm (e u) = u from
          (he.toOpenPartialHomeomorph e).left_inv (mem_univ u), hu, hu₁,
        show (he₁.toOpenPartialHomeomorph (e ∘ κ)).symm ((e ∘ κ) (κ.symm u)) = κ.symm u from
          (he₁.toOpenPartialHomeomorph (e ∘ κ)).left_inv (mem_univ _)]
      show κ u = κ.symm u
      refine κ.injective ?_
      rw [κ.apply_symm_apply, hκ, hκ]
      ext i
      fin_cases i <;> simp
  obtain ⟨s, p, hsR, hs⟩ :=
    exists_relatorAutomorphism_of_chart he he0 he₁ he₁0 θ w ℓ ℓ₁ hℓ hℓ₁ hR (h.trans f) hFy hor
  have hrel : s (SurfaceWord.orientableWord g) = SurfaceWord.orientableWord g ∨
      s (SurfaceWord.orientableWord g) = (SurfaceWord.orientableWord g)⁻¹ := by
    rcases hloop with rfl | rfl
    · exact .inl (θ.injective (hsR.trans hR.symm))
    · refine .inr (θ.injective (hsR.trans ?_))
      rw [map_inv, hR, FundamentalGroup.inv_def]
      simp only [fromPath, FundamentalGroup.fromArrow, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, quotient_trans_symm, quotient_symm_symm,
        Path.Homotopic.Quotient.trans_assoc]
  let val : C(↥({y}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  set gen : Fin g × Fin 2 → FundamentalGroup S x := fun i => ![a i.1, b i.1] i.2 with hgen
  have hθ' : ∀ z, FundamentalGroup.map val x' (θ z) =
      fundamentalGroupMulEquivOfPath c (FreeGroup.lift gen z) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FundamentalGroup.map val x').comp θ.toMonoidHom)
      ((fundamentalGroupMulEquivOfPath c).toMonoidHom.comp (FreeGroup.lift gen))
      fun j => by simp [gen, hθ, val])
  let τ := (⟨H, h0, h1⟩ : (ContinuousMap.id S).Homotopy (f : C(S, S))).evalAt (h x)
  let P : Path (h x) (x' : S) :=
    ((τ.cast rfl rfl).trans (c.map (h.trans f).continuous)).trans p
  refine ⟨s, (c.trans P.symm).trans q, hrel, fun j => ?_⟩
  have key : fundamentalGroupMulEquivOfPath c (FreeGroup.lift gen (s (FreeGroup.of j))) =
      fundamentalGroupMulEquivOfPath P
        (FundamentalGroup.map (h : C(S, S)) x (gen j)) := by
    rw [← hθ', hs, hθ', FreeGroup.lift_apply_of, map_equivOfPath]
    refine Eq.trans ?_ ((equivOfPath_trans _ p _).trans
      (congrArg (fundamentalGroupMulEquivOfPath p) (equivOfPath_trans _ _ _))).symm
    refine congrArg (fundamentalGroupMulEquivOfPath p)
      (congrArg (fundamentalGroupMulEquivOfPath (c.map (h.trans f).continuous)) ?_)
    refine Eq.trans ?_ (map_eq_equivOfPath_track H f h0 h1 _ _)
    generalize gen j = z
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  rw [equivOfPath_trans, equivOfPath_trans, key, equivOfPath_symm, MulEquiv.symm_apply_apply, hq]
  exact (hψ j).symm

end Gauge.SplittingTorsion
