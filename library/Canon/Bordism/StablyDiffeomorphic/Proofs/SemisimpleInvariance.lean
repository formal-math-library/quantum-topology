/-
A theory with semisimple fusion algebra is invariant under stable diffeomorphism.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Backward

/-!
# Stable invariance from a semisimple fusion algebra

`S² × S²` without two balls has the value of the punctured `S² × D²` followed by the exterior of
the small tube, which is bijective when the fusion algebra is semisimple.  The value on the
puncture of a sum with `S² × S²` is that of the puncture composed with this bijection, which does
not depend on the bordism; so sums with `S² × S²` can be cancelled.

## Main results

* `BordismB.TQFT.exists_bijective_twicePunctured_sphereProduct`.
* `BordismB.TQFT.map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra`.
-/

open Set Function CategoryTheory MonoidalCategory Functor.LaxMonoidal Metric
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

open Manifold.CircleSurgery

variable {A B : ClosedOrientedManifold 3}

/-- A sum with `S² × S²` is a sum with any fixed model of it. -/
theorem IsSphereProductSum.exists_sumData_model {W W' : BordismB A B}
    (h : IsSphereProductSum W W')
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ) :
    ∃ i₁ i₂ j₁ j₂, IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂ := by
  obtain ⟨S', ψ', hψ', hs⟩ := h
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := hs.exists_euclidean
  exact ⟨_, _, _, _, hd.map_summand (ψ'.trans ψ.symm) fun x =>
    Manifold.Orientation.PreservesAt.comp (f := ⇑ψ') (g := ⇑ψ.symm)
      (hψ.diffeomorph_symm _) (hψ' x)
      (ψ.symm.contMDiff.mdifferentiableAt (by simp))
      (ψ'.contMDiff.mdifferentiableAt (by simp))⟩

namespace TQFT

variable {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k))

/-- **`S² × S²` without two balls has a bijective value** in a theory with semisimple fusion
algebra. -/
theorem exists_bijective_twicePunctured_sphereProduct (h₂ : Z.HasSemisimpleFusionAlgebra) :
    ∃ (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
      (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      S.orientation.Preserves
        ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ ∧
      ∃ L, IsTwicePunctured S L ∧ Bijective (Z.map
        (Hom.mk L : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3)).hom := by
  obtain ⟨R, hR⟩ := exists_preserves_smallTube
  obtain ⟨K, hK⟩ := exists_preserves_fibreBall
  obtain ⟨W, ιW, hW⟩ := exists_isDiscBundle
  have := hW.connectedSpace
  obtain ⟨σ, hσd, hσi, hσo, hσn, -⟩ := Manifold.exists_ballShrink (n := 3)
  obtain ⟨i, hi, -⟩ := hW.1.exists_isBall (b := fibreBall K ∘ σ)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (isLocalDiffeomorph_fibreBall K _))
    ((injective_fibreBall K).comp hσi)
    (fun v => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hK _)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
      ((isLocalDiffeomorph_fibreBall K _).contMDiffAt.mdifferentiableAt (by simp))
      ((hσd v).contMDiffAt.mdifferentiableAt (by simp)))
    (fun v => by
      rw [hW.2.1]
      exact Filter.mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds
        ⟨mem_univ _, mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_fibreBall_snd_le K (σ v))
          (by linarith [hσn v]))⟩) (prod_mono subset_rfl ball_subset_closedBall))
  obtain ⟨P, hP⟩ := exists_isPuncture (by norm_num) hi
  obtain ⟨-, -, Q, ιQ, -, hQ, -⟩ := hW.exists_discBundleTube hR hK hP
  obtain ⟨S, ψ, hψ⟩ := exists_sphereProductModel
  have hm := Manifold.isTwoTubeModel_sphereProduct.map ψ.symm hψ.diffeomorph_symm
  obtain ⟨L, hL, hLe⟩ := exists_isTwicePunctured_of_isTwoTubeModel hm hR hK hW hP hQ
    (Diffeomorph.refl (𝓡 3) SphereCircle.manifold.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) fun y => rfl
  refine ⟨S, ψ, hψ, L, hL, ?_⟩
  let p : ClosedOrientedManifold.sphere 3 ⟶ SphereCircle.manifold := Hom.mk P
  let q : SphereCircle.manifold ⟶ ClosedOrientedManifold.sphere 3 := Hom.mk Q
  have e : (Hom.mk L : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3) =
      p ≫ q := by
    refine hLe.trans (congrArg (Hom.comp (Hom.mk P)) ?_)
    exact (Hom.mk_ofDiffeo_comp_mk _ _ Q).symm.trans
      ((congrArg (fun t => Hom.comp t (Hom.mk Q)) (Hom.ofDiffeo_refl _)).trans
        (Category.id_comp q))
  rw [e]
  exact bijective_map_puncture_comp_exterior Z h₂ hR hK hW hP hQ

variable {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- **Sums with `S² × S²` can be cancelled** on punctures, when it has an onto value without two
balls. -/
theorem map_puncture_eq_of_isStabilisation
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ)
    {L : BordismB (ClosedOrientedManifold.sphere 3) (ClosedOrientedManifold.sphere 3)}
    (hL : IsTwicePunctured S L) (hLs : Surjective (Z.map
      (Hom.mk L : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3)).hom)
    {N : ClosedOrientedManifold 3} :
    ∀ {n : ℕ} {W W' U U' : BordismB (ClosedOrientedManifold.empty 3) N}
      [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier],
      IsStabilisation n W U → IsStabilisation n W' U' → U.Equiv U' →
      ∀ i i' (V V' : BordismB (ClosedOrientedManifold.sphere 3) N),
        W.IsPuncture i V → W'.IsPuncture i' V' →
          Z.map (Hom.mk V : ClosedOrientedManifold.sphere 3 ⟶ N) =
            Z.map (Hom.mk V' : ClosedOrientedManifold.sphere 3 ⟶ N)
  | 0, W, W', U, U', _, _, h, h', he, i, i', V, V', hV, hV' => by
    obtain ⟨φ, hφ, -, hout⟩ := exists_boundary_fix
      (show W.Equiv W' from (Equiv.trans h he).trans (Equiv.symm h'))
    rw [Hom.mk_eq_mk ((hV.map φ hφ hout).equiv hV')]
  | n + 1, W, W', U, U', _, _, h, h', he, i, i', V, V', hV, hV' => by
    obtain ⟨W₁, h₁, hU⟩ := h.succ_head
    obtain ⟨W₁', h₁', hU'⟩ := h'.succ_head
    have := h₁.connectedSpace
    have := h₁'.connectedSpace
    have := connectedSpace_sphereTwo
    have : ConnectedSpace S.carrier := ψ.toHomeomorph.symm.surjective.connectedSpace
      ψ.toHomeomorph.symm.continuous
    obtain ⟨_, _, _, _, hd⟩ := h₁.exists_sumData_model ψ hψ
    obtain ⟨_, _, _, _, hd'⟩ := h₁'.exists_sumData_model ψ hψ
    obtain ⟨k₁, -, hk, -⟩ := hd.exists_farBall_right
    obtain ⟨k₁', -, hk', -⟩ := hd'.exists_farBall_right
    obtain ⟨P, hP⟩ := exists_isPuncture (by norm_num) hk
    obtain ⟨P', hP'⟩ := exists_isPuncture (by norm_num) hk'
    obtain ⟨L₁, hL₁, hLe⟩ := hd.exists_puncture_comp hV hP
    obtain ⟨L₁', hL₁', hLe'⟩ := hd'.exists_puncture_comp hV' hP'
    rw [Hom.mk_eq_mk (hL₁.equiv hL)] at hLe
    rw [Hom.mk_eq_mk (hL₁'.equiv hL)] at hLe'
    have e := map_puncture_eq_of_isStabilisation hψ hL hLs hU hU' he _ _ P P' hP hP'
    rw [← hLe, ← hLe'] at e
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := hLs x
    exact (map_comp_mk_apply Z _ _ y).symm.trans
      ((congrArg (fun φ => φ.hom y) e).trans (map_comp_mk_apply Z _ _ y))

/-- **A theory with semisimple fusion algebra has the same value on stably diffeomorphic
connected bordisms.** -/
theorem map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra
    (h₂ : Z.HasSemisimpleFusionAlgebra) (W W' : BordismB A B) [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] (h : W.IsStablyDiffeomorphic W') :
    Z.map (Hom.mk W : A ⟶ B) = Z.map (Hom.mk W' : A ⟶ B) := by
  obtain ⟨n, U, U', hU, hU', he⟩ := h
  obtain ⟨S, ψ, hψ, L, hL, hLb⟩ := exists_bijective_twicePunctured_sphereProduct Z h₂
  refine map_mk_eq_of_bendIn Z ?_
  have : ConnectedSpace W.bendIn.carrier := inferInstanceAs (ConnectedSpace W.carrier)
  have : ConnectedSpace W'.bendIn.carrier := inferInstanceAs (ConnectedSpace W'.carrier)
  have hU := hU.bendIn
  have hU' := hU'.bendIn
  have he := Equiv.bendIn he
  cases n with
  | zero =>
    exact congrArg Z.map (Hom.mk_eq_mk ((Equiv.trans hU he).trans (Equiv.symm hU')))
  | succ n =>
    obtain ⟨W₁, h₁, -⟩ := hU.succ_head
    obtain ⟨W₁', h₁', -⟩ := hU'.succ_head
    obtain ⟨i, _, _, _, hd⟩ := h₁.exists_sumData_model ψ hψ
    obtain ⟨i', _, _, _, hd'⟩ := h₁'.exists_sumData_model ψ hψ
    obtain ⟨D, ιD, hD, hDr, hDo⟩ := exists_ballBordism
    obtain ⟨V, hV, hVe⟩ := hd.isBall.exists_ball_comp hD hDr hDo
    obtain ⟨V', hV', hVe'⟩ := hd'.isBall.exists_ball_comp hD hDr hDo
    rw [← hVe, ← hVe']
    exact (Z.map_comp _ _).trans ((congrArg (CategoryStruct.comp _)
      (map_puncture_eq_of_isStabilisation Z hψ hL hLb.surjective hU hU' he _ _ V V' hV hV')).trans
      (Z.map_comp _ _).symm)

end TQFT

end BordismB
