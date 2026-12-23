/-
If the Gluck twist acts trivially, a semisimple theory is `CP²`-stable.
-/
import Canon.Bordism.GluckTwist
import Canon.Bordism.ProjectivePlaneStable
import Canon.Bordism.ProjectivePlaneStable.Proofs.Bijective
import Canon.Bordism.ProjectivePlaneStable.Proofs.Connected
import Canon.Bordism.ProjectivePlaneStable.Proofs.TwoTubeCut
import Canon.Lemmas.Bordism.GluckTwistDiffeomorph
import Canon.Lemmas.Bordism.StableInvariance.BendIn

/-!
# Trivial Gluck twist implies `CP²`-stability

The sum of the two oriented projective planes, without two balls, has the value of the punctured
`S² × D²` followed by the exterior of the small tube, a bijection, when the twist acts trivially.
So each projective plane without two balls has a bijective value.  The value on the puncture of a
sum with a plane is then that of the puncture composed with a bijection which does not depend on
the bordism, and the values on the punctures of two bordisms are equal when those of their sums
are.

## Main results

* `BordismB.TQFT.isProjectivePlaneStable_of_gluckTwistActsTrivially`.
-/

open Set Function CategoryTheory MonoidalCategory Functor.LaxMonoidal Metric
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

open Manifold.CircleSurgery

variable {A B : ClosedOrientedManifold 3}

/-- Iterated sums with projective planes are unchanged by bending the source. -/
theorem IsProjectivePlaneSums.bendIn
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} :
    ∀ {n : ℕ} {W U : BordismB A B},
      IsProjectivePlaneSums o n W U → IsProjectivePlaneSums o n W.bendIn U.bendIn
  | 0, _, _, h => Equiv.bendIn h
  | _ + 1, _, _, ⟨_, hX, S, ψ, hψ, hs⟩ =>
    ⟨_, IsProjectivePlaneSums.bendIn hX, S, ψ, hψ, hs.bendIn⟩

/-- A bordism has a ball when an iterated sum of it with projective planes has one. -/
theorem IsProjectivePlaneSums.exists_isBall
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} :
    ∀ {n : ℕ} {W U : BordismB A B}, IsProjectivePlaneSums o n W U →
      (∃ i, U.IsBall i) → ∃ i, W.IsBall i
  | 0, W, U, h, ⟨i, hd, hi, ho⟩ => by
    obtain ⟨φ, hφ, -, -⟩ := exists_boundary_fix (Equiv.symm (show W.Equiv U from h))
    exact ⟨φ ∘ i, fun v => IsLocalDiffeomorphAt.comp _ _ (hd v) (φ.isLocalDiffeomorph _),
      φ.injective.comp hi, fun v => Manifold.Orientation.PreservesAt.comp (hφ _) (ho v)
        (φ.contMDiff.mdifferentiableAt (by simp))
        ((hd v).contMDiffAt.mdifferentiableAt (by simp))⟩
  | _ + 1, _, _, ⟨_, hX, hs⟩, _ =>
    let ⟨i₁, _, _, _, hd⟩ := hs.exists_sumData
    IsProjectivePlaneSums.exists_isBall hX ⟨i₁, hd.isBall⟩

/-- **A bordism out of the empty manifold is the four-ball followed by a puncture.** -/
theorem IsBall.exists_ball_comp {N : ClosedOrientedManifold 3}
    {D : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.sphere 3)}
    {ιD : D.carrier → EuclideanSpace ℝ (Fin 4)}
    (hD : IsDomain (Manifold.Orientation.euclidean 4) D ιD) (hDr : range ιD = closedBall 0 1)
    (hDo : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ιD (D.outEnd z) = (z : EuclideanSpace ℝ (Fin 4)))
    {W : BordismB (ClosedOrientedManifold.empty 3) N} {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    (hi : W.IsBall i) :
    ∃ V, W.IsPuncture i V ∧ (Hom.mk D).comp (Hom.mk V) = Hom.mk W := by
  obtain ⟨W₁, V, κ, j, hc, h₁, hj, hr₁, hjr, ho₁, hji, -, hjo⟩ :=
    (isDomain_self W).exists_cut_tube (F := i) (isRadialCollar_radial (m := 3) (by norm_num))
      hi.1 hi.2.1 hi.2.2 (fun a _ _ => by simp) (fun x => isEmptyElim x)
      (fun y a _ e => hi.notMem_boundary a (e ▸ outEnd_mem_boundary W y))
  have e : Hom.mk W₁ = Hom.mk D := Hom.mk_eq_mk (h₁.equiv hD
    (by
      rw [hr₁, hDr]
      ext v
      simp)
    (fun x => isEmptyElim x)
    fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      (ho₁ z).trans ((by simp [Manifold.radial] :
        Manifold.radial (0, z) = (z : EuclideanSpace ℝ (Fin 4))).trans (hDo z).symm))
  refine ⟨V, ⟨hi, j, hj, ?_, fun z => (hji z).trans (by simp [Manifold.radial]), hjo⟩, ?_⟩
  · rw [hjr, range_id, compl_eq_univ_sdiff]
    congr 2
    ext v
    simp
  · rw [← e, hc]

namespace TQFT

variable {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k))

/-- **Each projective plane without two balls has a bijective value** when the twist acts
trivially. -/
theorem exists_bijective_twicePunctured (h₂ : Z.HasSemisimpleFusionAlgebra)
    (hτ : Z.GluckTwistActsTrivially) :
    ∀ o, (o = Kirby.ProjectivePlane.orientation ∨ o = -Kirby.ProjectivePlane.orientation) →
      ∃ K, IsTwicePunctured (projectivePlaneModel o) K ∧ Bijective (Z.map
        (Hom.mk K : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3)).hom := by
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
  obtain ⟨X, i₁, i₂, j₁, j₂, F₁, F₂, hd, hm⟩ := exists_projectivePlanesTubes
  have := connectedSpace_projectivePlaneModel Kirby.ProjectivePlane.orientation
  have := connectedSpace_projectivePlaneModel (-Kirby.ProjectivePlane.orientation)
  have : ConnectedSpace X.carrier := hd.isInteriorSum.connectedSpace
  obtain ⟨τ, hτp, hτe⟩ := exists_gluckTwistDiffeo
  obtain ⟨L, hL, hLe⟩ := exists_isTwicePunctured_of_isTwoTubeModel hm hR hK hW hP hQ τ hτp
    fun y => by rw [hτe]; rfl
  obtain ⟨K₂, K₁, hK₂, hK₁, hKK⟩ := hd.exists_twicePunctured_comp hL
  have hone : Z.map (Hom.ofDiffeo τ hτp : SphereCircle.manifold ⟶ SphereCircle.manifold) =
      𝟙 (Z.obj SphereCircle.manifold) :=
    ModuleCat.hom_ext ((hτ SphereCircle.manifold SphereCircle.prod τ hτp
      SphereCircle.preserves_prod hτe).trans ModuleCat.hom_id.symm)
  let p : ClosedOrientedManifold.sphere 3 ⟶ SphereCircle.manifold := Hom.mk P
  let q : SphereCircle.manifold ⟶ ClosedOrientedManifold.sphere 3 := Hom.mk Q
  let t : SphereCircle.manifold ⟶ SphereCircle.manifold := Hom.ofDiffeo τ hτp
  let k₁ : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3 := Hom.mk K₁
  let k₂ : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3 := Hom.mk K₂
  have e : k₂ ≫ k₁ = p ≫ (t ≫ q) :=
    hKK.trans (hLe.trans (congrArg (Hom.comp (Hom.mk P)) (Hom.mk_ofDiffeo_comp_mk τ hτp Q).symm))
  have e' : Z.map k₂ ≫ Z.map k₁ = Z.map (p ≫ q) := by
    rw [← Z.map_comp, e, Z.map_comp, Z.map_comp, hone, Category.id_comp, Z.map_comp]
  have hb : Bijective fun x => (Z.map k₁).hom ((Z.map k₂).hom x) := by
    have := bijective_map_puncture_comp_exterior Z h₂ hR hK hW hP hQ
    rw [← e'] at this
    exact this
  have : Module.Finite k (Z.obj (ClosedOrientedManifold.sphere 3)) := finite_obj Z _
  have h2 : Injective (Z.map k₂).hom := hb.injective.of_comp
  have h1 : Surjective (Z.map k₁).hom := hb.surjective.of_comp
  rintro o (rfl | rfl)
  · exact ⟨K₁, hK₁, LinearMap.injective_iff_surjective.2 h1, h1⟩
  · exact ⟨K₂, hK₂, h2, LinearMap.injective_iff_surjective.1 h2⟩

/-- **One sum with a plane can be cancelled** on punctures, when the plane without two balls has
an onto value. -/
theorem map_puncture_eq_of_isProjectivePlaneSum
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}
    (ho : ∃ K, IsTwicePunctured (projectivePlaneModel o) K ∧ Bijective (Z.map
      (Hom.mk K : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3)).hom)
    {N : ClosedOrientedManifold 3} {W W' U U' : BordismB (ClosedOrientedManifold.empty 3) N}
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] (h : IsProjectivePlaneSum o W U)
    (h' : IsProjectivePlaneSum o W' U')
    (H : ∀ i i' (V V' : BordismB (ClosedOrientedManifold.sphere 3) N),
      U.IsPuncture i V → U'.IsPuncture i' V' →
        Z.map (Hom.mk V : ClosedOrientedManifold.sphere 3 ⟶ N) =
          Z.map (Hom.mk V' : ClosedOrientedManifold.sphere 3 ⟶ N))
    {i i' : EuclideanSpace ℝ (Fin 4) → _} {V V' : BordismB (ClosedOrientedManifold.sphere 3) N}
    (hV : W.IsPuncture i V) (hV' : W'.IsPuncture i' V') :
    Z.map (Hom.mk V : ClosedOrientedManifold.sphere 3 ⟶ N) =
      Z.map (Hom.mk V' : ClosedOrientedManifold.sphere 3 ⟶ N) := by
  obtain ⟨K, hK, hKb⟩ := ho
  have := connectedSpace_projectivePlaneModel o
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  obtain ⟨l₁, l₂, m₁, m₂, hd'⟩ := h'.exists_sumData
  have := h.connectedSpace
  have := h'.connectedSpace
  obtain ⟨k, -, hk, -⟩ := hd.exists_farBall_right
  obtain ⟨k', -, hk', -⟩ := hd'.exists_farBall_right
  obtain ⟨P, hP⟩ := exists_isPuncture (by norm_num) hk
  obtain ⟨P', hP'⟩ := exists_isPuncture (by norm_num) hk'
  obtain ⟨L, hL, hLe⟩ := hd.exists_puncture_comp hV hP
  obtain ⟨L', hL', hLe'⟩ := hd'.exists_puncture_comp hV' hP'
  rw [Hom.mk_eq_mk (hL.equiv hK)] at hLe
  rw [Hom.mk_eq_mk (hL'.equiv hK)] at hLe'
  have e := H _ _ P P' hP hP'
  rw [← hLe, ← hLe'] at e
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := hKb.surjective x
  exact (map_comp_mk_apply Z _ _ y).symm.trans
    ((congrArg (fun φ => φ.hom y) e).trans (map_comp_mk_apply Z _ _ y))

/-- The values on the punctures of two bordisms are equal when those of iterated sums of them
with the same plane are. -/
theorem map_puncture_eq_of_isProjectivePlaneSums
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}
    (ho : ∃ K, IsTwicePunctured (projectivePlaneModel o) K ∧ Bijective (Z.map
      (Hom.mk K : ClosedOrientedManifold.sphere 3 ⟶ ClosedOrientedManifold.sphere 3)).hom)
    {N : ClosedOrientedManifold 3} :
    ∀ {n : ℕ} {W W' U U' : BordismB (ClosedOrientedManifold.empty 3) N}
      [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier],
      IsProjectivePlaneSums o n W U → IsProjectivePlaneSums o n W' U' →
      (∀ i i' (V V' : BordismB (ClosedOrientedManifold.sphere 3) N),
        U.IsPuncture i V → U'.IsPuncture i' V' →
          Z.map (Hom.mk V : ClosedOrientedManifold.sphere 3 ⟶ N) =
            Z.map (Hom.mk V' : ClosedOrientedManifold.sphere 3 ⟶ N)) →
      ∀ i i' (V V' : BordismB (ClosedOrientedManifold.sphere 3) N),
        W.IsPuncture i V → W'.IsPuncture i' V' →
          Z.map (Hom.mk V : ClosedOrientedManifold.sphere 3 ⟶ N) =
            Z.map (Hom.mk V' : ClosedOrientedManifold.sphere 3 ⟶ N)
  | 0, W, W', U, U', _, _, h, h', H, i, i', V, V', hV, hV' => by
    obtain ⟨φ, hφ, -, hout⟩ := exists_boundary_fix (show W.Equiv U from h)
    obtain ⟨φ', hφ', -, hout'⟩ := exists_boundary_fix (show W'.Equiv U' from h')
    exact H _ _ V V' (hV.map φ hφ hout) (hV'.map φ' hφ' hout')
  | _ + 1, _, _, _, _, _, _, ⟨X, hX, hs⟩, ⟨X', hX', hs'⟩, H, i, i', V, V', hV, hV' =>
    have := hX.connectedSpace
    have := hX'.connectedSpace
    map_puncture_eq_of_isProjectivePlaneSums ho hX hX'
      (fun _ _ _ _ hP hP' => map_puncture_eq_of_isProjectivePlaneSum Z ho hs hs' H hP hP')
      i i' V V' hV hV'

/-- **In a semisimple theory in which the Gluck twist acts trivially `CP²`-stably diffeomorphic
connected bordisms have the same value.** -/
theorem isProjectivePlaneStable_of_gluckTwistActsTrivially (h₂ : Z.HasSemisimpleFusionAlgebra)
    (hτ : Z.GluckTwistActsTrivially) : Z.IsProjectivePlaneStable := by
  intro A B W W' _ _ ⟨n, m, U, X, U', X', hU, hX, hU', hX', he⟩
  have hb := exists_bijective_twicePunctured Z h₂ hτ
  refine map_mk_eq_of_bendIn Z ?_
  have : ConnectedSpace W.bendIn.carrier := inferInstanceAs (ConnectedSpace W.carrier)
  have : ConnectedSpace W'.bendIn.carrier := inferInstanceAs (ConnectedSpace W'.carrier)
  have hU := hU.bendIn
  have hX := hX.bendIn
  have hU' := hU'.bendIn
  have hX' := hX'.bendIn
  have := hU.connectedSpace
  have := hU'.connectedSpace
  have := hX.connectedSpace
  have := hX'.connectedSpace
  have key := map_puncture_eq_of_isProjectivePlaneSums Z (hb _ (Or.inl rfl)) hU hU'
    (map_puncture_eq_of_isProjectivePlaneSums Z (hb _ (Or.inr rfl)) hX hX'
      fun _ _ V V' hV hV' => by
        obtain ⟨φ, hφ, -, hout⟩ := exists_boundary_fix (Equiv.bendIn he)
        rw [Hom.mk_eq_mk ((hV.map φ hφ hout).equiv hV')])
  by_cases hnm : n = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hnm
    exact congrArg Z.map (Hom.mk_eq_mk (((Equiv.trans hU hX).trans (Equiv.bendIn he)).trans
      ((Equiv.trans hU' hX').symm)))
  have hball : ∀ {V Y Y' : BordismB (ClosedOrientedManifold.empty 3) (B.sum A.reverse)},
      IsProjectivePlaneSums Kirby.ProjectivePlane.orientation n V Y →
      IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) m Y Y' →
      ∃ i, V.IsBall i := fun {V Y Y'} h1 h2 => by
    cases m with
    | succ m =>
      obtain ⟨Y'', h3, hs⟩ := h2
      obtain ⟨i₁, _, _, _, hd⟩ := hs.exists_sumData
      exact h1.exists_isBall (h3.exists_isBall ⟨i₁, hd.isBall⟩)
    | zero =>
      cases n with
      | zero => exact absurd ⟨rfl, rfl⟩ hnm
      | succ n =>
        obtain ⟨Y'', h3, hs⟩ := h1
        obtain ⟨i₁, _, _, _, hd⟩ := hs.exists_sumData
        exact h3.exists_isBall ⟨i₁, hd.isBall⟩
  obtain ⟨i, hi⟩ := hball hU hX
  obtain ⟨i', hi'⟩ := hball hU' hX'
  obtain ⟨D, ιD, hD, hDr, hDo⟩ := exists_ballBordism
  obtain ⟨V, hV, hVe⟩ := hi.exists_ball_comp hD hDr hDo
  obtain ⟨V', hV', hVe'⟩ := hi'.exists_ball_comp hD hDr hDo
  rw [← hVe, ← hVe']
  exact (Z.map_comp _ _).trans ((congrArg (CategoryStruct.comp _) (key _ _ V V' hV hV')).trans
    (Z.map_comp _ _).symm)

end TQFT

end BordismB
