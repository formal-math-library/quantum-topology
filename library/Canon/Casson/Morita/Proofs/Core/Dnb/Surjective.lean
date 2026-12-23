/-
Every automorphism fixing the surface word is read off a bordered mapping class.
-/
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Casson.Morita.Proofs.Core.ClosedRealisation
import Canon.Casson.Morita.Proofs.Core.Dnb.Marking
import Canon.Casson.Morita.Proofs.Core.Dnb.Turn
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerKernel
import Canon.Lemmas.Surface.PointPush.Exists

/-!
# Surjectivity in a capped frame

An automorphism fixing the surface word is induced on the capped surface by a diffeomorphism that
fixes the centre of the disc.  This is moved rel the centre to one that is the identity on a disc
larger than the capping disc, which restricts to the bordered surface.  In the frame the
restriction differs from the automorphism by a power of the conjugation by the surface word, and
the turns about the disc realise those powers.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_fixing_induces`: a diffeomorphism fixing a point;
* `FiniteTypeFoundations.MoritaCore.exists_discFixing_induces`: one fixing a disc;
* `FiniteTypeFoundations.MoritaCore.surjective_frameHom`: surjectivity.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

variable {Y : Type*} [TopologicalSpace Y]

/-- Conjugation by a map homotopic to the identity relative to the base point does not change the
induced map. -/
theorem mapOfEq_eq_of_conj {x : Y} {ψ F k : C(Y, Y)}
    (hψ : ψ.HomotopicRel (ContinuousMap.id Y) {x}) (hψx : ψ x = x) (hF : F x = x) (hk : k x = x)
    (h : ψ.comp F = k.comp ψ) (w : FundamentalGroup Y x) :
    mapOfEq F hF w = mapOfEq k hk w := by
  have hF' : (ψ.comp F) x = x := (congrArg ψ hF).trans hψx
  have hk' : (k.comp ψ) x = x := (congrArg k hψx).trans hk
  have hL := DFunLike.congr_fun (mapOfEq_comp F ψ hF hψx hF') w
  have hR := DFunLike.congr_fun (mapOfEq_comp ψ k hψx hk hk') w
  rw [MonoidHom.comp_apply, mapOfEq_eq_id_of_homotopicRel hψ, MonoidHom.id_apply] at hL hR
  rw [hL, mapOfEq_congr h hF' hk', ← hR]

variable {g : ℕ}

/-- An automorphism fixing the surface word is induced by a diffeomorphism of the closed surface
that fixes the base point. -/
theorem exists_fixing_induces {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (Sg : Surface.ClosedOriented X g) (hg : 1 ≤ g) {x : X}
    {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup X x} (hsurj : Surjective η)
    (hker : η.ker = Subgroup.normalClosure {Surface.surfaceRelator g}) (α : wordStabilizer g) :
    ∃ k ∈ Surface.diffeoGroup Sg.orientation (∅ : Set X), ∃ hk : k x = x,
      ∀ z, mapOfEq (k : C(X, X)) hk (η z) = η ((α : Aut g) z) := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  obtain ⟨f, hf⟩ := exists_induces Sg hg hsurj hker α
  obtain ⟨d, hd, hiso⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough Sg.orientation f.2
  obtain ⟨q, hq⟩ := hf.of_homotopic (hiso.elim fun H => ⟨H.toHomotopy.symm⟩)
  obtain ⟨F, p, hF, hFs, hF0, hp, hpq⟩ := Surface.exists_isotopy_tracking Sg.orientation q
    fun _ => BoundarylessManifold.isInteriorPoint
  have hk : (F 1 * d) x = x := (hp 1).symm.trans p.target
  let H : (d : C(X, X)).Homotopy ((F 1 * d : X ≃ₜ X) : C(X, X)) :=
    { toFun := fun w => F w.1 (d w.2)
      continuous_toFun := hFs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (d.continuous.comp continuous_snd))
      map_zero_left := fun y => by simp [hF0]
      map_one_left := fun y => by simp }
  refine ⟨F 1 * d, mul_mem (hF 1) hd, hk, fun z => ?_⟩
  rw [mapOfEq_eq_track H hk p hp, fundamentalGroupMulEquivOfPath_congr hpq]
  exact (hq z).symm

/-- An automorphism fixing the surface word is induced by a diffeomorphism of the closed surface
that is the identity on a disc of radius above one about the base point. -/
theorem exists_discFixing_induces {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (Sg : Surface.ClosedOriented X g) (hg : 1 ≤ g) {e : ℂ → X} (he : Injective e)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hed : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z))
    {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup X (e 0)} (hsurj : Surjective η)
    (hker : η.ker = Subgroup.normalClosure {Surface.surfaceRelator g}) (α : wordStabilizer g) :
    ∃ F ∈ Surface.diffeoGroup Sg.orientation (∅ : Set X), ∃ r > (1 : ℝ),
      (∀ z ∈ ball (0 : ℂ) r, F (e z) = e z) ∧
      ∀ h z, mapOfEq (F : C(X, X)) h (η z) = η ((α : Aut g) z) := by
  obtain ⟨k, hkd, hk0, hk⟩ := exists_fixing_induces Sg hg hsurj hker α
  obtain ⟨P, hP, hPs, hP0, hPfix, ε, hε, hPk⟩ :=
    exists_straightening Sg.orientation he hes hed hkd hk0
  obtain ⟨Ψ, hΨ, hΨs, hΨ0, hΨfix, -, r, a, hr, -, hΨe⟩ :=
    exists_discScale Sg.orientation he hes hed hε one_lt_two
  refine ⟨(Ψ 1)⁻¹ * (P 1 * k) * Ψ 1,
    mul_mem (mul_mem (inv_mem (hΨ 1)) (mul_mem (hP 1) hkd)) (hΨ 1),
    r, hr, fun z hz => ?_, fun h w => ?_⟩
  · show (Ψ 1).symm (P 1 (k (Ψ 1 (e z)))) = _
    rw [(hΨe z hz).1, hPk _ (hΨe z hz).2, Homeomorph.symm_apply_eq, (hΨe z hz).1]
  have hk' : (P 1 * k) (e 0) = e 0 := by
    show P 1 (k _) = _
    rw [hk0, hPfix]
  have hrel : (k : C(X, X)).HomotopicRel ((P 1 * k : X ≃ₜ X) : C(X, X)) {e 0} := ⟨{
    toFun := fun q => P q.1 (k q.2)
    continuous_toFun := hPs.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk (k.continuous.comp continuous_snd))
    map_zero_left := fun y => by simp [hP0]
    map_one_left := fun y => by simp
    prop' := fun t y hy => by
      rw [mem_singleton_iff] at hy
      subst hy
      simp [hk0, hPfix] }⟩
  have hrel' : (Ψ 1 : C(X, X)).HomotopicRel (ContinuousMap.id X) {e 0} :=
    ⟨ContinuousMap.HomotopyRel.symm {
      toFun := fun q => Ψ q.1 q.2
      continuous_toFun := hΨs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun y => by simp [hΨ0]
      map_one_left := fun y => by simp
      prop' := fun t y hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        simp [hΨfix] }⟩
  rw [mapOfEq_eq_of_conj (k := ((P 1 * k : X ≃ₜ X) : C(X, X))) hrel' (hΨfix 1) h hk'
    (ContinuousMap.ext fun y => (Ψ 1).apply_symm_apply _),
    ← mapOfEq_eq_of_homotopicRel hrel hk0 hk']
  exact hk w

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  {κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1}

/-- **Surjectivity in a capped frame.** -/
theorem surjective_frameHom (hg : 2 ≤ g)
    (hκ : o.Preserves (QuantumRep.closedModelOrientation g) κ.map)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (c : C(Circle, S)) (hc : c 1 = x₀)
    (hιb : ∀ z : Circle, κ.map (c z) = planeDisc κ (z : ℂ))
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hγ : ∀ t, (circleLoop c).cast hc.symm hc.symm t ∈ (𝓡∂ 2).boundary S)
    (hE : E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      Surface.surfaceRelator g)
    (hsurj : Surjective ((FundamentalGroup.map (⟨κ.map, κ.contMDiff_map.continuous⟩ :
      C(S, Canon.HandlebodyProfile.Surface g)) x₀).comp E.symm.toMonoidHom))
    (hker : ((FundamentalGroup.map (⟨κ.map, κ.contMDiff_map.continuous⟩ :
      C(S, Canon.HandlebodyProfile.Surface g)) x₀).comp E.symm.toMonoidHom).ker =
      Subgroup.normalClosure {Surface.surfaceRelator g}) :
    Surjective (frameHom o hx₀ E ((circleLoop c).cast hc.symm hc.symm) hγ hE) := by
  intro α
  set Φ := frameHom o hx₀ E ((circleLoop c).cast hc.symm hc.symm) hγ hE with hΦ
  let Sg : Surface.ClosedOriented (Canon.HandlebodyProfile.Surface g) g :=
    ⟨QuantumRep.closedModelOrientation g,
      Surface.isOfType_of_homeomorph_standard
        (Surface.nonempty_homeomorph_closedModel_standard g).some⟩
  set ι : C(S, Canon.HandlebodyProfile.Surface g) := ⟨κ.map, κ.contMDiff_map.continuous⟩
  have he := injective_planeDisc κ
  have hes := contMDiff_planeDisc κ
  have hed := bijective_mfderiv_planeDisc κ
  let ρ : Path (ι x₀) (planeDisc κ 0) :=
    { toFun := fun t => planeDisc κ ((1 - t : ℝ) : ℂ)
      continuous_toFun := hes.continuous.comp (by fun_prop)
      source' := by
        show planeDisc κ _ = κ.map x₀
        rw [← hc, hιb]
        simp
      target' := by simp }
  set η := (fundamentalGroupMulEquivOfPath ρ).toMonoidHom.comp
    ((FundamentalGroup.map ι x₀).comp E.symm.toMonoidHom)
  have hηsurj : Surjective η := (fundamentalGroupMulEquivOfPath ρ).surjective.comp hsurj
  have hηker : η.ker = Subgroup.normalClosure {Surface.surfaceRelator g} :=
    (MonoidHom.ker_mulEquiv_comp _ (fundamentalGroupMulEquivOfPath ρ)).trans hker
  obtain ⟨F, hFd, r, hr, hFr, hF⟩ :=
    exists_discFixing_induces Sg (by omega) he hes hed hηsurj hηker α
  obtain ⟨f, hf⟩ := exists_restrict hκ hFd (image_range_map_of_eqOn κ hr.le hFr) fun b hb => by
    obtain ⟨z, hz, hzb⟩ := image_boundary_eq κ ▸ mem_image_of_mem κ.map hb
    rw [← hzb, hFr z (by simpa [mem_sphere_zero_iff_norm.1 hz] using hr)]
  have hF0 : F (planeDisc κ 0) = planeDisc κ 0 := hFr 0 (mem_ball_self (by linarith))
  -- the restriction agrees with the automorphism modulo the word
  set β := Φ (QuotientGroup.mk f) with hβ
  have hηβ : ∀ z, η ((β : Aut g) z) = η ((α : Aut g) z) := fun z => by
    have hx₁ : F (ι x₀) = ι x₀ := by
      show F (κ.map x₀) = κ.map x₀
      rw [← hc, hιb, hFr _ (by simpa using hr)]
    let F' : C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g) := F
    have h1 : F'.comp ι = ι.comp ((f : S ≃ₜ S) : C(S, S)) :=
      ContinuousMap.ext fun y => (hf y).symm
    have hL := DFunLike.congr_fun (mapOfEq_comp ι F' (rfl : ι x₀ = ι x₀) hx₁ hx₁)
      (E.symm z)
    have hR := DFunLike.congr_fun (mapOfEq_comp ((f : S ≃ₜ S) : C(S, S)) ι (f.2.1.2 x₀ hx₀)
      (rfl : ι x₀ = ι x₀) (congrArg ι (f.2.1.2 x₀ hx₀))) (E.symm z)
    rw [MonoidHom.comp_apply, mapOfEq_rfl_apply] at hL hR
    rw [← hF hF0, hβ, hΦ, frameHom_mk]
    simp only [η, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [hR, ← mapOfEq_congr h1 hx₁ _ _, ← hL]
    exact mapOfEq_mulEquivOfPath F' hx₁ hF0 ρ (fun t => hFr _ (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [t.2.2])]
      linarith [t.2.1])) _
  have htriv : ∀ u, ((α⁻¹ * β : wordStabilizer g) : Aut g) u * u⁻¹ ∈
      Subgroup.normalClosure {Surface.surfaceRelator g} := fun u => by
    have h : (β : Aut g) u * ((α : Aut g) u)⁻¹ ∈
        Subgroup.normalClosure {Surface.surfaceRelator g} := by
      rw [← hηker, MonoidHom.mem_ker, map_mul, map_inv, hηβ, mul_inv_cancel]
    have hle : Subgroup.normalClosure {Surface.surfaceRelator g} ≤
        (Subgroup.normalClosure {Surface.surfaceRelator g}).comap
          ((α⁻¹ : wordStabilizer g) : Aut g).toMonoidHom :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (by
        rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
          show ((α⁻¹ : wordStabilizer g) : Aut g) (Surface.surfaceRelator g) =
            Surface.surfaceRelator g from (α⁻¹).2]
        exact Subgroup.subset_normalClosure rfl))
    have h' : ((α⁻¹ : wordStabilizer g) : Aut g) ((β : Aut g) u * ((α : Aut g) u)⁻¹) ∈
        Subgroup.normalClosure {Surface.surfaceRelator g} := hle h
    rw [map_mul, map_inv, InvMemClass.coe_inv, MulAut.inv_apply_self] at h'
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
    exact h'
  obtain ⟨j, hj⟩ := JohnsonKernel.mem_zpowers_relatorConj_of_trivial hg _ htriv
  obtain ⟨Ψ', hΨ', -, -, -, -, r', a', hr', -, hΨe'⟩ :=
    exists_discScale (QuantumRep.closedModelOrientation g) he hes hed (show (0 : ℝ) < 1 / 3 by
      norm_num) one_lt_two
  obtain ⟨T, -, -, -, -, t, -, ht⟩ :=
    exists_turnClass hx₀ c hc hιb E hγ hE hκ (hΨ' 1) hr' hΨe' j
  refine ⟨QuotientGroup.mk f * (QuotientGroup.mk t)⁻¹, ?_⟩
  rw [map_mul, map_inv, ← hβ, ht, show relatorConj g ^ j = α⁻¹ * β from hj]
  group

end FiniteTypeFoundations.MoritaCore
