/-
A separating curve that crosses a curve twice, in a free quotient that kills that curve.
-/
import Canon.Bridge.Proofs.Surface.SeparatingHandles
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.GroupTheory.FreeGroup.CommutatorWord
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CrossingWord

/-!
# A separating curve in a free quotient

A separating simple closed curve of a closed surface of genus two dies in every commutative
quotient of the group of the surface. If it crosses a curve `C` that does not separate in two
points, then under a homomorphism onto a free group of rank two that kills `C` it goes to a
conjugate of the commutator of a power of a member of a basis with the other member.

## Main results

* `Surface.IsOfType.map_eq_one_of_separates`
* `Surface.IsOfType.exists_commutator_word`
-/

open Function Set Topology FundamentalGroup Surface.FiniteOrderSimple Manifold3.SeifertIsotopy
open DefectTQFT.AGS (outsideBand exists_isOfType_outside)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S]

/-- **A separating curve dies in commutative quotients.** -/
theorem IsOfType.map_eq_one_of_separates (hS : IsOfType S 2 0 0) (c : C(Circle, S))
    (hc : Injective c) (hsep : ¬ IsPreconnected (range c)ᶜ) {b : S} {G : Type} [CommGroup G]
    (χ : FundamentalGroup S b →* G) {w : FundamentalGroup S b} (hw : RepresentsLoop w c) :
    χ w = 1 := by
  have := hS.t2Space
  have := hS.connectedSpace
  have := hS.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨M, _, _, _, _, _, _, _, o, U, Ψ, e, -, hcore⟩ := hS.exists_band_model
    ⟨c, (c.continuous.isClosedEmbedding hc).isEmbedding, rfl⟩
  have hΦ := isOpenEmbedding_annulusMap Ψ
  obtain ⟨m, -, A, -, -, -, -, -, hAU, -, htA, -, hpA, -, -⟩ := exists_sides Ψ o (by
    rw [hcore, ← e.image_compl]
    exact fun hp => hsep (by simpa using hp.image e.symm e.symm.continuous.continuousOn))
  let γA : C(Circle, ↥A) := ⟨fun z => ⟨annulusMap Ψ (z, 0), (hAU _).2 le_rfl⟩,
    (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨eA, heA⟩ := htA.exists_mulEquiv_circleClass γA
    (fun z z' h => (Prod.mk.inj (hΦ.injective
      (show annulusMap Ψ (z, 0) = annulusMap Ψ (z', 0) from
        congrArg (fun a : ↥A => (a : M)) h))).1) fun z => hpA _ ⟨(z, 0), rfl, rfl⟩
  let iA : C(↥A, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(M, S) := ⟨e.symm, e.symm.continuous⟩
  let q := PathConnectedSpace.somePath (i (coreMap Ψ 1)) b
  let ξ : FundamentalGroup M (coreMap Ψ 1) →* G :=
    (χ.comp (fundamentalGroupMulEquivOfPath q).toMonoidHom).comp
      (FundamentalGroup.map i (coreMap Ψ 1))
  have hξ : ξ (circleClass (coreMap Ψ)) = 1 := by
    let θ : FreeGroup (Fin m ⊕ Fin m) →* G :=
      (ξ.comp (FundamentalGroup.map iA (γA 1))).comp eA.symm.toMonoidHom
    have h : θ (surfaceRelator m) = 1 := by
      rw [surfaceRelator, map_list_prod, List.map_ofFn, List.prod_eq_one fun x hx => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        simp]
    rw [← h]
    show _ = ξ (FundamentalGroup.map iA (γA 1) (eA.symm (surfaceRelator m)))
    rw [← heA, MulEquiv.symm_apply_apply]
    rfl
  have h0 : RepresentsLoop (fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map i (coreMap Ψ 1) (circleClass (coreMap Ψ)))) (i.comp (coreMap Ψ)) :=
    (representsLoop_mulEquivOfPath_iff q).2 ((representsLoop_circleClass _).map i)
  have hr : range (i.comp (coreMap Ψ)) = range c := by
    rw [ContinuousMap.coe_comp, range_comp,
      show range (coreMap Ψ) = core Ψ from (core_eq_range Ψ).symm, hcore]
    exact e.symm_image_image _
  have hinj : Injective (i.comp (coreMap Ψ)) := e.symm.injective.comp fun z z' h =>
    (Prod.mk.inj (hΦ.injective h)).1
  rcases h0.of_range_eq hinj hc hr with h | h <;> rw [RepresentsLoop.map_eq χ hw h]
  · exact hξ
  · rw [map_inv, inv_eq_one]
    exact hξ

/-- **A separating curve that crosses a killed curve twice is a commutator.** Let a homomorphism
of the group of a closed surface of genus two onto a free group of rank two kill a simple closed
curve `C` that does not separate. A separating simple closed curve that meets `C` in two points
goes to a conjugate of the commutator of a power of a member of a basis and the other member. -/
theorem IsOfType.exists_commutator_word (hS : IsOfType S 2 0 0) {C : Set S}
    (hC : IsSimpleClosedCurve C) (hcon : IsPreconnected Cᶜ) (c : C(Circle, S))
    (hc : Injective c) (hsep : ¬ IsPreconnected (range c)ᶜ) (h2 : (range c ∩ C).ncard = 2) {b : S}
    (ρ : FundamentalGroup S b →* FreeGroup (Fin 2)) (hρ : Surjective ρ)
    (hkill : ∀ (y : S) (v : Path b y) (r : Path y y), (∀ t, r t ∈ C) →
      ρ (fromPath (Path.Homotopic.Quotient.mk ((v.trans r).trans v.symm))) = 1)
    {w : FundamentalGroup S b} (hw : RepresentsLoop w c) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (n : ℤ),
      IsConj (ρ w) (φ (.of 0 ^ n * .of 1 * (.of 0 ^ n)⁻¹ * (.of 1)⁻¹)) := by
  have := hS.connectedSpace
  have := hS.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨M, _, _, _, _, _, _, _, o, U, Ψ, e, hM, hcore⟩ := hS.exists_band_model hC
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hΦ := isOpenEmbedding_annulusMap Ψ
  have hcon' : IsPreconnected (core Ψ)ᶜ := by
    rw [hcore, ← e.image_compl]
    exact hcon.image e e.continuous.continuousOn
  -- the outside of the band
  obtain ⟨k, -, hO⟩ := exists_isOfType_outside Ψ o hM hcon'
  have : ConnectedSpace ↥(outsideBand Ψ) := hO.connectedSpace
  have : LocallyPathConnectedSpace ↥(outsideBand Ψ) := hO.locallyPathConnectedSpace
  have hOc : IsPathConnected (outsideBand Ψ) := isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have hx : coreMap Ψ 1 ∈ outsideBand Ψ :=
    (DefectTQFT.AGS.annulusMap_mem_outsideBand Ψ _).2 (by simp)
  obtain ⟨g, htop, hword⟩ := exists_crossing_word hΦ hOc hx
  -- carried to the base point
  let i : C(M, S) := ⟨e.symm, e.symm.continuous⟩
  let q := PathConnectedSpace.somePath (i (coreMap Ψ 1)) b
  let f : FundamentalGroup M (coreMap Ψ 1) →* FundamentalGroup S b :=
    (fundamentalGroupMulEquivOfPath q).toMonoidHom.comp (FundamentalGroup.map i (coreMap Ψ 1))
  have hf : Surjective f :=
    (fundamentalGroupMulEquivOfPath q).surjective.comp (map_homeomorph_bijective e.symm _).2
  let d : C(Circle, M) := ⟨fun z => e (c z), e.continuous.comp c.continuous⟩
  obtain ⟨w', hw'⟩ : ∃ w' : FundamentalGroup M (coreMap Ψ 1), RepresentsLoop w' d :=
    exists_representsLoop _ d
  have hconj : IsConj (ρ w) (ρ.comp f w') := by
    refine ρ.map_isConj (hw.isConj ((representsLoop_mulEquivOfPath_iff q).2 ?_))
    convert hw'.map i
    ext z
    exact (e.symm_apply_apply (c z)).symm
  have hker : ∀ v ∈ loopsIn (annulusMap Ψ '' (univ ×ˢ {0}))
      (show coreMap Ψ 1 ∈ annulusMap Ψ '' (univ ×ˢ {(0 : ℝ)}) from ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩),
      ρ.comp f v = 1 := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
    rw [← hkill _ q.symm ((r.map continuous_subtype_val).map i.continuous) fun t => ?_]
    · refine congrArg ρ ?_
      simp [f, fundamentalGroupMulEquivOfPath_apply, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
      rfl
    · obtain ⟨p, ⟨-, hp⟩, he⟩ := (r t).2
      obtain ⟨y, hy, hye⟩ := hcore.le ⟨p, hp, rfl⟩
      show e.symm (r t : M) ∈ C
      rwa [← he, ← hye, e.symm_apply_apply]
  -- the two crossings
  obtain ⟨u, v, huv, hpair⟩ := Set.ncard_eq_two.1 h2
  obtain ⟨⟨z₁, rfl⟩, -⟩ := hpair.ge (mem_insert u _)
  obtain ⟨⟨z₂, rfl⟩, -⟩ := hpair.ge (mem_insert_of_mem _ rfl)
  have hcross : ∀ z, d z ∈ annulusMap Ψ '' (univ ×ˢ {(0 : ℝ)}) ↔ z = z₁ ∨ z = z₂ := by
    intro z
    rw [show annulusMap Ψ '' (univ ×ˢ {(0 : ℝ)}) = core Ψ by
      congr 1; ext p; simp, hcore]
    show e (c z) ∈ e '' C ↔ _
    rw [e.injective.mem_set_image]
    refine ⟨fun h => (hpair.le ⟨mem_range_self z, h⟩).imp (@hc _ _) (@hc _ _), ?_⟩
    rintro (rfl | rfl)
    exacts [(hpair.ge (mem_insert _ _)).2, (hpair.ge (mem_insert_of_mem _ rfl)).2]
  obtain ⟨h₁, h₂, h₃, ⟨hh₁, hh₂, hh₃⟩, j, l, hj, hwd⟩ :=
    hword (ρ.comp f) hker d z₁ z₂ (fun h => huv (congrArg c h)) hcross w' hw'
  obtain ⟨φ, n, h⟩ := FreeGroup.exists_isConj_commutator_of_two_crossings (ρ.comp f)
    (hρ.comp hf) _ g htop (fun x hx' y hy' => commutatorElement_eq_one_iff_commute.1 (by
      rw [← map_commutatorElement]
      refine Subgroup.normalClosure_le_normal (N := (ρ.comp f).ker) (singleton_subset_iff.2 ?_)
        (commutator_loopsIn_outsideBand_le Ψ o hM hcon' hx
          (Subgroup.commutator_mem_commutator hx' hy'))
      exact hker _ (mk_mem_loopsIn _ (circleLoop (coreMap Ψ))
        fun t => ⟨(_, 0), ⟨trivial, rfl⟩, rfl⟩)))
    hh₁ hh₂ hh₃ hj hwd fun χ => hM.map_eq_one_of_separates d (e.injective.comp hc) (by
      rw [show range d = e '' range c from range_comp e c, ← e.image_compl]
      exact fun hp => hsep (by simpa using hp.image e.symm e.symm.continuous.continuousOn)) χ hw'
  exact ⟨φ, n, hconj.trans h⟩

end Surface

end
