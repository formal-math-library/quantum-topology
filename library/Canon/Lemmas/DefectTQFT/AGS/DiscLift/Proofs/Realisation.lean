import Canon.Lemmas.ConfigurationSpace.StandardLoops
import Canon.Lemmas.DefectTQFT.AGS.DiscLift.Proofs.BoundaryKernel
import Canon.Lemmas.DefectTQFT.AGS.DiscLift.Proofs.DiscFixing
import Canon.Lemmas.DefectTQFT.AGS.DiscLift.Proofs.RimTwist
import Canon.Lemmas.DefectTQFT.AGS.DiscLift.Proofs.PunctureGenerators
import Canon.Lemmas.FurtherTheory.AGS.Lift

/-!
# Lifts are realised by diffeomorphisms of the surface without the disc

## Main results

* `DefectTQFT.AGS.CiliumDisc.exists_boundaryFixing_of_isLift`
-/

open Set Metric Topology FundamentalGroup Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.AGS.CiliumDisc

section Restrict

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}
  {e : FatGraph (_root_.AGS.graphPattern g m) o} (D : CiliumDisc e)

/-- A homeomorphism that fixes the disc, on the surface without the disc. -/
def restrict {h : S ≃ₜ S} (hh : EqOn h id (D.toFun '' closedBall 0 1)) : D.Compl ≃ₜ D.Compl :=
  h.subtype fun x => not_congr (by
    have hb : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, h (D.toFun v) = D.toFun v :=
      fun v hv => hh ⟨v, ball_subset_closedBall hv, rfl⟩
    refine ⟨fun ⟨v, hv, hx⟩ => ⟨v, hv, ?_⟩, fun ⟨v, hv, hx⟩ => ⟨v, hv, ?_⟩⟩
    · rw [← hx, hb v hv]
    · exact h.injective ((hb v hv).trans hx))

variable {D} {c : Path (D.graphMap (basePoint _)) D.rimPoint} {h h' : S ≃ₜ S}
  {ρ ρ' : MulAut (FreeGroup (Fin (2 * g + m)))}

/-- The boundary of the disc is fixed. -/
theorem restrict_rimPoint (hh : EqOn h id (D.toFun '' closedBall 0 1)) :
    D.restrict hh D.rimPoint = D.rimPoint :=
  Subtype.ext (hh ⟨_, by simp [EuclideanSpace.norm_eq], rfl⟩)

/-- If the loops of the graph generate the fundamental group of the surface without the disc freely,
every homeomorphism that fixes the disc acts by an automorphism of the free group. -/
theorem exists_induces (hJ : Bijective (D.loopHom c))
    (hh : EqOn h id (D.toFun '' closedBall 0 1)) : ∃ ρ, D.Induces c h ρ := by
  let E := MulEquiv.ofBijective (D.loopHom c) hJ
  let k : C(D.Compl, D.Compl) := D.restrict hh
  have hk : k D.rimPoint = D.rimPoint := restrict_rimPoint hh
  have hK : Bijective (Concat.map k hk) := MulOpposite.opEquiv.bijective.comp
    (((D.restrict hh).bijective_mapOfEq hk).comp MulOpposite.opEquiv.symm.bijective)
  exact ⟨(E.trans (MulEquiv.ofBijective _ hK)).trans E.symm, k, hk, fun x => rfl, fun a =>
    (E.apply_symm_apply _).symm⟩

/-- The actions compose. -/
theorem Induces.mul (H : D.Induces c h ρ) (H' : D.Induces c h' ρ') :
    D.Induces c (h * h') (ρ * ρ') := by
  obtain ⟨k, hk, hkh, hkρ⟩ := H
  obtain ⟨k', hk', hkh', hkρ'⟩ := H'
  refine ⟨k.comp k', (congrArg k hk').trans hk, fun x => (hkh _).trans (congrArg h (hkh' x)),
    fun a => ?_⟩
  rw [MulAut.mul_apply, ← hkρ, ← hkρ']
  exact MulOpposite.unop_injective (DFunLike.congr_fun (mapOfEq_comp k' k hk' hk _) _).symm

variable (D) in
/-- The loops of the graph in the surface without the disc are those in the surface. -/
theorem map_val_loopHom (c : Path (D.graphMap (basePoint _)) D.rimPoint)
    (a : FreeGroup (Fin (2 * g + m))) :
    (Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D.Compl, S)) rfl (D.loopHom c a)).unop =
      fundamentalGroupMulEquivOfPath (c.map continuous_subtype_val)
        (Concat.map e.toMap rfl (graphClassHom _ a)).unop := by
  refine (StableMappingClass.mapOfEq_mulEquivOfPath _ rfl rfl c _).trans ?_
  exact congrArg _ (DFunLike.congr_fun (mapOfEq_comp (x := basePoint _) D.graphMap
    (⟨Subtype.val, continuous_subtype_val⟩ : C(D.Compl, S)) rfl rfl rfl)
      (graphClassHom _ a).unop)

/-- The action on the fundamental group of the surface itself. -/
theorem Induces.exists_mapOfEq (H : D.Induces c h ρ) :
    ∃ hx : h (D.rimPoint : S) = D.rimPoint, ∀ a,
      fundamentalGroupMulEquivOfPath (c.map continuous_subtype_val)
          (Concat.map e.toMap rfl (graphClassHom _ (ρ a))).unop =
        mapOfEq (h : C(S, S)) hx (fundamentalGroupMulEquivOfPath (c.map continuous_subtype_val)
          (Concat.map e.toMap rfl (graphClassHom _ a)).unop) := by
  obtain ⟨k, hk, hkh, hkρ⟩ := H
  let ι : C(D.Compl, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hx : h (ι D.rimPoint) = ι D.rimPoint := (hkh _).symm.trans (congrArg Subtype.val hk)
  refine ⟨hx, fun a => ?_⟩
  have h2 : mapOfEq ι rfl (mapOfEq k hk (D.loopHom c a).unop) =
      mapOfEq (h : C(S, S)) hx (mapOfEq ι rfl (D.loopHom c a).unop) := by
    rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply]
    exact StableMappingClass.map_mapOfEq_of_semiconj ι k h hkh hk hx _
  rw [← map_val_loopHom, ← map_val_loopHom, ← hkρ]
  exact h2

/-- The action on the fundamental group of the surface without the disc gives the one on that of the
surface up to a change of base point. -/
theorem Induces.isInducedAlong (H : D.Induces c h ρ) : IsInducedAlong e.toMap h ρ := by
  obtain ⟨hx, hρ⟩ := H.exists_mapOfEq
  let c' : Path (e.toMap (basePoint _)) (D.rimPoint : S) := c.map continuous_subtype_val
  have hc' : ∀ y, fundamentalGroupMulEquivOfPath c' (fundamentalGroupMulEquivOfPath c'.symm y) =
      y := fun y => by
    rw [← fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_congr
      (q := Path.refl _) ⟨(Path.Homotopy.reflSymmTrans c').symm⟩,
      fundamentalGroupMulEquivOfPath_refl]
  refine ⟨((c'.map h.continuous).cast rfl hx.symm).trans c'.symm, fun a =>
    MulOpposite.unop_injective ((fundamentalGroupMulEquivOfPath c').injective ((hρ a).trans ?_))⟩
  refine (StableMappingClass.mapOfEq_mulEquivOfPath (h : C(S, S)) rfl hx c' _).trans ?_
  exact (hc' _).symm.trans (congrArg _ (fundamentalGroupMulEquivOfPath_trans _ _ _).symm)

end Restrict

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}
  {e : FatGraph (_root_.AGS.graphPattern g m) o} {D : CiliumDisc e}
  {c : Path (D.graphMap (basePoint _)) D.rimPoint} {f : Surface.diffeoGroup o (∅ : Set S)}
  {ρ : MulAut (FreeGroup (Fin (2 * g + m)))}

/-- **Every lift comes from a diffeomorphism of the surface without the disc** that fixes the
boundary. -/
theorem exists_boundaryFixing_of_isLift (hJ : Bijective (D.loopHom c)) (hc : D.IsCiliumPath c)
    (hf : IsLift g m e f ρ) :
    ∃ h ∈ D.boundaryFixing, Homeomorph.IsotopicThrough ⊤ h f ∧ D.Induces c h ρ := by
  obtain ⟨hS, he, hρ, γ, hγ⟩ := hf
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let ι : C(D.Compl, S) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F, hF, hFd, hFf, hFu, hFact⟩ := exists_fixing_disc D.isOpenEmbedding D.isLocalDiffeomorph
    f.2 γ (by simp [EuclideanSpace.norm_eq]) (c.map ι.continuous)
  obtain ⟨τ, hτ⟩ := exists_induces hJ hFd
  have hτm : τ ∈ boundaryMod g m :=
    ⟨hτ.apply_markedBoundaryWord hJ hc hFd, hτ.exists_perm hS he hJ hc hFd⟩
  have hι : ∀ a, Concat.map ι rfl (D.loopHom c (τ a)) = Concat.map ι rfl (D.loopHom c (ρ a)) := by
    intro a
    obtain ⟨_, h⟩ := hτ.exists_mapOfEq
    refine MulOpposite.unop_injective ?_
    rw [map_val_loopHom, map_val_loopHom]
    refine (h a).trans ((hFact _).trans ?_)
    rw [hγ, ← mapOfEq_rfl_apply]
    rfl
  obtain ⟨n, hn⟩ := exists_eq_conj_zpow_of_mem_boundaryMod (mul_mem (inv_mem hτm) hρ) fun a => by
    let θ : FreeGroup (Fin (2 * g + m)) →* Concat D.Compl D.rimPoint :=
      (D.loopHom c).comp τ.toMonoidHom
    have hθ : Bijective θ := hJ.comp τ.bijective
    have hθw : θ (markedBoundaryWord g m) = D.loopHom c (markedBoundaryWord g m) :=
      congrArg (D.loopHom c) hτm.1
    have h1 : θ ((τ⁻¹ * ρ) a * a⁻¹) ∈ Subgroup.normalClosure {Concat.mk D.boundaryLoop} :=
      mem_normalClosure_rim D.isOpenEmbedding (fun t => rfl) (by
        rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one]
        refine Eq.trans ?_ (hι a).symm
        exact congrArg (fun x => Concat.map ι rfl (D.loopHom c x)) (τ.apply_symm_apply (ρ a)))
    have h2 : Subgroup.normalClosure {Concat.mk D.boundaryLoop} ≤
        Subgroup.normalClosure {θ (markedBoundaryWord g m)} :=
      Subgroup.normalClosure_le_normal (singleton_subset_iff.2 (by
        rw [hθw]
        rcases hc with hc | hc <;> rw [hc]
        · exact Subgroup.subset_normalClosure rfl
        · exact inv_mem_iff.1 (Subgroup.subset_normalClosure rfl)))
    have h3 := h2 h1
    rw [← image_singleton, ← Subgroup.map_normalClosure _ θ hθ.2] at h3
    obtain ⟨z, hz, hza⟩ := h3
    rwa [← hθ.1 hza]
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, D.loopHom c (markedBoundaryWord g m) ^ n =
      Concat.mk D.boundaryLoop ^ ε := by
    rcases hc with hc | hc <;> rw [hc]
    · exact ⟨n, rfl⟩
    · exact ⟨-n, by rw [inv_zpow, zpow_neg]⟩
  obtain ⟨T, hT, hTd, hTi, hTact⟩ := exists_rimTwist o D.isOpenEmbedding D.isLocalDiffeomorph
    (l := D.boundaryLoop) (fun t => rfl) ε
  have hTρ : D.Induces c T (MulAut.conj (markedBoundaryWord g m ^ n)) := by
    refine ⟨D.restrict hTd, restrict_rimPoint hTd, fun x => rfl, fun a => ?_⟩
    rw [hTact _ (fun x => rfl), ← hε, MulAut.conj_apply, map_mul, map_mul, map_inv, map_zpow]
  refine ⟨F * T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x hx => (congrArg F (hTd hx)).trans (hFd hx)
  · exact (Surface.contMDiff_of_mem_diffeoGroup (mul_mem hF hT)).contMDiffOn
  · exact (Surface.contMDiff_of_mem_diffeoGroup (inv_mem (mul_mem hF hT))).contMDiffOn
  · simpa using hFf.mul hTi
  · have := hτ.mul hTρ
    rwa [← hn, mul_inv_cancel_left] at this

/-- **The lifts are the actions of the diffeomorphisms of the surface without the disc** that fix
the boundary. -/
theorem isLift_iff_of_bijective (hS : Surface.IsOfType S g 0 m) (he : IsCiliumFilled e)
    (hJ : Bijective (D.loopHom c)) (hc : D.IsCiliumPath c) :
    IsLift g m e f ρ ↔
      ∃ h ∈ D.boundaryFixing, Homeomorph.IsotopicThrough ⊤ h f ∧ D.Induces c h ρ := by
  refine ⟨exists_boundaryFixing_of_isLift hJ hc, fun ⟨h, hh, hi, H⟩ => ⟨hS, he,
    ⟨H.apply_markedBoundaryWord hJ hc hh.1, H.exists_perm hS he hJ hc hh.1⟩, ?_⟩⟩
  obtain ⟨K⟩ := hi.symm
  exact H.isInducedAlong.of_homotopy K.toHomotopy

end DefectTQFT.AGS.CiliumDisc
