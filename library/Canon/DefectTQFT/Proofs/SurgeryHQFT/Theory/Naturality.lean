/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Reindex
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.RelabelEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.TrackConj
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Relabel

/-!
# Naturality of the map of a coloured system

If a homeomorphism of bordisms is, on each end, a diffeomorphism followed by the last map of a
smoothing track, and carries one coloured system to a regular one with the tetrahedra counted in
another order, then the map of the first intertwines the transports of the two diffeomorphisms
with the map of the dual graph of the second.

## Main results

* `DefectTQFT.SurgeryHQFT.transport_comp_map`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB Set Function
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem MappingCylinder

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {R R' S S' : DecoratedSurface C}

include hZ

/-- **The map of a coloured system is natural.** -/
theorem transport_comp_map {V' : BordismB S.surface S'.surface}
    {V : BordismB R.surface R'.surface}
    {T' : TetraSystem V'.carrier ((𝓡∂ (2 + 1)).boundary V'.carrier)} {d' : T'.DualData C}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hT : T.IsRegular)
    {d : T.DualData C} (hd : d.MarksMatch) (G : CobordismGraph (S := R) (S' := R') V)
    (hG : G.figure = (d.ribbons hT hd).figure)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier)
    (hf : S.surface.orientation.Preserves R.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = R.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian S R f)
    (f' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier)
    (hf' : S'.surface.orientation.Preserves R'.surface.orientation f')
    (hm' : MarkedPoint.map f' '' S'.marks = R'.marks)
    (h' : IgnoresWeights map ∨ KeepsLagrangian S' R' f')
    (Φ : V'.carrier ≃ₜ V.carrier)
    (hΦ : Φ '' (𝓡∂ (2 + 1)).boundary V'.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    {q : ℝ → R.surface.carrier → R.surface.carrier}
    {q' : ℝ → R'.surface.carrier → R'.surface.carrier} (hq : IsSmoothingTrack R q)
    (hq' : IsSmoothingTrack R' q') (hin : ∀ y, Φ (V'.inEnd y) = V.inEnd (q 1 (f y)))
    (hout : ∀ y, Φ (V'.outEnd y) = V.outEnd (q' 1 (f' y)))
    {σ : Fin T'.card ≃ Fin T.card} (hσ : IsReindex (T'.map Φ hΦ) T σ)
    (ho : ∀ a, d.obj (σ a.1, a.2) = d'.obj a)
    (hc : ∀ t, Arrow.mk (d.coupon (σ t)) = Arrow.mk (d'.coupon t)) {n n' : ℤ}
    (hn : IgnoresWeights map ∨ n' = n) {g : obj S ⟶ obj S'}
    (hg : d'.IsGraphMap map n' g) :
    g ≫ (diffeoTransport hZ f' hf' hm' h').hom =
      (diffeoTransport hZ f hf hm h).hom ≫ map ⟨V, G, n⟩ := by
  obtain ⟨e, hB, r, r', hT', hd', G', hr, hr', hin', hout', hG', rfl⟩ := hg
  have hf₂ : R'.surface.orientation.Preserves S'.surface.orientation f'.symm :=
    (pushIso f' hf' hm').symm.preserves
  have hm₂ : MarkedPoint.map f'.symm '' R'.marks = S'.marks :=
    (pushIso f' hf' hm').symm.image_marks
  have h₂ : IgnoresWeights map ∨ KeepsLagrangian R' S' f'.symm :=
    h'.imp id fun hk => (⟨f', hf', hm', hk⟩ : SurfaceIso S' R').symm.comap_lagrangian
  obtain ⟨Ga, hfa, -, hGa⟩ := exists_relabelIn hZ f hf hm h G
  obtain ⟨Gb, hfb, -, hGb⟩ := exists_relabelOut hZ f'.symm hf₂ hm₂ h₂ Ga
  -- the homeomorphism onto the first bordism
  have hE : (Φ.symm.trans e) '' (𝓡∂ (2 + 1)).boundary V.carrier =
      (𝓡∂ (2 + 1)).boundary V'.carrier := by
    show (e ∘ Φ.symm) '' _ = _
    rw [image_comp, ← hΦ, ← image_comp Φ.symm Φ, Φ.symm_comp_self, image_id, hB]
  have hσE : IsReindex (T'.map e hB) (T.map (Φ.symm.trans e) hE) σ := fun t => by
    refine ⟨ContinuousMap.ext fun x => ?_, (hσ t).2⟩
    show e (Φ.symm (T.cell (σ t) x)) = e (T'.cell t x)
    exact congrArg e ((congrArg Φ.symm (DFunLike.congr_fun (hσ t).1 x)).trans
      (Φ.symm_apply_apply _))
  have hTE : (T.map (Φ.symm.trans e) hE).IsRegular := hσE.isRegular hT'
  have hdE : (d.map (Φ.symm.trans e) hE).MarksMatch :=
    hσE.marksMatch (d := d'.map e hB) ho hd'
  have hfE : G'.figure = ((d.map (Φ.symm.trans e) hE).ribbons hTE hdE).figure :=
    hG'.trans (hσE.figure_eq (d := d'.map e hB) (d' := d.map (Φ.symm.trans e) hE) ho hc hT' hTE
      hd' hdE).symm
  -- on the ends it is the last map of a smoothing track
  have hs : IsSmoothingTrack S fun t => r t ∘
      fun y => f.symm ((Equiv.ofBijective (q t) (hq.bijective t)).symm (f y)) :=
    hr.comp (hq.symm.conj f hm)
  have hs' : IsSmoothingTrack S' fun t => r' t ∘
      fun y => f'.symm ((Equiv.ofBijective (q' t) (hq'.bijective t)).symm (f' y)) :=
    hr'.comp (hq'.symm.conj f' hm')
  let W := (V.relabelIn f hf).relabelOut f'.symm hf₂
  have hEin : ∀ y, (Φ.symm.trans e) (W.inEnd y) = V'.inEnd (r 1 (f.symm
      ((Equiv.ofBijective (q 1) (hq.bijective 1)).symm (f y)))) := fun y => by
    rw [← hin']
    show e (Φ.symm (V.inEnd (f y))) = _
    refine congrArg e (Φ.symm_apply_eq.2 ?_)
    rw [hin, f.apply_symm_apply]
    exact congrArg V.inEnd ((Equiv.ofBijective (q 1) (hq.bijective 1)).apply_symm_apply _).symm
  have hEout : ∀ y, (Φ.symm.trans e) (W.outEnd y) = V'.outEnd (r' 1 (f'.symm
      ((Equiv.ofBijective (q' 1) (hq'.bijective 1)).symm (f' y)))) := fun y => by
    rw [← hout']
    show e (Φ.symm (V.outEnd (f' y))) = _
    refine congrArg e (Φ.symm_apply_eq.2 ?_)
    rw [hout, f'.apply_symm_apply]
    exact congrArg V.outEnd
      ((Equiv.ofBijective (q' 1) (hq'.bijective 1)).apply_symm_apply _).symm
  have hTW : IsRegular (W := W) T := hT.relabel
  have hdW : DualData.MarksMatch (W := W) d := hd.relabel hm hm₂
  have hfW : Gb.figure = (DualData.ribbons (W := W) d hTW hdW).figure :=
    (hfb.trans (hfa.trans hG)).trans (DualData.figure_relabel hT hd hm hm₂).symm
  obtain ⟨u, hu, hu1⟩ := hs.exists_isEndTrack fun p hp =>
    isLocalDiffeomorphAt_inEnd (V := W) hdW hTW hTE hEin (fun p hp => hs.apply_pt p hp 1) hp
  obtain ⟨u', hu', hu1'⟩ := hs'.exists_isEndTrack fun p hp =>
    isLocalDiffeomorphAt_outEnd (V := W) hdW hTW hTE hEout (fun p hp => hs'.apply_pt p hp 1) hp
  have hiso : DecoratedCobordism.IsDiffeomorphic (⟨W, Gb, n⟩ : DecoratedCobordism S S')
      ⟨V', G', n⟩ :=
    isDiffeomorphic_of_homeomorph (M := ⟨W, Gb, n⟩) (M' := ⟨V', G', n⟩) (Φ.symm.trans e) hE hTW
      hTE hdW hdE hfW hfE hu hu' (fun y => by rw [hu1]; exact hEin y)
      (fun y => by rw [hu1']; exact hEout y) rfl
  have hweight : map ⟨V', G', n'⟩ = map ⟨V', G', n⟩ := by
    rcases hn with hn | rfl
    · exact (hn ⟨V', G', n'⟩ n).symm
    · rfl
  have hcancel : diffeoTransport hZ f'.symm hf₂ hm₂ h₂ ≪≫ diffeoTransport hZ f' hf' hm' h' =
      Iso.refl (obj R') :=
    (diffeoTransport_trans hZ (e := Diffeomorph.refl (𝓡 2) R'.surface.carrier ∞)
      (fun a => (f'.apply_symm_apply a).symm) hf₂ hm₂ hf' hm' (SurfaceIso.refl R').preserves
      (SurfaceIso.refl R').image_marks h₂ h' (Or.inr (keepsLagrangian_refl R'))).symm.trans
      (diffeoTransport_refl hZ (fun _ => rfl) _ _ _)
  change map (⟨V', G', n'⟩ : DecoratedCobordism S S') ≫ _ = _
  rw [hweight, ← hZ.map_congr _ _ hiso, hGb, hGa, Category.assoc, Category.assoc]
  exact congrArg _ ((congrArg (map (⟨V, G, n⟩ : DecoratedCobordism R R') ≫ ·)
    (congrArg Iso.hom hcancel)).trans (Category.comp_id _))

end DefectTQFT.SurgeryHQFT

end
