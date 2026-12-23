/-
Diffeomorphisms of a punctured surface with an inner action are smoothly isotopic to the identity.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.ClosedIsotopy
import Canon.Bridge.Proofs.Surface.PunctureNormal.Extension
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.FamilyIsotopy
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PointPush.Unique
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.SmoothIsotopyComap
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer
import Canon.Surface.Torus

/-!
# Baer's theorem for punctured surfaces in the smooth category

Let `U` be a closed surface less finitely many points.  A diffeomorphism of `U` which fixes the
points, extended continuously, and acts on the fundamental group of `U` as an inner automorphism is
smoothly isotopic to the identity.

Route: induction on the number of points, as for homeomorphisms
(`Surface.isotopicThrough_one_of_finite_compl`), with smooth isotopies, after a move near the
point which makes the map extend smoothly (`Surface.exists_smoothIsotopic_extension`): on the closed
surface
`Surface.ClosedOriented.bijective_toHomeoMod`, at a point
`Surface.smoothIsotopicThrough_of_homotopic_tracks`, and translations on the torus and the annulus.

## Main results

* `Surface.ClosedOriented.smoothIsotopicThrough_one_of_inner`: the theorem.
-/

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map fromPath)
open Homeomorph (IsotopicThrough fixing)

noncomputable section

namespace Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] {g : ℕ}

/-- **Baer's theorem, smooth and with punctures.** A diffeomorphism of a closed surface less
finitely many points, which fixes them and acts on the fundamental group as an inner automorphism,
is smoothly isotopic to the identity. -/
theorem ClosedOriented.smoothIsotopicThrough_one_of_inner (Sg : ClosedOriented M g) {f : M ≃ₜ M}
    (U : Opens M) (hU : ((U : Set M)ᶜ).Finite) (hfix : ∀ q ∉ U, f q = q) (fU : U ≃ₜ U)
    (hfd : fU ∈ diffeoGroup (Sg.orientation.restrictOpens U) (∅ : Set U))
    (hfU : ∀ x, (fU x : M) = f x)
    (hinner : ∀ x, fU.Induces (MonoidHom.id (FundamentalGroup U x)) 1) :
    SmoothIsotopicThrough (𝓡 2) (diffeoGroup (Sg.orientation.restrictOpens U) (∅ : Set U))
      fU 1 := by
  induction hn : ((U : Set M)ᶜ).ncard generalizing U f with
  | zero =>
    have huniv : ∀ x, x ∈ U := fun x => by
      by_contra hx
      exact (ncard_ne_zero_of_mem (show x ∈ (U : Set M)ᶜ from hx) hU) hn
    let d : U ≃ₜ M :=
      (Homeomorph.setCongr (eq_univ_of_forall huniv)).trans (Homeomorph.Set.univ M)
    have hd : ∀ x, f (d x) = d (fU x) := fun x => (hfU x).symm
    have hsub : ∀ z : U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → M) z :=
      Manifold.isLocalDiffeomorph_subtype_val U
    have hf : f ∈ diffeoGroup Sg.orientation (∅ : Set M) := by
      refine mem_diffeoGroup_empty (fun x => ?_) (fun x => ?_) fun x => ?_
      · refine (hsub ⟨x, huniv x⟩).contMDiffAt_comp_iff.1 ?_
        rw [show f ∘ Subtype.val = Subtype.val ∘ fU from funext fun z => (hfU z).symm]
        exact (contMDiff_subtype_val.comp hfd.1.1.1) _
      · refine (hsub ⟨x, huniv x⟩).contMDiffAt_comp_iff.1 ?_
        rw [show f.symm ∘ Subtype.val = Subtype.val ∘ fU.symm from funext fun z =>
          f.injective (by simp [← hfU])]
        exact (contMDiff_subtype_val.comp hfd.1.1.2.1) _
      · have hz := hsub ⟨x, huniv x⟩
        have hfz : MDifferentiableAt (𝓡 2) (𝓡 2) f x := by
          refine ContMDiffAt.mdifferentiableAt (n := ∞) (hz.contMDiffAt_comp_iff.1 ?_) (by simp)
          rw [show f ∘ Subtype.val = Subtype.val ∘ fU from funext fun z => (hfU z).symm]
          exact (contMDiff_subtype_val.comp hfd.1.1.1) _
        refine (Sg.orientation.restrictOpens_preserves U ⟨x, huniv x⟩).of_comp_right ?_ hfz
          (hz.contMDiffAt.mdifferentiableAt (by simp))
        rw [show f ∘ Subtype.val = Subtype.val ∘ fU from funext fun z => (hfU z).symm]
        exact (Sg.orientation.restrictOpens_preserves U _).comp (hfd.1.1.2.2 _)
          (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
          (hfd.1.1.1.mdifferentiable (by simp) _)
    obtain ⟨x⟩ : Nonempty M := Sg.isOfType.connectedSpace.toNonempty
    obtain ⟨F, hF, hFs, hF0, hF1⟩ := Sg.smoothIsotopicThrough_one hf fun hg => by
      obtain ⟨q, hq⟩ := (hinner (d.symm x)).push_surjective (k := (d : C(U, M))) hd
        (FundamentalGroup.map_homeomorph_bijective d _).2
      refine Sg.isOfType.isotopicThrough_one_of_conj hg f q 1 fun a => ?_
      rw [map_one]
      exact (hq a).symm
    exact smoothIsotopicThrough_comap Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val U) (Sg.orientation.restrictOpens_preserves U)
      (fun t => (image_empty _).symm ▸ hF t) hFs
      (fun t y => ⟨fun _ => ⟨⟨y, huniv y⟩, rfl⟩, fun _ => ⟨⟨_, huniv _⟩, rfl⟩⟩)
      (fun z => by rw [hF0, hfU]) fun z => by rw [hF1]; rfl
  | succ k ih =>
    obtain ⟨p, hp⟩ : ((U : Set M)ᶜ).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    let U' : Opens M := ⟨insert p (U : Set M), by
      rw [← isClosed_compl_iff]
      exact (hU.subset (compl_subset_compl.2 (subset_insert p _))).isClosed⟩
    have hU'c : (U' : Set M)ᶜ = (U : Set M)ᶜ \ {p} := by
      show (insert p (U : Set M))ᶜ = _
      ext x
      simp [and_comm]
    have hU' : ((U' : Set M)ᶜ).Finite := hU'c ▸ hU.sdiff
    have hn' : ((U' : Set M)ᶜ).ncard = k := by
      rw [hU'c, ncard_sdiff_singleton_of_mem hp, hn]
      omega
    have hle : U ≤ U' := subset_insert p _
    have hmem : ∀ x, x ∈ U' ↔ f x ∈ U' := by
      have hcase : ∀ x, x ∉ U' → f x = x := fun x hx => hfix x fun h => hx (hle h)
      refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · by_contra h
        exact h ((f.injective (hcase _ h)).symm ▸ hx)
      · by_contra h
        exact h (hcase x h ▸ hx)
    let h₀ : U' ≃ₜ U' := f.subtype hmem
    obtain ⟨p', hp'p⟩ : ∃ p' : U', (p' : M) = p := ⟨⟨p, mem_insert p _⟩, rfl⟩
    -- the piece is the filled piece without the point
    let W : Set U' := {p'}ᶜ
    let j : W ≃ₜ U :=
      { toFun := fun z => ⟨z.1.1, z.1.2.resolve_left fun h => z.2 (Subtype.ext (h.trans hp'p.symm))⟩
        invFun := fun z => ⟨⟨z.1, hle z.2⟩,
          fun h => hp (((congrArg Subtype.val (mem_singleton_iff.1 h)).trans hp'p :
            (z : M) = p) ▸ z.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    -- move the map near the point so that it extends smoothly
    let o := Sg.orientation.restrictOpens U'
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) M
    have : LocallyCompactSpace U' := U'.2.locallyCompactSpace
    obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds p'
    have : ConnectedSpace U := (Sg.isOfType.of_finite_compl U hU).connectedSpace
    have hincl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Opens.inclusion hle) :=
      FactorizationHomology.isLocalDiffeomorph_opens_inclusion hle
    have hinclo : (Sg.orientation.restrictOpens U).Preserves o (Opens.inclusion hle) :=
      Manifold.Orientation.preserves_restrictOpens_of_comp (j := id) (fun _ => rfl)
        (fun v => (hincl v).mdifferentiableAt (by simp))
        (fun _ _ => mdifferentiableAt_id) fun x _ => Sg.orientation.preservesAt_id x
    have hrange : ∀ y : U', y ∈ range (Opens.inclusion hle) ↔ y ≠ p' := fun y => by
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨z, rfl⟩ h
        exact hp (hp'p ▸ (congrArg Subtype.val h : (z : M) = p') ▸ z.2)
      · exact ⟨⟨y, y.2.resolve_left fun h => hy (Subtype.ext (h.trans hp'p.symm))⟩,
          Subtype.ext rfl⟩
    obtain ⟨f₁, hff₁, F, hF, hFp, hFN, hFj⟩ := exists_smoothIsotopic_extension (o := o)
      finrank_euclideanSpace_fin BoundarylessManifold.isInteriorPoint (j := Opens.inclusion hle)
      (Set.inclusion_injective hle) (Set.ext hrange) hincl hinclo hfd h₀
      (fun x => Subtype.ext (hfU x).symm) hN (fun _ hx => hx.elim)
    rw [image_empty] at hF
    obtain ⟨f₂, hf₂⟩ := exists_homeomorph_extension hU' F
    have hfix₂ : ∀ q ∉ U', f₂ q = q := fun q hq => by
      refine (?_ : f₂ q = f q).trans (hfix q fun h => hq (hle h))
      set O : Set M := (Subtype.val '' N)ᶜ
      have hO : IsOpen O := (hNc.image continuous_subtype_val).isClosed.isOpen_compl
      have hqO : q ∈ O := fun ⟨y, _, hy⟩ => hq (hy ▸ y.2)
      have hsub : O ∩ (U' : Set M) ⊆ {x | f₂ x = f x} := fun x hx => by
        have h1 := hf₂ ⟨x, hx.2⟩
        rw [hFN ⟨x, hx.2⟩ fun h => hx.1 ⟨_, h, rfl⟩] at h1
        exact h1
      exact (isClosed_eq f₂.continuous f.continuous).closure_subset_iff.2 hsub
        ((dense_of_cofinite hU').open_subset_closure_inter hO hqO)
    let fW : W ≃ₜ W := (j.trans f₁).trans j.symm
    have hfW : ∀ z, (fW z : U') = F z := fun z => by
      have h1 : ((j z : U) : M) = (z : U') := rfl
      exact (hFj (j z)).symm.trans (congrArg F (Subtype.ext h1))
    have hinner₁ : ∀ x, f₁.Induces (MonoidHom.id (FundamentalGroup U x)) 1 := fun x =>
      (hinner x).of_homotopic hff₁.isotopicThrough.homotopic.symm
    have hinnerW : ∀ z, fW.Induces (MonoidHom.id (FundamentalGroup W z)) 1 := fun z =>
      (hinner₁ (j z)).push_surjective (k := (j.symm : C(U, W))) (f' := fW) (fun a => by simp [fW])
        (FundamentalGroup.map_homeomorph_bijective j.symm _).2
    have hU'type := hn' ▸ Sg.isOfType.of_finite_compl U' hU'
    have : PathConnectedSpace U' := hU'type.pathConnectedSpace
    have : ConnectedSpace U' := hU'type.connectedSpace
    have hWtype := hU'type.compl_singleton_of_finite_compl p'
    have : PathConnectedSpace W := hWtype.pathConnectedSpace
    have : LocallyPathConnectedSpace U' := hU'type.locallyPathConnectedSpace
    let ι : C(W, U') := ⟨Subtype.val, continuous_subtype_val⟩
    have hsurj : ∀ z, Surjective (map ι z) :=
      (Canon.isPathConnected_compl_point_and_surjective
        (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2)]; exact mem_univ p' :
          p' ∈ Canon.manifoldInterior 2 U')).2
    obtain ⟨z₀⟩ : Nonempty W := inferInstance
    have hinner' : ∀ x, F.Induces (MonoidHom.id (FundamentalGroup U' x)) 1 := fun x =>
      ((hinnerW z₀).push_surjective (k := ι) (fun z => (hfW z).symm) (hsurj z₀)).change_base
        (PathConnectedSpace.somePath _ _)
    refine hff₁.trans ?_ (contMDiff_symm_of_mem_diffeoGroup hff₁.mem_right)
    obtain ⟨G, hG, hGs, hG0, hG1⟩ :=
      (ih U' hU' hfix₂ F hF (fun x => (hf₂ x).symm) hinner' hn').symm
    have hfixp : SmoothIsotopicThrough (𝓡 2) (diffeoGroup o ({p'} : Set U')) F 1 := by
      have hGc : Continuous fun z : I × U' => G z.1 z.2 :=
        hGs.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      let q : Path p' p' :=
        { toFun := fun t => G t p'
          continuous_toFun := hGc.comp (continuous_id.prodMk continuous_const)
          source' := by show G (0 : ℝ) p' = p'; rw [hG0]; rfl
          target' := by show G (1 : ℝ) p' = p'; rw [hG1, hFp] }
      have hdeform : q.Homotopic (Path.refl p') →
          SmoothIsotopicThrough (𝓡 2) (diffeoGroup o ({p'} : Set U')) F 1 := fun hqn => by
        rw [← hG1]
        exact smoothIsotopicThrough_of_homotopic_tracks (o := o)
          (x₀ := p') BoundarylessManifold.isInteriorPoint hG hGs hG0 (F' := fun _ => 1)
          (fun _ => one_mem _) contMDiff_snd rfl (p := q) (fun _ => rfl) (p' := Path.refl p')
          (fun _ => rfl) hqn
      by_cases hχ : 2 < 2 * g + k
      · refine hdeform (FundamentalGroup.fromPath_mk_eq_iff.1 ?_)
        rw [FundamentalGroup.fromPath_mk_refl]
        obtain ⟨e, he, he0⟩ := exists_isOpenEmbedding_plane U' p'
        have hcentral := fromPath_track_mem_center hFp (fun a => ?_) hGc
          (F := fun t : I => G t) hG0 hG1 (q := q) fun _ => rfl
        · rwa [hU'type.center_fundamentalGroup_eq_bot (by omega) p', Subgroup.mem_bot] at hcentral
        clear hdeform
        revert a
        subst he0
        have hdeg := (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
          (o := o) (o' := o) (h := F) (fun x _ => hF.1.1.1.mdifferentiable (by simp) x)
          fun x _ => hF.1.1.2.2 x).otherPreservingAt_of_fixed he (p := 0) hFp
        refine mulEquivOfPath_map_eq_self_of_induces_one he hFp hdeg (f' := fW) hfW hinnerW
          (hWtype.isFreeGroup_of_puncture (by omega))
          (isMulTorsionFree_fundamentalGroup_opens Sg.orientation U') hsurj fun r hr => ?_
        exact hU'type.map_circle_ne_one (by omega) (D := fun v => e (r • v))
            (he.comp (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding) (by simp) _ fun _ => rfl
      · obtain ⟨rfl, hk⟩ | hgroup : g = 0 ∧ k ≤ 1 ∨ (g = 1 ∧ k = 0 ∨ g = 0 ∧ k = 2) := by omega
        · have := hU'type.subsingleton_fundamentalGroup hk p'
          exact hdeform (FundamentalGroup.fromPath_mk_eq_iff.1 (Subsingleton.elim _ _))
        · obtain ⟨T, hT, hTx, hTs, hTi⟩ := hU'type.exists_translations o hgroup p'
          rw [← hG1]
          exact smoothIsotopicThrough_fixing_of_translations T hT hTx hTs hTi hG hGs hG0
            (by rw [hG1, hFp])
    -- restrict the isotopy to the piece
    obtain ⟨K, hK, hKs, hK0, hK1⟩ := hfixp
    have hKp : ∀ t, K t p' = p' := fun t => ((mem_diffeoGroup_singleton_iff.1 (hK t)).2)
    refine smoothIsotopicThrough_comap (j := Opens.inclusion hle) (Set.inclusion_injective hle)
      hincl hinclo
      (fun t => (image_empty _).symm ▸ (mem_diffeoGroup_singleton_iff.1 (hK t)).1) hKs
      (fun t y => ?_) (fun z => ?_) fun z => ?_
    · rw [hrange, hrange]
      exact not_congr ⟨fun h => (K t).injective (h.trans (hKp t).symm), fun h => h ▸ hKp t⟩
    · rw [hK0]
      exact hFj z
    · rw [hK1]
      rfl

end Surface
