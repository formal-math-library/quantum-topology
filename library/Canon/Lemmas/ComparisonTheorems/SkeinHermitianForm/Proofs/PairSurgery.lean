/-
The invariant of a 3-manifold with a link by surgery on a link with linking matrix zero.
-/
import Canon.Bridge.Proofs.BHMV.PairTori
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Bridge.Proofs.Export.TQFT.SphereBracket
import Canon.Bridge.Proofs.Surgery.PeriodOne
import Canon.Bridge.Proofs.WRT.TraceTransport
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.FurtherTheory.NullMove.Comparison
import Canon.Lemmas.FloerTheory.CorrectionTermTests.SphereOrientation
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Knot.SphereLinkingMirror
import Canon.Lemmas.Skein.TubeBand

/-!
# The invariant of a pair by surgery on a link with linking matrix zero

Surgery on a framed link of the 3-sphere carries a link beside it to a link in the resulting
manifold.  If the linking matrix of the surgery link is zero, the invariant of this pair is a power
of the constant `η` times the bracket of the two links, the surgery link with the Kirby colour.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_isSurgeryAlong_mapDiffeo`: a surgery on framed solid tori
  as a surgery along a tube, with signature zero.
* `ComparisonTheorems.SkeinHermitianForm.smul_mk_empty_eq_of_isPairValue`: the invariant.
-/

open Set Metric Clasper Polynomial Skein WRT
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- A surgery on a manifold is a surgery on each manifold diffeomorphic to it. -/
theorem isFramedSurgery_comp_symm {M M' N ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    {oN : Manifold.Orientation (𝓡 3) N} {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N}
    (h : IsFramedSurgery o κ oN f ν) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hD : o.Preserves o' D) :
    IsFramedSurgery o' (fun i => D ∘ κ i) oN (f ∘ D.symm) ν := by
  have hDd := D.contMDiff.mdifferentiable (by simp)
  have hU := h.1.isCompact_tubeCores.isClosed.isOpen_compl
  have hc : (GraphClasper.tubeCores fun i => D ∘ κ i)ᶜ =
      D.symm ⁻¹' (GraphClasper.tubeCores κ)ᶜ := by
    rw [preimage_compl]
    congr 1
    refine (iUnion_congr fun i => range_comp D fun t => κ i (t, 0)).trans ?_
    rw [← image_iUnion]
    exact D.toEquiv.image_eq_preimage_symm _
  have himg : (f ∘ D.symm) '' (GraphClasper.tubeCores fun i => D ∘ κ i)ᶜ =
      f '' (GraphClasper.tubeCores κ)ᶜ := by
    rw [hc, image_comp, image_preimage_eq (f := D.symm) _ D.symm.surjective]
  obtain ⟨⟨hfin, hκs, hκo, hκi⟩, hfs, hfi, hfo, hνs, hνo, hνi, hνc, hcov, hglue⟩ := h
  have hκd : ∀ i, ∀ q ∈ univ ×ˢ ball (0 : ℂ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i) q := fun i q hq =>
    ((hκs i).contMDiffAt (Filter.mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds hq)
      (prod_mono_right ball_subset_closedBall))).mdifferentiableAt (by simp)
  refine ⟨⟨hfin, fun i => D.contMDiff.comp_contMDiffOn (hκs i),
    fun i q hq => (hD _).comp (hκo i q hq) (hDd _) (hκd i q hq),
    fun i j q hq q' hq' => D.injective.eq_iff.trans (hκi i j q hq q' hq')⟩, ?_, ?_, ?_, hνs, hνo,
    hνi, ?_, ?_, fun i t φ r hr => (congrArg f (D.symm_apply_apply _)).trans (hglue i t φ r hr)⟩
  · rw [hc]
    exact hfs.comp D.symm.contMDiff.contMDiffOn fun _ hp => hp
  · rw [hc]
    exact fun p hp q hq e => D.symm.injective (hfi hp hq e)
  · rw [hc]
    exact fun p hp => (hfo _ hp).comp (hD.diffeomorph_symm p)
      ((hfs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      (D.symm.mdifferentiable (by simp) p)
  · rwa [himg]
  · rwa [himg]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {ν : Fin n → ℝ × ℂ → M}

/-- A surgery on framed solid tori of the 3-sphere is a surgery along their tube. -/
theorem exists_isSurgeryAlong {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L} (h : IsFramedSurgery (Manifold.sphereOrientation 3) (fun i => T i) oM φ ν) :
    ∃ f, IsSurgeryAlong T oM f ∧ ∀ x ∉ T.closedTube, f x = φ x := by
  have : T2Space M := h.t2Space
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    T.preserves_of_preservesAt i (h.1.2.2.1 i (0, 0) ⟨mem_univ _, by simp⟩)
  obtain ⟨N, _, _, _, _, _, o', σ, ψ, hg, -⟩ := (T.isFramedLinkTubes_circleTube hT).exists_gluing
  obtain ⟨oN, rfl⟩ : ∃ oN : Manifold.Orientation (𝓡 3) N, oN.toOther = o' :=
    ⟨_, Manifold.Orientation.toOther_ofOther o'⟩
  have h₀ := hg.isFramedSurgery
  rw [show (fun i => Canon.solidTorusCover (T.circleTube i)) = fun i => T i from
    funext fun i => T.circleTube_comp_exp i] at h₀
  have hex := hg.isSurgeryExchange
  rw [show (fun i => T.circleTube i ∘ Canon.Link.tubeCover) = T.periodOne from
    funext fun i => funext fun p => T.circleTube_exp i _ _] at hex
  have hcore : ∀ x ∉ T.closedTube, x ∉ GraphClasper.tubeCores fun i => T i := by
    intro x hx hc
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
    exact hx (T.apply_mem_closedTube_iff.2 (by simp))
  have hS : IsSurgeryAlong T oN ψ := IsSurgeryOnTori.of_isDehnSurgeryVia
    hex.isDehnSurgeryVia (h₀.2.1.mono fun x hx => hcore x hx) fun x hx => h₀.2.2.2.1 x (hcore x hx)
  obtain ⟨Ψ, hΨ, hΨ'⟩ := FurtherTheory.NullMove.exists_diffeomorph_of_isFramedSurgery h₀ h
  exact ⟨Ψ ∘ ψ, hS.comp Ψ hΨ, fun x hx => hΨ' x (hcore x hx)⟩

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L.toLink}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A surgery on the 3-sphere with any orientation, on a framed link with linking matrix zero, is a
surgery along a tube of the standard 3-sphere with signature zero. -/
theorem exists_isSurgeryAlong_mapDiffeo (hL : L.toLink.linkingMatrix L.framing = 0)
    (hT : L.IsFramedBy T) (h : IsFramedSurgery o (fun i => T i) oM φ ν) :
    ∃ (D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (f : _ → M),
      o.Preserves (Manifold.sphereOrientation 3) D ∧ IsSurgeryAlong (T.mapDiffeo D) oM f ∧
      (∀ x, D x ∉ (T.mapDiffeo D).closedTube → f (D x) = φ x) ∧
      (⟨L.toLink.mapDiffeo D, fun i => ((T.mapDiffeo D).corePair i).sphereLinkingNumber 0 1⟩ :
        Knot.IntFramedLink (𝓡 3) _ n).surgerySignature = 0 := by
  obtain ⟨D, hD⟩ := FloerTheory.CorrectionTermTests.exists_preserves_sphereOrientation o
  obtain ⟨f, hf, hfφ⟩ :=
    exists_isSurgeryAlong (T := T.mapDiffeo D) (isFramedSurgery_comp_symm h D hD)
  refine ⟨D, f, hD, hf, fun x hx => (hfφ _ hx).trans (congrArg φ (D.symm_apply_apply x)), ?_⟩
  -- the image of the surgery link has linking matrix zero
  have hlk : ∀ {m : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (i j : Fin m), K.sphereLinkingNumber i j = 0 →
        (K.mapDiffeo D).sphereLinkingNumber i j = 0 := by
    intro m K i j h0
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    rcases Manifold.Orientation.eq_or_eq_neg o (Manifold.sphereOrientation 3) with rfl | rfl
    · rw [Knot.Link.sphereLinkingNumber_mapDiffeo _ D hD, h0]
    · rw [Knot.Link.sphereLinkingNumber_mapDiffeo_of_reverses _ D fun x => (hD x).of_neg_left, h0,
        neg_zero]
  have hent := fun i j => congrFun (congrFun hL i) j
  simp only [Knot.Link.linkingMatrix, Matrix.of_apply, Matrix.zero_apply] at hent
  rw [Knot.IntFramedLink.surgerySignature, show (Matrix.map _ _ : Matrix (Fin n) (Fin n) ℝ) =
    Matrix.diagonal fun _ => 0 from ?_, Matrix.signature_diagonal]
  · simp
  · ext i j
    by_cases hij : i = j
    · subst hij
      have h1 := hent i i
      rw [if_pos rfl, ← hT i] at h1
      have h2 : (T.mapDiffeo D).corePair i = (T.corePair i).mapDiffeo D :=
        Knot.Link.ext fun _ _ => rfl
      simpa [Knot.Link.linkingMatrix, h2] using hlk (T.corePair i) 0 1 h1
    · have h1 := hent i j
      rw [if_neg hij] at h1
      simpa [Knot.Link.linkingMatrix, hij] using hlk L.toLink i j h1

/-- **The invariant of a pair by surgery** on a framed link with linking matrix zero: the bracket of
the link in the 3-sphere next to the surgery link with the Kirby colour. -/
theorem smul_mk_empty_eq_of_isPairValue {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hL : L.toLink.linkingMatrix L.framing = 0)
    (hT : L.IsFramedBy T) (h : IsFramedSurgery o (fun i => T i) oM φ ν) {l : ℕ}
    {b : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hb : IsBandFamily (𝓡 3) b)
    (hbT : ∀ j q, |q.2| ≤ 1 → b j q ∉ T.closedTube) {K : FramedLink (𝓡 3) M}
    (hK : (K : Set M) = φ '' bandSet b) {z : ℂ} (hz : IsPairValue p A M oM K z) :
    z • SkeinModule.mk o ℂ A ∅ = eta p A ^ (1 + n) • threadFamily o A
      (Fin.append (fun _ : Fin l => (X : ℂ[X])) fun _ : Fin n => twistedColor A (levelColours p) 0)
      (Fin.append b fun i q => T i (2 * Real.pi * q.1, (q.2 : ℂ))) := by
  have : T2Space M := h.t2Space
  obtain ⟨D, f, hD, hf, hfφ, hsig⟩ := exists_isSurgeryAlong_mapDiffeo hL hT h
  obtain ⟨Φ, hΦ, hΦb⟩ := Export.exists_surgeryPairFunctional_sphere hp hA
    (L := ⟨L.toLink.mapDiffeo D, fun i => ((T.mapDiffeo D).corePair i).sphereLinkingNumber 0 1⟩)
    (T.mapDiffeo D) (fun _ => rfl) hf
  have hmem : ∀ x, D x ∈ (T.mapDiffeo D).closedTube → x ∈ T.closedTube := fun x hx => by
    obtain ⟨i, p, hp, hx⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, p, hp, D.injective hx⟩
  have hc : IsBandFamily (𝓡 3) (Fin.append b fun i q => T i (2 * Real.pi * q.1, (q.2 : ℂ))) := by
    refine hb.append (T.isBandFamily Function.injective_id) (disjoint_left.2 ?_)
    rintro _ ⟨j, s, t, ht, rfl⟩ ⟨i, s', t', ht', he⟩
    exact hbT j (s, t) ht (he ▸ T.apply_mem_closedTube_iff.2 (by rwa [Complex.norm_real]))
  have key := hΦb l (fun j q => D (b j q)) (hb.comp_of_preserves D.contMDiff D.injective hD)
    (fun j q hq hm => hbT j q hq (hmem _ hm)) K (by
      rw [hK, bandSet_comp, image_image]
      refine image_congr fun x hx => ?_
      obtain ⟨j, s, t, ht, rfl⟩ := hx
      exact (hfφ _ fun hm => hbT j (s, t) ht (hmem _ hm)).symm)
  rw [← hΦ K z hz, hsig, neg_zero, zpow_zero, mul_one] at key
  have key' := congrArg (SkeinModule.map (Manifold.sphereOrientation 3) o ℂ A D.symm) key
  have hDs := hD.diffeomorph_symm
  rw [map_smul, map_smul, SkeinModule.map_mk_of_coe_eq D.symm.contMDiff D.symm.injective hDs
    (L' := ∅) (by simp), show Fin.append (fun j q => D (b j q)) (fun i (q : ℝ × ℝ) =>
      (T.mapDiffeo D).periodOne i (q.1, (q.2 : ℂ))) = fun i q => D (Fin.append b (fun i q =>
        T i (2 * Real.pi * q.1, (q.2 : ℂ))) i q) from ?_, SkeinModule.map_thread_comp
          D.symm.contMDiff D.symm.injective hDs _ (hc.comp_of_preserves D.contMDiff D.injective hD)]
    at key'
  · simpa using key'
  · funext i
    induction i using Fin.addCases <;> simp [Knot.Tube.periodOne]

end ComparisonTheorems.SkeinHermitianForm
