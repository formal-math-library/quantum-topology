/-
Surgery presentations of banded links in closed oriented 3-manifolds.
-/
import Canon.Bridge.Proofs.Surgery.AlongExchange
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Bridge.Proofs.WRT.TraceTransport
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.WRT.LinkValue
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationExistence

/-!
# Surgery presentations of banded links

A banded link in a connected closed oriented 3-manifold is the image of solid tori in the
3-sphere under the map of a surgery along other solid tori, parametrizations included, and the
link of all these solid tori has a diagram: the data under the normalised trace
`WRT.IsColouredLinkTrace`.

The surgery link is chosen off the cores of the banded link. Its tubes and those of the banded
link are then thinned until they are disjoint, and a diffeomorphism of the manifold that thins the
tubes of the banded link puts their old parametrizations back.

## Main results

* `Knot.Tube.exists_append`: two disjoint tubes together are a tube.
* `Canon.Link.IsSurgeryGluing.isSurgeryAlong`: a surgery gluing is surgery along its tube.
* `WRT.exists_tracePresentation`: the presentation.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric

noncomputable section

namespace Knot

/-- Two links with disjoint images are one link. -/
theorem Link.exists_append {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {n k : ℕ}
    (L₁ : Link (𝓡 3) M n)
    (L₂ : Link (𝓡 3) M k) (h : ∀ i j s t, L₁ i s ≠ L₂ j t) :
    ∃ L : Link (𝓡 3) M (n + k),
      (∀ i, L (Fin.castAdd k i) = L₁ i) ∧ ∀ j, L (Fin.natAdd n j) = L₂ j := by
  let f : Fin (n + k) → ℝ → M := Fin.append (fun i => L₁ i) fun j => L₂ j
  have hl : ∀ i, f (Fin.castAdd k i) = L₁ i := fun i => Fin.append_left _ _ i
  have hr : ∀ j, f (Fin.natAdd n j) = L₂ j := fun j => Fin.append_right _ _ j
  refine ⟨{ toFun := f, contMDiff' := ?_, periodic' := ?_, mfderiv_ne_zero' := ?_,
            injective' := ?_ }, hl, hr⟩
  · intro c
    induction c using Fin.addCases with
    | left i => rw [hl]; exact L₁.contMDiff i
    | right j => rw [hr]; exact L₂.contMDiff j
  · intro c
    induction c using Fin.addCases with
    | left i => rw [hl]; exact L₁.periodic i
    | right j => rw [hr]; exact L₂.periodic j
  · intro c
    induction c using Fin.addCases with
    | left i => rw [hl]; exact L₁.mfderiv_ne_zero i
    | right j => rw [hr]; exact L₂.mfderiv_ne_zero j
  · intro a b s t e
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left i' =>
        rw [hl, hl] at e
        exact ⟨congrArg _ (L₁.injective e).1, (L₁.injective e).2⟩
      | right j' =>
        rw [hl, hr] at e
        exact absurd e (h i j' s t)
    | right j =>
      induction b using Fin.addCases with
      | left i' =>
        rw [hr, hl] at e
        exact absurd e.symm (h i' j t s)
      | right j' =>
        rw [hr, hr] at e
        exact ⟨congrArg _ (L₂.injective e).1, (L₂.injective e).2⟩

/-- Two tubes with disjoint images are one tube. -/
theorem Tube.exists_append {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {n k : ℕ}
    {L₁ : Link (𝓡 3) M n}
    {L₂ : Link (𝓡 3) M k} (T₁ : Tube L₁) (T₂ : Tube L₂) (h : ∀ i j p q, T₁ i p ≠ T₂ j q) :
    ∃ (L : Link (𝓡 3) M (n + k)) (T : Tube L),
      (∀ i, T (Fin.castAdd k i) = T₁ i) ∧ ∀ j, T (Fin.natAdd n j) = T₂ j := by
  obtain ⟨L, hLl, hLr⟩ := L₁.exists_append L₂ fun i j s t => by
    rw [← T₁.core, ← T₂.core]
    exact h i j _ _
  let f : Fin (n + k) → ℝ × ℂ → M := Fin.append (fun i => T₁ i) fun j => T₂ j
  have hl : ∀ i, f (Fin.castAdd k i) = T₁ i := fun i => Fin.append_left _ _ i
  have hr : ∀ j, f (Fin.natAdd n j) = T₂ j := fun j => Fin.append_right _ _ j
  refine ⟨L, { toFun := f, contMDiff' := ?_, periodic' := ?_, mfderiv_injective' := ?_,
               injective' := ?_, core' := ?_ }, hl, hr⟩
  · intro c
    induction c using Fin.addCases with
    | left i => rw [hl]; exact T₁.contMDiff i
    | right j => rw [hr]; exact T₂.contMDiff j
  · intro c
    induction c using Fin.addCases with
    | left i => rw [hl]; exact T₁.periodic i
    | right j => rw [hr]; exact T₂.periodic j
  · intro c
    induction c using Fin.addCases with
    | left i => rw [hl]; exact T₁.mfderiv_injective i
    | right j => rw [hr]; exact T₂.mfderiv_injective j
  · intro a b s t w w' e
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left i' =>
        rw [hl, hl] at e
        exact ⟨congrArg _ (T₁.injective e).1, (T₁.injective e).2⟩
      | right j' =>
        rw [hl, hr] at e
        exact absurd e (h i j' _ _)
    | right j =>
      induction b using Fin.addCases with
      | left i' =>
        rw [hr, hl] at e
        exact absurd e.symm (h i' j _ _)
      | right j' =>
        rw [hr, hr] at e
        exact ⟨congrArg _ (T₂.injective e).1, (T₂.injective e).2⟩
  · intro c
    induction c using Fin.addCases with
    | left i => rw [hl, hLl]; exact T₁.core i
    | right j => rw [hr, hLr]; exact T₂.core j

/-- A tube thinned radially is a tube of the same link. -/
theorem Tube.exists_radialShrink {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M n} (T : Tube L) {s : ℝ} (hs : 0 ≤ s) :
    ∃ T' : Tube L, ∀ i p, T' i p = T i (p.1, radialShrink s p.2) := by
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, radialShrink s p.2) :=
    contDiff_fst.prodMk (contDiff_radialShrink (g := fun _ : ℝ × ℂ => s) contDiff_const
      contDiff_snd fun _ => hs)
  refine ⟨{ toFun := fun i p => T i (p.1, radialShrink s p.2), contMDiff' := fun i => ?_,
            periodic' := fun i t w => T.periodic i t _, mfderiv_injective' := fun i p => ?_,
            injective' := fun i j a b v w e => ?_, core' := fun i t => ?_ }, fun _ _ => rfl⟩
  · have h := (T.contMDiff_self i).comp hR.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  · have h : Injective
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun p => (p.1, radialShrink s p.2)) p) := by
      rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) _)
        (hR.contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
      exact (T.mfderiv_self_bijective i _).1.comp (fderiv_prod_radialShrink_injective hs p)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  · obtain ⟨hij, hw, hk⟩ := T.injective (i := i) (j := j) e
    exact ⟨hij, radialShrink_injective hs hw, hk⟩
  · simpa using T.core i t

end Knot

/-- A surgery gluing is surgery along every tube that reads as its tube of period `2π`. -/
theorem Canon.Link.IsSurgeryGluing.isSurgeryAlong {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] {o : Canon.ManifoldOrientation (𝓡 3) M} {ψ : Canon.SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    (e : Fin n ≃ Fin L.numComponents)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube K}
    (hT : ∀ i, T i = (Knot.Tube.ofPeriodOne g.tubes e).toSphere i) :
    WRT.IsSurgeryAlong T (Manifold.Orientation.ofOther o) ψ := by
  obtain rfl : K = (Knot.Link.ofPeriodOne L e).toSphere := Knot.Link.ext fun i t =>
    ((T.core i t).symm.trans (congrFun (hT i) (t, 0))).trans
      ((Knot.Tube.ofPeriodOne g.tubes e).toSphere.core i t)
  obtain rfl : T = (Knot.Tube.ofPeriodOne g.tubes e).toSphere :=
    Knot.Tube.ext fun i p => congrFun (hT i) p
  obtain ⟨φ, hφ⟩ := Kirby.Trace.exists_homeomorph_boundary_tube _ (g.isDehnSurgeryVia e)
  have hout : ∀ x, x ∉ (Knot.Tube.ofPeriodOne g.tubes e).toSphere.closedTube →
      x ∉ L.sphereImage := fun x hx hm => hx <| by
    rw [Knot.Tube.closedTube_eq]
    exact Or.inl (Knot.Tube.sphereImage_subset_openTube g.tubes e hm)
  exact ⟨φ, fun x hx => hφ ⟨x, hx⟩, fun x hx =>
      ((g.exterior_localDiffeomorph x (hout x hx)).contMDiffAt).contMDiffWithinAt,
    fun x hx => g.preservesAt_exterior (hout x hx)⟩

namespace WRT

open Canon

/-- A banded link in a manifold which surgery along a link in space gives, with the cores in the
image of the complement, is carried from solid tori beside thinner tubes of that link. -/
theorem exists_isSurgeryAlong_carrying {N : ClosedOrientedManifold 3} {L₀ : Canon.Link}
    {τ : Fin L₀.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → N.carrier} {σ : Fin L₀.numComponents → ℝ × ℂ → N.carrier}
    (g : L₀.IsSurgeryGluing N.orientation τ ψ σ) {k : ℕ} {K : Knot.Link (𝓡 3) N.carrier k}
    (TK : Knot.Tube K) (hK : ∀ j t, ∃ x ∉ L₀.image, ψ (toSphereThree x) = K j t) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k))
      (T : Knot.Tube L) (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier),
      IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) (Manifold.Orientation.ofOther N.orientation)
          f ∧
        ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
          f (T (Fin.natAdd n j) (s, w)) = TK j (s, w) := by
  have : Nonempty SphereThree := ⟨toSphereThree 0⟩
  -- the complement of the surgery link and the inverse of the exterior map
  set U : Set SphereThree := L₀.sphereImageᶜ with hUdef
  have hU : IsOpen U := L₀.isClosed_sphereImage.isOpen_compl
  have hl : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q := fun q hq =>
    g.exterior_localDiffeomorph q hq
  have hinv : ∀ q ∈ U, map ψ (𝓝 q) = 𝓝 (ψ q) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn ψ U) (ψ q) := fun q hq =>
    map_nhds_and_contMDiffAt_invFunOn hU
      (fun y hy => (hl y hy).contMDiffAt.contMDiffWithinAt) g.exterior_injective hq
      ((hl q hq).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hV : IsOpen (ψ '' U) := isOpen_iff_mem_nhds.2 fun _ ⟨q, hq, he⟩ =>
    he ▸ (hinv q hq).1 ▸ image_mem_map (hU.mem_nhds hq)
  have hid : ∀ y ∈ ψ '' U, invFunOn ψ U y ∈ U ∧ ψ (invFunOn ψ U y) = y :=
    fun y hy => ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hinvs : ∀ y ∈ ψ '' U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn ψ U) y := fun y hy =>
    (hid y hy).2 ▸ (hinv _ (hid y hy).1).2
  have himm : ∀ y ∈ ψ '' U, Injective (mfderiv (𝓡 3) (𝓡 3) (invFunOn ψ U) y) := by
    intro y hy a b hab
    have he : ψ ∘ invFunOn ψ U =ᶠ[𝓝 y] id :=
      eventually_of_mem (hV.mem_nhds hy) fun z hz => (hid z hz).2
    have hc := (mfderiv_comp y ((hl _ (hid y hy).1).mdifferentiableAt (by simp))
      ((hinvs y hy).mdifferentiableAt (by simp))).symm.trans (he.mfderiv_eq.trans mfderiv_id)
    have ha := DFunLike.congr_fun hc a
    have hb := DFunLike.congr_fun hc b
    rw [ContinuousLinearMap.comp_apply] at ha hb
    exact ha.symm.trans ((congrArg _ hab).trans hb)
  have hcore : ∀ j t, TK.periodOne j (t, 0) ∈ ψ '' U := fun j t => by
    obtain ⟨x, hx, he⟩ := hK j (2 * π * t)
    refine ⟨toSphereThree x, fun ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy), ?_⟩
    rw [he, TK.periodOne_apply, TK.core]
  -- solid tori of the banded link thin enough to come from the complement
  have hsys := TK.isTubeSystem_periodOne
  choose δ hδ0 hδ using fun j => exists_radius_notMem
    (hsys.isLocalDiffeomorph j).contMDiff.continuous (hsys.periodic j) hV.isClosed_compl
    fun t h => h (hcore j t)
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ j, ε < δ j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min δ
      exact ⟨δ j₀ / 2, half_pos (hδ0 j₀), fun j =>
        (half_lt_self (hδ0 j₀)).trans_le (hj₀ j)⟩
  have hBV : ∀ j (p : ℝ × ℂ), ‖p.2‖ ≤ ε → TK.periodOne j p ∈ ψ '' U := fun j p hp =>
    not_not.1 (hδ j p.1 p.2 (hp.trans_lt (hεδ j)))
  -- the compact region of the sphere that they come from
  set B : Set N.carrier :=
    ⋃ j, TK.periodOne j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ε) with hB
  have hBV' : B ⊆ ψ '' U := iUnion_subset fun j => image_subset_iff.2 fun p hp =>
    hBV j p (mem_closedBall_zero_iff.1 hp.2)
  have hBc : IsCompact B := isCompact_iUnion fun j =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (hsys.isLocalDiffeomorph j).contMDiff.continuous
  set C : Set SphereThree := invFunOn ψ U '' B with hC
  have hCc : IsClosed C := (hBc.image_of_continuousOn fun y hy =>
    (hinvs y (hBV' hy)).continuousAt.continuousWithinAt).isClosed
  have hCU : C ⊆ U := image_subset_iff.2 fun y hy => (hid y (hBV' hy)).1
  -- the tube of the banded link, thinned and carried to the sphere
  have hs : (0 : ℝ) ≤ (ε ^ 2)⁻¹ := by positivity
  obtain ⟨TK', hTK'⟩ := TK.exists_radialShrink hs
  have hmem : ∀ j p, TK' j p ∈ B := fun j p => by
    have hn : ‖Knot.radialShrink (ε ^ 2)⁻¹ p.2‖ ≤ ε := by
      have h := Knot.mul_normSq_radialShrink_lt hs p.2
      rw [Complex.normSq_eq_norm_sq, inv_mul_lt_iff₀ (by positivity), mul_one] at h
      exact ((sq_lt_sq₀ (norm_nonneg _) hε.le).1 h).le
    refine mem_iUnion.2 ⟨j, (Int.fract (p.1 / (2 * π)), Knot.radialShrink (ε ^ 2)⁻¹ p.2),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hn⟩, ?_⟩
    have hper : Function.Periodic
        (fun t => TK.periodOne j (t, Knot.radialShrink (ε ^ 2)⁻¹ p.2)) 1 :=
      fun t => hsys.periodic j t _
    rw [hTK', show TK.periodOne j (Int.fract (p.1 / (2 * π)), Knot.radialShrink (ε ^ 2)⁻¹ p.2) =
      TK.periodOne j (p.1 / (2 * π), Knot.radialShrink (ε ^ 2)⁻¹ p.2) by
        simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊p.1 / (2 * π)⌋ (x := p.1 / (2 * π))]
    rw [TK.periodOne_apply, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨K₁, T₁, hT₁⟩ := Clasper.exists_tube_comp TK' (Function.Embedding.refl _)
    (j := invFunOn ψ U) (V := ψ '' U) (fun j p => hBV' (hmem j p)) hinvs
    (fun a ha b hb hab => by rw [← (hid a ha).2, hab, (hid b hb).2]) himm
  -- thinner tubes of the surgery link
  choose η hη0 hη using fun i => g.tubes.exists_thin i
    (hCc.preimage contMDiff_toSphereThree.continuous) fun t (h : toSphereThree _ ∈ C) =>
      hCU h ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  have g' := g.shrink hη0
  let T₀ := (Knot.Tube.ofPeriodOne g'.tubes (Equiv.refl (Fin L₀.numComponents))).toSphere
  have hdisj : ∀ i j p q, T₀ i p ≠ T₁ j q := by
    rintro i j ⟨u, z⟩ q e
    refine hη i ((2 * π)⁻¹ * u) (Canon.squeeze (η i) z) (norm_squeeze_lt (hη0 i) z) ?_
    show toSphereThree _ ∈ C
    have hq : T₁ j q ∈ C := by
      rw [hT₁]
      exact mem_image_of_mem _ (hmem j q)
    rw [← e] at hq
    rwa [Knot.toSphereThree_eq_stereoInv]
  obtain ⟨L, T, hTl, hTr⟩ := T₀.exists_append T₁ hdisj
  have halong : IsSurgeryAlong (T.sublink (Fin.castAddEmb k))
      (Manifold.Orientation.ofOther N.orientation) ψ :=
    g'.isSurgeryAlong (Equiv.refl _) fun i => hTl i
  -- the old parametrizations come back by a diffeomorphism
  obtain ⟨Ξ, hΞo, hΞ⟩ := TK.exists_diffeomorph_of_isCoreFamily fun _ =>
    Knot.isCoreFamily_radialShrink hs
  refine ⟨_, L, T, Ξ.symm ∘ ψ, halong.comp Ξ.symm (hΞo _).diffeomorph_symm, fun j u w hw => ?_⟩
  have he := hΞ j (u, w) (mem_closedBall_zero_iff.1 hw)
  simp only [Real.smoothTransition.zero, mul_zero, Knot.radialShrink_zero_left,
    Real.smoothTransition.one, mul_one] at he
  show Ξ.symm (ψ (T (Fin.natAdd _ j) (u, w))) = TK j (u, w)
  rw [hTr, hT₁]
  show Ξ.symm (ψ (invFunOn ψ U (TK' j (u, w)))) = TK j (u, w)
  rw [(hid _ (hBV' (hmem j _))).2, hTK', ← he, Ξ.symm_apply_apply]

/-- A banded link in a connected closed oriented 3-manifold has a surgery presentation with a
diagram, as the normalised trace takes. -/
theorem exists_tracePresentation {X : ClosedOrientedManifold 3} [ConnectedSpace X.carrier]
    {k : ℕ} {K : Knot.Link (𝓡 3) X.carrier k} (TK : Knot.Tube K) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k))
      (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.carrier)
      (D : Diagram.PD) (oD : D.Orientation) (lab : D.Component → Fin (n + k)),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        IsSurgeryAlong (T.sublink (Fin.castAddEmb k))
          (Manifold.Orientation.ofOther X.orientation) g ∧
        (∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
          g (T (Fin.natAdd n j) (s, w)) = TK j (s, w)) ∧
        IsMatchedDiagram D oD L.toLink lab := by
  obtain ⟨N, hN, hXN⟩ := exists_isSurgeryEquivalent_orientedSphereThree X
  obtain ⟨φ, hφ⟩ := hXN.exists_diffeomorph
  set TN := TK.map φ φ.contMDiff φ.injective
    fun x => (φ.mfderivToContinuousLinearEquiv (by simp) x).injective with hTN
  have hsys := TN.isTubeSystem_periodOne
  obtain ⟨L₀, τ, ψ, σ, g, hcov⟩ := hN.exists_isSurgeryGluing_avoiding
    (c := fun j t => TN.periodOne j (t, 0)) fun j =>
      (hsys.isLocalDiffeomorph j).contMDiff.comp
        (contDiff_id.prodMk contDiff_const).contMDiff
  obtain ⟨n, L, T, f, hf, hcarry⟩ := exists_isSurgeryAlong_carrying g TN fun j t => by
    obtain ⟨x, hx, he⟩ := hcov j (t / (2 * π))
    refine ⟨x, hx, he.trans ?_⟩
    rw [TN.periodOne_apply, mul_div_cancel₀ _ (by positivity), TN.core]
  have hφ' : (Manifold.Orientation.ofOther X.orientation).Preserves
      (Manifold.Orientation.ofOther N.orientation) φ :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 (by
      simpa only [Manifold.Orientation.toOther_ofOther] using hφ)
  let L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k) :=
    ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨D, oD, -, Ks, P, comp, par, e, hiso, hproj, hmark, hcomp, -⟩ :=
    exists_isFramedDiagramOfSphere L'
  exact ⟨n, L', T, φ.symm ∘ f, D, oD, e, fun _ => rfl, hf.comp φ.symm hφ'.diffeomorph_symm,
    fun j s w hw => (congrArg φ.symm (hcarry j s w hw)).trans (φ.symm_apply_apply _),
    e.bijective, Ks, P, comp, par, hiso, hproj, hmark, hcomp⟩

end WRT
