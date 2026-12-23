/-
A continuous family of homeomorphisms of a surface with smooth ends gives a diffeomorphism of
the cylinder.
-/
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph

/-!
# Smoothing the track of a topological isotopy

A homeomorphism of three-manifolds that is regular on a closed set with compact complement is
made a diffeomorphism without moving that set.  Applied to the track of a continuous family of
homeomorphisms of a closed surface, this gives a diffeomorphism of the cylinder which agrees with
the track near the two ends and over the open set where the family does not move.

## Main results

* `BordismPresentation.ModularFunctor.exists_diffeomorph_eqOn_of_isCompact`
* `BordismPresentation.ModularFunctor.exists_cylinderDiffeomorph_of_family`
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB
open Canon.Smoothing (regularSet)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A homeomorphism of three-manifolds which is a local diffeomorphism at each point of a closed
set `P` agrees on `P` with a diffeomorphism, if `P` and a compact set cover the manifold. -/
theorem exists_diffeomorph_eqOn_of_isCompact {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (F : M ≃ₜ N) {P K : Set M} (hP : IsClosed P) (hPr : P ⊆ regularSet F) (hK : IsCompact K)
    (hcov : P ∪ K = univ) : ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ F P := by
  classical
  choose ι hι hιd hι0 using fun x : M => Canon.Smoothing.exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => ι x '' Metric.ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, Metric.mem_ball_self (by norm_num), hι0 x⟩
  have key : ∀ s : Finset M, ∃ G : M ≃ₜ N, EqOn G F P ∧
      P ∪ ⋃ x ∈ s, ι x '' Metric.closedBall 0 (1 / 2) ⊆ regularSet G := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨F, fun _ _ => rfl, by simpa using hPr⟩
    | @insert a s _ ih =>
      obtain ⟨G, hGF, hG⟩ := ih
      obtain ⟨T, -, -, -, -, hT, hG'⟩ := Canon.Smoothing.exists_regular_union (hι a) (hιd a) G
        (hP.union (s.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hG
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨T.trans G, fun p hp => (congrArg G (hT (.inl hp))).trans (hGF hp), ?_⟩
      rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
      exact hG'
  obtain ⟨G, hGF, hG⟩ := key t
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G := fun p => by
    rcases (hcov.ge (mem_univ p)) with h | h
    · exact hG (.inl h)
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.1 (ht h)
      exact hG (.inr (mem_iUnion₂.2 ⟨x, hx, y, Metric.ball_subset_closedBall hy, rfl⟩))
  exact ⟨hloc.diffeomorphOfBijective G.bijective, hGF⟩

/-- Let `H` be a continuous family of homeomorphisms of a closed surface which is, before
`1 / 3`, one diffeomorphism `d`, is the identity from `2 / 3` on and does not move the points of
an open set `U`.  Then a diffeomorphism of the cylinder is `id × d` near the bottom, the identity
near the top and over each compact subset `K` of `U`, and it preserves the orientation. -/
theorem exists_cylinderDiffeomorph_of_family (N : ClosedOrientedManifold 2)
    (d : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (H : ℝ → N.carrier ≃ₜ N.carrier)
    (hH : Continuous fun p : ℝ × N.carrier => H p.1 p.2)
    (hlow : ∀ t ≤ 1 / 3, ∀ x, H t x = d x) (hhigh : ∀ t ≥ (2 / 3 : ℝ), ∀ x, H t x = x)
    {U K : Set N.carrier} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hfix : ∀ t, ∀ x ∈ U, H t x = x) :
    ∃ Φ : (Icc (0 : ℝ) 1 × N.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
        (Icc (0 : ℝ) 1 × N.carrier),
      (∀ p : Icc (0 : ℝ) 1 × N.carrier, (p.1 : ℝ) ≤ 1 / 6 → Φ p = (p.1, d p.2)) ∧
      (∀ p : Icc (0 : ℝ) 1 × N.carrier, 5 / 6 ≤ (p.1 : ℝ) → Φ p = p) ∧
      (∀ p : Icc (0 : ℝ) 1 × N.carrier, p.2 ∈ K → Φ p = p) ∧
      ((Manifold.Orientation.icc 0 1).prod N.orientation).Preserves
        ((Manifold.Orientation.icc 0 1).prod N.orientation) Φ := by
  -- the track, a homeomorphism of the product with the line
  have hcont : Continuous fun p : ℝ × N.carrier => (p.1, H p.1 p.2) := continuous_fst.prodMk hH
  have hinv : Continuous fun p : ℝ × N.carrier => (p.1, (H p.1).symm p.2) := by
    refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_)
    -- on a compact time interval the track is a homeomorphism
    let T : Icc (t - 1) (t + 1) × N.carrier ≃ Icc (t - 1) (t + 1) × N.carrier :=
      { toFun := fun p => (p.1, H p.1 p.2)
        invFun := fun p => (p.1, (H p.1).symm p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have hT : Continuous T := continuous_fst.prodMk (hH.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hs : Continuous fun p : Icc (t - 1) (t + 1) × N.carrier => (H p.1).symm p.2 :=
      continuous_snd.comp (hT.homeoOfEquivCompactToT2).symm.continuous
    have hev : (fun p : ℝ × N.carrier => (H p.1).symm p.2) =ᶠ[𝓝 (t, x)]
        fun p => (fun q : Icc (t - 1) (t + 1) × N.carrier => (H q.1).symm q.2)
          (projIcc (t - 1) (t + 1) (by linarith) p.1, p.2) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t, x) ∈ Ioo (t - 1) (t + 1) ×ˢ univ from ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)]
        with p hp
      simp only [projIcc_of_mem _ (Ioo_subset_Icc_self hp.1)]
    exact ((hs.comp ((continuous_projIcc.comp continuous_fst).prodMk
      continuous_snd)).continuousAt).congr hev.symm
  let F : ℝ × N.carrier ≃ₜ ℝ × N.carrier :=
    { toFun := fun p => (p.1, H p.1 p.2)
      invFun := fun p => (p.1, (H p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := hcont
      continuous_invFun := hinv }
  -- Euclidean charts
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace
    (𝓘(ℝ, ℝ).prod (𝓡 2)) (n := 3) (by simp) ∞ (ℝ × N.carrier)
  have : T2Space M := e.toHomeomorph.t2Space
  let F' : M ≃ₜ M := e.symm.toHomeomorph.trans (F.trans e.toHomeomorph)
  let P : Set (ℝ × N.carrier) := {p | p.1 ≤ 1 / 6} ∪ {p | 5 / 6 ≤ p.1} ∪ {p | p.2 ∈ K}
  have hP : IsClosed P :=
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst)).union (hK.preimage continuous_snd)
  -- near `P` the track is a product with a diffeomorphism
  have hreg : ∀ p ∈ P, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ F p := by
    intro p hp
    have hid : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (id : ℝ × N.carrier → ℝ × N.carrier) p :=
      (Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × N.carrier) ∞).isLocalDiffeomorph p
    rcases hp with (hp | hp) | hp
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr d).isLocalDiffeomorph p) ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show p.1 < 1 / 3 by linarith [show p.1 ≤ 1 / 6 from hp])] with q hq
      exact Prod.ext rfl (hlow q.1 (le_of_lt hq) q.2)
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq hid ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 2 / 3 < p.1 by linarith [show 5 / 6 ≤ p.1 from hp])] with q hq
      exact Prod.ext rfl (hhigh q.1 (le_of_lt hq) q.2)
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq hid ?_
      filter_upwards [(hU.preimage continuous_snd).mem_nhds (hKU hp)] with q hq
      exact Prod.ext rfl (hfix q.1 q.2 hq)
  have hreg' : e '' P ⊆ regularSet F' := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ e.symm (e p) :=
      e.symm.isLocalDiffeomorph _
    have h2 := hreg p hp
    rw [← e.symm_apply_apply p] at h2
    have h3 := (h1.comp (K := 𝓘(ℝ, ℝ).prod (𝓡 2)) (P := ℝ × N.carrier) h2).comp (K := 𝓡 3) (P := M)
      (e.isLocalDiffeomorph (F (e.symm (e p))))
    exact h3
  obtain ⟨Φ', hΦ'⟩ := exists_diffeomorph_eqOn_of_isCompact F'
    (P := e '' P) (K := e '' (Icc (0 : ℝ) 1 ×ˢ univ)) (e.toHomeomorph.isClosed_image.2 hP) hreg'
    ((isCompact_Icc.prod isCompact_univ).image e.continuous) (by
      refine eq_univ_of_forall fun q => ?_
      obtain ⟨p, rfl⟩ := e.surjective q
      rcases le_or_gt p.1 (1 / 6) with h | h
      · exact .inl ⟨p, .inl (.inl h), rfl⟩
      rcases le_or_gt (5 / 6) p.1 with h' | h'
      · exact .inl ⟨p, .inl (.inr h'), rfl⟩
      · exact .inr ⟨p, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩)
  let Φ₀ : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × N.carrier) :=
    (e.trans Φ').trans e.symm
  have hΦ₀ : ∀ p ∈ P, Φ₀ p = (p.1, H p.1 p.2) := fun p hp => by
    show e.symm (Φ' (e p)) = _
    rw [hΦ' (mem_image_of_mem e hp)]
    show e.symm (e (F (e.symm (e p)))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rfl
  -- outside the unit interval only points from there arrive
  have hmem : ∀ p : ℝ × N.carrier, (Φ₀ p).1 ∈ Icc (0 : ℝ) 1 ↔ p.1 ∈ Icc (0 : ℝ) 1 := by
    intro p
    by_cases hp : p.1 ∈ Icc (0 : ℝ) 1
    · refine iff_of_true ?_ hp
      by_contra hq
      obtain ⟨q, hqe⟩ : ∃ q : ℝ × N.carrier, (q.1, H q.1 q.2) = Φ₀ p :=
        ⟨((Φ₀ p).1, (H (Φ₀ p).1).symm (Φ₀ p).2), by simp⟩
      have hq1 : q.1 ∉ Icc (0 : ℝ) 1 := fun h => hq ((congrArg Prod.fst hqe) ▸ h)
      have hqP : q ∈ P := by
        rcases not_and_or.1 hq1 with h | h
        · exact .inl (.inl (by simp only [not_le] at h; show q.1 ≤ 1 / 6; linarith))
        · exact .inl (.inr (by simp only [not_le] at h; show 5 / 6 ≤ q.1; linarith))
      rw [← hΦ₀ q hqP] at hqe
      exact hq1 (Φ₀.injective hqe ▸ hp)
    · refine iff_of_false ?_ hp
      have hpP : p ∈ P := by
        rcases not_and_or.1 hp with h | h
        · exact .inl (.inl (by simp only [not_le] at h; show p.1 ≤ 1 / 6; linarith))
        · exact .inl (.inr (by simp only [not_le] at h; show 5 / 6 ≤ p.1; linarith))
      rw [hΦ₀ p hpP]
      exact hp
  let incl : Icc (0 : ℝ) 1 × N.carrier → ℝ × N.carrier := fun p => (p.1, p.2)
  have hincl : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ incl :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd
  let retr : ℝ × N.carrier → Icc (0 : ℝ) 1 × N.carrier :=
    fun p => (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2)
  have hretr : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ retr
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (contMDiffOn_projIcc.comp contMDiff_fst.contMDiffOn fun p hp => hp.1).prodMk
      contMDiff_snd.contMDiffOn
  have hrestrict : ∀ G : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × N.carrier), (∀ p, p.1 ∈ Icc (0 : ℝ) 1 → (G p).1 ∈ Icc (0 : ℝ) 1) →
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ fun p => retr (G (incl p)) := by
    intro G hG p
    exact ((hretr.comp G.contMDiff.contMDiffOn (fun q hq => ⟨hG q hq, mem_univ _⟩ :
      MapsTo G {q : ℝ × N.carrier | q.1 ∈ Icc (0 : ℝ) 1} (Icc (0 : ℝ) 1 ×ˢ univ))).comp_contMDiff
      hincl fun q => q.1.2) p
  have hretr_incl : ∀ p, retr (incl p) = p := fun p => Prod.ext (projIcc_val zero_le_one p.1) rfl
  have hincl_retr : ∀ q : ℝ × N.carrier, q.1 ∈ Icc (0 : ℝ) 1 → incl (retr q) = q :=
    fun q hq => Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hq)) rfl
  have hmem' : ∀ p : ℝ × N.carrier, p.1 ∈ Icc (0 : ℝ) 1 → (Φ₀.symm p).1 ∈ Icc (0 : ℝ) 1 :=
    fun p hp => (hmem _).1 ((Φ₀.apply_symm_apply p).symm ▸ hp)
  let Φ : (Icc (0 : ℝ) 1 × N.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × N.carrier) :=
    { toFun := fun p => retr (Φ₀ (incl p))
      invFun := fun p => retr (Φ₀.symm (incl p))
      left_inv := fun p => by
        simp only [hincl_retr _ ((hmem (incl p)).2 p.1.2), Φ₀.symm_apply_apply, hretr_incl]
      right_inv := fun p => by
        simp only [hincl_retr _ (hmem' (incl p) p.1.2), Φ₀.apply_symm_apply, hretr_incl]
      contMDiff_toFun := hrestrict Φ₀ fun p => (hmem p).2
      contMDiff_invFun := hrestrict Φ₀.symm hmem' }
  have hΦ : ∀ p : Icc (0 : ℝ) 1 × N.carrier, incl p ∈ P → Φ p = (p.1, H p.1 p.2) := fun p hp => by
    show retr (Φ₀ (incl p)) = _
    rw [hΦ₀ _ hp]
    exact Prod.ext (projIcc_val zero_le_one p.1) rfl
  have h56 : ∀ p : Icc (0 : ℝ) 1 × N.carrier, 5 / 6 ≤ (p.1 : ℝ) → Φ p = p := fun p hp => by
    rw [hΦ p (.inl (.inr hp)), hhigh _ (by linarith) p.2]
  refine ⟨Φ, fun p hp => ?_, h56, fun p hp => ?_,
    CGP.preserves_prod_of_eq_self_near_one N Φ (a := 5 / 6) (by norm_num) fun p hp => h56 p hp.le⟩
  · rw [hΦ p (.inl (.inl hp)), hlow _ (by linarith) p.2]
  · rw [hΦ p (.inr hp), hfix _ p.2 (hKU hp)]

end BordismPresentation.ModularFunctor
