/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.OrientedChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.CollarProjection
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.GaugeAlong

/-!
# Triangulations with degrees and one full boundary are joined by moves

Two triangulations of class `C¹` of a compact oriented manifold of dimension at least two, whose
boundaries carry one triangulation as full subcomplexes, with paths to the base point at the
vertices that agree on the boundary, give completions joined by bistellar moves that keep the
boundary, gauges that are trivial there and renamings, carrying fundamental signs and degrees.

## Main results

* `DefectTQFT.labelledChain_of_fullBoundary`: the chain.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT.Away
open Canon.Stellar (baseFaces push IsCycle)
open HQFT.StateSum (holonomy edgeDegree edgeDegree_trans)

noncomputable section

namespace DefectTQFT

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  (κ : FundamentalGroup.Concat X x ≃* G)

open Classical in
/-- The degrees of the edges, read at names of the vertices, are flat off the apex. -/
theorem isFlatOff_of_eq_edgeDegree {W : Type*} [TopologicalSpace W] {T : TriangulationB W}
    {V : Type*} [DecidableEq V] {P : Finset V} (φ : Fin T.numVertices ↪ V) {h : C(W, X)}
    (γ : ∀ v, Path (h (T.vertex v)) x) {D : Option V → Option V → G}
    (hD : ∀ v w, {v, w} ∈ T.faces → D (some (φ v)) (some (φ w)) = edgeDegree κ T h γ v w) :
    IsFlatOff none (coned (P : Set V) (Pachner.rename φ (baseFaces T.complex))) D := by
  rw [isFlatOff_coned_iff]
  rintro _ ⟨S, hS, rfl⟩ a ha b hb c hc
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb hc
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := ha
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hb
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hc
  have hf : S ∈ T.faces := hS.resolve_left (Finset.ne_empty_of_mem hu)
  have hsub : ∀ {p q}, p ∈ S → q ∈ S → ({p, q} : Finset _) ∈ T.faces := fun hp hq =>
    T.down_closed _ hf _ (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))
      (Finset.insert_nonempty _ _)
  rw [hD _ _ (hsub hu hw), hD _ _ (hsub hv hw), hD _ _ (hsub hu hv)]
  exact edgeDegree_trans κ T h γ (T.down_closed _ hf _
    (by simp [Finset.insert_subset_iff, hu, hv, hw]) (Finset.insert_nonempty _ _))

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y] [CompactSpace Y] {W : Type} [TopologicalSpace W] [T2Space W]
  [CompactSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  [IsManifold (𝓡∂ (m + 1)) 1 W] {o : Manifold.Orientation (𝓡∂ (m + 1)) W}

open Classical in
/-- **Triangulations with degrees and one full boundary.** The completions of two triangulations
with the same full boundary are joined, with their fundamental signs and degrees. -/
theorem labelledChain_of_fullBoundary {V : Type} [DecidableEq V] [Infinite V] (hm : 1 ≤ m)
    {c : EuclideanHalfSpace 1 × Y → W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hc : Injective c)
    (hbd : (𝓡∂ (m + 1)).boundary W = c '' {p | halfLineCoord p.1 = 0})
    {S : TriangulationB Y} (hS : S.IsOfClass (𝓡 m) 1)
    {T T' : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hT' : T'.IsOfClass (𝓡∂ (m + 1)) 1)
    {ι : Fin S.numVertices → Fin T.numVertices} {ι' : Fin S.numVertices → Fin T'.numVertices}
    (hι : Injective ι) (hι' : Injective ι') (hfull : ∀ s, s.image ι ∈ T.faces ↔ s ∈ S.faces)
    (hfull' : ∀ s, s.image ι' ∈ T'.faces ↔ s ∈ S.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y))
    (happly' : ∀ (y : S.complex.stdRealization) (z : T'.complex.stdRealization),
      (∀ v, (z : Fin T'.numVertices → ℝ) (ι' v) = (y : Fin S.numVertices → ℝ) v) →
        T'.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y))
    (φ : Fin T.numVertices ↪ V) (φ' : Fin T'.numVertices ↪ V) (hφ : ∀ u, φ (ι u) = φ' (ι' u))
    {ε : T.Simplex (m + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : T'.Simplex (m + 1) → ℤˣ} (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε'))
    {h : C(W, X)} (γ : ∀ v, Path (h (T.vertex v)) x) (γ' : ∀ v, Path (h (T'.vertex v)) x)
    (hγ : ∀ u, ∃ e : T.vertex (ι u) = T'.vertex (ι' u),
      holonomy κ h (γ (ι u)) (γ' (ι' u)) ((Path.refl _).cast rfl e.symm) = 1)
    (hdeg : ∀ u v, {u, v} ∈ S.faces →
      edgeDegree κ T' h γ' (ι' u) (ι' v) = edgeDegree κ T h γ (ι u) (ι v))
    {D D' : Option V → Option V → G}
    (hD : ∀ v w, {v, w} ∈ T.faces → D (some (φ v)) (some (φ w)) = edgeDegree κ T h γ v w)
    (hD' : ∀ v w, {v, w} ∈ T'.faces →
      D' (some (φ' v)) (some (φ' w)) = edgeDegree κ T' h γ' v w) :
    ∃ C C' : (Fin (m + 1 + 1) → Option V) →₀ ℤ,
      IsCycle (coned (↑(Finset.univ.image (φ ∘ ι)))
        (Pachner.rename φ (baseFaces T.complex))) C ∧
      IsCycle (coned (↑(Finset.univ.image (φ ∘ ι)))
        (Pachner.rename φ' (baseFaces T'.complex))) C' ∧
      baseChain C = push φ (signedTuples T ε) ∧ baseChain C' = push φ' (signedTuples T' ε') ∧
      LabelledChain none
        (coned (↑(Finset.univ.image (φ ∘ ι))) (Pachner.rename φ (baseFaces T.complex)), ⇑C, D)
        (coned (↑(Finset.univ.image (φ ∘ ι))) (Pachner.rename φ' (baseFaces T'.complex)), ⇑C',
          D') := by
  have : IsManifold (𝓡 m) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  set P := Finset.univ.image (φ ∘ ι) with hPdef
  have hP : Finset.univ.image (φ' ∘ ι') = P := Finset.image_congr fun u _ => (hφ u).symm
  have hPT : (Finset.univ.image ι).image φ = P := Finset.image_image
  have hPT' : (Finset.univ.image ι').image φ' = P := Finset.image_image.trans hP
  have hB := isBoundaryVertexSet_range hbd hι hfull happly
  have hB' := isBoundaryVertexSet_range hbd hι' hfull' happly'
  have hfin : ∀ {k : ℕ} (K : AbstractSimplicialComplex (Fin k)) (η : Fin k ↪ V),
      Pachner.IsFiniteComplex (Pachner.rename η (baseFaces K)) := fun K η =>
    (isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces K)).rename η
  have hflat := isFlatOff_of_eq_edgeDegree (P := P) κ φ γ hD
  have hflat' := isFlatOff_of_eq_edgeDegree (P := P) κ φ' γ' hD'
  obtain ⟨C, hC, hCb, -⟩ := exists_coneChain (hfin T.complex φ)
    (hPT ▸ isRelativeCycle_push_signedTuples hB hε φ)
  obtain ⟨C', hC', hCb', -⟩ := exists_coneChain (hfin T'.complex φ')
    (hPT' ▸ isRelativeCycle_push_signedTuples hB' hε' φ')
  refine ⟨C, C', hC, hC', hCb, hCb', ?_⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · have hnone : ∀ {R : TriangulationB W} (η : Fin R.numVertices ↪ V),
        Pachner.rename η (baseFaces R.complex) = {∅} := fun {R} η => by
      have : IsEmpty R.complex.stdRealization := R.toHomeomorph.toEquiv.isEmpty
      ext t
      constructor
      · rintro ⟨s, hs | hs, rfl⟩
        · simp [hs]
        · obtain ⟨y, -, -⟩ := TriangulationB.exists_barycentre (T := R) hs
          exact isEmptyElim y
      · rintro rfl
        exact ⟨∅, Or.inl rfl, Finset.image_empty _⟩
    rw [hnone] at hC hflat ⊢
    rw [hnone] at hC' hflat' ⊢
    have hb : baseChain C = baseChain C' := by
      refine Finsupp.ext fun s => ?_
      rw [baseChain_apply, baseChain_apply]
      by_cases h0 : C (some ∘ s) = 0 ∧ C' (some ∘ s) = 0
      · rw [h0.1, h0.2]
      rw [not_and_or] at h0
      exfalso
      rcases h0 with h0 | h0
      · have := (hC.image_mem _ (Finsupp.mem_support_iff.2 h0)).1
        rw [← Finset.image_image, Finset.eraseNone_image_some, Set.mem_singleton_iff,
          Finset.image_eq_empty] at this
        exact Finset.univ_nonempty.ne_empty this
      · have := (hC'.image_mem _ (Finsupp.mem_support_iff.2 h0)).1
        rw [← Finset.image_image, Finset.eraseNone_image_some, Set.mem_singleton_iff,
          Finset.image_eq_empty] at this
        exact Finset.univ_nonempty.ne_empty this
    rw [eq_of_baseChain_eq hC hC' hb]
    refine .single ⟨hflat, hflat', Or.inr (Or.inl ⟨rfl, rfl, 1, fun _ _ => rfl,
      fun u v hu _ huv => ?_⟩)⟩
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 hu
    have hy : y ∈ Finset.eraseNone ({some y, v} : Finset (Option V)) := by simp
    rw [Set.mem_singleton_iff.1 huv.1] at hy
    simp at hy
  obtain ⟨j, hj, hjinj, hjd, hjr, hjc⟩ := exists_cylinderEmbedding hloc hc
  obtain ⟨σ, H, hσ, hσinj, hσd, hσr, hσ0, hH0, hH1, hHc, -, hσo⟩ :=
    Canon.exists_collarPushMap hloc hc
  obtain ⟨G₀, hG0, hG1, hGj, hGb⟩ := exists_collarRetraction hloc.contMDiff.continuous hc hbd
    hj.continuous hjr hjc hσ.continuous hσinj hσr hσ0 hH1 hH0 hHc
  obtain ⟨π, π', U, U', g₀, g₀', g₁, g₁', hA, hA', hU, hU', hbot, hbot', g, cc, hcc, hH, hfix⟩ :=
    exists_plHomeomorph_collared_of hloc hbd hj hjinj hjd hjr hjc hσ hσinj hσd hσr hσ0 hS hT hT'
      hι hι' (fun s hs => (hfull s).2 hs) (fun s hs => (hfull' s).2 hs) happly happly'
  obtain ⟨ρ, r, hρb, hρt, hρ, hr⟩ := exists_collarProjection hG0 hG1 hGj hGb hA hι
    (fun s hs => (hfull s).2 hs) happly
  obtain ⟨ρ', r', hρb', hρt', hρ', hr'⟩ := exists_collarProjection hG0 hG1 hGj hGb hA' hι'
    (fun s hs => (hfull' s).2 hs) happly'
  have hcol := isCollared_of_isAmalgam hA hι hfull
  have hcol' := isCollared_of_isAmalgam hA' hι' hfull'
  have hfan := hasBoundaryFan_range hbd hT hι hfull happly φ
  have hfan' := hasBoundaryFan_range hbd hT' hι' hfull' happly' φ'
  obtain ⟨θ, f, hθ, hθP, hfθ, hf, ef⟩ := exists_folds_collar hcol φ hfan
  obtain ⟨θ', f', hθ', hθP', hfθ', hf', ef'⟩ := exists_folds_collar hcol' φ' hfan'
  rw [hP] at hθP' hf'
  obtain ⟨ε₁, hε₁⟩ := hU.exists_signedChain_isFundamentalCycle o (d := m)
    finrank_euclideanSpace_fin
  obtain ⟨ε₁', hε₁'⟩ := hU'.exists_signedChain_isFundamentalCycle o (d := m)
    finrank_euclideanSpace_fin
  set i₀ := g₀ ∘ Fin.castAdd S.numVertices
  set i₀' := g₀' ∘ Fin.castAdd S.numVertices
  have hi₀ : Injective i₀ := hcol.injective₀.comp (Fin.castAdd_injective _ _)
  have hi₀' : Injective i₀' := hcol'.injective₀.comp (Fin.castAdd_injective _ _)
  have hBU := isBoundaryVertexSet_range hbd hi₀ (mem_iff_of_collar hcol) fun y z hz =>
    hbot y z (TriangulationB.eq_extend_of_comp_eq hi₀ y z hz)
  have hBU' := isBoundaryVertexSet_range hbd hi₀' (mem_iff_of_collar hcol') fun y z hz =>
    hbot' y z (TriangulationB.eq_extend_of_comp_eq hi₀' y z hz)
  have hPU : (Finset.univ.image i₀).image θ = P :=
    Finset.image_image.trans (Finset.image_congr fun u _ => hθ u)
  have hPU' : (Finset.univ.image i₀').image θ' = P :=
    Finset.image_image.trans ((Finset.image_congr fun u _ => hθ' u).trans hP)
  obtain ⟨C₁, hC₁, hC₁b, -⟩ := exists_coneChain (hfin U.complex θ)
    (hPU ▸ isRelativeCycle_push_signedTuples hBU hε₁ θ)
  obtain ⟨C₁', hC₁', hC₁b', -⟩ := exists_coneChain (hfin U'.complex θ')
    (hPU' ▸ isRelativeCycle_push_signedTuples hBU' hε₁' θ')
  -- down to the collared forms
  have hσ1 : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 σ := hσ.of_le (by simp)
  have hdown := push_collar_signedTuples hS hA hcol hT hU hσ1 hσinj (hσo o) hε hε₁ hf hθ hfθ
  have hdown' := push_collar_signedTuples hS hA' hcol' hT' hU' hσ1 hσinj (hσo o) hε' hε₁'
    (hP.symm ▸ hf') hθ' hfθ'
  have hl₁ := (signedMoves_of_folds hf (hfin U.complex θ) (hfin T.complex φ) (Nat.succ_pos m) ef
    (by have := sphereLinks_coned_rename hT hB φ; rwa [hPT] at this) hC₁ hC
    (by rw [hC₁b, hCb]; exact hdown)).2
  have hl₁' := (signedMoves_of_folds hf' (hfin U'.complex θ') (hfin T'.complex φ') (Nat.succ_pos m)
    ef' (by have := sphereLinks_coned_rename hT' hB' φ'; rwa [hPT'] at this) hC₁' hC'
    (by rw [hC₁b', hCb']; exact hdown')).2
  have hlab : ∀ {R U : TriangulationB W} {η : Fin R.numVertices ↪ V} {θ : Fin U.numVertices ↪ V}
      {f : V → V} (hf : Folds P (Pachner.rename θ (baseFaces U.complex)) f),
      Pachner.rename f (Pachner.rename θ (baseFaces U.complex)) =
        Pachner.rename η (baseFaces R.complex) →
      SphereLinks none (m + 1 + 1) (coned (↑P) (Pachner.rename θ (baseFaces U.complex))) →
      ∀ {C₁ C : (Fin (m + 1 + 1) → Option V) →₀ ℤ},
      IsCycle (coned (↑P) (Pachner.rename θ (baseFaces U.complex))) C₁ →
      IsCycle (coned (↑P) (Pachner.rename η (baseFaces R.complex))) C →
      DefectTQFT.Away.baseChain C = push f (baseChain C₁) →
      ∀ {E : Option V → Option V → G},
      IsFlatOff none (coned (↑P) (Pachner.rename η (baseFaces R.complex))) E →
      LabelledChain none
        (coned (↑P) (Pachner.rename θ (baseFaces U.complex)), ⇑C₁, pullDeg (Option.map f) E)
        (coned (↑P) (Pachner.rename η (baseFaces R.complex)), ⇑C, E) := by
    intro R U η θ f hf e hl C₁ C hC₁ hC hb E hE
    have hcyc := hf.isCycle_push (hfin U.complex θ) hC₁
    rw [e] at hcyc
    have heq : push (Option.map f) C₁ = C :=
      eq_of_baseChain_eq hcyc hC ((baseChain_push_map f C₁).trans hb.symm)
    have := hf.labelledPush (G := G) (hfin U.complex θ) (by omega) hl C₁ hC₁ E (e.symm ▸ hE)
    rwa [e, heq] at this
  have hm₁ := hlab hf ef hl₁ hC₁ hC (by rw [hC₁b, hCb]; exact hdown.symm) hflat
  have hm₁' := hlab hf' ef' hl₁' hC₁' hC' (by rw [hC₁b', hCb']; exact hdown'.symm) hflat'
  have hflatU : IsFlatOff none (coned (↑P) (Pachner.rename θ (baseFaces U.complex)))
      (pullDeg (Option.map f) D) :=
    isFlatOff_pullDeg_map (fun _ hs => hf.image_map_mem_coned (hfin U.complex θ) hs)
      (ef.symm ▸ hflat)
  have hflatU' : IsFlatOff none (coned (↑P) (Pachner.rename θ' (baseFaces U'.complex)))
      (pullDeg (Option.map f') D') :=
    isFlatOff_pullDeg_map (fun _ hs => hf'.image_map_mem_coned (hfin U'.complex θ') hs)
      (ef'.symm ▸ hflat')
  -- the folds follow the projections
  have hfold : ∀ {R U : TriangulationB W} {κ' : Fin R.numVertices ↪ V}
      {θ : Fin U.numVertices ↪ V} {f : V → V} {ι : Fin S.numVertices → Fin R.numVertices}
      {π : Equiv.Perm (Fin R.numVertices)}
      {g₀ : Fin (S.numVertices + S.numVertices) → Fin U.numVertices}
      {g₁ : Fin R.numVertices → Fin U.numVertices} {ρ : Fin U.numVertices → Fin R.numVertices},
      IsCollared S.complex R.complex U.complex ι g₀ (g₁ ∘ π) →
      Folds P (Pachner.rename θ (baseFaces U.complex)) f →
      (∀ u, κ' (ι u) ∈ P) →
      (∀ u, θ (g₀ (Fin.castAdd S.numVertices u)) = κ' (ι u)) →
      (∀ b, f (θ (g₁ (π b))) = κ' b) →
      (∀ u, ρ (g₀ (Fin.castAdd S.numVertices u)) = ι u) → (∀ b, ρ (g₁ b) = π.symm b) →
      ∀ v, f (θ v) = κ' (ρ v) := by
    intro R U κ' θ f ι π g₀ g₁ ρ hcol hf hιP hθ hfθ hρb hρt v
    have htop : ∀ b, f (θ (g₁ (π b))) = κ' (ρ (g₁ (π b))) := fun b => by
      rw [hfθ, hρt]
      exact congrArg κ' (π.symm_apply_apply b).symm
    rcases hcol.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · induction a using Fin.addCases with
      | left u =>
        rw [hρb, ← hθ]
        refine hf.apply_eq_self (hθ u ▸ hιP u) ⟨{g₀ (Fin.castAdd S.numVertices u)},
          Or.inr (U.singleton_mem _), ?_⟩
        show Finset.image θ {g₀ (Fin.castAdd S.numVertices u)} = _
        rw [Finset.image_singleton]
      | right u =>
        rw [hcol.comm u]
        exact htop _
    · exact htop b
  have hfρ := hfold hcol hf (fun u => Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩) hθ hfθ hρb hρt
  have hfρ' := hfold hcol' hf' (fun u => hφ u ▸ Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩) hθ'
    hfθ' hρb' hρt'
  -- across the common subdivision
  have hagree := fun y hy => image_support_eq_of_collar hcol hcol' θ θ'
    (fun u => (hθ u).trans ((hφ u).trans (hθ' u).symm)) (fun v => (hθP v).1)
    (fun v => (hθP' v).1) g (fun y hy => hfix ⟨y, hy⟩) (x := y) hy
  have hdegU : ∀ v w, {v, w} ∈ U.faces →
      pullDeg (Option.map f) D (some (θ v)) (some (θ w)) =
        edgeDegree κ T h γ (ρ v) (ρ w) := fun v w hvw => by
    show D (some (f (θ v))) (some (f (θ w))) = _
    rw [hfρ, hfρ, hD]
    simpa using (hρ _ hvw).1
  have hdegU' : ∀ v w, {v, w} ∈ U'.faces →
      pullDeg (Option.map f') D' (some (θ' v)) (some (θ' w)) =
        edgeDegree κ T' h γ' (ρ' v) (ρ' w) := fun v w hvw => by
    show D' (some (f' (θ' v))) (some (f' (θ' w))) = _
    rw [hfρ', hfρ', hD']
    simpa using (hρ' _ hvw).1
  have hbdry : ∀ {R : TriangulationB W} {η : Fin R.numVertices ↪ V}
      {i : Fin S.numVertices → Fin R.numVertices}
      (_ : IsBoundaryVertexSet (m := m) R (Finset.univ.image i))
      (_ : ∀ v, η v ∈ P → ∃ u, i u = v) {b : Finset (Fin R.numVertices)}, b.image η ⊆ P →
      ∀ y : R.complex.stdRealization, (y : Fin R.numVertices → ℝ) ∈ closedFace b →
        R.toHomeomorph y ∈ (𝓡∂ (m + 1)).boundary W :=
    fun {R η i} hR hηP {b} hbP y hy => (hR y).2 fun v hv => by
      by_cases hvb : v ∈ b
      · obtain ⟨u, rfl⟩ := hηP v (hbP (Finset.mem_image_of_mem _ hvb))
        exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      · exact absurd (hy.2 v hvb) hv
  have hgauge := gaugeAlong_of_homotopicRel κ h (B := (𝓡∂ (m + 1)).boundary W) θ θ' g hagree hcc
    hH hρ hr hρ' hr' γ γ'
    (fun v hv => hbdry hBU (fun v => (hθP v).1) (b := {v})
      (by rwa [Finset.image_singleton, Finset.singleton_subset_iff]) _
      (by rw [coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self v)))
    (fun v v' hv e => by
      obtain ⟨u, rfl⟩ := (hθP v).1 hv
      obtain ⟨u', rfl⟩ := (hθP' v').1 (e.symm ▸ hv)
      obtain rfl : u' = u := hι (φ.injective ((hφ u').trans ((hθ' u').symm.trans (e.trans (hθ u)))))
      have := hγ u'
      rwa [← hρb u', ← hρb' u'] at this)
    hdegU hdegU'
  have hlink := isConeable_link_of_fan φ fun v hv => by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hv
    obtain rfl : ι u = v := φ.injective hu
    exact hfan u
  have hlink' := isConeable_link_of_fan (P := P) φ' fun v hv => by
    rw [← hP] at hv
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hv
    obtain rfl : ι' u = v := φ'.injective hu
    exact hP ▸ hfan' u
  have hne : ∀ R : TriangulationB W, Nonempty (Fin R.numVertices) := fun R => by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simpa using (realization_subset_stdSimplex R.complex (R.toHomeomorph.symm hW.some).2).2
  have := hne U
  have := hne U'
  obtain ⟨z, χ, χ', p, C₂, hcar, hzC, hzC₂, hC₂, hm₂⟩ :=
    exists_labelledChain_transport (P := P) (n := m + 1) (by omega) θ θ' g hagree
      (((ef ▸ hf.relChain (hfin U.complex θ) : _).symm).isConeable_link hlink)
      (((ef' ▸ hf'.relChain (hfin U'.complex θ') : _).symm).isConeable_link hlink')
      (fun b hb => by
        obtain ⟨⟨s, hs, rfl⟩, hbP⟩ := hb
        rcases hs with rfl | hs
        · simp
        rw [Finset.card_image_of_injective _ θ.injective]
        let r := Finset.univ.filter fun u => i₀ u ∈ s
        have hr : r.image i₀ = s := Finset.ext fun v => by
          simp only [r, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hv =>
            let ⟨u, e⟩ := (hθP v).1 (hbP (Finset.mem_image_of_mem θ hv))
            ⟨u, (show i₀ u = v from e).symm ▸ hv, e⟩⟩
        have hrS : r ∈ S.faces := (mem_iff_of_collar hcol r).1 (hr.symm ▸ hs)
        have h2 := hS.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hrS
        rw [finrank_euclideanSpace_fin] at h2
        rw [← hr, Finset.card_image_of_injective _ hi₀]
        exact h2)
      hl₁ hflatU hflatU'
      (fun a b hab => by
        obtain ⟨⟨s, hs, hsab⟩, habP⟩ := hab
        have hi : ∀ c ∈ ({a, b} : Finset V), ∃ u, φ (ι u) = c := fun c ha =>
          (Finset.mem_image.1 (habP ha)).imp fun _ hu => hu.2
        obtain ⟨u, rfl⟩ := hi a (by simp)
        obtain ⟨v, rfl⟩ := hi b (by simp)
        have huv : ({u, v} : Finset _) ∈ S.faces := by
          have hs' : s = ({u, v} : Finset _).image i₀ := Finset.image_injective θ.injective <| by
            rw [show s.image θ = _ from hsab, Finset.image_image]
            simp [i₀, hθ]
          refine (mem_iff_of_collar hcol _).1 (hs' ▸ hs.resolve_left ?_)
          rw [hs']
          simp
        have e₁ : ∀ u, f (φ (ι u)) = φ (ι u) := fun u => by rw [← hθ u, hfρ, hρb, hθ u]
        have e₂ : ∀ u, f' (φ (ι u)) = φ' (ι' u) := fun u => by
          rw [hφ, ← hθ' u, hfρ', hρb', hθ' u]
        show D' (some (f' _)) (some (f' _)) = D (some (f _)) (some (f _))
        rw [e₁, e₁, e₂, e₂, hD _ _ ?_, hD' _ _ ?_, hdeg u v huv]
        · simpa using (hfull' {u, v}).2 huv
        · simpa using (hfull {u, v}).2 huv)
      hgauge hC₁
  have hinjθ : Injective (push θ : ((Fin (m + 1 + 1) → Fin U.numVertices) →₀ ℤ) → _) :=
    Finsupp.mapDomain_injective θ.injective.comp_left
  have hχ : push χ z = signedTuples U ε₁ := hinjθ (hzC.trans hC₁b)
  have hχ' : push χ' z = signedTuples U' ε₁' :=
    push_eq_signedTuples_of_homotopicRel hε₁ hε₁' hcar.mapDomain_swap (q := g.toFun ∘ p)
      hcar.placed hcar.placed'
      (fun r hr => (hcar.boundary r hr).imp fun b hb =>
        ⟨hbdry hBU (fun v => (hθP v).1) hb.1, hb.2⟩)
      (fun r hr => (hcar.boundary' r hr).imp fun b hb =>
        ⟨hbdry hBU' (fun v => (hθP' v).1) hb.1, hb.2⟩)
      cc (fun s hs x y hy => by rw [hcc, hy]; exact hcar.linear s hs x) hH hχ
  have hC₂₁ : C₂ = C₁' := eq_of_baseChain_eq hC₂ hC₁' (by rw [← hzC₂, hC₁b', hχ'])
  subst hC₂₁
  exact (hm₁.symm.trans hm₂).trans hm₁'

end DefectTQFT

end
